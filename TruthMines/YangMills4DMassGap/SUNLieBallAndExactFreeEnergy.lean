module

public import Mathlib.MeasureTheory.Integral.Prod
public import TruthMines.YangMills4DMassGap.SUNCasimir
public import TruthMines.YangMills4DMassGap.WeakCouplingFreeEnergyAndStringTensionRate

/-!
# Exact Lie-Dimension (`N² - 1`) `SU(N)` Haar Frobenius-Ball Sandwich, Axial Spanning-Tree & Stage-1 Haar Peeling, and Exact `-((N² - 1) / 4) ln β` 4D Free-Energy & `Θ_N(β⁻¹)` UV Scaling

Upgrades the ambient-`ℝ^{2 N²}` weak-coupling bounds in `WeakCouplingFreeEnergyAndStringTensionRate`
to the **exact Lie-algebra manifold dimension `dim_ℝ SU(N) = N² - 1`** and **exact physical 4D
link-to-plaquette degree-of-freedom ratio `(3 / 6) * ((N² - 1) / 2) = (N² - 1) / 4`**, closing the
factor-of-`8 N² / (N² - 1)` logarithmic-slope gap and unlocking 4D chessboard large-field Peierls
concentration:

1. **Two-Sided `(N² - 1)`-Dimensional `SU(N)` Haar Frobenius-Ball Volume Sandwich**:
   - Elementary `Matrix.det` finite-difference trace-Lipschitz bound near `I_N` + anti-Hermitian
     `(N² - 1)`-coordinate cell covering on `sunFrobBall N (δ_N²)` yielding
     `c_low(N) * r ^ (N ^ 2 - 1) ≤ (sunHaar N).real (sunFrobBall N (r ^ 2))`.
   - Traceless Hermitian `(N² - 1)`-coordinate grid packing via `sunExp` (`SUNCasimir`) + entrywise
     Mean-Value-Theorem distance lower bound `‖g_{c'} - g_c‖_F ≥ (1 / 2) ‖B_{c'} - B_c‖_F` yielding
     `(sunHaar N).real (sunFrobBall N (r ^ 2)) ≤ C_high(N) * r ^ (N ^ 2 - 1)` and the single-link
     Gaussian Haar integral bound
     `∫ W : SUN N, exp(-(β / (2 * N)) * frobNormSq (W.1 - 1)) ∂(sunHaar N) ≤ C_peel(N) * β ^ (-((N ^ 2 - 1 : ℝ) / 2))`.

2. **4D Comb Axial Spanning-Tree Gauge Fixing (`|Site4D L| - 1` tree links, `3 |Site4D L| + 1`
   physical chord links) & Stage-1 Triangular Haar Peeling (`3 (L 3 - 1) L 0 L 1 L 2` links)**:
   - Exact bi-invariant Haar elimination of the `|Site4D L| - 1` comb spanning-tree links for any
     gauge-invariant observable, paired with slice-by-slice Haar peeling along axis `3` using only
     `(μ, 3)`-plaquettes (`μ < 3`), applicable simultaneously to the full 4D torus and to periodic
     mid-plane crossing-removed lattices `Plaquette4D L \ S_periodic`.

3. **Exact `-((N² - 1) / 4) ln β` 4D Free-Energy Leading Coefficient & Log-Free `Θ_N(β⁻¹)`
   Weak-Coupling Plaquette-Defect and String-Tension UV Scaling**:
   - Proves that on every 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`) and `β ≥ 1`, both the lower and
     upper bounds on `freeEnergyDensity4D N L β` match at `-((N² - 1 : ℝ) / 4) * ln β` up to
     `O_N(1 + ln β / L 3)` (and `-((N² - 1 : ℝ) / 4) * ln β ± O_N(1)` in the `L 3 → ∞`
     infinite-volume limit `f_∞`), yielding log-free `O_N(β⁻¹)` decay of `1 - avgPlaquette` and
     finite-loop log-per-area string tension along `L 3 ≥ ln β`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.YangMills4DMassGap

open MeasureTheory Set Finset Matrix Filter
open scoped BigOperators Matrix

/-! ### Section 1: `(N² - 1)`-Coordinate Index Type & Elementary `SU(N)` Determinant Trace-Lipschitz Bound -/

/-- Canonical last index `⟨N - 1, _⟩` of `Fin N` for `N ≥ 1`. -/
def lastFin (N : ℕ) [NeZero N] : Fin N :=
  ⟨N - 1, Nat.sub_lt (NeZero.pos N) zero_lt_one⟩

/-- The `N² - 1` real Lie-algebra coordinate indices `(Fin N × Fin N) \ {(last, last)}` of `𝔰𝔲(N)`. -/
abbrev SUNLieCoord (N : ℕ) [NeZero N] : Type :=
  { α : Fin N × Fin N // α ≠ (lastFin N, lastFin N) }

theorem card_sunLieCoord (N : ℕ) [NeZero N] :
    Fintype.card (SUNLieCoord N) = N ^ 2 - 1 := by
  let e : SUNLieCoord N ≃
      { α : Fin N × Fin N // α ∈ (Finset.univ : Finset (Fin N × Fin N)).erase (lastFin N, lastFin N) } :=
    { toFun := fun c => ⟨c.1, Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩⟩
      invFun := fun c => ⟨c.1, (Finset.mem_erase.mp c.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, sq]

theorem entry_norm_le_sqrt_frobNormSq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖M i j‖ ≤ Real.sqrt (frobNormSq M) := by
  rw [← Real.sqrt_sq (norm_nonneg (M i j))]
  refine Real.sqrt_le_sqrt ?_
  unfold frobNormSq
  have h1 : ‖M i j‖ ^ 2 ≤ ∑ b : Fin N, ‖M i b‖ ^ 2 :=
    Finset.single_le_sum (fun b _ => sq_nonneg ‖M i b‖) (Finset.mem_univ j)
  have h2 : (∑ b : Fin N, ‖M i b‖ ^ 2) ≤ ∑ a : Fin N, ∑ b : Fin N, ‖M a b‖ ^ 2 :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => sq_nonneg ‖M a b‖)
      (Finset.mem_univ i)
  exact le_trans h1 h2

theorem frobNormSq_nonneg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    0 ≤ frobNormSq M :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem frobNormSq_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A + B) ≤ 2 * (frobNormSq A + frobNormSq B) := by
  unfold frobNormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have htri : ‖(A + B) i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le (A i j) (B i j)
  have hsq : ‖(A + B) i j‖ ^ 2 ≤ (‖A i j‖ + ‖B i j‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖A i j‖ - ‖B i j‖)]

theorem sqrt_frobNormSq_add_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    Real.sqrt (frobNormSq (A + B)) ≤
      Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B) := by
  have ha0 : 0 ≤ frobNormSq A := frobNormSq_nonneg A
  have hb0 : 0 ≤ frobNormSq B := frobNormSq_nonneg B
  rw [← Real.sqrt_sq (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
  refine Real.sqrt_le_sqrt ?_
  have hcs : (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖) ^ 2 ≤
      frobNormSq A * frobNormSq B := by
    unfold frobNormSq
    calc (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖) ^ 2
        ≤ (∑ i : Fin N, Real.sqrt (∑ j : Fin N, ‖A i j‖ ^ 2) *
            Real.sqrt (∑ j : Fin N, ‖B i j‖ ^ 2)) ^ 2 := by
          refine pow_le_pow_left₀
            (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by positivity)
            (Finset.sum_le_sum fun i _ => ?_) 2
          have hrow := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
            (fun j : Fin N => ‖A i j‖) (fun j : Fin N => ‖B i j‖)
          rw [← Real.sqrt_mul (Finset.sum_nonneg fun j _ => sq_nonneg _)]
          exact Real.le_sqrt_of_sq_le hrow
      _ ≤ (∑ i : Fin N, (Real.sqrt (∑ j : Fin N, ‖A i j‖ ^ 2)) ^ 2) *
            (∑ i : Fin N, (Real.sqrt (∑ j : Fin N, ‖B i j‖ ^ 2)) ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _
      _ = (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) *
            (∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) := by
          congr 1 <;> refine Finset.sum_congr rfl fun i _ =>
            Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hcross : ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖ ≤
      Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B) := by
    rw [← Real.sqrt_mul ha0]
    exact Real.le_sqrt_of_sq_le hcs
  have hexp : frobNormSq (A + B) ≤
      frobNormSq A + frobNormSq B + 2 * ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖ := by
    unfold frobNormSq
    calc (∑ i : Fin N, ∑ j : Fin N, ‖(A + B) i j‖ ^ 2)
        ≤ ∑ i : Fin N, ∑ j : Fin N, (‖A i j‖ ^ 2 + ‖B i j‖ ^ 2 + 2 * (‖A i j‖ * ‖B i j‖)) := by
          refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
          have htri : ‖(A + B) i j‖ ≤ ‖A i j‖ + ‖B i j‖ := norm_add_le (A i j) (B i j)
          have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
          linarith
      _ = (∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ ^ 2) +
            (∑ i : Fin N, ∑ j : Fin N, ‖B i j‖ ^ 2) +
            2 * ∑ i : Fin N, ∑ j : Fin N, ‖A i j‖ * ‖B i j‖ := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hsq_ab : (Real.sqrt (frobNormSq A) + Real.sqrt (frobNormSq B)) ^ 2 =
      frobNormSq A + frobNormSq B + 2 * (Real.sqrt (frobNormSq A) * Real.sqrt (frobNormSq B)) := by
    nlinarith [Real.sq_sqrt ha0, Real.sq_sqrt hb0]
  linarith

theorem frobNormSq_mul_le {N : ℕ} (A B : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (A * B) ≤ frobNormSq A * frobNormSq B := by
  unfold frobNormSq
  have hentry : ∀ i j : Fin N,
      ‖(A * B) i j‖ ^ 2 ≤ (∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2) := by
    intro i j
    have h1 : ‖(A * B) i j‖ ≤ ∑ k : Fin N, ‖A i k‖ * ‖B k j‖ := by
      rw [Matrix.mul_apply]
      refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
      rw [norm_mul]
    have h2 : ‖(A * B) i j‖ ^ 2 ≤ (∑ k : Fin N, ‖A i k‖ * ‖B k j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    exact le_trans h2 (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
  calc (∑ i : Fin N, ∑ j : Fin N, ‖(A * B) i j‖ ^ 2)
      ≤ ∑ i : Fin N, ∑ j : Fin N,
          ((∑ k : Fin N, ‖A i k‖ ^ 2) * (∑ k : Fin N, ‖B k j‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hentry i j
    _ = (∑ i : Fin N, ∑ k : Fin N, ‖A i k‖ ^ 2) *
          (∑ k : Fin N, ∑ j : Fin N, ‖B k j‖ ^ 2) := by
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
          (f := fun j k => ‖B k j‖ ^ 2)]

theorem frobNormSq_conjTranspose {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq Mᴴ = frobNormSq M := by
  unfold frobNormSq
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.conjTranspose_apply]

theorem frobNormSq_neg {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (-M) = frobNormSq M := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp

private theorem finset_prod_norm_le_two_pow {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a : ι → ℂ) (ha : ∀ i ∈ s, ‖a i‖ ≤ 2) :
    ‖∏ i ∈ s, a i‖ ≤ (2 : ℝ) ^ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hkt ih =>
    rw [Finset.prod_insert hkt, Finset.card_insert_of_notMem hkt, norm_mul, pow_succ']
    exact mul_le_mul (ha k (Finset.mem_insert_self k t))
      (ih fun i hi => ha i (Finset.mem_insert_of_mem hi)) (norm_nonneg _) (by norm_num)

private theorem finset_prod_sub_prod_norm_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℂ)
    (ha : ∀ i ∈ s, ‖a i‖ ≤ 2) (hb : ∀ i ∈ s, ‖b i‖ ≤ 2) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤
      (2 : ℝ) ^ s.card * ∑ i ∈ s, ‖a i - b i‖ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hkt ih =>
    rw [Finset.prod_insert hkt, Finset.prod_insert hkt, Finset.sum_insert hkt,
      Finset.card_insert_of_notMem hkt]
    have ha_t : ∀ i ∈ t, ‖a i‖ ≤ 2 := fun i hi => ha i (Finset.mem_insert_of_mem hi)
    have hb_t : ∀ i ∈ t, ‖b i‖ ≤ 2 := fun i hi => hb i (Finset.mem_insert_of_mem hi)
    have hbk : ‖b k‖ ≤ 2 := hb k (Finset.mem_insert_self k t)
    have hsplit : a k * (∏ i ∈ t, a i) - b k * (∏ i ∈ t, b i) =
        (a k - b k) * (∏ i ∈ t, a i) + b k * ((∏ i ∈ t, a i) - (∏ i ∈ t, b i)) := by ring
    rw [hsplit]
    have h1 : ‖(a k - b k) * (∏ i ∈ t, a i)‖ ≤ ‖a k - b k‖ * (2 : ℝ) ^ t.card := by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (finset_prod_norm_le_two_pow t a ha_t) (norm_nonneg _)
    have h2 : ‖b k * ((∏ i ∈ t, a i) - (∏ i ∈ t, b i))‖ ≤
        2 * ((2 : ℝ) ^ t.card * ∑ i ∈ t, ‖a i - b i‖) := by
      rw [norm_mul]
      exact mul_le_mul hbk (ih ha_t hb_t) (norm_nonneg _) (by norm_num)
    have htri := norm_add_le ((a k - b k) * (∏ i ∈ t, a i))
      (b k * ((∏ i ∈ t, a i) - (∏ i ∈ t, b i)))
    have h1_le : ‖a k - b k‖ * (2 : ℝ) ^ t.card ≤ 2 * (2 : ℝ) ^ t.card * ‖a k - b k‖ := by
      have hp : (0 : ℝ) ≤ (2 : ℝ) ^ t.card := by positivity
      have hn : 0 ≤ ‖a k - b k‖ := norm_nonneg _
      nlinarith
    rw [pow_succ', mul_add]
    linarith

private theorem finset_diag_det_rem_sub_le {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (z₁ z₂ : ι → ℂ) {δ Δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hΔ0 : 0 ≤ Δ)
    (hz₁ : ∀ i ∈ s, ‖z₁ i‖ ≤ δ) (hz₂ : ∀ i ∈ s, ‖z₂ i‖ ≤ δ)
    (hdiff : ∀ i ∈ s, ‖z₁ i - z₂ i‖ ≤ Δ) :
    ‖((∏ i ∈ s, (1 + z₁ i)) - 1 - ∑ i ∈ s, z₁ i) -
        ((∏ i ∈ s, (1 + z₂ i)) - 1 - ∑ i ∈ s, z₂ i)‖ ≤
      (s.card : ℝ) ^ 2 * (2 : ℝ) ^ s.card * δ * Δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert k t hkt ih =>
    have hz₁_t : ∀ i ∈ t, ‖z₁ i‖ ≤ δ := fun i hi => hz₁ i (Finset.mem_insert_of_mem hi)
    have hz₂_t : ∀ i ∈ t, ‖z₂ i‖ ≤ δ := fun i hi => hz₂ i (Finset.mem_insert_of_mem hi)
    have hd_t : ∀ i ∈ t, ‖z₁ i - z₂ i‖ ≤ Δ := fun i hi => hdiff i (Finset.mem_insert_of_mem hi)
    have hzk₂ : ‖z₂ k‖ ≤ δ := hz₂ k (Finset.mem_insert_self k t)
    have hdk : ‖z₁ k - z₂ k‖ ≤ Δ := hdiff k (Finset.mem_insert_self k t)
    have h1_le2 : ∀ (z : ι → ℂ), (∀ i ∈ t, ‖z i‖ ≤ δ) → ∀ i ∈ t, ‖1 + z i‖ ≤ 2 := by
      intro z hz i hi
      calc ‖1 + z i‖ ≤ ‖(1 : ℂ)‖ + ‖z i‖ := norm_add_le _ _
        _ ≤ 1 + δ := by simp [hz i hi]
        _ ≤ 2 := by linarith
    rw [Finset.prod_insert hkt, Finset.prod_insert hkt, Finset.sum_insert hkt,
      Finset.sum_insert hkt, Finset.card_insert_of_notMem hkt]
    set P₁ : ℂ := ∏ i ∈ t, (1 + z₁ i)
    set P₂ : ℂ := ∏ i ∈ t, (1 + z₂ i)
    set S₁ : ℂ := ∑ i ∈ t, z₁ i
    set S₂ : ℂ := ∑ i ∈ t, z₂ i
    have halg : ((1 + z₁ k) * P₁ - 1 - (z₁ k + S₁)) - ((1 + z₂ k) * P₂ - 1 - (z₂ k + S₂)) =
        ((P₁ - 1 - S₁) - (P₂ - 1 - S₂)) +
          ((z₁ k - z₂ k) * (P₁ - 1) + z₂ k * (P₁ - P₂)) := by ring
    rw [halg]
    have hP₁_sub1 : ‖P₁ - 1‖ ≤ (2 : ℝ) ^ t.card * ((t.card : ℝ) * δ) := by
      have h1 : (1 : ℂ) = ∏ _i ∈ t, (1 : ℂ) := by simp
      have hb := finset_prod_sub_prod_norm_le t (fun i => 1 + z₁ i) (fun _ => 1)
        (h1_le2 z₁ hz₁_t) (fun _ _ => by norm_num)
      rw [← h1] at hb
      refine le_trans hb (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc (∑ i ∈ t, ‖(1 + z₁ i) - 1‖)
          ≤ ∑ _i ∈ t, δ := Finset.sum_le_sum fun i hi => by simpa using hz₁_t i hi
        _ = (t.card : ℝ) * δ := by simp
    have hP_diff : ‖P₁ - P₂‖ ≤ (2 : ℝ) ^ t.card * ((t.card : ℝ) * Δ) := by
      have hb := finset_prod_sub_prod_norm_le t (fun i => 1 + z₁ i) (fun i => 1 + z₂ i)
        (h1_le2 z₁ hz₁_t) (h1_le2 z₂ hz₂_t)
      refine le_trans hb (mul_le_mul_of_nonneg_left ?_ (by positivity))
      calc (∑ i ∈ t, ‖(1 + z₁ i) - (1 + z₂ i)‖)
          ≤ ∑ _i ∈ t, Δ := Finset.sum_le_sum fun i hi => by
            have : (1 + z₁ i) - (1 + z₂ i) = z₁ i - z₂ i := by ring
            rw [this]; exact hd_t i hi
        _ = (t.card : ℝ) * Δ := by simp
    have ht1 : ‖(z₁ k - z₂ k) * (P₁ - 1)‖ ≤ (t.card : ℝ) * (2 : ℝ) ^ t.card * δ * Δ := by
      rw [norm_mul]
      calc ‖z₁ k - z₂ k‖ * ‖P₁ - 1‖
          ≤ Δ * ((2 : ℝ) ^ t.card * ((t.card : ℝ) * δ)) :=
            mul_le_mul hdk hP₁_sub1 (norm_nonneg _) hΔ0
        _ = (t.card : ℝ) * (2 : ℝ) ^ t.card * δ * Δ := by ring
    have ht2 : ‖z₂ k * (P₁ - P₂)‖ ≤ (t.card : ℝ) * (2 : ℝ) ^ t.card * δ * Δ := by
      rw [norm_mul]
      calc ‖z₂ k‖ * ‖P₁ - P₂‖
          ≤ δ * ((2 : ℝ) ^ t.card * ((t.card : ℝ) * Δ)) :=
            mul_le_mul hzk₂ hP_diff (norm_nonneg _) hδ0
        _ = (t.card : ℝ) * (2 : ℝ) ^ t.card * δ * Δ := by ring
    have hrec := ih hz₁_t hz₂_t hd_t
    have htri1 := norm_add_le ((P₁ - 1 - S₁) - (P₂ - 1 - S₂))
      ((z₁ k - z₂ k) * (P₁ - 1) + z₂ k * (P₁ - P₂))
    have htri2 := norm_add_le ((z₁ k - z₂ k) * (P₁ - 1)) (z₂ k * (P₁ - P₂))
    have hsum3 : ‖((P₁ - 1 - S₁) - (P₂ - 1 - S₂)) +
        ((z₁ k - z₂ k) * (P₁ - 1) + z₂ k * (P₁ - P₂))‖ ≤
        ((t.card : ℝ) ^ 2 + 2 * (t.card : ℝ)) * ((2 : ℝ) ^ t.card * δ * Δ) := by
      linarith
    refine le_trans hsum3 ?_
    have hcast : ((t.card + 1 : ℕ) : ℝ) ^ 2 * (2 : ℝ) ^ (t.card + 1) * δ * Δ =
        (2 * ((t.card : ℝ) + 1) ^ 2) * ((2 : ℝ) ^ t.card * δ * Δ) := by
      rw [Nat.cast_add, Nat.cast_one, pow_succ']
      ring
    rw [hcast]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have htc : (0 : ℝ) ≤ (t.card : ℝ) := Nat.cast_nonneg _
    nlinarith

/-- **Elementary Determinant Trace-Lipschitz Inequality on `SU(N)`**:
If `W₁, W₂ ∈ SU(N)` satisfy `frobNormSq (W₁.1 - 1) ≤ δ²` and `frobNormSq (W₂.1 - 1) ≤ δ²` with
`0 ≤ δ ≤ 1`, then
`‖(W₁.1 - W₂.1).trace‖ ≤ ((N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2) * 2 ^ N) * δ * √(frobNormSq (W₁.1 - W₂.1))`. -/
theorem norm_trace_sub_le_of_mem_sunFrobBall {N : ℕ} {W₁ W₂ : SUN N} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hW₁ : frobNormSq (W₁.1 - 1) ≤ δ ^ 2) (hW₂ : frobNormSq (W₂.1 - 1) ≤ δ ^ 2) :
    ‖(W₁.1 - W₂.1).trace‖ ≤
      ((N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2) * (2 : ℝ) ^ N) *
        δ * Real.sqrt (frobNormSq (W₁.1 - W₂.1)) := by
  let Z₁ : Matrix (Fin N) (Fin N) ℂ := W₁.1 - 1
  let Z₂ : Matrix (Fin N) (Fin N) ℂ := W₂.1 - 1
  set Δ : ℝ := Real.sqrt (frobNormSq (W₁.1 - W₂.1))
  have hΔ0 : 0 ≤ Δ := Real.sqrt_nonneg _
  have hZ_diff : Z₁ - Z₂ = W₁.1 - W₂.1 := by dsimp only [Z₁, Z₂]; abel
  have hentry₁ : ∀ i j : Fin N, ‖Z₁ i j‖ ≤ δ := fun i j => by
    calc ‖Z₁ i j‖ ≤ Real.sqrt (frobNormSq Z₁) := entry_norm_le_sqrt_frobNormSq Z₁ i j
      _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hW₁
      _ = δ := Real.sqrt_sq hδ0
  have hentry₂ : ∀ i j : Fin N, ‖Z₂ i j‖ ≤ δ := fun i j => by
    calc ‖Z₂ i j‖ ≤ Real.sqrt (frobNormSq Z₂) := entry_norm_le_sqrt_frobNormSq Z₂ i j
      _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hW₂
      _ = δ := Real.sqrt_sq hδ0
  have hentry_diff : ∀ i j : Fin N, ‖Z₁ i j - Z₂ i j‖ ≤ Δ := fun i j => by
    have : Z₁ i j - Z₂ i j = (W₁.1 - W₂.1) i j := by
      change (Z₁ - Z₂) i j = _; rw [hZ_diff]
    rw [this]
    exact entry_norm_le_sqrt_frobNormSq (W₁.1 - W₂.1) i j
  have hdet₁ : (1 + Z₁).det = 1 := by
    have h1 : 1 + Z₁ = W₁.1 := by dsimp only [Z₁]; abel
    rw [h1]; exact (Matrix.mem_specialUnitaryGroup_iff.mp W₁.2).2
  have hdet₂ : (1 + Z₂).det = 1 := by
    have h2 : 1 + Z₂ = W₂.1 := by dsimp only [Z₂]; abel
    rw [h2]; exact (Matrix.mem_specialUnitaryGroup_iff.mp W₂.2).2
  have hdet_diff : (1 + Z₁).det - (1 + Z₂).det = 0 := by rw [hdet₁, hdet₂, sub_self]
  let term : Matrix (Fin N) (Fin N) ℂ → Equiv.Perm (Fin N) → ℂ := fun M σ =>
    (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin N, M (σ i) i
  have hdet_expand : ∀ M : Matrix (Fin N) (Fin N) ℂ,
      M.det = term M 1 + ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), term M σ := by
    intro M
    rw [Matrix.det_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ (1 : Equiv.Perm (Fin N)))]
    rfl
  have hid_eq : ∀ Z : Matrix (Fin N) (Fin N) ℂ,
      term (1 + Z) 1 = 1 + Z.trace + ((∏ i : Fin N, (1 + Z i i)) - 1 - ∑ i : Fin N, Z i i) := by
    intro Z
    dsimp only [term, Matrix.trace, Matrix.diag]
    simp only [Equiv.Perm.sign_one, Units.val_one, one_zsmul, Equiv.Perm.coe_one, id_eq,
      Matrix.add_apply, Matrix.one_apply_eq]
    ring
  have htr_eq : (W₁.1 - W₂.1).trace =
      -((((∏ i : Fin N, (1 + Z₁ i i)) - 1 - ∑ i : Fin N, Z₁ i i) -
          ((∏ i : Fin N, (1 + Z₂ i i)) - 1 - ∑ i : Fin N, Z₂ i i)) +
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
          (term (1 + Z₁) σ - term (1 + Z₂) σ)) := by
    have h0 := hdet_diff
    rw [hdet_expand (1 + Z₁), hdet_expand (1 + Z₂), hid_eq Z₁, hid_eq Z₂] at h0
    have hsum_sub :
        (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), term (1 + Z₁) σ) -
          (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), term (1 + Z₂) σ) =
        ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
          (term (1 + Z₁) σ - term (1 + Z₂) σ) :=
      (Finset.sum_sub_distrib _ _).symm
    have htrZ : Z₁.trace - Z₂.trace = (W₁.1 - W₂.1).trace := by
      rw [← Matrix.trace_sub, hZ_diff]
    linear_combination -htrZ + h0 - hsum_sub
  rw [htr_eq, norm_neg]
  have hid_bd : ‖((∏ i : Fin N, (1 + Z₁ i i)) - 1 - ∑ i : Fin N, Z₁ i i) -
      ((∏ i : Fin N, (1 + Z₂ i i)) - 1 - ∑ i : Fin N, Z₂ i i)‖ ≤
      (N : ℝ) ^ 2 * (2 : ℝ) ^ N * δ * Δ := by
    have hb := finset_diag_det_rem_sub_le (Finset.univ : Finset (Fin N))
      (fun i => Z₁ i i) (fun i => Z₂ i i) hδ0 hδ1 hΔ0
      (fun i _ => hentry₁ i i) (fun i _ => hentry₂ i i) (fun i _ => hentry_diff i i)
    simpa [Fintype.card_fin] using hb
  have hperm_bd : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
      ‖term (1 + Z₁) σ - term (1 + Z₂) σ‖ ≤ ((N : ℝ) + 2) * (2 : ℝ) ^ N * δ * Δ := by
    intro σ hσ
    have hσ_ne : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hex : ∃ i₀ : Fin N, σ i₀ ≠ i₀ := by
      by_contra hall
      apply hσ_ne
      ext i : 1
      by_contra hne
      exact hall ⟨i, hne⟩
    rcases hex with ⟨i₀, hi₀⟩
    let i₁ : Fin N := σ i₀
    have hi₁_ne : i₁ ≠ i₀ := hi₀
    have hi₁ : σ i₁ ≠ i₁ := fun h => hi₀ (σ.injective h)
    let a : Fin N → ℂ := fun i => (1 + Z₁) (σ i) i
    let b : Fin N → ℂ := fun i => (1 + Z₂) (σ i) i
    have hsign_norm : ‖((Equiv.Perm.sign σ : ℤ) : ℂ)‖ = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | hm1
      · rw [h1]; simp
      · rw [hm1]; simp
    have hterm_norm : ‖term (1 + Z₁) σ - term (1 + Z₂) σ‖ =
        ‖(∏ i : Fin N, a i) - (∏ i : Fin N, b i)‖ := by
      dsimp only [term, a, b]
      have hsm : ∀ (u : ℤ) (z : ℂ), u • z = (u : ℂ) * z := fun _ _ => by simp [zsmul_eq_mul]
      rw [hsm, hsm, ← mul_sub, norm_mul, hsign_norm, one_mul]
    rw [hterm_norm]
    let R : Finset (Fin N) := (Finset.univ.erase i₀).erase i₁
    have hi₀_not_R : i₀ ∉ R := by simp [R]
    have hi₁_mem_er : i₁ ∈ Finset.univ.erase i₀ :=
      Finset.mem_erase.mpr ⟨hi₁_ne, Finset.mem_univ _⟩
    have hi₁_not_R : i₁ ∉ R := by simp [R]
    have huniv_eq : (Finset.univ : Finset (Fin N)) = insert i₀ (insert i₁ R) := by
      have h1 : insert i₁ R = Finset.univ.erase i₀ := Finset.insert_erase hi₁_mem_er
      rw [h1, Finset.insert_erase (Finset.mem_univ i₀)]
    rw [huniv_eq, Finset.prod_insert (by simp [hi₀_not_R, Ne.symm hi₁_ne]),
      Finset.prod_insert hi₁_not_R, Finset.prod_insert (by simp [hi₀_not_R, Ne.symm hi₁_ne]),
      Finset.prod_insert hi₁_not_R]
    set Pa : ℂ := ∏ i ∈ R, a i
    set Pb : ℂ := ∏ i ∈ R, b i
    have ha_le2 : ∀ i : Fin N, ‖a i‖ ≤ 2 := fun i => by
      dsimp only [a]
      rw [Matrix.add_apply]
      calc ‖(1 : Matrix (Fin N) (Fin N) ℂ) (σ i) i + Z₁ (σ i) i‖
          ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ) (σ i) i‖ + ‖Z₁ (σ i) i‖ := norm_add_le _ _
        _ ≤ 1 + δ := by
            have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ) (σ i) i‖ ≤ 1 := by
              by_cases h : σ i = i <;> simp [Matrix.one_apply, h]
            linarith [hentry₁ (σ i) i]
        _ ≤ 2 := by linarith
    have hb_le2 : ∀ i : Fin N, ‖b i‖ ≤ 2 := fun i => by
      dsimp only [b]
      rw [Matrix.add_apply]
      calc ‖(1 : Matrix (Fin N) (Fin N) ℂ) (σ i) i + Z₂ (σ i) i‖
          ≤ ‖(1 : Matrix (Fin N) (Fin N) ℂ) (σ i) i‖ + ‖Z₂ (σ i) i‖ := norm_add_le _ _
        _ ≤ 1 + δ := by
            have h1 : ‖(1 : Matrix (Fin N) (Fin N) ℂ) (σ i) i‖ ≤ 1 := by
              by_cases h : σ i = i <;> simp [Matrix.one_apply, h]
            linarith [hentry₂ (σ i) i]
        _ ≤ 2 := by linarith
    have hab_diff : ∀ i : Fin N, ‖a i - b i‖ ≤ Δ := fun i => by
      dsimp only [a, b]
      have : (1 + Z₁) (σ i) i - (1 + Z₂) (σ i) i = Z₁ (σ i) i - Z₂ (σ i) i := by
        simp [Matrix.add_apply]
      rw [this]
      exact hentry_diff (σ i) i
    have ha₀ : ‖a i₀‖ ≤ δ := by
      dsimp only [a]; simp [Matrix.add_apply, Matrix.one_apply_ne hi₀, hentry₁ (σ i₀) i₀]
    have hb₀ : ‖b i₀‖ ≤ δ := by
      dsimp only [b]; simp [Matrix.add_apply, Matrix.one_apply_ne hi₀, hentry₂ (σ i₀) i₀]
    have ha₁ : ‖a i₁‖ ≤ δ := by
      dsimp only [a]; simp [Matrix.add_apply, Matrix.one_apply_ne hi₁, hentry₁ (σ i₁) i₁]
    have hb₁ : ‖b i₁‖ ≤ δ := by
      dsimp only [b]; simp [Matrix.add_apply, Matrix.one_apply_ne hi₁, hentry₂ (σ i₁) i₁]
    have hcard_R : R.card ≤ N := by
      calc R.card ≤ (Finset.univ : Finset (Fin N)).card :=
            Finset.card_le_card (Finset.subset_univ R)
        _ = N := Fintype.card_fin N
    have hpow_R : (2 : ℝ) ^ R.card ≤ (2 : ℝ) ^ N :=
      pow_le_pow_right₀ (by norm_num) hcard_R
    have hPa : ‖Pa‖ ≤ (2 : ℝ) ^ N :=
      le_trans (finset_prod_norm_le_two_pow R a (fun i _ => ha_le2 i)) hpow_R
    have hPa_sub_Pb : ‖Pa - Pb‖ ≤ (2 : ℝ) ^ N * ((N : ℝ) * Δ) := by
      refine le_trans (finset_prod_sub_prod_norm_le R a b
        (fun i _ => ha_le2 i) (fun i _ => hb_le2 i)) ?_
      have hsumR : (∑ i ∈ R, ‖a i - b i‖) ≤ (N : ℝ) * Δ := by
        calc (∑ i ∈ R, ‖a i - b i‖)
            ≤ ∑ _i ∈ R, Δ := Finset.sum_le_sum fun i _ => hab_diff i
          _ = (R.card : ℝ) * Δ := by simp
          _ ≤ (N : ℝ) * Δ := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_R) hΔ0
      exact mul_le_mul hpow_R hsumR (Finset.sum_nonneg fun i _ => norm_nonneg _) (by positivity)
    have h3split : a i₀ * (a i₁ * Pa) - b i₀ * (b i₁ * Pb) =
        (a i₀ - b i₀) * a i₁ * Pa + b i₀ * (a i₁ - b i₁) * Pa + b i₀ * b i₁ * (Pa - Pb) := by
      ring
    rw [h3split]
    have htA : ‖(a i₀ - b i₀) * a i₁ * Pa‖ ≤ (2 : ℝ) ^ N * δ * Δ := by
      rw [norm_mul, norm_mul]
      have h1 : ‖a i₀ - b i₀‖ * ‖a i₁‖ ≤ Δ * δ :=
        mul_le_mul (hab_diff i₀) ha₁ (norm_nonneg _) hΔ0
      calc ‖a i₀ - b i₀‖ * ‖a i₁‖ * ‖Pa‖
          ≤ (Δ * δ) * (2 : ℝ) ^ N :=
            mul_le_mul h1 hPa (norm_nonneg _) (mul_nonneg hΔ0 hδ0)
        _ = (2 : ℝ) ^ N * δ * Δ := by ring
    have htB : ‖b i₀ * (a i₁ - b i₁) * Pa‖ ≤ (2 : ℝ) ^ N * δ * Δ := by
      rw [norm_mul, norm_mul]
      have h1 : ‖b i₀‖ * ‖a i₁ - b i₁‖ ≤ δ * Δ :=
        mul_le_mul hb₀ (hab_diff i₁) (norm_nonneg _) hδ0
      calc ‖b i₀‖ * ‖a i₁ - b i₁‖ * ‖Pa‖
          ≤ (δ * Δ) * (2 : ℝ) ^ N :=
            mul_le_mul h1 hPa (norm_nonneg _) (mul_nonneg hδ0 hΔ0)
        _ = (2 : ℝ) ^ N * δ * Δ := by ring
    have htC : ‖b i₀ * b i₁ * (Pa - Pb)‖ ≤ (N : ℝ) * (2 : ℝ) ^ N * δ * Δ := by
      rw [norm_mul, norm_mul]
      have h1 : ‖b i₀‖ * ‖b i₁‖ ≤ δ * 1 :=
        mul_le_mul hb₀ (le_trans hb₁ hδ1) (norm_nonneg _) hδ0
      calc ‖b i₀‖ * ‖b i₁‖ * ‖Pa - Pb‖
          ≤ (δ * 1) * ((2 : ℝ) ^ N * ((N : ℝ) * Δ)) :=
            mul_le_mul h1 hPa_sub_Pb (norm_nonneg _) (by positivity)
        _ = (N : ℝ) * (2 : ℝ) ^ N * δ * Δ := by ring
    have htriA := norm_add_le ((a i₀ - b i₀) * a i₁ * Pa + b i₀ * (a i₁ - b i₁) * Pa)
      (b i₀ * b i₁ * (Pa - Pb))
    have htriB := norm_add_le ((a i₀ - b i₀) * a i₁ * Pa) (b i₀ * (a i₁ - b i₁) * Pa)
    linarith
  have hsum_perm : ‖∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
      (term (1 + Z₁) σ - term (1 + Z₂) σ)‖ ≤
      ((N.factorial : ℝ) - 1) * (((N : ℝ) + 2) * (2 : ℝ) ^ N * δ * Δ) := by
    calc ‖∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
            (term (1 + Z₁) σ - term (1 + Z₂) σ)‖
        ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
            ‖term (1 + Z₁) σ - term (1 + Z₂) σ‖ := norm_sum_le _ _
      _ ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)),
            (((N : ℝ) + 2) * (2 : ℝ) ^ N * δ * Δ) :=
          Finset.sum_le_sum hperm_bd
      _ = ((Finset.univ.erase (1 : Equiv.Perm (Fin N))).card : ℝ) *
            (((N : ℝ) + 2) * (2 : ℝ) ^ N * δ * Δ) := by simp
      _ = ((N.factorial : ℝ) - 1) * (((N : ℝ) + 2) * (2 : ℝ) ^ N * δ * Δ) := by
          have hpos : 1 ≤ Fintype.card (Equiv.Perm (Fin N)) := Fintype.card_pos
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Nat.cast_sub hpos, Fintype.card_perm, Fintype.card_fin]
          simp
  have htri_tot := norm_add_le
    (((∏ i : Fin N, (1 + Z₁ i i)) - 1 - ∑ i : Fin N, Z₁ i i) -
      ((∏ i : Fin N, (1 + Z₂ i i)) - 1 - ∑ i : Fin N, Z₂ i i))
    (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin N)), (term (1 + Z₁) σ - term (1 + Z₂) σ))
  have hfac_ge1 : (1 : ℝ) ≤ (N.factorial : ℝ) := by
    exact_mod_cast Nat.factorial_pos N
  have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ N * δ * Δ := by positivity
  have hcomb : (N : ℝ) ^ 2 * (2 : ℝ) ^ N * δ * Δ +
      ((N.factorial : ℝ) - 1) * (((N : ℝ) + 2) * (2 : ℝ) ^ N * δ * Δ) ≤
      ((N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2) * (2 : ℝ) ^ N) * δ * Δ := by
    have hrew1 : (N : ℝ) ^ 2 * (2 : ℝ) ^ N * δ * Δ +
        ((N.factorial : ℝ) - 1) * (((N : ℝ) + 2) * (2 : ℝ) ^ N * δ * Δ) =
        ((N : ℝ) ^ 2 + ((N.factorial : ℝ) - 1) * ((N : ℝ) + 2)) * ((2 : ℝ) ^ N * δ * Δ) := by
      ring
    have hrew2 : ((N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2) * (2 : ℝ) ^ N) * δ * Δ =
        ((N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2)) * ((2 : ℝ) ^ N * δ * Δ) := by ring
    rw [hrew1, hrew2]
    refine mul_le_mul_of_nonneg_right ?_ hpow_nn
    have hNN : (N : ℝ) + 2 ≤ (N : ℝ) ^ 2 + 2 := by
      have : (0 : ℝ) ≤ (N : ℝ) * ((N : ℝ) - 1) := by
        rcases Nat.eq_zero_or_pos N with rfl | hNp
        · simp
        · have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hNp
          positivity
      nlinarith
    nlinarith
  linarith

/-! ### Section 2: Constructive `(N² - 1)`-Dimensional `SU(N)` Haar Frobenius-Ball Lower Bound -/

private noncomputable def sunChartCoord {N : ℕ} [NeZero N]
    (W : SUN N) (c : SUNLieCoord N) : ℝ :=
  if c.1.1 = c.1.2 then (W.1 c.1.1 c.1.1).im
  else if c.1.1 < c.1.2 then ((W.1 c.1.1 c.1.2).re - (W.1 c.1.2 c.1.1).re) / 2
  else ((W.1 c.1.2 c.1.1).im + (W.1 c.1.1 c.1.2).im) / 2

private theorem abs_sunChartCoord_le {N : ℕ} [NeZero N] {W : SUN N} {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hW : frobNormSq (W.1 - 1) ≤ δ ^ 2) (c : SUNLieCoord N) :
    |sunChartCoord W c| ≤ δ := by
  have hentry : ∀ a b : Fin N, ‖(W.1 - 1) a b‖ ≤ δ := fun a b => by
    calc ‖(W.1 - 1) a b‖ ≤ Real.sqrt (frobNormSq (W.1 - 1)) :=
          entry_norm_le_sqrt_frobNormSq (W.1 - 1) a b
      _ ≤ Real.sqrt (δ ^ 2) := Real.sqrt_le_sqrt hW
      _ = δ := Real.sqrt_sq hδ0
  rcases c with ⟨⟨i, j⟩, _⟩
  unfold sunChartCoord
  dsimp only
  split_ifs with heq hlt
  · subst heq
    have him : (W.1 i i).im = ((W.1 - 1) i i).im := by simp
    rw [him]
    exact le_trans (Complex.abs_im_le_norm _) (hentry _ _)
  · have hne : i ≠ j := ne_of_lt hlt
    have hre1 : (W.1 i j).re = ((W.1 - 1) i j).re := by simp [Matrix.one_apply_ne hne]
    have hre2 : (W.1 j i).re = ((W.1 - 1) j i).re := by simp [Matrix.one_apply_ne (Ne.symm hne)]
    rw [hre1, hre2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := le_trans (Complex.abs_re_le_norm _) (hentry i j)
    have h2 := le_trans (Complex.abs_re_le_norm _) (hentry j i)
    have htri := abs_sub (((W.1 - 1) i j).re) (((W.1 - 1) j i).re)
    linarith
  · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    have hne : i ≠ j := ne_of_gt hgt
    have him1 : (W.1 j i).im = ((W.1 - 1) j i).im := by simp [Matrix.one_apply_ne (Ne.symm hne)]
    have him2 : (W.1 i j).im = ((W.1 - 1) i j).im := by simp [Matrix.one_apply_ne hne]
    rw [him1, him2, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have h1 := le_trans (Complex.abs_im_le_norm _) (hentry j i)
    have h2 := le_trans (Complex.abs_im_le_norm _) (hentry i j)
    have htri := abs_add_le (((W.1 - 1) j i).im) (((W.1 - 1) i j).im)
    linarith

private noncomputable def quantScaled (K : ℕ) (hK : 1 ≤ K) (δ : ℝ) (x : ℝ) : Fin K :=
  ⟨min (K - 1) (Nat.floor ((x / δ + 1) * (K : ℝ) / 2)), by omega⟩

private theorem quantScaled_sq_sub_le {K : ℕ} (hK : 1 ≤ K) {δ x y : ℝ}
    (hδ : 0 < δ) (hx : |x| ≤ δ) (hy : |y| ≤ δ)
    (heq : quantScaled K hK δ x = quantScaled K hK δ y) :
    (x - y) ^ 2 ≤ 4 * δ ^ 2 / (K : ℝ) ^ 2 := by
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hδ_ne : δ ≠ 0 := ne_of_gt hδ
  have hx' : -1 ≤ x / δ ∧ x / δ ≤ 1 := by
    rcases abs_le.mp hx with ⟨h1, h2⟩
    exact ⟨by rw [le_div_iff₀ hδ]; linarith, by rw [div_le_iff₀ hδ]; linarith⟩
  have hy' : -1 ≤ y / δ ∧ y / δ ≤ 1 := by
    rcases abs_le.mp hy with ⟨h1, h2⟩
    exact ⟨by rw [le_div_iff₀ hδ]; linarith, by rw [div_le_iff₀ hδ]; linarith⟩
  let q1 : ℝ → Fin K := fun u => ⟨min (K - 1) (Nat.floor ((u + 1) * (K : ℝ) / 2)), by omega⟩
  have hq_int : ∀ {u : ℝ}, -1 ≤ u → u ≤ 1 →
      ((q1 u : ℕ) : ℝ) ≤ (u + 1) * (K : ℝ) / 2 ∧
        (u + 1) * (K : ℝ) / 2 ≤ ((q1 u : ℕ) : ℝ) + 1 := by
    intro u hu1 hu2
    set t : ℝ := (u + 1) * (K : ℝ) / 2
    have hu0 : 0 ≤ u + 1 := by linarith
    have ht0 : 0 ≤ t := by dsimp only [t]; positivity
    dsimp only [q1]
    rcases le_total (Nat.floor t) (K - 1) with hle | hge
    · rw [min_eq_right hle]
      exact ⟨Nat.floor_le ht0, le_of_lt (Nat.lt_floor_add_one t)⟩
    · rw [min_eq_left hge]
      have hK1 : ((K - 1 : ℕ) : ℝ) = (K : ℝ) - 1 := by rw [Nat.cast_sub hK]; simp
      have hfl_ge : ((K - 1 : ℕ) : ℝ) ≤ (Nat.floor t : ℝ) := by exact_mod_cast hge
      rw [hK1] at hfl_ge ⊢
      have hfl_le : (Nat.floor t : ℝ) ≤ t := Nat.floor_le ht0
      have htK : t ≤ (K : ℝ) := by
        dsimp only [t]; rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]; nlinarith
      constructor <;> linarith
  have hqx := hq_int hx'.1 hx'.2
  have hqy := hq_int hy'.1 hy'.2
  have hq_eq : q1 (x / δ) = q1 (y / δ) := heq
  rw [hq_eq] at hqx
  have hd1 : -1 ≤ (x / δ - y / δ) * (K : ℝ) / 2 := by
    have : (x / δ + 1) * (K : ℝ) / 2 - (y / δ + 1) * (K : ℝ) / 2 =
        (x / δ - y / δ) * (K : ℝ) / 2 := by ring
    linarith
  have hd2 : (x / δ - y / δ) * (K : ℝ) / 2 ≤ 1 := by
    have : (x / δ + 1) * (K : ℝ) / 2 - (y / δ + 1) * (K : ℝ) / 2 =
        (x / δ - y / δ) * (K : ℝ) / 2 := by ring
    linarith
  have hsq : ((x / δ - y / δ) * (K : ℝ)) ^ 2 ≤ 4 := by nlinarith
  have hmul : ((x - y) * (K : ℝ)) ^ 2 ≤ 4 * δ ^ 2 := by
    have hrew : (x - y) * (K : ℝ) = δ * ((x / δ - y / δ) * (K : ℝ)) := by
      field_simp [hδ_ne]
    rw [hrew, mul_pow]
    nlinarith [sq_nonneg δ]
  rw [le_div_iff₀ (pow_pos hKr_pos 2), ← mul_pow]
  exact hmul

private theorem antiHermPart_entry_norm_sq {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) (i j : Fin N) :
    ‖((((1 / 2 : ℝ) : ℂ) • (M - Mᴴ)) i j)‖ ^ 2 =
      (((M i j).re - (M j i).re) / 2) ^ 2 + (((M i j).im + (M j i).im) / 2) ^ 2 := by
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.conjTranspose_apply, smul_eq_mul]
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem unitary_hermPart_frobNormSq_le {N : ℕ} {W g : SUN N} {δ₀ : ℝ}
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4)
    (hW : frobNormSq (W.1 - 1) ≤ δ₀ ^ 2) (hg : frobNormSq (g.1 - 1) ≤ δ₀ ^ 2) :
    frobNormSq (((1 / 2 : ℝ) : ℂ) • ((W.1 - g.1) + (W.1 - g.1)ᴴ)) ≤
      (1 / 16 : ℝ) * frobNormSq (W.1 - g.1) := by
  let M : Matrix (Fin N) (Fin N) ℂ := W.1 - g.1
  let Z₁ : Matrix (Fin N) (Fin N) ℂ := W.1 - 1
  let Z₂ : Matrix (Fin N) (Fin N) ℂ := g.1 - 1
  have hWU : W.1ᴴ * W.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
  have hgU : g.1ᴴ * g.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp g.2).1
  have hZ₁_id : Z₁ + Z₁ᴴ = -(Z₁ᴴ * Z₁) := by
    have hprod : Z₁ᴴ * Z₁ = W.1ᴴ * W.1 - W.1ᴴ - W.1 + 1 := by
      dsimp only [Z₁]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [hprod, hWU]
    dsimp only [Z₁]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    abel
  have hZ₂_id : Z₂ + Z₂ᴴ = -(Z₂ᴴ * Z₂) := by
    have hprod : Z₂ᴴ * Z₂ = g.1ᴴ * g.1 - g.1ᴴ - g.1 + 1 := by
      dsimp only [Z₂]
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
        Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul]
      abel
    rw [hprod, hgU]
    dsimp only [Z₂]
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    abel
  have hMZ : M = Z₁ - Z₂ := by dsimp only [M, Z₁, Z₂]; abel
  have hMMh : M + Mᴴ = -(Z₁ᴴ * M + Mᴴ * Z₂) := by
    have hMh : Mᴴ = Z₁ᴴ - Z₂ᴴ := by
      calc Mᴴ = (Z₁ - Z₂)ᴴ := congrArg Matrix.conjTranspose hMZ
        _ = Z₁ᴴ - Z₂ᴴ := Matrix.conjTranspose_sub Z₁ Z₂
    have h1 : M + Mᴴ = (Z₁ + Z₁ᴴ) - (Z₂ + Z₂ᴴ) := by
      rw [hMh, hMZ]; abel
    have h2 : Z₁ᴴ * M + Mᴴ * Z₂ = Z₁ᴴ * Z₁ - Z₂ᴴ * Z₂ := by
      rw [hMh, hMZ, Matrix.mul_sub, Matrix.sub_mul]
      abel
    rw [h1, hZ₁_id, hZ₂_id, h2]
    abel
  let S : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℝ) : ℂ) • (M + Mᴴ)
  have h4S : 4 * frobNormSq S = frobNormSq (M + Mᴴ) := by
    unfold frobNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [S]
    simp only [Matrix.smul_apply, smul_eq_mul, norm_mul]
    have hhalf : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    ring
  have hquad : frobNormSq (M + Mᴴ) ≤ 4 * δ₀ ^ 2 * frobNormSq M := by
    rw [hMMh, frobNormSq_neg]
    refine le_trans (frobNormSq_add_le (Z₁ᴴ * M) (Mᴴ * Z₂)) ?_
    have h1 : frobNormSq (Z₁ᴴ * M) ≤ δ₀ ^ 2 * frobNormSq M := by
      refine le_trans (frobNormSq_mul_le Z₁ᴴ M) ?_
      rw [frobNormSq_conjTranspose]
      exact mul_le_mul_of_nonneg_right hW (frobNormSq_nonneg M)
    have h2 : frobNormSq (Mᴴ * Z₂) ≤ frobNormSq M * δ₀ ^ 2 := by
      refine le_trans (frobNormSq_mul_le Mᴴ Z₂) ?_
      rw [frobNormSq_conjTranspose]
      exact mul_le_mul_of_nonneg_left hg (frobNormSq_nonneg M)
    linarith
  have hδ_sq_le : δ₀ ^ 2 ≤ 1 / 16 := by nlinarith
  have hM_nn : 0 ≤ frobNormSq M := frobNormSq_nonneg M
  change frobNormSq S ≤ (1 / 16 : ℝ) * frobNormSq M
  nlinarith

private theorem frobNormSq_sub_le_of_sunChartCoord_sq {N : ℕ} [NeZero N]
    {W g : SUN N} {δ₀ ε : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 4) (hε : 0 ≤ ε)
    (hCdet : ((N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2) * (2 : ℝ) ^ N) * δ₀ ≤ 1 / 4)
    (hW : frobNormSq (W.1 - 1) ≤ δ₀ ^ 2) (hg : frobNormSq (g.1 - 1) ≤ δ₀ ^ 2)
    (hcoord : ∀ c : SUNLieCoord N, (sunChartCoord W c - sunChartCoord g c) ^ 2 ≤ ε ^ 2) :
    frobNormSq (W.1 - g.1) ≤ 16 * (N : ℝ) ^ 2 * ε ^ 2 := by
  let M : Matrix (Fin N) (Fin N) ℂ := W.1 - g.1
  set Δ : ℝ := Real.sqrt (frobNormSq M)
  have hM_sq : Δ ^ 2 = frobNormSq M := Real.sq_sqrt (frobNormSq_nonneg M)
  let S : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℝ) : ℂ) • (M + Mᴴ)
  let A : Matrix (Fin N) (Fin N) ℂ := ((1 / 2 : ℝ) : ℂ) • (M - Mᴴ)
  have hMSA : M = S + A := by
    ext i j
    simp only [S, A, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast; ring
  have hS_frob : frobNormSq S ≤ (1 / 16 : ℝ) * frobNormSq M :=
    unitary_hermPart_frobNormSq_le hδ₀_pos hδ₀_le hW hg
  have hA_nonlast : ∀ i j : Fin N, (i, j) ≠ (lastFin N, lastFin N) →
      ‖A i j‖ ^ 2 ≤ 2 * ε ^ 2 := by
    intro i j hne_last
    rw [antiHermPart_entry_norm_sq M i j]
    by_cases hij : i = j
    · subst hij
      let c : SUNLieCoord N := ⟨(i, i), hne_last⟩
      have hc : sunChartCoord W c - sunChartCoord g c = (M i i).im := by
        dsimp only [sunChartCoord, c, M]; simp
      have hsq := hcoord c
      rw [hc] at hsq
      have h0 : (((M i i).re - (M i i).re) / 2) ^ 2 + (((M i i).im + (M i i).im) / 2) ^ 2 =
          (M i i).im ^ 2 := by ring
      rw [h0]; nlinarith [sq_nonneg ε]
    · by_cases hlt : i < j
      · have hji_ne : (j, i) ≠ (lastFin N, lastFin N) := fun h =>
          hij ((Prod.mk.inj h).2.trans (Prod.mk.inj h).1.symm)
        let c₁ : SUNLieCoord N := ⟨(i, j), hne_last⟩
        let c₂ : SUNLieCoord N := ⟨(j, i), hji_ne⟩
        have hc₁ : sunChartCoord W c₁ - sunChartCoord g c₁ = ((M i j).re - (M j i).re) / 2 := by
          dsimp only [sunChartCoord, c₁, M]; simp [hij, hlt]; ring
        have hc₂ : sunChartCoord W c₂ - sunChartCoord g c₂ = ((M i j).im + (M j i).im) / 2 := by
          have hnlt : ¬ (j < i) := not_lt_of_gt hlt
          dsimp only [sunChartCoord, c₂, M]; simp [Ne.symm hij, hnlt]; ring
        have h1 := hcoord c₁; rw [hc₁] at h1
        have h2 := hcoord c₂; rw [hc₂] at h2
        linarith
      · have hgt : j < i := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij)
        have hji_ne : (j, i) ≠ (lastFin N, lastFin N) := fun h =>
          hij ((Prod.mk.inj h).2.trans (Prod.mk.inj h).1.symm)
        let c₁ : SUNLieCoord N := ⟨(j, i), hji_ne⟩
        let c₂ : SUNLieCoord N := ⟨(i, j), hne_last⟩
        have hc₁ : sunChartCoord W c₁ - sunChartCoord g c₁ = ((M j i).re - (M i j).re) / 2 := by
          dsimp only [sunChartCoord, c₁, M]; simp [ne_of_lt hgt, hgt]; ring
        have hc₂ : sunChartCoord W c₂ - sunChartCoord g c₂ = ((M j i).im + (M i j).im) / 2 := by
          dsimp only [sunChartCoord, c₂, M]; simp [hij, hlt]; ring
        have h1 := hcoord c₁; rw [hc₁] at h1
        have h2 := hcoord c₂; rw [hc₂] at h2
        have hsym : (((M i j).re - (M j i).re) / 2) ^ 2 + (((M i j).im + (M j i).im) / 2) ^ 2 =
            (((M j i).re - (M i j).re) / 2) ^ 2 + (((M j i).im + (M i j).im) / 2) ^ 2 := by ring
        rw [hsym]; linarith
  have hA_last : ‖A (lastFin N) (lastFin N)‖ ^ 2 ≤
      (1 / 8 : ℝ) * frobNormSq M + 2 * (N : ℝ) ^ 2 * ε ^ 2 := by
    rw [antiHermPart_entry_norm_sq M (lastFin N) (lastFin N)]
    have h0 : (((M (lastFin N) (lastFin N)).re - (M (lastFin N) (lastFin N)).re) / 2) ^ 2 +
        (((M (lastFin N) (lastFin N)).im + (M (lastFin N) (lastFin N)).im) / 2) ^ 2 =
        (M (lastFin N) (lastFin N)).im ^ 2 := by ring
    rw [h0]
    have htr_im : (M.trace).im =
        (M (lastFin N) (lastFin N)).im +
          ∑ i ∈ Finset.univ.erase (lastFin N), (M i i).im := by
      have htr : (M.trace).im = ∑ i : Fin N, (M i i).im :=
        map_sum Complex.imAddGroupHom (fun i : Fin N => M i i) Finset.univ
      rw [htr, ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastFin N))]
    have htr_bd : |(M.trace).im| ≤ (1 / 4 : ℝ) * Δ := by
      have h1 := norm_trace_sub_le_of_mem_sunFrobBall (le_of_lt hδ₀_pos)
        (by linarith) hW hg
      have h2 : |(M.trace).im| ≤ ‖(W.1 - g.1).trace‖ := Complex.abs_im_le_norm _
      have hΔ_nn : 0 ≤ Δ := Real.sqrt_nonneg _
      nlinarith
    have hsum_bd : |∑ i ∈ Finset.univ.erase (lastFin N), (M i i).im| ≤ (N : ℝ) * ε := by
      calc |∑ i ∈ Finset.univ.erase (lastFin N), (M i i).im|
          ≤ ∑ i ∈ Finset.univ.erase (lastFin N), |(M i i).im| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i ∈ Finset.univ.erase (lastFin N), ε := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi_ne : i ≠ lastFin N := (Finset.mem_erase.mp hi).1
            let c : SUNLieCoord N := ⟨(i, i), fun h => hi_ne (congrArg Prod.fst h)⟩
            have hc : sunChartCoord W c - sunChartCoord g c = (M i i).im := by
              dsimp only [sunChartCoord, c, M]; simp
            have hsq := hcoord c
            rw [hc] at hsq
            exact abs_le.mpr (abs_le_of_sq_le_sq' hsq hε)
        _ = ((Finset.univ.erase (lastFin N)).card : ℝ) * ε := by simp
        _ ≤ (N : ℝ) * ε := by
            refine mul_le_mul_of_nonneg_right ?_ hε
            have hle : (Finset.univ.erase (lastFin N)).card ≤ N := by
              calc (Finset.univ.erase (lastFin N)).card
                  ≤ (Finset.univ : Finset (Fin N)).card :=
                    Finset.card_le_card (Finset.erase_subset _ _)
                _ = N := Fintype.card_fin N
            exact_mod_cast hle
    have hlast_abs : |(M (lastFin N) (lastFin N)).im| ≤ (1 / 4 : ℝ) * Δ + (N : ℝ) * ε := by
      have heq : (M (lastFin N) (lastFin N)).im =
          (M.trace).im - ∑ i ∈ Finset.univ.erase (lastFin N), (M i i).im := by linarith [htr_im]
      rw [heq]
      have htri := abs_sub ((M.trace).im) (∑ i ∈ Finset.univ.erase (lastFin N), (M i i).im)
      linarith
    have hsq1 : (M (lastFin N) (lastFin N)).im ^ 2 ≤ ((1 / 4 : ℝ) * Δ + (N : ℝ) * ε) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hlast_abs 2
    have hsq2 : ((1 / 4 : ℝ) * Δ + (N : ℝ) * ε) ^ 2 ≤
        (1 / 8 : ℝ) * Δ ^ 2 + 2 * (N : ℝ) ^ 2 * ε ^ 2 := by
      nlinarith [sq_nonneg ((1 / 4 : ℝ) * Δ - (N : ℝ) * ε)]
    rw [hM_sq] at hsq2
    exact le_trans hsq1 hsq2
  have hA_frob : frobNormSq A ≤ (1 / 8 : ℝ) * frobNormSq M + 4 * (N : ℝ) ^ 2 * ε ^ 2 := by
    let Eset : Finset (Fin N × Fin N) :=
      (Finset.univ : Finset (Fin N × Fin N)).erase (lastFin N, lastFin N)
    have hsum_all : frobNormSq A =
        ‖A (lastFin N) (lastFin N)‖ ^ 2 + ∑ p ∈ Eset, ‖A p.1 p.2‖ ^ 2 := by
      unfold frobNormSq
      rw [← Fintype.sum_prod_type (f := fun p : Fin N × Fin N => ‖A p.1 p.2‖ ^ 2),
        ← Finset.add_sum_erase _ _ (Finset.mem_univ (lastFin N, lastFin N))]
    rw [hsum_all]
    have hrest : (∑ p ∈ Eset, ‖A p.1 p.2‖ ^ 2) ≤ 2 * (N : ℝ) ^ 2 * ε ^ 2 := by
      calc (∑ p ∈ Eset, ‖A p.1 p.2‖ ^ 2)
          ≤ ∑ _p ∈ Eset, (2 * ε ^ 2) :=
            Finset.sum_le_sum fun p hp => hA_nonlast p.1 p.2 (Finset.mem_erase.mp hp).1
        _ = (Eset.card : ℝ) * (2 * ε ^ 2) := by simp
        _ ≤ ((N : ℝ) ^ 2) * (2 * ε ^ 2) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            have hle : Eset.card ≤ N ^ 2 := by
              calc Eset.card ≤ (Finset.univ : Finset (Fin N × Fin N)).card :=
                    Finset.card_le_card (Finset.erase_subset _ _)
                _ = N ^ 2 := by simp [Fintype.card_prod, Fintype.card_fin, sq]
            exact_mod_cast hle
        _ = 2 * (N : ℝ) ^ 2 * ε ^ 2 := by ring
    linarith
  have hM_comb : frobNormSq M ≤ 2 * (frobNormSq S + frobNormSq A) := by
    conv_lhs => rw [hMSA]
    exact frobNormSq_add_le S A
  have h64 : (64 / 5 : ℝ) * ((N : ℝ) ^ 2 * ε ^ 2) ≤ 16 * ((N : ℝ) ^ 2 * ε ^ 2) :=
    mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

/-- Reference chart radius denominator `K₀(N) = 16 N · N! · (N² + 2) · 2^N` on `SU(N)`. -/
def sunLieChartDenom (N : ℕ) : ℕ :=
  16 * N * N.factorial * (N ^ 2 + 2) * 2 ^ N

/-- Reference Haar Frobenius-ball lower-bound prefactor `v₀(N) = (K₀(N)^{2 N²})⁻¹ > 0`. -/
noncomputable def sunLieChartBaseVol (N : ℕ) : ℝ :=
  (((sunLieChartDenom N : ℝ) ^ (2 * N ^ 2))⁻¹)

/-- **Constructive `(N² - 1)`-Dimensional `SU(N)` Haar Frobenius-Ball Volume Lower Bound**:
For every `N ≥ 1` and every grid resolution `K ≥ 1`,
`sunLieChartBaseVol N * ((K : ℝ) ^ (N ^ 2 - 1))⁻¹ ≤ (sunHaar N).real (sunFrobBall N (512 * N⁴ / (K₀(N)² * K²)))`. -/
theorem sunFrobBall_measureReal_ge_lieDim {N : ℕ} (hN : 1 ≤ N) {K : ℕ} (hK : 1 ≤ K) :
    let K₀ := sunLieChartDenom N
    sunLieChartBaseVol N * (((K : ℝ) ^ (N ^ 2 - 1))⁻¹) ≤
      (sunHaar N).real
        (sunFrobBall N (512 * (N : ℝ) ^ 4 / ((K₀ : ℝ) ^ 2 * (K : ℝ) ^ 2))) := by
  have : NeZero N := ⟨by omega⟩
  intro K₀
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK₀_pos_nat : 1 ≤ K₀ := by
    dsimp only [K₀, sunLieChartDenom]
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos N)) (by omega))
      (Nat.two_pow_pos N)
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set δ₀ : ℝ := Real.sqrt 8 * (N : ℝ) / (K₀ : ℝ)
  have hδ₀_pos : 0 < δ₀ := by dsimp only [δ₀]; positivity
  have hδ₀_sq : δ₀ ^ 2 = 8 * (N : ℝ) ^ 2 / (K₀ : ℝ) ^ 2 := by
    dsimp only [δ₀]
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 8)]
  have hCdet_δ₀ : ((N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2) * (2 : ℝ) ^ N) * δ₀ ≤ 1 / 4 := by
    dsimp only [δ₀, K₀, sunLieChartDenom]
    have hs8 : Real.sqrt 8 ≤ 4 := by rw [Real.sqrt_le_iff]; norm_num
    push_cast
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have hpos_fac : (0 : ℝ) < (N : ℝ) * (N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2) * (2 : ℝ) ^ N := by
      positivity
    nlinarith
  have hδ₀_le_quarter : δ₀ ≤ 1 / 4 := by
    have hf : (1 : ℝ) ≤ (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    have hp : (1 : ℝ) ≤ (2 : ℝ) ^ N := by exact_mod_cast (Nat.one_le_two_pow (n := N))
    have hn : (1 : ℝ) ≤ (N : ℝ) ^ 2 + 2 := by nlinarith
    have hC1 : (1 : ℝ) ≤ (N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2) * (2 : ℝ) ^ N := by
      have h12 : (1 : ℝ) ≤ (N.factorial : ℝ) * ((N : ℝ) ^ 2 + 2) := one_le_mul_of_one_le_of_one_le hf hn
      exact one_le_mul_of_one_le_of_one_le h12 hp
    nlinarith
  set B₀ : Set (SUN N) := sunFrobBall N (δ₀ ^ 2)
  have hB₀_vol : sunLieChartBaseVol N ≤ (sunHaar N).real B₀ := by
    dsimp only [B₀, sunLieChartBaseVol]
    rw [hδ₀_sq]
    exact sunFrobBall_measureReal_ge N hK₀_pos_nat
  set rSq : ℝ := 64 * (N : ℝ) ^ 2 * δ₀ ^ 2 / (K : ℝ) ^ 2
  have hrSq_eq : rSq = 512 * (N : ℝ) ^ 4 / ((K₀ : ℝ) ^ 2 * (K : ℝ) ^ 2) := by
    dsimp only [rSq]
    rw [hδ₀_sq]
    field_simp [ne_of_gt hK₀_pos, ne_of_gt hKr_pos]
    ring
  rw [← hrSq_eq]
  have hB_meas : MeasurableSet (sunFrobBall N rSq) := by
    have hcont : Continuous (fun W : SUN N => frobNormSq (W.1 - 1)) := by
      unfold frobNormSq
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hm : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i j) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M i j)
        exact (continuous_apply j).comp (continuous_apply i)
      exact (((hm.comp continuous_subtype_val).sub continuous_const).norm).pow 2
    exact (isClosed_le hcont continuous_const).measurableSet
  let Cell := SUNLieCoord N → Fin K
  let Φ : SUN N → Cell := fun W c => quantScaled K hK δ₀ (sunChartCoord W c)
  have hcell_le : ∀ cell : Cell,
      (sunHaar N) (B₀ ∩ (Φ ⁻¹' {cell})) ≤ (sunHaar N) (sunFrobBall N rSq) := by
    intro cell
    by_cases hne : (B₀ ∩ (Φ ⁻¹' {cell})).Nonempty
    · rcases hne with ⟨g, hgB₀, hgΦ⟩
      have hsub : B₀ ∩ (Φ ⁻¹' {cell}) ⊆
          (fun W : SUN N => g⁻¹ * W) ⁻¹' sunFrobBall N rSq := by
        intro W ⟨hWB₀, hWΦ⟩
        have hΦ_eq : Φ W = Φ g := by
          rw [Set.mem_preimage, Set.mem_singleton_iff] at hWΦ hgΦ
          exact hWΦ.trans hgΦ.symm
        change frobNormSq ((g⁻¹ * W).1 - 1) ≤ rSq
        have hUginv : (g⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
          (Matrix.mem_specialUnitaryGroup_iff.mp (g⁻¹).2).1
        have hfact : (g⁻¹ * W).1 - 1 = (g⁻¹).1 * (W.1 - g.1) := by
          have hmul : (g⁻¹).1 * g.1 = 1 := congrArg Subtype.val (inv_mul_cancel g)
          change (g⁻¹).1 * W.1 - 1 = (g⁻¹).1 * (W.1 - g.1)
          rw [Matrix.mul_sub, hmul]
        rw [hfact, frobNormSq_unitary_mul_left hUginv]
        have hstep := frobNormSq_sub_le_of_sunChartCoord_sq (ε := 2 * δ₀ / (K : ℝ))
          hδ₀_pos hδ₀_le_quarter (by positivity) hCdet_δ₀ hWB₀ hgB₀ (fun c => by
            have hq := quantScaled_sq_sub_le hK hδ₀_pos
              (abs_sunChartCoord_le (le_of_lt hδ₀_pos) hWB₀ c)
              (abs_sunChartCoord_le (le_of_lt hδ₀_pos) hgB₀ c)
              (congrFun hΦ_eq c)
            have hr : (2 * δ₀ / (K : ℝ)) ^ 2 = 4 * δ₀ ^ 2 / (K : ℝ) ^ 2 := by ring
            rwa [hr])
        have hr : 16 * (N : ℝ) ^ 2 * (2 * δ₀ / (K : ℝ)) ^ 2 = rSq := by
          dsimp only [rSq]; ring
        rwa [hr] at hstep
      have hleft : (sunHaar N) ((fun W : SUN N => g⁻¹ * W) ⁻¹' sunFrobBall N rSq) =
          (sunHaar N) (sunFrobBall N rSq) := by
        have hmeas_mul : Measurable (fun W : SUN N => g⁻¹ * W) :=
          (continuous_const.mul continuous_id).measurable
        rw [← Measure.map_apply hmeas_mul hB_meas,
          (instIsMulLeftInvariantSUNHaar N).map_mul_left_eq_self g⁻¹]
      exact (measure_mono hsub).trans (le_of_eq hleft)
    · simp [Set.not_nonempty_iff_eq_empty.mp hne]
  have hcover : B₀ = ⋃ cell : Cell, (B₀ ∩ (Φ ⁻¹' {cell})) := by
    ext W; simp
  have hB₀_le : (sunHaar N) B₀ ≤ (Fintype.card Cell : ENNReal) * (sunHaar N) (sunFrobBall N rSq) := by
    calc (sunHaar N) B₀
        = (sunHaar N) (⋃ cell : Cell, (B₀ ∩ (Φ ⁻¹' {cell}))) := congrArg (sunHaar N) hcover
      _ ≤ ∑ cell : Cell, (sunHaar N) (B₀ ∩ (Φ ⁻¹' {cell})) :=
          measure_iUnion_fintype_le (sunHaar N) _
      _ ≤ ∑ _cell : Cell, (sunHaar N) (sunFrobBall N rSq) :=
          Finset.sum_le_sum fun cell _ => hcell_le cell
      _ = (Fintype.card Cell : ENNReal) * (sunHaar N) (sunFrobBall N rSq) := by simp
  have hcard : Fintype.card Cell = K ^ (N ^ 2 - 1) := by
    change Fintype.card (SUNLieCoord N → Fin K) = K ^ (N ^ 2 - 1)
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_sunLieCoord]
  have hfinL : (sunHaar N) B₀ ≠ ⊤ := measure_ne_top (sunHaar N) _
  have hfinR : (Fintype.card Cell : ENNReal) * (sunHaar N) (sunFrobBall N rSq) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top (sunHaar N) _)
  have hreal := (ENNReal.toReal_le_toReal hfinL hfinR).mpr hB₀_le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast] at hreal
  rw [hcard, Nat.cast_pow] at hreal
  have hKpow_pos : (0 : ℝ) < (K : ℝ) ^ (N ^ 2 - 1) := pow_pos hKr_pos _
  have hdiv : (sunHaar N).real B₀ * (((K : ℝ) ^ (N ^ 2 - 1))⁻¹) ≤
      (sunHaar N).real (sunFrobBall N rSq) := by
    rw [mul_inv_le_iff₀ hKpow_pos, mul_comm]
    simpa [Measure.real] using hreal
  exact le_trans (mul_le_mul_of_nonneg_right hB₀_vol (by positivity)) hdiv

/-! ### Section 3: `(N² - 1)`-Dimensional `sunExp` Packing Upper Bound, Two-Sided Haar Ball Sandwich, and Single-Link Gaussian Haar Integral Upper Bound -/

/-- Full `N²`-component real Hermitian-basis coefficient vector extending `x : SUNLieCoord N → ℝ`
with the last diagonal entry chosen so that the matrix trace vanishes identically. -/
noncomputable def sunLieFullCoeff {N : ℕ} [NeZero N]
    (x : SUNLieCoord N → ℝ) (α : Fin N × Fin N) : ℝ :=
  if h : α ≠ (lastFin N, lastFin N) then x ⟨α, h⟩
  else -∑ c : SUNLieCoord N, if c.1.1 = c.1.2 then x c else 0

private theorem sunLieFullCoeff_of_ne {N : ℕ} [NeZero N]
    (x : SUNLieCoord N → ℝ) {α : Fin N × Fin N} (h : α ≠ (lastFin N, lastFin N)) :
    sunLieFullCoeff x α = x ⟨α, h⟩ := by
  unfold sunLieFullCoeff
  split_ifs
  rfl

theorem sunLieFullCoeff_sub {N : ℕ} [NeZero N]
    (x y : SUNLieCoord N → ℝ) (α : Fin N × Fin N) :
    sunLieFullCoeff (x - y) α = sunLieFullCoeff x α - sunLieFullCoeff y α := by
  unfold sunLieFullCoeff
  split_ifs with h
  · rfl
  · simp only [Pi.sub_apply]
    have hsum :
        (∑ c : SUNLieCoord N, if c.1.1 = c.1.2 then x c - y c else 0) =
          (∑ c : SUNLieCoord N, if c.1.1 = c.1.2 then x c else 0) -
            (∑ c : SUNLieCoord N, if c.1.1 = c.1.2 then y c else 0) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      split_ifs <;> ring
    rw [hsum]; ring

/-- Traceless Hermitian `N × N` matrix parameterized by `(N² - 1)` real Lie coordinates. -/
noncomputable def sunLieMat {N : ℕ} [NeZero N]
    (x : SUNLieCoord N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  ∑ α : Fin N × Fin N, (sunLieFullCoeff x α : ℂ) • TruthMines.Core.hermitianBasis N α

theorem sunLieMat_sub {N : ℕ} [NeZero N] (x y : SUNLieCoord N → ℝ) :
    sunLieMat x - sunLieMat y = sunLieMat (x - y) := by
  unfold sunLieMat
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [sunLieFullCoeff_sub, Complex.ofReal_sub, sub_smul]

theorem sunLieMat_isHermitian {N : ℕ} [NeZero N] (x : SUNLieCoord N → ℝ) :
    (sunLieMat x).IsHermitian := by
  unfold sunLieMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
    (TruthMines.Core.hermitianBasis_isHermitian N α).eq]

theorem sunLieMat_trace_eq_zero {N : ℕ} [NeZero N] (x : SUNLieCoord N → ℝ) :
    (sunLieMat x).trace = 0 := by
  unfold sunLieMat
  rw [Matrix.trace_sum]
  have hterm : ∀ α : Fin N × Fin N,
      ((sunLieFullCoeff x α : ℂ) • TruthMines.Core.hermitianBasis N α).trace =
        if α.1 = α.2 then (sunLieFullCoeff x α : ℂ) else 0 := by
    intro α
    rw [Matrix.trace_smul, trace_hermitianBasis, smul_eq_mul]
    split_ifs <;> ring
  simp_rw [hterm]
  let m : Fin N × Fin N := (lastFin N, lastFin N)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  have hm_diag : m.1 = m.2 := rfl
  have hm_val : sunLieFullCoeff x m =
      -∑ c : SUNLieCoord N, if c.1.1 = c.1.2 then x c else 0 := by
    unfold sunLieFullCoeff; simp [m]
  let e : SUNLieCoord N ≃ { α // α ∈ Finset.univ.erase m } :=
    { toFun := fun c => ⟨c.1, Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩⟩
      invFun := fun a => ⟨a.1, (Finset.mem_erase.mp a.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have herase :
      (∑ α ∈ Finset.univ.erase m, if α.1 = α.2 then (sunLieFullCoeff x α : ℂ) else 0) =
        ∑ c : SUNLieCoord N, if c.1.1 = c.1.2 then (x c : ℂ) else 0 := by
    rw [← Finset.sum_coe_sort (Finset.univ.erase m)]
    refine Fintype.sum_equiv e.symm _ _ fun a => ?_
    have hne : a.1 ≠ (lastFin N, lastFin N) := (Finset.mem_erase.mp a.2).1
    dsimp only [e]
    rw [sunLieFullCoeff_of_ne x hne]
    rfl
  rw [ite_eq_left_iff.mpr (fun h => (h hm_diag).elim), hm_val, herase,
    Complex.ofReal_neg, Complex.ofReal_sum]
  have hcast :
      (∑ c : SUNLieCoord N, ((if c.1.1 = c.1.2 then x c else 0 : ℝ) : ℂ)) =
        ∑ c : SUNLieCoord N, if c.1.1 = c.1.2 then (x c : ℂ) else 0 := by
    refine Finset.sum_congr rfl fun c _ => ?_
    split_ifs <;> simp
  rw [hcast]
  ring

private theorem frobNormSq_eq_re_hsInner {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq M = (TruthMines.Core.hsInner M M).re := by
  unfold frobNormSq
  rw [TruthMines.Core.hsInner_eq_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem frobNormSq_sunLieMat_bounds {N : ℕ} [NeZero N] (x : SUNLieCoord N → ℝ) :
    (∑ c : SUNLieCoord N, (x c) ^ 2) ≤ frobNormSq (sunLieMat x) ∧
      frobNormSq (sunLieMat x) ≤ ((N : ℝ) ^ 2 + 1) * ∑ c : SUNLieCoord N, (x c) ^ 2 := by
  have hparseval : frobNormSq (sunLieMat x) =
      ∑ α : Fin N × Fin N, (sunLieFullCoeff x α) ^ 2 := by
    rw [frobNormSq_eq_re_hsInner]
    have hhs : TruthMines.Core.hsInner (sunLieMat x) (sunLieMat x) =
        ((∑ α : Fin N × Fin N, (sunLieFullCoeff x α) ^ 2 : ℝ) : ℂ) := by
      unfold sunLieMat TruthMines.Core.hsInner
      rw [Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum]
      have houter : ∀ α : Fin N × Fin N,
          (((sunLieFullCoeff x α : ℂ) • TruthMines.Core.hermitianBasis N α)ᴴ *
            ∑ β : Fin N × Fin N,
              (sunLieFullCoeff x β : ℂ) • TruthMines.Core.hermitianBasis N β).trace =
          ((sunLieFullCoeff x α) ^ 2 : ℝ) := by
        intro α
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.mul_sum, Matrix.trace_sum]
        have hinner : ∀ β : Fin N × Fin N,
            (((sunLieFullCoeff x α : ℂ) • (TruthMines.Core.hermitianBasis N α)ᴴ) *
              ((sunLieFullCoeff x β : ℂ) • TruthMines.Core.hermitianBasis N β)).trace =
            if α = β then (((sunLieFullCoeff x α) ^ 2 : ℝ) : ℂ) else 0 := by
          intro β
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul]
          change ((sunLieFullCoeff x α : ℂ) * (sunLieFullCoeff x β : ℂ)) *
              TruthMines.Core.hsInner (TruthMines.Core.hermitianBasis N α)
                (TruthMines.Core.hermitianBasis N β) = _
          rw [TruthMines.Core.hsInner_hermitianBasis]
          split_ifs with h
          · subst h; push_cast; ring
          · ring
        simp_rw [hinner]
        simp
      simp_rw [houter]
      push_cast
      rfl
    rw [hhs, Complex.ofReal_re]
  rw [hparseval]
  let m : Fin N × Fin N := (lastFin N, lastFin N)
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m)]
  let e : SUNLieCoord N ≃ { α // α ∈ Finset.univ.erase m } :=
    { toFun := fun c => ⟨c.1, Finset.mem_erase.mpr ⟨c.2, Finset.mem_univ _⟩⟩
      invFun := fun a => ⟨a.1, (Finset.mem_erase.mp a.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have herase : (∑ α ∈ Finset.univ.erase m, (sunLieFullCoeff x α) ^ 2) =
      ∑ c : SUNLieCoord N, (x c) ^ 2 := by
    rw [← Finset.sum_coe_sort (Finset.univ.erase m)]
    refine Fintype.sum_equiv e.symm _ _ fun a => ?_
    have hne : a.1 ≠ (lastFin N, lastFin N) := (Finset.mem_erase.mp a.2).1
    dsimp only [e]
    rw [sunLieFullCoeff_of_ne x hne]
    rfl
  rw [herase]
  refine ⟨by linarith [sq_nonneg (sunLieFullCoeff x m)], ?_⟩
  have hm_sq : (sunLieFullCoeff x m) ^ 2 ≤
      (N : ℝ) ^ 2 * ∑ c : SUNLieCoord N, (x c) ^ 2 := by
    have hm_val : sunLieFullCoeff x m =
        -∑ c : SUNLieCoord N, if c.1.1 = c.1.2 then x c else 0 := by
      unfold sunLieFullCoeff; simp [m]
    rw [hm_val, neg_sq]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (SUNLieCoord N))
      (fun _ => (1 : ℝ)) (fun c => if c.1.1 = c.1.2 then x c else 0)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
    have hcard_le : (Fintype.card (SUNLieCoord N) : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [card_sunLieCoord]
      exact_mod_cast Nat.sub_le (N ^ 2) 1
    have hterm_le : (∑ c : SUNLieCoord N, (if c.1.1 = c.1.2 then x c else 0) ^ 2) ≤
        ∑ c : SUNLieCoord N, (x c) ^ 2 := by
      refine Finset.sum_le_sum fun c _ => ?_
      split_ifs
      · exact le_rfl
      · simp [sq_nonneg]
    calc (∑ c : SUNLieCoord N, if c.1.1 = c.1.2 then x c else 0) ^ 2
        ≤ (Fintype.card (SUNLieCoord N) : ℝ) *
            ∑ c : SUNLieCoord N, (if c.1.1 = c.1.2 then x c else 0) ^ 2 := hcs
      _ ≤ (N : ℝ) ^ 2 * ∑ c : SUNLieCoord N, (x c) ^ 2 :=
          mul_le_mul hcard_le hterm_le
            (Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
  nlinarith

private theorem frobNormSq_I_smul {N : ℕ} (M : Matrix (Fin N) (Fin N) ℂ) :
    frobNormSq (Complex.I • M) = frobNormSq M := by
  unfold frobNormSq
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [Matrix.smul_apply]

private theorem unitaryExp_comm_I_smul {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    TruthMines.Core.unitaryExp B t * (Complex.I • B) =
      (Complex.I • B) * TruthMines.Core.unitaryExp B t := by
  ext i j
  have hL : HasDerivAt (fun s : ℝ => (TruthMines.Core.unitaryExp B t *
      TruthMines.Core.unitaryExp B s) i j)
      ((TruthMines.Core.unitaryExp B t * (Complex.I • B)) i j) 0 := by
    have h := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry
      (TruthMines.Core.unitaryExp B t) B i j 0
    simpa [TruthMines.Core.unitaryExpCurve, TruthMines.Core.unitaryExp_zero] using h
  have hR : HasDerivAt (fun s : ℝ => (TruthMines.Core.unitaryExp B s *
      TruthMines.Core.unitaryExp B t) i j)
      (((Complex.I • B) * TruthMines.Core.unitaryExp B t) i j) 0 := by
    have hfn : (fun s : ℝ => (TruthMines.Core.unitaryExp B s *
        TruthMines.Core.unitaryExp B t) i j) =
        fun s : ℝ => ∑ k : Fin N, TruthMines.Core.unitaryExp B s i k *
          TruthMines.Core.unitaryExp B t k j := by
      funext s; simp [Matrix.mul_apply]
    rw [hfn]
    have hsum : HasDerivAt
        (fun s : ℝ => ∑ k : Fin N, TruthMines.Core.unitaryExp B s i k *
          TruthMines.Core.unitaryExp B t k j)
        (∑ k : Fin N, (Complex.I • B) i k * TruthMines.Core.unitaryExp B t k j) 0 := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      have hd := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B i k 0
      simp only [TruthMines.Core.unitaryExpCurve, Matrix.one_mul,
        TruthMines.Core.unitaryExp_zero] at hd
      exact hd.mul_const (TruthMines.Core.unitaryExp B t k j)
    simpa [Matrix.mul_apply] using hsum
  have heq : (fun s : ℝ => (TruthMines.Core.unitaryExp B t *
      TruthMines.Core.unitaryExp B s) i j) =
      fun s : ℝ => (TruthMines.Core.unitaryExp B s *
        TruthMines.Core.unitaryExp B t) i j := by
    funext s
    rw [← TruthMines.Core.unitaryExp_add, ← TruthMines.Core.unitaryExp_add, add_comm]
  rw [heq] at hL
  exact hL.unique hR

private theorem unitaryExp_neg_eq {N : ℕ} (B : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) :
    TruthMines.Core.unitaryExp B (-t) = TruthMines.Core.unitaryExp (-B) t := by
  unfold TruthMines.Core.unitaryExp
  congr 1
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

private theorem frobNormSq_unitaryExp_sub_one_le {N : ℕ}
    {B : Matrix (Fin N) (Fin N) ℂ} (hB : B.IsHermitian) {t : ℝ} (ht : 0 ≤ t) :
    frobNormSq (TruthMines.Core.unitaryExp B t - 1) ≤ (N : ℝ) ^ 2 * t ^ 2 * frobNormSq B := by
  have hB0 : 0 ≤ frobNormSq B := frobNormSq_nonneg B
  set M : ℝ := Real.sqrt (frobNormSq B)
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  have hentry : ∀ i j : Fin N,
      ‖(TruthMines.Core.unitaryExp B t - 1) i j‖ ≤ M * t := by
    intro i j
    let f : ℝ → ℂ := fun s => TruthMines.Core.unitaryExp B s i j
    let f' : ℝ → ℂ := fun s => (TruthMines.Core.unitaryExp B s * (Complex.I • B)) i j
    have hf : ∀ s ∈ Set.Icc (0 : ℝ) t, HasDerivWithinAt f (f' s) (Set.Icc 0 t) s := by
      intro s _
      have hd := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B i j s
      simp only [TruthMines.Core.unitaryExpCurve, Matrix.one_mul] at hd
      exact hd.hasDerivWithinAt
    have hbd : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖f' s‖ ≤ M := by
      intro s _
      dsimp only [f']
      have hU : TruthMines.Core.unitaryExp B s ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        TruthMines.Core.unitaryExp_mem_unitaryGroup hB s
      calc ‖(TruthMines.Core.unitaryExp B s * (Complex.I • B)) i j‖
          ≤ Real.sqrt (frobNormSq (TruthMines.Core.unitaryExp B s * (Complex.I • B))) :=
            entry_norm_le_sqrt_frobNormSq _ i j
        _ = M := by
            rw [frobNormSq_unitary_mul_left hU, frobNormSq_I_smul]
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hf hbd
      (convex_Icc 0 t) ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩
    have hf0 : f 0 = (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
      dsimp only [f]; rw [TruthMines.Core.unitaryExp_zero]
    rw [hf0, sub_zero, Real.norm_of_nonneg ht] at hmvt
    simpa [f, Matrix.sub_apply] using hmvt
  unfold frobNormSq
  calc (∑ i : Fin N, ∑ j : Fin N, ‖(TruthMines.Core.unitaryExp B t - 1) i j‖ ^ 2)
      ≤ ∑ _i : Fin N, ∑ _j : Fin N, (M * t) ^ 2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          pow_le_pow_left₀ (norm_nonneg _) (hentry i j) 2
    _ = (N : ℝ) ^ 2 * t ^ 2 * frobNormSq B := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [mul_pow, Real.sq_sqrt hB0]
        ring

/-- **Mean-Value Exponential Distance Lower Bound on `SU(N)`**:
For any two Hermitian `N × N` matrices `B₁, B₂` with `frobNormSq B_k ≤ δ²` and
`0 ≤ δ ≤ 1 / (4 * N³)` (`N ≥ 1`),
`(1 / 4) * frobNormSq (B₁ - B₂) ≤ frobNormSq (unitaryExp B₁ 1 - unitaryExp B₂ 1)`. -/
theorem unitaryExp_frobNormSq_sub_ge {N : ℕ} (hN : 1 ≤ N)
    {B₁ B₂ : Matrix (Fin N) (Fin N) ℂ} (hB₁ : B₁.IsHermitian) (hB₂ : B₂.IsHermitian)
    {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ_small : δ ≤ 1 / (4 * (N : ℝ) ^ 3))
    (h1 : frobNormSq B₁ ≤ δ ^ 2) (h2 : frobNormSq B₂ ≤ δ ^ 2) :
    (1 / 4 : ℝ) * frobNormSq (B₁ - B₂) ≤
      frobNormSq (TruthMines.Core.unitaryExp B₁ 1 - TruthMines.Core.unitaryExp B₂ 1) := by
  have hNr1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  set ΔB : Matrix (Fin N) (Fin N) ℂ := B₁ - B₂
  have hΔ0 : 0 ≤ frobNormSq ΔB := frobNormSq_nonneg ΔB
  let Q : ℝ → Matrix (Fin N) (Fin N) ℂ := fun r =>
    TruthMines.Core.unitaryExp B₁ r * TruthMines.Core.unitaryExp B₂ (-r) - 1 -
      (r : ℂ) • (Complex.I • ΔB)
  let Q' : ℝ → Matrix (Fin N) (Fin N) ℂ := fun r =>
    (TruthMines.Core.unitaryExp B₁ r - 1) * (Complex.I • ΔB) *
        TruthMines.Core.unitaryExp B₂ (-r) +
      (Complex.I • ΔB) * (TruthMines.Core.unitaryExp B₂ (-r) - 1)
  have hQ0 : Q 0 = 0 := by
    dsimp only [Q]
    simp [TruthMines.Core.unitaryExp_zero]
  have hQ_deriv : ∀ (r : ℝ) (i j : Fin N),
      HasDerivAt (fun s => Q s i j) (Q' r i j) r := by
    intro r i j
    have hprod_fn : (fun s : ℝ =>
        (TruthMines.Core.unitaryExp B₁ s * TruthMines.Core.unitaryExp B₂ (-s)) i j) =
        fun s : ℝ => ∑ k : Fin N, TruthMines.Core.unitaryExp B₁ s i k *
          TruthMines.Core.unitaryExp (-B₂) s k j := by
      funext s
      rw [unitaryExp_neg_eq, Matrix.mul_apply]
    have hprod_d : HasDerivAt
        (fun s : ℝ => (TruthMines.Core.unitaryExp B₁ s *
          TruthMines.Core.unitaryExp B₂ (-s)) i j)
        ((TruthMines.Core.unitaryExp B₁ r * (Complex.I • ΔB) *
          TruthMines.Core.unitaryExp B₂ (-r)) i j) r := by
      rw [hprod_fn]
      have hsum : HasDerivAt
          (fun s : ℝ => ∑ k : Fin N, TruthMines.Core.unitaryExp B₁ s i k *
            TruthMines.Core.unitaryExp (-B₂) s k j)
          (∑ k : Fin N,
            ((TruthMines.Core.unitaryExp B₁ r * (Complex.I • B₁)) i k *
                TruthMines.Core.unitaryExp (-B₂) r k j +
              TruthMines.Core.unitaryExp B₁ r i k *
                (TruthMines.Core.unitaryExp (-B₂) r * (Complex.I • (-B₂))) k j)) r := by
        refine HasDerivAt.fun_sum fun k _ => ?_
        have hd1 := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 B₁ i k r
        have hd2 := TruthMines.Core.hasDerivAt_unitaryExpCurve_entry 1 (-B₂) k j r
        simp only [TruthMines.Core.unitaryExpCurve, Matrix.one_mul] at hd1 hd2
        exact hd1.mul hd2
      have hrew :
          (∑ k : Fin N,
            ((TruthMines.Core.unitaryExp B₁ r * (Complex.I • B₁)) i k *
                TruthMines.Core.unitaryExp (-B₂) r k j +
              TruthMines.Core.unitaryExp B₁ r i k *
                (TruthMines.Core.unitaryExp (-B₂) r * (Complex.I • (-B₂))) k j)) =
          (TruthMines.Core.unitaryExp B₁ r * (Complex.I • ΔB) *
            TruthMines.Core.unitaryExp B₂ (-r)) i j := by
        rw [Finset.sum_add_distrib, unitaryExp_comm_I_smul (-B₂) r, ← unitaryExp_neg_eq B₂ r]
        have hL : (∑ k : Fin N,
            (TruthMines.Core.unitaryExp B₁ r * (Complex.I • B₁)) i k *
              TruthMines.Core.unitaryExp B₂ (-r) k j) =
            ((TruthMines.Core.unitaryExp B₁ r * (Complex.I • B₁)) *
              TruthMines.Core.unitaryExp B₂ (-r)) i j := by
          simp only [Matrix.mul_apply]
        have hR : (∑ k : Fin N,
            TruthMines.Core.unitaryExp B₁ r i k *
              ((Complex.I • (-B₂)) * TruthMines.Core.unitaryExp B₂ (-r)) k j) =
            (TruthMines.Core.unitaryExp B₁ r *
              ((Complex.I • (-B₂)) * TruthMines.Core.unitaryExp B₂ (-r))) i j := by
          simp only [Matrix.mul_apply]
        rw [hL, hR]
        have hmat :
            (TruthMines.Core.unitaryExp B₁ r * (Complex.I • B₁)) *
                TruthMines.Core.unitaryExp B₂ (-r) +
              TruthMines.Core.unitaryExp B₁ r *
                ((Complex.I • (-B₂)) * TruthMines.Core.unitaryExp B₂ (-r)) =
            TruthMines.Core.unitaryExp B₁ r * (Complex.I • ΔB) *
              TruthMines.Core.unitaryExp B₂ (-r) := by
          dsimp only [ΔB]
          rw [← Matrix.mul_assoc (TruthMines.Core.unitaryExp B₁ r), ← Matrix.add_mul,
            ← Matrix.mul_add, smul_neg, smul_sub, sub_eq_add_neg]
        rw [← Matrix.add_apply, hmat]
      rwa [hrew] at hsum
    have hlin_d : HasDerivAt (fun s : ℝ => ((s : ℂ) • (Complex.I • ΔB)) i j)
        ((Complex.I • ΔB) i j) r := by
      have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * ((Complex.I • ΔB) i j))
          ((1 : ℂ) * ((Complex.I • ΔB) i j)) r :=
        Complex.ofRealCLM.hasDerivAt.mul_const _
      simpa [Matrix.smul_apply] using h1
    have hsub := (hprod_d.sub_const ((1 : Matrix (Fin N) (Fin N) ℂ) i j)).sub hlin_d
    have hQ'_eq :
        (TruthMines.Core.unitaryExp B₁ r * (Complex.I • ΔB) *
            TruthMines.Core.unitaryExp B₂ (-r)) i j - (Complex.I • ΔB) i j =
        Q' r i j := by
      have hmat :
          TruthMines.Core.unitaryExp B₁ r * (Complex.I • ΔB) *
              TruthMines.Core.unitaryExp B₂ (-r) - (Complex.I • ΔB) = Q' r := by
        dsimp only [Q']
        rw [Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
        abel
      rw [← Matrix.sub_apply, hmat]
    have hQ_fn : (fun s : ℝ => Q s i j) =
        ((fun s : ℝ => (TruthMines.Core.unitaryExp B₁ s *
            TruthMines.Core.unitaryExp B₂ (-s)) i j - (1 : Matrix (Fin N) (Fin N) ℂ) i j) -
          fun s : ℝ => ((s : ℂ) • (Complex.I • ΔB)) i j) := by
      funext s; rfl
    rw [hQ_fn, ← hQ'_eq]
    exact hsub
  set M : ℝ := 2 * (N : ℝ) * δ * Real.sqrt (frobNormSq ΔB)
  have hQ'_bd : ∀ r ∈ Set.Icc (0 : ℝ) 1, ∀ i j : Fin N, ‖Q' r i j‖ ≤ M := by
    intro r hr i j
    have hr0 : 0 ≤ r := hr.1
    have hr1 : r ≤ 1 := hr.2
    have hsq1 : r ^ 2 ≤ 1 := by nlinarith
    have hU₁_bd : frobNormSq (TruthMines.Core.unitaryExp B₁ r - 1) ≤ (N : ℝ) ^ 2 * δ ^ 2 := by
      calc frobNormSq (TruthMines.Core.unitaryExp B₁ r - 1)
          ≤ (N : ℝ) ^ 2 * r ^ 2 * frobNormSq B₁ :=
            frobNormSq_unitaryExp_sub_one_le hB₁ hr0
        _ ≤ (N : ℝ) ^ 2 * 1 * δ ^ 2 := by
            have hstep1 : (N : ℝ) ^ 2 * r ^ 2 ≤ (N : ℝ) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
            exact mul_le_mul hstep1 h1 (frobNormSq_nonneg _) (by positivity)
        _ = (N : ℝ) ^ 2 * δ ^ 2 := by ring
    have hnegB₂ : (-B₂).IsHermitian := by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_neg, hB₂.eq]
    have hU₂_bd : frobNormSq (TruthMines.Core.unitaryExp B₂ (-r) - 1) ≤ (N : ℝ) ^ 2 * δ ^ 2 := by
      rw [unitaryExp_neg_eq]
      calc frobNormSq (TruthMines.Core.unitaryExp (-B₂) r - 1)
          ≤ (N : ℝ) ^ 2 * r ^ 2 * frobNormSq (-B₂) :=
            frobNormSq_unitaryExp_sub_one_le hnegB₂ hr0
        _ = (N : ℝ) ^ 2 * r ^ 2 * frobNormSq B₂ := by rw [frobNormSq_neg]
        _ ≤ (N : ℝ) ^ 2 * 1 * δ ^ 2 := by
            have hstep1 : (N : ℝ) ^ 2 * r ^ 2 ≤ (N : ℝ) ^ 2 * 1 :=
              mul_le_mul_of_nonneg_left hsq1 (sq_nonneg _)
            exact mul_le_mul hstep1 h2 (frobNormSq_nonneg _) (by positivity)
        _ = (N : ℝ) ^ 2 * δ ^ 2 := by ring
    have hU₂_mem : TruthMines.Core.unitaryExp B₂ (-r) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      TruthMines.Core.unitaryExp_mem_unitaryGroup hB₂ (-r)
    have hQ'_frob : frobNormSq (Q' r) ≤ 4 * (N : ℝ) ^ 2 * δ ^ 2 * frobNormSq ΔB := by
      dsimp only [Q']
      refine le_trans (frobNormSq_add_le _ _) ?_
      rw [frobNormSq_mul_unitary_right _ hU₂_mem]
      have ht1 : frobNormSq ((TruthMines.Core.unitaryExp B₁ r - 1) * (Complex.I • ΔB)) ≤
          (N : ℝ) ^ 2 * δ ^ 2 * frobNormSq ΔB := by
        refine le_trans (frobNormSq_mul_le _ _) ?_
        rw [frobNormSq_I_smul]
        exact mul_le_mul_of_nonneg_right hU₁_bd hΔ0
      have ht2 : frobNormSq ((Complex.I • ΔB) * (TruthMines.Core.unitaryExp B₂ (-r) - 1)) ≤
          (N : ℝ) ^ 2 * δ ^ 2 * frobNormSq ΔB := by
        refine le_trans (frobNormSq_mul_le _ _) ?_
        rw [frobNormSq_I_smul, mul_comm (frobNormSq ΔB)]
        exact mul_le_mul_of_nonneg_right hU₂_bd hΔ0
      linarith
    calc ‖Q' r i j‖ ≤ Real.sqrt (frobNormSq (Q' r)) := entry_norm_le_sqrt_frobNormSq _ i j
      _ ≤ Real.sqrt (4 * (N : ℝ) ^ 2 * δ ^ 2 * frobNormSq ΔB) := Real.sqrt_le_sqrt hQ'_frob
      _ = M := by
          dsimp only [M]
          have hsqM : (2 * (N : ℝ) * δ) ^ 2 = 4 * (N : ℝ) ^ 2 * δ ^ 2 := by ring
          rw [← hsqM, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hQ1_entry : ∀ i j : Fin N, ‖Q 1 i j‖ ≤ M := by
    intro i j
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hQ_deriv r i j).hasDerivWithinAt)
      (fun r hr => hQ'_bd r hr i j)
      (convex_Icc (0 : ℝ) 1) ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩
    have hQ0_ij : Q 0 i j = 0 := by rw [hQ0]; rfl
    rw [hQ0_ij, sub_zero, sub_zero, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
    exact hmvt
  have hQ1_frob : frobNormSq (Q 1) ≤ (1 / 4 : ℝ) * frobNormSq ΔB := by
    have hsum : frobNormSq (Q 1) ≤ (N : ℝ) ^ 2 * M ^ 2 := by
      unfold frobNormSq
      calc (∑ i : Fin N, ∑ j : Fin N, ‖Q 1 i j‖ ^ 2)
          ≤ ∑ _i : Fin N, ∑ _j : Fin N, M ^ 2 :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              pow_le_pow_left₀ (norm_nonneg _) (hQ1_entry i j) 2
        _ = (N : ℝ) ^ 2 * M ^ 2 := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
    have hM_sq : (N : ℝ) ^ 2 * M ^ 2 = 4 * (N : ℝ) ^ 4 * δ ^ 2 * frobNormSq ΔB := by
      dsimp only [M]
      rw [mul_pow, Real.sq_sqrt hΔ0]
      ring
    have hcoeff : 4 * (N : ℝ) ^ 4 * δ ^ 2 ≤ 1 / 4 := by
      have hδN : 4 * (N : ℝ) ^ 3 * δ ≤ 1 := by
        have h := (le_div_iff₀ (by positivity : (0 : ℝ) < 4 * (N : ℝ) ^ 3)).mp hδ_small
        linarith
      have hsq : (4 * (N : ℝ) ^ 3 * δ) ^ 2 ≤ 1 := by
        have h0 : 0 ≤ 4 * (N : ℝ) ^ 3 * δ := by positivity
        nlinarith
      have hN46 : (N : ℝ) ^ 4 ≤ (N : ℝ) ^ 6 := by
        have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        have hN4 : (1 : ℝ) ≤ (N : ℝ) ^ 4 := by nlinarith
        nlinarith
      have hmul46 : 16 * (N : ℝ) ^ 4 * δ ^ 2 ≤ 16 * (N : ℝ) ^ 6 * δ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_right hN46 (sq_nonneg δ)]
      have hexp6 : (4 * (N : ℝ) ^ 3 * δ) ^ 2 = 16 * (N : ℝ) ^ 6 * δ ^ 2 := by ring
      linarith
    calc frobNormSq (Q 1) ≤ 4 * (N : ℝ) ^ 4 * δ ^ 2 * frobNormSq ΔB := by linarith
      _ ≤ (1 / 4 : ℝ) * frobNormSq ΔB := mul_le_mul_of_nonneg_right hcoeff hΔ0
  set D : Matrix (Fin N) (Fin N) ℂ :=
    TruthMines.Core.unitaryExp B₁ 1 * TruthMines.Core.unitaryExp B₂ (-1) - 1
  have hD_eq : frobNormSq D =
      frobNormSq (TruthMines.Core.unitaryExp B₁ 1 - TruthMines.Core.unitaryExp B₂ 1) := by
    have hU₂ : TruthMines.Core.unitaryExp B₂ (-1) ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      TruthMines.Core.unitaryExp_mem_unitaryGroup hB₂ (-1)
    have hprod : (TruthMines.Core.unitaryExp B₁ 1 - TruthMines.Core.unitaryExp B₂ 1) *
        TruthMines.Core.unitaryExp B₂ (-1) = D := by
      dsimp only [D]
      rw [Matrix.sub_mul, ← TruthMines.Core.unitaryExp_add, add_neg_cancel,
        TruthMines.Core.unitaryExp_zero]
    rw [← hprod, frobNormSq_mul_unitary_right _ hU₂]
  have hIdiff : Complex.I • ΔB = D - Q 1 := by
    dsimp only [Q, D]
    simp [one_smul]
  have htri : frobNormSq ΔB ≤ 2 * (frobNormSq D + frobNormSq (Q 1)) := by
    calc frobNormSq ΔB = frobNormSq (Complex.I • ΔB) := (frobNormSq_I_smul ΔB).symm
      _ = frobNormSq (D + (-Q 1)) := by rw [hIdiff, sub_eq_add_neg]
      _ ≤ 2 * (frobNormSq D + frobNormSq (-Q 1)) := frobNormSq_add_le D (-Q 1)
      _ = 2 * (frobNormSq D + frobNormSq (Q 1)) := by rw [frobNormSq_neg]
  rw [← hD_eq]
  linarith

private theorem measurableSet_sunFrobBall (N : ℕ) (rSq : ℝ) :
    MeasurableSet (sunFrobBall N rSq) := by
  have hcont : Continuous (fun W : SUN N => frobNormSq (W.1 - 1)) := by
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hm : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) := by
      change Continuous (fun A : Fin N → Fin N → ℂ => A i j)
      exact (continuous_apply j).comp (continuous_apply i)
    exact (((hm.comp continuous_subtype_val).sub continuous_const).norm).pow 2
  exact (isClosed_le hcont continuous_const).measurableSet

/-- **Grid-Parameterized `(N² - 1)`-Dimensional `SU(N)` Haar Frobenius-Ball Upper Bound**:
For every `N ≥ 1` and every integer `K ≥ 1`, packing `K^{N² - 1}` pairwise disjoint
left-translated balls along `sunExp (sunLieMat x_m) 1` inside the probability space `SU(N)` yields
`(sunHaar N).real (sunFrobBall N (1 / (2048 * N¹⁰ * K²))) ≤ ((K : ℝ) ^ (N ^ 2 - 1))⁻¹`. -/
theorem sunFrobBall_measureReal_le_grid {N : ℕ} (hN : 1 ≤ N) {K : ℕ} (hK : 1 ≤ K) :
    (sunHaar N).real (sunFrobBall N (1 / (2048 * (N : ℝ) ^ 10 * (K : ℝ) ^ 2))) ≤
      (((K : ℝ) ^ (N ^ 2 - 1))⁻¹) := by
  have : NeZero N := ⟨by omega⟩
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  set a₀ : ℝ := 1 / (8 * (N : ℝ) ^ 5)
  have ha₀_pos : 0 < a₀ := by dsimp only [a₀]; positivity
  set δ : ℝ := 1 / (4 * (N : ℝ) ^ 3)
  let Grid := SUNLieCoord N → Fin K
  let xOf : Grid → SUNLieCoord N → ℝ := fun m c => ((m c : ℕ) : ℝ) * (a₀ / (K : ℝ))
  have hx_frob : ∀ m : Grid, frobNormSq (sunLieMat (xOf m)) ≤ δ ^ 2 := by
    intro m
    have hcoord : ∀ c : SUNLieCoord N, (xOf m c) ^ 2 ≤ a₀ ^ 2 := by
      intro c
      dsimp only [xOf]
      have hm_le : ((m c : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast le_of_lt (m c).2
      have h0 : 0 ≤ ((m c : ℕ) : ℝ) * (a₀ / (K : ℝ)) := by positivity
      have h1 : ((m c : ℕ) : ℝ) * (a₀ / (K : ℝ)) ≤ a₀ := by
        calc ((m c : ℕ) : ℝ) * (a₀ / (K : ℝ)) ≤ (K : ℝ) * (a₀ / (K : ℝ)) :=
              mul_le_mul_of_nonneg_right hm_le (by positivity)
          _ = a₀ := mul_div_cancel₀ a₀ (ne_of_gt hKr_pos)
      exact pow_le_pow_left₀ h0 h1 2
    have hcard_le : (Fintype.card (SUNLieCoord N) : ℝ) ≤ (N : ℝ) ^ 2 := by
      rw [card_sunLieCoord]; exact_mod_cast Nat.sub_le (N ^ 2) 1
    have hsum_le : (∑ c : SUNLieCoord N, (xOf m c) ^ 2) ≤ (N : ℝ) ^ 2 * a₀ ^ 2 := by
      calc (∑ c : SUNLieCoord N, (xOf m c) ^ 2)
          ≤ ∑ _c : SUNLieCoord N, a₀ ^ 2 := Finset.sum_le_sum fun c _ => hcoord c
        _ = (Fintype.card (SUNLieCoord N) : ℝ) * a₀ ^ 2 := by simp
        _ ≤ (N : ℝ) ^ 2 * a₀ ^ 2 := mul_le_mul_of_nonneg_right hcard_le (sq_nonneg _)
    have hub := (frobNormSq_sunLieMat_bounds (xOf m)).2
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have halg : ((N : ℝ) ^ 2 + 1) * ((N : ℝ) ^ 2 * a₀ ^ 2) ≤ δ ^ 2 := by
      have h2 : ((N : ℝ) ^ 2 + 1) * ((N : ℝ) ^ 2 * a₀ ^ 2) ≤
          (2 * (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * a₀ ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have h3 : (2 * (N : ℝ) ^ 2) * ((N : ℝ) ^ 2 * a₀ ^ 2) = 1 / (32 * (N : ℝ) ^ 6) := by
        dsimp only [a₀]; field_simp [ne_of_gt hNr_pos]; ring
      have h4 : δ ^ 2 = 1 / (16 * (N : ℝ) ^ 6) := by
        dsimp only [δ]; field_simp [ne_of_gt hNr_pos]; ring
      rw [h4]
      have h5 : (1 : ℝ) / (32 * (N : ℝ) ^ 6) ≤ 1 / (16 * (N : ℝ) ^ 6) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [pow_pos hNr_pos 6]
      linarith
    exact le_trans hub (le_trans (mul_le_mul_of_nonneg_left hsum_le (by positivity)) halg)
  let gOf : Grid → SUN N := fun m =>
    sunExp (sunLieMat (xOf m)) (sunLieMat_isHermitian _) (sunLieMat_trace_eq_zero _) 1
  have hg_sep : ∀ m₁ m₂ : Grid, m₁ ≠ m₂ →
      a₀ ^ 2 / (4 * (K : ℝ) ^ 2) ≤ frobNormSq ((gOf m₁).1 - (gOf m₂).1) := by
    intro m₁ m₂ hne
    have hex : ∃ c₀ : SUNLieCoord N, m₁ c₀ ≠ m₂ c₀ := by
      by_contra hall
      apply hne; funext c; by_contra hc; exact hall ⟨c, hc⟩
    rcases hex with ⟨c₀, hc₀⟩
    have hdiff_ge : (a₀ / (K : ℝ)) ^ 2 ≤ ((xOf m₁ - xOf m₂) c₀) ^ 2 := by
      have hint : (1 : ℝ) ≤ |((m₁ c₀ : ℕ) : ℝ) - ((m₂ c₀ : ℕ) : ℝ)| := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hc₀) with hlt | hgt
        · have hle : (m₁ c₀ : ℕ) + 1 ≤ (m₂ c₀ : ℕ) := hlt
          have hr : ((m₁ c₀ : ℕ) : ℝ) + 1 ≤ ((m₂ c₀ : ℕ) : ℝ) := by exact_mod_cast hle
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hle : (m₂ c₀ : ℕ) + 1 ≤ (m₁ c₀ : ℕ) := hgt
          have hr : ((m₂ c₀ : ℕ) : ℝ) + 1 ≤ ((m₁ c₀ : ℕ) : ℝ) := by exact_mod_cast hle
          rw [abs_of_nonneg (by linarith)]; linarith
      have hmul : a₀ / (K : ℝ) ≤ |xOf m₁ c₀ - xOf m₂ c₀| := by
        dsimp only [xOf]
        rw [← sub_mul, abs_mul, abs_of_pos (by positivity : 0 < a₀ / (K : ℝ))]
        calc a₀ / (K : ℝ) = 1 * (a₀ / (K : ℝ)) := (one_mul _).symm
          _ ≤ |((m₁ c₀ : ℕ) : ℝ) - ((m₂ c₀ : ℕ) : ℝ)| * (a₀ / (K : ℝ)) :=
              mul_le_mul_of_nonneg_right hint (by positivity)
      calc (a₀ / (K : ℝ)) ^ 2 ≤ |xOf m₁ c₀ - xOf m₂ c₀| ^ 2 :=
            pow_le_pow_left₀ (by positivity) hmul 2
        _ = ((xOf m₁ - xOf m₂) c₀) ^ 2 := by simp [sq_abs]
    have hB_ge : (a₀ / (K : ℝ)) ^ 2 ≤
        frobNormSq (sunLieMat (xOf m₁) - sunLieMat (xOf m₂)) := by
      rw [sunLieMat_sub]
      refine le_trans hdiff_ge (le_trans ?_ (frobNormSq_sunLieMat_bounds (xOf m₁ - xOf m₂)).1)
      exact Finset.single_le_sum (fun c _ => sq_nonneg ((xOf m₁ - xOf m₂) c)) (Finset.mem_univ c₀)
    have hexp := unitaryExp_frobNormSq_sub_ge hN (sunLieMat_isHermitian (xOf m₁))
      (sunLieMat_isHermitian (xOf m₂)) (by positivity) le_rfl
      (hx_frob m₁) (hx_frob m₂)
    calc a₀ ^ 2 / (4 * (K : ℝ) ^ 2) = (1 / 4 : ℝ) * (a₀ / (K : ℝ)) ^ 2 := by ring
      _ ≤ (1 / 4 : ℝ) * frobNormSq (sunLieMat (xOf m₁) - sunLieMat (xOf m₂)) :=
          mul_le_mul_of_nonneg_left hB_ge (by positivity)
      _ ≤ frobNormSq ((gOf m₁).1 - (gOf m₂).1) := hexp
  set rSq : ℝ := a₀ ^ 2 / (32 * (K : ℝ) ^ 2)
  have hrSq_eq : rSq = 1 / (2048 * (N : ℝ) ^ 10 * (K : ℝ) ^ 2) := by
    dsimp only [rSq, a₀]
    field_simp [ne_of_gt hNr_pos, ne_of_gt hKr_pos]
    ring
  rw [← hrSq_eq]
  have hB_meas : MeasurableSet (sunFrobBall N rSq) := measurableSet_sunFrobBall N rSq
  let D : Grid → Set (SUN N) := fun m => (fun W : SUN N => (gOf m)⁻¹ * W) ⁻¹' sunFrobBall N rSq
  have hD_meas : ∀ m : Grid, MeasurableSet (D m) := fun m =>
    ((continuous_const.mul continuous_id).measurable) hB_meas
  have hD_vol : ∀ m : Grid, (sunHaar N) (D m) = (sunHaar N) (sunFrobBall N rSq) := by
    intro m
    have hmeas_mul : Measurable (fun W : SUN N => (gOf m)⁻¹ * W) :=
      (continuous_const.mul continuous_id).measurable
    rw [← Measure.map_apply hmeas_mul hB_meas,
      (instIsMulLeftInvariantSUNHaar N).map_mul_left_eq_self (gOf m)⁻¹]
  have hD_disj : ∀ m₁ m₂ : Grid, m₁ ≠ m₂ → Disjoint (D m₁) (D m₂) := by
    intro m₁ m₂ hne
    rw [Set.disjoint_left]
    intro W hW₁ hW₂
    have h1 : frobNormSq (W.1 - (gOf m₁).1) ≤ rSq := by
      have hU : ((gOf m₁)⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp ((gOf m₁)⁻¹).2).1
      have hmul : ((gOf m₁)⁻¹).1 * (gOf m₁).1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel (gOf m₁))
      have hf : (((gOf m₁)⁻¹ * W).1 - 1) = ((gOf m₁)⁻¹).1 * (W.1 - (gOf m₁).1) := by
        change ((gOf m₁)⁻¹).1 * W.1 - 1 = _
        rw [Matrix.mul_sub, hmul]
      have hm : frobNormSq (((gOf m₁)⁻¹ * W).1 - 1) ≤ rSq := hW₁
      rwa [hf, frobNormSq_unitary_mul_left hU] at hm
    have h2 : frobNormSq (W.1 - (gOf m₂).1) ≤ rSq := by
      have hU : ((gOf m₂)⁻¹).1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
        (Matrix.mem_specialUnitaryGroup_iff.mp ((gOf m₂)⁻¹).2).1
      have hmul : ((gOf m₂)⁻¹).1 * (gOf m₂).1 = 1 :=
        congrArg Subtype.val (inv_mul_cancel (gOf m₂))
      have hf : (((gOf m₂)⁻¹ * W).1 - 1) = ((gOf m₂)⁻¹).1 * (W.1 - (gOf m₂).1) := by
        change ((gOf m₂)⁻¹).1 * W.1 - 1 = _
        rw [Matrix.mul_sub, hmul]
      have hm : frobNormSq (((gOf m₂)⁻¹ * W).1 - 1) ≤ rSq := hW₂
      rwa [hf, frobNormSq_unitary_mul_left hU] at hm
    have htri : frobNormSq ((gOf m₁).1 - (gOf m₂).1) ≤ 4 * rSq := by
      have heq : (gOf m₁).1 - (gOf m₂).1 = -((W.1 - (gOf m₁).1)) + (W.1 - (gOf m₂).1) := by abel
      rw [heq]
      calc frobNormSq (-((W.1 - (gOf m₁).1)) + (W.1 - (gOf m₂).1))
          ≤ 2 * (frobNormSq (-((W.1 - (gOf m₁).1))) + frobNormSq (W.1 - (gOf m₂).1)) :=
            frobNormSq_add_le _ _
        _ = 2 * (frobNormSq (W.1 - (gOf m₁).1) + frobNormSq (W.1 - (gOf m₂).1)) := by
            rw [frobNormSq_neg]
        _ ≤ 4 * rSq := by linarith
    have hsep := hg_sep m₁ m₂ hne
    have hrSq_pos : 0 < a₀ ^ 2 / (K : ℝ) ^ 2 := by positivity
    have hrew1 : 4 * rSq = (1 / 8 : ℝ) * (a₀ ^ 2 / (K : ℝ) ^ 2) := by
      dsimp only [rSq]; ring
    have hrew2 : a₀ ^ 2 / (4 * (K : ℝ) ^ 2) = (1 / 4 : ℝ) * (a₀ ^ 2 / (K : ℝ) ^ 2) := by ring
    linarith
  have hsum_le : (Fintype.card Grid : ENNReal) * (sunHaar N) (sunFrobBall N rSq) ≤ 1 := by
    calc (Fintype.card Grid : ENNReal) * (sunHaar N) (sunFrobBall N rSq)
        = ∑ m : Grid, (sunHaar N) (D m) := by simp [hD_vol]
      _ = (sunHaar N) (⋃ m ∈ (Finset.univ : Finset Grid), D m) := by
          rw [measure_biUnion_finset (fun m₁ _ m₂ _ hne => hD_disj m₁ m₂ hne) (fun m _ => hD_meas m)]
      _ ≤ (sunHaar N) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  have hcard : Fintype.card Grid = K ^ (N ^ 2 - 1) := by
    change Fintype.card (SUNLieCoord N → Fin K) = K ^ (N ^ 2 - 1)
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_sunLieCoord]
  have hfinL : (Fintype.card Grid : ENNReal) * (sunHaar N) (sunFrobBall N rSq) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (measure_ne_top (sunHaar N) _)
  have hreal := (ENNReal.toReal_le_toReal hfinL ENNReal.one_ne_top).mpr hsum_le
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hreal
  rw [hcard, Nat.cast_pow] at hreal
  have hKpow_pos : (0 : ℝ) < (K : ℝ) ^ (N ^ 2 - 1) := pow_pos hKr_pos _
  rw [← one_div, le_div_iff₀' hKpow_pos]
  simpa [Measure.real] using hreal

/-- Explicit polynomial constant `(128 * N⁵)^{N² - 1}` in the `(N² - 1)`-dimensional `SU(N)` Haar
Frobenius-ball upper bound. -/
noncomputable def sunLiePackConst (N : ℕ) : ℝ :=
  (128 * (N : ℝ) ^ 5) ^ (N ^ 2 - 1)

/-- **Continuous `(N² - 1)`-Dimensional `SU(N)` Haar Frobenius-Ball Volume Upper Bound**:
For every `N ≥ 2` and every radius `r ≥ 0`,
`(sunHaar N).real (sunFrobBall N (r ^ 2)) ≤ sunLiePackConst N * r ^ (N ^ 2 - 1)`. -/
theorem sunFrobBall_measureReal_le_lieDim {N : ℕ} (hN : 2 ≤ N) {r : ℝ} (hr : 0 ≤ r) :
    (sunHaar N).real (sunFrobBall N (r ^ 2)) ≤ sunLiePackConst N * r ^ (N ^ 2 - 1) := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hd_pos : 1 ≤ N ^ 2 - 1 := by
    have : 4 ≤ N ^ 2 := by nlinarith
    omega
  set r₀ : ℝ := 1 / (Real.sqrt 2048 * (N : ℝ) ^ 5)
  have hr₀_pos : 0 < r₀ := by dsimp only [r₀]; positivity
  have hr₀_sq : r₀ ^ 2 = 1 / (2048 * (N : ℝ) ^ 10) := by
    dsimp only [r₀]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2048)]
    ring
  have h2_div_r₀ : 2 / r₀ ≤ 128 * (N : ℝ) ^ 5 := by
    dsimp only [r₀]
    have hs : Real.sqrt 2048 ≤ 64 := by rw [Real.sqrt_le_iff]; norm_num
    rw [div_div_eq_mul_div, div_one]
    nlinarith [pow_pos hNr_pos 5]
  rcases eq_or_lt_of_le hr with rfl | hr_pos
  · simp only [zero_pow (by omega : 2 ≠ 0), zero_pow (by omega : N ^ 2 - 1 ≠ 0), mul_zero]
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    obtain ⟨K, hK_gt⟩ := exists_nat_gt (1 / ε)
    have hK1 : 1 ≤ K := by
      have h0 : (0 : ℝ) < (K : ℝ) := lt_trans (by positivity) hK_gt
      have hpos : 0 < K := Nat.cast_pos.mp h0
      omega
    have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsub : sunFrobBall N 0 ⊆
        sunFrobBall N (1 / (2048 * (N : ℝ) ^ 10 * (K : ℝ) ^ 2)) := by
      intro W hW
      change frobNormSq (W.1 - 1) ≤ _ at hW ⊢
      exact le_trans hW (by positivity)
    have h1 : (sunHaar N).real (sunFrobBall N 0) ≤ (((K : ℝ) ^ (N ^ 2 - 1))⁻¹) :=
      le_trans (measureReal_mono hsub (measure_ne_top _ _))
        (sunFrobBall_measureReal_le_grid hN1 hK1)
    have hKr1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
    have hKpow : (K : ℝ) ≤ (K : ℝ) ^ (N ^ 2 - 1) := by
      simpa using pow_le_pow_right₀ hKr1 hd_pos
    have h2 : (((K : ℝ) ^ (N ^ 2 - 1))⁻¹) ≤ (K : ℝ)⁻¹ :=
      inv_anti₀ hKr_pos hKpow
    have h3 : (K : ℝ)⁻¹ ≤ ε := by
      rw [← one_div, div_le_iff₀ hKr_pos, mul_comm]
      exact le_of_lt ((div_lt_iff₀ hε).mp hK_gt)
    exact le_trans h1 (le_trans h2 h3)
  · by_cases hsmall : r ≤ r₀
    · set K : ℕ := Nat.floor (r₀ / r)
      have hdiv_ge1 : 1 ≤ r₀ / r := (one_le_div hr_pos).mpr hsmall
      have hK1 : 1 ≤ K := Nat.le_floor (by exact_mod_cast hdiv_ge1)
      have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
      have hK_le : (K : ℝ) ≤ r₀ / r := Nat.floor_le (by positivity)
      have hr_le : r ≤ r₀ / (K : ℝ) := by
        rw [le_div_iff₀ hKr_pos, mul_comm]
        exact (le_div_iff₀ hr_pos).mp hK_le
      have hr_sq : r ^ 2 ≤ 1 / (2048 * (N : ℝ) ^ 10 * (K : ℝ) ^ 2) := by
        calc r ^ 2 ≤ (r₀ / (K : ℝ)) ^ 2 := pow_le_pow_left₀ hr hr_le 2
          _ = r₀ ^ 2 / (K : ℝ) ^ 2 := div_pow r₀ (K : ℝ) 2
          _ = 1 / (2048 * (N : ℝ) ^ 10 * (K : ℝ) ^ 2) := by
              rw [hr₀_sq, div_div]
      have hsub : sunFrobBall N (r ^ 2) ⊆
          sunFrobBall N (1 / (2048 * (N : ℝ) ^ 10 * (K : ℝ) ^ 2)) :=
        fun _ hW => le_trans hW hr_sq
      have hvol_le : (sunHaar N).real (sunFrobBall N (r ^ 2)) ≤
          (((K : ℝ) ^ (N ^ 2 - 1))⁻¹) :=
        le_trans (measureReal_mono hsub (measure_ne_top _ _))
          (sunFrobBall_measureReal_le_grid hN1 hK1)
      have hinvK : (K : ℝ)⁻¹ ≤ (128 * (N : ℝ) ^ 5) * r := by
        have hlt : r₀ / r < (K : ℝ) + 1 := Nat.lt_floor_add_one (r₀ / r)
        have hKr1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK1
        have hlt2 : r₀ / r ≤ 2 * (K : ℝ) := by linarith
        have h1 : (K : ℝ)⁻¹ ≤ (2 / r₀) * r := by
          rw [← one_div, div_le_iff₀ hKr_pos]
          have hmul : r₀ ≤ 2 * (K : ℝ) * r := by
            have := (div_le_iff₀ hr_pos).mp hlt2
            linarith
          have hrew : (2 / r₀) * r * (K : ℝ) = (2 * (K : ℝ) * r) / r₀ := by ring
          rw [hrew, one_le_div hr₀_pos]
          exact hmul
        exact le_trans h1 (mul_le_mul_of_nonneg_right h2_div_r₀ hr)
      calc (sunHaar N).real (sunFrobBall N (r ^ 2))
          ≤ (((K : ℝ) ^ (N ^ 2 - 1))⁻¹) := hvol_le
        _ = ((K : ℝ)⁻¹) ^ (N ^ 2 - 1) := (inv_pow (K : ℝ) _).symm
        _ ≤ ((128 * (N : ℝ) ^ 5) * r) ^ (N ^ 2 - 1) :=
            pow_le_pow_left₀ (by positivity) hinvK _
        _ = sunLiePackConst N * r ^ (N ^ 2 - 1) := by
            unfold sunLiePackConst; rw [mul_pow]
    · have hgt : r₀ < r := lt_of_not_ge hsmall
      have h1_le : 1 ≤ (128 * (N : ℝ) ^ 5) * r := by
        have h2r₀ : 1 < (2 / r₀) * r := by
          have : 1 < r / r₀ := (one_lt_div hr₀_pos).mpr hgt
          have : 2 < (2 / r₀) * r := by
            have hrw : (2 / r₀) * r = 2 * (r / r₀) := by ring
            linarith
          linarith
        nlinarith [mul_le_mul_of_nonneg_right h2_div_r₀ hr]
      have hprob : (sunHaar N).real (sunFrobBall N (r ^ 2)) ≤ 1 := by
        calc (sunHaar N).real (sunFrobBall N (r ^ 2))
            ≤ (sunHaar N).real Set.univ :=
              measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
          _ = 1 := by simp [Measure.real]
      calc (sunHaar N).real (sunFrobBall N (r ^ 2)) ≤ 1 := hprob
        _ ≤ ((128 * (N : ℝ) ^ 5) * r) ^ (N ^ 2 - 1) := one_le_pow₀ h1_le
        _ = sunLiePackConst N * r ^ (N ^ 2 - 1) := by
            unfold sunLiePackConst; rw [mul_pow]

/-- Explicit positive constant in the continuous `(N² - 1)`-dimensional `SU(N)` Haar Frobenius-ball
lower bound. -/
noncomputable def sunLieLowerConst (N : ℕ) : ℝ :=
  sunLieChartBaseVol N *
    ((sunLieChartDenom N : ℝ) / (64 * (N : ℝ) ^ 2)) ^ (N ^ 2 - 1)

/-- **Two-Sided `(N² - 1)`-Dimensional `SU(N)` Haar Frobenius-Ball Volume Sandwich**:
For every `N ≥ 2` and every `0 < r ≤ 16 * N² / sunLieChartDenom N`,
`sunLieLowerConst N * r ^ (N ^ 2 - 1) ≤ (sunHaar N).real (sunFrobBall N (r ^ 2)) ≤ sunLiePackConst N * r ^ (N ^ 2 - 1)`. -/
theorem sunFrobBall_measureReal_twoSided_lieDim {N : ℕ} (hN : 2 ≤ N)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ 16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ)) :
    sunLieLowerConst N * r ^ (N ^ 2 - 1) ≤ (sunHaar N).real (sunFrobBall N (r ^ 2)) ∧
      (sunHaar N).real (sunFrobBall N (r ^ 2)) ≤ sunLiePackConst N * r ^ (N ^ 2 - 1) := by
  refine ⟨?_, sunFrobBall_measureReal_le_lieDim hN (le_of_lt hr_pos)⟩
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let K₀ := sunLieChartDenom N
  have hK₀_pos_nat : 1 ≤ K₀ := by
    dsimp only [K₀, sunLieChartDenom]
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos N)) (by omega))
      (Nat.two_pow_pos N)
  have hK₀_pos : (0 : ℝ) < (K₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  set R₀ : ℝ := Real.sqrt 512 * (N : ℝ) ^ 2 / (K₀ : ℝ)
  have hR₀_ge16 : 16 * (N : ℝ) ^ 2 / (K₀ : ℝ) ≤ R₀ := by
    dsimp only [R₀]
    have hs : (16 : ℝ) ≤ Real.sqrt 512 := by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs (sq_nonneg _)) (le_of_lt hK₀_pos)
  have hr_le_R₀ : r ≤ R₀ := le_trans hr_le hR₀_ge16
  set K : ℕ := Nat.ceil (R₀ / r)
  have hdiv_ge1 : 1 ≤ R₀ / r := (one_le_div hr_pos).mpr hr_le_R₀
  have hK_ge : R₀ / r ≤ (K : ℝ) := Nat.le_ceil _
  have hK1 : 1 ≤ K := by
    have : (1 : ℝ) ≤ (K : ℝ) := le_trans hdiv_ge1 hK_ge
    exact_mod_cast this
  have hKr_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr (by omega)
  have hrSq_ge : 512 * (N : ℝ) ^ 4 / ((K₀ : ℝ) ^ 2 * (K : ℝ) ^ 2) ≤ r ^ 2 := by
    have hR₀_le : R₀ ≤ (K : ℝ) * r := (div_le_iff₀ hr_pos).mp hK_ge
    have hR₀_sq : R₀ ^ 2 = 512 * (N : ℝ) ^ 4 / (K₀ : ℝ) ^ 2 := by
      dsimp only [R₀]
      rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 512)]
      ring
    have hsq : R₀ ^ 2 ≤ (K : ℝ) ^ 2 * r ^ 2 := by
      calc R₀ ^ 2 ≤ ((K : ℝ) * r) ^ 2 := pow_le_pow_left₀ (by dsimp only [R₀]; positivity) hR₀_le 2
        _ = (K : ℝ) ^ 2 * r ^ 2 := mul_pow _ _ _
    rw [div_le_iff₀ (by positivity)]
    rw [hR₀_sq, div_le_iff₀ (sq_pos_of_pos hK₀_pos)] at hsq
    linarith
  have hsub : sunFrobBall N (512 * (N : ℝ) ^ 4 / ((K₀ : ℝ) ^ 2 * (K : ℝ) ^ 2)) ⊆
      sunFrobBall N (r ^ 2) :=
    fun _ hW => le_trans hW hrSq_ge
  have hlow := le_trans (sunFrobBall_measureReal_ge_lieDim hN1 hK1)
    (measureReal_mono hsub (measure_ne_top _ _))
  have hK_lt : (K : ℝ) ≤ 2 * (R₀ / r) := by
    have h1 : (K : ℝ) < R₀ / r + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hinvK : ((K₀ : ℝ) / (64 * (N : ℝ) ^ 2)) * r ≤ (K : ℝ)⁻¹ := by
    have hs : Real.sqrt 512 ≤ 32 := by rw [Real.sqrt_le_iff]; norm_num
    have h2R₀ : 2 * R₀ ≤ 64 * (N : ℝ) ^ 2 / (K₀ : ℝ) := by
      dsimp only [R₀]
      rw [← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hK₀_pos)
      nlinarith [sq_nonneg (N : ℝ)]
    have hK_le64 : (K : ℝ) ≤ (64 * (N : ℝ) ^ 2 / (K₀ : ℝ)) / r := by
      have hmul : 2 * (R₀ / r) ≤ (64 * (N : ℝ) ^ 2 / (K₀ : ℝ)) / r := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right h2R₀ (le_of_lt hr_pos)
      exact le_trans hK_lt hmul
    rw [← one_div, le_div_iff₀ hKr_pos]
    have hpos64 : 0 < 64 * (N : ℝ) ^ 2 / (K₀ : ℝ) := by positivity
    have hm := (le_div_iff₀ hr_pos).mp hK_le64
    have hrew : ((K₀ : ℝ) / (64 * (N : ℝ) ^ 2)) * r * (K : ℝ) =
        ((K : ℝ) * r) / (64 * (N : ℝ) ^ 2 / (K₀ : ℝ)) := by
      field_simp [ne_of_gt hK₀_pos, ne_of_gt hNr_pos]
    rw [hrew, div_le_one hpos64]
    exact hm
  have hpow : (((K₀ : ℝ) / (64 * (N : ℝ) ^ 2)) * r) ^ (N ^ 2 - 1) ≤
      (((K : ℝ) ^ (N ^ 2 - 1))⁻¹) := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (by positivity) hinvK _
  have hbase_nn : 0 ≤ sunLieChartBaseVol N := by
    unfold sunLieChartBaseVol; positivity
  calc sunLieLowerConst N * r ^ (N ^ 2 - 1)
      = sunLieChartBaseVol N * (((K₀ : ℝ) / (64 * (N : ℝ) ^ 2)) * r) ^ (N ^ 2 - 1) := by
          unfold sunLieLowerConst; rw [mul_pow, mul_assoc]
    _ ≤ sunLieChartBaseVol N * (((K : ℝ) ^ (N ^ 2 - 1))⁻¹) :=
          mul_le_mul_of_nonneg_left hpow hbase_nn
    _ ≤ (sunHaar N).real (sunFrobBall N (r ^ 2)) := hlow

/-- Explicit constant in the single-link `(N² - 1)`-dimensional Gaussian Haar integral upper bound. -/
noncomputable def sunGaussPeelConst (N : ℕ) : ℝ :=
  sunLiePackConst N * ((2 * (N : ℝ)) ^ (((N ^ 2 - 1 : ℕ) : ℝ) / 2)) *
    (1 + 3 * (8 : ℝ) ^ (N ^ 2 - 1) * ((N ^ 2 - 1).factorial : ℝ))

private theorem finite_shell_cover_sunFrobBall {N : ℕ} (s : ℝ) :
    ∀ m : ℕ, sunFrobBall N ((((m + 1 : ℕ) : ℝ) * s) ^ 2) ⊆
      sunFrobBall N (s ^ 2) ∪
        ⋃ k ∈ Finset.range m,
          (sunFrobBall N ((((k + 2 : ℕ) : ℝ) * s) ^ 2) \
            sunFrobBall N ((((k + 1 : ℕ) : ℝ) * s) ^ 2)) := by
  intro m
  induction m with
  | zero =>
      intro W hW
      left
      simpa using hW
  | succ m ih =>
      intro W hW
      by_cases hm : W ∈ sunFrobBall N ((((m + 1 : ℕ) : ℝ) * s) ^ 2)
      · rcases ih hm with h0 | hk
        · exact Or.inl h0
        · right
          rcases Set.mem_iUnion₂.mp hk with ⟨k, hk_mem, hWk⟩
          exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range_succ_iff.mpr
            (le_of_lt (Finset.mem_range.mp hk_mem)), hWk⟩
      · right
        refine Set.mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), ?_⟩
        exact ⟨by simpa [Nat.add_assoc] using hW, hm⟩

/-- **Single-Link `(N² - 1)`-Dimensional Gaussian Haar Integral Upper Bound**:
For every `N ≥ 2` and every `β > 0`,
`∫ W : SUN N, exp(-(β / (2 * N)) * frobNormSq (W.1 - 1)) ∂(sunHaar N) ≤ sunGaussPeelConst N * β ^ (-((N² - 1 : ℝ) / 2))`. -/
theorem integral_exp_neg_frobNormSq_le_lieDim {N : ℕ} (hN : 2 ≤ N) {β : ℝ} (hβ : 0 < β) :
    (∫ W : SUN N, Real.exp (-(β / (2 * (N : ℝ))) * frobNormSq (W.1 - 1)) ∂(sunHaar N)) ≤
      sunGaussPeelConst N * (β ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2))) := by
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let d : ℕ := N ^ 2 - 1
  set s : ℝ := Real.sqrt ((2 * (N : ℝ)) / β)
  have hs_pos : 0 < s := by dsimp only [s]; positivity
  have hs_sq : s ^ 2 = (2 * (N : ℝ)) / β := Real.sq_sqrt (by positivity)
  set M : ℕ := Nat.ceil (Real.sqrt (2 * β)) + 1
  have huniv_sub : (Set.univ : Set (SUN N)) ⊆
      sunFrobBall N ((((M + 1 : ℕ) : ℝ) * s) ^ 2) := by
    intro W _
    have hU : W.1 ∈ Matrix.unitaryGroup (Fin N) ℂ :=
      (Matrix.mem_specialUnitaryGroup_iff.mp W.2).1
    have hfrob_le : frobNormSq (W.1 - 1) ≤ 4 * (N : ℝ) := by
      rw [frobNormSq_sub_one_of_mem_unitaryGroup hU]
      have htr := abs_re_trace_le_dim_of_mem_unitaryGroup hU
      have hge : -(N : ℝ) ≤ W.1.trace.re := (abs_le.mp htr).1
      linarith
    have hMs_ge : 2 * Real.sqrt (N : ℝ) ≤ ((M + 1 : ℕ) : ℝ) * s := by
      have hM_ge : Real.sqrt (2 * β) ≤ ((M + 1 : ℕ) : ℝ) := by
        have hc : Real.sqrt (2 * β) ≤ (Nat.ceil (Real.sqrt (2 * β)) : ℝ) := Nat.le_ceil _
        dsimp only [M]; push_cast; linarith
      calc 2 * Real.sqrt (N : ℝ)
          = Real.sqrt (2 * β) * Real.sqrt ((2 * (N : ℝ)) / β) := by
              rw [← Real.sqrt_mul (by positivity)]
              have hrew : (2 * β) * ((2 * (N : ℝ)) / β) = 4 * (N : ℝ) := by
                field_simp [ne_of_gt hβ]; ring
              rw [hrew, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
                show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        _ ≤ ((M + 1 : ℕ) : ℝ) * s :=
            mul_le_mul_of_nonneg_right hM_ge (le_of_lt hs_pos)
    have hMs_sq : 4 * (N : ℝ) ≤ (((M + 1 : ℕ) : ℝ) * s) ^ 2 := by
      calc 4 * (N : ℝ) = (2 * Real.sqrt (N : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (le_of_lt hNr_pos)]; ring
        _ ≤ (((M + 1 : ℕ) : ℝ) * s) ^ 2 :=
            pow_le_pow_left₀ (by positivity) hMs_ge 2
    exact le_trans hfrob_le hMs_sq
  let B0 : Set (SUN N) := sunFrobBall N (s ^ 2)
  let Bk : ℕ → Set (SUN N) := fun k => sunFrobBall N ((((k + 2 : ℕ) : ℝ) * s) ^ 2)
  let g : SUN N → ℝ := fun W => Real.exp (-(β / (2 * (N : ℝ))) * frobNormSq (W.1 - 1))
  let G : SUN N → ℝ := fun W =>
    B0.indicator (fun _ => (1 : ℝ)) W +
      ∑ k ∈ Finset.range M,
        (Bk k).indicator (fun _ => Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2))) W
  have hpt : ∀ W : SUN N, g W ≤ G W := by
    intro W
    have hcov := finite_shell_cover_sunFrobBall s M (huniv_sub (Set.mem_univ W))
    have hsum_nn : ∀ S : Finset ℕ,
        0 ≤ ∑ k ∈ S, (Bk k).indicator (fun _ => Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2))) W :=
      fun S => Finset.sum_nonneg fun k _ =>
        Set.indicator_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)) W
    rcases hcov with hW0 | hWk
    · have hg1 : g W ≤ 1 := by
        dsimp only [g]
        exact Real.exp_le_one_iff.mpr
          (mul_nonpos_of_nonpos_of_nonneg (by linarith [div_pos hβ (by positivity : (0 : ℝ) < 2 * N)])
            (frobNormSq_nonneg _))
      have hB0W : B0.indicator (fun _ => (1 : ℝ)) W = 1 := Set.indicator_of_mem hW0 _
      dsimp only [G]
      linarith [hsum_nn (Finset.range M)]
    · rcases Set.mem_iUnion₂.mp hWk with ⟨k₀, hk₀_mem, hWk₀_in, hWk₀_out⟩
      have hfrob_gt : (((k₀ + 1 : ℕ) : ℝ) * s) ^ 2 < frobNormSq (W.1 - 1) :=
        lt_of_not_ge hWk₀_out
      have hg_le : g W ≤ Real.exp (-(((k₀ + 1 : ℕ) : ℝ) ^ 2)) := by
        dsimp only [g]
        apply Real.exp_le_exp.mpr
        have hmul : (((k₀ + 1 : ℕ) : ℝ) ^ 2) ≤ (β / (2 * (N : ℝ))) * frobNormSq (W.1 - 1) := by
          have h1 : (β / (2 * (N : ℝ))) * ((((k₀ + 1 : ℕ) : ℝ) * s) ^ 2) ≤
              (β / (2 * (N : ℝ))) * frobNormSq (W.1 - 1) :=
            mul_le_mul_of_nonneg_left (le_of_lt hfrob_gt) (by positivity)
          have h2 : (β / (2 * (N : ℝ))) * ((((k₀ + 1 : ℕ) : ℝ) * s) ^ 2) =
              ((k₀ + 1 : ℕ) : ℝ) ^ 2 := by
            rw [mul_pow, hs_sq]
            field_simp [ne_of_gt hβ, ne_of_gt hNr_pos]
          linarith
        linarith
      have hBk₀W : (Bk k₀).indicator (fun _ => Real.exp (-(((k₀ + 1 : ℕ) : ℝ) ^ 2))) W =
          Real.exp (-(((k₀ + 1 : ℕ) : ℝ) ^ 2)) := Set.indicator_of_mem hWk₀_in _
      have hsingle : Real.exp (-(((k₀ + 1 : ℕ) : ℝ) ^ 2)) ≤
          ∑ k ∈ Finset.range M,
            (Bk k).indicator (fun _ => Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2))) W := by
        rw [← hBk₀W]
        exact Finset.single_le_sum
          (f := fun k => (Bk k).indicator (fun _ => Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2))) W)
          (fun k _ => Set.indicator_nonneg (fun _ _ => le_of_lt (Real.exp_pos _)) W) hk₀_mem
      have hB0_nn : 0 ≤ B0.indicator (fun _ => (1 : ℝ)) W :=
        Set.indicator_nonneg (fun _ _ => zero_le_one) W
      dsimp only [G]
      linarith
  have hg_int : Integrable g (sunHaar N) := by
    have hcont : Continuous g := by
      dsimp only [g]
      have hfrob : Continuous (fun W : SUN N => frobNormSq (W.1 - 1)) := by
        unfold frobNormSq
        refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
        have hm : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) := by
          change Continuous (fun A : Fin N → Fin N → ℂ => A i j)
          exact (continuous_apply j).comp (continuous_apply i)
        exact (((hm.comp continuous_subtype_val).sub continuous_const).norm).pow 2
      exact Real.continuous_exp.comp (continuous_const.mul hfrob)
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hB0_int : Integrable (B0.indicator (fun _ => (1 : ℝ))) (sunHaar N) :=
    (integrable_const (1 : ℝ)).indicator (measurableSet_sunFrobBall N (s ^ 2))
  have hBk_int : ∀ k : ℕ, Integrable
      ((Bk k).indicator (fun _ => Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)))) (sunHaar N) :=
    fun k => (integrable_const _).indicator
      (measurableSet_sunFrobBall N ((((k + 2 : ℕ) : ℝ) * s) ^ 2))
  have hG_int : Integrable G (sunHaar N) :=
    hB0_int.add (integrable_finsetSum _ fun k _ => hBk_int k)
  have hint_le : (∫ W : SUN N, g W ∂(sunHaar N)) ≤
      (sunHaar N).real B0 +
        ∑ k ∈ Finset.range M,
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) * (sunHaar N).real (Bk k) := by
    calc (∫ W : SUN N, g W ∂(sunHaar N))
        ≤ ∫ W : SUN N, G W ∂(sunHaar N) := integral_mono hg_int hG_int hpt
      _ = (∫ W : SUN N, B0.indicator (fun _ => (1 : ℝ)) W ∂(sunHaar N)) +
            ∫ W : SUN N, (∑ k ∈ Finset.range M,
              (Bk k).indicator (fun _ => Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2))) W) ∂(sunHaar N) :=
          integral_add hB0_int (integrable_finsetSum _ fun k _ => hBk_int k)
      _ = (sunHaar N).real B0 +
            ∑ k ∈ Finset.range M,
              Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) * (sunHaar N).real (Bk k) := by
          rw [integral_indicator_const _ (measurableSet_sunFrobBall N (s ^ 2)),
            smul_eq_mul, mul_one, integral_finsetSum _ (fun k _ => hBk_int k)]
          congr 1
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [integral_indicator_const _
            (measurableSet_sunFrobBall N ((((k + 2 : ℕ) : ℝ) * s) ^ 2)),
            smul_eq_mul, mul_comm]
  have hB0_bd : (sunHaar N).real B0 ≤ sunLiePackConst N * s ^ d :=
    sunFrobBall_measureReal_le_lieDim hN (le_of_lt hs_pos)
  have hBk_bd : ∀ k : ℕ,
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) * (sunHaar N).real (Bk k) ≤
        sunLiePackConst N * s ^ d *
          ((8 : ℝ) ^ d * (d.factorial : ℝ) * ((3 / 4 : ℝ) ^ (k + 1))) := by
    intro k
    have hv := sunFrobBall_measureReal_le_lieDim hN
      (by positivity : 0 ≤ ((k + 2 : ℕ) : ℝ) * s)
    have hquad : (((k + 2 : ℕ) : ℝ) ^ 2) / 8 + (((k + 1 : ℕ) : ℝ)) / 2 ≤
        ((k + 1 : ℕ) : ℝ) ^ 2 := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      push_cast
      nlinarith [sq_nonneg (k : ℝ)]
    have hexp_split : Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) ≤
        Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2) / 8)) *
          Real.exp (-((((k + 1 : ℕ) : ℝ)) / 2)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      linarith
    have hpoly_exp : ((k + 2 : ℕ) : ℝ) ^ d *
        Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2) / 8)) ≤ (8 : ℝ) ^ d * (d.factorial : ℝ) := by
      have hu := Real.pow_div_factorial_le_exp ((((k + 2 : ℕ) : ℝ) ^ 2) / 8) (by positivity) d
      have hfac_pos : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
      have hmul := (div_le_iff₀ hfac_pos).mp hu
      have hk2_ge1 : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 2)
      have hpow_le : ((k + 2 : ℕ) : ℝ) ^ d ≤ (((k + 2 : ℕ) : ℝ) ^ 2) ^ d :=
        pow_le_pow_left₀ (by positivity) (by nlinarith) d
      have h8 : (((k + 2 : ℕ) : ℝ) ^ 2 / 8) ^ d =
          (((k + 2 : ℕ) : ℝ) ^ 2) ^ d / (8 : ℝ) ^ d := div_pow _ _ _
      rw [h8, div_le_iff₀ (by positivity : (0 : ℝ) < (8 : ℝ) ^ d)] at hmul
      have hstep : ((k + 2 : ℕ) : ℝ) ^ d ≤
          Real.exp ((((k + 2 : ℕ) : ℝ) ^ 2) / 8) * (d.factorial : ℝ) * (8 : ℝ) ^ d :=
        le_trans hpow_le hmul
      calc ((k + 2 : ℕ) : ℝ) ^ d * Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2) / 8))
          ≤ (Real.exp ((((k + 2 : ℕ) : ℝ) ^ 2) / 8) * (d.factorial : ℝ) * (8 : ℝ) ^ d) *
              Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2) / 8)) :=
            mul_le_mul_of_nonneg_right hstep (le_of_lt (Real.exp_pos _))
        _ = (8 : ℝ) ^ d * (d.factorial : ℝ) *
              (Real.exp ((((k + 2 : ℕ) : ℝ) ^ 2) / 8) *
                Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2) / 8))) := by ring
        _ = (8 : ℝ) ^ d * (d.factorial : ℝ) := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    have hexp_geom : Real.exp (-((((k + 1 : ℕ) : ℝ)) / 2)) ≤ (3 / 4 : ℝ) ^ (k + 1) := by
      have hrew : -((((k + 1 : ℕ) : ℝ)) / 2) = (k + 1 : ℕ) * (-1 / 2 : ℝ) := by ring
      rw [hrew, Real.exp_nat_mul]
      have hbase : Real.exp (-1 / 2 : ℝ) ≤ 3 / 4 := by
        have h1 : (3 / 2 : ℝ) ≤ Real.exp (1 / 2 : ℝ) := by
          have ha := Real.add_one_le_exp (1 / 2 : ℝ)
          linarith
        have hprod : Real.exp (-1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = 1 := by
          rw [← Real.exp_add]; norm_num
        have hexp_pos : 0 < Real.exp (-1 / 2 : ℝ) := Real.exp_pos _
        nlinarith
      exact pow_le_pow_left₀ (le_of_lt (Real.exp_pos _)) hbase (k + 1)
    have hpack_nn : 0 ≤ sunLiePackConst N := by unfold sunLiePackConst; positivity
    calc Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) * (sunHaar N).real (Bk k)
        ≤ Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) *
            (sunLiePackConst N * (((k + 2 : ℕ) : ℝ) * s) ^ d) :=
          mul_le_mul_of_nonneg_left hv (le_of_lt (Real.exp_pos _))
      _ = sunLiePackConst N * s ^ d *
            (((k + 2 : ℕ) : ℝ) ^ d * Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2))) := by
          rw [mul_pow]; ring
      _ ≤ sunLiePackConst N * s ^ d *
            (((k + 2 : ℕ) : ℝ) ^ d *
              (Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2) / 8)) *
                Real.exp (-((((k + 1 : ℕ) : ℝ)) / 2)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul_of_nonneg_left hexp_split (by positivity)
      _ = sunLiePackConst N * s ^ d *
            ((((k + 2 : ℕ) : ℝ) ^ d * Real.exp (-((((k + 2 : ℕ) : ℝ) ^ 2) / 8))) *
              Real.exp (-((((k + 1 : ℕ) : ℝ)) / 2))) := by ring
      _ ≤ sunLiePackConst N * s ^ d *
            (((8 : ℝ) ^ d * (d.factorial : ℝ)) * ((3 / 4 : ℝ) ^ (k + 1))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact mul_le_mul hpoly_exp hexp_geom (le_of_lt (Real.exp_pos _)) (by positivity)
      _ = sunLiePackConst N * s ^ d *
            ((8 : ℝ) ^ d * (d.factorial : ℝ) * ((3 / 4 : ℝ) ^ (k + 1))) := by ring
  have hgeom_sum : (∑ k ∈ Finset.range M, ((3 / 4 : ℝ) ^ (k + 1))) ≤ 3 := by
    have htele : ∀ m : ℕ, (∑ k ∈ Finset.range m, ((3 / 4 : ℝ) ^ (k + 1))) =
        3 * (1 - (3 / 4 : ℝ) ^ m) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          rw [Finset.sum_range_succ, ih, pow_succ]
          ring
    rw [htele M]
    have hp : 0 ≤ (3 / 4 : ℝ) ^ M := by positivity
    linarith
  have hsum_bd : (∑ k ∈ Finset.range M,
      Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) * (sunHaar N).real (Bk k)) ≤
      sunLiePackConst N * s ^ d * (3 * (8 : ℝ) ^ d * (d.factorial : ℝ)) := by
    calc (∑ k ∈ Finset.range M,
          Real.exp (-(((k + 1 : ℕ) : ℝ) ^ 2)) * (sunHaar N).real (Bk k))
        ≤ ∑ k ∈ Finset.range M,
            sunLiePackConst N * s ^ d *
              ((8 : ℝ) ^ d * (d.factorial : ℝ) * ((3 / 4 : ℝ) ^ (k + 1))) :=
          Finset.sum_le_sum fun k _ => hBk_bd k
      _ = sunLiePackConst N * s ^ d * ((8 : ℝ) ^ d * (d.factorial : ℝ)) *
            ∑ k ∈ Finset.range M, ((3 / 4 : ℝ) ^ (k + 1)) := by
          have hfac : ∀ k : ℕ,
              sunLiePackConst N * s ^ d *
                  ((8 : ℝ) ^ d * (d.factorial : ℝ) * ((3 / 4 : ℝ) ^ (k + 1))) =
                (sunLiePackConst N * s ^ d * ((8 : ℝ) ^ d * (d.factorial : ℝ))) *
                  ((3 / 4 : ℝ) ^ (k + 1)) := fun _ => by ring
          simp_rw [hfac, ← Finset.mul_sum]
      _ ≤ sunLiePackConst N * s ^ d * ((8 : ℝ) ^ d * (d.factorial : ℝ)) * 3 :=
          mul_le_mul_of_nonneg_left hgeom_sum
            (by unfold sunLiePackConst; positivity)
      _ = sunLiePackConst N * s ^ d * (3 * (8 : ℝ) ^ d * (d.factorial : ℝ)) := by ring
  have hsd_eq : s ^ d = ((2 * (N : ℝ)) ^ ((d : ℝ) / 2)) * (β ^ (-((d : ℝ) / 2))) := by
    dsimp only [s]
    rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]
    have hexp : (1 / 2 : ℝ) * (d : ℝ) = (d : ℝ) / 2 := by ring
    rw [hexp, Real.div_rpow (by positivity) (le_of_lt hβ),
      Real.rpow_neg (le_of_lt hβ), div_eq_mul_inv]
  calc (∫ W : SUN N, g W ∂(sunHaar N))
      ≤ sunLiePackConst N * s ^ d +
          sunLiePackConst N * s ^ d * (3 * (8 : ℝ) ^ d * (d.factorial : ℝ)) := by
        linarith
    _ = sunLiePackConst N * (1 + 3 * (8 : ℝ) ^ d * (d.factorial : ℝ)) * s ^ d := by ring
    _ = sunGaussPeelConst N * (β ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2))) := by
        rw [hsd_eq]
        unfold sunGaussPeelConst
        dsimp only [d]
        ring

/-! ### Section 4: 4D Comb Spanning-Tree Gauge Fixing (`3 |Site4D L| + 1` Chords) and Stage-1 Slice-by-Slice Haar Peeling (`3 (L 3 - 1) L 0 L 1 L 2` Links) -/

/-- **Single-Coordinate `configHaar` Re-Randomization Identity**:
Replacing link `e₀` by a fresh independent `sunHaar N` variable leaves the expectation of any
continuous observable on `GaugeConfig N L` invariant. -/
theorem integral_configHaar_eq_integral_update {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    (e₀ : Link4D L) {Φ : GaugeConfig N L → ℝ} (hΦ : Continuous Φ) :
    ∫ U : GaugeConfig N L, Φ U ∂(configHaar N L) =
      ∫ U : GaugeConfig N L,
        (∫ W : SUN N, Φ (Function.update U e₀ W) ∂(sunHaar N)) ∂(configHaar N L) := by
  have hmul_eq : ∀ (U : GaugeConfig N L) (W : SUN N),
      U * Function.update (1 : GaugeConfig N L) e₀ W =
        Function.update U e₀ (U e₀ * W) := by
    intro U W
    funext e
    by_cases he : e = e₀
    · subst he; simp
    · simp [he]
  have hstep1 : ∀ W : SUN N,
      ∫ U : GaugeConfig N L, Φ (Function.update U e₀ (U e₀ * W)) ∂(configHaar N L) =
        ∫ U : GaugeConfig N L, Φ U ∂(configHaar N L) := by
    intro W
    have hfn : (fun U : GaugeConfig N L => Φ (Function.update U e₀ (U e₀ * W))) =
        fun U : GaugeConfig N L => Φ (U * Function.update (1 : GaugeConfig N L) e₀ W) := by
      funext U; rw [hmul_eq]
    rw [hfn]
    exact integral_mul_right_eq_self (μ := configHaar N L) Φ
      (Function.update (1 : GaugeConfig N L) e₀ W)
  have hcont_prod : Continuous (fun p : SUN N × GaugeConfig N L =>
      Φ (Function.update p.2 e₀ (p.2 e₀ * p.1))) := by
    refine hΦ.comp (continuous_pi fun e => ?_)
    by_cases he : e = e₀
    · subst he
      have hfn : (fun p : SUN N × GaugeConfig N L =>
          Function.update p.2 e (p.2 e * p.1) e) =
          fun p : SUN N × GaugeConfig N L => p.2 e * p.1 := by
        funext p; simp
      rw [hfn]
      exact ((continuous_apply e).comp continuous_snd).mul continuous_fst
    · have hfn : (fun p : SUN N × GaugeConfig N L =>
          Function.update p.2 e₀ (p.2 e₀ * p.1) e) =
          fun p : SUN N × GaugeConfig N L => p.2 e := by
        funext p; simp [he]
      rw [hfn]
      exact (continuous_apply e).comp continuous_snd
  have hint_prod : Integrable
      (Function.uncurry fun (W : SUN N) (U : GaugeConfig N L) =>
        Φ (Function.update U e₀ (U e₀ * W)))
      ((sunHaar N).prod (configHaar N L)) := by
    have hfn : (Function.uncurry fun (W : SUN N) (U : GaugeConfig N L) =>
        Φ (Function.update U e₀ (U e₀ * W))) =
        fun p : SUN N × GaugeConfig N L => Φ (Function.update p.2 e₀ (p.2 e₀ * p.1)) := by
      funext ⟨W, U⟩; rfl
    rw [hfn]
    exact hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc ∫ U : GaugeConfig N L, Φ U ∂(configHaar N L)
      = ∫ _W : SUN N, (∫ U : GaugeConfig N L, Φ U ∂(configHaar N L)) ∂(sunHaar N) := by
          simp [Measure.real, measure_univ]
    _ = ∫ W : SUN N,
          (∫ U : GaugeConfig N L,
            Φ (Function.update U e₀ (U e₀ * W)) ∂(configHaar N L)) ∂(sunHaar N) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun W => (hstep1 W).symm)
    _ = ∫ U : GaugeConfig N L,
          (∫ W : SUN N,
            Φ (Function.update U e₀ (U e₀ * W)) ∂(sunHaar N)) ∂(configHaar N L) :=
          integral_integral_swap hint_prod
    _ = ∫ U : GaugeConfig N L,
          (∫ W : SUN N, Φ (Function.update U e₀ W) ∂(sunHaar N)) ∂(configHaar N L) := by
          refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
          exact integral_mul_left_eq_self (μ := sunHaar N)
            (fun W => Φ (Function.update U e₀ W)) (U e₀)

private theorem zmod_val_add_one_of_lt {n : ℕ} [NeZero n] {z : ZMod n}
    (h : z.val + 1 < n) : (z + 1).val = z.val + 1 := by
  have heq : z + 1 = ((z.val + 1 : ℕ) : ZMod n) := by
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val]
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt h]

private theorem zmod_val_sub_one_of_ne_zero {n : ℕ} [NeZero n] {z : ZMod n}
    (hz : z ≠ 0) : (z - 1).val + 1 = z.val ∧ (z - 1).val + 1 < n := by
  have hpos : 0 < z.val := Nat.pos_of_ne_zero fun h0 => hz ((ZMod.val_eq_zero z).mp h0)
  have hlt : z.val < n := z.val_lt
  set k : ℕ := z.val - 1
  have hk_add : k + 1 = z.val := Nat.sub_add_cancel hpos
  have hk_lt : k < n := by omega
  have heq : z - 1 = (k : ZMod n) := by
    have h1 : ((k : ZMod n) + 1) = z := by
      calc (k : ZMod n) + 1 = ((k + 1 : ℕ) : ZMod n) := by rw [Nat.cast_add, Nat.cast_one]
        _ = ((z.val : ℕ) : ZMod n) := by rw [hk_add]
        _ = z := ZMod.natCast_zmod_val z
    rw [← h1, add_sub_cancel_right]
  rw [heq, ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt, hk_add]
  exact ⟨rfl, hlt⟩

/-- Comb axial spanning-tree predicate on the 4D periodic torus `Link4D L`:
link `e = (x, μ)` belongs to the spanning tree iff `(x μ).val + 1 < L μ` and `(x ν).val = 0` for
all `ν > μ`. -/
def isCombTreeLink {L : Fin 4 → ℕ} (e : Link4D L) : Bool :=
  decide ((e.1 e.2).val + 1 < L e.2 ∧ ∀ ν : Fin 4, e.2 < ν → (e.1 ν).val = 0)

theorem isCombTreeLink_iff {L : Fin 4 → ℕ} (e : Link4D L) :
    isCombTreeLink e = true ↔
      ((e.1 e.2).val + 1 < L e.2 ∧ ∀ ν : Fin 4, e.2 < ν → (e.1 ν).val = 0) := by
  simp [isCombTreeLink]

/-- Exact bijection between the comb axial spanning-tree links of `Link4D L` and the non-origin
sites `{ x : Site4D L // x ≠ 0 }`, mapping each tree link `e = (y, μ)` to `shiftSite y μ`. -/
def combTreeLinkEquivNonzeroSite (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    { e : Link4D L // isCombTreeLink e = true } ≃ { x : Site4D L // x ≠ 0 } where
  toFun e :=
    ⟨shiftSite e.1.1 e.1.2, by
      have he := (isCombTreeLink_iff e.1).mp e.2
      intro h0
      have hcoord : shiftSite e.1.1 e.1.2 e.1.2 = 0 := congrFun h0 e.1.2
      simp only [shiftSite, Function.update_self] at hcoord
      have hval := zmod_val_add_one_of_lt he.1
      rw [hcoord, ZMod.val_zero] at hval
      omega⟩
  invFun x :=
    let S : Finset (Fin 4) := Finset.univ.filter (fun μ : Fin 4 => x.1 μ ≠ 0)
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply x.2
      funext μ
      by_contra hμ
      have hm : μ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩
      rw [hempty] at hm
      exact Finset.notMem_empty μ hm
    let μ := S.max' hSne
    ⟨(Function.update x.1 μ (x.1 μ - 1), μ), by
      rw [isCombTreeLink_iff]
      dsimp only
      have hμ_mem : μ ∈ S := Finset.max'_mem S hSne
      have hxμ_ne : x.1 μ ≠ 0 := (Finset.mem_filter.mp hμ_mem).2
      have hsub := zmod_val_sub_one_of_ne_zero hxμ_ne
      refine ⟨?_, ?_⟩
      · simpa only [Function.update_self] using hsub.2
      · intro ν hlt
        have hν_ne : ν ≠ μ := ne_of_gt hlt
        rw [Function.update_of_ne hν_ne]
        have hnot : ν ∉ S := fun hmem => not_lt_of_ge (Finset.le_max' S ν hmem) hlt
        have hxν0 : x.1 ν = 0 := by
          by_contra hne0
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ ν, hne0⟩)
        rw [hxν0, ZMod.val_zero]⟩
  left_inv e := by
    rcases e with ⟨⟨y, μ⟩, he⟩
    have htree := (isCombTreeLink_iff (y, μ)).mp he
    ext : 1
    dsimp only
    set x : Site4D L := shiftSite y μ
    let S : Finset (Fin 4) := Finset.univ.filter (fun ν : Fin 4 => x ν ≠ 0)
    have hμ_in_S : μ ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ μ, ?_⟩
      dsimp only [x, shiftSite]
      rw [Function.update_self]
      intro h0
      have hv := zmod_val_add_one_of_lt htree.1
      rw [h0, ZMod.val_zero] at hv
      omega
    have hSne : S.Nonempty := ⟨μ, hμ_in_S⟩
    have hmax_eq : S.max' hSne = μ := by
      apply le_antisymm
      · refine Finset.max'_le S hSne μ fun ν hν => ?_
        by_contra hnot_le
        have hgt : μ < ν := lt_of_not_ge hnot_le
        have hxν : x ν = y ν := by
          dsimp only [x, shiftSite]
          exact Function.update_of_ne (ne_of_gt hgt) _ _
        have hyν0 : y ν = 0 := (ZMod.val_eq_zero (y ν)).mp (htree.2 ν hgt)
        exact (Finset.mem_filter.mp hν).2 (hxν.trans hyν0)
      · exact Finset.le_max' S μ hμ_in_S
    refine Prod.ext ?_ hmax_eq
    rw [hmax_eq]
    funext ν
    dsimp only [x]
    by_cases hν : ν = μ
    · subst hν
      simp [shiftSite]
    · simp [shiftSite, hν]
  right_inv x := by
    ext : 1
    funext μ'
    dsimp only [shiftSite]
    let S : Finset (Fin 4) := Finset.univ.filter (fun μ : Fin 4 => x.1 μ ≠ 0)
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply x.2; funext μ; by_contra hμ
      have hm : μ ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ μ, hμ⟩
      rw [hempty] at hm; exact Finset.notMem_empty μ hm
    by_cases h : μ' = S.max' hSne
    · rw [h, Function.update_self, Function.update_self, sub_add_cancel]
    · rw [Function.update_of_ne h, Function.update_of_ne h]

theorem card_combTreeLink (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card { e : Link4D L // isCombTreeLink e = true } = Fintype.card (Site4D L) - 1 := by
  rw [Fintype.card_congr (combTreeLinkEquivNonzeroSite L)]
  let e0 : { x : Site4D L // x ≠ 0 } ≃
      { x : Site4D L // x ∈ (Finset.univ : Finset (Site4D L)).erase 0 } :=
    { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
      invFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e0, Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ 0),
    Finset.card_univ]

theorem card_combChordLink (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    Fintype.card { e : Link4D L // isCombTreeLink e = false } =
      3 * Fintype.card (Site4D L) + 1 := by
  have hsum : Fintype.card { e : Link4D L // isCombTreeLink e = true } +
      Fintype.card { e : Link4D L // isCombTreeLink e = false } =
      Fintype.card (Link4D L) := by
    have hcompl : Fintype.card { e : Link4D L // isCombTreeLink e = false } =
        Fintype.card { e : Link4D L // ¬ (isCombTreeLink e = true) } :=
      Fintype.card_congr
        { toFun := fun e => ⟨e.1, by simp [e.2]⟩
          invFun := fun e => ⟨e.1, Bool.eq_false_iff.mpr e.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
    rw [hcompl, ← Fintype.card_sum]
    exact Fintype.card_congr (Equiv.sumCompl (fun e : Link4D L => isCombTreeLink e = true))
  have hlink : Fintype.card (Link4D L) = 4 * Fintype.card (Site4D L) := by
    change Fintype.card (Site4D L × Fin 4) = _
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have hsite_pos : 1 ≤ Fintype.card (Site4D L) :=
    Fintype.card_pos_iff.mpr ⟨0⟩
  rw [card_combTreeLink, hlink] at hsum
  omega

/-- Subtree cut predicate associated to a comb spanning-tree link `e₀ = (x₀, μ₀)`:
`y` lies on the distal side of `e₀` iff `y α = x₀ α` for all `α < μ₀` and
`(x₀ μ₀).val + 1 ≤ (y μ₀).val`. -/
def inCombSubtree {L : Fin 4 → ℕ} (e₀ : Link4D L) (y : Site4D L) : Bool :=
  decide ((∀ α : Fin 4, α < e₀.2 → y α = e₀.1 α) ∧ (e₀.1 e₀.2).val + 1 ≤ (y e₀.2).val)

private theorem inCombSubtree_iff {L : Fin 4 → ℕ} (e₀ : Link4D L) (y : Site4D L) :
    inCombSubtree e₀ y = true ↔
      ((∀ α : Fin 4, α < e₀.2 → y α = e₀.1 α) ∧ (e₀.1 e₀.2).val + 1 ≤ (y e₀.2).val) := by
  simp [inCombSubtree]

private theorem inCombSubtree_cut_properties {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {e₀ : Link4D L} (he₀ : isCombTreeLink e₀ = true) :
    inCombSubtree e₀ e₀.1 = false ∧
      inCombSubtree e₀ (shiftSite e₀.1 e₀.2) = true ∧
      ∀ e : Link4D L, isCombTreeLink e = true → e ≠ e₀ →
        inCombSubtree e₀ e.1 = inCombSubtree e₀ (shiftSite e.1 e.2) := by
  have h0 := (isCombTreeLink_iff e₀).mp he₀
  refine ⟨?_, ?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro h
    have h' := (inCombSubtree_iff e₀ e₀.1).mp h
    omega
  · rw [inCombSubtree_iff]
    refine ⟨fun α hα => ?_, ?_⟩
    · dsimp only [shiftSite]
      exact Function.update_of_ne (ne_of_lt hα) _ _
    · dsimp only [shiftSite]
      rw [Function.update_self, zmod_val_add_one_of_lt h0.1]
  · intro e he hne
    have htree := (isCombTreeLink_iff e).mp he
    apply Bool.eq_iff_iff.mpr
    simp only [inCombSubtree_iff]
    rcases lt_trichotomy e.2 e₀.2 with hlt | heq_dir | hgt
    · have he_val0 : (e.1 e₀.2).val = 0 := htree.2 e₀.2 hlt
      have hshift_val0 : (shiftSite e.1 e.2 e₀.2).val = 0 := by
        dsimp only [shiftSite]
        rw [Function.update_of_ne (ne_of_gt hlt)]
        exact he_val0
      constructor <;> intro h
      · exfalso; have := h.2; omega
      · exfalso; have := h.2; omega
    · have hsame_lt : (∀ α : Fin 4, α < e₀.2 → shiftSite e.1 e.2 α = e₀.1 α) ↔
          (∀ α : Fin 4, α < e₀.2 → e.1 α = e₀.1 α) := by
        refine ⟨fun h α hα => ?_, fun h α hα => ?_⟩
        · have hs : shiftSite e.1 e.2 α = e.1 α := by
            dsimp only [shiftSite]
            exact Function.update_of_ne (by rw [heq_dir]; exact ne_of_lt hα) _ _
          rw [← hs]; exact h α hα
        · dsimp only [shiftSite]
          rw [Function.update_of_ne (by rw [heq_dir]; exact ne_of_lt hα)]
          exact h α hα
      by_cases hall_lt : ∀ α : Fin 4, α < e₀.2 → e.1 α = e₀.1 α
      · have hcoord_ne : e.1 e₀.2 ≠ e₀.1 e₀.2 := by
          intro hcoord_eq
          apply hne
          refine Prod.ext (funext fun ν => ?_) heq_dir
          rcases lt_trichotomy ν e₀.2 with hν_lt | rfl | hν_gt
          · exact hall_lt ν hν_lt
          · exact hcoord_eq
          · have h1 : e.1 ν = 0 := (ZMod.val_eq_zero _).mp (htree.2 ν (by rwa [heq_dir]))
            have h2 : e₀.1 ν = 0 := (ZMod.val_eq_zero _).mp (h0.2 ν hν_gt)
            exact h1.trans h2.symm
        have hval_ne : (e.1 e₀.2).val ≠ (e₀.1 e₀.2).val := fun hv =>
          hcoord_ne (ZMod.val_injective (L e₀.2) hv)
        have hshift_val : (shiftSite e.1 e.2 e₀.2).val = (e.1 e₀.2).val + 1 := by
          have htree' : (e.1 e₀.2).val + 1 < L e₀.2 := by rw [← heq_dir]; exact htree.1
          rw [heq_dir]
          dsimp only [shiftSite]
          rw [Function.update_self]
          exact zmod_val_add_one_of_lt htree'
        rw [hsame_lt, hshift_val]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, by omega⟩, fun ⟨h1, h2⟩ => ⟨h1, by omega⟩⟩
      · have hnot_shift : ¬ (∀ α : Fin 4, α < e₀.2 → shiftSite e.1 e.2 α = e₀.1 α) :=
          fun h => hall_lt (hsame_lt.mp h)
        exact ⟨fun ⟨h1, _⟩ => (hall_lt h1).elim, fun ⟨h1, _⟩ => (hnot_shift h1).elim⟩
    · have hshift_le : ∀ α : Fin 4, α ≤ e₀.2 → shiftSite e.1 e.2 α = e.1 α := by
        intro α hα
        dsimp only [shiftSite]
        exact Function.update_of_ne (ne_of_lt (lt_of_le_of_lt hα hgt)) _ _
      constructor <;> rintro ⟨h1, h2⟩
      · refine ⟨fun α hα => ?_, ?_⟩
        · rw [hshift_le α (le_of_lt hα)]; exact h1 α hα
        · rwa [hshift_le e₀.2 le_rfl]
      · refine ⟨fun α hα => ?_, ?_⟩
        · rw [← hshift_le α (le_of_lt hα)]; exact h1 α hα
        · rwa [← hshift_le e₀.2 le_rfl]

/-- Projection of a 4D gauge configuration onto axial comb gauge (`U e = 1` on every comb
spanning-tree link, `U e` unchanged on all `3 |Site4D L| + 1` chord links). -/
def combTreeProject {N : ℕ} {L : Fin 4 → ℕ} (U : GaugeConfig N L) : GaugeConfig N L :=
  fun e => if isCombTreeLink e then 1 else U e

/-- **Comb Axial Spanning-Tree Gauge-Fixing Integral Identity**:
Every continuous locally `SU(N)` gauge-invariant observable `F : GaugeConfig N L → ℝ` has the
exact same `configHaar N L` integral before and after projecting all `|Site4D L| - 1` comb
spanning-tree links to `1`. -/
theorem integral_gaugeInvariant_eq_combTreeProject {N : ℕ} {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]
    {F : GaugeConfig N L → ℝ} (hF_cont : Continuous F)
    (hF_inv : ∀ (g : Site4D L → SUN N) (U : GaugeConfig N L), F (gaugeTransform g U) = F U) :
    ∫ U : GaugeConfig N L, F U ∂(configHaar N L) =
      ∫ U : GaugeConfig N L, F (combTreeProject U) ∂(configHaar N L) := by
  let proj : Finset (Link4D L) → GaugeConfig N L → GaugeConfig N L :=
    fun T U e => if e ∈ T then 1 else U e
  have hproj_cont : ∀ T : Finset (Link4D L), Continuous (fun U => F (proj T U)) := by
    intro T
    refine hF_cont.comp (continuous_pi fun e => ?_)
    dsimp only [proj]
    by_cases he : e ∈ T
    · simp only [he, ↓reduceIte]; exact continuous_const
    · simp only [he, ↓reduceIte]; exact continuous_apply e
  let T_all : Finset (Link4D L) := Finset.univ.filter (fun e => isCombTreeLink e = true)
  have hproj_all : ∀ U : GaugeConfig N L, proj T_all U = combTreeProject U := by
    intro U; funext e
    dsimp only [proj, combTreeProject, T_all]
    simp [Finset.mem_filter]
  suffices hstep : ∀ T : Finset (Link4D L), T ⊆ T_all →
      ∫ U : GaugeConfig N L, F U ∂(configHaar N L) =
        ∫ U : GaugeConfig N L, F (proj T U) ∂(configHaar N L) by
    simpa only [hproj_all] using hstep T_all (Finset.Subset.refl _)
  intro T
  induction T using Finset.induction_on with
  | empty =>
      intro _
      have hid : ∀ U : GaugeConfig N L, proj ∅ U = U := by
        intro U; funext e; simp [proj]
      simp [hid]
  | @insert e₀ T he₀_notMem ih =>
      intro hsub
      have he₀_tree : isCombTreeLink e₀ = true :=
        (Finset.mem_filter.mp (hsub (Finset.mem_insert_self e₀ T))).2
      have hT_sub : T ⊆ T_all :=
        Finset.Subset.trans (Finset.subset_insert e₀ T) hsub
      rw [ih hT_sub]
      rcases inCombSubtree_cut_properties he₀_tree with ⟨hcut_src, hcut_dst, hcut_other⟩
      let gCut : SUN N → Site4D L → SUN N :=
        fun W y => if inCombSubtree e₀ y then W else 1
      have hg_id : ∀ (U : GaugeConfig N L) (W : SUN N),
          gaugeTransform (gCut W) (proj T (Function.update U e₀ W)) =
            proj (insert e₀ T) (gaugeTransform (gCut W) U) := by
        intro U W
        funext e
        by_cases he_eq : e = e₀
        · subst he_eq
          dsimp only [gaugeTransform, gCut, proj]
          simp [he₀_notMem, hcut_src, hcut_dst]
        · by_cases he_T : e ∈ T
          · have he_tree : isCombTreeLink e = true :=
              (Finset.mem_filter.mp (hT_sub he_T)).2
            have hsame := hcut_other e he_tree he_eq
            have hmem_ins : e ∈ insert e₀ T := Finset.mem_insert_of_mem he_T
            dsimp only [gaugeTransform, gCut, proj]
            simp only [he_T, hmem_ins, ↓reduceIte, mul_one]
            rw [← hsame]
            cases inCombSubtree e₀ e.1 <;> simp
          · have hnot_ins : e ∉ insert e₀ T := by simp [he_eq, he_T]
            dsimp only [gaugeTransform, gCut, proj]
            simp [he_T, hnot_ins, he_eq]
      have hcont_prod : Continuous (fun p : GaugeConfig N L × SUN N =>
          F (proj T (Function.update p.1 e₀ p.2))) := by
        refine (hproj_cont T).comp (continuous_pi fun e => ?_)
        by_cases he : e = e₀
        · subst he
          have hfn : (fun p : GaugeConfig N L × SUN N => Function.update p.1 e p.2 e) =
              Prod.snd := by funext p; simp
          rw [hfn]; exact continuous_snd
        · have hfn : (fun p : GaugeConfig N L × SUN N => Function.update p.1 e₀ p.2 e) =
              fun p => p.1 e := by funext p; simp [he]
          rw [hfn]; exact (continuous_apply e).comp continuous_fst
      have hint_prod : Integrable
          (Function.uncurry fun (U : GaugeConfig N L) (W : SUN N) =>
            F (proj T (Function.update U e₀ W)))
          ((configHaar N L).prod (sunHaar N)) :=
        hcont_prod.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_configHaar_eq_integral_update e₀ (hproj_cont T),
        integral_integral_swap hint_prod]
      have hinner : ∀ W : SUN N,
          (∫ U : GaugeConfig N L,
            F (proj T (Function.update U e₀ W)) ∂(configHaar N L)) =
          ∫ U : GaugeConfig N L, F (proj (insert e₀ T) U) ∂(configHaar N L) := by
        intro W
        have h1 : (fun U : GaugeConfig N L => F (proj T (Function.update U e₀ W))) =
            fun U : GaugeConfig N L =>
              F (proj (insert e₀ T) (gaugeTransform (gCut W) U)) := by
          funext U
          rw [← hg_id U W, hF_inv (gCut W)]
        rw [h1]
        exact integral_gaugeTransform_eq_self (gCut W) (fun V => F (proj (insert e₀ T) V))
      simp_rw [hinner]
      simp [Measure.real, measure_univ]

/-- Non-wrapping `(μ, 3)`-plaquettes (`μ < 3`, `(x 3).val + 1 < L 3`) used in Stage-1 Haar peeling
along axis `3`. Crucially, every plaquette in `stage1PlaqFinset L` has `p.1.2.2 = 3`, so it is
disjoint from any spatial (`μ < ν < 3`) hyperplane defect set! -/
def stage1PlaqFinset (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] : Finset (Plaquette4D L) :=
  Finset.univ.filter (fun p : Plaquette4D L => p.1.2.2 = 3 ∧ (p.1.1 3).val + 1 < L 3)

theorem card_stage1PlaqFinset (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] :
    (stage1PlaqFinset L).card = 3 * (L 3 - 1) * (L 0 * L 1 * L 2) := by
  let mkSite : (ZMod (L 0) × ZMod (L 1) × ZMod (L 2)) × Fin (L 3 - 1) → Site4D L := fun y =>
    Function.update
      (Function.update
        (Function.update (Function.update (0 : Site4D L) 0 y.1.1) 1 y.1.2.1) 2 y.1.2.2)
      3 ((y.2.1 : ℕ) : ZMod (L 3))
  let eSite : { x : Site4D L // (x 3).val + 1 < L 3 } ≃
      (ZMod (L 0) × ZMod (L 1) × ZMod (L 2)) × Fin (L 3 - 1) :=
    { toFun := fun x =>
        ((x.1 0, x.1 1, x.1 2), ⟨(x.1 3).val, by have := x.2; omega⟩)
      invFun := fun y =>
        ⟨mkSite y, by
          have hlt : y.2.1 < L 3 := by have := y.2.2; omega
          have h3 : mkSite y 3 = ((y.2.1 : ℕ) : ZMod (L 3)) := by
            dsimp only [mkSite]; simp
          rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
          have := y.2.2; omega⟩
      left_inv := fun x => by
        ext μ : 2
        fin_cases μ
        · dsimp only [mkSite]; simp
        · dsimp only [mkSite]; simp
        · dsimp only [mkSite]; simp
        · dsimp only [mkSite]
          simp
      right_inv := fun y => by
        rcases y with ⟨⟨z0, z1, z2⟩, ⟨k, hk⟩⟩
        have hlt : k < L 3 := by omega
        have h0 : mkSite ((z0, z1, z2), ⟨k, hk⟩) 0 = z0 := by dsimp only [mkSite]; simp
        have h1 : mkSite ((z0, z1, z2), ⟨k, hk⟩) 1 = z1 := by dsimp only [mkSite]; simp
        have h2 : mkSite ((z0, z1, z2), ⟨k, hk⟩) 2 = z2 := by dsimp only [mkSite]; simp
        have h3 : (mkSite ((z0, z1, z2), ⟨k, hk⟩) 3).val = k := by
          have hm : mkSite ((z0, z1, z2), ⟨k, hk⟩) 3 = ((k : ℕ) : ZMod (L 3)) := by
            dsimp only [mkSite]; simp
          rw [hm, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        ext
        · exact h0
        · exact h1
        · exact h2
        · exact h3 }
  let ePlaq : { p : Plaquette4D L // p ∈ stage1PlaqFinset L } ≃
      { x : Site4D L // (x 3).val + 1 < L 3 } × Fin 3 :=
    { toFun := fun p =>
        have hp : p.1.1.2.2 = 3 ∧ (p.1.1.1 3).val + 1 < L 3 :=
          (Finset.mem_filter.mp p.2).2
        have hlt3 : p.1.1.2.1.val < 3 := by
          have hlt : p.1.1.2.1 < p.1.1.2.2 := p.1.2
          rw [hp.1] at hlt
          exact hlt
        (⟨p.1.1.1, hp.2⟩, ⟨p.1.1.2.1.val, hlt3⟩)
      invFun := fun xm =>
        ⟨⟨(xm.1.1, (⟨xm.2.1, by omega⟩, (3 : Fin 4))),
            by change (⟨xm.2.1, by omega⟩ : Fin 4) < (3 : Fin 4); exact xm.2.2⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, xm.1.2⟩⟩⟩
      left_inv := fun p => by
        rcases p with ⟨⟨⟨x, μ, ν⟩, hμν⟩, hp⟩
        have hp' : ν = 3 ∧ (x 3).val + 1 < L 3 := (Finset.mem_filter.mp hp).2
        have hν : ν = 3 := hp'.1
        subst hν
        rfl
      right_inv := fun xm => rfl }
  rw [← Fintype.card_coe, Fintype.card_congr ePlaq, Fintype.card_prod,
    Fintype.card_congr eSite, Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, ZMod.card, ZMod.card, ZMod.card]
  ring

private theorem stage1_peeling_single_step {N : ℕ} (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    {g1 : SUN N → ℝ} (hg1_cont : Continuous g1)
    {S : Finset (Plaquette4D L)} (hsub : S ⊆ stage1PlaqFinset L)
    {p₀ : Plaquette4D L} (hp₀_S : p₀ ∈ S)
    (hp₀_max : ∀ p ∈ S, (p.1.1 3).val ≤ (p₀.1.1 3).val) :
    (∫ U : GaugeConfig N L,
      (∏ p ∈ S, g1 (plaquetteHolonomy U p)) ∂(configHaar N L)) =
    (∫ U : GaugeConfig N L,
      (∏ p ∈ S.erase p₀, g1 (plaquetteHolonomy U p)) ∂(configHaar N L)) *
      (∫ W : SUN N, g1 W ∂(sunHaar N)) := by
  have hp₀_st : p₀.1.2.2 = 3 ∧ (p₀.1.1 3).val + 1 < L 3 :=
    (Finset.mem_filter.mp (hsub hp₀_S)).2
  let e₀ : Link4D L := (shiftSite p₀.1.1 3, p₀.1.2.1)
  have he₀_dir_ne3 : e₀.2 ≠ 3 := by
    dsimp only [e₀]
    have hlt := p₀.2
    rw [hp₀_st.1] at hlt
    exact ne_of_lt hlt
  have he₀_val3 : (e₀.1 3).val = (p₀.1.1 3).val + 1 := by
    dsimp only [e₀, shiftSite]
    rw [Function.update_self]
    exact zmod_val_add_one_of_lt hp₀_st.2
  have hother_inv : ∀ (U : GaugeConfig N L) (W : SUN N) (p : Plaquette4D L),
      p ∈ S.erase p₀ →
        plaquetteHolonomy (Function.update U e₀ W) p = plaquetteHolonomy U p := by
    intro U W p hp
    rcases Finset.mem_erase.mp hp with ⟨hp_ne, hp_in_S⟩
    have hp_st : p.1.2.2 = 3 ∧ (p.1.1 3).val + 1 < L 3 :=
      (Finset.mem_filter.mp (hsub hp_in_S)).2
    have hp_le : (p.1.1 3).val ≤ (p₀.1.1 3).val := hp₀_max p hp_in_S
    have hne1 : (p.1.1, p.1.2.1) ≠ e₀ := by
      intro h
      have hv : (p.1.1 3).val = (e₀.1 3).val := by rw [congrArg Prod.fst h]
      omega
    have hne2 : (shiftSite p.1.1 p.1.2.1, p.1.2.2) ≠ e₀ := by
      intro h
      have hd : p.1.2.2 = e₀.2 := congrArg Prod.snd h
      exact he₀_dir_ne3 (hd.symm.trans hp_st.1)
    have hne3 : (shiftSite p.1.1 p.1.2.2, p.1.2.1) ≠ e₀ := by
      intro h
      have hs : shiftSite p.1.1 3 = shiftSite p₀.1.1 3 := by
        have hs' : shiftSite p.1.1 p.1.2.2 = e₀.1 := congrArg Prod.fst h
        rwa [hp_st.1] at hs'
      have hsite : p.1.1 = p₀.1.1 := by
        funext ν
        by_cases hν : ν = 3
        · subst hν
          have h3 := congrFun hs 3
          dsimp only [shiftSite] at h3
          simp only [Function.update_self] at h3
          exact add_right_cancel h3
        · have hν' := congrFun hs ν
          dsimp only [shiftSite] at hν'
          simpa only [Function.update_of_ne hν] using hν'
      have hdir1 : p.1.2.1 = p₀.1.2.1 := congrArg Prod.snd h
      have hdir2 : p.1.2.2 = p₀.1.2.2 := hp_st.1.trans hp₀_st.1.symm
      apply hp_ne
      ext : 1
      exact Prod.ext hsite (Prod.ext hdir1 hdir2)
    have hne4 : (p.1.1, p.1.2.2) ≠ e₀ := by
      intro h
      have hd : p.1.2.2 = e₀.2 := congrArg Prod.snd h
      exact he₀_dir_ne3 (hd.symm.trans hp_st.1)
    unfold plaquetteHolonomy
    simp [hne1, hne2, hne3, hne4]
  have hp₀_hol : ∀ (U : GaugeConfig N L) (W : SUN N),
      plaquetteHolonomy (Function.update U e₀ W) p₀ =
        (U (p₀.1.1, p₀.1.2.1) * U (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2)) *
          W⁻¹ * (U (p₀.1.1, p₀.1.2.2))⁻¹ := by
    intro U W
    have hne1 : (p₀.1.1, p₀.1.2.1) ≠ e₀ := by
      intro h
      have hv : (p₀.1.1 3).val = (e₀.1 3).val := by rw [congrArg Prod.fst h]
      omega
    have hne2 : (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2) ≠ e₀ := by
      intro h
      exact he₀_dir_ne3 ((congrArg Prod.snd h).symm.trans hp₀_st.1)
    have heq3 : (shiftSite p₀.1.1 p₀.1.2.2, p₀.1.2.1) = e₀ := by
      dsimp only [e₀]
      rw [hp₀_st.1]
    have hne4 : (p₀.1.1, p₀.1.2.2) ≠ e₀ := by
      intro h
      exact he₀_dir_ne3 ((congrArg Prod.snd h).symm.trans hp₀_st.1)
    unfold plaquetteHolonomy
    rw [heq3]
    simp [hne1, hne2, hne4]
  have hΦ_cont : Continuous (fun U : GaugeConfig N L =>
      ∏ p ∈ S, g1 (plaquetteHolonomy U p)) :=
    continuous_finsetProd S fun p _ => hg1_cont.comp (continuous_plaquetteHolonomy p)
  rw [integral_configHaar_eq_integral_update e₀ hΦ_cont]
  have hinner : ∀ U : GaugeConfig N L,
      (∫ W : SUN N,
        (∏ p ∈ S, g1 (plaquetteHolonomy (Function.update U e₀ W) p)) ∂(sunHaar N)) =
      (∏ p ∈ S.erase p₀, g1 (plaquetteHolonomy U p)) *
        (∫ W : SUN N, g1 W ∂(sunHaar N)) := by
    intro U
    set A : SUN N := U (p₀.1.1, p₀.1.2.1) * U (shiftSite p₀.1.1 p₀.1.2.1, p₀.1.2.2)
    set B : SUN N := (U (p₀.1.1, p₀.1.2.2))⁻¹
    set C : ℝ := ∏ p ∈ S.erase p₀, g1 (plaquetteHolonomy U p)
    have hsplit : ∀ W : SUN N,
        (∏ p ∈ S, g1 (plaquetteHolonomy (Function.update U e₀ W) p)) =
        C * g1 (A * W⁻¹ * B) := by
      intro W
      rw [← Finset.mul_prod_erase S _ hp₀_S, mul_comm, hp₀_hol U W]
      congr 1
      refine Finset.prod_congr rfl fun p hp => ?_
      rw [hother_inv U W p hp]
    have hint_sp :
        (∫ W : SUN N,
          (∏ p ∈ S, g1 (plaquetteHolonomy (Function.update U e₀ W) p)) ∂(sunHaar N)) =
        ∫ W : SUN N, (C * g1 (A * W⁻¹ * B)) ∂(sunHaar N) :=
      integral_congr_ae (Filter.Eventually.of_forall hsplit)
    rw [hint_sp, integral_const_mul]
    congr 1
    have hinv1 := integral_inv_eq_self (μ := sunHaar N) (fun V : SUN N => g1 (A * V * B))
    rw [hinv1]
    have hmul1 : (fun V : SUN N => g1 (A * V * B)) =
        fun V : SUN N => (fun Z : SUN N => g1 (Z * B)) (A * V) := by
      funext V; rfl
    rw [hmul1, integral_mul_left_eq_self (μ := sunHaar N) (fun Z : SUN N => g1 (Z * B)) A,
      integral_mul_right_eq_self (μ := sunHaar N) g1 B]
  have hint_out :
      (∫ U : GaugeConfig N L,
        (∫ W : SUN N,
          (∏ p ∈ S, g1 (plaquetteHolonomy (Function.update U e₀ W) p)) ∂(sunHaar N))
        ∂(configHaar N L)) =
      ∫ U : GaugeConfig N L,
        ((∏ p ∈ S.erase p₀, g1 (plaquetteHolonomy U p)) *
          (∫ W : SUN N, g1 W ∂(sunHaar N))) ∂(configHaar N L) :=
    integral_congr_ae (Filter.Eventually.of_forall hinner)
  rw [hint_out, integral_mul_const]

private theorem stage1_subset_peeling_integral {N : ℕ} (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)]
    (β : ℝ) :
    ∀ (m : ℕ) (S : Finset (Plaquette4D L)), S.card = m → S ⊆ stage1PlaqFinset L →
      (∫ U : GaugeConfig N L,
        (∏ p ∈ S, Real.exp (-(β / (2 * (N : ℝ))) *
          frobNormSq ((plaquetteHolonomy U p).1 - 1))) ∂(configHaar N L)) =
      (∫ W : SUN N,
        Real.exp (-(β / (2 * (N : ℝ))) * frobNormSq (W.1 - 1)) ∂(sunHaar N)) ^ m := by
  let g1 : SUN N → ℝ := fun W => Real.exp (-(β / (2 * (N : ℝ))) * frobNormSq (W.1 - 1))
  have hg1_cont : Continuous g1 := by
    dsimp only [g1]
    have hfrob : Continuous (fun W : SUN N => frobNormSq (W.1 - 1)) := by
      unfold frobNormSq
      refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
      have hm : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) := by
        change Continuous (fun A : Fin N → Fin N → ℂ => A i j)
        exact (continuous_apply j).comp (continuous_apply i)
      exact (((hm.comp continuous_subtype_val).sub continuous_const).norm).pow 2
    exact Real.continuous_exp.comp (continuous_const.mul hfrob)
  suffices hgen : ∀ (m : ℕ) (S : Finset (Plaquette4D L)), S.card = m → S ⊆ stage1PlaqFinset L →
      (∫ U : GaugeConfig N L, (∏ p ∈ S, g1 (plaquetteHolonomy U p)) ∂(configHaar N L)) =
        (∫ W : SUN N, g1 W ∂(sunHaar N)) ^ m from hgen
  intro m
  induction m with
  | zero =>
      intro S hcard _
      rw [Finset.card_eq_zero.mp hcard]
      simp [Measure.real, measure_univ]
  | succ m ih =>
      intro S hcard hsub
      have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨p₀, hp₀_S, hp₀_max⟩ :=
        S.exists_max_image (fun p : Plaquette4D L => (p.1.1 3).val) hSne
      rw [stage1_peeling_single_step L hg1_cont hsub hp₀_S hp₀_max]
      have hcard_er : (S.erase p₀).card = m := by
        have := Finset.card_erase_add_one hp₀_S
        omega
      have hsub_er : S.erase p₀ ⊆ stage1PlaqFinset L :=
        Finset.Subset.trans (Finset.erase_subset p₀ S) hsub
      rw [ih (S.erase p₀) hcard_er hsub_er, pow_succ]

/-- **Master Stage-1 Slice-by-Slice Haar Peeling Upper Bound for Inhomogeneous Wilson Actions**:
For every `N ≥ 2`, every 4D periodic torus `L`, every `β > 0`, and **any** nonnegative plaquette
coupling map `w : Plaquette4D L → ℝ` satisfying `w p ≥ β` on all non-wrapping `(μ, 3)`-plaquettes
`stage1PlaqFinset L` (including both the uniform 4D Wilson action `w ≡ β` and any spatial
mid-plane crossing-removed action `w = β · 1_{Plaquette4D L \ S}`!),
`∫ exp(-∑_p w(p)(1 - Re Tr(U_p)/N)) dμ ≤ (sunGaussPeelConst N * β^{-(N² - 1)/2})^{3 (L 3 - 1) (L 0 L 1 L 2)}`. -/
theorem inhomogeneousPartition_le_stage1_peeling {N : ℕ} (hN : 2 ≤ N)
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 0 < β)
    (w : Plaquette4D L → ℝ) (hw_nn : ∀ p : Plaquette4D L, 0 ≤ w p)
    (hw_stage1 : ∀ p ∈ stage1PlaqFinset L, β ≤ w p) :
    (∫ U : GaugeConfig N L,
      Real.exp (-∑ p : Plaquette4D L,
        w p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ∂(configHaar N L)) ≤
      (sunGaussPeelConst N * (β ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)))) ^
        (3 * (L 3 - 1) * (L 0 * L 1 * L 2)) := by
  have hN1 : 1 ≤ N := by omega
  have hpt : ∀ U : GaugeConfig N L,
      Real.exp (-∑ p : Plaquette4D L,
        w p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ≤
      ∏ p ∈ stage1PlaqFinset L,
        Real.exp (-(β / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
    intro U
    rw [← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hdef_nn : ∀ p : Plaquette4D L,
        0 ≤ 1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ) := fun p => by
      rw [plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)]
      exact div_nonneg (frobNormSq_nonneg _) (by positivity)
    have hsum_ge :
        (∑ p ∈ stage1PlaqFinset L,
          (β / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1)) ≤
        ∑ p : Plaquette4D L, w p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
      calc (∑ p ∈ stage1PlaqFinset L,
            (β / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1))
          ≤ ∑ p ∈ stage1PlaqFinset L,
              w p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rw [plaquetteDefect_eq_frobNormSq_div hN1 (plaquetteHolonomy U p)]
            calc (β / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1)
                = β * (frobNormSq ((plaquetteHolonomy U p).1 - 1) / (2 * (N : ℝ))) := by ring
              _ ≤ w p * (frobNormSq ((plaquetteHolonomy U p).1 - 1) / (2 * (N : ℝ))) :=
                  mul_le_mul_of_nonneg_right (hw_stage1 p hp)
                    (div_nonneg (frobNormSq_nonneg _) (by positivity))
        _ ≤ ∑ p : Plaquette4D L,
              w p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)) :=
            Finset.sum_le_univ_sum_of_nonneg fun p => mul_nonneg (hw_nn p) (hdef_nn p)
    have hneg : (∑ p ∈ stage1PlaqFinset L,
        -(β / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1)) =
        -(∑ p ∈ stage1PlaqFinset L,
          (β / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun p _ => by ring
    rw [hneg]
    linarith
  have hcontL : Continuous (fun U : GaugeConfig N L =>
      Real.exp (-∑ p : Plaquette4D L,
        w p * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ)))) := by
    refine Real.continuous_exp.comp ( Continuous.neg (continuous_finsetSum _ fun p _ => ?_) )
    have htr : Continuous (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) := by
      have hsum : (fun U : GaugeConfig N L => ((plaquetteHolonomy U p).1.trace.re)) =
          fun U => ∑ i : Fin N, (((plaquetteHolonomy U p).1 i i).re) := by
        funext U
        change Complex.reAddGroupHom (∑ i : Fin N, (plaquetteHolonomy U p).1 i i) = _
        exact map_sum Complex.reAddGroupHom _ _
      rw [hsum]
      refine continuous_finsetSum _ fun i _ => ?_
      have hentry : Continuous (fun M : Matrix (Fin N) (Fin N) ℂ => M i i) := by
        change Continuous (fun M : Fin N → Fin N → ℂ => M i i)
        exact (continuous_apply i).comp (continuous_apply i)
      exact Complex.continuous_re.comp
        (hentry.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p)))
    exact continuous_const.mul (continuous_const.sub (htr.div_const _))
  have hcontR : Continuous (fun U : GaugeConfig N L =>
      ∏ p ∈ stage1PlaqFinset L,
        Real.exp (-(β / (2 * (N : ℝ))) * frobNormSq ((plaquetteHolonomy U p).1 - 1))) := by
    refine continuous_finsetProd _ fun p _ => Real.continuous_exp.comp (continuous_const.mul ?_)
    unfold frobNormSq
    refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    have hm : Continuous (fun A : Matrix (Fin N) (Fin N) ℂ => A i j) := by
      change Continuous (fun A : Fin N → Fin N → ℂ => A i j)
      exact (continuous_apply j).comp (continuous_apply i)
    exact (((hm.comp (continuous_subtype_val.comp (continuous_plaquetteHolonomy p))).sub
      continuous_const).norm).pow 2
  have hint_le := integral_mono (μ := configHaar N L)
    (hcontL.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hcontR.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    hpt
  rw [stage1_subset_peeling_integral L β (stage1PlaqFinset L).card (stage1PlaqFinset L) rfl
    (Finset.Subset.refl _), card_stage1PlaqFinset] at hint_le
  have h1_nn : 0 ≤ ∫ W : SUN N,
      Real.exp (-(β / (2 * (N : ℝ))) * frobNormSq (W.1 - 1)) ∂(sunHaar N) :=
    integral_nonneg fun _ => le_of_lt (Real.exp_pos _)
  exact le_trans hint_le
    (pow_le_pow_left₀ h1_nn (integral_exp_neg_frobNormSq_le_lieDim hN hβ) _)

/-! ### Section 5: Exact `-((N² - 1) / 4) ln β` 4D Free-Energy Leading Coefficient, Infinite-Volume `O_N(1)` Asymptotics, and Log-Free `Θ_N(β⁻¹)` Plaquette-Defect & String-Tension UV Scaling -/

/-- Explicit `N`-only additive constant in the exact `-((N² - 1) / 4) ln β` lower bound on
`freeEnergyDensity4D N L β`. -/
noncomputable def freeEnergyLieLowerOffset (N : ℕ) : ℝ :=
  1 + ((2 : ℝ) / 3) *
    |Real.log (sunLieLowerConst N *
      ((min (16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ))
        (1 / Real.sqrt (8 * (N : ℝ)))) ^ (N ^ 2 - 1)))|

/-- Explicit `N`-only additive constant in the exact `-((N² - 1) / 4) ln β` upper bound on
`freeEnergyDensity4D N L β`. -/
noncomputable def freeEnergyLieUpperOffset (N : ℕ) : ℝ :=
  ((1 : ℝ) / 2) * |Real.log (sunGaussPeelConst N)|

private theorem sunLieLowerConst_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < sunLieLowerConst N := by
  unfold sunLieLowerConst sunLieChartBaseVol
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hK₀_pos_nat : 1 ≤ sunLieChartDenom N := by
    unfold sunLieChartDenom
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos N)) (by omega))
      (Nat.two_pow_pos N)
  have hK₀_pos : (0 : ℝ) < (sunLieChartDenom N : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

private theorem sunGaussPeelConst_pos {N : ℕ} (hN : 1 ≤ N) :
    0 < sunGaussPeelConst N := by
  unfold sunGaussPeelConst sunLiePackConst
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfac_pos : (0 : ℝ) < ((N ^ 2 - 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

/-- **Exact-Slope `-((N² - 1) / 4) ln β` Lower Bound on `freeEnergyDensity4D`** (via Comb Axial
Spanning-Tree Gauge Fixing):
For every `N ≥ 2`, every 4D periodic torus `L`, and every `β ≥ 1`,
`-( (N² - 1) / 4 ) ln β - ( (N² - 1) / (12 |Site4D L|) ) ln β - freeEnergyLieLowerOffset N ≤ freeEnergyDensity4D N L β`. -/
theorem freeEnergyDensity4D_ge_exact_lie_slope {N : ℕ} (hN : 2 ≤ N)
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 1 ≤ β) :
    -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β -
        (((N : ℝ) ^ 2 - 1) / (12 * (Fintype.card (Site4D L) : ℝ))) * Real.log β -
        freeEnergyLieLowerOffset N ≤
      freeEnergyDensity4D N L β := by
  have hN1 : 1 ≤ N := by omega
  have hNr_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hV_pos : (0 : ℝ) < (Fintype.card (Site4D L) : ℝ) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
  have hP_card : Fintype.card (Plaquette4D L) = 6 * Fintype.card (Site4D L) := by
    have h1 := three_mul_card_link4D_eq_two_mul_card_plaquette4D L
    have h2 : Fintype.card (Link4D L) = 4 * Fintype.card (Site4D L) := by
      change Fintype.card (Site4D L × Fin 4) = _
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    omega
  have hP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) := by
    rw [hP_card]; push_cast; positivity
  have hK₀_pos_nat : 1 ≤ sunLieChartDenom N := by
    unfold sunLieChartDenom
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.mul_pos (by omega) (Nat.factorial_pos N)) (by omega))
      (Nat.two_pow_pos N)
  have hK₀_pos : (0 : ℝ) < (sunLieChartDenom N : ℝ) := Nat.cast_pos.mpr (by omega)
  set c_r : ℝ := min (16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ))
    (1 / Real.sqrt (8 * (N : ℝ)))
  have hc_r_pos : 0 < c_r := by dsimp only [c_r]; positivity
  set r : ℝ := c_r / Real.sqrt β
  have hr_pos : 0 < r := by dsimp only [r]; positivity
  have hsqrtβ_ge1 : 1 ≤ Real.sqrt β :=
    (Real.le_sqrt zero_le_one (le_of_lt hβ_pos)).mpr (by simpa using hβ)
  have hr_le_c : r ≤ c_r := by
    dsimp only [r]
    exact div_le_self (le_of_lt hc_r_pos) hsqrtβ_ge1
  have hr_le_chart : r ≤ 16 * (N : ℝ) ^ 2 / (sunLieChartDenom N : ℝ) :=
    le_trans hr_le_c (min_le_left _ _)
  have hr_sq_le : r ^ 2 ≤ (N : ℝ) / (8 * β) := by
    have hc_le : c_r ≤ 1 / Real.sqrt (8 * (N : ℝ)) := min_le_right _ _
    have hr_le2 : r ≤ 1 / (Real.sqrt (8 * (N : ℝ)) * Real.sqrt β) := by
      dsimp only [r]
      rw [← div_div]
      exact div_le_div_of_nonneg_right hc_le (Real.sqrt_nonneg β)
    calc r ^ 2 ≤ (1 / (Real.sqrt (8 * (N : ℝ)) * Real.sqrt β)) ^ 2 :=
          pow_le_pow_left₀ (le_of_lt hr_pos) hr_le2 2
      _ = 1 / (8 * (N : ℝ) * β) := by
          rw [div_pow, one_pow, mul_pow, Real.sq_sqrt (by positivity),
            Real.sq_sqrt (le_of_lt hβ_pos)]
      _ ≤ (N : ℝ) / (8 * β) := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hN1r : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
          have hN2r : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
          nlinarith
  set v : ℝ := (sunHaar N).real (sunFrobBall N (r ^ 2))
  have hv_ge : sunLieLowerConst N * r ^ (N ^ 2 - 1) ≤ v :=
    (sunFrobBall_measureReal_twoSided_lieDim hN hr_pos hr_le_chart).1
  have hv_low_pos : 0 < sunLieLowerConst N * r ^ (N ^ 2 - 1) :=
    mul_pos (sunLieLowerConst_pos hN1) (pow_pos hr_pos _)
  let Bchord : Set (GaugeConfig N L) :=
    Set.univ.pi (fun e : Link4D L => if isCombTreeLink e then Set.univ else sunFrobBall N (r ^ 2))
  have hBchord_meas : MeasurableSet Bchord := by
    refine MeasurableSet.univ_pi fun e => ?_
    by_cases h : isCombTreeLink e
    · simp [h]
    · simp [h, measurableSet_sunFrobBall]
  have hBchord_vol : (configHaar N L).real Bchord =
      v ^ (3 * Fintype.card (Site4D L) + 1) := by
    unfold configHaar
    dsimp only [Bchord, v]
    simp only [Measure.real, Measure.pi_pi]
    have hprod :
        (∏ e : Link4D L,
          (sunHaar N) (if isCombTreeLink e = true then Set.univ else sunFrobBall N (r ^ 2))) =
        ((sunHaar N) (sunFrobBall N (r ^ 2))) ^ (3 * Fintype.card (Site4D L) + 1) := by
      let P : Link4D L → Prop := fun e => isCombTreeLink e = false
      have hrewrite :
          (∏ e : Link4D L,
            (sunHaar N) (if isCombTreeLink e = true then Set.univ else sunFrobBall N (r ^ 2))) =
          ∏ e : Link4D L,
            if P e then (sunHaar N) (sunFrobBall N (r ^ 2)) else 1 := by
        refine Finset.prod_congr rfl fun e _ => ?_
        dsimp only [P]
        cases isCombTreeLink e <;> simp [measure_univ]
      have hcard_P : (Finset.univ.filter P).card = 3 * Fintype.card (Site4D L) + 1 := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr
          { toFun := fun e => ⟨e.1, (Finset.mem_filter.mp e.2).2⟩
            invFun := fun e => ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
          |>.trans (card_combChordLink L)
      rw [hrewrite, Finset.prod_ite, Finset.prod_const_one, mul_one,
        Finset.prod_const, hcard_P]
    rw [hprod, ENNReal.toReal_pow]
  have hact_le : ∀ U ∈ Bchord,
      wilsonAction β (combTreeProject U) ≤ (Fintype.card (Plaquette4D L) : ℝ) := by
    intro U hU
    have hlink_le : ∀ e : Link4D L, frobNormSq (((combTreeProject U) e).1 - 1) ≤ r ^ 2 := by
      intro e
      unfold combTreeProject
      cases h : isCombTreeLink e
      · have he_mem := hU e trivial
        simp only [h] at he_mem
        exact he_mem
      · simp only [↓reduceIte]
        have hzero : ((1 : SUN N).1 - 1) = (0 : Matrix (Fin N) (Fin N) ℂ) := sub_self 1
        rw [hzero]
        have hf0 : frobNormSq (0 : Matrix (Fin N) (Fin N) ℂ) = 0 := by
          unfold frobNormSq; simp
        rw [hf0]
        positivity
    unfold wilsonAction
    have hp_le : ∀ p : Plaquette4D L,
        1 - (plaquetteHolonomy (combTreeProject U) p).1.trace.re / (N : ℝ) ≤ 1 / β := by
      intro p
      refine le_trans (plaquetteDefect_le_two_div_dim_mul_sum_frobNormSq hN1 _ p) ?_
      have hsum4 : (∑ k : Fin 4,
          frobNormSq (((combTreeProject U) (plaquetteBoundaryLinks p k)).1 - 1)) ≤
          4 * r ^ 2 := by
        calc (∑ k : Fin 4,
              frobNormSq (((combTreeProject U) (plaquetteBoundaryLinks p k)).1 - 1))
            ≤ ∑ _k : Fin 4, r ^ 2 := Finset.sum_le_sum fun k _ => hlink_le _
          _ = 4 * r ^ 2 := by simp
      calc (2 / (N : ℝ)) * ∑ k : Fin 4,
            frobNormSq (((combTreeProject U) (plaquetteBoundaryLinks p k)).1 - 1)
          ≤ (2 / (N : ℝ)) * (4 * r ^ 2) :=
            mul_le_mul_of_nonneg_left hsum4 (by positivity)
        _ = (8 / (N : ℝ)) * r ^ 2 := by ring
        _ ≤ (8 / (N : ℝ)) * ((N : ℝ) / (8 * β)) :=
            mul_le_mul_of_nonneg_left hr_sq_le (by positivity)
        _ = 1 / β := by field_simp [ne_of_gt hNr_pos, ne_of_gt hβ_pos]
    calc β * ∑ p : Plaquette4D L,
          (1 - (plaquetteHolonomy (combTreeProject U) p).1.trace.re / (N : ℝ))
        ≤ β * ∑ _p : Plaquette4D L, (1 / β) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ => hp_le p) (le_of_lt hβ_pos)
      _ = (Fintype.card (Plaquette4D L) : ℝ) := by
          simp
          field_simp [ne_of_gt hβ_pos]
  have hZ_proj : partitionFunction N L β =
      ∫ U : GaugeConfig N L, boltzmannWeight β (combTreeProject U) ∂(configHaar N L) := by
    unfold partitionFunction
    exact integral_gaugeInvariant_eq_combTreeProject (continuous_boltzmannWeight β)
      (fun g U => by simp [boltzmannWeight, wilsonAction_gaugeTransform])
  set c₀ : ℝ := Real.exp (-(Fintype.card (Plaquette4D L) : ℝ))
  have hc₀_pos : 0 < c₀ := Real.exp_pos _
  have hcont_proj : Continuous (fun U : GaugeConfig N L => boltzmannWeight β (combTreeProject U)) := by
    refine (continuous_boltzmannWeight β).comp (continuous_pi fun e => ?_)
    unfold combTreeProject
    cases isCombTreeLink e <;> [exact continuous_apply e; exact continuous_const]
  have hint_proj : Integrable (fun U : GaugeConfig N L => boltzmannWeight β (combTreeProject U))
      (configHaar N L) :=
    hcont_proj.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hZ_ge : c₀ * (sunLieLowerConst N * r ^ (N ^ 2 - 1)) ^
      (3 * Fintype.card (Site4D L) + 1) ≤ partitionFunction N L β := by
    calc c₀ * (sunLieLowerConst N * r ^ (N ^ 2 - 1)) ^ (3 * Fintype.card (Site4D L) + 1)
        ≤ c₀ * v ^ (3 * Fintype.card (Site4D L) + 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (le_of_lt hv_low_pos) hv_ge _) (le_of_lt hc₀_pos)
      _ = ∫ _U in Bchord, c₀ ∂(configHaar N L) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm, hBchord_vol]
      _ ≤ ∫ U in Bchord, boltzmannWeight β (combTreeProject U) ∂(configHaar N L) := by
          refine setIntegral_mono_on (integrableOn_const (hs := measure_ne_top _ _))
            hint_proj.integrableOn hBchord_meas fun U hU => ?_
          dsimp only [c₀, boltzmannWeight]
          exact Real.exp_le_exp.mpr (neg_le_neg (hact_le U hU))
      _ ≤ ∫ U : GaugeConfig N L, boltzmannWeight β (combTreeProject U) ∂(configHaar N L) :=
          setIntegral_le_integral hint_proj
            (Filter.Eventually.of_forall fun U => le_of_lt (boltzmannWeight_pos β _))
      _ = partitionFunction N L β := hZ_proj.symm
  have hlog := Real.log_le_log
    (mul_pos hc₀_pos (pow_pos hv_low_pos _)) hZ_ge
  rw [Real.log_mul (ne_of_gt hc₀_pos) (ne_of_gt (pow_pos hv_low_pos _)),
    Real.log_exp, Real.log_pow] at hlog
  have hlog_v : Real.log (sunLieLowerConst N * r ^ (N ^ 2 - 1)) =
      Real.log (sunLieLowerConst N * c_r ^ (N ^ 2 - 1)) -
        (((N : ℝ) ^ 2 - 1) / 2) * Real.log β := by
    have hr_pow : sunLieLowerConst N * r ^ (N ^ 2 - 1) =
        (sunLieLowerConst N * c_r ^ (N ^ 2 - 1)) / ((Real.sqrt β) ^ (N ^ 2 - 1)) := by
      dsimp only [r]
      rw [div_pow, mul_div_assoc]
    rw [hr_pow, Real.log_div (ne_of_gt (mul_pos (sunLieLowerConst_pos hN1) (pow_pos hc_r_pos _)))
      (ne_of_gt (pow_pos (Real.sqrt_pos.mpr hβ_pos) _)),
      Real.log_pow, Real.log_sqrt (le_of_lt hβ_pos)]
    have hN2_sub : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
      have : 1 ≤ N ^ 2 := by nlinarith
      rw [Nat.cast_sub this]; simp
    rw [hN2_sub]
    ring
  rw [hlog_v] at hlog
  show _ ≤ Real.log (partitionFunction N L β) / (Fintype.card (Plaquette4D L) : ℝ)
  rw [le_div_iff₀ hP_pos]
  refine le_trans ?_ hlog
  have hP_real : (Fintype.card (Plaquette4D L) : ℝ) = 6 * (Fintype.card (Site4D L) : ℝ) := by
    exact_mod_cast hP_card
  set A : ℝ := Real.log (sunLieLowerConst N * c_r ^ (N ^ 2 - 1))
  have hA_ge : -|A| ≤ A := neg_abs_le A
  have hcoef_le : ((3 * Fintype.card (Site4D L) + 1 : ℕ) : ℝ) ≤
      4 * (Fintype.card (Site4D L) : ℝ) := by
    have hV1 : (1 : ℝ) ≤ (Fintype.card (Site4D L) : ℝ) := by
      exact_mod_cast (Fintype.card_pos_iff.mpr ⟨(0 : Site4D L)⟩)
    push_cast; linarith
  have hA_term : -(4 * (Fintype.card (Site4D L) : ℝ)) * |A| ≤
      ((3 * Fintype.card (Site4D L) + 1 : ℕ) : ℝ) * A := by
    calc -(4 * (Fintype.card (Site4D L) : ℝ)) * |A|
        = (4 * (Fintype.card (Site4D L) : ℝ)) * (-|A|) := by ring
      _ ≤ ((3 * Fintype.card (Site4D L) + 1 : ℕ) : ℝ) * (-|A|) := by
          nlinarith [abs_nonneg A]
      _ ≤ ((3 * Fintype.card (Site4D L) + 1 : ℕ) : ℝ) * A :=
          mul_le_mul_of_nonneg_left hA_ge (by positivity)
  have hoff : freeEnergyLieLowerOffset N = 1 + ((2 : ℝ) / 3) * |A| := rfl
  have hmain_eq :
      (-(((N : ℝ) ^ 2 - 1) / 4) * Real.log β -
        (((N : ℝ) ^ 2 - 1) / (12 * (Fintype.card (Site4D L) : ℝ))) * Real.log β -
        freeEnergyLieLowerOffset N) * (Fintype.card (Plaquette4D L) : ℝ) =
      -(Fintype.card (Plaquette4D L) : ℝ) -
        (4 * (Fintype.card (Site4D L) : ℝ)) * |A| -
        ((3 * (Fintype.card (Site4D L) : ℝ) + 1)) *
          ((((N : ℝ) ^ 2 - 1) / 2) * Real.log β) := by
    rw [hoff, hP_real]
    field_simp [ne_of_gt hV_pos]
    ring
  rw [hmain_eq]
  push_cast at hA_term ⊢
  linarith

/-- **Exact-Slope `-((N² - 1) / 4) ln β` Upper Bound on `freeEnergyDensity4D`** (via Stage-1
Slice-by-Slice Haar Peeling):
For every `N ≥ 2`, every 4D periodic torus `L`, and every `β ≥ 1`,
`freeEnergyDensity4D N L β ≤ -((N² - 1) / 4) ln β + ((N² - 1) / (4 * L 3)) ln β + freeEnergyLieUpperOffset N`. -/
theorem freeEnergyDensity4D_le_exact_lie_slope {N : ℕ} (hN : 2 ≤ N)
    (L : Fin 4 → ℕ) [∀ μ, NeZero (L μ)] {β : ℝ} (hβ : 1 ≤ β) :
    freeEnergyDensity4D N L β ≤
      -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β +
        (((N : ℝ) ^ 2 - 1) / (4 * (L 3 : ℝ))) * Real.log β +
        freeEnergyLieUpperOffset N := by
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ
  have hL3_pos_nat : 1 ≤ L 3 := Nat.pos_of_ne_zero (NeZero.ne (L 3))
  have hL3_pos : (0 : ℝ) < (L 3 : ℝ) := Nat.cast_pos.mpr hL3_pos_nat
  have hV_eq : Fintype.card (Site4D L) = (L 0 * L 1 * L 2) * L 3 := by
    have hpi : Fintype.card (Site4D L) = ∏ μ : Fin 4, L μ := by
      change Fintype.card ((μ : Fin 4) → ZMod (L μ)) = _
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun μ _ => ZMod.card (L μ)
    rw [hpi, Fin.prod_univ_four]
  have hP_card : Fintype.card (Plaquette4D L) = 6 * Fintype.card (Site4D L) := by
    have h1 := three_mul_card_link4D_eq_two_mul_card_plaquette4D L
    have h2 : Fintype.card (Link4D L) = 4 * Fintype.card (Site4D L) := by
      change Fintype.card (Site4D L × Fin 4) = _
      rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
    omega
  have hP_pos : (0 : ℝ) < (Fintype.card (Plaquette4D L) : ℝ) := by
    rw [hP_card]; push_cast
    have : (0 : ℝ) < (Fintype.card (Site4D L) : ℝ) :=
      Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨0⟩)
    positivity
  have hZ_eq : partitionFunction N L β =
      ∫ U : GaugeConfig N L,
        Real.exp (-∑ p : Plaquette4D L,
          β * (1 - (plaquetteHolonomy U p).1.trace.re / (N : ℝ))) ∂(configHaar N L) := by
    unfold partitionFunction boltzmannWeight wilsonAction
    congr 1; funext U; rw [Finset.mul_sum]
  have hpeel := inhomogeneousPartition_le_stage1_peeling hN L hβ_pos (fun _ => β)
    (fun _ => le_of_lt hβ_pos) (fun _ _ => le_rfl)
  rw [← hZ_eq] at hpeel
  have hC_pos : 0 < sunGaussPeelConst N := sunGaussPeelConst_pos (by omega)
  have hrpow_pos : 0 < β ^ (-(((N ^ 2 - 1 : ℕ) : ℝ) / 2)) :=
    Real.rpow_pos_of_pos hβ_pos _
  have hlog := Real.log_le_log (partitionFunction_pos N L β) hpeel
  rw [Real.log_pow, Real.log_mul (ne_of_gt hC_pos) (ne_of_gt hrpow_pos),
    Real.log_rpow hβ_pos] at hlog
  have hN2_sub : ((N ^ 2 - 1 : ℕ) : ℝ) = (N : ℝ) ^ 2 - 1 := by
    have : 1 ≤ N ^ 2 := by nlinarith
    rw [Nat.cast_sub this]; simp
  rw [hN2_sub] at hlog
  show Real.log (partitionFunction N L β) / (Fintype.card (Plaquette4D L) : ℝ) ≤ _
  rw [div_le_iff₀ hP_pos]
  refine le_trans hlog ?_
  have hP_real : (Fintype.card (Plaquette4D L) : ℝ) =
      6 * ((L 0 * L 1 * L 2 : ℕ) : ℝ) * (L 3 : ℝ) := by
    rw [hP_card, hV_eq]; push_cast; ring
  have hK_real : ((3 * (L 3 - 1) * (L 0 * L 1 * L 2) : ℕ) : ℝ) =
      3 * ((L 3 : ℝ) - 1) * ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hL3_pos_nat]
    push_cast; ring
  have hK_le : ((3 * (L 3 - 1) * (L 0 * L 1 * L 2) : ℕ) : ℝ) ≤
      3 * (L 3 : ℝ) * ((L 0 * L 1 * L 2 : ℕ) : ℝ) := by
    rw [hK_real]
    have hV3_nn : (0 : ℝ) ≤ ((L 0 * L 1 * L 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have hC_term : ((3 * (L 3 - 1) * (L 0 * L 1 * L 2) : ℕ) : ℝ) *
      Real.log (sunGaussPeelConst N) ≤
      (3 * (L 3 : ℝ) * ((L 0 * L 1 * L 2 : ℕ) : ℝ)) * |Real.log (sunGaussPeelConst N)| := by
    calc ((3 * (L 3 - 1) * (L 0 * L 1 * L 2) : ℕ) : ℝ) * Real.log (sunGaussPeelConst N)
        ≤ ((3 * (L 3 - 1) * (L 0 * L 1 * L 2) : ℕ) : ℝ) * |Real.log (sunGaussPeelConst N)| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)
      _ ≤ (3 * (L 3 : ℝ) * ((L 0 * L 1 * L 2 : ℕ) : ℝ)) * |Real.log (sunGaussPeelConst N)| :=
          mul_le_mul_of_nonneg_right hK_le (abs_nonneg _)
  have hmain_eq :
      (-(((N : ℝ) ^ 2 - 1) / 4) * Real.log β +
        (((N : ℝ) ^ 2 - 1) / (4 * (L 3 : ℝ))) * Real.log β +
        freeEnergyLieUpperOffset N) * (Fintype.card (Plaquette4D L) : ℝ) =
      (3 * (L 3 : ℝ) * ((L 0 * L 1 * L 2 : ℕ) : ℝ)) * |Real.log (sunGaussPeelConst N)| +
        (3 * ((L 3 : ℝ) - 1) * ((L 0 * L 1 * L 2 : ℕ) : ℝ)) *
          (-(((N : ℝ) ^ 2 - 1) / 2) * Real.log β) := by
    unfold freeEnergyLieUpperOffset
    rw [hP_real]
    field_simp [ne_of_gt hL3_pos]
    ring
  rw [hmain_eq]
  rw [hK_real] at hC_term ⊢
  linarith

/-- **Subsequential Infinite-Volume 4D `SU(N)` Free-Energy Limit with Exact `-((N² - 1) / 4) ln β`
Leading Asymptotic**:
Along any sequence of 4D periodic tori `Lseq k` (`∀ k μ, 2 ≤ Lseq k μ`) with
`Tendsto (fun k => Lseq k 3) atTop atTop`, there exist a strictly increasing subsequence `φ` and a
convex, antitone, `1`-Lipschitz infinite-volume free-energy density `f_inf : ℝ → ℝ` satisfying the
exact `O_N(1)`-tight weak-coupling sandwich for all `β ≥ 1`:
`-((N² - 1) / 4) ln β - freeEnergyLieLowerOffset N ≤ f_inf β ≤ -((N² - 1) / 4) ln β + freeEnergyLieUpperOffset N`. -/
theorem exists_subseq_thermodynamic_exact_lie_slope {N : ℕ} (hN : 2 ≤ N)
    (Lseq : ℕ → Fin 4 → ℕ) [∀ k μ, NeZero (Lseq k μ)]
    (hLseq : ∀ k μ, 2 ≤ Lseq k μ)
    (hL3_tend : Filter.Tendsto (fun k => (Lseq k 3 : ℝ)) Filter.atTop Filter.atTop) :
    ∃ (φ : ℕ → ℕ) (f_inf : ℝ → ℝ),
      StrictMono φ ∧
      f_inf 0 = 0 ∧
      (∀ β₁ β₂ : ℝ, |f_inf β₁ - f_inf β₂| ≤ |β₁ - β₂|) ∧
      AntitoneOn f_inf (Set.Ici 0) ∧
      ConvexOn ℝ (Set.Ici 0) f_inf ∧
      (∀ β : ℝ, 0 ≤ β →
        Filter.Tendsto (fun j => freeEnergyDensity4D N (Lseq (φ j)) β)
          Filter.atTop (nhds (f_inf β))) ∧
      (∀ β : ℝ, 1 ≤ β →
        -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β - freeEnergyLieLowerOffset N ≤ f_inf β ∧
          f_inf β ≤ -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β + freeEnergyLieUpperOffset N) := by
  obtain ⟨φ, f_inf, hφ_mono, hf0, hflip, hanti, hconv, _hunif, hpt, _⟩ :=
    exists_subseq_thermodynamic_freeEnergyDensity4D hN Lseq hLseq
  refine ⟨φ, f_inf, hφ_mono, hf0, hflip, hanti, hconv, hpt, ?_⟩
  intro β hβ
  have hβ0 : 0 ≤ β := le_trans zero_le_one hβ
  have hL3_sub : Filter.Tendsto (fun j => (Lseq (φ j) 3 : ℝ)) Filter.atTop Filter.atTop :=
    hL3_tend.comp hφ_mono.tendsto_atTop
  have hinvL3 : Filter.Tendsto (fun j => ((Lseq (φ j) 3 : ℝ))⁻¹) Filter.atTop (nhds 0) :=
    Filter.Tendsto.inv_tendsto_atTop hL3_sub
  have hV_ge_L3 : ∀ j : ℕ, (Lseq (φ j) 3 : ℝ) ≤ (Fintype.card (Site4D (Lseq (φ j))) : ℝ) := by
    intro j
    have hpi : Fintype.card (Site4D (Lseq (φ j))) = ∏ μ : Fin 4, Lseq (φ j) μ := by
      change Fintype.card ((μ : Fin 4) → ZMod (Lseq (φ j) μ)) = _
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun μ _ => ZMod.card _
    rw [hpi, Fin.prod_univ_four]
    have h0 : 1 ≤ Lseq (φ j) 0 := le_trans (by decide : 1 ≤ 2) (hLseq (φ j) 0)
    have h1 : 1 ≤ Lseq (φ j) 1 := le_trans (by decide : 1 ≤ 2) (hLseq (φ j) 1)
    have h2 : 1 ≤ Lseq (φ j) 2 := le_trans (by decide : 1 ≤ 2) (hLseq (φ j) 2)
    have hprod1 : 1 ≤ Lseq (φ j) 0 * Lseq (φ j) 1 * Lseq (φ j) 2 :=
      Nat.mul_pos (Nat.mul_pos h0 h1) h2
    have hle : Lseq (φ j) 3 ≤ (Lseq (φ j) 0 * Lseq (φ j) 1 * Lseq (φ j) 2) * Lseq (φ j) 3 :=
      Nat.le_mul_of_pos_left _ hprod1
    exact_mod_cast hle
  have hinvV : Filter.Tendsto
      (fun j => ((Fintype.card (Site4D (Lseq (φ j))) : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun j => by positivity) (fun j => ?_) hinvL3
    have hL3_pos : (0 : ℝ) < (Lseq (φ j) 3 : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (hLseq (φ j) 3))
    exact inv_anti₀ hL3_pos (hV_ge_L3 j)
  refine ⟨?_, ?_⟩
  · have hlimL : Filter.Tendsto
        (fun j => -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β -
          ((((N : ℝ) ^ 2 - 1) * Real.log β) / 12) *
            ((Fintype.card (Site4D (Lseq (φ j))) : ℝ))⁻¹ -
          freeEnergyLieLowerOffset N)
        Filter.atTop
        (nhds (-(((N : ℝ) ^ 2 - 1) / 4) * Real.log β - freeEnergyLieLowerOffset N)) := by
      have h1 := (hinvV.const_mul ((((N : ℝ) ^ 2 - 1) * Real.log β) / 12))
      have h2 := (tendsto_const_nhds (x := -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β)).sub h1
      simpa using h2.sub_const (freeEnergyLieLowerOffset N)
    refine le_of_tendsto_of_tendsto hlimL (hpt β hβ0) (Filter.Eventually.of_forall fun j => ?_)
    have hge := freeEnergyDensity4D_ge_exact_lie_slope hN (Lseq (φ j)) hβ
    have hrw : (((N : ℝ) ^ 2 - 1) / (12 * (Fintype.card (Site4D (Lseq (φ j))) : ℝ))) *
        Real.log β =
        ((((N : ℝ) ^ 2 - 1) * Real.log β) / 12) *
          ((Fintype.card (Site4D (Lseq (φ j))) : ℝ))⁻¹ := by ring
    linarith
  · have hlimR : Filter.Tendsto
        (fun j => -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β +
          ((((N : ℝ) ^ 2 - 1) * Real.log β) / 4) * ((Lseq (φ j) 3 : ℝ))⁻¹ +
          freeEnergyLieUpperOffset N)
        Filter.atTop
        (nhds (-(((N : ℝ) ^ 2 - 1) / 4) * Real.log β + freeEnergyLieUpperOffset N)) := by
      have h1 := (hinvL3.const_mul ((((N : ℝ) ^ 2 - 1) * Real.log β) / 4))
      have h2 := (tendsto_const_nhds (x := -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β)).add h1
      simpa using h2.add_const (freeEnergyLieUpperOffset N)
    refine le_of_tendsto_of_tendsto (hpt β hβ0) hlimR (Filter.Eventually.of_forall fun j => ?_)
    have hle := freeEnergyDensity4D_le_exact_lie_slope hN (Lseq (φ j)) hβ
    have hrw : (((N : ℝ) ^ 2 - 1) / (4 * (Lseq (φ j) 3 : ℝ))) * Real.log β =
        ((((N : ℝ) ^ 2 - 1) * Real.log β) / 4) * ((Lseq (φ j) 3 : ℝ))⁻¹ := by ring
    linarith

/-- Explicit `N`-only constant in the log-free `O_N(β⁻¹)` weak-coupling plaquette-defect upper
bound along `L 3 ≥ ln β`. -/
noncomputable def plaquetteDefectLieUpperConst (N : ℕ) : ℝ :=
  2 * ((((N : ℝ) ^ 2 - 1) / 4) * Real.log 2 +
    (((N : ℝ) ^ 2 - 1) / 3) +
    freeEnergyLieUpperOffset N + freeEnergyLieLowerOffset N)

/-- **Log-Free Two-Sided `Θ_N(β⁻¹)` Weak-Coupling Plaquette-Defect Scaling**:
Because the lower and upper 4D free-energy bounds share the exact `-((N² - 1) / 4) ln β` leading
coefficient, convexity finite-differencing between `β / 2` and `β` cancels `ln β` identically,
proving for every `N ≥ 2`, every 4D periodic torus `L` (`∀ μ, 2 ≤ L μ`), and every `β ≥ 2` with
`Real.log β ≤ (L 3 : ℝ)`:
`(N² - 1) / ((N² - 1) + 12 β) ≤ 1 - avgPlaquette N L β ≤ plaquetteDefectLieUpperConst N / β`,
and for `β ≥ 1024 * N⁵` on `isoTorus (2 * M)` (`1 ≤ r, t < M`, `Real.log β ≤ 2 * M`),
`-ln(Re ⟨W_{(2r)×(2t)}(x₀)⟩_β) / ((2r)(2t)) ≤ (2 * plaquetteDefectLieUpperConst N) / β`. -/
theorem plaquetteDefect_and_stringTension_twoSided_inv_beta {N : ℕ} (hN : 2 ≤ N) :
    (∀ {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)], (∀ μ, 2 ≤ L μ) →
      ∀ {β : ℝ}, 2 ≤ β → Real.log β ≤ (L 3 : ℝ) →
        ((N : ℝ) ^ 2 - 1) / (((N : ℝ) ^ 2 - 1) + 12 * β) ≤ 1 - avgPlaquette N L β ∧
          1 - avgPlaquette N L β ≤ plaquetteDefectLieUpperConst N / β) ∧
    (∀ {M r t : ℕ} (hr1 : 1 ≤ r) (hrM : r < M), 1 ≤ t → t < M →
      ∀ (x₀ : Site4D (isoTorus (2 * M))) {β : ℝ},
        1024 * (N : ℝ) ^ 5 ≤ β → Real.log β ≤ (2 * M : ℝ) →
        haveI : NeZero (2 * M) := ⟨by omega⟩
        (-Real.log ((wilsonExpectationC N (isoTorus (2 * M)) β
          (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) / ((2 * r : ℝ) * (2 * t : ℝ)) ≤
          (2 * plaquetteDefectLieUpperConst N) / β) := by
  have hdef : ∀ {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)], (∀ μ, 2 ≤ L μ) →
      ∀ {β : ℝ}, 2 ≤ β → Real.log β ≤ (L 3 : ℝ) →
        ((N : ℝ) ^ 2 - 1) / (((N : ℝ) ^ 2 - 1) + 12 * β) ≤ 1 - avgPlaquette N L β ∧
          1 - avgPlaquette N L β ≤ plaquetteDefectLieUpperConst N / β := by
    intro L _ hL β hβ2 hL3_log
    have hβ_pos : 0 < β := by linarith
    refine ⟨plaquetteDefect_ge_casimir_ratio hN hL hβ_pos, ?_⟩
    have hmono_avg : Monotone (avgPlaquette N L) := by
      refine monotone_of_deriv_nonneg (fun t => (hasDerivAt_avgPlaquette t).differentiableAt) ?_
      intro t
      rw [(hasDerivAt_avgPlaquette t).deriv]
      unfold plaquetteSusceptibility4D wilsonVariance wilsonExpectation
      refine div_nonneg ?_ (Nat.cast_nonneg _)
      exact div_nonneg
        (integral_nonneg fun U => mul_nonneg (sq_nonneg _) (le_of_lt (boltzmannWeight_pos t U)))
        (le_of_lt (partitionFunction_pos N L t))
    have hcont_f : Continuous (fun t : ℝ => avgPlaquette N L t - 1) :=
      (continuous_iff_continuousAt.mpr fun t =>
        (hasDerivAt_avgPlaquette (N := N) (L := L) t).continuousAt).sub continuous_const
    have hdiff_int : freeEnergyDensity4D N L β - freeEnergyDensity4D N L (β / 2) ≤
        (β / 2) * (avgPlaquette N L β - 1) := by
      rw [freeEnergyDensity4D_eq_integral N L β, freeEnergyDensity4D_eq_integral N L (β / 2)]
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hcont_f.intervalIntegrable (μ := volume) 0 (β / 2))
        (hcont_f.intervalIntegrable (μ := volume) (β / 2) β)
      rw [← hadj, add_sub_cancel_left]
      have hconst : ∫ _t in (β / 2)..β, (avgPlaquette N L β - 1) =
          (β / 2) * (avgPlaquette N L β - 1) := by
        rw [intervalIntegral.integral_const, smul_eq_mul]
        ring
      refine le_trans ?_ hconst.le
      refine intervalIntegral.integral_mono_on (by linarith)
        (hcont_f.intervalIntegrable (β / 2) β)
        ((continuous_const (X := ℝ) (y := avgPlaquette N L β - 1)).intervalIntegrable
          (μ := volume) (β / 2) β) ?_
      intro t ht
      linarith [hmono_avg ht.2]
    have hslope : 1 - avgPlaquette N L β ≤
        (2 * (freeEnergyDensity4D N L (β / 2) - freeEnergyDensity4D N L β)) / β := by
      rw [le_div_iff₀ hβ_pos]
      linarith
    refine le_trans hslope (div_le_div_of_nonneg_right ?_ (le_of_lt hβ_pos))
    have h_up := freeEnergyDensity4D_le_exact_lie_slope hN L (by linarith : 1 ≤ β / 2)
    have h_lo := freeEnergyDensity4D_ge_exact_lie_slope hN L (by linarith : 1 ≤ β)
    have hlog_half : Real.log (β / 2) = Real.log β - Real.log 2 :=
      Real.log_div (ne_of_gt hβ_pos) (by norm_num)
    have hlogβ_nn : 0 ≤ Real.log β := Real.log_nonneg (by linarith)
    have hlog_half_le : Real.log (β / 2) ≤ Real.log β := by
      rw [hlog_half]
      have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have hN21_nn : (0 : ℝ) ≤ (N : ℝ) ^ 2 - 1 := by
      have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      nlinarith
    have hL3_pos : (0 : ℝ) < (L 3 : ℝ) :=
      Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) (hL 3))
    have hV_ge_L3 : (L 3 : ℝ) ≤ (Fintype.card (Site4D L) : ℝ) := by
      have hpi : Fintype.card (Site4D L) = ∏ μ : Fin 4, L μ := by
        change Fintype.card ((μ : Fin 4) → ZMod (L μ)) = _
        rw [Fintype.card_pi]
        refine Finset.prod_congr rfl fun μ _ => ZMod.card _
      rw [hpi, Fin.prod_univ_four]
      have hprod1 : 1 ≤ L 0 * L 1 * L 2 :=
        Nat.mul_pos (Nat.mul_pos (by linarith [hL 0]) (by linarith [hL 1])) (by linarith [hL 2])
      exact_mod_cast Nat.le_mul_of_pos_left (L 3) hprod1
    have hrem1 : (((N : ℝ) ^ 2 - 1) / (4 * (L 3 : ℝ))) * Real.log (β / 2) ≤
        ((N : ℝ) ^ 2 - 1) / 4 := by
      have h1 : Real.log (β / 2) ≤ (L 3 : ℝ) := le_trans hlog_half_le hL3_log
      calc (((N : ℝ) ^ 2 - 1) / (4 * (L 3 : ℝ))) * Real.log (β / 2)
          ≤ (((N : ℝ) ^ 2 - 1) / (4 * (L 3 : ℝ))) * (L 3 : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((N : ℝ) ^ 2 - 1) / 4 := by field_simp [ne_of_gt hL3_pos]
    have hrem2 : (((N : ℝ) ^ 2 - 1) / (12 * (Fintype.card (Site4D L) : ℝ))) * Real.log β ≤
        ((N : ℝ) ^ 2 - 1) / 12 := by
      have h1 : Real.log β ≤ (Fintype.card (Site4D L) : ℝ) := le_trans hL3_log hV_ge_L3
      have hV_pos : (0 : ℝ) < (Fintype.card (Site4D L) : ℝ) := lt_of_lt_of_le hL3_pos hV_ge_L3
      calc (((N : ℝ) ^ 2 - 1) / (12 * (Fintype.card (Site4D L) : ℝ))) * Real.log β
          ≤ (((N : ℝ) ^ 2 - 1) / (12 * (Fintype.card (Site4D L) : ℝ))) *
              (Fintype.card (Site4D L) : ℝ) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = ((N : ℝ) ^ 2 - 1) / 12 := by field_simp [ne_of_gt hV_pos]
    have h_up' : freeEnergyDensity4D N L (β / 2) ≤
        -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β +
          (((N : ℝ) ^ 2 - 1) / 4) * Real.log 2 +
          ((N : ℝ) ^ 2 - 1) / 4 + freeEnergyLieUpperOffset N := by
      have halg : -(((N : ℝ) ^ 2 - 1) / 4) * Real.log (β / 2) =
          -(((N : ℝ) ^ 2 - 1) / 4) * Real.log β +
            (((N : ℝ) ^ 2 - 1) / 4) * Real.log 2 := by
        rw [hlog_half]; ring
      linarith
    unfold plaquetteDefectLieUpperConst
    linarith
  refine ⟨hdef, ?_⟩
  intro M r t hr1 hrM ht1 htM x₀ β hβ hM_log
  have : NeZero (2 * M) := ⟨by omega⟩
  have hNr2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hβ2 : 2 ≤ β := by
    have : (32 : ℝ) ≤ (N : ℝ) ^ 5 := by
      have h5 := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNr2 5
      norm_num at h5; exact h5
    linarith
  have hβ_pos : 0 < β := by linarith
  have hL : ∀ μ : Fin 4, 2 ≤ isoTorus (2 * M) μ := fun _ => by change 2 ≤ 2 * M; omega
  rcases rectWilsonLoop_logPerArea_twoSided_bounds hN hβ_pos x₀ hr1 hrM ht1 htM with
    ⟨_, _, hhi⟩
  set u : ℝ := avgPlaquette N (isoTorus (2 * M)) β
  have hu_half : (1 / 2 : ℝ) ≤ u := (avgPlaquette_ge_half_of_ge_explicit hN hL hβ).2
  have hu_pos : 0 < u := by linarith
  have hneg_log : -Real.log u ≤ 2 * (1 - u) := by
    rw [← Real.log_inv u]
    have h1 : Real.log (u⁻¹) ≤ u⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
    have h2 : u⁻¹ - 1 ≤ 2 * (1 - u) := by
      have h3 : u⁻¹ - 1 = (1 - u) / u := by field_simp [ne_of_gt hu_pos]
      rw [h3, div_le_iff₀ hu_pos]
      have hu_le1 : u ≤ 1 := le_of_lt (avgPlaquette_lt_one hN hL hβ_pos)
      nlinarith
    exact le_trans h1 h2
  have hrate := (hdef hL hβ2 (by simpa [isoTorus] using hM_log)).2
  calc (-Real.log ((wilsonExpectationC N (isoTorus (2 * M)) β
        (rectWilsonLoop x₀ (2 * r) (2 * t))).re)) / ((2 * r : ℝ) * (2 * t : ℝ))
      ≤ -Real.log u := hhi
    _ ≤ 2 * (1 - u) := hneg_log
    _ ≤ 2 * (plaquetteDefectLieUpperConst N / β) :=
        mul_le_mul_of_nonneg_left hrate (by norm_num)
    _ = (2 * plaquetteDefectLieUpperConst N) / β := by ring

end TruthMines.YangMills4DMassGap

end
