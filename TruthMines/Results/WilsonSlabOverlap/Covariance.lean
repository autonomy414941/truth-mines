module

public import TruthMines.Results.WilsonSlabOverlap.SlabLaw
public import TruthMines.Results.WilsonSlabOverlap.Spin

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonSlabOverlap

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory

open Filter
variable {n : ℕ} [NeZero n]

theorem mean_zero (b : ℝ) (U : Field n) (x : Site4D (box n)) (i : Fin 4) :
    slabMean b U (spin x i) = 0 := by
  have h := integral_mul_left_eq_self (μ:=dg n)
    (fun W => conditionalWeight b U W * spin x i W) (fun _ => flipSpin)
  simp only [flip_weight, spin_neg, mul_neg, integral_neg] at h
  unfold slabMean
  unfold dg at h
  linarith

theorem cov_eq (b : ℝ) (U : Field n) (x y : Site4D (box n)) (i j : Fin 4) :
    slabCov b U x y i j = slabMean b U (fun W => spin x i W * spin y j W) := by
  rw [slabCov, mean_zero, zero_mul, sub_zero]

theorem continuous_cov (b : ℝ) (x y : Site4D (box n)) (i j : Fin 4) :
    Continuous (fun U => slabCov b U x y i j) := by
  simp_rw [cov_eq]
  exact continuous_mean b ((continuous_spin x i).mul (continuous_spin y j))

def productComponent (x y : Site4D (box n)) (i j : Fin 4) (p : Pair n) :=
  (spin x i p.1 * spin y j p.1) * (spin x i (secondField p) * spin y j (secondField p))

omit [NeZero n] in
theorem continuous_product (x y : Site4D (box n)) (i j : Fin 4) :
    Continuous (productComponent x y i j) :=
  let h := (continuous_spin x i).mul (continuous_spin y j)
  (h.comp continuous_fst).mul (h.comp continuous_secondField)

theorem one_entry (b : ℝ) (x y : Site4D (box n)) (hx : x 0 = 0) (hy : y 0 = 0)
    (i j : Fin 4) :
    ∫ p, productComponent x y i j p ∂replicaLaw n b =
      ∫ U, slabCov b U x y i j ^ 2 ∂wilsonMeasure 2 (box n) b := by
  simp_rw [cov_eq]
  exact replica_square b (f:=fun U => spin x i U * spin y j U)
    ((continuous_spin x i).mul (continuous_spin y j)) fun U W => by
      rw [spin_refresh x hx, spin_refresh y hy]

theorem overlap_hs (b : ℝ) (x y : Site4D (box n)) (hx : x 0 = 0) (hy : y 0 = 0) :
    overlapCorrelation b x y =
      ∫ U, ∑ i, ∑ j, slabCov b U x y i j ^ 2 ∂wilsonMeasure 2 (box n) b := by
  have hs (p : Pair n) : spinPair x p * spinPair y p =
      ∑ i, ∑ j, productComponent x y i j p := by
    simp only [spinPair, overlap_sum, Finset.sum_mul, Finset.mul_sum, productComponent]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← pair_integral]
  simp_rw [hs]
  rw [integral_finsetSum _ (fun i _ => compactInt
      (f:=fun p => ∑ j, productComponent x y i j p)
      (continuous_finsetSum _ (fun j _ => continuous_product x y i j))),
    integral_finsetSum _ (fun i _ => compactInt
      (f:=fun U => ∑ j, slabCov b U x y i j ^ 2)
      (continuous_finsetSum _ (fun j _ => (continuous_cov b x y i j).pow 2)))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => compactInt (continuous_product x y i j)),
    integral_finsetSum _ (fun j _ => compactInt (f:=fun U => slabCov b U x y i j ^ 2)
      ((continuous_cov b x y i j).pow 2))]
  exact Finset.sum_congr rfl fun j _ => one_entry b x y hx hy i j

theorem exact_identity : replicaIdentity := by
  intro L inst _ b x y hx hy
  refine ⟨overlap_hs b x y hx hy, ?_, ?_⟩
  · rw [overlap_hs b x y hx hy]
    exact integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  · rw [← pair_integral]
    have hi : Integrable (fun p => spinPair x p * spinPair y p) (replicaLaw L b) :=
      compactInt ((continuous_spinPair x).mul (continuous_spinPair y))
    have hp (p : Pair L) : spinPair x p * spinPair y p ≤ 1 :=
      (le_abs_self _).trans (by
        rw [abs_mul]
        exact (mul_le_mul_of_nonneg_right (abs_spinPair_le x p) (abs_nonneg _)).trans
          (by simpa using abs_spinPair_le y p))
    simpa using integral_mono hi (integrable_const (1 : ℝ)) hp

end TruthMines.Results.WilsonSlabOverlap
