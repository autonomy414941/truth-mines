/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.GlobalLoads
public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.ActualHessian

/-!
# The actual nonflat periodic coarse-graining Hessian

The ordered Wilson and blocked-link actions are summed over the true
fine plaquettes and coarse links. The moment and load bounds give the
volume-independent perturbation constant 2148. All matrix norms are
the actual operator or Hilbert--Schmidt norms.
-/

@[expose] public noncomputable section

open Matrix NormedSpace
open scoped BigOperators Matrix.Norms.L2Operator

namespace TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath

open BalancedCell

variable (K : Fin 4→ℕ) [∀ i,NeZero (K i)]
variable {J : Type*} [Fintype J] [DecidableEq J] [Nonempty J]

def periodicWilsonHessian (U : FineLink K→unitary (Mat J)) (X : FineLink K→Mat J) : ℝ :=
  ∑ c : Site4D K,∑ r : PlaquetteRow,
    wilsonPathHessian (wordFactors K U X c (plaquetteRowWord r))

def periodicBlockingHessian (U : FineLink K→unitary (Mat J)) (X : FineLink K→Mat J)
    (T : CoarseLink K→Mat J) : ℝ :=
  ∑ c : Site4D K,∑ μ : Axis,
    chordalPathHessian pathProbability
      (fun p : BlockPath=>wordFactors K U X c (blockingWord p.1 p.2 μ)) (T (c,μ))

def periodicHessian (U : FineLink K→unitary (Mat J)) (X : FineLink K→Mat J)
    (T : CoarseLink K→Mat J) : ℝ :=
  periodicWilsonHessian K U X + periodicBlockingHessian K U X T

/-- The exact flat value, not a separately stipulated quadratic form. -/
def periodicFlatHessian (X : FineLink K→Mat J) : ℝ :=
  periodicHessian K (fun _=>1) X (fun _=>1)

private theorem abs_sum_difference {A : Type*} [Fintype A] (f g : A→ℝ) :
    |(∑ i,f i)-(∑ i,g i)|≤∑ i,|f i-g i| := by
  rw [← Finset.sum_sub_distrib]
  exact Finset.abs_sum_le_sum_abs _ _

private theorem abs_nested_sum_difference {A B : Type*} [Fintype A] [Fintype B]
    (f g : A→B→ℝ) :
    |(∑ a,∑ b,f a b)-(∑ a,∑ b,g a b)|≤∑ a,∑ b,|f a b-g a b| :=
  (abs_sum_difference (fun a=>∑ b,f a b) (fun a=>∑ b,g a b)).trans
    (Finset.sum_le_sum fun a _=>abs_sum_difference (f a) (g a))

theorem periodicWilsonHessian_difference (U : FineLink K→unitary (Mat J))
    (X : FineLink K→Mat J) (ε : ℝ) (he : 0≤ε)
    (hU : ∀ e,‖(U e:Mat J)-1‖≤ε/2) :
    |periodicWilsonHessian K U X-periodicWilsonHessian K (fun _=>1) X|≤
      48*ε*fieldEnergy K X := by
  unfold periodicWilsonHessian
  apply (abs_nested_sum_difference _ _).trans
  calc
    _ ≤ ∑ c : Site4D K,∑ r : PlaquetteRow,8*ε*occurrenceEnergy K X c (plaquetteRowWord r) := by
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro r _
      let l := plaquetteRowWord r
      have hl : l.length=4 := plaquetteWord_length r.1 r.2
      have h := wilsonPathHessian_difference (wordFactors K U X c l)
      rw [flat_wordFactors] at h
      have hB := wordFactors_background_le K U X c l ε hU
      have hX := wordFactors_tangentSq_le K U X c l
      rw [hl] at hB hX
      change _ ≤ 8*ε*occurrenceEnergy K X c l
      apply h.trans
      have hX' : tangentSize (wordFactors K U X c l)^2≤4*occurrenceEnergy K X c l := by
        exact_mod_cast hX
      calc
        _ ≤ ε/2*4*(tangentSize (wordFactors K U X c l)^2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hB) (sq_nonneg _)
        _ ≤ ε/2*4*(4*occurrenceEnergy K X c l) :=
          mul_le_mul_of_nonneg_left hX' (by positivity)
        _ = _ := by ring
    _ = _ := by
      simp_rw [← Finset.mul_sum]
      rw [wilson_occurrenceEnergy]
      ring

omit [∀ (i : Fin 4), NeZero (K i)] [Nonempty J] in
private theorem physicalTangentSquareMean_bound (U : FineLink K→unitary (Mat J))
    (X : FineLink K→Mat J) (c : Site4D K) (μ : Axis) :
    tangentSquareMean pathProbability
      (fun p : BlockPath=>wordFactors K U X c (blockingWord p.1 p.2 μ)) ≤
      ∑ p : BlockPath,pathProbability p*pathLen p*
        occurrenceEnergy K X c (blockingWord p.1 p.2 μ) := by
  unfold tangentSquareMean
  apply Finset.sum_le_sum
  intro p _
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pathProbability_nonneg p)
  have h := wordFactors_tangentSq_le K U X c (blockingWord p.1 p.2 μ)
  rw [blockingWord_length] at h
  exact h

theorem periodicBlockingHessian_difference (U : FineLink K→unitary (Mat J))
    (X : FineLink K→Mat J) (T : CoarseLink K→Mat J) (ε : ℝ) (he : 0≤ε)
    (hU : ∀ e,‖(U e:Mat J)-1‖≤ε/2) (hT : ∀ e,‖T e-1‖≤ε) :
    |periodicBlockingHessian K U X T-periodicBlockingHessian K (fun _=>1) X (fun _=>1)|≤
      2100*ε*fieldEnergy K X := by
  unfold periodicBlockingHessian
  apply (abs_nested_sum_difference _ _).trans
  calc
    _ ≤ ∑ c : Site4D K,∑ μ : Axis,32*(13/2+4)*ε*
        (∑ p : BlockPath,pathProbability p*pathLen p*
          occurrenceEnergy K X c (blockingWord p.1 p.2 μ)) := by
      apply Finset.sum_le_sum
      intro c _
      apply Finset.sum_le_sum
      intro μ _
      let l := fun p : BlockPath=>wordFactors K U X c (blockingWord p.1 p.2 μ)
      have hmove (p : BlockPath) : backgroundSize (l p)≤ε/2*pathLen p := by
        have h := wordFactors_background_le K U X c (blockingWord p.1 p.2 μ) ε hU
        rw [blockingWord_length] at h
        exact h
      have hL2 : (∑ p : BlockPath,pathProbability p*pathLen p^2)≤(13/2:ℝ)^2 := by
        rw [pathLength_square_mean]
        norm_num
      have h := chordalPathHessian_difference pathProbability l pathLen
        pathProbability_nonneg pathProbability_sum ε he hmove pathLength_mean hL2
        (T (c,μ)) (hT (c,μ))
      have hflat : (fun p=>flatPath (l p)) =
          fun p : BlockPath=>wordFactors K (fun _=>1) X c (blockingWord p.1 p.2 μ) := by
        funext p
        exact flat_wordFactors K U X c _
      rw [hflat] at h
      exact h.trans (mul_le_mul_of_nonneg_left
        (physicalTangentSquareMean_bound K U X c μ) (by positivity))
    _ = 32*(13/2+4)*ε*
        (∑ c : Site4D K,∑ r : BlockingRow,
          blockingRowWeight r*occurrenceEnergy K X c (blockingRowWord r)) := by
      simp_rw [← Finset.mul_sum,Fintype.sum_prod_type]
      rfl
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (blocking_occurrenceEnergy K X)
        (show 0≤32*(13/2+4)*ε by positivity)
      convert h using 1; ring

/-- Actual nonflat Hessian perturbation on every periodic size, with
the independently checked path-length and unsigned incidence loads. -/
theorem periodicHessian_difference (U : FineLink K→unitary (Mat J))
    (X : FineLink K→Mat J) (T : CoarseLink K→Mat J) (ε : ℝ) (he : 0≤ε)
    (hU : ∀ e,‖(U e:Mat J)-1‖≤ε/2) (hT : ∀ e,‖T e-1‖≤ε) :
    |periodicHessian K U X T-periodicFlatHessian K X|≤2148*ε*fieldEnergy K X := by
  unfold periodicFlatHessian periodicHessian
  rw [show periodicWilsonHessian K U X+periodicBlockingHessian K U X T-
    (periodicWilsonHessian K (fun _=>1) X+periodicBlockingHessian K (fun _=>1) X (fun _=>1)) =
      (periodicWilsonHessian K U X-periodicWilsonHessian K (fun _=>1) X)+
      (periodicBlockingHessian K U X T-periodicBlockingHessian K (fun _=>1) X (fun _=>1)) by ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 48*ε*fieldEnergy K X+2100*ε*fieldEnergy K X :=
      add_le_add (periodicWilsonHessian_difference K U X ε he hU)
        (periodicBlockingHessian_difference K U X T ε he hU hT)
    _ = _ := by ring

/-- The actual coarse algebra background, interpolated by the
half-edge weights and exponentiated, satisfies the same estimate. -/
theorem interpolatedHessian_difference (A : CoarseLink K→Mat J)
    (hA : ∀ e,A e∈skewAdjoint (Mat J)) (X : FineLink K→Mat J)
    (ε : ℝ) (he : 0≤ε) (h : ∀ e,‖A e‖≤ε) :
    |periodicHessian K (backgroundUnitary K A hA) X (fun e=>exp (A e))-
      periodicFlatHessian K X|≤2148*ε*fieldEnergy K X :=
  periodicHessian_difference K _ X _ ε he
    (backgroundUnitary_chord K A hA ε h)
    (fun e=>(norm_exp_skew_sub_one _ (hA e)).trans (h e))

end TruthMines.Core.MeasureTheory.GaugeTheory.NonflatPath
