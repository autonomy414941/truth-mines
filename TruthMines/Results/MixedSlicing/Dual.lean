module

public import TruthMines.Results.MixedSlicing.Contributions

/-!
# A dual estimate simultaneously valid for sums of critical costs
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_anti scale_pos scale_unit)
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.MixedSlicing

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open Finset
open TruthMines.CriticalFourierDisk
open scoped ContDiff

variable {d n k : ℕ} {a s t u x y r L B R : ℝ} {e : Space d}
variable [NeZero d] {μ ν : Measure (Disk d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {u v : Orth d → ℝ} {M N H b K : ℝ} {f : Test d}
variable {m i j J : ℕ} {P : Gauge} {w : ℕ → ℝ}
variable (Q : OneScale d K) (G : Growth P (d : ℝ)) (E : Envelope d m P)
  (hb : Eligible (realize μ) (realize ν) K P.cost B)
include Q G hb

lemma centered_terms (N : ℕ) {j f : ℕ → ℕ} (hj : ∀ i, i ≤ j i)
    (hu : ∀ i ≤ N, j i ≤ N+1) (ht : ∀ i, scale (f i) ≤ width (j i))
    (hs : (∑ i ∈ range (N+1), amount E d N (j i)) ≤ CriticalFourierDisk.budget d d) :
    (∑ i ∈ range (N+1), |delta μ ν ((averaging d).smooth (scale (i+1))
      ((averaging d).commutator E N (j i) (scale (f i))))|) ≤
        CriticalFourierDisk.surcharge d * B :=
  contributions Q G hb N hj _ (w := fun i => amount E d N (j i)) (fun _ => amount_nn ..)
    (hs.trans (le_max_left ..))
    (fun i _ => comm_support E N (j i) (scale_pos _) (scale_unit _))
    (fun i _ => comm_height E N (j i) (scale_pos _) (ht i))
    (fun i hi => comm_norm E G (hu i hi) (scale_pos _) (scale_unit _) (ht i))

theorem dual :
    (∫ x, E.u x ∂μ) - (∫ x, E.v x ∂ν) ≤ 3 * CriticalFourierDisk.surcharge d * B := by
  apply of_interpolants E
  intro N
  have ha := centered_terms Q G E hb N (j := id) (f := id) (fun i => le_rfl)
    (fun i hi => hi.trans (Nat.le_succ N)) (fun i => by unfold width; dsimp; linarith [scale_pos i])
    (amount_sum E d G.gt N N)
  have he := amount_sum E d G.gt N (N+1)
  rw [sum_range_succ'] at he
  have hc := centered_terms Q G E hb N (j := fun i => i+1) (f := fun i => i+2)
    Nat.le_succ (fun i hi => Nat.succ_le_succ hi)
    (fun i => by rw [width_succ]; exact scale_anti (by omega))
    ((le_add_of_nonneg_right (amount_nn E d N 0)).trans he)
  rw [Convolver.decompose,map_add,map_sum]
  refine (add_le_add (le_trans ?_ (add_le_add ha hc)) (coarse Q G E hb)).trans_eq (by ring)
  rw [← sum_add_distrib]
  exact sum_le_sum fun i _ => by
    rw [Convolver.centered,map_sub,map_sub,sub_eq_add_neg]
    exact add_le_add (le_abs_self _) (neg_le_abs _)

end TruthMines.MixedSlicing
