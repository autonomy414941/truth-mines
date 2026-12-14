module

public import TruthMines.CriticalFourierDisk.Schur

/-!
# Charging finitely many distance thresholds at once
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport
open TruthMines.SlicingSharpness hiding band level noise
open TruthMines.WeightedFourier
open Finset

variable {d : ℕ} {p : ℝ} {a t : ℕ → ℝ}

def collect (U : ℕ → Tariff p) : ℕ → Tariff p
  | 0 => Tariff.free p
  | n+1 => (collect U n).add (U n)

lemma collect_cost (U : ℕ → Tariff p) (n : ℕ) (r : ℝ) :
    (collect U n).cost r = ∑ j ∈ range n, (U j).cost r := by
  induction n with
  | zero => simp [collect,Tariff.free]
  | succ n ih => simp only [collect,Tariff.add,ih,sum_range_succ]

def bundle (hp : 1 < p) (ht : ∀ j, 0 < t j) (ha : ∀ j, 0 ≤ a j) (N : ℕ) :=
  collect (fun j => (threshold hp (ht j)).times (ha j)) (N+1)

lemma bundle_bounded (hp : 1 < p) (ht : ∀ j, 0 < t j) (ha : ∀ j, 0 ≤ a j)
    (hg : ∀ j, 2*t (j+1) ≤ t j) (N : ℕ) :
    Bounded (bundle hp ht ha N).cost p (amplification p * √(∑ j ∈ range (N+1), a j^2)) := by
  refine ⟨mul_nonneg (amplification_pos hp).le (Real.sqrt_nonneg _),fun J => ?_⟩
  have he (i : ℕ) : ratio (bundle hp ht ha N).cost p i =
      ∑ j ∈ range (N+1), a j * overlap p t i j := by
    simp only [ratio,bundle,collect_cost,Finset.sum_div,Tariff.times,threshold,
      mul_div_assoc,bump_ratio p (ht _) (scale_pos _),overlap]
  simp_rw [he]
  exact overlap_square hp ht hg a N J

def tail {X : Type*} [MetricSpace X] [MeasurableSpace X] (γ : Measure (X × X))
    (p r : ℝ) := r^p * γ.real {z | r ≤ dist z.1 z.2}

def TailSquare {X : Type*} [MetricSpace X] [MeasurableSpace X] (γ : Measure (X × X))
    (p K : ℝ) : Prop :=
  ∀ t : ℕ → ℝ, (∀ j, 0 < t j) → (∀ j, 2*t (j+1) ≤ t j) → ∀ N : ℕ,
    (∑ j ∈ range (N+1), tail γ p (t j) ^ 2) ≤ K^2

variable {γ : Measure (Disk d × Disk d)} [IsProbabilityMeasure γ]

lemma Tariff.int (U : Tariff p) (γ : Measure (Disk d × Disk d)) [IsProbabilityMeasure γ] :
    Integrable (fun z => U.cost (dist z.1 z.2)) γ :=
  (U.test d).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma threshold_lower {r : ℝ} (hp : 1 < p) (hr : 0 < r) :
    tail γ p r ≤ ∫ z, (threshold hp hr).cost (dist z.1 z.2) ∂γ := by
  have hm : MeasurableSet {z : Disk d × Disk d | r ≤ dist z.1 z.2} := by measurability
  rw [tail,mul_comm,← smul_eq_mul,← integral_indicator_const _ hm]
  apply integral_mono ((integrable_const _).indicator hm) (Tariff.int ..)
  intro z
  by_cases h : r ≤ dist z.1 z.2
  · rw [indicator_of_mem (show z ∈ {z | r ≤ dist z.1 z.2} from h)]
    exact above hp hr h
  rw [indicator_of_notMem (show z ∉ {z | r ≤ dist z.1 z.2} from h)]
  exact (threshold hp hr).nn dist_nonneg

theorem Pays.tails {K : ℝ} (H : Pays γ p K) (hp : 1 < p) :
    TailSquare γ p (K * amplification p) := by
  intro t ht hg N
  let a := fun j => tail γ p (t j)
  have ha (j : ℕ) : 0 ≤ a j :=
    mul_nonneg (Real.rpow_pos_of_pos (ht j) _).le measureReal_nonneg
  let S := ∑ j ∈ range (N+1), a j ^ 2
  have hn : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have hs : S ≤ K * amplification p * √S := by
    rw [mul_assoc]
    refine le_trans ?_ (H _ _ (bundle_bounded hp ht ha hg N))
    simp only [bundle,collect_cost,Tariff.times]
    rw [integral_finsetSum _ (fun j _ => ((threshold hp (ht j)).int γ).const_mul (a j))]
    exact sum_le_sum (fun j _ => by
      rw [integral_const_mul,sq]
      exact mul_le_mul_of_nonneg_left (threshold_lower hp (ht j)) (ha j))
  change S ≤ _
  rcases hn.eq_or_lt with he|he
  · exact he.symm.le.trans (sq_nonneg _)
  have hb : √S ≤ K * amplification p := by
    apply le_of_mul_le_mul_right _ (Real.sqrt_pos.mpr he)
    rwa [Real.mul_self_sqrt hn]
  exact (Real.sq_sqrt hn).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2)

end TruthMines.CriticalFourierDisk
