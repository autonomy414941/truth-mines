module

public import TruthMines.Results.MixedSlicing.PowerCosts

/-!
# A linear bound on the cost of the dual interpolation
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.GeometricBand (scale scale_pos)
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
variable {f g h : ℝ → ℂ} {F G : 𝓢(Space d,ℂ)} {C D : ℝ}
variable {μ ν : Measure (Space d)}
variable [NeZero d] {u v : Orth d → ℝ} {M N H : ℝ}
variable {β : ℝ} {i j J : ℕ}
variable {K : ℝ} {w z : ℝ → ℝ}

def allowance (d : ℕ) :=
  max (CriticalFourierDisk.budget d d) (volume.real (region d))

/-- The same sequence of charges must work for every angular decomposition. -/
def Controlled (μ ν : Measure (Space d)) (K : ℝ) (J : ℕ) (b Y : ℕ → ℝ) :=
  ∀ i ≤ J, ∀ {u v}, Partition μ ν u v →
    Y i ≤ K * ((∫ g, u g ∂orthHaar d) / scale (i+1)^(d:ℝ) +
      √(∫ g, v g^2 ∂orthHaar d) / scale (i+1)^squareOrder d * √(b i))

/-- Linearity in the distance cost and its bound allows simultaneous optimization. -/
structure Eligible (μ ν : Measure (Space d)) (K : ℝ) (w : ℝ → ℝ) (B : ℝ) : Prop where
  nn : 0 ≤ B
  sum : ∀ (J : ℕ) (b Y : ℕ → ℝ), (∀ i, 0 ≤ b i) →
    (∑ i ∈ range (J+1), b i) ≤ allowance d → Controlled μ ν K J b Y →
    (∑ i ∈ range (J+1), w (scale (i+1)) * Y i) ≤ B

lemma Eligible.add (h : Eligible μ ν K w B) (k : Eligible μ ν K z C) :
    Eligible μ ν K (fun x => w x + z x) (B+C) := by
  refine ⟨add_nonneg h.nn k.nn,fun J b Y hb hh ht => ?_⟩
  simp only [add_mul,sum_add_distrib]
  exact add_le_add (h.sum J b Y hb hh ht) (k.sum J b Y hb hh ht)

lemma Eligible.times (h : Eligible μ ν K w B) (ha : 0 ≤ a) :
    Eligible μ ν K (fun x => a * w x) (a*B) := by
  refine ⟨mul_nonneg ha h.nn,fun J b Y hb hh ht => ?_⟩
  simp only [mul_assoc,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sum J b Y hb hh ht) ha

def angularFactor (d : ℕ) (r : ℝ) := TruthMines.Core.Analysis.GeometricBand.total (tilt d r * (r-1)) +
  √(TruthMines.Core.Analysis.GeometricBand.total (tilt d r * (2-r))) * √(allowance d)

omit [NeZero d] in
lemma factor_pos (hd : 2 < d) (hr : 1 < r) : 0 < angularFactor d r :=
  add_pos_of_pos_of_nonneg (TruthMines.Core.Analysis.GeometricBand.total_pos (mul_pos (tilt_pos hd hr) (sub_pos.mpr hr)))
    (by positivity)

lemma critical_rate (hr : 1 < r) (D b : ℝ) (i : ℕ) :
    scale (i+1)^angularPower d r *
      ((∫ g, upperPart μ ν D (tilt d r) i g ∂orthHaar d) / scale (i+1) ^ (d:ℝ) +
        √(∫ g, lowerPart μ ν D (tilt d r) i g ^ 2 ∂orthHaar d) /
          scale (i+1)^squareOrder d * √b) =
      linearCharge μ ν D (tilt d r) r i + squareCharge μ ν D (tilt d r) r i * √b := by
  have ht := scale_pos (i+1)
  have he : scale (i+1) ^ (tilt d r * (2-r)) =
      (scale (i+1) ^ (angularPower d r - squareOrder d)) ^ 2 := by
    rw [← Real.rpow_mul_natCast ht.le,Nat.cast_ofNat,power_square hr]
  rw [linearCharge,squareCharge,he,Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (by positivity),← Real.rpow_neg ht.le,← power_linear hr,
    Real.rpow_sub ht,Real.rpow_sub ht]
  ring

lemma power_eligible (hμ : First μ) (hν : First ν) (hd : 2 < d) (hr : 1 < r) (hs : r < 2)
    (hK : 0 ≤ K) (hD : 0 < D) (hm : mixed μ ν r ≤ D) :
    Eligible μ ν K (powerCost hd hr hs).cost (K * (angularFactor d r * D)) := by
  refine ⟨mul_nonneg hK (mul_nonneg (factor_pos hd hr).le hD.le),fun J b Y hb hh ht => ?_⟩
  let β := tilt d r
  have ha := tilt_pos hd hr
  have he (i : ℕ) (hi : i ∈ range (J+1)) :
      (powerCost hd hr hs).cost (scale (i+1)) * Y i ≤
        K * (linearCharge μ ν D β r i + squareCharge μ ν D β r i * √(b i)) := by
    refine (mul_le_mul_of_nonneg_left
      (ht i (Nat.lt_succ_iff.mp (mem_range.mp hi)) (pieces hμ hν D β i))
      ((powerCost hd hr hs).nn (scale_pos _).le)).trans_eq ?_
    rw [mul_left_comm,← critical_rate hr]
    rfl
  refine (sum_le_sum he).trans ?_
  rw [← Finset.mul_sum,sum_add_distrib,angularFactor,add_mul]
  apply mul_le_mul_of_nonneg_left _ hK
  refine add_le_add ((linear_sum hμ hν hD ha hr hm J).trans_eq (mul_comm ..)) ?_
  refine (Real.sum_mul_le_sqrt_mul_sqrt (range (J+1))
    (squareCharge μ ν D β r) (fun i => √(b i))).trans ?_
  simp only [Real.sq_sqrt (hb _)]
  refine (mul_le_mul (Real.sqrt_le_sqrt (square_sum hμ hν hD ha hr hm hs J))
    (Real.sqrt_le_sqrt hh) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hD.le]
  ring

end TruthMines.MixedSlicing
