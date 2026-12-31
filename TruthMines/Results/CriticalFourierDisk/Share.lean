module

public import TruthMines.Results.CriticalFourierDisk.TailSum

/-!
# Equal contributions to the normalized transport tail
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open TruthMines.Core.Analysis.SlicedTransport.DyadicLayers
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.CriticalFourierDisk

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open TruthMines.SlicingSharpness hiding noise
open TruthMines.WeightedFourier
open Finset

open TruthMines.FourierCritical.Examples TruthMines.Core.Analysis.FourierTransport.Sharp
open TruthMines.FourierCritical

namespace Examples

variable {d N i : ℕ} [NeZero d] {p b D h q : ℝ}

def constant (d : ℕ) (p q : ℝ) :=
  Sharp.spacing d ⌈p⌉₊ ^ p * (share q / 24) * (1/16:ℝ)^loss d

lemma constant_pos (d : ℕ) [NeZero d] (p : ℝ) (hq : 0 < q) :
    0 < constant d p q := by
  have := Sharp.spacing_pos d ⌈p⌉₊
  have := share_pos_of_pos hq
  unfold constant
  positivity

lemma root (d : ℕ) [NeZero d] (hN : 0 < N) :
    side d N ^ loss d = (1/16:ℝ)^loss d / √N := by
  have hn : 0 < (N:ℝ) := by positivity
  apply mul_left_cancel₀ hn.ne'
  rw [root_identity d hN,← mul_div_assoc,eq_div_iff (by positivity),mul_assoc,
    Real.mul_self_sqrt hn.le,mul_comm]

lemma exact_tail (hN : 0 < N) (d : ℕ) [NeZero d] (h b D : ℝ) (i : ℕ) :
    let p := h+loss d
    let q := p/b
    distance d N p b i ^ p * (amount q h D (side d N) N * mass q i) =
      constant d p q * D / √N := by
  intro p q
  have hs := Sharp.spacing_pos d ⌈p⌉₊
  have hL := side_pos d hN
  have he : side d N ^ p = side d N ^ h * side d N ^ loss d :=
    Real.rpow_add hL _ _
  rw [distance,Real.mul_rpow hs.le (mul_pos hL (pitch_pos ..)).le,
    Real.mul_rpow hL.le (pitch_pos ..).le,he]
  calc
    _ = Sharp.spacing d ⌈p⌉₊ ^ p * side d N ^ loss d *
        (amount q h D (side d N) N * (mass q i * pitch b N i ^ p * side d N ^ h)) := by ring
    _ = _ := by
      rw [show mass q i * pitch b N i ^ p = share q / radius N ^ q from pitch_cost b p N i,
        normalize q h N hL D,root d hN,constant]
      ring

lemma one_tail {U : ℕ → Pair d} {c : ℕ → Space d}
    {γ : Measure (Space d × Space d)} [IsProbabilityMeasure γ]
    (C : Cells c N) (H : Pattern U p (pitch b N) N) (hi : i < N)
    (hp : p = h + loss d) (hb : 0 < b) (hD : 0 < D)
    (hl : γ.fst = mixture c (fun j => (U j).l) N (p/b) (amount (p/b) h D (side d N) N))
    (hr : γ.snd = mixture c (fun j => (U j).r) N (p/b) (amount (p/b) h D (side d N) N)) :
    constant d p (p/b) * D / √N ≤ tail γ p (distance d N p b i) := by
  have hq := div_pos (zero_lt_one.trans_le H.hp) hb
  have ht : 0 ≤ amount (p/b) h D (side d N) N := by
    have := side_pos d C.pos
    have := radius_pos' N
    unfold amount
    positivity
  have he := crosses C H hi ht hq hl hr
  subst p
  refine (exact_tail C.pos d h b D i).symm.le.trans ?_
  exact mul_le_mul_of_nonneg_left he (Real.rpow_nonneg (distance_pos d C.pos _ _ _).le _)

end Examples

end TruthMines.CriticalFourierDisk
