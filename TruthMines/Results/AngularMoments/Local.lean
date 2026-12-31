module

public import TruthMines.Results.MixedSlicing.Rates
public import TruthMines.Results.FourierCritical.Upper

/-!
# The two directional estimates with a moving spatial cutoff
-/

@[expose] public section

open Set Metric MeasureTheory Real Filter Topology
open scoped ENNReal RealInnerProductSpace

noncomputable section

namespace TruthMines.AngularMoments

open TruthMines.EvenSlicing TruthMines.Core.Analysis.SlicedTransport TruthMines.Core.MeasureTheory.OrthogonalHaar TruthMines.MomentSlicing
open scoped InnerProductSpace
open scoped FourierTransform SchwartzMap
open TruthMines.CramerWold
open TruthMines.Core.Analysis.TransportDual TruthMines.WeakSlicing TruthMines.FourierTransport TruthMines.Core.Analysis.FourierTransport
open Finset
open TruthMines.MixedSlicing TruthMines.FourierCritical
open scoped ContDiff

variable {d n i j N : ℕ} {a s t u x y r β m q K H L B D R C : ℝ}
variable [NeZero d] {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {u v : Orth d → ℝ} {f : Test d}

omit [NeZero d] in
lemma local_square (ht : 0 < t) (hR : t ≤ R) (hH : 0 < H)
    (hf : ∀ x, |f x| ≤ H) (hs : vanishes f (5*R)) :
    √(∫ x, view t f x ^ 2) ≤ H * √(22^d * unitVolume (Space d)) * (R/t)^loss d := by
  have hp := ht.trans_le hR
  have hx := view_support ht hR hs
  have hu := view_diff t f
  have hg := compact_sq (pack (supp hx) hu) (by positivity : 0 < 11*(R/t))
    (L := H) (fun x => by simpa using view_bound hf t x) (fun x hx' => by simp [hx x hx'])
  have he : ((R/t)^loss d)^2 = (R/t)^d := by
    rw [← Real.rpow_mul_natCast (by positivity),TruthMines.Core.Analysis.FourierTransport.loss]
    push_cast
    rw [div_mul_cancel₀ _ (by norm_num),Real.rpow_natCast]
  simp only [pack_eq,Complex.norm_real,Real.norm_eq_abs,sq_abs] at hg
  have := unitVolume_pos (Space d)
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, hg.trans_eq ?_⟩
  rw [show 2*(11*(R/t)) = 22*(R/t) by ring,mul_pow (22:ℝ),
    mul_pow _ _ 2,mul_pow _ _ 2,he,Real.sq_sqrt (by positivity)]
  ring

structure Local (d : ℕ) [NeZero d] (K : ℝ) : Prop where
  pos : 0 < K
  bound : ∀ {μ ν : Measure (Space d)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    First μ → First ν → ∀ {u v}, Partition μ ν u v →
    ∀ {L t R H : ℝ} {f : Test d}, 0 < L → 0 < t → t ≤ R → 0 < H →
    (∀ x, |f x| ≤ H) → vanishes f (5*R) →
    |read μ L (twice d t f) - read ν L (twice d t f)| ≤
      K * H / L * ((R/t)^((d:ℝ)-1) / t * (∫ g, u g ∂orthHaar d) +
        (R/t)^loss d / t * √(∫ g, v g^2 ∂orthHaar d))

theorem local_estimate (d : ℕ) [NeZero d] (hd : 2 ≤ d) : ∃ K : ℝ, Local d K := by
  obtain ⟨B,C,hB,hC,h⟩ := smooth_split hd
  let X := B * 11^(d-1) * 2
  let Y := C * 2 * √(22^d * unitVolume (Space d))
  have hx : 0 ≤ X := by unfold X; positivity
  have hy : 0 ≤ Y := by unfold Y; positivity
  let K := X + Y + 1
  refine ⟨K,by
    constructor
    · unfold K; positivity
    intro μ ν _ _ hμ hν u v hP L t R H f hL ht hR hH hf hs
    have hr := ht.trans_le hR
    have hj := h hμ hν hP (by positivity : 0 ≤ 2/(L*t)) (by positivity) hH.le
      (view_diff t f) (view_support ht hR hs) (view_bound hf t)
    rw [twice_read μ hL ht,twice_read ν hL ht]
    refine hj.trans ?_
    have he : (d:ℝ)-1 = ((d-1:ℕ):ℝ) := by rw [Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one]
    rw [he,Real.rpow_natCast,mul_pow,mul_add]
    refine add_le_add (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold K; linarith : X ≤ K) hH.le) hL.le)
      (mul_nonneg (by positivity) (integral_nonneg hP.left)))) ?_
    · unfold X; ring
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (local_square ht hR hH hf hs)
      (by positivity : 0 ≤ C * (2/(L*t)))) (sqrt_nonneg _)).trans ?_
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold K; linarith : Y ≤ K) hH.le) hL.le) (by positivity))
    unfold Y
    ring⟩

end TruthMines.AngularMoments
