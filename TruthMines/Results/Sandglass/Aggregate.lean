module

public import TruthMines.Results.Sandglass.Packing
public import TruthMines.Results.Sandglass.Noise
public import TruthMines.Results.Sandglass.Comparison

/-!
# Combining the three entropy inequalities

Use weights 0.212 on the two difference bounds, 0.488 on
the chain rule with the conditional mask entropy estimate, and
0.300 on comparison with independent draws. All terms left over
are local functions of a single coordinate and its posteriors.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

def localCost (a b : ℝ) :=
  0.576 * (a * binEntropy b) + 0.212 * (a^2 * binEntropy b) -
    0.488 * (a * phi (odds * b))

def globalCost (p q z u v : ℝ) :=
  0.212 * (binEntropy p + binEntropy q) + 1.276 * binEntropy z +
    0.300 * (z * log odds - log (1+odds) * (u*v))

namespace Scaled

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {X : Side I A} {Y : Side I B} (h : Scaled X Y)

def bill (i : I) :=
  globalCost (h.diff i) (h.flip.diff i) (h.masked i) (X.marginal i) (Y.marginal i) +
    h.slice i (fun a b ↦ localCost a b + localCost b a)

private theorem local_sum (hy : Recovers Y X) :
    0.788 * h.hidden - 0.212 * h.shown - 0.488 * h.noise ≤
      ∑ i, h.slice i localCost := by
  have he (i : I) : h.slice i localCost =
      0.576 * h.slice i (fun a b ↦ a * binEntropy b) +
      0.212 * h.slice i (fun a b ↦ a^2 * binEntropy b) -
      0.488 * h.slice i (fun a b ↦ a * phi (odds * b)) := by
    rw [← h.slice_mul,← h.slice_mul,← h.slice_mul,← h.slice_add,← h.slice_sub]
    rfl
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum]
  linarith only [h.direct hy,h.residual hy,h.noise_bound]

omit [Nonempty B] in
theorem mask_upper {t : ℝ} (h : Scaled X Y t) : h.mask.entropy ≤ ∑ i, binEntropy (h.masked i) := by
  have hh := h.mask.info_le_bits id
  rw [h.mask.info_injective id Function.injective_id] at hh
  refine hh.trans_eq ?_
  apply sum_congr rfl
  intro i _
  change binEntropy _ = binEntropy (h.mask.mean (fun c ↦ hit i (id c)))
  rw [Law.mean_hit,binEntropy_one_sub]

theorem aggregate (hx : Recovers X Y) (hy : Recovers Y X) :
    log (Fintype.card A) + log (Fintype.card B) ≤ ∑ i, h.bill i := by
  have hn := h.flip.mask_identity
  rw [h.mask_flip] at hn
  have he (i : I) : h.bill i =
      globalCost (h.diff i) (h.flip.diff i) (h.masked i) (X.marginal i) (Y.marginal i) +
      (h.slice i localCost + h.flip.slice i localCost) := by
    rw [bill,slice_add,h.slice_flip]
  simp_rw [he,globalCost]
  simp only [sum_add_distrib,← mul_sum]
  linarith only [hn,h.mask_identity,h.packed hx,h.flip.packed hy,h.comparison,
    h.local_sum hy,h.flip.local_sum hx,h.mask_upper]

end Scaled

end TruthMines.Sandglass
