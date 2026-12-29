module

public import TruthMines.Results.SandglassCoupling.Pairs
public import TruthMines.Results.Sandglass.Aggregate

/-!
# Combining the antithetic estimate with mask entropy

The new joint estimate uses both recovery conditions on each side.
Use weights 0.203 for difference entropy, 0.519 for the mask chain
rule and 0.278 for comparison to independent draws.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Sandglass.Antithetic

open Finset Filter Real
open TruthMines.Core.InformationTheory
open scoped Classical

def localCost (a b : ℝ) := combined a b - 0.519 * (a * phi (odds*b))

def globalCost (p q z u v : ℝ) :=
  0.203 * (binEntropy p + binEntropy q) + 1.316 * binEntropy z +
    0.278 * (z * log odds - log (1+odds) * (u*v))

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {X : Side I A} {Y : Side I B} (h : Scaled X Y)

def bill (i : I) :=
  globalCost (h.diff i) (h.flip.diff i) (h.masked i) (X.marginal i) (Y.marginal i) +
    h.slice i (fun a b ↦ localCost a b + localCost b a)

private theorem local_sum (hx : Recovers X Y) (hy : Recovers Y X) :
    0.594*h.flip.hidden + 0.203*(h.hidden-h.shown) - 0.519*h.noise ≤
      ∑ i, h.slice i localCost := by
  have he (i : I) : h.slice i localCost =
      h.slice i combined - 0.519*h.slice i (fun a b ↦ a * phi (odds*b)) := by
    rw [← h.slice_mul,← h.slice_sub]
    rfl
  simp_rw [he]
  rw [sum_sub_distrib,← mul_sum]
  exact sub_le_sub (conditioned hx hy h) (mul_le_mul_of_nonneg_left h.noise_bound (by norm_num))

theorem aggregate (hx : Recovers X Y) (hy : Recovers Y X) :
    log (Fintype.card A) + log (Fintype.card B) ≤ ∑ i, bill h i := by
  have hn := h.flip.mask_identity
  rw [h.mask_flip] at hn
  have he (i : I) : bill h i =
      globalCost (h.diff i) (h.flip.diff i) (h.masked i) (X.marginal i) (Y.marginal i) +
      (h.slice i localCost + h.flip.slice i localCost) := by
    rw [bill,Scaled.slice_add,h.slice_flip]
  simp_rw [he,globalCost]
  simp only [sum_add_distrib,← mul_sum]
  linarith only [hn,h.mask_identity,h.packed hx,h.flip.packed hy,h.comparison,
    local_sum h hx hy,local_sum h.flip hy hx,h.mask_upper]


end TruthMines.Sandglass.Antithetic
