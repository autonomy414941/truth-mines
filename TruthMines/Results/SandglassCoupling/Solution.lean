module

public import TruthMines.Results.SandglassCoupling.Statement
import TruthMines.Results.SandglassCoupling.Certificate
import TruthMines.Results.SandglassCoupling.Linear
import TruthMines.Results.Sandglass.Bound

/-!
# A bound below 2.2ⁿ for recovering pairs

The antithetic second draw improves the exponent for the original
sandglass problem, with no restriction on the two set families.
-/

noncomputable section

namespace TruthMines.Results.SandglassCoupling

open Finset Filter Real TruthMines.Sandglass
open TruthMines.Core.InformationTheory
open scoped Classical

open Scaled

section Helpers

variable {I A B : Type} [Fintype I] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
variable {X : Side I A} {Y : Side I B} (h : Scaled X Y)

private theorem bill_bound (i : I) : Antithetic.bill h i ≤ log 2.199 := by
  have hg := Antithetic.global_linear (h.diff_nonneg i) (h.diff_le i)
    (h.flip.diff_nonneg i) (h.flip.diff_le i) (h.masked_nonneg i) (h.masked_le i)
    (Law.absent_nonneg ..) (Law.absent_nonneg ..) (h.imbalance i) (h.marginal_sum i)
  have hl := h.slice_le (f := fun a b ↦ Antithetic.localCost a b + Antithetic.localCost b a +
      0.088122*((1-a)*b + (1-b)*a) + 0.657284*(odds*a*b))
    (g := fun a b ↦ 0.089383 * (1+odds*a*b)) i Antithetic.local_bound
  rw [slice_add,slice_add,slice_mul,slice_mul,slice_mul,slice_add,slice_add,
    ← h.masked_eq,h.slice_norm] at hl
  rw [Antithetic.bill,diff,diff,h.slice_flip,slice_add,Side.marginal,Side.marginal]
  rw [diff,diff,h.slice_flip] at hg
  linarith only [hg,hl,Antithetic.growth_lower]

include h in
private theorem log_bound (hx : Recovers X Y) (hy : Recovers Y X) :
    log (Fintype.card A) + log (Fintype.card B) ≤ Fintype.card I * log 2.199 := by
  exact (Antithetic.aggregate h hx hy).trans ((sum_le_sum (s := univ) (fun i _ ↦ bill_bound h i)).trans_eq
    (by rw [sum_const,card_univ,nsmul_eq_mul]))

end Helpers

/-- Every pair of recovering families on an n-set has product at most (2199/1000)ⁿ. -/
public theorem recovering_pair_bound : Claim.recovering_pair_bound := by
  intro I _ 𝒜 ℬ hr
  exact hr.of_scaled (by norm_num) (fun hs ↦ log_bound hs)

public theorem recovering_pair_bound_nat : Claim.recovering_pair_bound_nat := by
  intro n S T hr
  have hh := recovering_pair_bound hr
  rw [Fintype.card_fin,show (2.199 : ℝ) = 2199 / 1000 by norm_num,div_pow,
    le_div_iff₀ (by positivity)] at hh
  exact_mod_cast hh

end TruthMines.Results.SandglassCoupling
