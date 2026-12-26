module

public import TruthMines.Results.BernoulliEndpoint.Tilt
public import TruthMines.Results.BernoulliEndpoint.Spanning
public import TruthMines.Results.FiniteSums.Orders

/-!
# Order-zero entropy of independent sums in an abelian group
-/

@[expose] public section

noncomputable section

namespace TruthMines.Results.BernoulliEndpoint

open Finset Real TruthMines.Results.FiniteSums
open scoped Classical

variable {G : Type} [AddCommGroup G]

/-- For independent summands of finite support with each positive atom at least
δ (0 < δ ≤ 1/2), the support entropy is at most 256/δ times the min-entropy.
The constant is uniform in the number of summands, their supports and the group. -/
theorem support_minEntropy_proof (ps : List (Law G)) {δ : ℝ} (hd : 0 < δ)
    (hu : δ ≤ 1/2) (hf : ∀ q ∈ ps, q.Floor δ) :
    log (Law.roll ps).s.card ≤ 256 / δ * (Law.roll ps).Hinf := by
  obtain ⟨K,ak,fk,e,hc,hi⟩ := finite_model ps
  let p := tilt (potential e ps)
  have he := (span_sum e p ps hd hf hc).bound (Law.roll ps).nonempty hi
  have ht : gap p + p.E (potential e ps) ≤ (Law.roll ps).Hinf :=
    tilt_atom e ps hc hi _ (Law.roll ps).maximum.choose_spec.1
  have hδ : 512 ≤ 256/δ := (le_div_iff₀ hd).mpr (by linarith)
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 256/δ)))
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right hδ (gap_nonneg p)) (by apply le_of_eq; ring)

end TruthMines.Results.BernoulliEndpoint
