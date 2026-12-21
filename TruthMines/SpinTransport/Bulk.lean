import TruthMines.SpinTransport.Comparison

/-!
# Infinite-chain two-point function

Use two nonnegative coordinates instead of a signed displacement. Translating
both leaves the limit unchanged. The defining volumes have length `3N`, with
observation sites `N+i` and `N+j`.
-/

open Filter Topology
noncomputable section
namespace TruthMines.SpinTransport
open Axis

def bulk (t : ℝ) (i j : ℕ) :=
  limUnder atTop (fun N : ℕ => corr (3*N) z t (N+i) (N+j))

variable {t : ℝ}

theorem bulk_limit (ht : 0 ≤ t) (i j : ℕ) :
    Tendsto (fun N : ℕ => corr (3*N) z t (N+i) (N+j)) atTop (𝓝 (bulk t i j)) := by
  apply CauchySeq.tendsto_limUnder
  rw [Metric.cauchySeq_iff]
  intro ε he
  obtain ⟨R,hR⟩ := barrier_small t he
  refine ⟨R+i+j+1, fun a ha b hb => ?_⟩
  rw [Real.dist_eq]
  exact (corr_compare (m := i+j+1) (R := R) (by omega) (by omega) (by omega)
    (by omega) z (by omega) (by omega) ht).trans_lt hR

theorem bulk_translate (ht : 0 ≤ t) (p i j : ℕ) :
    bulk t (p+i) (p+j) = bulk t i j := by
  refine tendsto_nhds_unique (bulk_limit ht _ _)
    (tendsto_of_sub_tendsto_zero _ (bulk_limit ht i j) ?_)
  rw [Metric.tendsto_nhds]
  intro ε he
  obtain ⟨R,hR⟩ := barrier_small t he
  filter_upwards [eventually_ge_atTop (R+p+i+j+1)] with a ha
  simp only [Pi.sub_apply, Real.dist_eq, sub_zero, ← Nat.add_assoc]
  exact (corr_compare (m := i+j+1) (R := R) (by omega) (by omega) (by omega)
    (by omega) z (by omega) (by omega) ht).trans_lt hR

end TruthMines.SpinTransport
