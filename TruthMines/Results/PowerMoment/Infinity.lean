module

public import TruthMines.Results.PowerMoment.Normalize

/-! # Tangent relations pay for large archimedean coordinates -/

@[expose] public section

open Real Finset TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge NumberField
  TruthMines.Core.NumberTheory.Vojta.Geometry.ArithmeticJacobian
open TruthMines.Core.NumberTheory.AdelicPlaceCharges (contribution contribution_fin contribution_inf contribution_mean
  ord ord_dvd ord_nat int_le step_le_ord)
open scoped Classical
noncomputable section
namespace PowerMoment

variable {ℓ K j m d : ℕ} {β : Type} {P : Packet ℓ K j β m}

lemma inf_ord (v : InfinitePlace ℚ) (y : ℕ) :
    ord (.inf v) y = -log y := by
  rw [ord,TruthMines.Core.NumberTheory.AdelicPlaceCharges.at_infinity,Rat.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)]

lemma inf_log (v : InfinitePlace ℚ) (y : ℤ) :
    log ((Place.inf v).abv y) = log y.natAbs := by
  rw [TruthMines.Core.NumberTheory.AdelicPlaceCharges.at_infinity,Rat.cast_intCast,← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]

lemma Cluster.log_nonneg (c : Cluster ℓ K j) : 0 ≤ log c.X :=
  Real.log_nonneg (by exact_mod_cast (show 1 ≤ c.X from le_trans (by decide) c.pos))

lemma Cluster.log_bound (c : Cluster ℓ K j) {y : ℕ} (hy : 0 < y ∧ y ≤ c.X^K) :
    log y ≤ K*log c.X := by
  have hp := hy.1
  rw [← log_pow,← Nat.cast_pow]
  exact log_le_log (by positivity) (by exact_mod_cast hy.2)

namespace Normal

lemma large_block (n : Normal P d) (hj : j ≤ K) (i : Fin m) :
    ∃ k, -(↑(K-j) * log P.group.X) ≤
      (∑ t : Fin d, -log (P.x i (pick k t))) + log (n.z i k).natAbs := by
  obtain ⟨k,he⟩ := n.large i
  refine ⟨k,?_⟩
  have hx : 0 < P.group.X := lt_of_lt_of_le (by decide) P.group.pos
  rcases he with ⟨rfl,hk⟩|⟨rfl,hk⟩
  · have hl : j*log P.group.X ≤ log (n.z i k).natAbs := by
      rw [← log_pow,← Nat.cast_pow]
      exact log_le_log (by positivity) (by exact_mod_cast hk)
    rw [Fin.sum_univ_one,Nat.cast_sub hj]
    change _ ≤ -log (P.x i k) + _
    linarith only [hl,P.group.log_bound ((P.rep i).box k)]
  · have hh (t) : 2*log (P.x i t) ≤ log (n.z i k).natAbs := by
      have := ((P.rep i).box t).1
      have hu := log_le_log (show (0:ℝ) < (↑(P.x i t):ℝ)^2 by positivity)
        (show (↑(P.x i t):ℝ)^2 ≤ (n.z i k).natAbs by exact_mod_cast hk t)
      simpa only [log_pow,Nat.cast_ofNat] using hu
    rw [Fin.sum_univ_two]
    have hn := mul_nonneg (Nat.cast_nonneg (α := ℝ) (K-j)) P.group.log_nonneg
    linarith only [hn,hh (pick k (0:Fin 2)),hh (pick k (1:Fin 2))]

variable [Fintype β]

def loss (P : Packet ℓ K j β m) :=
  Fintype.card β * (K * log P.group.X) + m * ((K-j:ℕ) * log P.group.X)

lemma infinity (n : Normal P d) (hj : j ≤ K) (v : InfinitePlace ℚ) :
    ∃ k : Fin m → J, -loss P ≤
      (∑ t, ord (.inf v) (P.fn d (false,k) t)) + ∑ i, log ((Place.inf v).abv (n.z i (k i))) := by
  choose k hk using n.large_block hj
  refine ⟨k,?_⟩
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type,add_assoc,← sum_add_distrib,loss,neg_add]
  apply add_le_add
  · rw [show -(Fintype.card β * (K * log P.group.X)) =
        ∑ _ : β, -(K * log P.group.X) by simp]
    apply sum_le_sum
    intro t _
    change _ ≤ ord (.inf v) (P.b t)
    rw [inf_ord]
    exact neg_le_neg (P.group.log_bound (P.base t))
  rw [show -((m:ℝ) * ((K-j:ℕ) * log P.group.X)) =
      ∑ _ : Fin m, -((K-j:ℕ) * log P.group.X) by simp]
  refine sum_le_sum fun i _ => ?_
  change _ ≤ (∑ t : Fin d, ord (.inf v) (P.x i (pick (k i) t))) + _
  simp only [inf_ord,inf_log]
  exact hk i

end Normal

end PowerMoment
