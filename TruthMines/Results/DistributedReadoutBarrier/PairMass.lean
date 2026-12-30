module
public import TruthMines.Results.DistributedReadoutBarrier.PortMass
public import TruthMines.Results.DistributedReadoutBarrier.Statement.Scales
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sharp retention of a product of two independent open ports. -/

open scoped Matrix
open Finset
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev

namespace TruthMines.Results.DistributedReadoutBarrier
noncomputable section

variable {n b d c q : ℕ}

open Function (update)

variable {P Q : Port d} {i j : Fin b} {v : Vec b d c q}

variable {τ : ℝ}

public theorem retention_after (h : P.flatAfter Q i j v)
    (hc : (P.kept.card : ℝ) ≤ τ * (P.k+1 : ℝ)) (f : Labels b d) :
    (∑ t : Letter d, ∑ a : Letter d,
      massAt (P.retain i (Q.retain j v)) (update (update f j t) i a)) ≤
      τ * ∑ t : Letter d, ∑ a : Letter d,
        massAt (Q.retain j v) (update (update f j t) i a) := by
  let g (t : Letter d) (a : Fin (P.k+1)) :=
    P.cellMass i (update f j t) (Q.retain j v) a
  have he (A : Finset (Fin (P.k+1))) :
      (∑ t, ∑ a ∈ A, g t a) = (A.card : ℝ) * ∑ t, g t 0 := by
    rw [sum_comm, ← nsmul_eq_mul, ← sum_const]
    exact sum_congr rfl (fun a _ => h f a 0)
  simp_rw [← kept_cells, ← total_cells P i]
  rw [he, he, card_univ, Fintype.card_fin, Nat.cast_add, Nat.cast_one, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right hc
  apply sum_nonneg
  intro t _
  unfold g Port.cellMass
  apply sum_nonneg
  intro z _
  apply sum_nonneg
  intro a _
  split
  · exact sq_nonneg _
  · exact le_rfl

public theorem mass_single (hp : P.encoded i v)
    (hc : (P.kept.card : ℝ) ≤ τ * (P.k+1 : ℝ)) (hv : ∀ f, massAt v f = 1) (f : Labels b d) :
    ∑ a : Letter d, massAt (P.retain i v) (update f i a) ≤ τ * (d+1 : ℝ) := by
  simpa only [hv, sum_const, card_univ, Letter, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one, mul_one] using Port.retention hp f hc

public theorem mass_pair (hij : i ≠ j) (ht : 0 ≤ τ)
    (hc : (P.kept.card : ℝ) ≤ τ * (P.k+1 : ℝ)) (hq : Q.encoded j v)
    (hd : (Q.kept.card : ℝ) ≤ τ * (Q.k+1 : ℝ))
    (ha : P.flatAfter Q i j v) (hv : ∀ f, massAt v f = 1) :
    (∑ t : Letter d, ∑ a : Letter d,
      massAt (P.retain i (Q.retain j v)) (update (update 0 j t) i a)) ≤
        (τ * (d+1 : ℝ))^2 := by
  refine (retention_after ha hc 0).trans ?_
  rw [sum_comm]
  simp_rw [Function.update_comm hij.symm]
  calc
    _ ≤ τ * ∑ _a : Letter d, τ * (d+1 : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun _ _ => mass_single hq hd hv _) ht
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
      ring

public theorem fixed_slice (hij : i ≠ j) (hp : P.fixedAtZero i v) (Q : Port d)
    (a : Letter d) :
    massAt (P.retain i (Q.retain j v)) (update 0 j a) =
      massAt (Q.retain j v) (update 0 j a) := by
  have h : update (0 : Labels b d) j a i = 0 := by rw [Function.update_of_ne hij]; rfl
  unfold massAt
  exact sum_congr rfl fun z _ => by rw [Port.fixed_after hij hp Q _ h]

end
end TruthMines.Results.DistributedReadoutBarrier
