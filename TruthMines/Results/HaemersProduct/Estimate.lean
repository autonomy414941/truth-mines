module

public import TruthMines.Results.HaemersProduct.Disjoint
public import TruthMines.Results.MycielskiHaemers.Descent
public import TruthMines.Results.MycielskiHaemers.Series
import Mathlib.Tactic.FieldSimp

/-! Scale up the auxiliary representation and limit its demand so
that all m labels fit. This gives a finite inequality retaining the
better of the two dimension bounds. -/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.Results.HaemersProduct

open MycielskiHaemers Matrix

variable {V A B D N : Type} {K : Type*} [Field K] {G : SimpleGraph V} {m : ℕ}
  [Fintype B] [Fintype A] [DecidableEq A] [Fintype N]
  [DecidableEq D] [Fintype D]

def keep (R : Rep G K A B) {k : ℕ} (h : k ≤ Fintype.card A) : Rep G K (Fin k) B := by
  let e : Fin k ↪ A := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by rw [Fintype.card_fin]; exact h))
  exact {
    X := fun v => (R.X v).submatrix id e
    Y := fun v => (R.Y v).submatrix e id
    self := fun v => by
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, R.self, submatrix_one _ e.injective]
    edge := fun h => by
      rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, R.edge h]
      rfl }

private theorem ratio {t : ℝ} {a b d n : ℕ} (ha : 0 < a) (hb : 0 < b) (hd : 0 < d)
    (hm : 0 < m)
    (h : t ≤ (↑(b*m*n) : ℝ) / ↑(m * (min b (a*m) * d))) :
    t * min ((b : ℝ)/a) m ≤ ((b : ℝ)/a) * ((n : ℝ)/d) := by
  have he : min ((b : ℝ)/a) m = (↑(min b (a*m)) : ℝ) / a := by
    rw [Nat.cast_min, Nat.cast_mul, ← min_div_div_right (by positivity),
      mul_div_cancel_left₀ _ (by positivity)]
  have hp : 0 < min b (a*m) := lt_min hb (Nat.mul_pos ha hm)
  rw [he]
  refine (mul_le_mul_of_nonneg_right h (by positivity)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  field_simp

theorem finite_estimate [Fintype V] [Nonempty V] (hm : 0 < m)
    (R : Rep G K A B) (ha : 0 < Fintype.card A)
    (P : Rep (withClique G m) K D N) (hd : 0 < Fintype.card D) :
    bound G K * min ((Fintype.card B : ℝ) / Fintype.card A) m ≤
      ((Fintype.card B : ℝ) / Fintype.card A) * ((Fintype.card N : ℝ) / Fintype.card D) := by
  let b := Fintype.card B
  let k := min b (Fintype.card A * m)
  have hb : 0 < b := ha.trans_le R.card_le
  have hk : 0 < k := lt_min hb (Nat.mul_pos ha hm)
  let F := algebraMap K (AlgebraicClosure K)
  let T := keep (R.copies (Fin m)) (k := k) (by
    rw [Fintype.card_prod, Fintype.card_fin]; exact min_le_right _ _)
  have fit : m * Fintype.card (Fin k) ≤ Fintype.card (B × Fin m) := by
    rw [Fintype.card_fin, Fintype.card_prod, Fintype.card_fin, Nat.mul_comm]
    exact Nat.mul_le_mul_right _ (min_le_left _ _)
  obtain ⟨Q⟩ := combine (T.map F) (P.map F) fit
  have he := bound_le_closure Q (by
    simp only [Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_pos hm (Nat.mul_pos hk hd))
  simp only [Fintype.card_prod, Fintype.card_fin] at he
  exact ratio ha hb hd hm he

end TruthMines.Results.HaemersProduct
