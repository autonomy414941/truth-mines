module

public import TruthMines.IntegerAdder.Gap

/-!
# The zero-error sum capacity of the integer adder

Both users send words on 0,…,m+1. The receiver gets their coordinatewise
integer sum. The two message indices can range independently over the full
product. Rates and capacities below are measured in bits per coordinate.
-/

@[expose] public section

noncomputable section

namespace TruthMines.IntegerAdder

open Finset Function Real
open scoped Classical

def rates (m : ℕ) : Set ℝ :=
  {R | ∃ n a b : ℕ, 0 < n ∧ 0 < a ∧ 0 < b ∧
    ∃ (X : Fin a → Fin n → Letter m) (Y : Fin b → Fin n → Letter m),
      Decodes X Y ∧ R = log ((a : ℝ) * b) / log 2 / n}

def capacity (m : ℕ) := sSup (rates m)

private theorem finite_bound {m : ℕ} {R : ℝ} (h : R ∈ rates m) : R ≤ bound m / log 2 := by
  obtain ⟨n,a,b,hn,ha,hb,X,Y,hd,rfl⟩ := h
  let : Nonempty (Fin a) := ⟨⟨0,ha⟩⟩
  let : Nonempty (Fin b) := ⟨⟨0,hb⟩⟩
  have hh := log_bound hd
  rw [Fintype.card_prod,Nat.cast_mul,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at hh
  rw [div_le_iff₀ (by positivity : 0 < (n : ℝ)),div_mul_eq_mul_div,
    div_le_div_iff_of_pos_right (log_pos (by norm_num : (1:ℝ) < 2)),mul_comm (bound m)]
  exact hh

/-- Rate from a one-coordinate code using the two endpoints for one
sender and 0 through m for the other. -/
private theorem achievable (m : ℕ) : log (2 * ((m:ℝ) + 1)) / log 2 ∈ rates m := by
  let X : Fin 2 → Fin 1 → Letter m := fun a _ ↦ ⟨if a.val = 0 then 0 else m+1, by split <;> omega⟩
  let Y : Fin (m+1) → Fin 1 → Letter m := fun b _ ↦ ⟨b.val, by omega⟩
  refine ⟨1,2,m+1,by decide,by decide,by omega,X,Y,?_,by simp⟩
  intro a b a' b' he
  specialize he 0
  simp only [X,Y] at he
  split_ifs at he <;> omega

theorem capacity_bound (m : ℕ) : capacity m ≤ bound m / log 2 :=
  csSup_le ⟨_,achievable m⟩ (fun _ ↦ finite_bound)

/-- For every q=m+2 the zero-error sum capacity is separated from
log₂(2(q−2+√2)) by at least 0.00221/(q−2+√2). -/
theorem capacity_gap (m : ℕ) :
    log (2 * ((m:ℝ) + 1)) / log 2 ≤ capacity m ∧
    capacity m ≤ log (2 * ((m:ℝ) + √2)) / log 2 - 0.00221 / ((m:ℝ) + √2) :=
  ⟨le_csSup ⟨_,fun _ ↦ finite_bound⟩ (achievable m), (capacity_bound m).trans (gap m)⟩

theorem ternary : capacity 1 ≤ 2.27024 := (capacity_bound 1).trans ternary_eval

end TruthMines.IntegerAdder
