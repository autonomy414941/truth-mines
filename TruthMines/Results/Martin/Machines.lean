module

public import TruthMines.Results.Martin.Oracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
/-! # Preserving degree under a single column shift -/

@[expose] public noncomputable section

open scoped Classical ENNReal NNReal
open Set Filter Topology MeasureTheory
namespace TruthMines.Results.Martin

def dropBit (x : Stream) : Stream := fun k => x (k+1)
def dropCol (x : X) : X := fun i => dropBit (x i)

theorem read_succ (x : X) (n : ℕ) :
    read x (n+1) = col x 0 :: read (dropCol x) n := by
  simp only [read,List.range_succ_eq_map,List.map_cons,List.map_map]
  rfl

theorem drop_degree (x : X) : SameDegree (dropCol x) x := by
  constructor
  · refine ⟨⟨List.tail,Primrec.list_tail⟩,?_⟩
    constructor
    · rintro (_|n)
      · rfl
      · simp [read_succ]
    · apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop (b+1)] with n hn
      simp only [List.length_tail,read_length]
      omega
  · refine ⟨⟨fun w => col x 0 :: w,Primrec.list_cons.comp (Primrec.const _) Primrec.id⟩,?_⟩
    constructor
    · intro n
      simp [read_succ]
    · apply tendsto_atTop.2
      intro b
      filter_upwards [eventually_ge_atTop b] with n hn
      simp [hn.trans (Nat.le_succ n)]


end TruthMines.Results.Martin
