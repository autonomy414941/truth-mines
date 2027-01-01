module

public import TruthMines.Results.PopulationTrace.Statement
public import TruthMines.Results.CircularTrace.Isolate
public import TruthMines.Results.SyncTrace.Mean
public import TruthMines.Results.AverageTrace.Counts

/-!
# The deletion channel applied to a fresh independent draw
-/

@[expose] public section

namespace TruthMines.Results.PopulationTrace

noncomputable section

open TruthMines.Core.InformationTheory.FiniteExperiment TruthMines.Core.InformationTheory.DeletionChannel.Trace TruthMines.Core.InformationTheory.DeletionChannel.Words Finset Real AverageTrace CircularTrace
open scoped ComplexConjugate

variable {p : Parameter} {i j k l m n N R M r s d t u a b : ℕ}
variable {c δ ε E H B L K A S X Y : ℝ} {z v q w α β γ : ℂ}
variable {x y : Bits} {f g : Signal}

instance : Inhabited (Population n) where
  default := {
    mass := fun x => if x = List.replicate n 0 then 1 else 0
    nonneg := fun _ => ite_nonneg zero_le_one le_rfl
    support := fun x h => ite_eq_right (by intro he; simp [he] at h)
    normalized := by simp }

lemma channel_mean (p : Parameter) (P : Population n) (F : Bits → ℝ) :
    (channel p P).E F = ∑ x ∈ words 2 n, P.mass x * (trace p x).E F := rfl

end

end TruthMines.Results.PopulationTrace
