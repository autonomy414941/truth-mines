import SixVsSeven.Main

/-!
# Multiplicative complexity of maps over `𝔽₂`

The circuit model is the one of `SixVsSeven`: XOR gates and constants are free, and the size of a
circuit is its number of fan-in-two AND gates. A circuit is quadratic when no AND gate reads
another AND gate.
-/

namespace TruthMines.MultiplicativeComplexity

open SixVsSeven

variable {I O : Type} [Fintype I]

/-- The circuit `C` computes the map `f`. -/
def Computes (C : Circuit I O) (f : (I → F) → O → F) : Prop :=
  ∀ x o, C.outVal x o = f x o

/-- Some XOR–AND circuit with at most `t` AND gates computes `f`. -/
def MCLe (f : (I → F) → O → F) (t : ℕ) : Prop :=
  ∃ C : Circuit I O, C.size ≤ t ∧ Computes C f

/-- Some quadratic circuit with at most `t` AND gates computes `f`. -/
def QMCLe (f : (I → F) → O → F) (t : ℕ) : Prop :=
  ∃ C : Circuit I O, C.IsQuadratic ∧ C.size ≤ t ∧ Computes C f

/-- A quadratic circuit computes `f`, and AND gates that read other AND gates save at least one
gate. -/
def Separates (f : (I → F) → O → F) : Prop :=
  (∃ t, QMCLe f t) ∧ ∃ t, MCLe f t ∧ ¬ QMCLe f t

/-- Obuchi's map on six inputs with five outputs separates the two measures: six gates against
seven. -/
theorem separates_Qmap : Separates Qmap := by
  obtain ⟨hmc, -, hq, hqlow⟩ := six_vs_seven
  refine ⟨⟨7, ?_⟩, 6, ?_, ?_⟩
  · obtain ⟨C, hC, hs, hcomp⟩ := hq
    exact ⟨C, hC, hs.le, hcomp⟩
  · obtain ⟨C, hs, hcomp⟩ := hmc
    exact ⟨C, hs.le, hcomp⟩
  · rintro ⟨C, hC, hs, hcomp⟩
    have := hqlow C hC hcomp
    omega

end TruthMines.MultiplicativeComplexity
