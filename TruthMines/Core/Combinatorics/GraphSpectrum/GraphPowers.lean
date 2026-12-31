module

public import TruthMines.Core.Combinatorics.GraphSpectrum.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Ring.Pow

/-!
# OR powers of distinguishability graphs

The finite powers and their zero/successor homomorphisms do not depend on
fractional palettes or finite-target spectral extensions.
-/

@[expose] public noncomputable section

namespace TruthMines.Core.Combinatorics.GraphSpectrum

variable {G : Graph}

def Graph.power (G : Graph) (n : ℕ) : Graph where
  V := Fin n → G.V
  D := {
    Adj := fun x y => ∃ i, G.D.Adj (x i) (y i)
    symm := ⟨by rintro _ _ ⟨i, h⟩; exact ⟨i, h.symm⟩⟩
    loopless := ⟨by rintro _ ⟨i, h⟩; exact h.ne rfl⟩ }

theorem Graph.Small.power (g : G.Small) (n : ℕ) : (G.power n).Small := by
  have : Finite G.V := g
  let : Fintype G.V := Fintype.ofFinite G.V
  exact inferInstanceAs (Finite (Fin n → G.V))

/-- The zeroth power is equivalent to the one-vertex graph. -/
theorem Graph.power_zero_maps_clique (G : Graph) : (G.power 0).Maps (.clique 1) := by
  refine ⟨fun _ => (0 : Fin 1), ?_⟩
  rintro _ _ ⟨i, _⟩
  exact Fin.elim0 i

theorem Graph.clique_maps_power_zero (G : Graph) : (Graph.clique 1).Maps (G.power 0) :=
  ⟨fun _ => Fin.elim0, fun x y e => (e.ne (Subsingleton.elim (α := Fin 1) x y)).elim⟩

/-- Splitting the first letter realizes the successor power as an OR product. -/
theorem Graph.power_succ_maps_prod (G : Graph) (n : ℕ) :
    (G.power (n+1)).Maps (G.prod (G.power n)) := by
  refine ⟨fun x => (x 0, fun i => x i.succ), ?_⟩
  rintro x y ⟨i, e⟩
  cases i using Fin.cases with
  | zero => exact Or.inl e
  | succ i => exact Or.inr ⟨i, e⟩

theorem Graph.prod_maps_power_succ (G : Graph) (n : ℕ) :
    (G.prod (G.power n)).Maps (G.power (n+1)) := by
  refine ⟨fun x => Fin.cons (α := fun _ : Fin (n+1) => G.V) x.1 x.2, ?_⟩
  rintro x y (e|⟨i,e⟩)
  · exact ⟨0,e⟩
  · exact ⟨i.succ,e⟩

theorem Spectral.le_power {f : Graph → ℝ} (hf : Spectral Graph.Small f)
    (g : G.Small) (n : ℕ) : f G ^ n ≤ f (G.power n) := by
  induction n with
  | zero =>
    simpa [hf.norm] using hf.mono (Graph.small_clique 1) (g.power 0) G.clique_maps_power_zero
  | succ n ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (hf.nonneg g)).trans
      ((hf.mul g (g.power n)).ge.trans (hf.mono (g.prod (g.power n)) (g.power (n+1))
        (G.prod_maps_power_succ n)))

end TruthMines.Core.Combinatorics.GraphSpectrum
