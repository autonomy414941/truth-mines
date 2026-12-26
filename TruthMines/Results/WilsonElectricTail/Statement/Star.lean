module

public import TruthMines.Results.WilsonElectricTail.Statement.Group

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

/-- Coordinates on the six crossing links adjacent to the measured link,
after parallel transport into the same two boundary frames. -/
abbrev Space := Fin 4 → G

abbrev Ends := G × G

/-- Four spatial neighbors, two copies of the link under test, two time neighbors. -/
abbrev Star := Space × Ends × Ends

abbrev ds : Measure Space := Measure.pi fun _ => dg

abbrev de := dg.prod dg

abbrev du : Measure Star := ds.prod (de.prod de)

/-- A two-step detour has one half-path on each side of the reflection. -/
structure Frame (X : Type) where
  side : Fin 4 → Fin 5 → X → G
  past : Fin 5 → X → G
  future : Fin 5 → X → G

def detours {X : Type} (F : Fin 5 → X → G) (l r : X) : Fin 5 → G :=
  fun j => F j l * (F j r)⁻¹

def fan {k : ℕ} (b : ℝ) (s : Fin k → G) (x : G) : ℝ :=
  ∏ i, W b (x * (s i)⁻¹)

def sides {X : Type} (b : ℝ) (F : Frame X) (l r : X) (s : Space) : ℝ :=
  ∏ i, fan b (detours (F.side i) l r) (s i)

def outer {X : Type} (b : ℝ) (F : Frame X) (l r : X) (s : Space) (t : Ends) : ℝ :=
  sides b F l r s * (fan b (detours F.past l r) t.1 * fan b (detours F.future l r) t.2)

/-- Ordinary 36 plaquettes. The unused second copy integrates to one. -/
def ordinary {X : Type} (b : ℝ) (F : Frame X) (l r : X) (u : Star) : ℝ :=
  outer b F l r u.1 u.2.2 * fan b u.1 u.2.1.1 *
    (W b (u.2.1.1 * u.2.2.1⁻¹) * W b (u.2.1.1 * u.2.2.2⁻¹))

/-- Insert the electric projector on a spatial bond between the two
half spatial actions of a time slice. The adjacent time plaquettes
see distinct copies. Every other bond is still integrated just once. -/
def inserted {X : Type} (b : ℝ) (n : ℕ) (F : Frame X) (l r : X) (u : Star) : ℝ :=
  outer b F l r u.1 u.2.2 *
    (((n : ℝ)+1) * χ n (u.2.1.1 * u.2.1.2⁻¹) *
      (fan (b/2) u.1 u.2.1.1 * fan (b/2) u.1 u.2.1.2)) *
    (W b (u.2.1.1 * u.2.2.1⁻¹) * W b (u.2.1.2 * u.2.2.2⁻¹))

/-- Integrate all variables of the star and of both halves. -/
def assemble {X : Type} [MeasurableSpace X] (μ : Measure X)
    (K : X → X → ℝ) (H : X → X → Star → ℝ) : ℝ :=
  ∫ p : X × X, K p.1 p.2 * (∫ u, H p.1 p.2 u ∂du) ∂μ.prod μ

end TruthMines.Results.WilsonElectricTail
