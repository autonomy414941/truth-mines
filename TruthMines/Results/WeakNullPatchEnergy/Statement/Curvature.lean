module

public import TruthMines.Results.WeakNullPatchEnergy.Statement.Optical
public import Mathlib.Analysis.Real.Sqrt

/-!
# Spatially averaged curvature test

Luk–Sbierski, arXiv:2604.04877, (4.17), (4.39), and the
unperturbed Gram–Schmidt frame in the proof of Theorem 4.38, Section 8.3.
The auxiliary chart below has sup norm, so `disc r` is a closed coordinate
square. The order of the variables is v, angular coordinates, u.
-/

@[expose] public noncomputable section

open MeasureTheory Set

namespace TruthMines.Results.WeakNullPatchEnergy.Optical

/-- The coordinate formula for R(X,Y)Z, with constant extensions for
all three arguments in the displayed derivatives. -/
def curvature (g : Optical) (p X Y Z : Event) : Event :=
  fderiv ℝ g.Γ p X Y Z - fderiv ℝ g.Γ p Y X Z +
  g.Γ p X (g.Γ p Y Z) - g.Γ p Y (g.Γ p X Z)

def area (g : Optical) (p : Event) : ℝ :=
  Real.sqrt (g.γ p ex ex * g.γ p ey ey - (g.γ p ex ey) ^ 2)

/-- The two volume-weighted tidal components for the *unperturbed* frame.
Here e₄=L/a, E₁=ex/√γ₁₁ and E₂=(ey-γ₁₂/γ₁₁ ex)√γ₁₁/√det γ.
Expanding 2a√det γ times g(R(e₄,E₁)Eᵢ,e₄) uses g(Z,L)=-2a Zᵘ.
A simultaneous change in the Riemann sign convention has no effect on
the squared integral. -/
def tidal (g : Optical) (i : Fin 2) (p : Event) : ℝ :=
  let R₁ := (g.curvature p (g.L p) (ang ex) (ang ex)).2.2
  let R₂ := (g.curvature p (g.L p) (ang ex) (ang ey)).2.2
  if i = 0 then -4 * (g.area p / g.γ p ex ex * R₁)
  else -4 * (R₂ - g.γ p ex ey / g.γ p ex ex * R₁)

/-- Integrate on the spatial section and then in v up to q. -/
def averagedPrimitive (g : Optical) (i : Fin 2) (r q : ℝ) : ℝ :=
  ∫ v in Icc (-r) q, ∫ z in disc r ×ˢ seg r, g.tidal i (v, z)

/-- Finiteness of the squared complex spatially averaged curvature
primitive on all sufficiently small boxes. No absolute value is taken
before the spatial or the inner null integral. -/
def finiteAverages (g : Optical) : Prop :=
  ∃ d ∈ Ioc (0 : ℝ) 1, ∀ r ∈ Ioc (0 : ℝ) d,
    IntegrableOn (fun q => g.averagedPrimitive 0 r q ^ 2 +
      g.averagedPrimitive 1 r q ^ 2) (Ico (-r) 0)

end TruthMines.Results.WeakNullPatchEnergy.Optical
