/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicCutoffAbsorptionAlgebra

/-!
# Coupled compact-cutoff absorption

The curvature-only overlap mass controls the inhomogeneous
helical term by the cubic slope mass. The full overlap energy
is controlled by the curvature and transported test energies
with one inverse slope. A single fixed slope floor absorbs
both estimates, leaving only the genuine radial boundary error.
-/
@[expose] public noncomputable section
set_option autoImplicit false

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem subsonic_full_cutoff_absorb (C:ℝ) (hC:1≤C):
    ∃ L≥1,∃ B≥0,∀ X P Q R:ℝ,0≤X→0≤P→0≤Q→0≤R→
      P≤C*(X+R)+C*P/L^2→
      Q≤C*(X+R)→
      X≤C*((P+Q)/L+R)→X≤B*R:=by
  let L:=8*C^2+2*C+1
  have hC0:0≤C:=by linarith
  have hL:1≤L:=by unfold L;nlinarith only [sq_nonneg C,hC]
  have hL0:0<L:=by linarith
  have hLC:2*C≤L:=by unfold L;nlinarith only [sq_nonneg C]
  have hLC2:6*C^2≤L:=by unfold L;nlinarith only [sq_nonneg C,hC]
  have hCL:C/L^2≤1/2:=by
    apply (div_le_iff₀ (sq_pos_of_pos hL0)).2
    nlinarith only [hL,hLC,mul_nonneg hL0.le (sub_nonneg.mpr hL)]
  have hCL2:3*C^2/L≤1/2:=(div_le_iff₀ hL0).2 (by linarith only [hLC2])
  refine ⟨L,hL,2*C+1,by linarith,?_⟩
  intro X P Q R hX hP hQ hR hp hq hx
  have hp':P≤2*C*(X+R):=by
    have h:=mul_le_mul_of_nonneg_right hCL hP
    have he:C*P/L^2=(C/L^2)*P:=by ring
    rw [he] at hp
    linarith only [hp,h]
  have hpq:P+Q≤3*C*(X+R):=by linarith only [hp',hq]
  have hx':X≤(3*C^2/L)*(X+R)+C*R:=by
    refine hx.trans ?_
    calc
      _≤C*((3*C*(X+R))/L+R):=
        mul_le_mul_of_nonneg_left (add_le_add_left (div_le_div_of_nonneg_right hpq hL0.le) R) hC0
      _=_:=by ring
  have h:=mul_le_mul_of_nonneg_right hCL2 (add_nonneg hX hR)
  linarith only [hx',h]

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
