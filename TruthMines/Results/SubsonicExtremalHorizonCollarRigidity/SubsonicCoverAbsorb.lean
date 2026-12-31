/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.SubsonicFinalAbsorb

/-!
# Absorption with the two actual overlap comparisons

The full coupled energy and the undifferentiated curvature have
separate comparisons. In particular the weighted helical error is
controlled by the cubic curvature mass, and not by an unweighted
estimate for the differentiated or transported fields.
-/
@[expose] public noncomputable section
set_option autoImplicit false

open Finset

namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

theorem subsonic_cover_absorb (C Lmin:ℝ) (hC:1≤C) (hLmin:1≤Lmin):
    ∃ L≥Lmin,∃ B≥0,∀ X Xχ U Uχ Z Zχ P Q R:ℝ,
      0≤X→0≤Xχ→0≤U→0≤Uχ→0≤Z→0≤Zχ→0≤P→0≤Q→0≤R→
      X≤C*Xχ→U≤C*Uχ→Z≤C*Zχ→
      P≤C*(X+R+Z)→Q≤C*(X+R)→
      Xχ≤C*(P/L+Q/L^2+U+R)→Uχ≤P/L^3→Zχ≤P/L^2→
      X≤B*R:=by
  let D:=4*C^3
  have hC0:0≤C:=by linarith
  have hD:1≤D:=by
    have h2:C≤C^2:=by nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hC)]
    have h3:C^2≤C^3:=by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC)]
    have h:=h2.trans h3
    unfold D;linarith
  obtain ⟨L₀,hL₀,B,hB,habs⟩:=subsonic_full_cutoff_absorb D hD
  let L:=max Lmin L₀
  have hL:1≤L:=hLmin.trans (le_max_left _ _)
  have hL0:0<L:=lt_of_lt_of_le zero_lt_one hL
  have hL00:0<L₀:=lt_of_lt_of_le zero_lt_one hL₀
  have hLL:L₀≤L:=le_max_right _ _
  have hCC:C≤D∧C^2≤D∧C^3≤D:=by
    have h2:C≤C^2:=by nlinarith [mul_nonneg hC0 (sub_nonneg.mpr hC)]
    have h3:C^2≤C^3:=by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC)]
    unfold D
    constructor
    · linarith
    constructor
    · linarith
    · linarith
  refine ⟨L,le_max_left _ _,B,hB,?_⟩
  intro X Xχ U Uχ Z Zχ P Q R hX hXχ hU hUχ hZ hZχ hP hQ hR hx hu hz hp hq hxχ huχ hzχ
  have hpdiv:P/L≤P/L₀:=div_le_div_of_nonneg_left hP hL00 hLL
  have hqdiv:Q/L^2≤Q/L₀:=div_le_div_of_nonneg_left hQ hL00
    (hLL.trans (by nlinarith only [mul_nonneg hL0.le (sub_nonneg.mpr hL)]))
  have hP2:P/L^2≤P/L₀^2:=div_le_div_of_nonneg_left hP (sq_pos_of_pos hL00)
    (pow_le_pow_left₀ hL00.le hLL 2)
  have hP3:P/L^3≤P/L₀:=div_le_div_of_nonneg_left hP hL00
    (hLL.trans (by
      have h2:L≤L^2:=by nlinarith [mul_nonneg hL0.le (sub_nonneg.mpr hL)]
      have h3:L^2≤L^3:=by nlinarith [mul_nonneg (sq_nonneg L) (sub_nonneg.mpr hL)]
      exact h2.trans h3))
  have hZ':Z≤C*(P/L^2):=hz.trans (mul_le_mul_of_nonneg_left hzχ hC0)
  have hU':U≤C*(P/L^3):=hu.trans (mul_le_mul_of_nonneg_left huχ hC0)
  have hp':P≤D*(X+R)+D*P/L₀^2:=by
    calc
      _≤C*(X+R+Z):=hp
      _≤C*(X+R+C*(P/L^2)):=mul_le_mul_of_nonneg_left (by linarith) hC0
      _=C*(X+R)+C^2*(P/L^2):=by ring
      _≤D*(X+R)+D*(P/L₀^2):=add_le_add
        (mul_le_mul_of_nonneg_right hCC.1 (add_nonneg hX hR))
        ((mul_le_mul_of_nonneg_right hCC.2.1 (div_nonneg hP (sq_nonneg L))).trans
          (mul_le_mul_of_nonneg_left hP2 (by linarith)))
      _=_:=by ring
  have hq':Q≤D*(X+R):=hq.trans (mul_le_mul_of_nonneg_right hCC.1 (add_nonneg hX hR))
  have hx':X≤D*((P+Q)/L₀+R):=by
    have haux:C^2≤D∧C^2+C^3≤D:=by
      refine ⟨hCC.2.1,?_⟩
      have h3:C^2≤C^3:=by nlinarith [mul_nonneg (sq_nonneg C) (sub_nonneg.mpr hC)]
      unfold D;linarith
    calc
      _≤C*Xχ:=hx
      _≤C*(C*(P/L+Q/L^2+U+R)):=mul_le_mul_of_nonneg_left hxχ hC0
      _≤C*(C*(P/L₀+Q/L₀+C*(P/L₀)+R)):=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (by linarith [hU'.trans (mul_le_mul_of_nonneg_left hP3 hC0)]) hC0) hC0
      _=(C^2+C^3)*(P/L₀)+C^2*(Q/L₀)+C^2*R:=by ring
      _≤D*(P/L₀)+D*(Q/L₀)+D*R:=add_le_add
        (add_le_add (mul_le_mul_of_nonneg_right haux.2 (div_nonneg hP hL00.le))
          (mul_le_mul_of_nonneg_right haux.1 (div_nonneg hQ hL00.le)))
        (mul_le_mul_of_nonneg_right haux.1 hR)
      _=_:=by ring
  exact habs X P Q R hX hP hQ hR hp' hq' hx'

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
