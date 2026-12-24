module

public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.BoundarySchwarz

/-! # Tomboulis–Yaffe (A1.6): a contractible half-period rectangle and two winding traces -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge

open CenterFlux SU2WilsonBessel
variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

/-- Normalized fundamental rectangle on the ordinary (untwisted) Wilson torus. -/
noncomputable def rectangleMean (β : ℝ) (x : Site4D L) (μ ν : Fin 4) (I J : ℕ) : ℝ :=
  wilsonExpectation 2 L β (fun U => halfTrace (rectangleHolonomy U x μ ν I J))

/-- Product of once-winding fundamental traces at two specified sites. -/
noncomputable def windingPair (β : ℝ) (μ : Fin 4) (x y : Site4D L) : ℝ :=
  wilsonExpectation 2 L β (fun U => windingTrace μ x U * windingTrace μ y U)

private theorem scaledTrace (a : SUN 2) : a.1.trace = (2:ℂ) * (halfTrace a : ℂ) := by
  rw [su2_trace_eq_ofReal_re a]
  unfold halfTrace
  push_cast
  ring

/-- At half temporal extent the square of the genuine normalized rectangular
Wilson expectation is at most four times the product-line expectation. No
separation restriction on the transverse side, even when the path wraps. -/
theorem wilsonRectangle_half_staticCharge {H : ℕ} (he : L 0 = 2*H) (β : ℝ)
    (x : Site4D L) (hx : x 0 = 0) {d : Fin 4} (hd : d ≠ 0) (J : ℕ) :
    rectangleMean β x 0 d H J ^ 2 ≤ 4 * windingPair β 0 x (shiftSiteN x d J) := by
  let y := shiftSiteN x d J
  let z := shiftSiteN x 0 H
  have hy : y 0 = 0 := by simp [y, shiftSiteN_coord, hd.symm, hx]
  have hz : (z 0).val = H := halfLine_end he x hx
  let A := fun U : GaugeConfig 2 L => straightHolonomy U 0 H x
  let B := fun U : GaugeConfig 2 L => straightHolonomy U 0 H y
  let C := fun U : GaugeConfig 2 L => straightHolonomy U d J z
  let D := fun U : GaugeConfig 2 L => straightHolonomy U d J x
  have h := boundarySchwarz he β A B C D
    (continuous_straightHolonomy ..) (continuous_straightHolonomy ..)
    (continuous_straightHolonomy ..) (continuous_straightHolonomy ..)
    (fun U V e => ⟨halfLine_local he x hx U V e, halfLine_local he y hy U V e,
      boundary_space_local hd J z hz.le U V e,
      boundary_space_local hd J x (by simp [hx]) U V e⟩)
    (fun U => ⟨boundary_space he U hd J z (Or.inr hz), boundary_space he U hd J x (Or.inl (by simp [hx]))⟩)
  have mix (U : GaugeConfig 2 L) : (A U * C U * (B U)⁻¹ * (D U)⁻¹).1.trace =
      (2:ℂ) * (halfTrace (rectangleHolonomy U x 0 d H J) : ℂ) :=
    scaledTrace _
  have closed (U : GaugeConfig 2 L) :
      (A U * (A (siteReflectConfig U))⁻¹).1.trace * (B (siteReflectConfig U) * (B U)⁻¹).1.trace =
      (4:ℂ) * ((windingTrace 0 x U * windingTrace 0 y U : ℝ) : ℂ) := by
    have hB : B (siteReflectConfig U) * (B U)⁻¹ = (straightHolonomy U 0 (L 0) y)⁻¹ := by
      rw [← halfLine_winds he y hy, mul_inv_rev, inv_inv]
    rw [show A U * (A (siteReflectConfig U))⁻¹ = _ from halfLine_winds he x hx U, hB,
      scaledTrace, scaledTrace]
    unfold windingTrace halfTrace
    rw [re_trace_sun_inv]
    push_cast
    ring
  simp only [mix, closed, wilsonExpectationC_const_mul, wilsonExpectationC_ofReal_eq] at h
  change ‖(2:ℂ) * (rectangleMean β x 0 d H J : ℂ)‖^2 ≤
    4 * ((4:ℂ) * (windingPair β 0 x y : ℂ)).re at h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs] at h
  norm_num at h
  nlinarith only [h]

end TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge
