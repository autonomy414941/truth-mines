module

public import TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge.AllLengths
public import TruthMines.Core.MeasureTheory.GaugeTheory.CenterFlux.StaticQuark

/-! # Electric-sector criterion for actual contractible rectangles from two static charges -/

@[expose] public section
set_option autoImplicit false

namespace TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge

open CenterFlux SU2WilsonBessel
variable {L : Fin 4 → ℕ} [∀ μ, NeZero (L μ)]

omit [∀ μ, NeZero (L μ)] in
private theorem perm_winding (σ : Equiv.Perm (Fin 4)) (U : GaugeConfig 2 (spacetimePermDim σ L))
    (μ : Fin 4) (x : Site4D L) :
    windingTrace μ x (pullSpacetimePerm 2 σ L U) =
    windingTrace (σ μ) (spacetimePermSiteEquiv σ L x) U := by
  simp only [windingTrace, straightHolonomy_pullSpacetimePerm, spacetimePermDim, Equiv.symm_apply_apply]

private theorem rectangle_perm (σ : Equiv.Perm (Fin 4)) (β : ℝ) (x : Site4D L)
    (μ ν : Fin 4) (I J : ℕ) :
    rectangleMean (L := spacetimePermDim σ L) β (spacetimePermSiteEquiv σ L x) (σ μ) (σ ν) I J =
      rectangleMean β x μ ν I J := by
  unfold rectangleMean
  rw [← wilsonExpectation_pullSpacetimePerm 2 σ L β]
  simp only [rectangleHolonomy_pullSpacetimePerm]

private theorem pair_perm (σ : Equiv.Perm (Fin 4)) (β : ℝ) (μ : Fin 4) (x y : Site4D L) :
    windingPair β (σ μ) (spacetimePermSiteEquiv σ L x) (spacetimePermSiteEquiv σ L y) =
      windingPair β μ x y := by
  unfold windingPair
  rw [← wilsonExpectation_pullSpacetimePerm 2 σ L β]
  simp only [perm_winding]

/-- Choose any winding direction for the time side and any distinct space direction,
without requiring equal periods or power-of-two side ratios. -/
theorem wilsonRectangle_staticCharge_axes {μ ν : Fin 4} (hd : ν ≠ μ)
    {H : ℕ} (he : L μ = 2*H) {β : ℝ} (hβ : 0 ≤ β) (I J : ℕ) (hI : I ≤ H) :
    |rectangleMean β (0 : Site4D L) μ ν I J|^(2*H) ≤
      (4 * windingPair β μ (0 : Site4D L) (shiftSiteN 0 ν J))^I := by
  let σ : Equiv.Perm (Fin 4) := Equiv.swap μ 0
  have hμ : σ μ = 0 := Equiv.swap_apply_left μ 0
  have hν : σ ν ≠ 0 := by rw [← hμ]; exact fun h => hd (σ.injective h)
  have ht : spacetimePermDim σ L 0 = 2*H := by simpa [σ,spacetimePermDim] using he
  let z := spacetimePermSiteEquiv σ L (0 : Site4D L)
  have hz : z 0 = 0 := by rfl
  have h := wilsonRectangle_staticCharge (L := spacetimePermDim σ L) ht hβ z hz hν I J hI
  rw [← hμ, ← shiftSiteN_spacetimePerm] at h
  simpa only [z, rectangle_perm, pair_perm] using h

/-- Combining (A1.7) and (A1.9): a single contractible fundamental rectangle
is controlled by the physical electric sector on the same torus. The extent-dependent
prefactor is explicit and is not the constant two in the direct SU(2) loop–flux inequality. -/
theorem wilsonRectangle_electricFlux {d : Fin 4} (hd : d ≠ 0) {H M : ℕ}
    (ht : L d = 2*H) (hs : L 0 = 2*M) {β : ℝ} (hβ : 0 ≤ β)
    (x : Site4D L) (I J : ℕ) (hI : I ≤ H) (hJ : J ≤ M) :
    |rectangleMean β x d 0 I J|^((2*H)*(2*M)) ≤
      (4:ℝ)^(I*(2*M)) * (4*electricFlux (L := L) β d 0)^(I*J) := by
  have hb : rectangleMean β x d 0 I J = rectangleMean β (0 : Site4D L) d 0 I J :=
    wilsonExpectation_rectangle_base (N := 2) β (φ := fun t => t/2) (continuous_id.div_const 2) x 0 d 0 I J
  rw [hb]
  have hpair : windingPair β d (0 : Site4D L) (shiftSiteN 0 0 J) =
      correlation β d (0 : Site4D L) (J : ZMod (L 0)) := by
    have zz : slice (0 : Site4D L) 0 = 0 := by funext k; by_cases hk : k = 0 <;> simp [slice,hk]
    have zj : slice (0 : Site4D L) (J : ZMod (L 0)) = shiftSiteN 0 0 J := by
      funext k; by_cases hk : k = 0
      · subst k; simp [slice,shiftSiteN_coord]
      · simp [slice,shiftSiteN_coord,hk]
    simp only [windingPair, correlation, zz, zj]
  have h := wilsonRectangle_staticCharge_axes hd.symm ht hβ I J hI
  rw [hpair] at h
  let G := correlation β d (0 : Site4D L) (J : ZMod (L 0))
  let F := 4*electricFlux (L := L) β d 0
  have hg : |G|^(2*M) ≤ F^J := tomboulisYaffe_static_quark hs hβ d hd 0 J hJ
  have hab : |rectangleMean β (0 : Site4D L) d 0 I J|^(2*H) ≤ (4*|G|)^I := by
    have h' := h.trans (le_abs_self _)
    simpa only [G, abs_pow, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 4)] using h'
  rw [pow_mul]
  calc
    _ ≤ ((4*|G|)^I)^(2*M) := pow_le_pow_left₀ (by positivity) hab _
    _ = 4^(I*(2*M)) * (|G|^(2*M))^I := by rw [← pow_mul, mul_pow, ← pow_mul, Nat.mul_comm (2*M)]
    _ ≤ 4^(I*(2*M)) * (F^J)^I := by gcongr
    _ = _ := by rw [← pow_mul, Nat.mul_comm J]

end TruthMines.Core.MeasureTheory.GaugeTheory.StaticCharge
