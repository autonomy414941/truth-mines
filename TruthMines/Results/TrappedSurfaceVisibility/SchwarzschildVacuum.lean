module

public import TruthMines.Results.TrappedSurfaceVisibility.SchwarzschildMetric

/-!
# Vacuum equation for the Cartesian Schwarzschild witness

Transport the adopted all-parameter Kerr–Schild vacuum calculation through
the continuous linear change of norm to the actual Euclidean model and
through the adopted native coordinate-realization theorem. No Ricci
vanishing condition is assumed.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set
open scoped Manifold ContDiff
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild

local notation "I" => 𝓘(ℝ,V₄)

private theorem productCoordinates_basis (i : Fin 4) :
    productCoordinates (TruthMines.BlackHoleUniqueness.basisVec4 i) =
      TruthMines.DegenerateErgoregionKillingExtension.basisVec4 i := by
  ext j
  simp [productCoordinates_apply, TruthMines.BlackHoleUniqueness.basisVec4,
    TruthMines.DegenerateErgoregionKillingExtension.basisVec4,
    PiLp.single_apply]

private theorem pderiv_transport (f : (Fin 4 → ℝ) → ℝ) (x : V₄) (i : Fin 4) :
    TruthMines.BlackHoleUniqueness.pderiv4 i (f ∘ productCoordinates) x =
      TruthMines.DegenerateErgoregionKillingExtension.pderiv4 i f (productCoordinates x) := by
  unfold TruthMines.BlackHoleUniqueness.pderiv4
    TruthMines.DegenerateErgoregionKillingExtension.pderiv4
  rw [productCoordinates.comp_right_fderiv, ContinuousLinearMap.comp_apply]
  change fderiv ℝ f (productCoordinates x)
    (productCoordinates (TruthMines.BlackHoleUniqueness.basisVec4 i)) = _
  rw [productCoordinates_basis]

private theorem christoffel_transport
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : V₄) (i j k : Fin 4) :
    TruthMines.BlackHoleUniqueness.christoffel4 (g ∘ productCoordinates) x i j k =
      TruthMines.DegenerateErgoregionKillingExtension.christoffel4 g (productCoordinates x) i j k := by
  unfold TruthMines.BlackHoleUniqueness.christoffel4
    TruthMines.DegenerateErgoregionKillingExtension.christoffel4
  simp only [Function.comp_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  rw [show (fun z : V₄ => g (productCoordinates z) k l) =
      (fun z => g z k l) ∘ productCoordinates from rfl,
    show (fun z : V₄ => g (productCoordinates z) j l) =
      (fun z => g z j l) ∘ productCoordinates from rfl,
    show (fun z : V₄ => g (productCoordinates z) j k) =
      (fun z => g z j k) ∘ productCoordinates from rfl]
  simp only [pderiv_transport]

private theorem riemann_transport
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : V₄) (i j k l : Fin 4) :
    TruthMines.BlackHoleUniqueness.riemann4 (g ∘ productCoordinates) x i j k l =
      TruthMines.DegenerateErgoregionKillingExtension.riemann4 g (productCoordinates x) i j k l := by
  unfold TruthMines.BlackHoleUniqueness.riemann4
    TruthMines.DegenerateErgoregionKillingExtension.riemann4
  have e (a b : Fin 4) :
      (fun z => TruthMines.BlackHoleUniqueness.christoffel4 (g ∘ productCoordinates) z i a b) =
      (fun z => TruthMines.DegenerateErgoregionKillingExtension.christoffel4 g z i a b) ∘
        productCoordinates := by
    funext z; exact christoffel_transport g z i a b
  rw [e l j, e k j, pderiv_transport, pderiv_transport]
  simp only [christoffel_transport]

private theorem ricci_transport
    (g : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ) (x : V₄) (i j : Fin 4) :
    TruthMines.BlackHoleUniqueness.ricci4 (g ∘ productCoordinates) x i j =
      TruthMines.DegenerateErgoregionKillingExtension.ricci4 g (productCoordinates x) i j := by
  unfold TruthMines.BlackHoleUniqueness.ricci4
    TruthMines.DegenerateErgoregionKillingExtension.ricci4
  simp only [riemann_transport]

private theorem signatureForVacuum :
    TruthMines.BlackHoleUniqueness.IsLorentzianMetric4 metricMatrix domain := by
  intro x hx
  obtain ⟨hs,hd,ht,hsp⟩ := metricMatrix_signature x hx
  exact ⟨hs,hd,ht,hsp⟩

theorem coordinateVacuum :
    TruthMines.BlackHoleUniqueness.SatisfiesEinsteinVacuum4 metricMatrix domain := by
  refine ⟨domain.isOpen,metricMatrix_smooth,signatureForVacuum,?_⟩
  intro x hx i j
  unfold metricMatrix
  rw [ricci_transport]
  exact TruthMines.DegenerateErgoregionKillingExtension.ricci4_kerrSchildKerrMetric4_eq_zero
    (1/2) 0 (legacy_domain hx) i j

private theorem formComparison (A : Matrix (Fin 4) (Fin 4) ℝ) :
    TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel.matrixPair4 A =
      TruthMines.Results.StationaryKillingPrehorizonExclusion.matrixBilinCLM4 A := by
  ext u v
  rw [TruthMines.BlackHoleUniqueness.ManifoldVacuum.matrixPair4_eq_bilinForm4,
    TruthMines.Results.StationaryKillingPrehorizonExclusion.matrixBilinCLM4_apply]
  rfl

private theorem metric_eq_of_forms (g h : LorentzianMetric I domain)
    (he : g.form = h.form) : g = h := by
  cases g with
  | mk G hG =>
    cases h with
    | mk H hH =>
      cases G
      cases H
      congr
      all_goals assumption

private theorem metricComparison :
    metric =
      TruthMines.BlackHoleUniqueness.ManifoldVacuum.lorentzianOfComponents domain
        metricMatrix metricMatrix_smooth signatureForVacuum := by
  let G := TruthMines.BlackHoleUniqueness.ManifoldVacuum.lorentzianOfComponents domain
    metricMatrix metricMatrix_smooth signatureForVacuum
  have h : metric.form = G.form := by
    funext x
    change TruthMines.Results.StationaryKillingPrehorizonExclusion.matrixBilinCLM4 (metricMatrix x.1) =
      TruthMines.BlackHoleUniqueness.ManifoldKilling.OpenModel.matrixPair4 (metricMatrix x.1)
    exact (formComparison _).symm
  exact metric_eq_of_forms metric G h

/-- The native Lorentzian metric used in the witness is genuinely vacuum. -/
theorem isVacuum : metric.IsVacuum := by
  rw [metricComparison]
  exact (TruthMines.BlackHoleUniqueness.ManifoldVacuum.coordinateVacuum_iff_intrinsicVacuum
    domain metricMatrix metricMatrix_smooth signatureForVacuum).mp coordinateVacuum

end TruthMines.Results.TrappedSurfaceVisibility.Schwarzschild
