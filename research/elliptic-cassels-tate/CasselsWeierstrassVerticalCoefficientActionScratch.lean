import CasselsWeierstrassVerticalPrimitiveBasisScratch

set_option autoImplicit false
set_option maxHeartbeats 60000
noncomputable section

namespace CasselsWeierstrassVerticalCoefficientActionScratch

open WeierstrassCurve Affine Polynomial
open CasselsWeierstrassGoodReductionRingScratch CasselsWeierstrassVerticalTranslationValuationScratch
open CasselsWeierstrassVerticalPrimitiveBasisScratch CasselsValuationNormalizationScratch
open CasselsWeierstrassGenericPointScratch
open scoped Polynomial.Bivariate WithZero

variable {R K k : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R]
variable [Field K] [Field k] [Algebra R K] [IsFractionRing R K]
variable (W : WeierstrassCurve.Affine R) (φ : R →+* k)
variable (π : R) (hπ : π ≠ 0) (hk : RingHom.ker φ = Ideal.span {π})
local notation "A" => W.CoordinateRing
local notation "Wg" => W.map (algebraMap R K)
local notation "Lg" => Affine.FunctionField Wg
private abbrev coefficientEmbedding (W : WeierstrassCurve.Affine R) :
    R →+* Affine.FunctionField (W.map (algebraMap R K)) :=
  (algebraMap K (Affine.FunctionField (W.map (algebraMap R K)))).comp (algebraMap R K)
local notation "j" => coefficientEmbedding (K := K) W
local notation "g" => genericCoordinate (K := K) W

private theorem map_polynomial_nonzero (τ : R →+* R)
    (hφ : ∀ x, φ (τ x) = 0 ↔ φ x = 0) (p : R[X]) (hp : p.map φ ≠ 0) :
    (p.map τ).map φ ≠ 0 := by
  intro h
  apply hp
  apply Polynomial.ext
  intro n
  have hn := congrArg (fun z : k[X] => z.coeff n) h
  simp only [Polynomial.coeff_map,Polynomial.coeff_zero] at hn ⊢
  exact (hφ (p.coeff n)).1 hn

variable (τ : R →+* R)
variable (σ : Affine.FunctionField (W.map (algebraMap R K)) →+*
  Affine.FunctionField (W.map (algebraMap R K)))
variable (hC : ∀ a : R, σ (coefficientEmbedding (K := K) W a) =
  coefficientEmbedding (K := K) W (τ a))
variable (hX : σ (genericX (W.map (algebraMap R K))) = genericX (W.map (algebraMap R K)))
variable (hY : σ (genericY (W.map (algebraMap R K))) = genericY (W.map (algebraMap R K)))

include hC hX in
private theorem sigma_coordinate_poly (P : R[X]) :
    σ (g (algebraMap R[X] A P)) = g (algebraMap R[X] A (P.map τ)) := by
  rw [genericCoordinate_poly,genericCoordinate_poly,Polynomial.hom_eval₂,
    Polynomial.eval₂_map,hX]
  have h : RingHom.comp σ (coefficientEmbedding (K := K) W) =
      RingHom.comp (coefficientEmbedding (K := K) W) τ := RingHom.ext hC
  change P.eval₂ (RingHom.comp σ j) (genericX Wg) = P.eval₂ (RingHom.comp j τ) (genericX Wg)
  rw [h]

include hC hX hY in
private theorem sigma_coordinate_from_basis (P Q : R[X]) :
    σ (g (P • 1 + Q • AdjoinRoot.root W.polynomial)) =
      g ((P.map τ) • 1 + (Q.map τ) • AdjoinRoot.root W.polynomial) := by
  simp only [Algebra.smul_def,map_add,map_mul,map_one,sigma_coordinate_poly W τ σ hC hX,
    genericCoordinate_Y,hY]

include hC hX hY in
private theorem sigma_primitive_coordinate_value_one
    (hφ : ∀ x, φ (τ x) = 0 ↔ φ x = 0) (z : A) (hz : specializeCoordinate W φ z ≠ 0) :
    genericVerticalValuation (K := K) W φ π hπ hk (σ (g z)) = 1 := by
  obtain ⟨P,Q,rfl⟩ := CoordinateRing.exists_smul_basis_eq z
  have hn := (specialize_basis_ne_zero W φ P Q).1 hz
  change genericVerticalValuation (K := K) W φ π hπ hk
    (σ (g (P • (1 : A) + Q • AdjoinRoot.root W.polynomial))) = 1
  rw [sigma_coordinate_from_basis W τ σ hC hX hY P Q]
  apply (genericVerticalValuation_coordinate_eq_one W φ π hπ hk _).2
  exact (specialize_basis_ne_zero W φ (P.map τ) (Q.map τ)).2
    (hn.imp (map_polynomial_nonzero φ τ hφ P) (map_polynomial_nonzero φ τ hφ Q))

include hC hX hY in
/-- A coefficient action fixing the two coordinates on the actual
generic curve and an integral uniformizer preserves the vertical
valuation, if its coefficient action preserves the residue kernel. -/
theorem genericVerticalValuation_coeff_action
    (hφ : ∀ x, φ (τ x) = 0 ↔ φ x = 0) (hτ : τ π = π) (z : Lgˣ) :
    genericVerticalValuation W φ π hπ hk (σ z.val) = genericVerticalValuation W φ π hπ hk z.val := by
  let v := genericVerticalValuation (K := K) W φ π hπ hk
  have hn : j π ≠ 0 := by
    intro h0
    have h0' := (algebraMap K Lg).injective (h0.trans (map_zero _).symm)
    exact hπ ((IsFractionRing.injective R K) (h0'.trans (map_zero _).symm))
  let q : Lgˣ := Units.mk0 (j π) hn
  have hq : v q.val = WithZero.exp (-1 : ℤ) := genericVerticalValuation_uniformizer W φ π hπ hk
  have hqs : v (σ q.val) = WithZero.exp (-1 : ℤ) := by
    change v (σ (j π)) = _
    rw [hC,hτ]
    exact hq
  refine valuation_preserved_of_unit_stability v q hq σ hqs ?_ z
  intro x hx
  obtain ⟨a,b,ha,hb,he⟩ :=
    genericVerticalValuation_one_primitive_quotient W φ π hπ hk x.val hx
  have ha' := sigma_primitive_coordinate_value_one W φ π hπ hk τ σ hC hX hY hφ a ha
  have hb' := sigma_primitive_coordinate_value_one W φ π hπ hk τ σ hC hX hY hφ b hb
  have h := congrArg (fun r : Lg => v (σ r)) he
  change v (σ (x.val * g b)) = v (σ (g a)) at h
  rw [map_mul,map_mul,hb',ha',mul_one] at h
  exact h

#print axioms genericVerticalValuation_coeff_action

end CasselsWeierstrassVerticalCoefficientActionScratch
