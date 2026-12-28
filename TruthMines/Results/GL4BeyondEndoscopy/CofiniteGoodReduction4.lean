-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.GoodLocalCentralizer4
public import Mathlib.Algebra.Polynomial.Lifts

/-! # A cofinite set of genuine good places

The rational matrix entries and determinant are integral and unit,
respectively, at almost every finite place.  An actual Bézout identity
between its separable characteristic polynomial and derivative reduces
modulo the same finite set of bad primes. -/

@[expose] public noncomputable section
set_option autoImplicit false

open Matrix Polynomial Filter Set
open scoped Classical Matrix BigOperators Polynomial
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Arith.Local
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Spherical

namespace TruthMines.Results.GL4BeyondEndoscopy

private theorem eventually_rational_norm_le_one4 (x : ℚ) :
    ∀ᶠ v : FinPlace ℚ in cofinite, ‖algebraMap ℚ (Place.fin v).Completion x‖ ≤ 1 := by
  exact (Place.eventually_iff_fin.mp (Place.eventually_le_one x)).mono fun v hv => (Place.norm_algebraMap (Place.fin v) x).trans_le hv

private theorem eventually_rational_norm_one4 {x : ℚ} (hx : x ≠ 0) :
    ∀ᶠ v : FinPlace ℚ in cofinite, ‖algebraMap ℚ (Place.fin v).Completion x‖ = 1 := by
  exact (Place.eventually_iff_fin.mp (Place.eventually_one hx)).mono fun v hv => (Place.norm_algebraMap (Place.fin v) x).trans hv

private theorem eventually_rational_poly_integral4 (p : ℚ[X]) :
    ∀ᶠ v : FinPlace ℚ in cofinite,
      ∀ j : ℕ, ‖(p.map (algebraMap ℚ (Place.fin v).Completion)).coeff j‖ ≤ 1 := by
  filter_upwards [p.support.eventually_all.mpr fun j _ => eventually_rational_norm_le_one4 (p.coeff j)] with v hv
  intro j
  rw [Polynomial.coeff_map]
  by_cases hj : j ∈ p.support
  · exact hv j hj
  · rw [Polynomial.notMem_support_iff.mp hj,map_zero,norm_zero]
    norm_num

theorem exists_integralPolynomialLift4 (F : Type*) [NormedField F] [IsUltrametricDist F]
    (p : F[X]) (hp : ∀ j, ‖p.coeff j‖ ≤ 1) :
    ∃ q : (integers F)[X], q.map (integers F).toSubring.subtype = p := by
  apply (Polynomial.mem_lifts p).mp
  apply (Polynomial.lifts_iff_coeff_lifts p).mpr
  exact fun j => ⟨⟨p.coeff j,hp j⟩,rfl⟩

/-- A genuine good-place property on the actual local GL matrix, including
its exact normalizing hyperspecial subgroup and actual separable reduction. -/
def IsGoodQuarticPlace4 (v : FinPlace ℚ) (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ) : Prop :=
  ∃ hA : ∀ i j, ‖(embedFinitePlaceGL4 v γ).val i j‖ ≤ 1,
    embedFinitePlaceGL4 v γ ∈ Hyperspecial 4 v ∧
    ((localMatrixLift4 (Place.fin v).Completion (embedFinitePlaceGL4 v γ).val hA).map
      (IsLocalRing.residue (integers (Place.fin v).Completion))).charpoly.Separable

/-- Good finite places are cofinite for every actual rational regular
elliptic matrix. No condition on integral bases or monogenic overorders. -/
theorem eventually_isGoodQuarticPlace4 (γ : Matrix.GeneralLinearGroup (Fin 4) ℚ)
    (hg : IsRegularEllipticGL4Q γ) :
    ∀ᶠ v : FinPlace ℚ in cofinite, IsGoodQuarticPlace4 v γ := by
  have hA : ∀ᶠ v : FinPlace ℚ in cofinite,
      ∀ i j : Fin 4, ‖(embedFinitePlaceGL4 v γ).val i j‖ ≤ 1 :=
    Filter.eventually_all.mpr fun i => Filter.eventually_all.mpr fun j =>
      eventually_rational_norm_le_one4 (γ.val i j)
  have hdet : ∀ᶠ v : FinPlace ℚ in cofinite, ‖(embedFinitePlaceGL4 v γ).val.det‖ = 1 := by
    filter_upwards [eventually_rational_norm_one4 γ.det_ne_zero] with v hv
    change ‖(γ.val.map (algebraMap ℚ (Place.fin v).Completion)).det‖ = 1
    change ‖((algebraMap ℚ (Place.fin v).Completion).mapMatrix γ.val).det‖ = 1
    rwa [← RingHom.map_det]
  have hsep : γ.val.charpoly.Separable := hg.separable
  obtain ⟨P,Q,hPQ⟩ := hsep
  filter_upwards [hA,hdet,eventually_rational_poly_integral4 P,eventually_rational_poly_integral4 Q] with v hA hdet hP hQ
  let F := (Place.fin v).Completion
  let O := integers F
  let ι := O.toSubring.subtype
  let ρ := IsLocalRing.residue O
  let φ : ℚ →+* F := algebraMap ℚ F
  let A := localMatrixLift4 F (embedFinitePlaceGL4 v γ).val hA
  obtain ⟨P₀,hP₀⟩ := exists_integralPolynomialLift4 F (P.map φ) hP
  obtain ⟨Q₀,hQ₀⟩ := exists_integralPolynomialLift4 F (Q.map φ) hQ
  have hpoly : A.charpoly.map ι = γ.val.charpoly.map φ := by
    rw [← Matrix.charpoly_map]
    change (γ.val.map φ).charpoly = _
    exact Matrix.charpoly_map γ.val φ
  have hbez : P₀*A.charpoly + Q₀*A.charpoly.derivative = 1 := by
    apply Polynomial.map_injective ι (show Function.Injective ι from Subtype.val_injective)
    rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,Polynomial.map_one,
      hP₀,hQ₀,← Polynomial.derivative_map,hpoly,Polynomial.derivative_map]
    simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one] using
      congrArg (Polynomial.map φ) hPQ
  refine ⟨hA,mem_finitePlaceIntegralSubgroup_of_norm_det_eq_one v _ hA hdet,?_⟩
  change (A.map ρ).charpoly.Separable
  rw [Matrix.charpoly_map]
  refine ⟨P₀.map ρ,Q₀.map ρ,?_⟩
  rw [Polynomial.derivative_map]
  simpa only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_one] using
    congrArg (Polynomial.map ρ) hbez

end TruthMines.Results.GL4BeyondEndoscopy
