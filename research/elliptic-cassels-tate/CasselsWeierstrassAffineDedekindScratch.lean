import CasselsWeierstrassClosedPointScratch
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Tactic.LinearCombination

set_option autoImplicit false
noncomputable section

namespace CasselsWeierstrassAffineDedekindScratch

open WeierstrassCurve Affine Polynomial IsLocalRing
open CasselsWeierstrassGenericPointScratch CasselsWeierstrassClosedPointScratch
open scoped Polynomial.Bivariate

variable {F : Type} [Field F] (W : WeierstrassCurve.Affine F)
local notation "Crd" => W.CoordinateRing

private def coeffX (a b : F) : F[X] :=
  C (W.a₁*b-W.a₄) - (X^2 + C a*X + C (a^2) + C W.a₂*(X+C a))

private def coeffY (b : F) : F[X][Y] :=
  Y + C (C (b+W.a₃) + C W.a₁*X)

private def U (a b : F) : Crd := CoordinateRing.mk W (C (coeffX W a b))
private def V (b : F) : Crd := CoordinateRing.mk W (coeffY W b)

private theorem coordinateRelation {a b : F} (h : W.Equation a b) :
    CoordinateRing.XClass W a * U W a b + CoordinateRing.YClass W (C b) * V W b = 0 := by
  rw [Affine.equation_iff'] at h
  simp only [U,V,CoordinateRing.XClass,CoordinateRing.YClass,← map_mul,← map_add]
  have he :
      C (X - C a) * C (coeffX W a b) + (Y - C (C b)) * coeffY W b = W.polynomial := by
    have hh := congrArg (fun c : F => (C (C c) : F[X][Y])) h
    simp only [map_add,map_sub,map_mul,map_pow,map_ofNat,map_zero] at hh
    simp only [coeffX,coeffY,Affine.polynomial,map_add,map_sub,map_mul,map_pow,map_ofNat]
    linear_combination -hh
  rw [← Polynomial.C_mul] at he
  rw [he]
  exact AdjoinRoot.mk_self

private def evaluation {a b : F} (h : W.Equation a b) : Crd →ₐ[F] F :=
  coordinateEvaluation W a b (show (W.baseChange F).Equation a b from h)

private theorem evaluation_mk {a b : F} (h : W.Equation a b) (q : F[X][Y]) :
    evaluation W h (CoordinateRing.mk W q) =
      q.eval₂ (Polynomial.aeval a : F[X] →ₐ[F] F).toRingHom b := rfl

private theorem evaluation_XClass {a b : F} (h : W.Equation a b) :
    evaluation W h (CoordinateRing.XClass W a) = 0 := by
  rw [CoordinateRing.XClass,evaluation_mk]
  simp

private theorem evaluation_YClass {a b : F} (h : W.Equation a b) :
    evaluation W h (CoordinateRing.YClass W (C b)) = 0 := by
  rw [CoordinateRing.YClass,evaluation_mk]
  simp

private theorem evaluation_U {a b : F} (h : W.Equation a b) :
    evaluation W h (U W a b) = W.a₁*b-(3*a^2+2*W.a₂*a+W.a₄) := by
  rw [U,evaluation_mk]
  simp [coeffX,Polynomial.eval₂_pow]
  ring

private theorem evaluation_V {a b : F} (h : W.Equation a b) :
    evaluation W h (V W b) = 2*b+W.a₁*a+W.a₃ := by
  rw [V,evaluation_mk]
  simp [coeffY]
  ring

private theorem span_pair_principal_of_relation {R : Type} [CommRing R] (x y u v : R)
    (h : x*u+y*v=0) (hu : IsUnit u) : (Ideal.span ({x,y} : Set R)).IsPrincipal := by
  obtain ⟨e,rfl⟩ := hu
  have hx : x ∈ (Ideal.span ({y} : Set R)) := by
    apply Ideal.mem_span_singleton.mpr
    refine ⟨-v*(↑e⁻¹ : R), ?_⟩
    calc
      x = x * ((e : R) * ↑e⁻¹) := by rw [Units.mul_inv,mul_one]
      _ = y * (-v*(↑e⁻¹ : R)) := by linear_combination (↑e⁻¹ : R)*h
  refine ⟨⟨y, le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_mono ?_)⟩⟩
  · intro z hz
    rcases Set.mem_insert_iff.mp hz with rfl | h
    · exact hx
    · exact Ideal.subset_span h
  · intro z hz
    exact Set.mem_insert_of_mem _ hz

/-- Actual smooth affine coordinate rings over algebraically closed
fields are Dedekind domains. Smoothness makes the maximal ideal
principal in each native localization; the finite x-projection
supplies Noetherianity and dimension at most one. -/
theorem coordinateRing_isDedekindDomain [IsAlgClosed F] [W.IsElliptic] : IsDedekindDomain Crd := by
  letI : Module.Finite F[X] Crd := Module.Finite.of_basis (CoordinateRing.basis W)
  letI : IsNoetherianRing Crd :=
    isNoetherian_of_tower (R := F[X]) (S := Crd) (M := Crd) inferInstance
  letI : Ring.DimensionLEOne Crd := Ring.DimensionLEOne.of_isIntegral F[X] Crd
  apply isDedekindDomain_iff_isDiscreteValuationRing_atPrime.mpr
  refine ⟨inferInstance,fun I hI hP => ?_⟩
  letI : I.IsPrime := hP
  letI : I.IsMaximal := hP.isMaximal hI
  obtain ⟨a,b,h,he⟩ := maximal_eq_XYIdeal W I
  let R := Localization.AtPrime I
  let i := algebraMap Crd R
  let X₀ := CoordinateRing.XClass W a
  let Y₀ := CoordinateRing.YClass W (C b)
  letI : IsLocalRing R := IsLocalization.AtPrime.isLocalRing R I
  letI : IsNoetherianRing R := IsLocalization.isNoetherianRing I.primeCompl R inferInstance
  have hnf : ¬ IsField R := IsLocalization.AtPrime.not_isField Crd hI R
  apply ((IsDiscreteValuationRing.TFAE R hnf).out 5 1).mp
  have hm : maximalIdeal R = Ideal.span {i X₀,i Y₀} := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal I R]
    change Ideal.map i I = _
    rw [congrArg (Ideal.map i) he,CoordinateRing.XYIdeal,Ideal.map_span,Set.image_pair]
  rw [hm]
  have hv (g : Crd) (hg : evaluation W h.1 g ≠ 0) : IsUnit (i g) := by
    apply (IsLocalization.AtPrime.isUnit_to_map_iff R I g).2
    intro hp
    have hie : I ≤ RingHom.ker (evaluation W h.1).toRingHom := by
      rw [he,CoordinateRing.XYIdeal]
      apply Ideal.span_le.mpr
      intro z hz
      rcases Set.mem_insert_iff.mp hz with rfl | hz
      · exact evaluation_XClass W h.1
      · obtain rfl := Set.mem_singleton_iff.mp hz
        exact evaluation_YClass W h.1
    exact hg (hie hp)
  have hrel : i X₀ * i (U W a b) + i Y₀ * i (V W b) = 0 := by
    rw [← map_mul,← map_mul,← map_add]
    exact (congrArg i (coordinateRelation W h.1)).trans (map_zero i)
  rcases ((Affine.nonsingular_iff' ..).mp h).2 with hU | hV
  · exact span_pair_principal_of_relation _ _ _ _ hrel (hv _ (by rwa [evaluation_U]))
  · rw [Set.pair_comm]
    exact span_pair_principal_of_relation _ _ _ _ (by simpa only [add_comm] using hrel)
      (hv _ (by rwa [evaluation_V]))

#print axioms coordinateRing_isDedekindDomain

end CasselsWeierstrassAffineDedekindScratch
