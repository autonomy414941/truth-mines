/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.CuspidalHilbert

/-! # Realization of genuinely cuspidal functions in the automorphic Hilbert space

The period conditions used here range over all proper rational parabolics.
The square-integrability condition is measured on the actual automorphic
quotient, not on a chosen coordinate patch or a hypothetical Hilbert model.
-/
@[expose] public section
noncomputable section
set_option autoImplicit false

open NumberField Matrix Set Topology MeasureTheory
open scoped ENNReal
open TruthMines.Core.MeasureTheory.InverseCoset
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

/-- Restriction to norm one and descent modulo rational matrices, in inverse
coordinates. The formula on every representative is proved below. -/
def descentCusp (φ : cuspidalFunctionSubmodule n K) (q : normOneAutomorphicQuotient n K) : ℂ :=
  φ.val ((q.out⁻¹ : normOneGL n K).val)

@[simp] theorem descentCusp_inverseCoset (φ : cuspidalFunctionSubmodule n K) (g : normOneGL n K) :
    descentCusp φ (inverseCoset (rationalNormOneGL n K).range g) = φ.val g.val := by
  let H := (rationalNormOneGL n K).range
  let q := inverseCoset H g
  have e : inverseCoset H g = inverseCoset H q.out⁻¹ := (inverseCoset_out_inv H q).symm
  obtain ⟨u,hu⟩ := (inverseCoset_eq_iff H _ _).mp e
  obtain ⟨γ,hγ⟩ := u.property
  change φ.val (q.out⁻¹ : normOneGL n K).val = _
  rw [hu, ← hγ]
  exact φ.property.left_invariant γ g.val

theorem continuous_descentCusp (φ : cuspidalFunctionSubmodule n K) : Continuous (descentCusp φ) := by
  let H := (rationalNormOneGL n K).range
  apply (QuotientGroup.isQuotientMap_mk H).continuous_iff.mpr
  have h (x : normOneGL n K) : descentCusp φ (QuotientGroup.mk x) = φ.val (x⁻¹).val := by
    simpa only [inverseCoset, inv_inv] using descentCusp_inverseCoset φ x⁻¹
  exact ((φ.property.continuous.comp continuous_subtype_val).comp continuous_inv).congr (fun x => (h x).symm)

/-- The right translation of the descended function is the right translation
of the genuine global cuspidal function, not an independently assigned action. -/
theorem descentCusp_rightRegular (φ : cuspidalFunctionSubmodule n K) (g : normOneGL n K)
    (q : normOneAutomorphicQuotient n K) :
    descentCusp ((cuspidalRightAction n K g.val) φ) q = descentCusp φ (g⁻¹ • q) := by
  obtain ⟨x,rfl⟩ := inverseCoset_surj (rationalNormOneGL n K).range q
  rw [← inverseCoset_mul, descentCusp_inverseCoset, descentCusp_inverseCoset]
  rfl

variable (μ : Measure (normOneGL n K)) [μ.IsHaarMeasure]

/-- The subspace whose genuine quotient Petersson integral converges. -/
def squareIntegrableCusp : Submodule ℂ (cuspidalFunctionSubmodule n K) where
  carrier := {φ | MemLp (descentCusp φ) 2 (normOneAutomorphicMeasure n μ)}
  zero_mem' := MemLp.zero
  add_mem' hφ hψ := hφ.add hψ
  smul_mem' r _ hφ := hφ.const_smul r

/-- Realization of the square-integrable cusp forms as actual classes in $L^2$. -/
def cuspToL2 : squareIntegrableCusp μ →ₗ[ℂ] normOneL2 n μ where
  toFun f := f.property.toLp (descentCusp f.val)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [μ.IsHaarMeasure] in
theorem cuspToL2_ae (f : squareIntegrableCusp μ) :
    cuspToL2 μ f =ᵐ[normOneAutomorphicMeasure n μ] descentCusp f.val := f.property.coeFn_toLp

/-- Right translation keeps square integrability while preserving every
proper rational parabolic constant-term vanishing condition. -/
def translateSquareCusp (g : normOneGL n K) (f : squareIntegrableCusp μ) : squareIntegrableCusp μ :=
  ⟨cuspidalRightAction n K g.val f.val, by
    change MemLp (descentCusp _) 2 _
    have he : descentCusp ((cuspidalRightAction n K g.val) f.val) =
        descentCusp f.val ∘ (g⁻¹ • ·) := funext (descentCusp_rightRegular f.val g)
    rw [he]
    exact f.property.comp_measurePreserving (measurePreserving_smul g⁻¹ (normOneAutomorphicMeasure n μ))⟩

theorem cuspToL2_intertwines (g : normOneGL n K) (f : squareIntegrableCusp μ) :
    normOneRightRegular μ g (cuspToL2 μ f) = cuspToL2 μ (translateSquareCusp μ g f) := by
  apply Lp.ext
  have h1 := (measurePreserving_smul g⁻¹
    (normOneAutomorphicMeasure n μ)).quasiMeasurePreserving.ae_eq_comp (cuspToL2_ae μ f)
  filter_upwards [normOneRightRegular_ae μ g (cuspToL2 μ f), h1,
    cuspToL2_ae μ (translateSquareCusp μ g f)] with q h0 h2 h3
  exact h0.trans (h2.trans ((descentCusp_rightRegular f.val g q).symm.trans h3.symm))

/-- The Petersson closure of actual square-integrable cusp functions. -/
def cuspidalHilbertSubmodule : Submodule ℂ (normOneL2 n μ) :=
  (LinearMap.range (cuspToL2 μ)).topologicalClosure

theorem cuspidalHilbert_stable (g : normOneGL n K) {f : normOneL2 n μ}
    (hf : f ∈ cuspidalHilbertSubmodule μ) :
    normOneRightRegular μ g f ∈ cuspidalHilbertSubmodule μ := by
  have hc : IsClosed ((normOneRightRegular μ g) ⁻¹' (cuspidalHilbertSubmodule μ : Set (normOneL2 n μ))) :=
    (Submodule.isClosed_topologicalClosure _).preimage (normOneRightRegular μ g).continuous
  apply closure_minimal _ hc hf
  rintro x ⟨u,rfl⟩
  exact (Submodule.le_topologicalClosure _) ⟨translateSquareCusp μ g u, (cuspToL2_intertwines μ g u).symm⟩

end TruthMines.Core.NumberTheory.Automorphic.Global
