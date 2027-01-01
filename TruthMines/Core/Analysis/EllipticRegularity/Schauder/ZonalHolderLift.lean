/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.ZonalCutoffs
public import TruthMines.Core.Analysis.EllipticRegularity.Schauder.FejerPolynomials
public import TruthMines.Core.Analysis.HolderSpaces.CompactSupportJets

/-! # Genuine finite-regularity zonal lifting

The actual angular function is lifted at every point, including both
poles. The approximating polynomials are uniformly bounded in the big
Hölder norm, but convergence is only in the uniform jet topology.
-/

@[expose] public noncomputable section

set_option backward.isDefEq.respectTransparency false

open Set Filter Function
open scoped NNReal ContDiff Topology

namespace TruthMines.Core.Analysis.EllipticRegularity.Schauder

open TruthMines.Core.Analysis.HolderSpaces

variable {i j m : ℕ} {α : ℝ≥0}

theorem fejerPolynomial_tendsto_apply (hα : 0<α) (hα₁ : α≤1)
    (u : EvenPeriodic2 m α) (x : ℝ × ℝ) :
    Tendsto (fun n=>fejerPolynomial hα hα₁ n u x) atTop (𝓝 (u x)) :=
  BoundedHolder.tendsto_eval_from_zeroJet (fejerPolynomial_uniform_jets hα hα₁ u 0) x

/-- A genuine even periodic Hölder function depends only on the cosines
of its two arguments. This is an identity of functions, not a regularity
claim about arccos at the endpoints. -/
theorem evenPeriodic_eq_of_cos_eq (hα : 0<α) (hα₁ : α≤1)
    (u : EvenPeriodic2 m α) (x y : ℝ × ℝ)
    (hx : Real.cos x.1=Real.cos y.1) (hy : Real.cos x.2=Real.cos y.2) :
    u x=u y := by
  apply tendsto_nhds_unique (fejerPolynomial_tendsto_apply hα hα₁ u x)
  exact (fejerPolynomial_tendsto_apply hα hα₁ u y).congr'
    (Eventually.of_forall fun n=>(fejerPolynomial_mem hα hα₁ n u).eq_of_cos_eq y x hx.symm hy.symm)

/-- Uniformly bounded genuine zonal lifting for *every* even periodic
big Hölder function, with both radial origins excluded by the cutoff.
No density of cosine polynomials in the big Hölder norm is asserted. -/
theorem exists_zonalLift_cutoff_bound_all (m : ℕ) (α : ℝ≥0) (hα : 0<α) (hα₁ : α≤1)
    {χ : AngularAmbient i j→ℝ} (hχ : ContDiff ℝ ∞ χ) (hc : HasCompactSupport χ)
    (hs : tsupport χ⊆nonzeroProduct) :
    ∃ C : ℝ,0≤C ∧ ∀ u : EvenPeriodic2 m α,
      ∃ v : BoundedHolder (AngularAmbient i j) ℝ m α,
        (v : AngularAmbient i j→ℝ)=(fun z=>χ z*zonalLift u z) ∧ ‖v‖≤C*‖u‖ := by
  obtain ⟨C,hC,hC'⟩ := exists_zonalLift_cutoff_bound m α hα hα₁ hχ hc hs
  refine ⟨4*C,by positivity,?_⟩
  intro u
  have he (n : ℕ) := hC' (fejerPolynomial hα hα₁ n u).val (fejerPolynomial_mem hα hα₁ n u)
  choose v hv hn using he
  let D : ℝ≥0 := (4*C*‖u‖).toNNReal
  have hD : (D:ℝ)=4*C*‖u‖ := Real.coe_toNNReal _ (by positivity)
  have hnorm (n : ℕ) : ‖v n‖≤(D:ℝ) := by
    rw [hD]
    exact (hn n).trans ((mul_le_mul_of_nonneg_left (fejerPolynomial_norm hα hα₁ n u) hC).trans_eq (by ring))
  have hsupport (n : ℕ) (x : AngularAmbient i j) (hx : x∉tsupport χ) : v n x=0 := by
    rw [congrFun (hv n) x,notMem_support.mp fun h=>hx (subset_closure h),zero_mul]
  obtain ⟨w,φ,hφ,hw,hwlim⟩ :=
    exists_subseq_compactSupportJets hα hα₁ v D hnorm (tsupport χ) hc hsupport
  refine ⟨w,funext fun z=>?_ ,by simpa only [hD] using hw⟩
  apply tendsto_nhds_unique (BoundedHolder.tendsto_eval_from_zeroJet (hwlim 0) z)
  have hh := (fejerPolynomial_tendsto_apply hα hα₁ u
    (Real.arccos (zonalCos z.fst),Real.arccos (zonalCos z.snd))).comp hφ.tendsto_atTop
  exact (tendsto_const_nhds.mul hh).congr' (Eventually.of_forall fun n=>(congrFun (hv (φ n)) z).symm)

end TruthMines.Core.Analysis.EllipticRegularity.Schauder
end
