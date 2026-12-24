module

public import TruthMines.Results.RamifiedKS.Proof.ElevenTwist.Matching

/-!
# Small deformations solving both equations on the full annulus

At first order the inner normal motion is the constant one.
-/

@[expose] public section

namespace TruthMines.ElevenTwist

noncomputable section

namespace Bend

namespace Tilt

open Filter Metric Set
open scoped Topology

namespace Seam

def ringPoint (r : ℂ) : L := r • positiveCoord

theorem ringUnit {r : ℂ} (hr : r ≠ 0) : IsUnit (ringPoint r) := by
  refine isUnit_iff_exists_inv.mpr ⟨(4*r⁻¹) • negativeCoord,?_⟩
  rw [ringPoint,smul_mul_assoc,mul_smul_comm,prod_const]
  apply ev_ext
  intro k
  rw [map_smul,map_smul]
  change r * (4*r⁻¹ * (1/4)) = (1:ℂ)
  field_simp

theorem regular_ring (r : ℂ) : regular (ringPoint r) = r • Z := by
  rw [ringPoint,← inc_Z,map_smul,reg_inc]

theorem polar_ring (r : ℂ) : polar (ringPoint r) = 0 := by
  rw [ringPoint,← inc_Z,map_smul,pol_inc,smul_zero]

variable {h g : ℂ × ℂ → ℂ} {H G : L × L → L} {r : ℂ}

def dataAt (r b : ℂ) : L × L := (ringPoint r,b • (1:L))

theorem data_analytic (r : ℂ) : AnalyticAt ℂ (dataAt r) 0 := by
  unfold dataAt
  fun_prop

theorem data_zero (r : ℂ) : dataAt r 0 = (ringPoint r,0) := by simp [dataAt]

theorem solution (hr : r ≠ 0) (a : Axis h g H G (ringPoint r)) :
    ∃ u : ℂ → L × L, AnalyticAt ℂ u 0 ∧ u 0 = (ringPoint r,0) ∧
      ∀ᶠ b in 𝓝 0, matching H G (u b) = dataAt r b := by
  obtain ⟨j,hj,hl,hr'⟩ :=
    inverse_germ (matching_analytic a) (matching_bijective a (ringUnit hr))
  have ht : matching H G (ringPoint r,0) = dataAt r 0 :=
    (matching_zero a).trans (data_zero r).symm
  rw [ht] at hj hr'
  refine ⟨j ∘ dataAt r,hj.comp (data_analytic r),?_,(data_analytic r).continuousAt.eventually hr'⟩
  rw [Function.comp_apply,← ht]
  exact hl.self_of_nhds

theorem tangent_solution (a : Axis h g H G (ringPoint r))
    {u : ℂ → L × L} (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 = (ringPoint r,0))
    (he : ∀ᶠ b in 𝓝 0, matching H G (u b) = dataAt r b) :
    HasDerivAt (G ∘ u) 1 0 ∧ HasDerivAt (fun b => (u b).1 * (u b).2) 1 0 := by
  have hd : HasDerivAt (dataAt r) (0,1) 0 := by
    simpa [dataAt] using! (hasDerivAt_const (0:ℂ) (ringPoint r)).prodMk
      ((hasDerivAt_id' (0:ℂ)).smul_const (1:L))
  have hm : AnalyticAt ℂ (matching H G) (u 0) := hu₀.symm ▸ matching_analytic a
  have hn : AnalyticAt ℂ G (u 0) := hu₀.symm ▸ a.right.1
  have ha := hu.differentiableAt.hasDerivAt
  have hmd := hm.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ha
  have ht := hmd.unique (hd.congr_of_eventuallyEq he)
  rw [hu₀,← Prod.eta (deriv u 0),matching_deriv a] at ht
  have hs : ringPoint r * (deriv u 0).2 = 1 := congrArg Prod.snd ht
  constructor
  · have hgd := hn.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 ha
    rw [hu₀,← Prod.eta (deriv u 0),a.d₂,hs] at hgd
    exact hgd
  · have hfst : HasDerivAt (fun b => (u b).1) (deriv u 0).1 0 :=
      (ContinuousLinearMap.fst ℂ L L).hasFDerivAt.comp_hasDerivAt 0 ha
    have hsnd : HasDerivAt (fun b => (u b).2) (deriv u 0).2 0 :=
      (ContinuousLinearMap.snd ℂ L L).hasFDerivAt.comp_hasDerivAt 0 ha
    have hprod := hfst.mul hsnd
    simpa [hu₀,hs] using! hprod

end Seam

end Tilt

end Bend

end

end TruthMines.ElevenTwist
