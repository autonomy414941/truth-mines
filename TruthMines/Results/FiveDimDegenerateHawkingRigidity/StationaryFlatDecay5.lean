/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.FlatRadialTransport5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingBoundedShell5

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma AmbientFlat5_radial (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : AmbientFlat5 S.collarDomain5 S.horizonSet5 f) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 (radialDeriv5 S f) :=
  AmbientFlat5.sum S.isOpen_collarDomain5 (fun _ h=>h.1) univ fun i _=>
    AmbientFlat5.mul_left S.isOpen_collarDomain5 (fun _ h=>h.1)
      (contDiffOn_radialDir5_coord S i) (hf.pderiv S.isOpen_collarDomain5 i)

lemma AmbientFlat5_iterate_radial (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : AmbientFlat5 S.collarDomain5 S.horizonSet5 f) (n : ℕ) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5 ((radialDeriv5 S)^[n] f) := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact AmbientFlat5_radial S ih

/-- Actual all-power decay of every stationary flat scalar on a uniform
compact subcollar follows from smooth division and compactness, not
from a pointwise Taylor constant depending on the generator time. -/
theorem stationary_flat_all_order_decay5 (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : AmbientFlat5 S.collarDomain5 S.horizonSet5 f)
    (hi : ∀ t : ℝ,∀ x∈S.collarDomain5,f (x+t • basisVec5 0)=f x) (m : ℕ) :
    ∃ C≥0,∀ x∈S.subcollarSet5 (S.r₀/2),|f x|≤C*|S.r_fn (proj4 x)|^m := by
  obtain ⟨Q,hQ,hEq⟩ := exists_smooth_radial_pow_quotient S m hf.1
    (fun k _ x hx=>(AmbientFlat5_iterate_radial S hf k).2 x hx [])
  let K := (embed4_5 0) '' compactNativeShell S
  have hK : IsCompact K := (compactNativeShell_compact S).image
    (contDiff_embed4_5.continuous.comp (continuous_const.prodMk continuous_id))
  have hKU : K⊆S.collarDomain5 := by
    rintro _ ⟨q,hq,rfl⟩
    exact embedSection_maps S (compactNativeShell_subset S hq)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hQ.continuousOn.mono hKU)
  refine ⟨|C|,abs_nonneg _,fun x hx=>?_⟩
  have hq : proj4 x∈smallerNativeShell S := ⟨hx.1,by
    have ht := abs_lt.mp hx.2
    exact ⟨by linarith [ht.1],ht.2⟩⟩
  let y := embed4_5 0 (proj4 x)
  have hy : y∈K := ⟨proj4 x,smallerNativeShell_subset_compact S hq,rfl⟩
  have he : y+x 0 • basisVec5 0=x := by
    ext i; fin_cases i <;> simp [y,embed4_5,proj4,mkVec4,mkVec5,basisVec5,EuclideanSpace.single]
  have hinv := hi (x 0) y (hKU hy)
  rw [he] at hinv
  rw [hinv,hEq y (hKU hy),abs_mul,abs_pow]
  change |S.r_fn (proj4 (embed4_5 0 (proj4 x)))|^m*|Q y|≤_
  rw [proj4_embed4_5,mul_comm]
  exact mul_le_mul_of_nonneg_right ((hC y hy).trans (le_abs_self C)) (by positivity)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
