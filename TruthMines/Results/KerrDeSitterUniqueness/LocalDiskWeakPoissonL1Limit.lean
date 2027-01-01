/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskCommonGradientWeakLimit
import Mathlib.Tactic

/-! # Actual weak Poisson passage under compact L¹ convergence

Eventual smoothness near each compact test gives the true local Green
identity. The existing weighted L¹ limit is applied to both the
value and the Laplacian pairings. The limiting functions need only
have the stipulated compactly local integrability.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric MeasureTheory
open scoped Topology ContDiff
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.HolderSpaces
namespace TruthMines.Results.KerrDeSitterUniqueness.LocalDisk

/-- Genuine compact-test Poisson identity from eventual locally smooth
fields converging in L¹ on compact subsets, with the same convergence
for their actual Laplacians. No regularity of the weak limit follows
from this passage alone. -/
theorem weak_poisson_of_compact_L1_source_limit {U : Set Plane} (hU : IsOpen U)
    (q : ℕ→Plane→ℝ) (v f : Plane→ℝ)
    (hq : ∀ K : Set Plane, IsCompact K → K⊆U → ∀ᶠ n in atTop,
      ∀ x∈K, ContDiffAt ℝ ∞ (q n) x)
    (hv : ∀ K : Set Plane, IsCompact K → K⊆U → IntegrableOn v K volume)
    (hf : ∀ K : Set Plane, IsCompact K → K⊆U → IntegrableOn f K volume)
    (hval : ∀ K : Set Plane, IsCompact K → K⊆U →
      Tendsto (fun n=>∫x in K,|q n x-v x|) atTop (𝓝 0))
    (hsrc : ∀ K : Set Plane, IsCompact K → K⊆U →
      Tendsto (fun n=>∫x in K,|Laplacian.laplacian (q n) x-f x|) atTop (𝓝 0)) :
    ∀ φ : Plane→ℝ, IsSmoothTestOn U φ →
      (∫x,v x*Laplacian.laplacian φ x)=∫x,f x*φ x := by
  intro φ hφ
  let K := tsupport φ
  have hK : IsCompact K := hφ.2.1
  have hKU : K⊆U := hφ.2.2
  obtain ⟨O,hO,hKO,hOU,hOc⟩ := exists_open_between_and_isCompact_closure hK hU hKU
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hq (closure O) hOc hOU)
  let shift : ℕ→ℕ := fun n=>k+n
  have hshift : StrictMono shift := fun a b hab=>Nat.add_lt_add_left hab k
  let Q (n : ℕ) := q (shift n)
  let F (n : ℕ) := Laplacian.laplacian (Q n)
  have hQ (n : ℕ) (x : Plane) (hx : x∈O) : ContDiffAt ℝ ∞ (Q n) x :=
    hk (shift n) (Nat.le_add_right k n) x (subset_closure hx)
  have hI (n : ℕ) : IntegrableOn (Q n) K volume ∧ IntegrableOn (F n) K volume := by
    obtain ⟨w,hw,_,he⟩ := exists_compact_smooth_extension hK hO hKO (hQ n)
    have hVeq : EqOn (Q n) w K := fun x hx=>(he x hx).eq_of_nhds.symm
    have hFeq : EqOn (F n) (Laplacian.laplacian w) K := fun x hx=>
      (InnerProductSpace.laplacian_congr_nhds (he x hx)).eq_of_nhds.symm
    exact ⟨(hw.continuous.continuousOn.congr hVeq).integrableOn_compact hK,
      ((weakSchauder_laplacian_continuous (hw.of_le (by simp))).continuousOn.congr
        hFeq).integrableOn_compact hK⟩
  have hvlim : Tendsto (fun n=>∫x in K,|Q n x-v x|) atTop (𝓝 0) :=
    (hval K hK hKU).comp hshift.tendsto_atTop
  have hflim : Tendsto (fun n=>∫x in K,|F n x-f x|) atTop (𝓝 0) :=
    (hsrc K hK hKU).comp hshift.tendsto_atTop
  have L := integral_weighted_L1_limit hK.measurableSet Q v (Laplacian.laplacian φ)
    (weakSchauder_laplacian_continuous (hφ.1.of_le (by simp)))
    (weakSchauder_laplacian_compact hφ.2.1) (weakSchauder_laplacian_tsupport_subset φ)
    (fun n=>(hI n).1) (hv K hK hKU) hvlim
  have H := integral_weighted_L1_limit hK.measurableSet F f φ
    hφ.continuous hφ.2.1 (Subset.rfl) (fun n=>(hI n).2) (hf K hK hKU) hflim
  have hφO : IsSmoothTestOn O φ := ⟨hφ.1,hφ.2.1,hKO⟩
  have E : (fun n=>∫x,Q n x*Laplacian.laplacian φ x)=
      (fun n=>∫x,F n x*φ x) := by
    funext n
    exact (compact_green_open hO (hQ n) hφO).second
  rw [E] at L
  exact tendsto_nhds_unique L H

end TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
end
