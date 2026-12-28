/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativePrincipalProjection5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryFlatDecay5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ExitPackaging5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

lemma nativeZeroTime_compact_bound5 (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : ContinuousOn f S.collarDomain5) :
    ∃ C≥0,∀ x∈S.subcollarSet5 (S.r₀/2),x 0=0→|f x|≤C := by
  let K := (embed4_5 0) '' compactNativeShell S
  have hK : IsCompact K := (compactNativeShell_compact S).image embedSection_smooth.continuous
  have hKU : K⊆S.collarDomain5 := by
    rintro _ ⟨q,hq,rfl⟩
    exact embedSection_maps S (compactNativeShell_subset S hq)
  obtain ⟨C,hC⟩ := hK.exists_bound_of_continuousOn (hf.mono hKU)
  refine ⟨|C|,abs_nonneg C,fun x hx ht=>?_⟩
  have hq : proj4 x∈smallerNativeShell S := ⟨hx.1,by
    have ht := abs_lt.mp hx.2
    exact ⟨by linarith [ht.1],ht.2⟩⟩
  have hxK : x∈K := ⟨proj4 x,smallerNativeShell_subset_compact S hq,by rw [←ht,embed4_5_proj4]⟩
  exact (hC x hxK).trans (le_abs_self C)

lemma nativeZeroTime_radial_vanishing_bound5 (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ ∞ f S.collarDomain5) (m : ℕ)
    (h0 : ∀ k<m,∀ x∈S.horizonSet5,((radialDeriv5 S)^[k] f) x=0) :
    ∃ C≥0,∀ x∈S.subcollarSet5 (S.r₀/2),x 0=0→|f x|≤C*|S.r_fn (proj4 x)|^m := by
  obtain ⟨Q,hQ,hEq⟩ := exists_smooth_radial_pow_quotient S m hf h0
  obtain ⟨C,hC,hBound⟩ := nativeZeroTime_compact_bound5 S hQ.continuousOn
  refine ⟨C,hC,fun x hx ht=>?_⟩
  rw [hEq x hx.1,abs_mul,abs_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (hBound x hx ht) (pow_nonneg (abs_nonneg _) _)

lemma nativeZeroTime_horizon_vanish_bound5 (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ ∞ f S.collarDomain5) (h0 : ∀ x∈S.horizonSet5,f x=0) :
    ∃ C≥0,∀ x∈S.subcollarSet5 (S.r₀/2),x 0=0→|f x|≤C*|S.r_fn (proj4 x)| := by
  obtain ⟨C,hC,hb⟩ := nativeZeroTime_radial_vanishing_bound5 S hf 1 (fun k hk x hx=>by
    have he : k=0 := Nat.lt_one_iff.mp hk
    subst k
    exact h0 x hx)
  exact ⟨C,hC,fun x hx ht=>by simpa only [pow_one] using hb x hx ht⟩

lemma nativeZeroTime_flat_bound5 (S : CompactT2HorizonShell3) {f : Vec5→ℝ}
    (hf : AmbientFlat5 S.collarDomain5 S.horizonSet5 f) (m : ℕ) :
    ∃ C≥0,∀ x∈S.subcollarSet5 (S.r₀/2),x 0=0→|f x|≤C*|S.r_fn (proj4 x)|^m :=
  nativeZeroTime_radial_vanishing_bound5 S hf.1 m
    (fun k _ x hx=>(AmbientFlat5_iterate_radial S hf k).2 x hx [])

def nativePrincipalError5 (S : CompactT2HorizonShell3) (H : Sym2Field5) (x : Vec5) :
    Matrix (Fin 5) (Fin 5) ℝ := H (nativeZeroTimeProjection5 x)-H (nativeSectionProjection5 S x)

lemma nativePrincipalError_smooth5 {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun z=>nativePrincipalError5 S H z i j) S.collarDomain5 := by
  unfold nativePrincipalError5
  exact ((hH i j).comp nativeZeroTimeProjection_smooth5.contDiffOn (nativeZeroTimeProjection_maps5 S)).sub
    ((hH i j).comp (nativeSectionProjection_smooth5 S) (nativeSectionProjection_maps5 S))

lemma nativePrincipalError_horizon5 (S : CompactT2HorizonShell3) (H : Sym2Field5)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    nativePrincipalError5 S H x=0 := by
  unfold nativePrincipalError5
  rw [nativeSectionProjection_horizon_eq5 S hx,sub_self]

/-- The numerical coefficient error is globally defined and smooth,
and its actual tensorial torus Lie derivative is the difference of
the two spatial pullbacks. -/
lemma nativePrincipalError_lie5 {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (a b : ℝ)
    {x : Vec5} (hx : x∈S.collarDomain5) :
    nativeLieContravariantMatrix5 (nativeTorusVector5 a b) (nativePrincipalError5 S H) x=
      nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (nativeZeroTimeProjection5 x)-
        nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H (nativeSectionProjection5 S x) := by
  change nativeLieContravariantMatrix5 (nativeTorusVector5 a b) (fun z => (H ∘ nativeZeroTimeProjection5) z - (H ∘ nativeSectionProjection5 S) z) x=_
  rw [nativeLieContravariant_sub5 _ S.isOpen_collarDomain5 (M:=H ∘ nativeZeroTimeProjection5) (N:=H ∘ nativeSectionProjection5 S)
    (fun i j=>(hH i j).comp nativeZeroTimeProjection_smooth5.contDiffOn (nativeZeroTimeProjection_maps5 S))
    (fun i j=>(hH i j).comp (nativeSectionProjection_smooth5 S) (nativeSectionProjection_maps5 S)) hx]
  rw [nativeLieContravariant_comp5 S.isOpen_collarDomain5 S.isOpen_collarDomain5
        nativeZeroTimeProjection_smooth5.contDiffOn (nativeZeroTimeProjection_maps5 S) hH a b hx
        (nativeZeroTimeProjection_drift5 a b x),
      nativeLieContravariant_comp5 S.isOpen_collarDomain5 S.isOpen_collarDomain5
        (nativeSectionProjection_smooth5 S) (nativeSectionProjection_maps5 S) hH a b hx
        (nativeSectionProjection_drift5 S hx a b)]

lemma nativeLieContravariant_smooth5 {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (a b : ℝ) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x=>nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H x i j) S.collarDomain5 := by
  have hZ : ContDiff ℝ ∞ (nativeTorusVector5 a b) := contDiff_torusLinGen5 a b
  have hz (i : Fin 5) : ContDiffOn ℝ ∞ (fun x=>nativeTorusVector5 a b x i) S.collarDomain5 :=
    ((proj5CLM i).contDiff.comp hZ).contDiffOn
  unfold nativeLieContravariantMatrix5 nativeDirectionalMatrix5
  simp only [Matrix.sub_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,Matrix.transpose_apply]
  unfold nativeVectorJacobian5 matrixPderiv5
  exact ((ContDiffOn.sum fun k _=>(hz k).mul (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (hH i j) k)).sub
    (ContDiffOn.sum fun k _=>(contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (hz i) k).mul (hH k j))).sub
    (ContDiffOn.sum fun k _=>(hH i k).mul (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (hz j) k))

lemma nativePrincipalError_lie_flat5 {S : CompactT2HorizonShell3} {H : Sym2Field5}
    (hH : ∀ i j,ContDiffOn ℝ ∞ (fun z=>H z i j) S.collarDomain5) (a b : ℝ)
    (hF : ∀ i j,AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun z=>nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H z i j)) (i j : Fin 5) :
    AmbientFlat5 S.collarDomain5 S.horizonSet5
      (fun z=>nativeLieContravariantMatrix5 (nativeTorusVector5 a b) (nativePrincipalError5 S H) z i j) := by
  have hZ := (hF i j).comp S.isOpen_collarDomain5 S.isOpen_collarDomain5 (fun _ h=>h.1) (fun _ h=>h.1)
    nativeZeroTimeProjection_smooth5.contDiffOn (nativeZeroTimeProjection_maps5 S) (nativeZeroTimeProjection_horizon5 S)
  apply hZ.congr_on S.isOpen_collarDomain5 (fun _ h=>h.1)
  intro x hx
  have he := congrFun (congrFun (nativePrincipalError_lie5 hH a b hx) i) j
  rw [Matrix.sub_apply,show nativeLieContravariantMatrix5 (nativeTorusVector5 a b) H
    (nativeSectionProjection5 S x) i j=0 from (hF i j).2 _ (nativeSectionProjection_horizon5 S hx) [],sub_zero] at he
  exact he.symm

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
