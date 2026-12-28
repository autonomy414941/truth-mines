/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveChart5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.IKMetricDeformation5

@[expose] public noncomputable section

open Filter Finset Set Function Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

lemma proj4_time_translation (s : ℝ) (x : Vec5) :
    proj4 (x+s • basisVec5 0)=proj4 x := by
  ext i; fin_cases i <;> simp [proj4,mkVec4,basisVec5,EuclideanSpace.single]

lemma time_translation_maps (S : CompactT2HorizonShell3) (s : ℝ) :
    MapsTo (fun x : Vec5=>x+s • basisVec5 0) S.collarDomain5 S.collarDomain5 := by
  intro x hx
  change proj4 (x+s • basisVec5 0)∈S.U_shell
  rwa [proj4_time_translation]

lemma pderiv5_time_invariant
    {S : CompactT2HorizonShell3} {f : Vec5→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.collarDomain5)
    (hInv : ∀ s : ℝ,∀ x∈S.collarDomain5,f (x+s • basisVec5 0)=f x) :
    ∀ s : ℝ,∀ x∈S.collarDomain5,∀ i : Fin 5,
      pderiv5 i f (x+s • basisVec5 0)=pderiv5 i f x := by
  intro s x hx i
  let Φ := fun z : Vec5 => z+s • basisVec5 0
  have hΦ : HasFDerivAt Φ (ContinuousLinearMap.id ℝ Vec5) x :=
    (hasFDerivAt_id x).add_const (s • basisVec5 0)
  have hdf := ((hf.contDiffAt (S.isOpen_collarDomain5.mem_nhds
    (time_translation_maps S s hx))).differentiableAt (by simp)).hasFDerivAt
  have hc := hdf.comp x hΦ
  change HasFDerivAt (f ∘ Φ) ((fderiv ℝ f (Φ x)).comp (ContinuousLinearMap.id ℝ Vec5)) x at hc
  rw [ContinuousLinearMap.comp_id] at hc
  have hev : f ∘ Φ=ᶠ[nhds x] f := by
    filter_upwards [S.isOpen_collarDomain5.mem_nhds hx] with z hz
    exact hInv s z hz
  have h := (hc.congr_of_eventuallyEq hev.symm).fderiv
  unfold pderiv5 Coordinate.partialAlong
  rw [h]

lemma christoffel5_time_invariant
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : ∀ a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x a b) S.collarDomain5)
    (hInv : ∀ s : ℝ,∀ x∈S.collarDomain5,g (x+s • basisVec5 0)=g x) :
    ∀ s : ℝ,∀ x∈S.collarDomain5,∀ a b c : Fin 5,
      christoffel5 g (x+s • basisVec5 0) a b c=christoffel5 g x a b c := by
  intro s x hx a b c
  have hpartial (p q i : Fin 5) := pderiv5_time_invariant (hg p q)
    (fun t z hz => congr_fun (congr_fun (hInv t z hz) p) q) s x hx i
  unfold christoffel5 Coordinate.christoffel
  rw [hInv s x hx]
  simp_rw [hpartial]

lemma torusLinGen5_time_invariant (Ω₁ Ω₂ s : ℝ) (x : Vec5) :
    torusLinGen5 Ω₁ Ω₂ (x+s • basisVec5 0)=torusLinGen5 Ω₁ Ω₂ x := by
  ext i; fin_cases i <;> simp [torusLinGen5,torusGen1_5,torusGen2_5,basisVec5,EuclideanSpace.single]

lemma radialDir5_time_invariant (S : CompactT2HorizonShell3) (s : ℝ) (x : Vec5) :
    S.radialDir5 (x+s • basisVec5 0)=S.radialDir5 x := by
  unfold CompactT2HorizonShell3.radialDir5
  rw [proj4_time_translation]

lemma lieDerivMetric5_time_invariant
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Z : VecField5}
    (hg : ∀ a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x a b) S.collarDomain5)
    (hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z S.collarDomain5)
    (hInv : ∀ s : ℝ,∀ x∈S.collarDomain5,g (x+s • basisVec5 0)=g x)
    (hZI : ∀ s : ℝ,∀ x∈S.collarDomain5,Z (x+s • basisVec5 0)=Z x) :
    ∀ s : ℝ,∀ x∈S.collarDomain5,∀ a b : Fin 5,
      lieDerivMetric5 Z g (x+s • basisVec5 0) a b=lieDerivMetric5 Z g x a b := by
  intro s x hx a b
  have hpartial (p q i : Fin 5) := pderiv5_time_invariant (hg p q)
    (fun t z hz => congr_fun (congr_fun (hInv t z hz) p) q) s x hx i
  have hZpartial (p i : Fin 5) := pderiv5_time_invariant (IKFive.smoothComponent5 hZ p)
    (fun t z hz => congr_arg (fun v : Vec5=>v p) (hZI t z hz)) s x hx i
  unfold lieDerivMetric5
  simp_rw [hpartial,hZpartial,hInv s x hx,hZI s x hx]

lemma covDerivVec10_5_time_invariant
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {L : VecField5}
    (hg : ∀ a b,ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x a b) S.collarDomain5)
    (hL : ContDiffOn ℝ (⊤ : ℕ∞) L S.collarDomain5)
    (hInv : ∀ s : ℝ,∀ x∈S.collarDomain5,g (x+s • basisVec5 0)=g x)
    (hLI : ∀ s : ℝ,∀ x∈S.collarDomain5,L (x+s • basisVec5 0)=L x) :
    ∀ s : ℝ,∀ x∈S.collarDomain5,∀ a b : Fin 5,
      covDerivVec10_5 g L (x+s • basisVec5 0) a b=covDerivVec10_5 g L x a b := by
  intro s x hx a b
  have hLpartial (p i : Fin 5) := pderiv5_time_invariant (IKFive.smoothComponent5 hL p)
    (fun t z hz => congr_arg (fun v : Vec5=>v p) (hLI t z hz)) s x hx i
  unfold covDerivVec10_5 Coordinate.covariant
  simp_rw [hLpartial,christoffel5_time_invariant hg hInv s x hx,hLI s x hx]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
