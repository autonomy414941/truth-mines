/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryIKPreparation5

@[expose] public noncomputable section

open Finset Function Matrix Set
open scoped ContDiff BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing IKFive

lemma covDerivSym2_time_invariant5 {S : CompactT2HorizonShell3} {g P : Sym2Field5}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) S.collarDomain5)
    (hgi : ∀ s : ℝ,∀ x∈S.collarDomain5,g (x+s • basisVec5 0)=g x)
    (hP : ∀ i j,ContDiffOn ℝ ∞ (fun z=>P z i j) S.collarDomain5)
    (hPi : ∀ s : ℝ,∀ x∈S.collarDomain5,∀ i j,P (x+s • basisVec5 0) i j=P x i j)
    (s : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (a i j : Fin 5) :
    covDerivSym2_5 g P (x+s • basisVec5 0) a i j=covDerivSym2_5 g P x a i j := by
  unfold covDerivSym2_5
  simp only [pderiv5_time_invariant (hP _ _) (fun t z hz=>hPi t z hz _ _) s x hx,
    christoffel5_time_invariant hg hgi s x hx,hPi s x hx]

lemma covDeriv11_time_invariant5 {S : CompactT2HorizonShell3} {g P : Sym2Field5}
    (hg : ∀ i j,ContDiffOn ℝ ∞ (fun z=>g z i j) S.collarDomain5)
    (hgi : ∀ s : ℝ,∀ x∈S.collarDomain5,g (x+s • basisVec5 0)=g x)
    (hP : ∀ i j,ContDiffOn ℝ ∞ (fun z=>P z i j) S.collarDomain5)
    (hPi : ∀ s : ℝ,∀ x∈S.collarDomain5,∀ i j,P (x+s • basisVec5 0) i j=P x i j)
    (s : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (a i j : Fin 5) :
    covDeriv11_5 g P (x+s • basisVec5 0) a i j=covDeriv11_5 g P x a i j := by
  unfold covDeriv11_5
  simp only [pderiv5_time_invariant (hP _ _) (fun t z hz=>hPi t z hz _ _) s x hx,
    christoffel5_time_invariant hg hgi s x hx,hPi s x hx]

lemma riemann5_time_invariant5 {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hgi : ∀ s : ℝ,∀ x∈S.collarDomain5,g (x+s • basisVec5 0)=g x)
    (s : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (a b i j : Fin 5) :
    riemann5 g (x+s • basisVec5 0) a b i j=riemann5 g x a b i j := by
  have hΓ (a b c : Fin 5) : ContDiffOn ℝ ∞ (fun z=>christoffel5 g z a b c) S.collarDomain5 := Coordinate.smooth_christoffel basisVec5 S.isOpen_collarDomain5 hg.smooth
    (fun z hz=>(hg.lorentzian z hz).det_neg.ne) a b c
  have hd (p q r i : Fin 5) := pderiv5_time_invariant (hΓ p q r)
    (fun t z hz=>christoffel5_time_invariant hg.smooth hgi t z hz p q r) s x hx i
  unfold riemann5 Coordinate.riemann
  simp only [hd,christoffel5_time_invariant hg.smooth hgi s x hx]

lemma lieDerivRiemann_time_invariant5 {S : CompactT2HorizonShell3} {g : Sym2Field5} {Z : VecField5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hgi : ∀ s : ℝ,∀ x∈S.collarDomain5,g (x+s • basisVec5 0)=g x)
    (hZ : ContDiffOn ℝ ∞ Z S.collarDomain5)
    (hZi : ∀ s : ℝ,∀ x∈S.collarDomain5,Z (x+s • basisVec5 0)=Z x)
    (s : ℝ) {x : Vec5} (hx : x∈S.collarDomain5) (a b i j : Fin 5) :
    lieDerivRiemann5 Z g (x+s • basisVec5 0) a b i j=lieDerivRiemann5 Z g x a b i j := by
  have hΓ (a b c : Fin 5) : ContDiffOn ℝ ∞ (fun z=>christoffel5 g z a b c) S.collarDomain5 := Coordinate.smooth_christoffel basisVec5 S.isOpen_collarDomain5 hg.smooth
    (fun z hz=>(hg.lorentzian z hz).det_neg.ne) a b c
  have hR (a b i j : Fin 5) : ContDiffOn ℝ ∞ (fun z=>riemann5 g z a b i j) S.collarDomain5 := by
    unfold riemann5 Coordinate.riemann
    exact ((contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (hΓ a j b) i).sub
      (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (hΓ a i b) j)).add
      (ContDiffOn.sum fun k _=>((hΓ a i k).mul (hΓ k j b)).sub ((hΓ a j k).mul (hΓ k i b)))
  have hd (a b i j l : Fin 5) := pderiv5_time_invariant (hR a b i j)
    (fun t z hz=>riemann5_time_invariant5 hg hgi t hz a b i j) s x hx l
  have hZd (a b : Fin 5) := pderiv5_time_invariant (smoothComponent5 hZ a)
    (fun t z hz=>congrArg (fun w : Vec5=>w a) (hZi t z hz)) s x hx b
  unfold lieDerivRiemann5
  simp only [hZi s x hx,hd,hZd,riemann5_time_invariant5 hg hgi s hx]

/-- Every actual IK field obtained from the stationary construction
is time-independent in the co-rotating native coordinates. This is
derived from the construction, including the radial auxiliary ODE,
not assumed as an independent tensor condition. -/
theorem stationaryIK_tensors_time_invariant5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (P : StationaryIKPreparation5 S g Ω₁ Ω₂) :
    ∀ s : ℝ,∀ x∈S.collarDomain5,
      (∀ i j,ikDeformB5 g (torusLinGen5 Ω₁ Ω₂) P.aux (x+s • basisVec5 0) i j=
        ikDeformB5 g (torusLinGen5 Ω₁ Ω₂) P.aux x i j) ∧
      (∀ i j,ikDeformBdot5 g (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux (x+s • basisVec5 0) i j=
        ikDeformBdot5 g (torusLinGen5 Ω₁ Ω₂) S.radialDir5 P.aux x i j) ∧
      (∀ i j k,ikCurlP5 g (torusLinGen5 Ω₁ Ω₂) P.aux (x+s • basisVec5 0) i j k=
        ikCurlP5 g (torusLinGen5 Ω₁ Ω₂) P.aux x i j k) ∧
      (∀ i j k l,ikModifiedCurvature5 g (torusLinGen5 Ω₁ Ω₂) P.aux (x+s • basisVec5 0) i j k l=
        ikModifiedCurvature5 g (torusLinGen5 Ω₁ Ω₂) P.aux x i j k l) := by
  let Z:=torusLinGen5 Ω₁ Ω₂
  have hZ : ContDiffOn ℝ ∞ Z S.collarDomain5 := (contDiff_torusLinGen5 Ω₁ Ω₂).contDiffOn
  have hZi (s : ℝ) (x : Vec5) (_ : x∈S.collarDomain5) : Z (x+s • basisVec5 0)=Z x :=
    torusLinGen5_time_invariant Ω₁ Ω₂ s x
  have hπ (i j : Fin 5) := (P.pi_flat i j).1
  have hπi (s : ℝ) (x : Vec5) (hx : x∈S.collarDomain5) (i j : Fin 5) :=
    lieDerivMetric5_time_invariant P.vacuum.smooth hZ P.stationary_metric hZi s x hx i j
  have hAi (s : ℝ) (x : Vec5) (_ : x∈S.collarDomain5) (i j : Fin 5) :=
    congrFun (congrFun (P.stationary_aux s x) i) j
  have hBi (s : ℝ) (x : Vec5) (hx : x∈S.collarDomain5) (i j : Fin 5) :
      ikDeformB5 g Z P.aux (x+s • basisVec5 0) i j=ikDeformB5 g Z P.aux x i j := by
    unfold ikDeformB5
    simp only [P.stationary_metric s x hx,hπi s x hx,hAi s x hx]
  have hB (i j : Fin 5) := (P.tensors_flat.1 i j).1
  intro s x hx
  refine ⟨hBi s x hx,?_,?_,?_⟩
  · intro i j
    unfold ikDeformBdot5
    simp only [radialDir5_time_invariant S s x,covDeriv11_time_invariant5 P.vacuum.smooth P.stationary_metric hB hBi s hx]
  · intro i j k
    unfold ikCurlP5
    simp only [P.stationary_metric s x hx,covDerivSym2_time_invariant5 P.vacuum.smooth P.stationary_metric hπ hπi s hx,
      covDerivSym2_time_invariant5 P.vacuum.smooth P.stationary_metric (fun i j=>(P.aux_flat i j).1) hAi s hx]
  · intro i j k l
    change ikModifiedCurvature5 g Z P.aux (x+s • basisVec5 0) i j k l=ikModifiedCurvature5 g Z P.aux x i j k l
    unfold ikModifiedCurvature5
    simp only [lieDerivRiemann_time_invariant5 P.vacuum P.stationary_metric hZ hZi s hx,
      hBi s x hx,riemann5_time_invariant5 P.vacuum P.stationary_metric s hx]

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
