/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticWeylProjector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # The continuous ordered Weyl spectrum and its smooth regular loci -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology Matrix BigOperators
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]

def staticWeylDiscriminant (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) : ℝ :=
  4 * staticWeylCubicA S p - 3 * (staticWeylLargest S hgap p)^2

def staticWeylValues (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) : Fin 3 → ℝ :=
  let a := staticWeylLargest S hgap p
  let d := Real.sqrt (staticWeylDiscriminant S hgap p)
  ![a,(-a+d)/2,(-a-d)/2]

theorem staticWeylValues_zero (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    staticWeylValues S hgap p 0 = staticWeylLargest S hgap p := rfl

theorem staticWeylValues_eigenbasis (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    ∃ E : Module.Basis (Fin 3) ℝ (TangentSpace I3 p),
      let l := staticWeylValues S hgap p
      0 < l 0 ∧ l 1 < l 0 ∧ l 2 ≤ l 1 ∧ l 0+l 1+l 2=0 ∧
      staticWeylDiscriminant S hgap p = (l 1-l 2)^2 ∧
      staticWeylCubicA S p = (l 0^2+l 1^2+l 2^2)/2 ∧
      (∀ i j, S.g.form p (E i) (E j) = if i = j then 1 else 0) ∧
      (∀ i, staticWeylSharp S p (E i) = l i • E i) := by
  obtain ⟨b,c,E,ha,hba,hcb,hsum,hg,hE⟩ := staticWeylLargest_eigenbasis S hgap p
  let a := staticWeylLargest S hgap p
  obtain ⟨hA,_⟩ := staticWeylCubic_coefficients S p E a b c hE
  have hD : staticWeylDiscriminant S hgap p = (b-c)^2 := by
    unfold staticWeylDiscriminant
    rw [hA]
    change 4*((a^2+b^2+c^2)/2)-3*a^2=(b-c)^2
    have hc : c = -a-b := by linarith
    rw [hc]
    ring
  have hs : Real.sqrt (staticWeylDiscriminant S hgap p) = b-c := by
    rw [hD, Real.sqrt_sq_eq_abs, abs_of_nonneg (sub_nonneg.mpr hcb)]
  have hval : staticWeylValues S hgap p = ![a,b,c] := by
    funext i
    fin_cases i
    · rfl
    · change (-a + Real.sqrt (staticWeylDiscriminant S hgap p))/2=b
      rw [hs]; linarith
    · change (-a - Real.sqrt (staticWeylDiscriminant S hgap p))/2=c
      rw [hs]; linarith
  refine ⟨E, ?_⟩
  rw [hval]
  exact ⟨ha,hba,hcb,hsum,hD,hA,hg,hE⟩

theorem staticWeylDiscriminant_nonneg (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) :
    0 ≤ staticWeylDiscriminant S hgap p := by
  obtain ⟨_,_,_,_,_,hD,_,_,_⟩ := staticWeylValues_eigenbasis S hgap p
  rw [hD]
  positivity

theorem staticWeylDiscriminant_smooth (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    ContMDiff I3 𝓘(ℝ,ℝ) ∞ (staticWeylDiscriminant S hgap) := by
  intro p
  have ha := staticWeylLargest_smooth S hgap p
  have hA := staticWeylCubicA_smooth S p
  change ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => 4*staticWeylCubicA S q -
    3*(staticWeylLargest S hgap q)^2) p
  simp only [pow_two]
  exact (contMDiffAt_const.mul hA).sub (contMDiffAt_const.mul (ha.mul ha))

theorem staticWeylValues_continuous (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (i : Fin 3) :
    Continuous (fun p => staticWeylValues S hgap p i) := by
  have ha := (staticWeylLargest_smooth S hgap).continuous
  have hd := Real.continuous_sqrt.comp (staticWeylDiscriminant_smooth S hgap).continuous
  fin_cases i
  · exact ha
  · exact (ha.neg.add hd).div_const 2
  · exact (ha.neg.sub hd).div_const 2

def staticWeylStrictSet (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : Set M :=
  {p | 0 < staticWeylDiscriminant S hgap p}

def staticWeylRepeatedOpenSet (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : Set M :=
  interior {p | staticWeylDiscriminant S hgap p = 0}

theorem staticWeylStrictSet_open (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : IsOpen (staticWeylStrictSet S hgap) :=
  isOpen_Ioi.preimage (staticWeylDiscriminant_smooth S hgap).continuous

theorem staticWeylRepeatedOpenSet_open (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) : IsOpen (staticWeylRepeatedOpenSet S hgap) :=
  isOpen_interior

theorem staticWeyl_regular_dense (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) :
    Dense (staticWeylStrictSet S hgap ∪ staticWeylRepeatedOpenSet S hgap) := by
  have h : staticWeylStrictSet S hgap = {p | staticWeylDiscriminant S hgap p = 0}ᶜ := by
    ext p
    change 0 < staticWeylDiscriminant S hgap p ↔ staticWeylDiscriminant S hgap p ≠ 0
    exact ⟨fun h => h.ne', fun h => lt_of_le_of_ne (staticWeylDiscriminant_nonneg S hgap p) h.symm⟩
  rw [h, staticWeylRepeatedOpenSet]
  rw [dense_iff_closure_eq, closure_union, closure_compl]
  apply eq_univ_of_univ_subset
  intro p _
  by_cases hp : p ∈ interior {p | staticWeylDiscriminant S hgap p = 0}
  · exact Or.inr (subset_closure hp)
  · exact Or.inl hp

theorem staticWeylValues_smoothAt_strict (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p ∈ staticWeylStrictSet S hgap)
    (i : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => staticWeylValues S hgap q i) p := by
  have ha := staticWeylLargest_smooth S hgap p
  have hd : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q =>
      Real.sqrt (staticWeylDiscriminant S hgap q)) p :=
    (Real.contDiffAt_sqrt (show 0 < staticWeylDiscriminant S hgap p from hp).ne').contMDiffAt.comp p
      (staticWeylDiscriminant_smooth S hgap p)
  fin_cases i
  · exact ha
  · exact (ha.neg.add hd).div_const 2
  · exact (ha.neg.sub hd).div_const 2

theorem staticWeylValues_smoothAt_repeated (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) {p : M} (hp : p ∈ staticWeylRepeatedOpenSet S hgap)
    (i : Fin 3) : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q => staticWeylValues S hgap q i) p := by
  have ha := staticWeylLargest_smooth S hgap p
  have hs : ContMDiffAt I3 𝓘(ℝ,ℝ) ∞ (fun q =>
      Real.sqrt (staticWeylDiscriminant S hgap q)) p := by
    apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(staticWeylRepeatedOpenSet_open S hgap).mem_nhds hp] with q hq
    have hq' : q ∈ {q | staticWeylDiscriminant S hgap q = 0} := interior_subset hq
    exact (congrArg Real.sqrt hq').trans Real.sqrt_zero
  fin_cases i
  · exact ha
  · exact (ha.neg.add hs).div_const 2
  · exact (ha.neg.sub hs).div_const 2

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
