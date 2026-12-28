/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingNullDual5

@[expose] public noncomputable section

open Filter Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def clockDomain5 (S : CompactT2HorizonShell3) : Set Vec5 :=
  proj4 ⁻¹' smallerNativeShell S

lemma clockDomain5_open (S : CompactT2HorizonShell3) : IsOpen (clockDomain5 S) :=
  (smallerNativeShell_open S).preimage contDiff_proj4.continuous

lemma clockDomain5_subset (S : CompactT2HorizonShell3) : clockDomain5 S⊆S.collarDomain5 :=
  fun _ hx => hx.1

def clock5 (w : Vec4→ℝ) (Ω₁ Ω₂ : ℝ) (x : Vec5) : ℝ :=
  affineClock w Ω₁ Ω₂ (x 0) (proj4 x)

def clockCovector5 (w : Vec4→ℝ) (Ω₁ Ω₂ : ℝ) (x : Vec5) : Grad5 :=
  fderiv ℝ (clock5 w Ω₁ Ω₂) x

lemma clock5_smooth {S : CompactT2HorizonShell3} {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S)) (Ω₁ Ω₂ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (clock5 w Ω₁ Ω₂) (clockDomain5 S) := by
  have hp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Vec5 => (x 0,proj4 x)) :=
    (proj5CLM 0).contDiff.prodMk contDiff_proj4
  have hm : MapsTo (fun x : Vec5 => (x 0,proj4 x)) (clockDomain5 S) (univ×ˢ smallerNativeShell S) :=
    fun _ hx => ⟨mem_univ _,hx⟩
  exact (affineClock_joint_smooth hw Ω₁ Ω₂).comp hp.contDiffOn hm

lemma clockCovector5_smooth {S : CompactT2HorizonShell3} {w : Vec4→ℝ}
    (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S)) (Ω₁ Ω₂ : ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (clockCovector5 w Ω₁ Ω₂) (clockDomain5 S) :=
  (clock5_smooth hw Ω₁ Ω₂).fderiv_of_isOpen (clockDomain5_open S) (by simp)

lemma clockCovector5_gen {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {w : Vec4→ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q)
    {x : Vec5} (hx : x∈clockDomain5 S) :
    clockCovector5 w Ω₁ Ω₂ x (horizonNullGen5 x)=
      radialConstantA S g (rotT2_4 (-(x 0)*Ω₁) (-(x 0)*Ω₂) (proj4 x)) := by
  let q := proj4 x
  let u := x 0
  let γ := fun t : ℝ => embed4_5 t q
  have hγ0 : γ u=x := embed4_5_proj4 x
  have hγ : HasDerivAt γ (horizonNullGen5 x) u := by
    have he : γ=fun t => embed4_5 0 q+t • basisVec5 0 := by
      funext t
      ext i; fin_cases i <;> simp [γ,embed4_5,mkVec5,basisVec5,EuclideanSpace.single]
    rw [he]
    have h := (hasDerivAt_id u).smul_const (basisVec5 0)
    rw [one_smul] at h
    exact h.const_add (embed4_5 0 q)
  have hd : DifferentiableAt ℝ (clock5 w Ω₁ Ω₂) (γ u) := by
    rw [hγ0]
    exact ((clock5_smooth hw Ω₁ Ω₂).contDiffAt ((clockDomain5_open S).mem_nhds hx)).differentiableAt (by simp)
  have h1 := hd.hasFDerivAt.comp_hasDerivAt u hγ
  rw [hγ0] at h1
  have he : (fun t => clock5 w Ω₁ Ω₂ (γ t))=fun t => affineClock w Ω₁ Ω₂ t q := by
    funext t
    simp [clock5,γ]
  change HasDerivAt (fun t => clock5 w Ω₁ Ω₂ (γ t)) _ u at h1
  rw [he] at h1
  exact h1.unique (affineClock_hasDerivAt hw hwr hwd hx u)

def clockScale (w : Vec4→ℝ) (Ω₁ Ω₂ : ℝ) (x : Vec5) : ℝ :=
  clockCovector5 w Ω₁ Ω₂ x (horizonNullGen5 x)

def nullTransverseCorrection (_S : CompactT2HorizonShell3) (g : Sym2Field5)
    (w : Vec4→ℝ) (Ω₁ Ω₂ : ℝ) (x : Vec5) : ℝ :=
  let cov := clockCovector5 w Ω₁ Ω₂ x
  cov (sharp5 g x cov)/(2*clockScale w Ω₁ Ω₂ x)

/-- Metric-dual construction of the unique null rigging paired with the new
clock and tangent to its complement. The correction is in the old null
normal covector, not an assumed adapted metric. -/
def nullTransverse5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (w : Vec4→ℝ) (Ω₁ Ω₂ : ℝ) (x : Vec5) : Vec5 :=
  sharp5 g x (clockCovector5 w Ω₁ Ω₂ x-
    nullTransverseCorrection S g w Ω₁ Ω₂ x • radialCovector5 S x)

lemma clockScale_pos {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    {w : Vec4→ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q)
    {x : Vec5} (hx : x∈clockDomain5 S) :
    0<clockScale w Ω₁ Ω₂ x := by
  unfold clockScale
  rw [clockCovector5_gen hw hwr hwd hx]
  unfold radialConstantA ambientNormalizedA
  positivity

lemma nullTransverse5_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {w : Vec4→ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q) :
    ContDiffOn ℝ (⊤ : ℕ∞) (nullTransverse5 S g w Ω₁ Ω₂) (clockDomain5 S) := by
  let U := clockDomain5 S
  have hg (i j : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x => g x i j) U :=
    (D.vacuum.smooth i j).mono (clockDomain5_subset S)
  have hn (x : Vec5) (hx : x∈U) : (g x).det≠0 := (D.vacuum.lorentzian x (clockDomain5_subset S hx)).det_neg.ne
  have hcov : ContDiffOn ℝ (⊤ : ℕ∞) (clockCovector5 w Ω₁ Ω₂) U := clockCovector5_smooth hw Ω₁ Ω₂
  have hsh := sharp5_smooth (clockDomain5_open S) hg hn hcov
  have hA : ContDiffOn ℝ (⊤ : ℕ∞) (clockScale w Ω₁ Ω₂) U := hcov.clm_apply contDiffOn_const
  have hcorr : ContDiffOn ℝ (⊤ : ℕ∞) (nullTransverseCorrection S g w Ω₁ Ω₂) U :=
    (hcov.clm_apply hsh).div (contDiffOn_const.mul hA)
      (fun x hx => mul_ne_zero (by norm_num) (clockScale_pos hw hwr hwd hx).ne')
  have hr := (radialCovector5_smooth S).mono (clockDomain5_subset S)
  exact sharp5_smooth (clockDomain5_open S) hg hn (hcov.sub (hcorr.smul hr))

lemma nullTransverse5_properties {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂)
    {w : Vec4→ℝ} (hw : ContDiffOn ℝ (⊤ : ℕ∞) w (smallerNativeShell S))
    (hwr : ∀ q∈smallerNativeShell S, w (retractSection S q)=w q)
    (hwd : ∀ q∈S.crossSectionSet3, ambientDrift Ω₁ Ω₂ w q=1-radialConstantA S g q)
    {x : Vec5} (hx : x∈S.horizonSet5) :
    let N := nullTransverse5 S g w Ω₁ Ω₂ x
    quadForm5 (g x) N=0 ∧ radialCovector5 S x N=clockScale w Ω₁ Ω₂ x ∧
      ∀ V : Vec5, radialCovector5 S x V=0 → bilinForm5 (g x) N V=clockCovector5 w Ω₁ Ω₂ x V := by
  intro N
  let cov := clockCovector5 w Ω₁ Ω₂ x
  let A := clockScale w Ω₁ Ω₂ x
  let B := nullTransverseCorrection S g w Ω₁ Ω₂ x
  have hx' : x∈clockDomain5 S := section_subset_smallerNativeShell S hx
  have hA : A≠0 := (clockScale_pos hw hwr hwd hx').ne'
  have hs := (D.vacuum.lorentzian x hx.1).isSymm
  have hn := (D.vacuum.lorentzian x hx.1).det_neg.ne
  have hpair (V : Vec5) :
      bilinForm5 (g x) N V=cov V-B*radialCovector5 S x V := by
    change bilinForm5 (g x) (sharp5 g x (cov-B • radialCovector5 S x)) V=_
    rw [sharp5_pair hs hn]
    rfl
  have hdrK : radialCovector5 S x (horizonNullGen5 x)=0 := by
    rw [←horizon_null_covector D hx]
    exact D.horizon_generator_null x hx
  have hdrN : radialCovector5 S x N=A := by
    rw [←horizon_null_covector D hx,bilinForm5_symm hs,hpair,hdrK,mul_zero,sub_zero]
    rfl
  have hdrsh : radialCovector5 S x (sharp5 g x cov)=A := by
    rw [←horizon_null_covector D hx,bilinForm5_symm hs,sharp5_pair hs hn]
    rfl
  have hcovN : cov N=cov (sharp5 g x cov)-B*A := by
    rw [←sharp5_pair hs hn cov N,bilinForm5_symm hs,hpair,hdrsh]
  refine ⟨?_,hdrN,?_⟩
  · change bilinForm5 (g x) N N=0
    rw [hpair,hcovN,hdrN]
    change cov (sharp5 g x cov)-cov (sharp5 g x cov)/(2*A)*A-cov (sharp5 g x cov)/(2*A)*A=0
    field_simp
    ring
  · intro V hV
    rw [hpair,hV,mul_zero,sub_zero]

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
