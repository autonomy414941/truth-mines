/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeDilationMetric5
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostFlatQuotients5
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public noncomputable section

open Filter Finset Function Set Matrix
open scoped ContDiff InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing

/-- In the profile, the time coordinate is deliberately not divided
by h. The actual dilation metric is obtained by precomposing this
jointly smooth profile with the time dilation. -/
def nativeDilationProfilePoint5 (S : CompactT2HorizonShell3) (h : ℝ) (x : Vec5) : Vec5 :=
  embed4_5 (x 0) (nativeDilation4 S h (proj4 x))

def nativeDilationParamDomain5 (S : CompactT2HorizonShell3) : Set (ℝ×Vec5) :=
  Ioo (-1:ℝ) 1 ×ˢ S.collarDomain5

lemma nativeDilationParamDomain_open5 (S : CompactT2HorizonShell3) :
    IsOpen (nativeDilationParamDomain5 S) :=
  isOpen_Ioo.prod S.isOpen_collarDomain5

lemma nativeDilation4_joint_smooth5 (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec4=>nativeDilation4 S p.1 p.2)
      (Ioo (-1:ℝ) 1 ×ˢ S.U_shell) := by
  unfold nativeDilation4
  exact contDiffOn_snd.add (((contDiffOn_fst.sub contDiffOn_const).mul
    (S.smooth_r.comp contDiffOn_snd fun _ hp=>hp.2)).smul
    (S.contDiffOn_gradR4.comp contDiffOn_snd fun _ hp=>hp.2))

lemma nativeDilationParamPoint_maps5 (S : CompactT2HorizonShell3) :
    MapsTo (fun p : ℝ×Vec5=>nativeDilationProfilePoint5 S p.1 p.2)
       (nativeDilationParamDomain5 S) S.collarDomain5 := by
  intro p hp
  change proj4 (nativeDilationProfilePoint5 S p.1 p.2)∈S.U_shell
  unfold nativeDilationProfilePoint5
  rw [proj4_embed4_5]
  exact nativeDilation4_maps S (abs_lt.mpr hp.1).le hp.2

lemma nativeDilationParamPoint_smooth5 (S : CompactT2HorizonShell3) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>nativeDilationProfilePoint5 S p.1 p.2)
      (nativeDilationParamDomain5 S) := by
  unfold nativeDilationProfilePoint5
  exact contDiff_embed4_5.comp_contDiffOn (((proj5CLM 0).contDiff.comp_contDiffOn contDiffOn_snd).prodMk
    ((nativeDilation4_joint_smooth5 S).comp
      (contDiffOn_fst.prodMk (contDiff_proj4.comp_contDiffOn contDiffOn_snd))
      fun p hp=>⟨hp.1,hp.2⟩))

lemma nativeDilation4_deriv_explicit5 (S : CompactT2HorizonShell3) (h : ℝ)
    {X : Vec4} (hx : X∈S.U_shell) (w : Vec4) :
    fderiv ℝ (nativeDilation4 S h) X w=
      w+(h-1) • fderiv ℝ (fun Y=>S.r_fn Y • S.gradR4 Y) X w := by
  have hf := (((S.smooth_r.smul S.contDiffOn_gradR4).contDiffAt
    (S.isOpen_shell.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
  have hd := (hasFDerivAt_id X).add (hf.const_smul (h-1))
  have hfun : nativeDilation4 S h=fun Y=>Y+(h-1) • (S.r_fn Y • S.gradR4 Y) := by
    funext Y; unfold nativeDilation4; rw [smul_smul]
  change HasFDerivAt (fun Y=>Y+(h-1) • (S.r_fn Y • S.gradR4 Y))
    (ContinuousLinearMap.id ℝ Vec4+(h-1) • fderiv ℝ (fun Y=>S.r_fn Y • S.gradR4 Y) X) X at hd
  rw [hfun,hd.fderiv]
  rfl

lemma nativeDilationSpatialDerivative_joint_smooth5 (S : CompactT2HorizonShell3) (w : Vec5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>nativeDilationSpatialDerivative5 S p.1 p.2 w)
      (nativeDilationParamDomain5 S) := by
  have hF : ContDiffOn ℝ (⊤ : ℕ∞)
      (fderiv ℝ (fun Y=>S.r_fn Y • S.gradR4 Y)) S.U_shell :=
    (S.smooth_r.smul S.contDiffOn_gradR4).fderiv_of_isOpen S.isOpen_shell (by simp)
  have hX : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>proj4 p.2) (nativeDilationParamDomain5 S) :=
    contDiff_proj4.comp_contDiffOn contDiffOn_snd
  apply (contDiffOn_const.add ((contDiffOn_fst.sub contDiffOn_const).smul
    ((hF.comp hX (fun _ hp=>hp.2)).clm_apply contDiffOn_const))).congr
  intro p hp
  exact nativeDilation4_deriv_explicit5 S p.1 hp.2 (proj4 w)

lemma nativeDilationTangent_joint_smooth5 (S : CompactT2HorizonShell3) (w : Vec5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>nativeDilationTangent5 S p.1 p.2 w)
      (nativeDilationParamDomain5 S) := by
  have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>nativeDilation4 S p.1 (proj4 p.2))
      (nativeDilationParamDomain5 S) :=
    (nativeDilation4_joint_smooth5 S).comp
      (contDiffOn_fst.prodMk (contDiff_proj4.comp_contDiffOn contDiffOn_snd))
      fun _ h=>⟨h.1,h.2⟩
  have hm : MapsTo (fun p : ℝ×Vec5=>nativeDilation4 S p.1 (proj4 p.2))
      (nativeDilationParamDomain5 S) S.U_shell := fun _ h=>
      nativeDilation4_maps S (abs_lt.mpr h.1).le h.2
  unfold nativeDilationTangent5
  simp_rw [←tangentProj4CLM_apply]
  exact ((tangentProj4CLM_smooth S).comp hp hm).clm_apply (nativeDilationSpatialDerivative_joint_smooth5 S w)

/-- The pulled metric, after the exact cancellation of the scale
singularities, expressed in the time-undilated profile. -/
def nativeDilationProfilePair5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (h : ℝ) (x u v : Vec5) : ℝ :=
  let y:=nativeDilationProfilePoint5 S h x
  let U:=nativeDilationTangent5 S h x u
  let V:=nativeDilationTangent5 S h x v
  u 0*v 0*(calR5 S g x)^2*A y+
  u 0*(calR5 S g x*boostMixedCoeff5 B y (embed4_5 0 (nativeDilationSpatialDerivative5 S h x v))+
    ⟪S.gradR4 (proj4 x),proj4 v⟫_ℝ)+
  v 0*(calR5 S g x*boostMixedCoeff5 B y (embed4_5 0 (nativeDilationSpatialDerivative5 S h x u))+
    ⟪S.gradR4 (proj4 x),proj4 u⟫_ℝ)+
  bilinForm5 (g y) (embed4_5 0 U) (embed4_5 0 V)

def nativeDilationProfileMetric5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (A : Vec5→ℝ) (B : Fin 4→Vec5→ℝ) (h : ℝ) (x : Vec5) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun i j=>nativeDilationProfilePair5 S g A B h x (basisVec5 i) (basisVec5 j)

def nativeTimeScale5 (h : ℝ) (x : Vec5) : Vec5 :=
  embed4_5 (x 0/h) (proj4 x)

lemma nativeDilationProfilePair_eq5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ∀ z∈S.collarDomain5,g z 0 0=(calR5 S g z)^2*A z)
    (hB : ∀ i z,z∈S.collarDomain5→
      bilinForm5 (g z) (horizonNullGen5 z) (boostTangentVec5 S i z)=calR5 S g z*B i z)
    {h : ℝ} (hh : |h|≤1) (hn : h≠0) {x : Vec5} (hx : x∈S.collarDomain5) (u v : Vec5) :
    bilinForm5 (pullbackSym2_5 (nativeBoostDilation5 S h) g x) u v=
      nativeDilationProfilePair5 S g A B h (nativeTimeScale5 h x) u v := by
  rw [nativeBoostDilation5_metric_eq D hA hB hh hn hx]
  unfold nativeDilationProfilePair5 nativeDilationProfilePoint5 nativeTimeScale5
  simp only [proj4_embed4_5,embed4_5_zero]
  unfold nativeDilationTangent5 nativeDilationSpatialDerivative5 calR5 nativeBoostDilation5
  simp only [proj4_embed4_5]

/-- Joint smoothness of the entire undilated coefficient profile across
h=0. All evaluations occur in the genuine collar domain. -/
theorem nativeDilationProfilePair_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂)
    {A : Vec5→ℝ} {B : Fin 4→Vec5→ℝ}
    (hA : ContDiffOn ℝ (⊤ : ℕ∞) A S.collarDomain5)
    (hB : ∀ i,ContDiffOn ℝ (⊤ : ℕ∞) (B i) S.collarDomain5) (u v : Vec5) :
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ×Vec5=>nativeDilationProfilePair5 S g A B p.1 p.2 u v)
      (nativeDilationParamDomain5 S) := by
  let V := nativeDilationParamDomain5 S
  let Y := fun p : ℝ×Vec5=>nativeDilationProfilePoint5 S p.1 p.2
  have hY := nativeDilationParamPoint_smooth5 S
  have hm := nativeDilationParamPoint_maps5 S
  have hρ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>calR5 S g p.2) V :=
    (contDiffOn_calR5 D).comp contDiffOn_snd fun _ h=>h.2
  have hR (w : Vec5) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ×Vec5=>⟪S.gradR4 (proj4 p.2),proj4 w⟫_ℝ) V := by
    have hs : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>S.gradR4 (proj4 p.2)) V :=
      S.contDiffOn_gradR4.comp (contDiff_proj4.comp_contDiffOn contDiffOn_snd) fun _ h=>h.2
    exact ContDiffOn.inner ℝ hs contDiffOn_const
  have hM (w : Vec5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>
      boostMixedCoeff5 B (Y p) (embed4_5 0 (nativeDilationSpatialDerivative5 S p.1 p.2 w))) V := by
    unfold boostMixedCoeff5
    simp only [proj4_embed4_5]
    exact ContDiffOn.sum fun i _=>
      ((proj4CLM i).contDiff.comp_contDiffOn (nativeDilationSpatialDerivative_joint_smooth5 S w)).mul
      ((hB i).comp hY hm)
  have hT (w : Vec5) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun p : ℝ×Vec5=>embed4_5 0 (nativeDilationTangent5 S p.1 p.2 w)) V :=
    embedSection_smooth.comp_contDiffOn (nativeDilationTangent_joint_smooth5 S w)
  have hγ : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ×Vec5=>bilinForm5 (g (Y p))
      (embed4_5 0 (nativeDilationTangent5 S p.1 p.2 u))
      (embed4_5 0 (nativeDilationTangent5 S p.1 p.2 v))) V := by
    unfold bilinForm5
    exact ContDiffOn.sum fun i _=>ContDiffOn.sum fun j _=>
      (((D.vacuum.smooth i j).comp hY hm).mul ((proj5CLM i).contDiff.comp_contDiffOn (hT u))).mul
        ((proj5CLM j).contDiff.comp_contDiffOn (hT v))
  unfold nativeDilationProfilePair5
  exact ((((contDiffOn_const.mul (hρ.pow 2)).mul (hA.comp hY hm)).add
    (contDiffOn_const.mul ((hρ.mul (hM v)).add (hR v)))).add
    (contDiffOn_const.mul ((hρ.mul (hM u)).add (hR u)))).add hγ

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
