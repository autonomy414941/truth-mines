/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentSignedLocalGap
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Tactic

/-! # The single signed, smooth physical root curve

The global inverse is applied to |d|. At d=0 the signed local
Nariai split identifies both the level and the midpoint with smooth
functions of the actual signed physical separation. The inner root
has a separate simple-root inverse at the same mass level.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches
variable {Λ J : ℝ} {K : FixedSpinAreaLevels Λ J} (B : K.MassBranches)
local notation "H" => fixedSpinAreaMassSq Λ J

def signedDomain : Set ℝ := Ioo (-B.coldSeparation) B.coldSeparation

theorem signedDomain_zero : 0∈B.signedDomain := ⟨neg_lt_zero.mpr B.coldSeparation_pos,B.coldSeparation_pos⟩

theorem abs_mem_separation {d : ℝ} (hd : d∈B.signedDomain) : |d|∈B.separationInterval :=
  ⟨abs_nonneg _,(abs_lt.mpr hd).le⟩

theorem abs_mem_interiorSeparation {d : ℝ} (hd : d∈B.signedDomain) (hne : d≠0) :
    |d|∈B.interiorSeparationInterval := ⟨abs_pos.mpr hne,abs_lt.mpr hd⟩

/-- The inner root remains simple at the upper level, so its
closed-interval inverse has a true smooth local extension there. -/
theorem inner_extension_at_upper :
    ∃g:ℝ→ℝ,ContDiffAt ℝ ∞ g (H K.n) ∧
      ∀ᶠ v in 𝓝 (H K.n),v∈K.massInterval→g v=B.inner v := by
  let x:=B.inner (H K.n)
  have hn : H K.n∈K.massInterval := ⟨K.mass_levels.2.le,le_rfl⟩
  have hx:=B.inner_mem hn
  have hx0 : 0<x := B.lo_mem.1.trans_le hx.1
  have hxlt : x<K.c := by
    refine lt_of_le_of_ne hx.2 ?_
    intro e
    have he:=B.inner_eq _ hn
    change H x=H K.n at he
    rw [e] at he
    exact K.mass_levels.2.ne he
  have hder := fixedSpinAreaMassSq_derivative Λ J hx0.ne'
  obtain ⟨g,hg0,hg,_,he⟩:=exists_scalar_smooth_localInverse
    ((fixedSpinAreaMassSq_smooth Λ J).contDiffAt (Ioi_mem_nhds hx0))
    hder (K.rate_neg_inner ⟨hx0,hxlt⟩).ne
  have hxe : H x=H K.n:=B.inner_eq _ hn
  rw [hxe] at hg0 hg he
  have hmem : ∀ᶠ v in 𝓝 (H K.n),g v∈Ioo 0 K.c :=
    hg.continuousAt.tendsto (hg0.symm ▸ isOpen_Ioo.mem_nhds (show x∈Ioo 0 K.c from ⟨hx0,hxlt⟩))
  refine ⟨g,hg,?_⟩
  filter_upwards [he,hmem] with v hv hm
  intro hvc
  exact K.H_inner_anti.injOn ⟨hm.1,hm.2.le⟩
    ⟨B.lo_mem.1.trans_le (B.inner_mem hvc).1,(B.inner_mem hvc).2⟩
    (hv.trans (B.inner_eq _ hvc).symm)

namespace SeparationInverse
variable {B} (S : B.SeparationInverse)

def signedLevel (d:ℝ) : ℝ := S.level |d|
def signedMidpoint (d:ℝ) : ℝ := (B.blackRadius (S.signedLevel d)+B.cosmRadius (S.signedLevel d))/2
def signedInner (d:ℝ) : ℝ := B.innerRadius (S.signedLevel d)
def signedPhysicalMass (d:ℝ) : ℝ := sqrt (S.signedLevel d)
def signedAngular (d:ℝ) : ℝ := fixedSpinAngular J (S.signedPhysicalMass d)
def signedKerrMass (d:ℝ) : ℝ := fixedSpinMass Λ J (S.signedPhysicalMass d)

theorem signedLevel_zero : S.signedLevel 0=H K.n := by simp [signedLevel,S.zero_eq]

theorem signedLevel_mem {d : ℝ} (hd : d∈B.signedDomain) : S.signedLevel d∈K.massInterval :=
  S.mem (B.abs_mem_separation hd)

theorem signedLevel_mem_open {d : ℝ} (hd : d∈B.signedDomain) (hne : d≠0) :
    S.signedLevel d∈K.interiorMassInterval := S.interior_mem (B.abs_mem_interiorSeparation hd hne)

theorem signedLevel_midpoint_smooth_zero :
    ContDiffAt ℝ ∞ S.signedLevel 0 ∧ ContDiffAt ℝ ∞ S.signedMidpoint 0 := by
  obtain ⟨N⟩:=K.nariaiSplit_exists
  obtain ⟨τ,hτ0,hτ,hτeq⟩:=N.signedGap_inverse_exists
  have ht : Tendsto τ (𝓝 0) (𝓝 0) := by simpa [hτ0] using hτ.continuousAt.tendsto
  have hmatch := ht.eventually (N.signedGap_matches B)
  have ev : ∀ᶠ d in 𝓝 0,S.signedLevel d=K.localLevel (τ d) ∧
      S.signedMidpoint d=(N.leftRadius (τ d)+N.rightRadius (τ d))/2 := by
    filter_upwards [hτeq,hmatch] with d hd hm
    obtain ⟨hv,hgap,hmid⟩:=hm
    have he : S.signedLevel d=K.localLevel (τ d) := by
      calc
        S.signedLevel d = S.level |N.signedGap (τ d)| := by rw [signedLevel,hd]
        _ = S.level (B.separation (K.localLevel (τ d))) := by rw [hgap]
        _ = _ := S.left_inv hv
    exact ⟨he,by simpa [signedMidpoint,he] using hmid⟩
  have hlev : ContDiffAt ℝ ∞ (fun d=>K.localLevel (τ d)) 0 :=
    K.localLevel_smooth.contDiffAt.comp _ hτ
  have hmid : ContDiffAt ℝ ∞ (fun t=>(N.leftRadius t+N.rightRadius t)/2) (τ 0) := by
    rw [hτ0]
    exact (N.leftRadius_smooth.add N.rightRadius_smooth).div_const 2
  exact ⟨hlev.congr_of_eventuallyEq (ev.mono fun _ hd=>hd.1),
    (hmid.comp 0 hτ).congr_of_eventuallyEq (ev.mono fun _ hd=>hd.2)⟩

theorem signedLevel_smooth_at {d : ℝ} (hd : d∈B.signedDomain) :
    ContDiffAt ℝ ∞ S.signedLevel d := by
  by_cases h : d=0
  · subst d
    exact S.signedLevel_midpoint_smooth_zero.1
  · exact (S.smooth_at (B.abs_mem_interiorSeparation hd h)).1.comp d (contDiffAt_abs h)

theorem signedMidpoint_smooth_at {d : ℝ} (hd : d∈B.signedDomain) :
    ContDiffAt ℝ ∞ S.signedMidpoint d := by
  by_cases h : d=0
  · subst d
    exact S.signedLevel_midpoint_smooth_zero.2
  · have hs := B.radii_smooth_at (S.signedLevel_mem_open hd h)
    exact (((hs.2.1.add hs.2.2).div_const 2).comp d (S.signedLevel_smooth_at hd))

theorem signedInner_smooth_at {d : ℝ} (hd : d∈B.signedDomain) :
    ContDiffAt ℝ ∞ S.signedInner d := by
  by_cases h : d=0
  · subst d
    obtain ⟨g,hg,he⟩:=B.inner_extension_at_upper
    have hs := S.signedLevel_midpoint_smooth_zero.1
    have hnear : Tendsto S.signedLevel (𝓝 0) (𝓝 (H K.n)) := by
      simpa [S.signedLevel_zero] using hs.continuousAt.tendsto
    have hg' : ContDiffAt ℝ ∞ g (S.signedLevel 0) := by rw [S.signedLevel_zero]; exact hg
    have heq : (fun d=>B.inner (S.signedLevel d)) =ᶠ[𝓝 0] fun d=>g (S.signedLevel d) := by
      filter_upwards [hnear.eventually he,(isOpen_Ioo.mem_nhds B.signedDomain_zero :
        B.signedDomain∈𝓝 0)] with d hd hdom
      exact (hd (S.signedLevel_mem hdom)).symm
    have hinner := (hg'.comp 0 hs).congr_of_eventuallyEq heq
    have hm : ContDiffAt ℝ ∞ S.signedPhysicalMass 0 :=
      hs.sqrt (K.mass_pos (S.signedLevel_mem B.signedDomain_zero)).ne'
    have hden : 2*S.signedPhysicalMass 0≠0 :=
      mul_ne_zero (by norm_num) (sqrt_pos.mpr (K.mass_pos (S.signedLevel_mem B.signedDomain_zero))).ne'
    exact (hinner.mul (contDiffAt_const.sub (contDiffAt_const.mul hinner))).div
      (contDiffAt_const.mul hm) hden
  · exact (B.radii_smooth_at (S.signedLevel_mem_open hd h)).1.comp d (S.signedLevel_smooth_at hd)

theorem signedPhysicalMass_pos {d : ℝ} (hd : d∈B.signedDomain) :
    0<S.signedPhysicalMass d := sqrt_pos.mpr (K.mass_pos (S.signedLevel_mem hd))

theorem signedPhysicalMass_smooth_at {d : ℝ} (hd : d∈B.signedDomain) :
    ContDiffAt ℝ ∞ S.signedPhysicalMass d :=
  (S.signedLevel_smooth_at hd).sqrt (K.mass_pos (S.signedLevel_mem hd)).ne'

theorem signedAngular_smooth_at {d : ℝ} (hd : d∈B.signedDomain) :
    ContDiffAt ℝ ∞ S.signedAngular d :=
  contDiffAt_const.div (S.signedPhysicalMass_smooth_at hd) (S.signedPhysicalMass_pos hd).ne'

theorem signedKerrMass_smooth_at {d : ℝ} (hd : d∈B.signedDomain) :
    ContDiffAt ℝ ∞ S.signedKerrMass d := by
  have ha:=S.signedAngular_smooth_at hd
  have hm:=S.signedPhysicalMass_smooth_at hd
  exact hm.mul ((contDiffAt_const.add (contDiffAt_const.mul (ha.pow 2))).pow 2)

theorem signed_curves_smooth :
    ContDiffOn ℝ ∞ S.signedLevel B.signedDomain ∧
    ContDiffOn ℝ ∞ S.signedMidpoint B.signedDomain ∧
    ContDiffOn ℝ ∞ S.signedInner B.signedDomain ∧
    ContDiffOn ℝ ∞ S.signedAngular B.signedDomain ∧
    ContDiffOn ℝ ∞ S.signedKerrMass B.signedDomain :=
  ⟨fun _ hd=>(S.signedLevel_smooth_at hd).contDiffWithinAt,
    fun _ hd=>(S.signedMidpoint_smooth_at hd).contDiffWithinAt,
    fun _ hd=>(S.signedInner_smooth_at hd).contDiffWithinAt,
    fun _ hd=>(S.signedAngular_smooth_at hd).contDiffWithinAt,
    fun _ hd=>(S.signedKerrMass_smooth_at hd).contDiffWithinAt⟩

theorem signed_curves_even (d:ℝ) :
    S.signedLevel (-d)=S.signedLevel d ∧ S.signedMidpoint (-d)=S.signedMidpoint d ∧
      S.signedInner (-d)=S.signedInner d ∧ S.signedAngular (-d)=S.signedAngular d ∧
      S.signedKerrMass (-d)=S.signedKerrMass d := by
  simp [signedLevel,signedMidpoint,signedInner,signedAngular,signedKerrMass,signedPhysicalMass]

theorem radius_pair {d : ℝ} (hd : d∈B.signedDomain) :
    S.signedMidpoint d-|d|=B.blackRadius (S.signedLevel d) ∧
      S.signedMidpoint d+|d|=B.cosmRadius (S.signedLevel d) := by
  have hsep := S.eq _ (B.abs_mem_separation hd)
  change B.separation (S.signedLevel d)=|d| at hsep
  unfold MassBranches.separation at hsep
  unfold signedMidpoint
  constructor <;> linarith

theorem signedInner_pos {d : ℝ} (hd : d∈B.signedDomain) : 0<S.signedInner d :=
  fixedSpinRadius_pos K.lambdaPos (S.signedPhysicalMass_pos hd)
    (B.areas_physical (S.signedLevel_mem hd)).1

theorem signedInner_lt_leftmost {d : ℝ} (hd : d∈B.signedDomain) :
    S.signedInner d<S.signedMidpoint d-|d| := by
  rw [(S.radius_pair hd).1]
  have hv:=S.signedLevel_mem hd
  obtain ⟨hi,hb,hc⟩:=B.areas_physical hv
  have hp:=K.mass_pos hv
  have hr : B.inner (S.signedLevel d)<B.black (S.signedLevel d) := by
    by_cases h:d=0
    · subst d
      rw [S.signedLevel_zero,B.endpoint_n_black]
      exact (B.inner_mem (show H K.n∈K.massInterval from ⟨K.mass_levels.2.le,le_rfl⟩)).2.trans_lt K.c_lt_n
    · have hv' := S.signedLevel_mem_open hd h
      exact (B.inner_mem_open hv').2.trans (B.black_mem_open hv').1
  exact fixedSpinRadius_order K.lambdaPos (sqrt_pos.mpr hp) hi hb
    ((B.inner_eq _ hv).trans (sq_sqrt hp.le).symm)
    ((B.black_eq _ hv).trans (sq_sqrt hp.le).symm) hr

theorem signed_model_at {d : ℝ} (hd : d∈B.signedDomain) (hne : d≠0) :
    ∃ P : SubextremalKerrDeSitterParams, P.Λ=Λ ∧ P.komarAngularMomentum=J ∧
      P.M=S.signedKerrMass d ∧ P.a=S.signedAngular d ∧ P.r_m=S.signedInner d ∧
      P.r_b=S.signedMidpoint d-|d| ∧ P.r_c=S.signedMidpoint d+|d| := by
  obtain ⟨P,hl,hM,ha,hi,hb,hc,hj,_,_⟩:=B.actual_model_at (S.signedLevel_mem_open hd hne)
  exact ⟨P,hl,hj,hM,ha,hi,hb.trans (S.radius_pair hd).1.symm,hc.trans (S.radius_pair hd).2.symm⟩

end SeparationInverse
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization.FixedSpinAreaLevels.MassBranches
end
