/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentFixedSpinPhysical
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

/-! # The three actual mass-level branches

Compact inverse continuity gives the coalescing endpoint values.
At every strictly subextremal mass level the true signed horizon area
derivative is nonzero, giving smooth selected inverse branches.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

private theorem continuousOn_compact_inverse {K V : Set ℝ} {f g : ℝ→ℝ}
    (hK : IsCompact K) (hf : ContinuousOn f K) (hinj : InjOn f K)
    (hmem : MapsTo g V K) (heq : ∀v∈V,f (g v)=v) :
    ContinuousOn g V := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let F : K→ℝ := fun x=>f x
  let G : V→K := fun y=>⟨g y,hmem y.2⟩
  have hF : Continuous F := continuousOn_iff_continuous_domRestrict.mp hf
  have hi : Function.Injective F := fun x y h=>Subtype.ext (hinj x.2 y.2 h)
  have he := hF.isClosedEmbedding hi
  have hcomp : Continuous (F∘G) := by
    have e : F∘G = fun y : V => (y:ℝ) := funext (fun y=>heq y y.2)
    rw [e]
    exact continuous_subtype_val
  have hg : Continuous G := he.isEmbedding.isInducing.continuous_iff.mpr hcomp
  exact continuousOn_iff_continuous_domRestrict.mpr (continuous_subtype_val.comp hg)

private theorem smooth_inverse_at {f g : ℝ→ℝ} {y d : ℝ}
    (hf : ContDiffAt ℝ ∞ f (g y)) (hd : HasDerivAt f d (g y)) (hne : d≠0)
    (hg : ContinuousAt g y) (h0 : f (g y)=y) (heq : ∀ᶠ v in 𝓝 y,f (g v)=v) :
    ContDiffAt ℝ ∞ g y ∧ HasDerivAt g d⁻¹ y := by
  let e := hf.toOpenPartialHomeomorph f (hd.hasFDerivAt_equiv hne) (by simp)
  have hx : g y∈e.source := hf.mem_toOpenPartialHomeomorph_source
    (hd.hasFDerivAt_equiv hne) (by simp)
  let inv := hf.localInverse (hd.hasFDerivAt_equiv hne) (by simp)
  have hsi : ContDiffAt ℝ ∞ inv (f (g y)) := hf.to_localInverse (hd.hasFDerivAt_equiv hne) (by simp)
  have hs : ContDiffAt ℝ ∞ inv y := by
    rw [h0] at hsi
    exact hsi
  have hnear : ∀ᶠ v in 𝓝 y,g v∈e.source := hg.tendsto (e.open_source.mem_nhds hx)
  have ev : g =ᶠ[𝓝 y] hf.localInverse (hd.hasFDerivAt_equiv hne) (by simp) := by
    filter_upwards [hnear,heq] with v hv hv'
    change g v=e.symm v
    calc
      g v = e.symm (f (g v)) := (e.left_inv hv).symm
      _ = e.symm v := congrArg e.symm hv'
  exact ⟨hs.congr_of_eventuallyEq ev,HasDerivAt.of_local_left_inverse hg hd hne heq⟩

namespace FixedSpinAreaLevels
variable {Λ J : ℝ} (K : FixedSpinAreaLevels Λ J)
local notation "H" => fixedSpinAreaMassSq Λ J
local notation "D" => fixedSpinAreaMassRate Λ J

def massInterval : Set ℝ := Icc (H K.c) (H K.n)
def interiorMassInterval : Set ℝ := Ioo (H K.c) (H K.n)

structure MassBranches where
  lo : ℝ
  lo_mem : lo∈Ioo 0 K.c
  lo_mass : H K.n<H lo
  inner : ℝ→ℝ
  black : ℝ→ℝ
  cosm : ℝ→ℝ
  inner_mem : MapsTo inner K.massInterval (Icc lo K.c)
  black_mem : MapsTo black K.massInterval (Icc K.c K.n)
  cosm_mem : MapsTo cosm K.massInterval (Icc K.n (3/Λ))
  inner_eq : ∀v∈K.massInterval,H (inner v)=v
  black_eq : ∀v∈K.massInterval,H (black v)=v
  cosm_eq : ∀v∈K.massInterval,H (cosm v)=v

theorem massBranches_exists : Nonempty K.MassBranches := by
  obtain ⟨lo,hlo,hm,hb⟩:=K.area_branches_exists
  have he (v:ℝ) : ∃u b c : ℝ,v∈K.massInterval→
      (u∈Icc lo K.c ∧ H u=v) ∧ (b∈Icc K.c K.n ∧ H b=v) ∧
        (c∈Icc K.n (3/Λ) ∧ H c=v) := by
    by_cases hv : v∈K.massInterval
    · obtain ⟨⟨u,hu,_⟩,⟨b,hb,_⟩,⟨c,hc,_⟩⟩:=hb v hv
      exact ⟨u,b,c,fun _=>⟨hu,hb,hc⟩⟩
    · exact ⟨0,0,0,fun h=>False.elim (hv h)⟩
  choose u b c h using he
  exact ⟨⟨lo,hlo,hm,u,b,c,fun v hv=>(h v hv).1.1,
    fun v hv=>(h v hv).2.1.1,fun v hv=>(h v hv).2.2.1,
    fun v hv=>(h v hv).1.2,fun v hv=>(h v hv).2.1.2,fun v hv=>(h v hv).2.2.2⟩⟩

theorem mass_pos {v : ℝ} (hv : v∈K.massInterval) : 0<v := K.mass_levels.1.trans_le hv.1

namespace MassBranches
variable {K} (B : K.MassBranches)

theorem inner_continuous : ContinuousOn B.inner K.massInterval :=
  continuousOn_compact_inverse isCompact_Icc
    ((fixedSpinAreaMassSq_smooth Λ J).continuousOn.mono (fun _ hx=>B.lo_mem.1.trans_le hx.1))
    (K.H_inner_anti.injOn.mono (show Icc B.lo K.c ⊆ Ioc 0 K.c from fun _ hx=>⟨B.lo_mem.1.trans_le hx.1,hx.2⟩))
    B.inner_mem B.inner_eq

theorem black_continuous : ContinuousOn B.black K.massInterval :=
  continuousOn_compact_inverse isCompact_Icc
    ((fixedSpinAreaMassSq_smooth Λ J).continuousOn.mono (fun _ hx=>K.c_pos.trans_le hx.1))
    K.H_blackHole_mono.injOn B.black_mem B.black_eq

theorem cosm_continuous : ContinuousOn B.cosm K.massInterval :=
  continuousOn_compact_inverse isCompact_Icc
    ((fixedSpinAreaMassSq_smooth Λ J).continuousOn.mono (fun _ hx=>K.n_pos.trans_le hx.1))
    K.H_cosmological_anti.injOn B.cosm_mem B.cosm_eq

theorem inner_mem_open {v : ℝ} (hv : v∈K.interiorMassInterval) :
    B.inner v∈Ioo 0 K.c := by
  have h := B.inner_mem (Ioo_subset_Icc_self hv)
  refine ⟨B.lo_mem.1.trans_le h.1,lt_of_le_of_ne h.2 ?_⟩
  intro e
  have he := B.inner_eq _ (Ioo_subset_Icc_self hv)
  rw [e] at he
  exact hv.1.ne he

theorem black_mem_open {v : ℝ} (hv : v∈K.interiorMassInterval) :
    B.black v∈Ioo K.c K.n := by
  have h := B.black_mem (Ioo_subset_Icc_self hv)
  have e := B.black_eq _ (Ioo_subset_Icc_self hv)
  refine ⟨lt_of_le_of_ne h.1 ?_,lt_of_le_of_ne h.2 ?_⟩
  · intro h'
    rw [←h'] at e
    exact hv.1.ne e
  · intro h'
    rw [h'] at e
    exact hv.2.ne e.symm

theorem cosm_mem_open {v : ℝ} (hv : v∈K.interiorMassInterval) :
    B.cosm v∈Ioo K.n (3/Λ) := by
  have h := B.cosm_mem (Ioo_subset_Icc_self hv)
  have e := B.cosm_eq _ (Ioo_subset_Icc_self hv)
  refine ⟨lt_of_le_of_ne h.1 ?_,lt_of_le_of_ne h.2 ?_⟩
  · intro h'
    rw [←h'] at e
    exact hv.2.ne e.symm
  · intro h'
    rw [h',fixedSpinAreaMassSq_end K.lambdaPos] at e
    have hpos:=K.mass_levels.1.trans hv.1
    exact hpos.ne' e.symm

theorem inner_smooth_at {v : ℝ} (hv : v∈K.interiorMassInterval) :
    ContDiffAt ℝ ∞ B.inner v ∧
      HasDerivAt B.inner (D (B.inner v))⁻¹ v := by
  have hn := B.inner_mem_open hv
  have hmem : Ioo (H K.c) (H K.n) ∈ 𝓝 v := isOpen_Ioo.mem_nhds hv
  exact smooth_inverse_at
    ((fixedSpinAreaMassSq_smooth Λ J).contDiffAt (Ioi_mem_nhds hn.1))
    (fixedSpinAreaMassSq_derivative Λ J hn.1.ne') (K.rate_neg_inner hn).ne
    (B.inner_continuous.continuousAt (mem_of_superset hmem Ioo_subset_Icc_self))
    (B.inner_eq _ (Ioo_subset_Icc_self hv)) ((show ∀ᶠ x in 𝓝 v, x∈Ioo (H K.c) (H K.n) from hmem).mono (fun x hx=>B.inner_eq _ (Ioo_subset_Icc_self hx)))

theorem black_smooth_at {v : ℝ} (hv : v∈K.interiorMassInterval) :
    ContDiffAt ℝ ∞ B.black v ∧
      HasDerivAt B.black (D (B.black v))⁻¹ v := by
  have hn := B.black_mem_open hv
  have h0 := K.c_pos.trans hn.1
  have hmem : Ioo (H K.c) (H K.n) ∈ 𝓝 v := isOpen_Ioo.mem_nhds hv
  exact smooth_inverse_at
    ((fixedSpinAreaMassSq_smooth Λ J).contDiffAt (Ioi_mem_nhds h0))
    (fixedSpinAreaMassSq_derivative Λ J h0.ne') (K.rate_pos_blackHole hn).ne'
    (B.black_continuous.continuousAt (mem_of_superset hmem Ioo_subset_Icc_self))
    (B.black_eq _ (Ioo_subset_Icc_self hv)) ((show ∀ᶠ x in 𝓝 v, x∈Ioo (H K.c) (H K.n) from hmem).mono (fun x hx=>B.black_eq _ (Ioo_subset_Icc_self hx)))

theorem cosm_smooth_at {v : ℝ} (hv : v∈K.interiorMassInterval) :
    ContDiffAt ℝ ∞ B.cosm v ∧
      HasDerivAt B.cosm (D (B.cosm v))⁻¹ v := by
  have hn := B.cosm_mem_open hv
  have h0 := K.n_pos.trans hn.1
  have hmem : Ioo (H K.c) (H K.n) ∈ 𝓝 v := isOpen_Ioo.mem_nhds hv
  exact smooth_inverse_at
    ((fixedSpinAreaMassSq_smooth Λ J).contDiffAt (Ioi_mem_nhds h0))
    (fixedSpinAreaMassSq_derivative Λ J h0.ne') (K.rate_neg_cosmological hn).ne
    (B.cosm_continuous.continuousAt (mem_of_superset hmem Ioo_subset_Icc_self))
    (B.cosm_eq _ (Ioo_subset_Icc_self hv)) ((show ∀ᶠ x in 𝓝 v, x∈Ioo (H K.c) (H K.n) from hmem).mono (fun x hx=>B.cosm_eq _ (Ioo_subset_Icc_self hx)))

theorem endpoint_c_inner : B.inner (H K.c)=K.c := by
  have hv : H K.c∈K.massInterval := ⟨le_rfl,K.mass_levels.2.le⟩
  have hm:=B.inner_mem hv
  exact K.H_inner_anti.injOn ⟨B.lo_mem.1.trans_le hm.1,hm.2⟩
    ⟨K.c_pos,le_rfl⟩ (B.inner_eq _ hv)

theorem endpoint_c_black : B.black (H K.c)=K.c := by
  have hv : H K.c∈K.massInterval := ⟨le_rfl,K.mass_levels.2.le⟩
  exact K.H_blackHole_mono.injOn (B.black_mem hv) ⟨le_rfl,K.c_lt_n.le⟩ (B.black_eq _ hv)

theorem endpoint_n_black : B.black (H K.n)=K.n := by
  have hv : H K.n∈K.massInterval := ⟨K.mass_levels.2.le,le_rfl⟩
  exact K.H_blackHole_mono.injOn (B.black_mem hv) ⟨K.c_lt_n.le,le_rfl⟩ (B.black_eq _ hv)

theorem endpoint_n_cosm : B.cosm (H K.n)=K.n := by
  have hv : H K.n∈K.massInterval := ⟨K.mass_levels.2.le,le_rfl⟩
  exact K.H_cosmological_anti.injOn (B.cosm_mem hv) ⟨le_rfl,K.n_lt_end.le⟩ (B.cosm_eq _ hv)

theorem areas_physical {v : ℝ} (hv : v∈K.massInterval) :
    B.inner v∈Ioo 0 (3/Λ) ∧ B.black v∈Ioo 0 (3/Λ) ∧ B.cosm v∈Ioo 0 (3/Λ) := by
  have hi:=B.inner_mem hv
  have hb:=B.black_mem hv
  have hc:=B.cosm_mem hv
  refine ⟨⟨B.lo_mem.1.trans_le hi.1,hi.2.trans_lt (K.c_lt_n.trans K.n_lt_end)⟩,
    ⟨K.c_pos.trans_le hb.1,hb.2.trans_lt K.n_lt_end⟩,⟨K.n_pos.trans_le hc.1,lt_of_le_of_ne hc.2 ?_⟩⟩
  intro e
  have he:=B.cosm_eq _ hv
  rw [e,fixedSpinAreaMassSq_end K.lambdaPos] at he
  exact (K.mass_pos hv).ne' he.symm

def innerRadius (v:ℝ) : ℝ := fixedSpinRadius Λ (sqrt v) (B.inner v)
def blackRadius (v:ℝ) : ℝ := fixedSpinRadius Λ (sqrt v) (B.black v)
def cosmRadius (v:ℝ) : ℝ := fixedSpinRadius Λ (sqrt v) (B.cosm v)

theorem radii_continuous : ContinuousOn B.innerRadius K.massInterval ∧
    ContinuousOn B.blackRadius K.massInterval ∧ ContinuousOn B.cosmRadius K.massInterval := by
  have hp : ∀v∈K.massInterval,2*sqrt v≠0 := fun v hv=>mul_ne_zero (by norm_num) (sqrt_pos.mpr (K.mass_pos hv)).ne'
  have hs : ContinuousOn (fun v:ℝ=>2*sqrt v) K.massInterval :=
    (continuous_const.mul continuous_sqrt).continuousOn
  have mk (f:ℝ→ℝ) (hf:ContinuousOn f K.massInterval) :
      ContinuousOn (fun v=>fixedSpinRadius Λ (sqrt v) (f v)) K.massInterval :=
    (hf.mul (continuousOn_const.sub (continuousOn_const.mul hf))).div hs hp
  exact ⟨mk _ B.inner_continuous,mk _ B.black_continuous,mk _ B.cosm_continuous⟩

theorem radii_smooth_at {v : ℝ} (hv : v∈K.interiorMassInterval) :
    ContDiffAt ℝ ∞ B.innerRadius v ∧ ContDiffAt ℝ ∞ B.blackRadius v ∧
      ContDiffAt ℝ ∞ B.cosmRadius v := by
  have hv0:=K.mass_pos (Ioo_subset_Icc_self hv)
  have hs : ContDiffAt ℝ ∞ (fun v:ℝ=>2*sqrt v) v :=
    contDiffAt_const.mul (Real.contDiffAt_sqrt hv0.ne')
  have mk (f:ℝ→ℝ) (hf:ContDiffAt ℝ ∞ f v) :
      ContDiffAt ℝ ∞ (fun v=>fixedSpinRadius Λ (sqrt v) (f v)) v :=
    (hf.mul (contDiffAt_const.sub (contDiffAt_const.mul hf))).div hs
      (mul_ne_zero (by norm_num) (sqrt_pos.mpr hv0).ne')
  exact ⟨mk _ (B.inner_smooth_at hv).1,mk _ (B.black_smooth_at hv).1,mk _ (B.cosm_smooth_at hv).1⟩

theorem actual_model_at {v : ℝ} (hv : v∈K.interiorMassInterval) :
    ∃P : SubextremalKerrDeSitterParams,
      P.Λ=Λ ∧ P.M=fixedSpinMass Λ J (sqrt v) ∧ P.a=fixedSpinAngular J (sqrt v) ∧
      P.r_m=B.innerRadius v ∧ P.r_b=B.blackRadius v ∧ P.r_c=B.cosmRadius v ∧
      P.komarAngularMomentum=J ∧ physicalHorizonArea P P.r_b=B.black v ∧
      physicalHorizonArea P P.r_c=B.cosm v := by
  have hvc : v∈K.massInterval := Ioo_subset_Icc_self hv
  have hp := K.mass_pos hvc
  have hp' := sqrt_pos.mpr hp
  have hs := sq_sqrt hp.le
  have hi := B.inner_mem_open hv
  have hb := B.black_mem_open hv
  have hc := B.cosm_mem_open hv
  obtain ⟨hphys,hphysb,hphysc⟩:=B.areas_physical hvc
  exact fixedSpinArea_triple_model K.lambdaPos hp' hphys hphysb hphysc
    (hi.2.trans hb.1) (hb.2.trans hc.1)
    (by rw [hs]; exact B.inner_eq _ hvc) (by rw [hs]; exact B.black_eq _ hvc)
    (by rw [hs]; exact B.cosm_eq _ hvc)

end MassBranches
end FixedSpinAreaLevels
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
