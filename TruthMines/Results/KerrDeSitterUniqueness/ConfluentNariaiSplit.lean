/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.ConfluentSeparationInverse
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Tactic

/-! # Exact quadratic normalization at the Nariai critical area

For the literal rational mass function H the Taylor remainder has an
explicit algebraic form. Its value at the upper critical area is
strictly positive by the already-proved ColdArea critical factor.
A genuine smooth local inverse splits the two coalescing roots.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Filter Real
open scoped ContDiff Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.ModelRealization

/-- The genuine one-dimensional smooth local inverse with its derivative
and actual pointwise inverse equation. -/
theorem exists_scalar_smooth_localInverse {f : ℝ→ℝ} {x d : ℝ}
    (hf : ContDiffAt ℝ ∞ f x) (hd : HasDerivAt f d x) (hne : d≠0) :
    ∃g : ℝ→ℝ, g (f x)=x ∧ ContDiffAt ℝ ∞ g (f x) ∧
      HasDerivAt g d⁻¹ (f x) ∧ ∀ᶠ y in 𝓝 (f x),f (g y)=y := by
  let e := hf.toOpenPartialHomeomorph f (hd.hasFDerivAt_equiv hne) (by simp)
  let g := hf.localInverse (hd.hasFDerivAt_equiv hne) (by simp)
  have he : f x∈e.target := hf.image_mem_toOpenPartialHomeomorph_target
    (hd.hasFDerivAt_equiv hne) (by simp)
  have h0 : g (f x)=x := hf.localInverse_apply_image (hd.hasFDerivAt_equiv hne) (by simp)
  have hg : ContDiffAt ℝ ∞ g (f x) := hf.to_localInverse (hd.hasFDerivAt_equiv hne) (by simp)
  have hinv : ∀ᶠ y in 𝓝 (f x),f (g y)=y := e.eventually_right_inverse he
  refine ⟨g,h0,hg,?_,hinv⟩
  exact HasDerivAt.of_local_left_inverse hg.continuousAt (by rw [h0]; exact hd) hne hinv

namespace FixedSpinAreaLevels
variable {Λ J : ℝ} (K : FixedSpinAreaLevels Λ J)
local notation "H" => fixedSpinAreaMassSq Λ J
local notation "D" => fixedSpinAreaMassRate Λ J

def nariaiRemainder (ρ : ℝ) : ℝ :=
  Λ/6-(Λ/3)^2*(ρ+2*K.n)/4-J^2/(ρ*K.n^2)

theorem nariaiRemainder_identity {ρ : ℝ} (hρ : 0<ρ) :
    H K.n-H ρ=(ρ-K.n)^2*K.nariaiRemainder ρ := by
  have e : H K.n-H ρ= -(ρ-K.n)*D K.n+(ρ-K.n)^2*K.nariaiRemainder ρ := by
    unfold fixedSpinAreaMassSq fixedSpinAreaMassRate nariaiRemainder
    field_simp [hρ.ne',K.n_pos.ne']
    ring
  rw [K.n_rate_zero,mul_zero,zero_add] at e
  exact e

theorem nariaiRemainder_at_critical :
    K.nariaiRemainder K.n= -(3-6*(Λ*K.n)+2*(Λ*K.n)^2)/(12*K.n) := by
  have h := K.n_rate_zero
  unfold fixedSpinAreaMassRate at h
  field_simp [K.n_pos.ne'] at h
  have hj : J^2=K.n^2*(3-Λ*K.n)*(1-Λ*K.n)/12 := by linarith only [h]
  unfold nariaiRemainder
  rw [hj]
  field_simp [K.n_pos.ne']
  ring

theorem nariaiRemainder_pos : 0<K.nariaiRemainder K.n := by
  rw [K.nariaiRemainder_at_critical,ColdArea.critical_factor]
  have h1 : 0<2*(Λ*K.n-ColdArea.criticalArea) := by linarith [K.n_mem.1]
  have h2 : Λ*K.n-(3+sqrt 3)/2<0 := by linarith [K.n_mem.2,Real.sqrt_nonneg 3]
  exact div_pos (neg_pos.mpr (mul_neg_of_pos_of_neg h1 h2)) (by positivity [K.n_pos])

theorem nariaiRemainder_smooth : ContDiffOn ℝ ∞ K.nariaiRemainder (Ioi 0) := by
  unfold nariaiRemainder
  exact (by fun_prop : ContDiff ℝ ∞ (fun ρ:ℝ=>Λ/6-(Λ/3)^2*(ρ+2*K.n)/4)).contDiffOn.sub
    (contDiffOn_const.div (by fun_prop : ContDiff ℝ ∞ (fun ρ:ℝ=>ρ*K.n^2)).contDiffOn
      (fun ρ hρ=>mul_ne_zero (ne_of_gt hρ) (pow_ne_zero 2 K.n_pos.ne')))

def nariaiCoordinate (ρ : ℝ) : ℝ := (ρ-K.n)*sqrt (K.nariaiRemainder ρ)

theorem nariaiCoordinate_zero : K.nariaiCoordinate K.n=0 := by simp [nariaiCoordinate]

theorem nariaiCoordinate_smooth :
    ContDiffAt ℝ ∞ K.nariaiCoordinate K.n := by
  have h := K.nariaiRemainder_smooth.contDiffAt (Ioi_mem_nhds K.n_pos)
  have h1 : ContDiffAt ℝ ∞ (fun x:ℝ=>x-K.n) K.n := by fun_prop
  exact h1.mul (h.sqrt K.nariaiRemainder_pos.ne')

theorem nariaiCoordinate_derivative :
    HasDerivAt K.nariaiCoordinate (sqrt (K.nariaiRemainder K.n)) K.n := by
  have h := K.nariaiRemainder_smooth.contDiffAt (Ioi_mem_nhds K.n_pos)
  have d := ((h.sqrt K.nariaiRemainder_pos.ne').differentiableAt (by simp)).hasDerivAt
  unfold nariaiCoordinate
  simpa using ((hasDerivAt_id K.n).sub_const K.n).fun_mul d

structure NariaiSplit where
  ρ : ℝ→ℝ
  zero : ρ 0=K.n
  smooth : ContDiffAt ℝ ∞ ρ 0
  derivative : HasDerivAt ρ (sqrt (K.nariaiRemainder K.n))⁻¹ 0
  local_data : ∀ᶠ t in 𝓝 0,ρ t∈Ioo K.c (3/Λ) ∧
    0<K.nariaiRemainder (ρ t) ∧ K.nariaiCoordinate (ρ t)=t

theorem nariaiSplit_exists : Nonempty K.NariaiSplit := by
  obtain ⟨g,hg0,hg,hder,he⟩ := exists_scalar_smooth_localInverse
    K.nariaiCoordinate_smooth K.nariaiCoordinate_derivative
    (sqrt_pos.mpr K.nariaiRemainder_pos).ne'
  rw [K.nariaiCoordinate_zero] at hg0 hg hder he
  have hmem : ∀ᶠ t in 𝓝 0,g t∈Ioo K.c (3/Λ) := hg.continuousAt.tendsto
    (hg0.symm ▸ isOpen_Ioo.mem_nhds (show K.n∈Ioo K.c (3/Λ) from ⟨K.c_lt_n,K.n_lt_end⟩))
  have hpos : ∀ᶠ t in 𝓝 0,0<K.nariaiRemainder (g t) := by
    have hcont : ContinuousAt K.nariaiRemainder (g 0) := by
      rw [hg0]
      exact (K.nariaiRemainder_smooth.contDiffAt (Ioi_mem_nhds K.n_pos)).continuousAt
    have hcont' : ContinuousAt (fun t=>K.nariaiRemainder (g t)) 0 := hcont.comp hg.continuousAt
    exact hcont'.tendsto (Ioi_mem_nhds (by rw [hg0]; exact K.nariaiRemainder_pos))
  exact ⟨⟨g,hg0,hg,hder,hmem.and (hpos.and he)⟩⟩

def localLevel (t : ℝ) : ℝ := H K.n-t^2

theorem localLevel_smooth : ContDiff ℝ ∞ K.localLevel := by unfold localLevel; fun_prop

theorem localLevel_derivative_zero : HasDerivAt K.localLevel 0 0 := by
  unfold localLevel
  simpa using ((hasDerivAt_id (0:ℝ)).pow 2).const_sub (H K.n)

theorem localLevel_mem : ∀ᶠ t in 𝓝 0,K.localLevel t∈K.massInterval := by
  have h : ∀ᶠ t in 𝓝 0,H K.c<K.localLevel t :=
    K.localLevel_smooth.continuous.continuousAt.tendsto
      (Ioi_mem_nhds (by simpa [localLevel] using K.mass_levels.2))
  exact h.mono (fun t ht=>⟨ht.le,by unfold localLevel; linarith [sq_nonneg t]⟩)

namespace NariaiSplit
variable {K} (N : K.NariaiSplit)

theorem level_and_sign : ∀ᶠ t in 𝓝 0,
    N.ρ t∈Ioo K.c (3/Λ) ∧ H (N.ρ t)=K.localLevel t ∧
      (0≤t→K.n≤N.ρ t) ∧ (t≤0→N.ρ t≤K.n) := by
  filter_upwards [N.local_data] with t ht
  obtain ⟨hm,hp,he⟩:=ht
  have h := K.nariaiRemainder_identity (K.c_pos.trans hm.1)
  have hs := congrArg (fun y:ℝ=>y^2) he
  unfold nariaiCoordinate at he hs
  rw [mul_pow,sq_sqrt hp.le] at hs
  have hlev : H (N.ρ t)=K.localLevel t := by unfold localLevel; linarith only [h,hs]
  have hr := sqrt_pos.mpr hp
  have e : N.ρ t-K.n=t/sqrt (K.nariaiRemainder (N.ρ t)) :=
    (eq_div_iff hr.ne').mpr he
  exact ⟨hm,hlev,fun ht=>sub_nonneg.mp (e.symm ▸ div_nonneg ht hr.le),
    fun ht=>sub_nonpos.mp (e.symm ▸ div_nonpos_of_nonpos_of_nonneg ht hr.le)⟩

theorem match_mass_branches (B : K.MassBranches) : ∀ᶠ t in 𝓝 0,
    K.localLevel t∈K.massInterval ∧
      (0≤t→N.ρ (-t)=B.black (K.localLevel t) ∧ N.ρ t=B.cosm (K.localLevel t)) ∧
      (t≤0→N.ρ (-t)=B.cosm (K.localLevel t) ∧ N.ρ t=B.black (K.localLevel t)) := by
  have hneg : ContinuousAt (fun t:ℝ=>-t) 0 := continuous_neg.continuousAt
  have hnt : Tendsto (fun t:ℝ=>-t) (𝓝 0) (𝓝 0) := by simpa using hneg.tendsto
  have hn := hnt.eventually N.level_and_sign
  filter_upwards [K.localLevel_mem,N.level_and_sign,hn] with t hv hp hm
  have hlev : K.localLevel (-t)=K.localLevel t := by simp [localLevel]
  rw [hlev] at hm
  refine ⟨hv,?_,?_⟩
  · intro ht
    exact ⟨K.H_blackHole_mono.injOn ⟨hm.1.1.le,(hm.2.2.2 (by linarith))⟩
        (B.black_mem hv) (hm.2.1.trans (B.black_eq _ hv).symm),
      K.H_cosmological_anti.injOn ⟨hp.2.2.1 ht,hp.1.2.le⟩
        (B.cosm_mem hv) (hp.2.1.trans (B.cosm_eq _ hv).symm)⟩
  · intro ht
    exact ⟨K.H_cosmological_anti.injOn ⟨hm.2.2.1 (by linarith),hm.1.2.le⟩
        (B.cosm_mem hv) (hm.2.1.trans (B.cosm_eq _ hv).symm),
      K.H_blackHole_mono.injOn ⟨hp.1.1.le,hp.2.2.2 ht⟩
        (B.black_mem hv) (hp.2.1.trans (B.black_eq _ hv).symm)⟩

end NariaiSplit
end FixedSpinAreaLevels
end TruthMines.Results.KerrDeSitterUniqueness.ModelRealization
end
