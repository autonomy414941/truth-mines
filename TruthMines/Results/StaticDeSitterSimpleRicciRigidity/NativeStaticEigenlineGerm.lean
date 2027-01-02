/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.StaticDeSitterSimpleRicciRigidity.NativeStaticWeylProjector
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Rank-one orthogonal projection and the sign transition of unit eigenline sections -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Bundle
open scoped ContDiff Manifold Topology BigOperators Matrix
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.StaticDeSitterSimpleRicciRigidity
variable {M : Type*} [TopologicalSpace M] [ChartedSpace HalfSpace3 M]
  [IsManifold I3 ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I3 M

theorem staticWeylProjector_fix_eigen (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (u : TangentSpace I3 p)
    (hu : staticWeylSharp S p u = staticWeylLargest S hgap p • u) :
    staticWeylProjector S hgap p u = u := by
  let a := staticWeylLargest S hgap p
  let A := staticWeylCubicA S p
  have hd : 3*a^2-A ≠ 0 := (staticWeylLargest_root S hgap p).2.2.1.ne'
  change ((3*a^2-A)⁻¹ • ((staticWeylSharp S p)^2+a • staticWeylSharp S p +
    (a^2-A) • 1) : TangentSpace I3 p →ₗ[ℝ] TangentSpace I3 p) u = u
  have h2 : ((staticWeylSharp S p)^2) u = (a*a) • u := by
    rw [pow_two, Module.End.mul_apply, show staticWeylSharp S p u = a • u from hu,
      map_smul, show staticWeylSharp S p u = a • u from hu,smul_smul]
  simp only [LinearMap.smul_apply, LinearMap.add_apply, Module.End.one_apply, h2,
    show staticWeylSharp S p u = a • u from hu, smul_smul, ← add_smul]
  rw [show a*a+a*a+(a^2-A) = 3*a^2-A by ring, inv_mul_cancel₀ hd, one_smul]

theorem staticWeylProjector_orthogonal_formula (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (ν u : TangentSpace I3 p)
    (hn : S.g.form p ν ν = 1)
    (he : ∀ v, staticWeyl3 S p ν v = staticWeylLargest S hgap p * S.g.form p ν v) :
    staticWeylProjector S hgap p u = S.g.form p u ν • ν := by
  obtain ⟨b,c,E,hg,_,hP⟩ := staticWeylProjector_eigenbasis S hgap p
  have hp (x : TangentSpace I3 p) : staticWeylProjector S hgap p x =
      S.g.form p x (E 0) • E 0 := by
    have hx : E.repr x 0 = S.g.form p x (E 0) := by
      calc
        _ = ∑ i, E.repr x i * (if i=0 then 1 else 0) := by simp [mul_ite]
        _ = S.g.form p (∑ i, E.repr x i • E i) (E 0) := by
          simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,smul_eq_mul,hg]
        _ = _ := by rw [E.sum_repr]
    calc
      _ = staticWeylProjector S hgap p (∑ i, E.repr x i • E i) :=
        congrArg _ (E.sum_repr x).symm
      _ = E.repr x 0 • E 0 := by
        rw [map_sum]
        simp only [map_smul,hP,smul_ite,smul_zero]
        simp
      _ = _ := by rw [hx]
  let t := S.g.form p ν (E 0)
  have hν : ν = t • E 0 := (staticWeylProjector_fix_eigen S hgap p ν
    ((staticWeylSharp_eigen_iff S p ν _).2 he)).symm.trans (hp ν)
  have ht : t*t=1 := by
    have hh := hn
    rw [hν] at hh
    simpa [map_smul, smul_apply, smul_eq_mul, hg] using hh
  rw [hp,hν]
  simp only [map_smul, smul_eq_mul, smul_smul]
  rw [show (t*S.g.form p u (E 0))*t = S.g.form p u (E 0) by
    calc
      _ = (t*t)*S.g.form p u (E 0) := by ring
      _ = _ := by rw [ht,one_mul]]

theorem staticWeyl_unit_sections_sign (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (ν η : TangentSpace I3 p)
    (hn : S.g.form p ν ν = 1) (hm : S.g.form p η η = 1)
    (he : ∀ v, staticWeyl3 S p ν v = staticWeylLargest S hgap p * S.g.form p ν v)
    (hf : ∀ v, staticWeyl3 S p η v = staticWeylLargest S hgap p * S.g.form p η v) :
    η = ν ∨ η = -ν := by
  have h := (staticWeylProjector_fix_eigen S hgap p η
    ((staticWeylSharp_eigen_iff S p η _).2 hf)).symm.trans
      (staticWeylProjector_orthogonal_formula S hgap p ν η hn he)
  let t := S.g.form p η ν
  change η = t • ν at h
  have ht : t*t=1 := by
    rw [h] at hm
    simpa [map_smul, smul_apply, smul_eq_mul, hn] using hm
  have hzero : (t-1)*(t+1)=0 := by nlinarith
  rcases mul_eq_zero.mp hzero with ht1 | ht1
  · have h1 : t=1 := by linarith
    left
    rw [h,h1,one_smul]
  · have h1 : t = -1 := by linarith
    right
    rw [h,h1,neg_one_smul]

/-- Two actual smooth unit eigenline sections agree on a neighborhood up to
a single constant sign. Pointwise sign choices do not enter derivatives. -/
theorem staticWeyl_unit_sections_eventually_sign (S : CompactOrientedStaticDeSitterTriple M)
    (hgap : HasSimpleLeastRicciSpectrum S) (p : M) (ν η : Fld)
    (hν : ContMDiffAt I3 I3.tangent ∞ (T% ν) p)
    (hη : ContMDiffAt I3 I3.tangent ∞ (T% η) p)
    (hN : ∀ᶠ q in 𝓝 p, S.g.form q (ν q) (ν q)=1 ∧ S.g.form q (η q) (η q)=1 ∧
      (∀ u, staticWeyl3 S q (ν q) u=staticWeylLargest S hgap q*S.g.form q (ν q) u) ∧
      (∀ u, staticWeyl3 S q (η q) u=staticWeylLargest S hgap q*S.g.form q (η q) u)) :
    (∀ᶠ q in 𝓝 p, η q=ν q) ∨ (∀ᶠ q in 𝓝 p, η q= -ν q) := by
  have hpair := (staticMetric_pair_smoothAt S η ν p hη hν).continuousAt
  obtain ⟨hn,hm,he,hf⟩ := hN.self_of_nhds
  rcases staticWeyl_unit_sections_sign S hgap p (ν p) (η p) hn hm he hf with h | h
  · have hpos : 0 < S.g.form p (η p) (ν p) := by rw [h,hn]; norm_num
    have hP : ∀ᶠ q in 𝓝 p, 0 < S.g.form q (η q) (ν q) :=
      hpair.eventually (IsOpen.mem_nhds isOpen_Ioi hpos)
    left
    filter_upwards [hN,hP] with q hq hP
    rcases staticWeyl_unit_sections_sign S hgap q (ν q) (η q) hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 with h | h
    · exact h
    · rw [h,map_neg,neg_apply,hq.1] at hP
      linarith
  · have hneg : S.g.form p (η p) (ν p) < 0 := by
      rw [h,map_neg,neg_apply,hn]; norm_num
    have hP : ∀ᶠ q in 𝓝 p, S.g.form q (η q) (ν q) < 0 :=
      hpair.eventually (IsOpen.mem_nhds isOpen_Iio hneg)
    right
    filter_upwards [hN,hP] with q hq hP
    rcases staticWeyl_unit_sections_sign S hgap q (ν q) (η q) hq.1 hq.2.1 hq.2.2.1 hq.2.2.2 with h | h
    · rw [h,hq.1] at hP
      linarith
    · exact h

end TruthMines.Results.StaticDeSitterSimpleRicciRigidity
