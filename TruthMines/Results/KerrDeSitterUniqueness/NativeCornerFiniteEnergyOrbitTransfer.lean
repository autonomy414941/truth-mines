/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerD0HFiniteEnergy
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerLegendreFiniteEnergy
import all TruthMines.Results.KerrDeSitterUniqueness.NativeLogCornerCutoff
import Mathlib.Tactic

/-! # Transport of finite axial energy to the actual product strip

The known packed unit-window moments are transported by the genuine
measure-preserving coordinate equivalence. The angular boundary has
zero measure. Local smoothness on the open strip suffices for the
ordinary uncentered squared moments on every finite rectangle and the
uniform centered unit-window squared moment used by the weak modes.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter Function MeasureTheory
open scoped Topology ContDiff ENNReal
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.NativeStrip

namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

private theorem orbitRect_integrable_of_unit (f:OrbitPlane→ℝ)
    (h:∀s:ℝ,IntegrableOn f (rect s (s+1) (Real.pi/2))) (a b:ℝ):
    IntegrableOn f (rect a b (Real.pi/2)):=by
  have H(n:ℕ):IntegrableOn f (rect a (a+(n:ℝ)+1) (Real.pi/2)):=by
    induction n with
    | zero=>simpa using h a
    | succ n ih=>
      have E:rect a (a+((n+1:ℕ):ℝ)+1) (Real.pi/2)=
          rect a (a+(n:ℝ)+1) (Real.pi/2)∪
            rect (a+(n:ℝ)+1) ((a+(n:ℝ)+1)+1) (Real.pi/2):=by
        ext p
        simp only [rect,mem_prod,mem_Icc,mem_union,Nat.cast_add,Nat.cast_one]
        constructor
        · rintro ⟨⟨hl,hu⟩,hθ⟩
          rcases le_total p.1 (a+(n:ℝ)+1) with hp|hp
          · exact Or.inl ⟨⟨hl,hp⟩,hθ⟩
          · exact Or.inr ⟨⟨hp,by linarith⟩,hθ⟩
        · rintro (⟨⟨hl,hu⟩,hθ⟩|⟨⟨hl,hu⟩,hθ⟩)
          · exact ⟨⟨hl,by linarith⟩,hθ⟩
          · exact ⟨⟨by linarith [show 0≤(n:ℝ) by positivity],by linarith⟩,hθ⟩
      rw [E]
      exact ih.union (h (a+(n:ℝ)+1))
  obtain ⟨n,hn⟩:=exists_nat_gt (b-a)
  exact (H n).mono_set (fun p hp=>⟨⟨hp.1.1,by linarith [hp.1.2]⟩,hp.2⟩)

/-- True product-strip finite energy from the actual packed unit
windows, with no smoothness or assigned derivative on the boundary. -/
theorem cornerPacked_unit_energy_to_orbit (h:E₂→ℝ){N:ℝ}
    (hs:ContDiffOn ℝ ∞ h (nativeCornerStrip 0 (Real.pi/2)))
    (hm:∀s:ℝ,∃m:ℝ,
      let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>(h z-m)^2) K∧(∫z in K,(h z-m)^2)≤N∧
      IntegrableOn (fun z=>‖planarGradient h z‖^2) K∧(∫z in K,‖planarGradient h z‖^2)≤N):
    let f:=h∘microscopicEuclidean
    ContDiffOn ℝ ∞ f (univ×ˢIoo 0 (Real.pi/2))∧
    (∀a b:ℝ,a<b→IntegrableOn (fun p=>f p^2) (rect a b (Real.pi/2)))∧
    (∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 0 f p^2) (rect a b (Real.pi/2)))∧
    (∀a b:ℝ,a<b→IntegrableOn (fun p=>orbD 1 f p^2) (rect a b (Real.pi/2)))∧
    ∀s:ℝ,∃m:ℝ,(∫p in rect s (s+1) (Real.pi/2),
      (f p-m)^2+(orbD 0 f p)^2+(orbD 1 f p)^2)≤2*N:=by
  intro f
  let U:Set OrbitPlane:=univ×ˢIoo 0 (Real.pi/2)
  have hU:IsOpen U:=isOpen_univ.prod isOpen_Ioo
  have hmap:MapsTo microscopicEuclidean U (nativeCornerStrip 0 (Real.pi/2)):=fun p hp=>hp.2
  have hf:ContDiffOn ℝ ∞ f U:=hs.comp microscopicEuclidean_smooth.contDiffOn hmap
  have hu(s:ℝ):
      IntegrableOn (fun p=>f p^2) (rect s (s+1) (Real.pi/2))∧
      IntegrableOn (fun p=>orbD 0 f p^2) (rect s (s+1) (Real.pi/2))∧
      IntegrableOn (fun p=>orbD 1 f p^2) (rect s (s+1) (Real.pi/2))∧
      ∃m:ℝ,(∫p in rect s (s+1) (Real.pi/2),
        (f p-m)^2+(orbD 0 f p)^2+(orbD 1 f p)^2)≤2*N:=by
    obtain ⟨m,hm0,hm1,hg0,hg1⟩:=hm s
    let R:=rect s (s+1) (Real.pi/2)
    let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
    let μ:Measure OrbitPlane:=volume.restrict R
    have hKR:microscopicEuclidean ⁻¹' K=R:=by
      ext p
      rfl
    have hmi:IntegrableOn (fun p=> (f p-m)^2) R:=by
      have H:IntegrableOn (fun z=>(h z-m)^2) K:=hm0
      rw [microscopicEuclidean_integrableOn,hKR] at H
      exact H
    have hmb:(∫p in R,(f p-m)^2)≤N:=by
      change (∫z in K,(h z-m)^2)≤N at hm1
      rwa [microscopicEuclidean_integral,hKR] at hm1
    have hgi:IntegrableOn (fun p=>‖planarGradient h (microscopicEuclidean p)‖^2) R:=by
      have H:IntegrableOn (fun z=>‖planarGradient h z‖^2) K:=hg0
      rwa [microscopicEuclidean_integrableOn,hKR] at H
    have hgb:(∫p in R,‖planarGradient h (microscopicEuclidean p)‖^2)≤N:=by
      change (∫z in K,‖planarGradient h z‖^2)≤N at hg1
      rwa [microscopicEuclidean_integral,hKR] at hg1
    have hAE:∀ᵐ p ∂μ,p∈U:=by
      have E:=cornerSlab_ae_interior s (s+1)
      rw [cornerSlab_product_eq_rect] at E
      filter_upwards [E] with p hp
      exact ⟨mem_univ _,hp.2⟩
    let F:=fun p=>‖planarGradient h (microscopicEuclidean p)‖^2
    let G:=fun p=>(orbD 0 f p)^2+(orbD 1 f p)^2
    have hG:F=ᵐ[μ] G:=by
      filter_upwards [hAE] with p hp
      have hD:DifferentiableAt ℝ h (microscopicEuclidean p):=
        (hs.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hmap hp))).differentiableAt (by simp)
      dsimp [F,G,f]
      rw [retainedPacked_orbD_at hD 0,retainedPacked_orbD_at hD 1,
        EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
      simp [planarGradient,Real.norm_eq_abs,sq_abs]
    have hGi:Integrable G μ:=hgi.congr hG
    have hGb:(∫p,G p ∂μ)≤N:=by
      rw [←integral_congr_ae hG]
      exact hgb
    have hdi(i:Fin 2):IntegrableOn (fun p=>orbD i f p^2) R:=by
      let D:=fun p=>orbD i f p^2
      have hDc:ContinuousOn D U:=((orbD_locally_smooth hU hf i).continuousOn).pow 2
      have hDm:Measurable (U.piecewise D (fun _=>0)):=hDc.measurable_piecewise continuous_zero.continuousOn hU.measurableSet
      have hEq:U.piecewise D (fun _=>0)=ᵐ[μ] D:=by
        filter_upwards [hAE] with p hp
        exact Set.piecewise_eq_of_mem U D (fun _=>0) hp
      have hDa:AEStronglyMeasurable D μ:=hDm.aestronglyMeasurable.congr hEq
      apply hGi.mono' hDa
      filter_upwards with p
      change |(orbD i f p)^2|≤(orbD 0 f p)^2+(orbD 1 f p)^2
      rw [abs_of_nonneg (sq_nonneg _)]
      fin_cases i
      · change (orbD 0 f p)^2≤(orbD 0 f p)^2+(orbD 1 f p)^2
        linarith only [sq_nonneg (orbD 1 f p)]
      · change (orbD 1 f p)^2≤(orbD 0 f p)^2+(orbD 1 f p)^2
        linarith only [sq_nonneg (orbD 0 f p)]
    have hfi:IntegrableOn (fun p=>f p^2) R:=by
      let ν:Measure OrbitPlane:=(slab s (s+1)).prod (volume.restrict (Icc 0 (Real.pi/2)))
      let :IsFiniteMeasure (slab s (s+1)):=isFiniteMeasure_restrict.mpr measure_Ioc_lt_top.ne
      let :IsFiniteMeasure (volume.restrict (Icc 0 (Real.pi/2))):=isFiniteMeasure_restrict.mpr measure_Icc_lt_top.ne
      have hL:=cornerSlab_memLp_two s (s+1) (hf.continuousOn.sub continuousOn_const) hmi
      have hLp:MemLp f 2 ν:=by
        have H:=hL.add (memLp_const (μ:=ν) m)
        convert H using 1
        funext p
        simp only [Pi.add_apply,Pi.sub_apply]
        ring
      have H:Integrable (fun p=>f p^2) ν:=(memLp_two_iff_integrable_sq hLp.aestronglyMeasurable).1 hLp
      dsimp [ν] at H
      rwa [cornerSlab_product_eq_rect] at H
    refine ⟨hfi,hdi 0,hdi 1,m,?_⟩
    have hE:(fun p=>(f p-m)^2+(orbD 0 f p)^2+(orbD 1 f p)^2)=(fun p=>(f p-m)^2+G p):=by
      funext p;dsimp [G];ring
    rw [hE,show (∫p in R,(f p-m)^2+G p)=(∫p in R,(f p-m)^2)+(∫p in R,G p) from integral_add hmi hGi]
    linarith only [hmb,hGb]
  exact ⟨hf,fun a b _=>orbitRect_integrable_of_unit _ (fun s=>(hu s).1) a b,
    fun a b _=>orbitRect_integrable_of_unit _ (fun s=>(hu s).2.1) a b,
    fun a b _=>orbitRect_integrable_of_unit _ (fun s=>(hu s).2.2.1) a b,fun s=>(hu s).2.2.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
