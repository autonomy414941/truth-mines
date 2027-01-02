/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.NativeOpticalFamily
public import TruthMines.Core.Geometry.Lorentzian.GeodesicFlow.Endpoint
import Mathlib.Tactic

/-! # Smooth native exponential families at finite affine endpoints

A genuine maximal geodesic which has an endpoint in the original
manifold extends there. The open exponential domain and the compact
initial arc then give one joint smooth extension. These statements
retain the actual connection, initial data and maximal-geodesic
witness, rather than treating a local coordinate family as already
maximal. No minimizing or product-continuation assertion is made.
-/

@[expose] public noncomputable section
open Bundle Set Filter Metric
open scoped Topology ContDiff Manifold
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
open TruthMines.Core.Geometry.Lorentzian.GeodesicFlow
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Optical

namespace TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison

local notation "Plane" => (ℝ × ℝ)
local notation "I₂" => 𝓘(ℝ,Plane)
local notation "TB" => TangentBundle I₂ Plane
attribute [local instance] tangentProductCharts tangentProductManifold tangentProductT2

variable (D : CovariantDerivative I₂ Plane (TangentSpace I₂ : Plane→Type))
variable (hreg:∀U:Set Plane,IsOpen U→ContMDiffCovariantDerivativeOn Plane ∞ D.toFun U)

/-- A genuine joint family on a neighborhood of any common admitted
affine time, with the same native maximal geodesics as before. -/
theorem smooth_geodesic_family_near_time {q n:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J)
    (Jsub:Icc (0:ℝ) 1⊆J)(hq:ContDiffOn ℝ ∞ q J)(hn:ContDiffOn ℝ ∞ n J)
    (τb:ℝ)
    (hEnd:∀s∈Icc (0:ℝ) 1,τb∈geodesicTimeDomain D hreg (planeTangent (q s) (n s))):
    ∃(U:Set ℝ)(ε:ℝ),IsOpen U∧Icc (0:ℝ) 1⊆U∧U⊆J∧0<ε∧
      U×ˢIoo (τb-ε) (τb+ε)⊆geodesicFamilyDomain D hreg q n∧
      ContDiffOn ℝ ∞ (geodesicNormalFamily D hreg q n) (U×ˢIoo (τb-ε) (τb+ε))∧
      ∀z∈U×ˢIoo (τb-ε) (τb+ε),
        z.2∈geodesicTimeDomain D hreg (planeTangent (q z.1) (n z.1))∧
        geodesicNormalFamily D hreg q n z=
          maximalGeodesic D hreg (planeTangent (q z.1) (n z.1)) z.2 := by
  let ψ:=fun z:ℝ×ℝ=>(q z.1,z.2•n z.1)
  have ψs:ContDiffOn ℝ ∞ ψ (J×ˢ(univ:Set ℝ)):=
    (hq.comp contDiffOn_fst (fun z hz=>hz.1)).prodMk
      (contDiffOn_snd.smul (hn.comp contDiffOn_fst (fun z hz=>hz.1)))
  let W:=(J×ˢ(univ:Set ℝ))∩ψ⁻¹' exponentialPlaneDomain D hreg
  have Wo:IsOpen W:=ψs.continuousOn.isOpen_inter_preimage
    (Jo.prod isOpen_univ) (exponentialPlaneDomain_open D hreg)
  have K:Icc (0:ℝ) 1×ˢ({τb}:Set ℝ)⊆W:=by
    intro z hz
    have e:z.2=τb:=hz.2
    refine ⟨⟨Jsub hz.1,mem_univ _⟩,?_⟩
    change scaleVector z.2 (planeTangent (q z.1) (n z.1))∈exponentialDomain D hreg
    rw [e]
    exact (exponentialDomain_scale_iff D hreg (planeTangent (q z.1) (n z.1)) τb).2
      (hEnd z.1 hz.1)
  obtain ⟨V,T,Vo,To,KV,Tb,prodW⟩:=generalized_tube_lemma isCompact_Icc isCompact_singleton Wo K
  obtain ⟨ε,e0,εT⟩:=Metric.mem_nhds_iff.mp (To.mem_nhds (Tb (mem_singleton τb)))
  let U:=V∩J
  have Uo:IsOpen U:=Vo.inter Jo
  have inc:U×ˢIoo (τb-ε) (τb+ε)⊆W:=by
    intro z hz
    apply prodW
    refine ⟨hz.1.1,εT ?_⟩
    rw [mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith only [hz.2.1],by linarith only [hz.2.2]⟩
  refine ⟨U,ε,Uo,fun s hs=>⟨KV hs,Jsub hs⟩,inter_subset_right,e0,
    fun z hz=>(inc hz).2,?_,?_⟩
  · exact (exponentialPlane_smooth D hreg).comp (ψs.mono fun z hz=>(inc hz).1)
      (fun z hz=>(inc hz).2)
  · intro z hz
    exact family_radial D hreg q n (z:=(z.1,z.2)) (inc hz).2

/-- The genuine position limit of each maximal trajectory at the
finite affine endpoint suffices; there is no artificial extension
of an undefined coordinate trajectory. -/
theorem smooth_geodesic_family_near_endpoint {q n:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J)
    (Jsub:Icc (0:ℝ) 1⊆J)(hq:ContDiffOn ℝ ∞ q J)(hn:ContDiffOn ℝ ∞ n J)
    (τb:ℝ)
    (hcl:∀s∈Icc (0:ℝ) 1,τb∈closure (geodesicTimeDomain D hreg (planeTangent (q s) (n s))))
    (hlim:∀s∈Icc (0:ℝ) 1,∃p:Plane,
      Tendsto (maximalGeodesic D hreg (planeTangent (q s) (n s)))
        (𝓝[geodesicTimeDomain D hreg (planeTangent (q s) (n s))] τb) (𝓝 p)):
    ∃(U:Set ℝ)(ε:ℝ),IsOpen U∧Icc (0:ℝ) 1⊆U∧U⊆J∧0<ε∧
      U×ˢIoo (τb-ε) (τb+ε)⊆geodesicFamilyDomain D hreg q n∧
      ContDiffOn ℝ ∞ (geodesicNormalFamily D hreg q n) (U×ˢIoo (τb-ε) (τb+ε))∧
      ∀z∈U×ˢIoo (τb-ε) (τb+ε),
        z.2∈geodesicTimeDomain D hreg (planeTangent (q z.1) (n z.1))∧
        geodesicNormalFamily D hreg q n z=
          maximalGeodesic D hreg (planeTangent (q z.1) (n z.1)) z.2 := by
  apply smooth_geodesic_family_near_time D hreg Jo Jsub hq hn τb
  intro s hs
  obtain ⟨p,hp⟩:=hlim s hs
  exact geodesic_endpoint_mem D hreg (planeTangent (q s) (n s)) (hcl s hs) hp

/-- The alternative genuine compact-phase criterion for the same
native family. Compactness is in the actual tangent bundle, not in a
set of independently assigned velocity numbers. -/
theorem smooth_geodesic_family_near_endpoint_of_compact_phase {q n:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J)
    (Jsub:Icc (0:ℝ) 1⊆J)(hq:ContDiffOn ℝ ∞ q J)(hn:ContDiffOn ℝ ∞ n J)
    (τb:ℝ)
    (hcl:∀s∈Icc (0:ℝ) 1,τb∈closure (geodesicTimeDomain D hreg (planeTangent (q s) (n s))))
    (hphase:∀s∈Icc (0:ℝ) 1,∃K:Set TB,IsCompact K∧
      ∀ᶠ t in 𝓝[geodesicTimeDomain D hreg (planeTangent (q s) (n s))] τb,
        (maximalGeodesicFlow D hreg).flow t (planeTangent (q s) (n s))∈K):
    ∃(U:Set ℝ)(ε:ℝ),IsOpen U∧Icc (0:ℝ) 1⊆U∧U⊆J∧0<ε∧
      U×ˢIoo (τb-ε) (τb+ε)⊆geodesicFamilyDomain D hreg q n∧
      ContDiffOn ℝ ∞ (geodesicNormalFamily D hreg q n) (U×ˢIoo (τb-ε) (τb+ε))∧
      ∀z∈U×ˢIoo (τb-ε) (τb+ε),
        z.2∈geodesicTimeDomain D hreg (planeTangent (q z.1) (n z.1))∧
        geodesicNormalFamily D hreg q n z=
          maximalGeodesic D hreg (planeTangent (q z.1) (n z.1)) z.2 := by
  apply smooth_geodesic_family_near_time D hreg Jo Jsub hq hn τb
  intro s hs
  let u:=planeTangent (q s) (n s)
  have cl:τb∈closure (geodesicTimeDomain D hreg u):=hcl s hs
  letI:(𝓝[geodesicTimeDomain D hreg u] τb).NeBot:=mem_closure_iff_nhdsWithin_neBot.1 cl
  by_contra he
  obtain ⟨K,hK,hφ⟩:=hphase s hs
  have escape:=geodesic_phase_escape D hreg u he hK
  obtain ⟨t,ht,hnt⟩:=(hφ.and escape).exists
  exact hnt ht

omit D hreg in
/-- The actual smooth normal data on a common open neighborhood.
The input includes a genuinely smooth initial arc on one common open
set; it is not merely pointwise finite-order regularity. -/
theorem smooth_optical_normal_initial_data {μ sign:ℝ}(hm:μ≠0)(hsign:sign^2=1)
    {b:Plane→ℝ}(bs:ContDiff ℝ ∞ b){β:ℝ→Plane}{J:Set ℝ}(Jo:IsOpen J)
    (Jsub:Icc (0:ℝ) 1⊆J)(hβ:ContDiffOn ℝ ∞ β J)
    (nz:∀s∈Icc (0:ℝ) 1,deriv β s≠0):
    ∃W:Set ℝ,IsOpen W∧Icc (0:ℝ) 1⊆W∧W⊆J∧
      ContDiffOn ℝ ∞ β W∧ContDiffOn ℝ ∞ (opticalNormalVelocity μ sign b β) W∧
      ∀s∈W,conformalAreaPair μ b (β s) (opticalNormalVelocity μ sign b β s)
        (opticalNormalVelocity μ sign b β s)=1∧
        conformalAreaPair μ b (β s) (deriv β s) (opticalNormalVelocity μ sign b β s)=0 := by
  have ds:ContDiffOn ℝ ∞ (deriv β) J:=hβ.deriv_of_isOpen Jo (by simp)
  let W:=J∩{s:ℝ|deriv β s≠0}
  have Wo:IsOpen W:=ds.continuousOn.isOpen_inter_preimage Jo
    (isOpen_compl_singleton (x:=(0:Plane)))
  have Wsub:W⊆J:=inter_subset_left
  have K:Icc (0:ℝ) 1⊆W:=fun s hs=>⟨Jsub hs,nz s hs⟩
  have qs:ContDiffOn ℝ ∞ β W:=hβ.mono Wsub
  have dW:ContDiffOn ℝ ∞ (deriv β) W:=ds.mono Wsub
  let e:=fun s=>conformalAreaPair μ b (β s) (deriv β s) (deriv β s)
  have E(s:ℝ):e s=Real.exp (2*b (β s))*(μ^2*(deriv β s).1^2+(deriv β s).2^2):=by
    simp [e,conformalAreaPair,flatAreaPair_apply,pow_two,mul_assoc]
  have es:ContDiffOn ℝ ∞ e W:=by
    rw [show e=(fun s=>Real.exp (2*b (β s))*(μ^2*(deriv β s).1^2+(deriv β s).2^2)) from funext E]
    exact ((contDiffOn_const.mul (bs.contDiffOn.comp qs (fun _ _=>mem_univ _))).exp).mul
      ((contDiffOn_const.mul (dW.fst.pow 2)).add (dW.snd.pow 2))
  have ep(s:ℝ)(hs:s∈W):0<e s:=conformalAreaPair_positive hm b (β s) (deriv β s) hs.2
  have Rs:ContDiffOn ℝ ∞ (fun s=>rotateTangent μ (deriv β s)) W:=
    (dW.snd.neg.div_const μ).prodMk (contDiffOn_const.mul dW.fst)
  have ns:ContDiffOn ℝ ∞ (opticalNormalVelocity μ sign b β) W:=
    (contDiffOn_const.div (es.sqrt (fun s hs=>(ep s hs).ne'))
      (fun s hs=>(Real.sqrt_pos.2 (ep s hs)).ne')).smul Rs
  exact ⟨W,Wo,K,Wsub,qs,ns,fun s hs=>optical_normal_unit hm hsign b β hs.2⟩

end TruthMines.Results.KerrDeSitterUniqueness.AreaMetric.Comparison
