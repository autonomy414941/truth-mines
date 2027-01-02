/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticCoupledHolderBase
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticCoupledSourceJets
public import TruthMines.Results.KerrDeSitterUniqueness.NativeFiniteStaticRadialHolder
import Mathlib.Tactic

/-! # One genuine higher-order gain for the static lifted system

The same actual radial density, regular lift, and planar conformal
sum are kept fixed. Their finite local bounded Hölder representatives
produce the true source jets by the smooth exponential and positive
reciprocal. The even potential is lifted without derivative loss.
Actual compact-test identities and interior weak Schauder gain one
derivative for all three fields on a smaller common ball.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def staticCornerCoupledPotential (Λ Dstar:ℝ)(H W:E₂→ℝ)(z:E₂):ℝ:=
  2*Λ*Dstar*Real.exp (2*(W z-H z))

private theorem staticCornerRadialInput3_origin (t:ℝ):
    staticCornerRadialInput3 t 0=microscopicEuclidean (t,0):=by
  simp [staticCornerRadialInput3,radialPoint]

private theorem staticCornerRadialInput4_origin (t:ℝ):
    staticCornerRadialInput4 t 0=microscopicEuclidean (t,0):=by
  simp [staticCornerRadialInput4,radialPoint4]

private theorem packed_time_normal_distance_le (t s d:ℝ):
    dist (microscopicEuclidean (s,d)) (microscopicEuclidean (t,0))≤|s-t|+|d|:=by
  rw [dist_eq_norm]
  have E:microscopicEuclidean (s,d)-microscopicEuclidean (t,0)=microscopicEuclidean (s-t,d):=by
    ext i;fin_cases i <;> simp [microscopicEuclidean]
  rw [E]
  exact microscopicEuclidean_norm_le _

set_option maxHeartbeats 2200000 in
/-- The actual finite-order step. The original three strong
equations are retained on their genuine common neighborhood,
including the lifted axes. No uniform higher jet constants or
new a priori regularity are required. -/
theorem staticCorner_coupled_holder_gain
    {m:ℕ}(hm:0<m){Λ Dstar a b:ℝ}(_ha:0<a)(hb:0<b)(hba:b≤a)
    (v H W:E₂→ℝ)(upper:Bool)(t:ℝ)
    (hHEven:∀z∈ball (microscopicEuclidean (t,0)) a,
      H (microscopicEuclidean (z 0,-z 1))=H z)
    (hWEven:∀z∈ball (microscopicEuclidean (t,0)) a,
      W (microscopicEuclidean (z 0,-z 1))=W z)
    (hGpos:∀z∈ball (microscopicEuclidean (t,0)) a,0<staticEdgeGlobalCoefficient v upper z)
    (hG4Eq:∀z∈ball (0:E₄) a,
      Δ (staticCornerGlobalDensityRadial4 v upper t) z=
        -staticCornerCoupledPotential Λ Dstar H W (staticCornerRadialInput4 t z)*
          staticCornerGlobalDensityRadial4 v upper t z)
    (hH3Eq:∀z∈ball (0:E₃) a,
      Δ (staticCornerRegularEvenRadial3 H t) z=
        -staticCornerCoupledPotential Λ Dstar H W (staticCornerRadialInput3 t z)/2-
          ∑i:Fin 3,partialDeriv i (staticCornerGlobalDensityRadial3 v upper t) z*
            partialDeriv i (staticCornerRegularEvenRadial3 H t) z/staticCornerGlobalDensityRadial3 v upper t z)
    (hWEq:∀z∈ball (microscopicEuclidean (t,0)) a,
      Δ W z= -(∑i:Fin 2,(partialDeriv i H z)^2)-staticCornerCoupledPotential Λ Dstar H W z/2)
    (hGRep:StaticLocalHolderRep 4 (m+1) (1/4:ℝ≥0) (staticCornerGlobalDensityRadial4 v upper t) 0 b)
    (hHRep:StaticLocalHolderRep 3 (m+1) (1/4:ℝ≥0) (staticCornerRegularEvenRadial3 H t) 0 b)
    (hWRep:StaticLocalHolderRep 2 (m+1) (1/4:ℝ≥0) W (microscopicEuclidean (t,0)) b):
    ∃R>0,R≤b∧
      StaticLocalHolderRep 4 (m+2) (1/4:ℝ≥0) (staticCornerGlobalDensityRadial4 v upper t) 0 R∧
      StaticLocalHolderRep 3 (m+2) (1/4:ℝ≥0) (staticCornerRegularEvenRadial3 H t) 0 R∧
      StaticLocalHolderRep 2 (m+2) (1/4:ℝ≥0) W (microscopicEuclidean (t,0)) R:=by
  let c₀:=microscopicEuclidean (t,0)
  let G4:=staticCornerGlobalDensityRadial4 v upper t
  let G3:=staticCornerGlobalDensityRadial3 v upper t
  let H3:=staticCornerRegularEvenRadial3 H t
  let Q:=staticCornerCoupledPotential Λ Dstar H W
  let Q4:=Q∘staticCornerRadialInput4 t
  let Q3:=Q∘staticCornerRadialInput3 t
  let F4:=fun z=> -Q4 z*G4 z
  let F3:=fun z=> -Q3 z/2-∑i:Fin 3,partialDeriv i G3 z*partialDeriv i H3 z/G3 z
  let F2:=fun z=> -(∑i:Fin 2,(partialDeriv i H z)^2)-Q z/2
  have hα:(1/4:ℝ≥0)≤1:=by exact_mod_cast (show (1:ℝ)/4≤1 by norm_num)
  have hα':0<(1/4:ℝ≥0):=by positivity
  have hα'':(1/4:ℝ≥0)<1:=by exact_mod_cast (show (1:ℝ)/4<1 by norm_num)
  have hSub:ball c₀ b⊆ball c₀ a:=ball_subset_ball hba
  have hGRep':=hGRep
  have hHRep':=hHRep
  obtain ⟨A4,hA4⟩:=hGRep'
  obtain ⟨AH3,hAH3⟩:=hHRep'
  obtain ⟨AW,hAW⟩:=hWRep
  obtain ⟨A3,hA3⟩:=staticCornerDensityRadial3_rep_of_radial4 hα v upper t hGRep
  have hH3Rep:StaticLocalHolderRep 3 (m+1) (1/4:ℝ≥0) (H∘staticCornerRadialInput3 t) 0 b:=hHRep
  obtain ⟨AH,hAH⟩:=staticCornerRadial3_meridian_rep hα H t
    (fun z hz=>hHEven z (hSub hz)) hH3Rep
  let AS:=BoundedHolder.lowerCLM (Nat.le_succ m) hα (AW-AH)
  let K:=closedBall c₀ (b/2)
  have hKb:K⊆ball c₀ b:=closedBall_subset_ball (by linarith)
  have hAS:EqOn AS (fun z=>W z-H z) K:=by
    intro z hz
    change BoundedHolder.lowerCLM _ _ (AW-AH) z=_
    rw [BoundedHolder.lowerCLM_apply]
    change BoundedHolder.evalCLM (m:=m+1) (α:=(1/4:ℝ≥0)) z (AW-AH)=_
    rw [map_sub,BoundedHolder.evalCLM_apply,BoundedHolder.evalCLM_apply,hAW (hKb hz),hAH (hKb hz)]
  obtain ⟨AQ,hAQ⟩:=staticPotential_boundedHolder_on_compact hm hα Λ Dstar AS (isCompact_closedBall c₀ (b/2))
  have hAQeq:EqOn AQ Q K:=by
    intro z hz
    rw [hAQ hz]
    change 2*Λ*Dstar*Real.exp (2*AS z)=Q z
    rw [hAS hz]
    rfl
  let d:=min (b/16) (1/8:ℝ)
  have hd:0<d:=lt_min (by positivity) (by norm_num)
  have hdb:d≤b/16:=min_le_left _ _
  have hd1:d≤1/8:=min_le_right _ _
  have hBox(s x:ℝ)(hs:|s-t|≤2*d)(hx:|x|≤2*d):microscopicEuclidean (s,x)∈K:=by
    change dist (microscopicEuclidean (s,x)) c₀≤b/2
    exact (packed_time_normal_distance_le t s x).trans (by linarith)
  have hQEven(s x:ℝ)(hs:|s-t|≤2*d)(hx:|x|≤2*d):
      AQ (microscopicEuclidean (s,-x))=AQ (microscopicEuclidean (s,x)):=by
    have hp:=hBox s x hs hx
    have hn:=hBox s (-x) hs (by rwa [abs_neg])
    rw [hAQeq hn,hAQeq hp]
    have hA:microscopicEuclidean (s,x)∈ball c₀ a:=hSub (hKb hp)
    have hE1:=hWEven (microscopicEuclidean (s,x)) hA
    have hE2:=hHEven (microscopicEuclidean (s,x)) hA
    change W (microscopicEuclidean (s,-x))=W (microscopicEuclidean (s,x)) at hE1
    change H (microscopicEuclidean (s,-x))=H (microscopicEuclidean (s,x)) at hE2
    change 2*Λ*Dstar*Real.exp (2*(W (microscopicEuclidean (s,-x))-H (microscopicEuclidean (s,-x))))=_
    rw [hE1,hE2]
    rfl
  obtain ⟨AQ3,hAQ3⟩:=exists_finiteLocal_static_radial3 m (1/4:ℝ≥0) hα' hα AQ t d hd hd1 hQEven
  obtain ⟨AQ4,hAQ4⟩:=exists_finiteLocal_static_radial4 m (1/4:ℝ≥0) hα' hα AQ t d hd hd1 hQEven
  let K3:=closedBall (0:E₃) d
  let K4:=closedBall (0:E₄) d
  have h3K(z:E₃)(hz:z∈K3):staticCornerRadialInput3 t z∈K:=by
    change dist (staticCornerRadialInput3 t z) (microscopicEuclidean (t,0))≤b/2
    rw [←staticCornerRadialInput3_origin t]
    exact (staticCornerRadialInput3_distance t z 0).trans (by linarith [show dist z 0≤d from hz])
  have h4K(z:E₄)(hz:z∈K4):staticCornerRadialInput4 t z∈K:=by
    change dist (staticCornerRadialInput4 t z) (microscopicEuclidean (t,0))≤b/2
    rw [←staticCornerRadialInput4_origin t]
    exact (staticCornerRadialInput4_distance t z 0).trans (by linarith [show dist z 0≤d from hz])
  have hQ3:EqOn AQ3 Q3 K3:=by
    intro z hz
    rw [hAQ3 hz]
    exact hAQeq (h3K z hz)
  have hQ4:EqOn AQ4 Q4 K4:=by
    intro z hz
    rw [hAQ4 hz]
    exact hAQeq (h4K z hz)
  have h3b:K3⊆ball (0:E₃) b:=closedBall_subset_ball (by linarith)
  have h4b:K4⊆ball (0:E₄) b:=closedBall_subset_ball (by linarith)
  have hPos3(z:E₃)(hz:z∈K3):0<A3 z:=by
    rw [hA3 (h3b hz)]
    exact hGpos _ (hSub (hKb (h3K z hz)))
  obtain ⟨AF3,hAF3⟩:=staticRegularSource_boundedHolder_on_compact hα A3 AH3 AQ3
    (isCompact_closedBall (0:E₃) d) hPos3
  obtain ⟨AF2,hAF2⟩:=staticConformalKineticSource_boundedHolder hα AH AQ
  let AF4:= -(BoundedHolder.mulHolder hα AQ4 (BoundedHolder.lowerCLM (Nat.le_succ m) hα A4))
  have hF4:EqOn AF4 F4 K4:=by
    intro z hz
    change BoundedHolder.evalCLM (m:=m) (α:=(1/4:ℝ≥0)) z AF4=F4 z
    unfold AF4
    rw [map_neg,BoundedHolder.evalCLM_apply,BoundedHolder.mulHolder_apply,BoundedHolder.lowerCLM_apply,
      hQ4 hz,hA4 (h4b hz)]
    simp only [F4,G4,neg_mul]
  have hF3:EqOn AF3 F3 K3:=by
    intro z hz
    have hzg: (A3:E₃→ℝ)=ᶠ[𝓝 z]G3:=hA3.eventuallyEq_of_mem (isOpen_ball.mem_nhds (h3b hz))
    have hzh: (AH3:E₃→ℝ)=ᶠ[𝓝 z]H3:=hAH3.eventuallyEq_of_mem (isOpen_ball.mem_nhds (h3b hz))
    have hDg(i:Fin 3):partialDeriv i (A3:E₃→ℝ) z=partialDeriv i G3 z:=by
      unfold partialDeriv;rw [hzg.fderiv_eq]
    have hDh(i:Fin 3):partialDeriv i (AH3:E₃→ℝ) z=partialDeriv i H3 z:=by
      unfold partialDeriv;rw [hzh.fderiv_eq]
    rw [hAF3 hz]
    change -AQ3 z/2-∑i:Fin 3,partialDeriv i (A3:E₃→ℝ) z*partialDeriv i (AH3:E₃→ℝ) z/A3 z=F3 z
    rw [hQ3 hz,hA3 (h3b hz)]
    simp_rw [hDg,hDh]
    rfl
  have hF2:EqOn AF2 F2 K:=by
    intro z hz
    have hE:(AH:E₂→ℝ)=ᶠ[𝓝 z]H:=hAH.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hKb hz))
    have hD(i:Fin 2):partialDeriv i (AH:E₂→ℝ) z=partialDeriv i H z:=by
      unfold partialDeriv;rw [hE.fderiv_eq]
    rw [congrFun hAF2 z,hAQeq hz]
    simp_rw [hD]
    rfl
  let R:=d/4
  have hR:0<R:=by dsimp [R];positivity
  have hRb:2*R≤b:=by dsimp [R];linarith
  have hRa:2*R≤a:=hRb.trans hba
  have hK3:closedBall (0:E₃) (5*R/4)⊆K3:=closedBall_subset_closedBall (by dsimp [R];linarith)
  have hK4:closedBall (0:E₄) (5*R/4)⊆K4:=closedBall_subset_closedBall (by dsimp [R];linarith)
  have hK2:closedBall c₀ (5*R/4)⊆K:=closedBall_subset_closedBall (by dsimp [R];linarith)
  have hU4:=local_strong_poisson_weak_of_boundedHolder (n:=4) isOpen_ball (by omega:2≤m+1)
    G4 F4 A4 (hA4.mono (ball_subset_ball hRb)) (fun z hz=>hG4Eq z (ball_subset_ball hRa hz))
  have hU3:=local_strong_poisson_weak_of_boundedHolder (n:=3) isOpen_ball (by omega:2≤m+1)
    H3 F3 AH3 (hAH3.mono (ball_subset_ball hRb)) (fun z hz=>hH3Eq z (ball_subset_ball hRa hz))
  have hU2:=local_strong_poisson_weak_of_boundedHolder (n:=2) isOpen_ball (by omega:2≤m+1)
    W F2 AW (hAW.mono (ball_subset_ball hRb)) (fun z hz=>hWEq z (ball_subset_ball hRa hz))
  obtain ⟨B4,hB4,_⟩:=euclidean_local_weak_poisson_schauder_of_representatives (n:=4) (m:=m)
    (by norm_num) hα' hα'' hR (0:E₄) G4 F4 A4 AF4 (hA4.mono (hK4.trans h4b)) (hF4.mono hK4) hU4
  obtain ⟨B3,hB3,_⟩:=euclidean_local_weak_poisson_schauder_of_representatives (n:=3) (m:=m)
    (by norm_num) hα' hα'' hR (0:E₃) H3 F3 AH3 AF3 (hAH3.mono (hK3.trans h3b)) (hF3.mono hK3) hU3
  obtain ⟨B2,hB2,_⟩:=euclidean_local_weak_poisson_schauder_of_representatives (n:=2) (m:=m)
    (by norm_num) hα' hα'' hR c₀ W F2 AW AF2 (hAW.mono (hK2.trans hKb)) (hF2.mono hK2) hU2
  exact ⟨R,hR,by linarith,⟨B4,hB4⟩,⟨B3,hB3⟩,⟨B2,hB2⟩⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
