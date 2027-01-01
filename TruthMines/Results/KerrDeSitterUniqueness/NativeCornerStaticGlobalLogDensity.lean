/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticGlobalDensity
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import Mathlib.Tactic

/-! # Uniform logarithmic estimates on the actual signed density

The original density coefficient is positive and uniformly C¹,α on
translated edge balls. Its genuine logarithm is thus a uniformly
bounded C¹ function with bounded and locally Hölder derivative
and a zero normal derivative. No conformal equation is used here.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff NNReal ENNReal Laplacian BigOperators
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Analysis.EllipticRegularity.Frequency
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The true logarithm of the globally translated density coefficient. -/
def staticEdgeGlobalLogDensity (v:E₂→ℝ)(upper:Bool)(z:E₂):ℝ:=
  Real.log (staticEdgeGlobalCoefficient v upper z)

/-- The quantitative logarithmic estimates follow directly from
the positive lower density bound and the genuine derivative Hölder
estimate. The original signed derivative is used, including at the
edge. The balls are reduced only to ensure an open differentiability
neighborhood of every closed-ball point. -/
theorem staticEdgeGlobalLog_bounds_of_positive_density {r m M:ℝ}(hr:0<r)(hm:0<m)
    (g:E₂→ℝ){K:ℝ≥0}
    (hg:ContDiffOn ℝ 1 g (nativeCornerStrip (-r) r))
    (hB:∀z:E₂,|z 1|≤r→m≤g z∧g z≤M∧‖fderiv ℝ g z‖≤K)
    (hN:∀t:ℝ,partialDeriv 1 g (microscopicEuclidean (t,0))=0)
    (hH:∀t:ℝ,HolderOnWith K (4/5:ℝ≥0) (fderiv ℝ g) (closedBall (microscopicEuclidean (t,0)) r)):
    let G:=fun z=>Real.log (g z)
    ∃H:ℝ≥0,ContDiffOn ℝ 1 G (nativeCornerStrip (-(r/2)) (r/2))∧
      (∀z:E₂,|z 1|≤r/2→|G z|≤max |Real.log m| |Real.log M|∧‖fderiv ℝ G z‖≤(K:ℝ)/m)∧
      (∀t:ℝ,partialDeriv 1 G (microscopicEuclidean (t,0))=0)∧
      ∀t:ℝ,HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ G) (closedBall (microscopicEuclidean (t,0)) (r/2)):=by
  let G:=fun z=>Real.log (g z)
  let U:=nativeCornerStrip (-r) r
  let V:=nativeCornerStrip (-(r/2)) (r/2)
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hVU:V⊆U:=fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hpos(z:E₂)(hz:z∈U):0<g z:=hm.trans_le (hB z (abs_le.mpr ⟨hz.1.le,hz.2.le⟩)).1
  have hM:0<M:=hm.trans_le ((hB (0:E₂) (by simp;exact hr.le)).1.trans
    (hB (0:E₂) (by simp;exact hr.le)).2.1)
  have hC:ContDiffOn ℝ 1 G U:=hg.log (fun z hz=>(hpos z hz).ne')
  have hD(z:E₂)(hz:z∈U):fderiv ℝ G z=(g z)⁻¹ • fderiv ℝ g z:=
    (((hg.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt.log (hpos z hz).ne').fderiv
  let H0:ℝ:=(K:ℝ)/m+(K:ℝ)^2/m^2*r^(1/5:ℝ)
  have hH0:0≤H0:=by dsimp [H0];positivity
  let H:ℝ≥0:=⟨H0,hH0⟩
  refine ⟨H,hC.mono hVU,?_,?_,?_⟩
  · intro z hz
    have hzU:z∈U:=by
      have J:=abs_le.mp hz
      exact ⟨by linarith [J.1],by linarith [J.2]⟩
    have hG:=hB z (hz.trans (by linarith))
    refine ⟨?_,?_⟩
    · change |Real.log (g z)|≤max |Real.log m| |Real.log M|
      apply abs_le.mpr
      have hl:=Real.log_le_log hm hG.1
      have hu:=Real.log_le_log (hpos z hzU) hG.2.1
      exact ⟨by linarith [le_max_left |Real.log m| |Real.log M|,neg_abs_le (Real.log m)],
        hu.trans ((le_abs_self (Real.log M)).trans (le_max_right _ _))⟩
    · change ‖fderiv ℝ G z‖≤(K:ℝ)/m
      rw [hD z hzU,norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (hpos z hzU).le)]
      have Hinv:(g z)⁻¹≤m⁻¹:=by
        simpa only [one_div] using one_div_le_one_div_of_le hm hG.1
      exact (mul_le_mul Hinv hG.2.2 (norm_nonneg _) (inv_nonneg.mpr hm.le)).trans_eq (by ring)
  · intro t
    let z:=microscopicEuclidean (t,0)
    have hz:z∈U:=by change -r<0∧0<r;constructor <;> linarith
    change fderiv ℝ G z (stdBasis 1)=0
    rw [hD z hz,smul_apply]
    change (g z)⁻¹*partialDeriv 1 g z=0
    rw [hN t,mul_zero]
  · intro t
    let o:=microscopicEuclidean (t,0)
    let D:=closedBall o (r/2)
    have hDU:D⊆U:=by
      intro z hz
      have hd:‖z-o‖≤r/2:=by
        change z∈closedBall o (r/2) at hz
        simpa only [mem_closedBall,dist_eq_norm] using hz
      have hc:|z 1|≤r/2:=by
        have J:=microscopic_coordinate_abs_le (z-o) 1
        change |z 1-0|≤‖z-o‖ at J
        rw [sub_zero] at J
        exact J.trans hd
      have H:=abs_le.mp hc
      exact ⟨by linarith [H.1],by linarith [H.2]⟩
    have hDb(z:E₂)(hz:z∈D):m≤g z∧g z≤M∧‖fderiv ℝ g z‖≤K:=
      hB z (abs_le.mpr ⟨(hDU hz).1.le,(hDU hz).2.le⟩)
    have hDR:D⊆closedBall o r:=closedBall_subset_closedBall (by linarith)
    apply holder_from_dist
    intro x hx y hy
    have hxU:=hDU hx
    have hyU:=hDU hy
    have hxB:=hDb x hx
    have hyB:=hDb y hy
    have hxp:0<g x:=hm.trans_le hxB.1
    have hyp:0<g y:=hm.trans_le hyB.1
    have Hdg:‖fderiv ℝ g x-fderiv ℝ g y‖≤(K:ℝ)*dist x y^(4/5:ℝ):=by
      have J:=(hH t).dist_le (hDR hx) (hDR hy)
      rw [dist_eq_norm (fderiv ℝ g x) (fderiv ℝ g y)] at J
      norm_num at J ⊢
      exact J
    have hLip:|g x-g y|≤(K:ℝ)*dist x y:=by
      have J:‖g x-g y‖≤(K:ℝ)*‖x-y‖:=
        (convex_closedBall o (r/2)).norm_image_sub_le_of_norm_fderiv_le
          (fun z hz=>(hg.contDiffAt (hU.mem_nhds (hDU hz))).differentiableAt one_ne_zero)
          (fun z hz=>(hDb z hz).2.2) hy hx
      simpa only [Real.norm_eq_abs,dist_eq_norm] using J
    have hInvx:(g x)⁻¹≤m⁻¹:=by simpa only [one_div] using one_div_le_one_div_of_le hm hxB.1
    have hProd:m*m≤g x*g y:=mul_le_mul hxB.1 hyB.1 hm.le hxp.le
    have hInvDiff:|(g x)⁻¹-(g y)⁻¹|≤((K:ℝ)/m^2)*dist x y:=by
      have E:(g x)⁻¹-(g y)⁻¹=(g y-g x)/(g x*g y):=by field_simp [hxp.ne',hyp.ne']
      rw [E,abs_div,abs_of_pos (mul_pos hxp hyp),abs_sub_comm]
      have J:|g x-g y|/(g x*g y)≤((K:ℝ)*dist x y)/(m*m):=by
        calc
          _≤((K:ℝ)*dist x y)/(g x*g y):=div_le_div_of_nonneg_right hLip (mul_nonneg hxp.le hyp.le)
          _≤_:=div_le_div_of_nonneg_left (by positivity) (mul_pos hm hm) hProd
      exact J.trans_eq (by ring)
    have hdist:dist x y≤r:=by
      have J:=dist_triangle x o y
      rw [dist_comm o y] at J
      linarith [mem_closedBall.mp hx,mem_closedBall.mp hy]
    have hp:dist x y≤r^(1/5:ℝ)*dist x y^(4/5:ℝ):=by
      by_cases hxy:x=y
      · subst y;simp
      · have hd:0<dist x y:=dist_pos.mpr hxy
        calc
          _=dist x y^(1/5:ℝ)*dist x y^(4/5:ℝ):=by rw [←Real.rpow_add hd,show (1/5:ℝ)+4/5=1 by ring,Real.rpow_one]
          _≤_:=mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hd.le hdist (by norm_num)) (Real.rpow_nonneg hd.le _)
    change dist (fderiv ℝ G x) (fderiv ℝ G y)≤(H:ℝ)*dist x y^((4/5:ℝ≥0):ℝ)
    rw [dist_eq_norm,hD x hxU,hD y hyU,
      show (g x)⁻¹ • fderiv ℝ g x-(g y)⁻¹ • fderiv ℝ g y=
        (g x)⁻¹ • (fderiv ℝ g x-fderiv ℝ g y)+((g x)⁻¹-(g y)⁻¹) • fderiv ℝ g y by ext w;simp;ring]
    have hA:‖(g x)⁻¹ • (fderiv ℝ g x-fderiv ℝ g y)‖≤m⁻¹*((K:ℝ)*dist x y^(4/5:ℝ)):=by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hxp.le)]
      exact mul_le_mul hInvx Hdg (norm_nonneg _) (inv_nonneg.mpr hm.le)
    have hB':‖((g x)⁻¹-(g y)⁻¹) • fderiv ℝ g y‖≤((K:ℝ)/m^2*dist x y)*(K:ℝ):=by
      rw [norm_smul,Real.norm_eq_abs]
      exact mul_le_mul hInvDiff hyB.2.2 (norm_nonneg _) (by positivity)
    calc
      _≤‖(g x)⁻¹ • (fderiv ℝ g x-fderiv ℝ g y)‖+
        ‖((g x)⁻¹-(g y)⁻¹) • fderiv ℝ g y‖:=norm_add_le _ _
      _≤m⁻¹*((K:ℝ)*dist x y^(4/5:ℝ))+((K:ℝ)/m^2*dist x y)*(K:ℝ):=add_le_add hA hB'
      _≤m⁻¹*((K:ℝ)*dist x y^(4/5:ℝ))+((K:ℝ)/m^2*(r^(1/5:ℝ)*dist x y^(4/5:ℝ)))*(K:ℝ):=
        by
          have hK:0≤(K:ℝ)/m^2:=by positivity
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp hK) K.coe_nonneg)
      _=_:=by change _=H0*dist x y^((4/5:ℝ≥0):ℝ);norm_num [H0];ring

/-- Uniform local bounds on the genuine global logarithmic density
at both edges, without using any conformal boundary equation. -/
theorem nativeCornerD0Normalized_positive_limit_global_log_density_C1
    {Λ r0 δ B d Mmax dstar Dstar:ℝ}(hΛ:0<Λ)(hr:0<r0)(hry:r0≤Real.pi/2)
    (hrδ:r0≤δ)(hδ:0<δ)(hδπ:δ<Real.pi)(hB:0≤B)(hd:0<d)(hMmax:0≤Mmax)
    (hdstar:0<dstar)(hDstar:0<Dstar)(left north:Bool)
    (S:ℕ→Space)(T:∀n,GlobalTwist (S n))(t:ℕ→ℝ)(ht:Tendsto t atTop atTop)
    (hclass:∀ᶠ n in atTop,(S n).Λ=Λ∧r0≤(S n).μ*Real.pi/2∧
      (∀north p,p∈relativeAxisCollar north δ→|nativeAxisNormalizedTwist (S n) (T n) north p|≤B)∧
      nativePolarNormalization (S n) (T n) r0 δ B d≤Mmax)
    (hwin:∀R:ℝ,0≤R→∀ᶠ n in atTop,∀s∈Icc (-R) R,
      dstar≤nativeCornerDensityMoment (S n) (T n) left north r0 (t n+s))
    (v p σ:E₂→ℝ)
    (hlim:∀K:Set E₂,IsCompact K→K⊆nativeCornerStrip (-(Real.pi/2)) Real.pi→
      TendstoUniformlyOn (fun n=>fderiv ℝ (nativeCornerD0NormalizedDensity (S n) (T n) left north r0 (t n)))
        (fderiv ℝ v) atTop K)
    (hv1:ContDiffOn ℝ 1 v (nativeCornerStrip (-(Real.pi/2)) Real.pi))
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hzero:∀s:ℝ,v (microscopicEuclidean (s,0))=0∧v (microscopicEuclidean (s,Real.pi/2))=0)
    (hodd₀:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,-θ))= -v (microscopicEuclidean (s,θ)))
    (hodd₁:∀s θ:ℝ,microscopicEuclidean (s,θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      microscopicEuclidean (s,Real.pi-θ)∈nativeCornerStrip (-(Real.pi/2)) Real.pi→
      v (microscopicEuclidean (s,Real.pi-θ))= -v (microscopicEuclidean (s,θ)))
    {c C:ℝ}(hc:0<c)(hC:0≤C)
    (hsine:∀s θ:ℝ,θ∈Icc 0 (Real.pi/2)→
      c*Real.sin (2*θ)≤v (microscopicEuclidean (s,θ))∧v (microscopicEuclidean (s,θ))≤C*Real.sin (2*θ))
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hE:∀a b:ℝ,∀upper:Bool,a<b→
      let K:=cornerPackedRect a b (if upper then Real.pi/4 else 0) (if upper then Real.pi/2 else Real.pi/4)
      let h:=cornerStaticRegularField v p upper
      IntegrableOn (fun z=>(h z)^2) K∧IntegrableOn (fun z=>‖planarGradient h z‖^2) K)
    (hQmom:∀k:ℝ,0<k→∀a b:ℝ,IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k)
      (cornerPackedRect a b 0 (Real.pi/2)))
    (hQUniform:∀k:ℝ,0<k→∃N≥0,∀s:ℝ,let K:=cornerPackedRect s (s+1) 0 (Real.pi/2)
      IntegrableOn (fun z=>|cornerStaticPotential Λ Dstar σ z|^k) K∧
      (∫z in K,|cornerStaticPotential Λ Dstar σ z|^k)≤N):
    ∃ρ>0,ρ≤Real.pi/8∧∃L≥0,∃D≥0,∀upper:Bool,
      let G:=staticEdgeGlobalLogDensity v upper
      ContDiffOn ℝ 1 G (nativeCornerStrip (-ρ) ρ)∧
      (∀z:E₂,|z 1|≤ρ→|G z|≤L∧‖fderiv ℝ G z‖≤D)∧
      (∀t:ℝ,partialDeriv 1 G (microscopicEuclidean (t,0))=0)∧
      ∃H:ℝ≥0,∀t:ℝ,HolderOnWith H (4/5:ℝ≥0) (fderiv ℝ G) (closedBall (microscopicEuclidean (t,0)) ρ):=by
  obtain ⟨r,hr',hrπ,K,HK⟩:=nativeCornerD0Normalized_positive_limit_global_density_C1_holder
    hΛ hr hry hrδ hδ hδπ hB hd hMmax hdstar hDstar left north S T t ht hclass hwin
    v p σ hlim hv1 hv hp hσ hpos hzero hodd₀ hodd₁ hc hC hsine hQ hP hE hQmom hQUniform
  let ρ:=r/64
  let m:=4*c/Real.pi
  let M:=2*C
  let L:=max |Real.log m| |Real.log M|
  let D:ℝ:=(K:ℝ)/m
  have hm:0<m:=by dsimp [m];positivity
  refine ⟨ρ,by dsimp [ρ];positivity,by dsimp [ρ];linarith, L,by dsimp [L];positivity,D,by dsimp [D];positivity,?_⟩
  intro upper G
  obtain ⟨hg,hB,hN,hH⟩:=HK upper
  have hg':ContDiffOn ℝ 1 (staticEdgeGlobalCoefficient v upper) (nativeCornerStrip (-(r/32)) (r/32)):=by
    convert hg using 1
    ring
  obtain ⟨H,hC,hG,hN',hHold⟩:=staticEdgeGlobalLog_bounds_of_positive_density (by positivity:0<r/32) hm
    (staticEdgeGlobalCoefficient v upper) hg' hB hN hH
  have E:r/32/2=ρ:=by dsimp [ρ];ring
  rw [E] at hC hG hHold
  exact ⟨hC,hG,hN',H,hHold⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
