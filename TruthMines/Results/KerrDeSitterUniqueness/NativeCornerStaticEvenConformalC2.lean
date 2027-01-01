/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeCornerPositiveLimitRegularEvenC2
public import TruthMines.Results.KerrDeSitterUniqueness.NativeEvenNeumannWeakPoisson
import all TruthMines.Results.KerrDeSitterUniqueness.LocalDiskSemilinearInitial
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerStaticEvenPotential
import all TruthMines.Results.KerrDeSitterUniqueness.NativeCornerEscapingLocalInputs
import Mathlib.Tactic

/-! # True even conformal C² regularity

The verified normal-zero conformal and regular fields are folded
evenly. Their sum satisfies the actual scalar conformal equation on
the positive side. The source is the kinetic energy of the verified
C² regular even field plus the actual even potential; it is genuinely
Hölder on each compact ball without any uniform Hessian premise.
Neumann reflection gives a true weak equation, and interior weak
Schauder yields the actual C² Hölder conformal extension.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory Metric Function
open scoped Topology ContDiff ENNReal NNReal Laplacian
open TruthMines.Core.Analysis
open TruthMines.Core.Analysis.HolderSpaces
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
open TruthMines.Results.KerrDeSitterUniqueness.ClassicalPoisson
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

/-- The genuine even scalar source of the sum of the conformal
extension and the even regular field. -/
def staticCornerEvenConformalSource (Λ Dstar:ℝ)(conf h:E₂→ℝ)(z:E₂):ℝ:=
  -‖fderiv ℝ h (evenNormalFold z)‖^2-staticCornerEvenPotential Λ Dstar conf z/2

private theorem evenNormalFold_fixed_nonneg {z:E₂}(hz:0≤z 1):evenNormalFold z=z:=by
  ext i
  fin_cases i
  · rfl
  · change |z 1|=z 1
    exact abs_of_nonneg hz

private theorem evenNormalFold_idempotent (z:E₂):evenNormalFold (evenNormalFold z)=evenNormalFold z:=
  evenNormalFold_fixed_nonneg (abs_nonneg (z 1))

theorem staticCornerEvenConformalSource_even (Λ Dstar:ℝ)(conf h:E₂→ℝ):
    evenLineExtension (staticCornerEvenConformalSource Λ Dstar conf h)=
      staticCornerEvenConformalSource Λ Dstar conf h:=by
  funext z
  have H:staticCornerNormalFold (evenNormalFold z)=staticCornerNormalFold z:=
    evenNormalFold_idempotent z
  unfold evenLineExtension staticCornerEvenConformalSource staticCornerEvenPotential
  rw [evenNormalFold_idempotent,H]

private theorem cornerClosedBall_normal {t b:ℝ}{z:E₂}
    (hz:z∈closedBall (microscopicEuclidean (t,0)) b):|z 1|≤b:=by
  have H:=microscopic_coordinate_abs_le (z-microscopicEuclidean (t,0)) 1
  change |z 1-0|≤‖z-microscopicEuclidean (t,0)‖ at H
  rw [sub_zero] at H
  exact H.trans hz

private theorem cornerEvenFold_maps_closedBall (t b:ℝ):
    MapsTo evenNormalFold (closedBall (microscopicEuclidean (t,0)) b)
      (closedBall (microscopicEuclidean (t,0)) b):=by
  intro z hz
  change dist (evenNormalFold z) (microscopicEuclidean (t,0))≤b
  have E:evenNormalFold (microscopicEuclidean (t,0))=microscopicEuclidean (t,0):=
    evenNormalFold_fixed_nonneg (by norm_num [microscopicEuclidean])
  rw [←E]
  exact (evenNormalFold_dist_le z _).trans hz

/-- The actual even source has a local Hölder constant on every
fixed-radius axis ball, derived from the real compact Hessian
bound, not stipulated as uniform across centers. -/
theorem staticCornerEvenConformalSource_holder
    {Λ Dstar R a b M W:ℝ}(hΛ:0<Λ)(hD:0<Dstar)(hR:0<R)(hb:0<b)
    (hbR:2*b≤R/4)(hba:b<a/2)(hb1:2*b≤1)(hM:0≤M)(hW:0≤W)
    (conf h:E₂→ℝ)
    (hConf:ContDiffOn ℝ 1 conf (nativeCornerStrip (-R/2) (R/2)))
    (hB:∀z:E₂,|z 1|≤R/4→|conf z|≤M∧‖fderiv ℝ conf z‖≤W)
    (hh:ContDiffOn ℝ 2 h (nativeCornerStrip (-a/2) (a/2))):
    ∀t:ℝ,∃J:ℝ≥0,HolderOnWith J (1/4:ℝ≥0) (staticCornerEvenConformalSource Λ Dstar conf h)
      (closedBall (microscopicEuclidean (t,0)) b):=by
  intro t
  let c:=microscopicEuclidean (t,0)
  let B:=closedBall c b
  let U:=nativeCornerStrip (-a/2) (a/2)
  let G:=fderiv ℝ h
  let Q:=staticCornerEvenPotential Λ Dstar conf
  let F:=staticCornerEvenConformalSource Λ Dstar conf h
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hsub:B⊆U:=by
    intro z hz
    have H:=abs_le.mp (cornerClosedBall_normal hz)
    exact ⟨by linarith [H.1],by linarith [H.2]⟩
  have hG:ContDiffOn ℝ 1 G U:=hh.fderiv_of_isOpen hU (by norm_num)
  have hGD:ContDiffOn ℝ 0 (fderiv ℝ G) U:=hG.fderiv_of_isOpen hU (by norm_num)
  obtain ⟨M₀,hM₀⟩:=(isCompact_closedBall c b).exists_bound_of_continuousOn (hG.continuousOn.mono hsub)
  obtain ⟨L₀,hL₀⟩:=(isCompact_closedBall c b).exists_bound_of_continuousOn (hGD.continuousOn.mono hsub)
  let M₁:=max M₀ 0
  let L₁:=max L₀ 0
  have hM₁:0≤M₁:=le_max_right _ _
  have hL₁:0≤L₁:=le_max_right _ _
  have hUB(z:E₂)(hz:z∈B):‖G z‖≤M₁:=(hM₀ z hz).trans (le_max_left _ _)
  have hLipG(x:E₂)(hx:x∈B)(y:E₂)(hy:y∈B):‖G x-G y‖≤L₁*dist x y:=by
    have H:=(convex_closedBall c b).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(hG.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp))
      (fun z hz=>(hL₀ z hz).trans (le_max_left _ _)) hy hx
    simpa only [dist_eq_norm] using H
  have hFold:MapsTo evenNormalFold B B:=cornerEvenFold_maps_closedBall t b
  have hKG(x:E₂)(hx:x∈B)(y:E₂)(hy:y∈B):
      |‖G (evenNormalFold x)‖^2-‖G (evenNormalFold y)‖^2|≤2*M₁*L₁*dist x y:=by
    let A:=‖G (evenNormalFold x)‖
    let D:=‖G (evenNormalFold y)‖
    have hA:0≤A:=norm_nonneg _
    have hD':0≤D:=norm_nonneg _
    have hAB:A≤M₁:=hUB _ (hFold hx)
    have hDB:D≤M₁:=hUB _ (hFold hy)
    have hdiff:|A-D|≤L₁*dist x y:=
      (abs_norm_sub_norm_le _ _).trans ((hLipG _ (hFold hx) _ (hFold hy)).trans
        (mul_le_mul_of_nonneg_left (evenNormalFold_dist_le x y) hL₁))
    change |A^2-D^2|≤_
    rw [show A^2-D^2=(A+D)*(A-D) by ring,abs_mul,abs_of_nonneg (add_nonneg hA hD')]
    calc
      _≤(2*M₁)*(L₁*dist x y):=mul_le_mul (by linarith) hdiff (abs_nonneg _) (by positivity)
      _=_:=by ring
  have hQL:=staticCornerEvenPotential_lipschitz hΛ hD hR hb hbR hM hW conf hConf hB t
  let Cq:=8*Λ*Dstar*Real.exp (2*M)*W
  have hCq:0≤Cq:=by dsimp [Cq];positivity
  let J:=Real.toNNReal (2*M₁*L₁+Cq/2)
  have hJ:(J:ℝ)=2*M₁*L₁+Cq/2:=Real.coe_toNNReal _ (by positivity)
  refine ⟨J,?_⟩
  apply holder_from_dist
  intro x hx y hy
  change x∈B at hx
  change y∈B at hy
  by_cases hxy:x=y
  · subst y;simp
  have hd:dist x y≤1:=by
    have J₀:=dist_triangle x c y
    rw [dist_comm c y] at J₀
    linarith [show dist x c≤b from hx,show dist y c≤b from hy]
  have hdiff:|F x-F y|≤(J:ℝ)*dist x y:=by
    change |-‖G (evenNormalFold x)‖^2-Q x/2-(-‖G (evenNormalFold y)‖^2-Q y/2)|≤_
    rw [show -‖G (evenNormalFold x)‖^2-Q x/2-(-‖G (evenNormalFold y)‖^2-Q y/2)=
      -(‖G (evenNormalFold x)‖^2-‖G (evenNormalFold y)‖^2)-(Q x-Q y)/2 by ring]
    calc
      _≤|-(‖G (evenNormalFold x)‖^2-‖G (evenNormalFold y)‖^2)|+|(Q x-Q y)/2|:=abs_sub _ _
      _≤2*M₁*L₁*dist x y+(Cq*dist x y)/2:=by
        rw [abs_neg,abs_div,abs_of_nonneg (by norm_num:0≤(2:ℝ))]
        exact add_le_add (hKG x hx y hy) (div_le_div_of_nonneg_right (hQL.2 x hx y hy) (by norm_num))
      _=(J:ℝ)*dist x y:=by rw [hJ];ring
  have hpow:dist x y≤(dist x y)^((1/4:ℝ≥0):ℝ):=by
    calc
      dist x y=(dist x y)^(1:ℝ):=(Real.rpow_one _).symm
      _≤_:=Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) hd (by norm_num)
  rw [dist_eq_norm,Real.norm_eq_abs]
  exact hdiff.trans (mul_le_mul_of_nonneg_left hpow J.coe_nonneg)

/-- The genuine positive-side equation of the chosen conformal
and regular fields. Inward affine geometry preserves the scalar
Laplacian and the kinetic energy. -/
theorem staticCornerEvenConformal_positive_poisson
    {Λ Dstar r:ℝ}(hrπ:r≤Real.pi/2)
    (v p σ conf g:E₂→ℝ)(upper:Bool)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hS:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ σ z= -cornerStaticDrift v p z-‖planarGradient p z‖^2)
    (heG:∀z∈nativeCornerStrip 0 r,g z=cornerStaticRegularField v p upper
      (polarAffine 0 (cornerNormalOffset upper) upper z))
    (heConf:∀z∈nativeCornerStrip 0 r,conf z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)):
    let f:=conf+g
    let h:=staticCornerRegularEvenFold g
    let F:=staticCornerEvenConformalSource Λ Dstar conf h
    ContDiffOn ℝ ∞ f (nativeCornerStrip 0 r)∧
      (∀z∈nativeCornerStrip 0 r,Δ f z=F z):=by
  intro f h F
  let U:=nativeCornerStrip 0 (Real.pi/2)
  let V:=nativeCornerStrip 0 r
  let E:=polarAffine 0 (cornerNormalOffset upper) upper
  let hRaw:=cornerStaticRegularField v p upper
  let w:=σ+hRaw
  have hU:IsOpen U:=nativeCornerStrip_open _ _
  have hV:IsOpen V:=nativeCornerStrip_open _ _
  have hmap:MapsTo E V U:=by
    intro z hz
    change 0<E z 1∧E z 1<Real.pi/2
    rw [(polarAffine_coords 0 (cornerNormalOffset upper) upper z).2]
    cases upper <;> simp [cornerNormalOffset] <;> constructor <;> linarith [hz.1,hz.2,Real.pi_pos]
  have hRawC:ContDiffOn ℝ ∞ hRaw U:=by
    cases upper
    · exact (hv.log fun z hz=>(hpos z hz).ne').sub hp
    · exact hp
  have hw:ContDiffOn ℝ ∞ w U:=hσ.add hRawC
  have hE:ContDiff ℝ ∞ E:=polarAffine_smooth _ _ _
  have he:EqOn f (w∘E) V:=by
    intro z hz
    change conf z+g z=σ (E z)+hRaw (E z)
    rw [heConf z hz,heG z hz]
  have heh:EqOn h (hRaw∘E) V:=by
    intro z hz
    change g (microscopicEuclidean (z 0,|z 1|))=hRaw (E z)
    rw [abs_of_pos hz.1,show microscopicEuclidean (z 0,z 1)=z by ext i;fin_cases i <;> rfl]
    exact heG z hz
  refine ⟨(hw.comp hE.contDiffOn hmap).congr he,?_⟩
  intro z hz
  have hfE:=he.eventuallyEq_of_mem (hV.mem_nhds hz)
  have hhE:=heh.eventuallyEq_of_mem (hV.mem_nhds hz)
  have hwAt:=hw.contDiffAt (hU.mem_nhds (hmap hz))
  have hhAt:=hRawC.contDiffAt (hU.mem_nhds (hmap hz))
  have hLf:Δ f z=Δ w (E z):=by
    rw [(InnerProductSpace.laplacian_congr_nhds hfE).eq_of_nhds,polarAffine_laplacian _ _ _ hwAt]
  have hDh:‖fderiv ℝ h z‖=‖planarGradient hRaw (E z)‖:=by
    rw [hhE.fderiv_eq,polarAffine_fderiv_norm _ _ _ (hhAt.differentiableAt (by simp)),
      planarGradient_norm_fderiv]
  have H:=cornerStatic_regularFields_energy_traceless hU hv hp hσ hpos hQ hP hS (E z) (hmap hz)
  have hW:-(Δ w (E z))=‖planarGradient hRaw (E z)‖^2+cornerStaticPotential Λ Dstar σ (E z)/2:=by
    cases upper
    · exact H.1
    · exact H.2.1
  have hFold:evenNormalFold z=z:=evenNormalFold_fixed_nonneg hz.1.le
  have hQfold:staticCornerEvenPotential Λ Dstar conf z=cornerStaticPotential Λ Dstar σ (E z):=by
    change 2*Λ*Dstar*Real.exp (2*conf (evenNormalFold z))=2*Λ*Dstar*Real.exp (2*σ (E z))
    rw [hFold,heConf z hz]
  change Δ f z= -‖fderiv ℝ h (evenNormalFold z)‖^2-staticCornerEvenPotential Λ Dstar conf z/2
  rw [hLf,hFold,hDh,hQfold]
  linarith

/-- Actual local C² of the even sum, from the verified even weak
reflection and finite-dimensional interior Schauder. -/
theorem staticCornerEvenConformal_local_C2 {r ρ:ℝ}(hρ:0<ρ)(hρr:2*ρ<r)
    (f F:E₂→ℝ)
    (hf:ContDiffOn ℝ 1 f (nativeCornerStrip (-r) r))
    (hN:∀t:ℝ,partialDeriv 1 f (microscopicEuclidean (t,0))=0)
    (hH:∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (fderiv ℝ f)
      (closedBall (microscopicEuclidean (t,0)) (2*ρ)))
    (hF:∀t:ℝ,∃J:ℝ≥0,HolderOnWith J (1/4:ℝ≥0) F
      (closedBall (microscopicEuclidean (t,0)) (2*ρ)))
    (hSmooth:ContDiffOn ℝ ∞ f (nativeCornerStrip 0 r))
    (hEq:∀z∈nativeCornerStrip 0 r,Δ f z=F z)
    (hEven:evenLineExtension F=F):
    let W:=evenLineExtension f
    (∀t:ℝ,∃U:BoundedHolder E₂ ℝ 2 (1/4:ℝ≥0),
      EqOn U W (ball (microscopicEuclidean (t,0)) ρ)∧
      ∀z∈ball (microscopicEuclidean (t,0)) ρ,Δ W z=F z)∧
    ContDiffOn ℝ 2 W (nativeCornerStrip (-ρ/2) (ρ/2))∧
    (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 W)
      (closedBall (microscopicEuclidean (t,0)) (ρ/2))):=by
  intro W
  have hLoc(t:ℝ):∃U:BoundedHolder E₂ ℝ 2 (1/4:ℝ≥0),
      EqOn U W (ball (microscopicEuclidean (t,0)) ρ)∧
      ∀z∈ball (microscopicEuclidean (t,0)) ρ,Δ W z=F z:=by
    obtain ⟨K,hK⟩:=hH t
    obtain ⟨J,hJ⟩:=hF t
    have H:=evenLineExtension_weak_poisson (s:=t) (by positivity:0<2*ρ) hρr f F hf hN
      (α:=(1/4:ℝ≥0)) (β:=(1/4:ℝ≥0)) (by norm_num) (by norm_num) hK
      (hJ.mono inter_subset_left) hSmooth hEq
    obtain ⟨hu,hDu,hFu,hWeak⟩:=H
    rw [hEven] at hFu hWeak
    have hsub:closedBall (microscopicEuclidean (t,0)) (3*ρ/2)⊆closedBall (microscopicEuclidean (t,0)) (2*ρ):=
      closedBall_subset_closedBall (by linarith)
    obtain ⟨Ut,hUt,hPDE⟩:=euclidean_local_weak_poisson_schauder (n:=2) (by norm_num)
      (α:=(1/4:ℝ≥0)) (by norm_num) (by norm_num) hρ
      (microscopicEuclidean (t,0)) W F hu (hFu.mono hsub) (hDu.mono hsub)
      (fun φ hφ=>(hWeak φ hφ).2.2)
    refine ⟨Ut,hUt,?_⟩
    intro z hz
    rw [(InnerProductSpace.laplacian_congr_nhds (hUt.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz))).eq_of_nhds]
    exact hPDE z hz
  refine ⟨hLoc,?_,?_⟩
  · intro z hz
    let c:=microscopicEuclidean (z 0,0)
    have E:z-c=microscopicEuclidean (0,z 1):=by ext i;fin_cases i <;> simp [c,microscopicEuclidean]
    have hd:dist z c≤|z 1|:=by rw [dist_eq_norm,E];exact (microscopicEuclidean_norm_le _).trans_eq (by simp)
    have hz':z∈ball c ρ:=hd.trans_lt ((abs_lt.mpr ⟨by linarith [hz.1],hz.2⟩).trans (by linarith))
    obtain ⟨U,hU,_⟩:=hLoc (z 0)
    exact (U.contDiff.contDiffAt.congr_of_eventuallyEq
      (hU.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz'))).contDiffWithinAt
  · intro t
    obtain ⟨U,hU,_⟩:=hLoc t
    refine ⟨‖U‖₊,?_⟩
    have H:=((U.norm_le_iff ‖U‖₊).1 le_rfl).2
    have hsub:closedBall (microscopicEuclidean (t,0)) (ρ/2)⊆ball (microscopicEuclidean (t,0)) ρ:=
      closedBall_subset_ball (by linarith)
    intro x hx y hy
    rw [(hU.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hx))).iteratedFDeriv (𝕜:=ℝ) 2 |>.eq_of_nhds,
      (hU.symm.eventuallyEq_of_mem (isOpen_ball.mem_nhds (hsub hy))).iteratedFDeriv (𝕜:=ℝ) 2 |>.eq_of_nhds]
    exact H x y

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
