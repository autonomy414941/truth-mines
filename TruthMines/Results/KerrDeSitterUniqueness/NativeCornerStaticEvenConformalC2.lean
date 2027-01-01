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
    (hh:ContDiffOn ℝ 2 h (nativeCornerStrip (-a/2) (a/2)))
    (hHess:∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 h)
      (closedBall (microscopicEuclidean (t,0)) (a/2))):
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
  obtain ⟨M₀,hM₀⟩:=(isCompact_closedBall c b).exists_bound_of_continuousOn (hG.continuousOn.mono hsub)
  obtain ⟨K,hK⟩:=hHess t
  let M₁:=max M₀ 0
  let L₁:=‖iteratedFDeriv ℝ 2 h c‖+(K:ℝ)*b^(1/3:ℝ)
  have hM₁:0≤M₁:=le_max_right _ _
  have hL₁:0≤L₁:=by dsimp [L₁];positivity
  have hUB(z:E₂)(hz:z∈B):‖G z‖≤M₁:=(hM₀ z hz).trans (le_max_left _ _)
  have hL₀'(z:E₂)(hz:z∈B):‖fderiv ℝ G z‖≤L₁:=by
    have hsub':B⊆closedBall c (a/2):=closedBall_subset_closedBall hba.le
    have H:=hK.dist_le (hsub' hz) (mem_closedBall_self (by linarith:b≤a/2).trans' hb.le)
    rw [dist_eq_norm] at H
    have H':‖iteratedFDeriv ℝ 2 h z-iteratedFDeriv ℝ 2 h c‖≤(K:ℝ)*b^(1/3:ℝ):=by
      norm_num at H
      exact H.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow dist_nonneg hz (by norm_num)) K.coe_nonneg)
    rw [←norm_iteratedFDeriv_one G]
    change ‖iteratedFDeriv ℝ 1 (fderiv ℝ h) z‖≤L₁
    rw [norm_iteratedFDeriv_fderiv]
    have J:=norm_add_le (iteratedFDeriv ℝ 2 h z-iteratedFDeriv ℝ 2 h c) (iteratedFDeriv ℝ 2 h c)
    rw [sub_add_cancel] at J
    dsimp [L₁]
    linarith
  have hLipG(x:E₂)(hx:x∈B)(y:E₂)(hy:y∈B):‖G x-G y‖≤L₁*dist x y:=by
    have H:=(convex_closedBall c b).norm_image_sub_le_of_norm_fderiv_le
      (fun z hz=>(hG.contDiffAt (hU.mem_nhds (hsub hz))).differentiableAt (by simp))
      (fun z hz=>hL₀' z hz) hy hx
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

/-- Actual common signed strip C²/Holder data for the even conformal
extension. Only local Hessian constants are needed. -/
theorem staticCornerEvenConformal_C2_of_selected
    {Λ Dstar r R a ρ M W:ℝ}(hΛ:0<Λ)(hD:0<Dstar)(hr:0<r)(hrπ:r≤Real.pi/8)(hR:0<R)
    (hρ:0<ρ)(hρr:2*ρ<2*r)(hρR:4*ρ≤R/4)(hρa:2*ρ<a/2)(hρ1:4*ρ≤1)
    (hM:0≤M)(hW:0≤W)
    (v p σ conf g:E₂→ℝ)(upper:Bool)(Kc Kg:ℝ≥0)
    (hv:ContDiffOn ℝ ∞ v (nativeCornerStrip 0 (Real.pi/2)))
    (hp:ContDiffOn ℝ ∞ p (nativeCornerStrip 0 (Real.pi/2)))
    (hσ:ContDiffOn ℝ ∞ σ (nativeCornerStrip 0 (Real.pi/2)))
    (hpos:∀z∈nativeCornerStrip 0 (Real.pi/2),0<v z)
    (hQ:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ v z= -cornerStaticPotential Λ Dstar σ z*v z)
    (hP:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ p z=cornerStaticDrift v p z-cornerStaticPotential Λ Dstar σ z/2)
    (hS:∀z∈nativeCornerStrip 0 (Real.pi/2),Δ σ z= -cornerStaticDrift v p z-‖planarGradient p z‖^2)
    (hConf:ContDiffOn ℝ 1 conf (nativeCornerStrip (-R/2) (R/2)))
    (hB:∀z:E₂,|z 1|≤R/4→|conf z|≤M∧‖fderiv ℝ conf z‖≤W)
    (heConf:∀z∈nativeCornerStrip 0 (R/2),conf z=σ (polarAffine 0 (cornerNormalOffset upper) upper z))
    (hNconf:∀t:ℝ,partialDeriv 1 conf (microscopicEuclidean (t,0))=0)
    (hHconf:∀t:ℝ,HolderOnWith Kc (1/4:ℝ≥0) (fderiv ℝ conf)
      (closedBall (microscopicEuclidean (t,0)) (R/4)))
    (hg:ContDiffOn ℝ 1 g (nativeCornerStrip (-(2*r)) (2*r)))
    (heG:∀z∈nativeCornerStrip 0 (2*r),g z=cornerStaticRegularField v p upper
      (polarAffine 0 (cornerNormalOffset upper) upper z))
    (hNg:∀t:ℝ,partialDeriv 1 g (microscopicEuclidean (t,0))=0)
    (hHg:∀t:ℝ,HolderOnWith Kg (1/3:ℝ≥0) (fderiv ℝ g)
      (closedBall (microscopicEuclidean (t,0)) (2*r)))
    (hEvenC:ContDiffOn ℝ 2 (staticCornerRegularEvenFold g) (nativeCornerStrip (-a/2) (a/2)))
    (hEvenH:∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 (staticCornerRegularEvenFold g))
      (closedBall (microscopicEuclidean (t,0)) (a/2)))
    (hTrace:∀t:ℝ,conf (microscopicEuclidean (t,0))+g (microscopicEuclidean (t,0))=
      Real.log (cornerInwardDerivative v upper t)):
    let H:=staticCornerRegularEvenFold g
    let S:=evenLineExtension conf
    let W₀:=evenLineExtension (conf+g)
    let U:=nativeCornerStrip (-ρ/2) (ρ/2)
    ContDiffOn ℝ 2 H U∧ContDiffOn ℝ 2 S U∧ContDiffOn ℝ 2 W₀ U∧
      (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/3:ℝ≥0) (iteratedFDeriv ℝ 2 H)
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 S)
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (iteratedFDeriv ℝ 2 W₀)
        (closedBall (microscopicEuclidean (t,0)) (ρ/4)))∧
      (∀z∈U,Δ W₀ z=staticCornerEvenConformalSource Λ Dstar conf H z)∧
      (∀z∈nativeCornerStrip 0 (ρ/2),S z=σ (polarAffine 0 (cornerNormalOffset upper) upper z)∧
        H z=cornerStaticRegularField v p upper (polarAffine 0 (cornerNormalOffset upper) upper z))∧
      (∀t:ℝ,S (microscopicEuclidean (t,0))+H (microscopicEuclidean (t,0))=
        Real.log (cornerInwardDerivative v upper t))∧
      (∀t d:ℝ,S (microscopicEuclidean (t,-d))=S (microscopicEuclidean (t,d))∧
        H (microscopicEuclidean (t,-d))=H (microscopicEuclidean (t,d))):=by
  intro H S W₀ U
  let r':=min (2*r) (R/2)
  let f:=conf+g
  let F:=staticCornerEvenConformalSource Λ Dstar conf H
  let P:=nativeCornerStrip (-r') r'
  have hρ':2*ρ<r':=lt_min hρr (by linarith)
  have hr'g:r'≤2*r:=min_le_left _ _
  have hr'c:r'≤R/2:=min_le_right _ _
  have hg':P⊆nativeCornerStrip (-(2*r)) (2*r):=fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hc':P⊆nativeCornerStrip (-R/2) (R/2):=fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩
  have hf:ContDiffOn ℝ 1 f P:=(hConf.mono hc').add (hg.mono hg')
  have hPopen:IsOpen P:=nativeCornerStrip_open _ _
  have hN(t:ℝ):partialDeriv 1 f (microscopicEuclidean (t,0))=0:=by
    let c:=microscopicEuclidean (t,0)
    have hcP:c∈P:=⟨by change -r'<0;linarith,by change 0<r';linarith⟩
    change partialDeriv 1 (fun y=>conf y+g y) c=0
    rw [partialDeriv_add
      ((hConf.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hc' hcP))).differentiableAt (by simp))
      ((hg.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hg' hcP))).differentiableAt (by simp)),
      hNconf,hNg,add_zero]
  have hFD:∀t:ℝ,∃K:ℝ≥0,HolderOnWith K (1/4:ℝ≥0) (fderiv ℝ f)
      (closedBall (microscopicEuclidean (t,0)) (2*ρ)):=by
    intro t
    let c:=microscopicEuclidean (t,0)
    let B:=closedBall c (2*ρ)
    have hsubP:B⊆P:=by
      intro z hz
      have H:=abs_le.mp (cornerClosedBall_normal hz)
      exact ⟨by linarith [H.1],by linarith [H.2]⟩
    have hD(z:E₂)(hz:z∈B):fderiv ℝ f z=fderiv ℝ conf z+fderiv ℝ g z:=by
      change fderiv ℝ (conf+g) z=_
      exact (((hConf.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hc' (hsubP hz)))).differentiableAt (by simp)).hasFDerivAt.add
        ((hg.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hg' (hsubP hz)))).differentiableAt (by simp)).hasFDerivAt).fderiv
    have hsubC:B⊆closedBall c (R/4):=closedBall_subset_closedBall (by linarith)
    have hsubG:B⊆closedBall c (2*r):=closedBall_subset_closedBall (by linarith)
    refine ⟨Kc+Kg,?_⟩
    apply holder_from_dist
    intro x hx y hy
    change x∈B at hx
    change y∈B at hy
    by_cases hxy:x=y
    · subst y;simp
    have hd:dist x y≤1:=by
      have J:=dist_triangle x c y
      rw [dist_comm c y] at J
      linarith [show dist x c≤2*ρ from hx,show dist y c≤2*ρ from hy]
    have hcH:dist (fderiv ℝ conf x) (fderiv ℝ conf y)≤(Kc:ℝ)*(dist x y)^(1/4:ℝ):=by
      have J:=(hHconf t).dist_le (hsubC hx) (hsubC hy)
      norm_num at J
      exact J
    have hgH:dist (fderiv ℝ g x) (fderiv ℝ g y)≤(Kg:ℝ)*(dist x y)^(1/4:ℝ):=by
      have J:=(hHg t).dist_le (hsubG hx) (hsubG hy)
      norm_num at J
      exact J.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) hd (by norm_num)) Kg.coe_nonneg)
    rw [dist_eq_norm] at hcH hgH
    rw [dist_eq_norm,hD x hx,hD y hy,
      show (fderiv ℝ conf x+fderiv ℝ g x)-(fderiv ℝ conf y+fderiv ℝ g y)=
        (fderiv ℝ conf x-fderiv ℝ conf y)+(fderiv ℝ g x-fderiv ℝ g y) by abel]
    calc
      _≤‖fderiv ℝ conf x-fderiv ℝ conf y‖+‖fderiv ℝ g x-fderiv ℝ g y‖:=norm_add_le _ _
      _≤_:=by norm_num;nlinarith
  have hF:=staticCornerEvenConformalSource_holder hΛ hD hR (by positivity:0<2*ρ)
    (by linarith:2*(2*ρ)≤R/4) hρa (by linarith:2*(2*ρ)≤1) hM hW conf H hConf hB hEvenC hEvenH
  obtain ⟨hSmooth,hEq⟩:=staticCornerEvenConformal_positive_poisson (Λ:=Λ) (Dstar:=Dstar)
    (by linarith: r'≤Real.pi/2) v p σ conf g upper hv hp hσ hpos hQ hP hS
    (fun z hz=>heG z ⟨hz.1,hz.2.trans_le hr'g⟩)
    (fun z hz=>heConf z ⟨hz.1,hz.2.trans_le hr'c⟩)
  obtain ⟨hLoc,hWC,hWH⟩:=staticCornerEvenConformal_local_C2 hρ hρ' f F hf hN hFD hF hSmooth hEq
    (staticCornerEvenConformalSource_even Λ Dstar conf H)
  have hHC:ContDiffOn ℝ 2 H U:=hEvenC.mono (fun z hz=>⟨by linarith [hz.1],by linarith [hz.2]⟩)
  have hId:S=W₀-H:=by
    funext z
    change conf (evenNormalFold z)=conf (evenNormalFold z)+g (evenNormalFold z)-g (evenNormalFold z)
    ring
  have hSC:ContDiffOn ℝ 2 S U:=(hWC.sub hHC).congr (fun z _=>congrFun hId z)
  have hSmall(t:ℝ):closedBall (microscopicEuclidean (t,0)) (ρ/4)⊆U:=by
    intro z hz
    have J:=abs_le.mp (cornerClosedBall_normal hz)
    exact ⟨by linarith [J.1],by linarith [J.2]⟩
  refine ⟨hHC,hSC,hWC,?_,?_,?_,?_,?_,?_,?_⟩
  · intro t
    obtain ⟨K,hK⟩:=hEvenH t
    exact ⟨K,hK.mono (closedBall_subset_closedBall (by linarith))⟩
  · intro t
    obtain ⟨J,hJ⟩:=hWH t
    obtain ⟨K,hK⟩:=hEvenH t
    let c:=microscopicEuclidean (t,0)
    let B:=closedBall c (ρ/4)
    have hSubW:B⊆closedBall c (ρ/2):=closedBall_subset_closedBall (by linarith)
    have hSubH:B⊆closedBall c (a/2):=closedBall_subset_closedBall (by linarith)
    have h2(z:E₂)(hz:z∈B):iteratedFDeriv ℝ 2 S z=iteratedFDeriv ℝ 2 W₀ z-iteratedFDeriv ℝ 2 H z:=by
      rw [hId]
      exact iteratedFDeriv_sub_apply
        (hWC.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hSmall t hz)))
        (hHC.contDiffAt ((nativeCornerStrip_open _ _).mem_nhds (hSmall t hz)))
    refine ⟨J+K,?_⟩
    apply holder_from_dist
    intro x hx y hy
    change x∈B at hx
    change y∈B at hy
    by_cases hxy:x=y
    · subst y;simp
    have hd:dist x y≤1:=by
      have L₀:=dist_triangle x c y
      rw [dist_comm c y] at L₀
      linarith [show dist x c≤ρ/4 from hx,show dist y c≤ρ/4 from hy]
    have hJW:dist (iteratedFDeriv ℝ 2 W₀ x) (iteratedFDeriv ℝ 2 W₀ y)≤(J:ℝ)*(dist x y)^(1/4:ℝ):=by
      have L₀:=hJ.dist_le (hSubW hx) (hSubW hy)
      norm_num at L₀;exact L₀
    have hKH:dist (iteratedFDeriv ℝ 2 H x) (iteratedFDeriv ℝ 2 H y)≤(K:ℝ)*(dist x y)^(1/4:ℝ):=by
      have L₀:=hK.dist_le (hSubH hx) (hSubH hy)
      norm_num at L₀
      exact L₀.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge (dist_pos.mpr hxy) hd (by norm_num)) K.coe_nonneg)
    rw [dist_eq_norm] at hJW hKH
    rw [dist_eq_norm,h2 x hx,h2 y hy,
      show (iteratedFDeriv ℝ 2 W₀ x-iteratedFDeriv ℝ 2 H x)-(iteratedFDeriv ℝ 2 W₀ y-iteratedFDeriv ℝ 2 H y)=
        (iteratedFDeriv ℝ 2 W₀ x-iteratedFDeriv ℝ 2 W₀ y)-(iteratedFDeriv ℝ 2 H x-iteratedFDeriv ℝ 2 H y) by abel]
    calc
      _≤‖iteratedFDeriv ℝ 2 W₀ x-iteratedFDeriv ℝ 2 W₀ y‖+‖iteratedFDeriv ℝ 2 H x-iteratedFDeriv ℝ 2 H y‖:=norm_sub_le _ _
      _≤_:=by norm_num;nlinarith
  · intro t
    obtain ⟨K,hK⟩:=hWH t
    exact ⟨K,hK.mono (closedBall_subset_closedBall (by linarith))⟩
  · intro z hz
    let c:=microscopicEuclidean (z 0,0)
    have E:z-c=microscopicEuclidean (0,z 1):=by ext i;fin_cases i <;> simp [c,microscopicEuclidean]
    have hd:dist z c≤|z 1|:=by rw [dist_eq_norm,E];exact (microscopicEuclidean_norm_le _).trans_eq (by simp)
    have hz':z∈ball c ρ:=hd.trans_lt ((abs_lt.mpr ⟨by linarith [hz.1],hz.2⟩).trans (by linarith))
    obtain ⟨_,_,hPDE⟩:=hLoc (z 0)
    exact hPDE z hz'
  · intro z hz
    change conf (evenNormalFold z)=_∧g (evenNormalFold z)=_
    rw [evenNormalFold_fixed_nonneg hz.1.le]
    exact ⟨heConf z ⟨hz.1,by linarith [hz.2]⟩,heG z ⟨hz.1,by linarith [hz.2]⟩⟩
  · intro t
    change conf (evenNormalFold (microscopicEuclidean (t,0)))+
      g (evenNormalFold (microscopicEuclidean (t,0)))=_
    rw [evenNormalFold_fixed_nonneg (by norm_num [microscopicEuclidean])]
    exact hTrace t
  · intro t d
    have E:evenNormalFold (microscopicEuclidean (t,-d))=evenNormalFold (microscopicEuclidean (t,d)):=by
      ext i;fin_cases i <;> simp [evenNormalFold,microscopicEuclidean]
    change conf (evenNormalFold (microscopicEuclidean (t,-d)))=conf (evenNormalFold (microscopicEuclidean (t,d)))∧
      g (evenNormalFold (microscopicEuclidean (t,-d)))=g (evenNormalFold (microscopicEuclidean (t,d)))
    rw [E]
    exact ⟨rfl,rfl⟩

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
