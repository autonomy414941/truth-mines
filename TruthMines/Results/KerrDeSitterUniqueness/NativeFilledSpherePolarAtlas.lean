/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.KerrDeSitterUniqueness.NativeFilledSphereRadialCoordinates
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Tactic

/-! # The actual two polar cap charts of the filled three-sphere

Use the unit sphere of the real Hilbert product of two complex
planes. At the lower edge the first circle collapses, and at the
upper edge the second circle collapses. The remaining circle is
a genuine Mathlib Circle. The two normal disk and circle charts
cover the actual sphere; both directions are smooth and the
transition has its literal polar form. No metric is constructed. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped ContDiff Manifold Topology
namespace TruthMines.Results.KerrDeSitterUniqueness.FilledSphere

abbrev SphereAmbient:=WithLp 2 (ℂ × ℂ)
abbrev FilledS3:=sphere (0:SphereAmbient) 1
abbrev PolarCapCoords:=ℂ × Circle

instance filledSphere_finrank : Fact (Module.finrank ℝ SphereAmbient=3+1):=⟨by
  rw [(WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).toLinearEquiv.finrank_eq,
    Module.finrank_prod,Complex.finrank_real_complex]⟩

local instance : Fact (Module.finrank ℝ ℂ = 1+1) := ⟨Complex.finrank_real_complex⟩

local notation "IC" => 𝓘(ℝ,ℂ)
local notation "IA" => 𝓘(ℝ,SphereAmbient)
local notation "IP" => ModelWithCorners.prod (𝓘(ℝ,ℂ)) (𝓡 1)

/-- Components in collapsing and surviving order, with lower flag
false (first circle collapses), upper flag true (second collapses). -/
def capNormal (upper:Bool)(x:SphereAmbient):ℂ:=if upper then x.snd else x.fst
def capSurvivor (upper:Bool)(x:SphereAmbient):ℂ:=if upper then x.fst else x.snd

theorem capNormalSurvivor_norm_sq (upper:Bool)(z:FilledS3):
    ‖capNormal upper z.1‖^2+‖capSurvivor upper z.1‖^2=1:=by
  have H:=WithLp.prod_norm_sq_eq_of_L2 z.1
  rw [mem_sphere_zero_iff_norm.mp z.2,one_pow] at H
  cases upper
  · simpa [capNormal,capSurvivor] using H.symm
  · simpa [capNormal,capSurvivor,add_comm] using H.symm

def polarDisk : Set PolarCapCoords:={a|‖a.1‖<Real.pi/2}
def sphereCap (upper:Bool):Set FilledS3:={z|capSurvivor upper z.1≠0}

theorem polarDisk_eq:polarDisk=ball (0:ℂ) (Real.pi/2)×ˢ(univ:Set Circle):=by
  ext a
  simp only [polarDisk,mem_ofPred_eq,mem_prod,mem_ball_zero_iff,mem_univ,and_true]

theorem polarDisk_open:IsOpen polarDisk:=by
  rw [polarDisk_eq]
  exact isOpen_ball.prod isOpen_univ

theorem capNormal_smooth (upper:Bool):ContDiff ℝ ∞ (capNormal upper):=by
  cases upper
  · exact (WithLp.fstL 2 ℝ ℂ ℂ).contDiff
  · exact (WithLp.sndL 2 ℝ ℂ ℂ).contDiff

theorem capSurvivor_smooth (upper:Bool):ContDiff ℝ ∞ (capSurvivor upper):=by
  cases upper
  · exact (WithLp.sndL 2 ℝ ℂ ℂ).contDiff
  · exact (WithLp.fstL 2 ℝ ℂ ℂ).contDiff

theorem sphereCap_open (upper:Bool):IsOpen (sphereCap upper):=
  isOpen_ne.preimage ((capSurvivor_smooth upper).continuous.comp continuous_subtype_val)

theorem sphereCap_cover:sphereCap false∪sphereCap true=univ:=by
  apply eq_univ_of_forall
  intro z
  by_contra hz
  change ¬ (capSurvivor false z.1 ≠ 0 ∨ capSurvivor true z.1 ≠ 0) at hz
  have hz0 : z.1.snd=0 := not_not.mp (not_or.mp hz).1
  have hz1 : z.1.fst=0 := not_not.mp (not_or.mp hz).2
  have H:=capNormalSurvivor_norm_sq false z
  simp [capNormal,capSurvivor,hz0,hz1] at H

def polarCapAmbient (upper:Bool)(a:PolarCapCoords):SphereAmbient:=
  if upper then WithLp.toLp 2 (radialCos a.1 • (a.2:ℂ),radialSin a.1)
  else WithLp.toLp 2 (radialSin a.1,radialCos a.1 • (a.2:ℂ))

theorem polarCapAmbient_norm (upper:Bool)(a:PolarCapCoords):‖polarCapAmbient upper a‖=1:=by
  have hs:‖radialSin a.1‖^2+‖radialCos a.1 • (a.2:ℂ)‖^2=1:=by
    rw [norm_radialSin,norm_smul,Real.norm_eq_abs,Circle.norm_coe,mul_one,radialCos,
      sq_abs,sq_abs]
    exact Real.sin_sq_add_cos_sq _
  have H:‖polarCapAmbient upper a‖^2=1:=by
    rw [WithLp.prod_norm_sq_eq_of_L2]
    cases upper <;> simpa [polarCapAmbient,add_comm] using hs
  nlinarith [norm_nonneg (polarCapAmbient upper a)]

/-- The genuine sphere-valued polar map, smooth even through the
collapsed normal disk origin. -/
def polarCapMap (upper:Bool)(a:PolarCapCoords):FilledS3:=
  ⟨polarCapAmbient upper a,mem_sphere_zero_iff_norm.mpr (polarCapAmbient_norm upper a)⟩

theorem polarCap_components (upper:Bool)(a:PolarCapCoords):
    capNormal upper (polarCapMap upper a).1=radialSin a.1∧
    capSurvivor upper (polarCapMap upper a).1=radialCos a.1 • (a.2:ℂ):=by
  cases upper <;> exact ⟨rfl,rfl⟩

def sphereCapCoords (upper:Bool)(z:FilledS3):PolarCapCoords:=
  (radialArcsin (capNormal upper z.1),normalizeCircle (capSurvivor upper z.1))

theorem normal_lt_one_of_cap {upper:Bool}{z:FilledS3}(hz:z∈sphereCap upper):
    ‖capNormal upper z.1‖<1:=by
  have H:=capNormalSurvivor_norm_sq upper z
  have hc:0<‖capSurvivor upper z.1‖:=norm_pos_iff.mpr hz
  nlinarith [norm_nonneg (capNormal upper z.1),sq_pos_of_pos hc]

theorem polarCapMap_mem {upper:Bool}{a:PolarCapCoords}(ha:a∈polarDisk):
    polarCapMap upper a∈sphereCap upper:=by
  have ha':‖a.1‖<Real.pi/2:=ha
  have hcos:0<radialCos a.1:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,norm_nonneg a.1],ha'⟩
  change capSurvivor upper (polarCapMap upper a).1≠0
  rw [(polarCap_components upper a).2]
  exact smul_ne_zero hcos.ne' (Circle.coe_ne_zero a.2)

theorem sphereCapCoords_mem {upper:Bool}{z:FilledS3}(hz:z∈sphereCap upper):
    sphereCapCoords upper z∈polarDisk:=by
  change ‖radialArcsin (capNormal upper z.1)‖<Real.pi/2
  rw [norm_radialArcsin]
  exact Real.arcsin_lt_pi_div_two.mpr (normal_lt_one_of_cap hz)

theorem sphereCapCoords_polarCapMap {upper:Bool}{a:PolarCapCoords}(ha:a∈polarDisk):
    sphereCapCoords upper (polarCapMap upper a)=a:=by
  have ha':‖a.1‖<Real.pi/2:=ha
  have hcos:0<radialCos a.1:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos,norm_nonneg a.1],ha'⟩
  apply Prod.ext
  · change radialArcsin (capNormal upper (polarCapMap upper a).1)=a.1
    rw [(polarCap_components upper a).1,radialArcsin_radialSin _ ha']
  · change normalizeCircle (capSurvivor upper (polarCapMap upper a).1)=a.2
    rw [(polarCap_components upper a).2,normalizeCircle_smul_pos _ hcos]

theorem polarCapMap_sphereCapCoords {upper:Bool}{z:FilledS3}(hz:z∈sphereCap upper):
    polarCapMap upper (sphereCapCoords upper z)=z:=by
  let n:=capNormal upper z.1
  let s:=capSurvivor upper z.1
  have hn:‖n‖<1:=normal_lt_one_of_cap hz
  have H:=capNormalSurvivor_norm_sq upper z
  have hc:radialCos (radialArcsin n)=‖s‖:=by
    rw [radialCos,norm_radialArcsin,Real.cos_arcsin]
    have h:1-‖n‖^2=‖s‖^2:=by dsimp [n,s];linarith
    rw [h,Real.sqrt_sq (norm_nonneg _)]
  have hN:capNormal upper (polarCapMap upper (sphereCapCoords upper z)).1=capNormal upper z.1:=by
    rw [(polarCap_components _ _).1]
    exact radialSin_radialArcsin n hn
  have hS:capSurvivor upper (polarCapMap upper (sphereCapCoords upper z)).1=capSurvivor upper z.1:=by
    rw [(polarCap_components _ _).2]
    change radialCos (radialArcsin n) • (normalizeCircle s:ℂ)=s
    rw [hc,norm_smul_normalizeCircle]
  apply Subtype.ext
  apply (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).injective
  apply Prod.ext
  · cases upper
    · exact hN
    · exact hS
  · cases upper
    · exact hS
    · exact hN

theorem polarCapMap_smooth (upper:Bool):ContMDiff IP (𝓡 3) ∞ (polarCapMap upper):=by
  have hx:ContMDiff IP IC ∞ (Prod.fst:PolarCapCoords→ℂ):=contMDiff_fst
  have hc:ContMDiff IP IC ∞ (fun a:PolarCapCoords=>(a.2:ℂ)):=
    (contMDiff_coe_sphere (E:=ℂ) (n:=1)).comp contMDiff_snd
  have hsin:ContMDiff IP IC ∞ (fun a:PolarCapCoords=>radialSin a.1):=
    radialSin_smooth.contMDiff.comp hx
  have hcos:ContMDiff IP 𝓘(ℝ,ℝ) ∞ (fun a:PolarCapCoords=>radialCos a.1):=
    radialCos_smooth.contMDiff.comp hx
  have hsmul:ContDiff ℝ ∞ (fun x:ℝ × ℂ=>x.1 • x.2):=contDiff_fst.smul contDiff_snd
  have hs:ContMDiff IP IC ∞ (fun a:PolarCapCoords=>radialCos a.1 • (a.2:ℂ)):=
    hsmul.contMDiff.comp (hcos.prodMk_space hc)
  have hL:ContMDiff 𝓘(ℝ,ℂ × ℂ) IA ∞ (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm:=
    (WithLp.prodContinuousLinearEquiv 2 ℝ ℂ ℂ).symm.contDiff.contMDiff
  have hA:ContMDiff IP IA ∞ (polarCapAmbient upper):=by
    cases upper
    · exact hL.comp (hsin.prodMk_space hs)
    · exact hL.comp (hs.prodMk_space hsin)
  exact hA.codRestrict_sphere (fun a=>mem_sphere_zero_iff_norm.mpr (polarCapAmbient_norm upper a))

private theorem normalizeCircle_smoothAt {z:ℂ}(hz:z≠0):
    ContMDiffAt IC (𝓡 1) ∞ normalizeCircle z:=by
  let U:TopologicalSpace.Opens ℂ:=⟨{x:ℂ|x≠0},isOpen_ne⟩
  let A:ℂ→ℂ:=fun x=>‖x‖⁻¹ • x
  have hA(w:U):ContDiffAt ℝ ∞ A (w:ℂ):=
    ((contDiffAt_norm ℝ w.property).inv (norm_ne_zero_iff.mpr w.property)).smul contDiffAt_id
  have HA:ContMDiff IC IC ∞ (fun w:U=>A w):=by
    intro w
    exact contMDiffAt_subtype_iff.mpr (hA w).contMDiffAt
  have hb(w:U):A w∈sphere (0:ℂ) 1:=by
    change ‖(w:ℂ)‖⁻¹ • (w:ℂ) ∈ sphere (0:ℂ) 1
    rw [←normalizeCircle_coe w.property]
    exact (normalizeCircle (w:ℂ)).2
  have H:ContMDiff IC (𝓡 1) ∞ (fun w:U=>normalizeCircle (w:ℂ)):=by
    have H0:=HA.codRestrict_sphere (n:=1) hb
    have E:(fun w:U=>normalizeCircle (w:ℂ))=(Set.codRestrict (fun w:U=>A w) _ hb : U→Circle):=by
      funext w
      apply Circle.ext
      exact normalizeCircle_coe w.property
    rw [E]
    exact H0
  exact (contMDiffAt_subtype_iff (x:=(⟨z,hz⟩:U))).mp H.contMDiffAt

theorem sphereCapCoords_smoothOn (upper:Bool):
    ContMDiffOn (𝓡 3) IP ∞ (sphereCapCoords upper) (sphereCap upper):=by
  have hN:ContMDiff (𝓡 3) IC ∞ (fun z:FilledS3=>capNormal upper z.1):=
    (capNormal_smooth upper).contMDiff.comp contMDiff_coe_sphere
  have hS:ContMDiff (𝓡 3) IC ∞ (fun z:FilledS3=>capSurvivor upper z.1):=
    (capSurvivor_smooth upper).contMDiff.comp contMDiff_coe_sphere
  intro z hz
  have hB:capNormal upper z.1∈ball (0:ℂ) 1:=mem_ball_zero_iff.mpr (normal_lt_one_of_cap hz)
  have hA:=((radialArcsin_smoothOn.contDiffAt (isOpen_ball.mem_nhds hB)).contMDiffAt).comp z hN.contMDiffAt
  have hC:ContMDiffAt (𝓡 3) (𝓡 1) ∞
      (fun z:FilledS3=>normalizeCircle (capSurvivor upper z.1)) z:=
    (normalizeCircle_smoothAt hz).comp z hS.contMDiffAt
  exact (hA.prodMk hC).contMDiffWithinAt

/-- The actual normal disk times surviving circle is smoothly
equivalent to the corresponding open cap of the genuine sphere. -/
def spherePolarCapEquiv (upper:Bool):OpenPartialHomeomorph PolarCapCoords FilledS3 where
  toFun:=polarCapMap upper
  invFun:=sphereCapCoords upper
  source:=polarDisk
  target:=sphereCap upper
  map_source':=fun {_} h=>polarCapMap_mem h
  map_target':=fun {_} h=>sphereCapCoords_mem h
  left_inv':=fun {_} h=>sphereCapCoords_polarCapMap h
  right_inv':=fun {_} h=>polarCapMap_sphereCapCoords h
  continuousOn_toFun:=(polarCapMap_smooth upper).continuous.continuousOn
  continuousOn_invFun:=(sphereCapCoords_smoothOn upper).continuousOn
  open_source:=polarDisk_open
  open_target:=sphereCap_open upper

theorem spherePolarCapEquiv_smooth (upper:Bool):
    ContMDiffOn IP (𝓡 3) ∞ (spherePolarCapEquiv upper) (spherePolarCapEquiv upper).source ∧
    ContMDiffOn (𝓡 3) IP ∞ (spherePolarCapEquiv upper).symm (spherePolarCapEquiv upper).target:=by
  change ContMDiffOn IP (𝓡 3) ∞ (polarCapMap upper) polarDisk ∧
    ContMDiffOn (𝓡 3) IP ∞ (sphereCapCoords upper) (sphereCap upper)
  exact ⟨(polarCapMap_smooth upper).contMDiffOn,sphereCapCoords_smoothOn upper⟩

/-- The two caps genuinely overlap precisely when the collapsing
normal coordinate is nonzero. -/
theorem polarCap_overlap_iff {upper:Bool}{a:PolarCapCoords}(ha:a∈polarDisk):
    polarCapMap upper a∈sphereCap (!upper) ↔ a.1≠0:=by
  have ha':‖a.1‖<Real.pi/2:=ha
  have E:capSurvivor (!upper) (polarCapMap upper a).1=radialSin a.1:=by
    cases upper <;> rfl
  change capSurvivor (!upper) (polarCapMap upper a).1≠0 ↔ _
  rw [E,←norm_ne_zero_iff,norm_radialSin_of_lt _ ha']
  constructor
  · intro h hz
    simp [hz] at h
  · intro h
    exact (Real.sin_pos_of_pos_of_lt_pi (norm_pos_iff.mpr h) (by linarith [Real.pi_pos])).ne'

/-- The literal transition on the genuine two-cap overlap: the
other normal radius is π/2−d and the surviving circle is the old
normal direction. -/
theorem spherePolarCap_transition {upper:Bool}{a:PolarCapCoords}
    (ha:a∈polarDisk)(h0:a.1≠0):
    sphereCapCoords (!upper) (polarCapMap upper a)=
      ((Real.pi/2-‖a.1‖) • (a.2:ℂ),normalizeCircle a.1):=by
  have ha':‖a.1‖<Real.pi/2:=ha
  have hd:0<‖a.1‖:=norm_pos_iff.mpr h0
  have hc:0<Real.cos ‖a.1‖:=Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos],ha'⟩
  have hsin:0<Real.sin ‖a.1‖:=Real.sin_pos_of_pos_of_lt_pi hd (by linarith [Real.pi_pos])
  have hN:capNormal (!upper) (polarCapMap upper a).1=radialCos a.1 • (a.2:ℂ):=by
    cases upper <;> rfl
  have hS:capSurvivor (!upper) (polarCapMap upper a).1=radialSin a.1:=by
    cases upper <;> rfl
  apply Prod.ext
  · change radialArcsin (capNormal (!upper) (polarCapMap upper a).1)=_
    rw [hN,radialCos,radialArcsin_polar _ hc.le,←Real.sin_pi_div_two_sub,
      Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith)]
  · change normalizeCircle (capSurvivor (!upper) (polarCapMap upper a).1)=_
    have J:radialSin a.1=Real.sin ‖a.1‖ • (normalizeCircle a.1:ℂ):=by
      calc
        radialSin a.1 = radialSin (‖a.1‖ • (normalizeCircle a.1:ℂ)) :=
          congrArg radialSin (norm_smul_normalizeCircle a.1).symm
        _ = _ := radialSin_polar _ hd.le _
    rw [hS,J,normalizeCircle_smul_pos _ hsin]

theorem spherePolarCap_transition_smooth (upper:Bool):
    ContMDiffOn IP IP ∞ (sphereCapCoords (!upper) ∘ polarCapMap upper)
      (polarDisk∩{a:PolarCapCoords|a.1≠0}):=by
  apply (sphereCapCoords_smoothOn (!upper)).comp (polarCapMap_smooth upper).contMDiffOn
  intro a ha
  exact (polarCap_overlap_iff ha.1).mpr ha.2

/-- The exact collapsed circle at either filled edge. -/
theorem spherePolarCap_origin (c:Circle):
    (polarCapMap false (0,c)).1=WithLp.toLp 2 ((0:ℂ),(c:ℂ)) ∧
    (polarCapMap true (0,c)).1=WithLp.toLp 2 ((c:ℂ),(0:ℂ)):=by
  simp [polarCapMap,polarCapAmbient]

/-- The lower and upper normal charts realize exactly the original
angular coordinate: φ collapses at θ=0, τ at θ=π/2. -/
theorem spherePolarCap_angles {θ:ℝ}(hθ:θ∈Icc 0 (Real.pi/2))(φ τ:ℝ):
    let z:=WithLp.toLp 2 (Real.sin θ • (Circle.exp φ:ℂ),Real.cos θ • (Circle.exp τ:ℂ))
    (polarCapMap false (θ • (Circle.exp φ:ℂ),Circle.exp τ)).1=z ∧
    (polarCapMap true ((Real.pi/2-θ) • (Circle.exp τ:ℂ),Circle.exp φ)).1=z:=by
  intro z
  have hN(r:ℝ)(hr:0≤r)(c:Circle):‖r • (c:ℂ)‖=r:=by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hr,Circle.norm_coe,mul_one]
  have hR:0≤Real.pi/2-θ:=sub_nonneg.mpr hθ.2
  constructor
  · change WithLp.toLp 2 (radialSin (θ • (Circle.exp φ:ℂ)),
      radialCos (θ • (Circle.exp φ:ℂ)) • (Circle.exp τ:ℂ))=z
    rw [radialSin_polar _ hθ.1,radialCos,hN _ hθ.1]
  · change WithLp.toLp 2 (radialCos ((Real.pi/2-θ) • (Circle.exp τ:ℂ)) • (Circle.exp φ:ℂ),
      radialSin ((Real.pi/2-θ) • (Circle.exp τ:ℂ)))=z
    rw [radialSin_polar _ hR,radialCos,hN _ hR,Real.sin_pi_div_two_sub,Real.cos_pi_div_two_sub]

end TruthMines.Results.KerrDeSitterUniqueness.FilledSphere
