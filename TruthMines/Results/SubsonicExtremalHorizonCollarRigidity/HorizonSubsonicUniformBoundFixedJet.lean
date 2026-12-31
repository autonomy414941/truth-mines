/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.SubsonicExtremalHorizonCollarRigidity.HorizonSubsonicUniformBoundAction
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Connected.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Nontrivial tangent isotropy at a fixed point

For the order-two element of the effective circle action, the ordinary
Bochner averaging map is a local diffeomorphism whenever its first jet
is trivial. The identity-jet fixed locus is relatively open and closed
in the connected section. This proves the required nontrivial first jet,
without assuming a codimension or an a priori description of the axis.
-/
@[expose] public noncomputable section
open Set Matrix Finset Filter TruthMines.Core.Geometry.Lorentzian
open scoped ContDiff Topology
namespace TruthMines.Results.SubsonicExtremalHorizonCollarRigidity

lemma uniform_half_involution (S : HorizonShell4) {x : E4} (hx : x∈S.U_shell) :
    S.rotFlow Real.pi (S.rotFlow Real.pi x)=x := by
  rw [← S.rot_add Real.pi Real.pi x hx,show Real.pi+Real.pi=2*Real.pi by ring,S.rot_period x hx]

lemma uniform_half_trivial_jet_local (S : HorizonShell4) {q : E4} (hq : q∈S.U_shell)
    (hfix : S.rotFlow Real.pi q=q)
    (hD : fderiv ℝ (S.rotFlow Real.pi) q=ContinuousLinearMap.id ℝ E4) :
    S.rotFlow Real.pi=ᶠ[𝓝 q] id := by
  let φ := S.rotFlow Real.pi
  let A := fun x : E4=>(1/2:ℝ) • (x+φ x)
  have hs := (uniform_rot_smooth S Real.pi).contDiffAt (S.isOpen_shell.mem_nhds hq)
  have hA : ContDiffAt ℝ ∞ A q := (contDiffAt_id.add hs).const_smul _
  have hφD : HasFDerivAt φ (fderiv ℝ φ q) q := (hs.differentiableAt (by simp)).hasFDerivAt
  have hd := ((hasFDerivAt_id q).add hφD).const_smul (1/2:ℝ)
  have hD' : fderiv ℝ φ q=ContinuousLinearMap.id ℝ E4 := hD
  have hlin : (1/2:ℝ) • (ContinuousLinearMap.id ℝ E4+fderiv ℝ φ q)=
      ContinuousLinearMap.id ℝ E4 := by
    rw [hD']
    ext v i
    simp only [_root_.smul_apply,_root_.add_apply,ContinuousLinearMap.id_apply,
      Pi.smul_apply,Pi.add_apply,smul_eq_mul]
    ring
  have hder : HasFDerivAt A (ContinuousLinearMap.id ℝ E4) q := by
    rw [hlin] at hd
    exact hd
  let e := hA.toOpenPartialHomeomorph A (f':=ContinuousLinearEquiv.refl ℝ E4) hder (by simp)
  have hqE : q∈e.source := hA.mem_toOpenPartialHomeomorph_source (f':=ContinuousLinearEquiv.refl ℝ E4) hder (by simp)
  have hφqE : φ q∈e.source := by
    change S.rotFlow Real.pi q ∈ e.source
    rw [hfix]
    exact hqE
  have hnear : ∀ᶠ x in 𝓝 q, φ x∈e.source :=
    hs.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hφqE)
  filter_upwards [e.open_source.mem_nhds hqE,hnear,S.isOpen_shell.mem_nhds hq] with x hx hφx hxs
  apply e.injOn hφx hx
  change A (φ x)=A x
  unfold A φ
  rw [uniform_half_involution S hxs,add_comm]

theorem uniform_half_no_identity_jet (S : HorizonShell4) {q : E4}
    (hq : q∈S.crossSection) (hfix : S.rotFlow Real.pi q=q)
    (hD : fderiv ℝ (S.rotFlow Real.pi) q=ContinuousLinearMap.id ℝ E4) : False := by
  let X := S.crossSection
  let : ConnectedSpace X := isConnected_iff_connectedSpace.mp S.connected_section
  let φ := S.rotFlow Real.pi
  let J := fderiv ℝ φ
  let F : Set X := {x | φ x.val=x.val ∧ J x.val=ContinuousLinearMap.id ℝ E4}
  have hs := uniform_rot_smooth S Real.pi
  have hφcont : Continuous (fun x : X=>φ x.val) :=
    (hs.continuousOn.mono (show X⊆S.U_shell from fun _ h=>h.1)).domRestrict
  have hJcont : Continuous (fun x : X=>J x.val) :=
    (((hs.fderiv_of_isOpen (m:=∞) S.isOpen_shell (by simp)).continuousOn).mono
      (show X⊆S.U_shell from fun _ h=>h.1)).domRestrict
  have hclosed : IsClosed F := (isClosed_eq hφcont continuous_subtype_val).inter
    (isClosed_eq hJcont continuous_const)
  have hopen : IsOpen F := by
    apply isOpen_iff_mem_nhds.mpr
    intro x hx
    have he := uniform_half_trivial_jet_local S x.property.1 hx.1 hx.2
    obtain ⟨V,hV,hVo,hxV⟩ := mem_nhds_iff.mp
      (show {y : E4 | φ y=y}∈𝓝 x.val from he)
    have hpre : ∀ᶠ y : X in 𝓝 x, y.val∈V :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hVo.mem_nhds hxV)
    filter_upwards [hpre] with y hy
    have he' : φ=ᶠ[𝓝 y.val] id := by
      filter_upwards [hVo.mem_nhds hy] with z hz
      exact hV hz
    exact ⟨hV hy,he'.fderiv_eq.trans (fderiv_id (𝕜:=ℝ))⟩
  have hall := IsClopen.eq_univ ⟨hclosed,hopen⟩
    (show F.Nonempty from ⟨⟨q,hq⟩,hfix,hD⟩)
  obtain ⟨x,hx,hr,hne⟩ := S.rot_effective Real.pi
    ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩
  have hmem : (⟨x,⟨hx,hr⟩⟩ : X)∈F := by rw [hall];exact mem_univ _
  exact hne hmem.1

lemma uniform_half_deriv_involution (S : HorizonShell4) {q : E4}
    (hq : q∈S.U_shell) (hfix : S.rotFlow Real.pi q=q) (v : E4) :
    fderiv ℝ (S.rotFlow Real.pi) q (fderiv ℝ (S.rotFlow Real.pi) q v)=v := by
  let φ := S.rotFlow Real.pi
  have hd := ((uniform_rot_smooth S Real.pi).contDiffAt (S.isOpen_shell.mem_nhds hq)).differentiableAt (by simp)
  have hfix' : φ q=q := hfix
  have hd' : DifferentiableAt ℝ φ (φ q) := by rw [hfix'];exact hd
  have he : φ ∘ φ =ᶠ[𝓝 q] id := by
    filter_upwards [S.isOpen_shell.mem_nhds hq] with x hx
    exact uniform_half_involution S hx
  have h := (fderiv_comp q hd' hd).symm.trans (he.fderiv_eq.trans (fderiv_id (𝕜:=ℝ)))
  rw [hfix'] at h
  exact DFunLike.congr_fun h v

lemma uniform_half_tangent_identity_implies_full (S : HorizonShell4) {q : E4}
    (hq : q∈S.U_shell) (hfix : S.rotFlow Real.pi q=q)
    (ht : ∀ u:E4,dot4 (S.gradR q) u=0→fderiv ℝ (S.rotFlow Real.pi) q u=u) :
    fderiv ℝ (S.rotFlow Real.pi) q=ContinuousLinearMap.id ℝ E4 := by
  let A := fderiv ℝ (S.rotFlow Real.pi) q
  let n := S.gradR q
  have hn : dot4 n n=1 := S.eikonal q hq
  have hAn : dot4 n (A n)=1 := by
    have h := uniform_rot_deriv_tangent S Real.pi hq n
    rw [hfix] at h
    exact h.trans hn
  let w := A n-n
  have hw : dot4 n w=0 := by
    change n ⬝ᵥ (A n-n)=0
    rw [dotProduct_sub,← dot4_eq_dotProduct,← dot4_eq_dotProduct,hAn,hn,sub_self]
  have hAw : A w=w := ht w hw
  have hA2 : A (A n)=n := uniform_half_deriv_involution S hq hfix n
  have he : n-A n=A n-n := by
    unfold w at hAw
    rw [map_sub,hA2] at hAw
    exact hAw
  have hAn' : A n=n := by
    ext i
    have h := congrFun he i
    simp only [Pi.sub_apply] at h
    linarith
  ext v i
  let c := dot4 n v
  let u := v-c • n
  have hu : dot4 n u=0 := by
    change n ⬝ᵥ (v-c • n)=0
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,← dot4_eq_dotProduct,← dot4_eq_dotProduct,hn,mul_one]
    exact sub_self _
  have hAu : A u=u := ht u hu
  unfold u at hAu
  rw [map_sub,map_smul,hAn'] at hAu
  have h : A v=v := (sub_left_inj).mp hAu
  exact congrFun h i

theorem uniform_axis_generator_nontrivial_tangent (S : HorizonShell4) {q : E4}
    (hq : q∈S.crossSection) (hZ : S.rotGen q=0) :
    ∃ u : E4,dot4 (S.gradR q) u=0 ∧ fderiv ℝ S.rotGen q u≠0 := by
  by_contra! h
  have hfix (t : ℝ) : S.rotFlow t q=q := uniform_axis_fixed S hq.1 hZ t
  have ht (u : E4) (hu : dot4 (S.gradR q) u=0) :
      fderiv ℝ (S.rotFlow Real.pi) q u=u := by
    have hd (t : ℝ) : HasDerivAt (fun θ=>fderiv ℝ (S.rotFlow θ) q u) 0 t := by
      have he := uniform_variational S t hq.1 u
      rw [hfix t] at he
      have htu : dot4 (S.gradR q) (fderiv ℝ (S.rotFlow t) q u)=0 := by
        have ht := uniform_rot_deriv_tangent S t hq.1 u
        rw [hfix t] at ht
        exact ht.trans hu
      rw [h _ htu] at he
      exact he
    have hc := is_const_of_deriv_eq_zero (fun t=>(hd t).differentiableAt) (fun t=>(hd t).deriv) Real.pi 0
    rw [uniform_rot_zero_deriv S hq.1,ContinuousLinearMap.id_apply] at hc
    exact hc
  exact uniform_half_no_identity_jet S hq (hfix Real.pi)
    (uniform_half_tangent_identity_implies_full S hq.1 (hfix Real.pi) ht)

end TruthMines.Results.SubsonicExtremalHorizonCollarRigidity
