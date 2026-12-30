/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.StationaryWaveFields5
public import TruthMines.Core.Analysis.ODE.InvariantFlow
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingIntrinsicHessian5

@[expose] public noncomputable section

open Filter Finset Set Function Matrix Metric
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Analysis.ODE

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

abbrev AuxMat5 := Fin 5 → Fin 5 → ℝ
abbrev AuxState5 := Vec4 × AuxMat5

def auxEntryCLM5 (i j : Fin 5) : AuxMat5→L[ℝ] ℝ :=
  (ContinuousLinearMap.proj j : (Fin 5→ℝ)→L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj i : AuxMat5→L[ℝ] (Fin 5→ℝ))

@[simp] lemma auxEntryCLM5_apply (i j : Fin 5) (A : AuxMat5) : auxEntryCLM5 i j A=A i j := rfl

def auxLinearRHS5 (B G : Vec4→AuxMat5) (q : Vec4) (A : AuxMat5) : AuxMat5 :=
  fun i j => (∑ k : Fin 5,B q k i*A k j)+(∑ k : Fin 5,B q k j*A i k)+G q i j

def auxRadialVectorField5 (S : CompactT2HorizonShell3) (B G : Vec4→AuxMat5)
    (p : AuxState5) : AuxState5 :=
  (S.gradR4 p.1,auxLinearRHS5 B G p.1 p.2)

/-- Linear auxiliary radial transport on the true tubular normal rays.
The compact family of initial tangent positions yields one common
signed radius of existence and smooth dependence. The statement is
independent of any globally chosen angular frame. -/
theorem exists_auxRadialFlow5 (S : CompactT2HorizonShell3) (B G : Vec4→AuxMat5)
    (hB : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun q => B q i j) S.U_shell)
    (hG : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun q => G q i j) S.U_shell) :
    ∃ r₁>0, r₁≤S.r₀ ∧ ∃ A : Vec4→AuxMat5,
      (∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun q => A q i j)
        (S.U_shell ∩ {q | S.r_fn q∈Ioo (-r₁) r₁})) ∧
      (∀ q∈S.crossSectionSet3,A q=0) ∧
      ∀ x∈S.U_shell,∀ _hx : S.r_fn x∈Ioo (-r₁) r₁,∀ i j : Fin 5,
        fderiv ℝ (fun q => A q i j) x (S.gradR4 x)=auxLinearRHS5 B G x (A x) i j := by
  let U : Set AuxState5 := S.U_shell ×ˢ univ
  let initial := fun q : Vec4 => (q,(0:AuxMat5))
  let K := initial '' S.crossSectionSet3
  let V := auxRadialVectorField5 S B G
  have hU : IsOpen U := S.isOpen_shell.prod isOpen_univ
  have hV : ContDiffOn ℝ (⊤ : ℕ∞) V U := by
    have hn : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : AuxState5=>S.gradR4 p.1) U :=
      S.contDiffOn_gradR4.comp contDiffOn_fst (fun _ h => h.1)
    refine hn.prodMk ?_
    apply contDiffOn_pi.mpr
    intro i
    apply contDiffOn_pi.mpr
    intro j
    have hB' (k l : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : AuxState5=>B p.1 k l) U :=
      (hB k l).comp contDiffOn_fst (fun _ h=>h.1)
    have hG' : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : AuxState5=>G p.1 i j) U :=
      (hG i j).comp contDiffOn_fst (fun _ h=>h.1)
    have hA (k l : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : AuxState5=>p.2 k l) U :=
      ((auxEntryCLM5 k l).contDiff.comp contDiff_snd).contDiffOn
    exact ((ContDiffOn.sum fun k _ => (hB' k i).mul (hA k j)).add
      (ContDiffOn.sum fun k _ => (hB' k j).mul (hA i k))).add hG'
  have hK : IsCompact K := (compact_crossSection S).image (continuous_id.prodMk continuous_const)
  have hKU : K⊆U := by
    rintro _ ⟨q,hq,rfl⟩
    exact ⟨hq.1,trivial⟩
  obtain ⟨δ,W,φ,hδ,hW,hKW,hWU,hsmooth,hmem,hzero,hderiv,_⟩ :=
    exists_contDiffOn_ode_flow_on_compact hU hK hKU hV
  have hflow (t : ℝ) (ht : t∈Ioo (-δ) δ) (x : AuxState5) (hx : x∈W) :
      φ t x∈U ∧ HasDerivAt (fun s => φ s x) (V (φ t x)) t :=
    ⟨hmem t ht x hx,hderiv t ht x hx⟩
  let r₁ := min δ S.r₀
  have hr₁ : 0<r₁ := lt_min hδ S.hr₀
  have hr_le : r₁≤S.r₀ := min_le_right _ _
  have hrδ : r₁≤δ := min_le_left _ _
  have htime {t : ℝ} (ht : t∈Ioo (-r₁) r₁) : t∈Ioo (-δ) δ :=
    ⟨by linarith [ht.1],ht.2.trans_le hrδ⟩
  have htimeS {t : ℝ} (ht : t∈Ioo (-r₁) r₁) : t∈Ioo (-S.r₀) S.r₀ :=
    ⟨by linarith [ht.1],ht.2.trans_le hr_le⟩
  have hinit (q : Vec4) (hq : q∈S.crossSectionSet3) : initial q∈W :=
    hKW (mem_image_of_mem initial hq)
  have hpos (q : Vec4) (hq : q∈S.crossSectionSet3) (t : ℝ) (ht : t∈Ioo (-r₁) r₁) :
      (φ t (initial q)).1=radialRay S t q := by
    let F := fun p : ℝ×Vec4=>S.gradR4 p.2
    have hF : ContDiffOn ℝ 1 F ((Set.univ : Set ℝ)×ˢ S.U_shell) :=
      (S.contDiffOn_gradR4.of_le (by simp)).comp contDiffOn_snd (fun _ h=>h.2)
    have ha (s : ℝ) (hs : s∈Ioo (-r₁) r₁) :
        HasDerivAt (fun t=>(φ t (initial q)).1) (S.gradR4 (φ s (initial q)).1) s := by
      have h := (ContinuousLinearMap.fst ℝ Vec4 AuxMat5).hasFDerivAt.comp_hasDerivAt s
        (hflow s (htime hs) _ (hinit q hq)).2
      exact h
    have hb (s : ℝ) (hs : s∈Ioo (-r₁) r₁) :
        HasDerivAt (fun t=>radialRay S t q) (S.gradR4 (radialRay S s q)) s := by
      rw [radialRay,S.gradR4_ray_eq hq.1 hq.2 (htimeS hs)]
      simpa [radialRay] using (((hasDerivAt_id s).smul_const (S.gradR4 q)).const_add q)
    have h := eqOn_of_hasDerivAt_Ioo (v:=F) (U:=Set.univ×ˢ S.U_shell)
      (f:=fun s=>(φ s (initial q)).1) (g:=fun s=>radialRay S s q)
      (isOpen_univ.prod S.isOpen_shell) hF (show (0:ℝ)∈Ioo (-r₁) r₁ from ⟨by linarith,hr₁⟩)
      (fun s hs=>⟨ha s hs,trivial,(hflow s (htime hs) _ (hinit q hq)).1.1⟩)
      (fun s hs=>⟨hb s hs,trivial,radialRay_mem S hq (htimeS hs)⟩)
      (by rw [hzero _ (hinit q hq)]; simp [initial,radialRay])
    exact h ht
  let A := fun x : Vec4 => (φ (S.r_fn x) (initial (retractSection S x))).2
  let W₁ := S.U_shell ∩ {x | S.r_fn x∈Ioo (-r₁) r₁}
  have hW₁ : IsOpen W₁ := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hd := (S.smooth_r.continuousOn z hz.1).continuousAt (S.isOpen_shell.mem_nhds hz.1)
    exact inter_mem (S.isOpen_shell.mem_nhds hz.1) (hd.preimage_mem_nhds (isOpen_Ioo.mem_nhds hz.2))
  have hAs : ContDiffOn ℝ (⊤ : ℕ∞) A W₁ := by
    have hmap : MapsTo (fun x : Vec4 => (S.r_fn x,initial (retractSection S x)))
        W₁ (Ioo (-δ) δ×ˢ W) := fun x hx=>⟨htime hx.2,hinit _ (retractSection_mem S hx.1)⟩
    have hp : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : Vec4 => (S.r_fn x,initial (retractSection S x))) W₁ :=
      ((S.smooth_r).prodMk ((retractSection_smooth S).prodMk contDiffOn_const)).mono (fun _ h=>h.1)
    exact contDiff_snd.comp_contDiffOn (hsmooth.comp hp hmap)
  refine ⟨r₁,hr₁,hr_le,A,fun i j => (auxEntryCLM5 i j).contDiff.comp_contDiffOn hAs,?_,?_⟩
  · intro q hq
    simp only [A,hq.2,retractSection_eq_self S hq,hzero _ (hinit q hq),initial]
  · intro x hx hxt i j
    let q := retractSection S x
    let r := S.r_fn x
    have hq : q∈S.crossSectionSet3 := retractSection_mem S hx
    have hxr : radialRay S r q=x := S.retract_ray_eq x hx
    have hgrad : S.gradR4 x=S.gradR4 q := by
      rw [←hxr]
      exact S.gradR4_ray_eq hq.1 hq.2 (htimeS hxt)
    have hposx : (φ r (initial q)).1=x := (hpos q hq r hxt).trans hxr
    have hφd := (hflow r (htime hxt) _ (hinit q hq)).2
    let hCL := (auxEntryCLM5 i j).comp (ContinuousLinearMap.snd ℝ Vec4 AuxMat5)
    have hdφ : HasDerivAt (fun t => (φ t (initial q)).2 i j)
        (auxLinearRHS5 B G x (A x) i j) r := by
      have hh := hCL.hasFDerivAt.comp_hasDerivAt r hφd
      have hh' : HasDerivAt (fun t => (φ t (initial q)).2 i j)
        (auxLinearRHS5 B G (φ r (initial q)).1 (φ r (initial q)).2 i j) r := by
        simpa [hCL,V,auxRadialVectorField5,Function.comp_def] using hh
      rw [hposx] at hh'
      exact hh'
    have hAcoord := (auxEntryCLM5 i j).contDiff.comp_contDiffOn hAs
    have hAat : DifferentiableAt ℝ (fun x => A x i j) x :=
      (hAcoord.contDiffAt (hW₁.mem_nhds ⟨hx,hxt⟩)).differentiableAt (by simp)
    have hray : HasDerivAt (fun t => radialRay S t q) (S.gradR4 q) r :=
      by simpa [radialRay] using (((hasDerivAt_id r).smul_const (S.gradR4 q)).const_add q)
    have hAat' : DifferentiableAt ℝ (fun x => A x i j) (radialRay S r q) := by rwa [hxr]
    have hchain := hAat'.hasFDerivAt.comp_hasDerivAt r hray
    rw [hxr,←hgrad] at hchain
    have hev : (fun t => A (radialRay S t q) i j)=ᶠ[nhds r]
        (fun t => (φ t (initial q)).2 i j) := by
      filter_upwards [isOpen_Ioo.mem_nhds hxt] with t ht
      unfold A
      rw [show S.r_fn (radialRay S t q)=t from S.ray_r_fn q hq.1 hq.2 t (htimeS ht),
        retractSection_radialRay S hq (htimeS ht)]
    exact hchain.unique (hdφ.congr_of_eventuallyEq hev)

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
