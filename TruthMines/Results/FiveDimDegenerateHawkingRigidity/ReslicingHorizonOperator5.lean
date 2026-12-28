/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Topology.Algebra.Group.Matrix
public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.ReslicingAmbientFields5

@[expose] public noncomputable section

open Filter Finset Function Matrix Metric Real Set
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def regularSectionShell (S : CompactT2HorizonShell3) (g : Sym2Field5) : Set Vec4 :=
  S.U_shell ∩ {q | (ambientSectionMetric S g q).det≠0}

lemma regularSectionShell_open {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    IsOpen (regularSectionShell S g) := by
  have hd : ContinuousOn (fun q => (ambientSectionMetric S g q).det) S.U_shell :=
    (Coordinate.smooth_det (ambientSectionMetric_smooth hg)).continuousOn
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have h := (hd q hq.1).continuousAt (S.isOpen_shell.mem_nhds hq.1)
  exact inter_mem (S.isOpen_shell.mem_nhds hq.1) (h.preimage_mem_nhds (isOpen_ne.mem_nhds hq.2))

lemma section_mem_regular {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {q : Vec4}
    (hq : q∈S.crossSectionSet3) :
    q∈regularSectionShell S g :=
  ⟨hq.1,(sectionGramMat4_posDef D hq).det_pos.ne'⟩

def connectionGradientEntries (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q : Vec4) (v : Grad4) (i j : Fin 4) : ℝ :=
  (∑ c : Fin 4,Coordinate.christoffel pderiv4 (ambientSectionMetric S g) q c i j*v (basisVec4 c))-
    (1/2:ℝ)*(ambientBcoeff S g q i*v (basisVec4 j)+ambientBcoeff S g q j*v (basisVec4 i))

def connectionGradientHess (S : CompactT2HorizonShell3) (g : Sym2Field5)
    (q : Vec4) (v : Grad4) : Hess4 :=
  hessOfEntries (connectionGradientEntries S g q v)

lemma connectionGradientHess_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => connectionGradientHess S g p.1 p.2)
      ((regularSectionShell S g)×ˢ univ) := by
  let U := regularSectionShell S g
  have hU := regularSectionShell_open hg
  have hG (i j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => ambientSectionMetric S g q i j) U :=
    (ambientSectionMetric_smooth hg i j).mono (fun _ h => h.1)
  have hΓ (c i j : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => Coordinate.christoffel pderiv4 (ambientSectionMetric S g) q c i j) U :=
    Coordinate.smooth_christoffel basisVec4 hU hG (fun _ h => h.2) c i j
  have hV (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => p.2 (basisVec4 i)) (U×ˢ univ) :=
    contDiffOn_snd.clm_apply contDiffOn_const
  have hB (i : Fin 4) : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => ambientBcoeff S g p.1 i) (U×ˢ univ) :=
    (ambientBcoeff_smooth hg i).comp contDiffOn_fst (fun _ hp => hp.1.1)
  unfold connectionGradientHess
  apply hessOfEntries_smooth
  intro i j
  unfold connectionGradientEntries
  exact (ContDiffOn.sum fun c _ =>
    ((hΓ c i j).comp contDiffOn_fst (fun _ hp => hp.1)).mul (hV c)).sub
    (contDiffOn_const.mul ((hB i).mul (hV j) |>.add ((hB j).mul (hV i))))

/-- The intrinsic overdetermined Hessian operator, evaluated through
the true tangent projection of the native compact section. -/
def horizonP (S : CompactT2HorizonShell3) (g : Sym2Field5) (f : Vec4→ℝ) (q : Vec4) : Hess4 :=
  pullHess (tangentProj4CLM S q)
    (fderiv ℝ (fderiv ℝ f) q-connectionGradientHess S g q (fderiv ℝ f q))

lemma horizonP_smooth {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell) :
    ContDiffOn ℝ (⊤ : ℕ∞) (horizonP S g f) (regularSectionShell S g) := by
  let U := regularSectionShell S g
  have hd : ContDiffOn ℝ (⊤ : ℕ∞) (fderiv ℝ f) S.U_shell := hf.fderiv_of_isOpen S.isOpen_shell (by simp)
  have hv : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => (q,fderiv ℝ f q)) U :=
    contDiffOn_id.prodMk (hd.mono (fun _ h => h.1))
  have hC0 : ContDiffOn ℝ (⊤ : ℕ∞) (fun p : Vec4×Grad4 => connectionGradientHess S g p.1 p.2)
      (U×ˢ univ) := connectionGradientHess_smooth hg
  have hm : MapsTo (fun q : Vec4 => (q,fderiv ℝ f q)) U (U×ˢ univ) := fun q hq => ⟨hq,mem_univ _⟩
  have hC : ContDiffOn ℝ (⊤ : ℕ∞) (fun q => connectionGradientHess S g q (fderiv ℝ f q)) U := by
    change ContDiffOn ℝ (⊤ : ℕ∞) ((fun p : Vec4×Grad4 => connectionGradientHess S g p.1 p.2) ∘
      (fun q : Vec4 => (q,fderiv ℝ f q))) U
    exact hC0.comp hv hm
  have hP : ContDiffOn ℝ (⊤ : ℕ∞) (tangentProj4CLM S) U :=
    (tangentProj4CLM_smooth S).mono (fun _ h => h.1)
  have hD : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => hessOfEntries (fun i j => pderiv4 i (pderiv4 j f) q)) U :=
    hessOfEntries_smooth (fun i j => (pderiv4_smooth S.isOpen_shell
      (pderiv4_smooth S.isOpen_shell hf j) i).mono (fun _ h => h.1))
  have hDC : ContDiffOn ℝ (⊤ : ℕ∞)
      (fun q => hessOfEntries (fun i j => pderiv4 i (pderiv4 j f) q)-
        connectionGradientHess S g q (fderiv ℝ f q)) U := hD.sub hC
  refine (pullHess_smooth hP hDC).congr fun q hq => ?_
  unfold horizonP
  rw [hess_of_entries_actual S.isOpen_shell hf hq.1]

lemma df_sectionChart (S : CompactT2HorizonShell3) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell)
    {x : Vec3} (hx : x∈beltDomain3) (a : Fin 3) :
    pderiv3 a (f ∘ sectionChartPoint S) x=
      fderiv ℝ f (sectionChartPoint S x) (sectionChartTangent S x a) := by
  have hd := ((hf.contDiffAt (S.isOpen_shell.mem_nhds (sectionChartPoint_mem S hx).1)).differentiableAt (by simp))
  have hX := ((sectionChartPoint_smooth S).contDiffAt (isOpen_beltDomain3.mem_nhds hx)).differentiableAt (by simp)
  unfold pderiv3 Coordinate.partialAlong sectionChartTangent
  rw [fderiv_comp x hd hX,ContinuousLinearMap.comp_apply]

lemma horizonP_belt {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimUnadaptedDegenerateHorizonData S g Ω₁ Ω₂) {f : Vec4→ℝ}
    (hf : ContDiffOn ℝ (⊤ : ℕ∞) f S.U_shell)
    (hr : ∀ q∈S.U_shell, f (retractSection S q)=f q)
    {x : Vec3} (hx : x∈beltDomain3) (a b : Fin 3) :
    horizonP S g f (sectionChartPoint S x) (sectionChartTangent S x a) (sectionChartTangent S x b)=
      covHess (S.sectionChartMetric3 g) (f ∘ sectionChartPoint S) x a b+
      (1/2:ℝ)*(rescaledTwist S g x a*pderiv3 b (f ∘ sectionChartPoint S) x+
        rescaledTwist S g x b*pderiv3 a (f ∘ sectionChartPoint S) x) := by
  let q := sectionChartPoint S x
  let u := sectionChartTangent S x a
  let v := sectionChartTangent S x b
  have hq := sectionChartPoint_mem S hx
  have he (w : Vec4) : fderiv ℝ f q w=∑ i : Fin 4,w i*fderiv ℝ f q (basisVec4 i) := by
    conv_lhs => rw [vec4_eq_sum_basis w,map_sum]
    simp
  unfold horizonP
  simp only [pullHess_apply]
  rw [tangentProj4CLM_fixed S (sectionChartTangent_orth S hx a),tangentProj4CLM_fixed S (sectionChartTangent_orth S hx b)]
  change (fderiv ℝ (fderiv ℝ f) q-connectionGradientHess S g q (fderiv ℝ f q)) u v=_
  simp only [_root_.sub_apply]
  rw [←hess_of_entries_actual S.isOpen_shell hf hq.1,hessOfEntries_eval]
  unfold connectionGradientHess
  rw [hessOfEntries_eval,covHess4_intrinsic D hf hr hx,ambientRescaledTwist_eq_belt D hx,
    ambientRescaledTwist_eq_belt D hx,df_sectionChart S hf hx,df_sectionChart S hf hx,
    ambientBcoeff_pair D.vacuum hq.1,ambientBcoeff_pair D.vacuum hq.1,he u,he v]
  change _= (∑ i : Fin 4,∑ j : Fin 4, covHess4 (ambientSectionMetric S g) f q i j*u i*v j)+_
  unfold connectionGradientEntries covHess4
  change (∑ i : Fin 4, ∑ j : Fin 4, pderiv4 i (pderiv4 j f) q * u i * v j)-_ = _
  simp only [Fin.sum_univ_four,pderiv4,Coordinate.partialAlong]
  ring

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
