/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Results.KerrDeSitterUniqueness.NativeTranslatedLimitRegularBounds
import Mathlib.Tactic

/-! The actual positive smooth axial factor, optical logarithm and
horizontal weight derivative of a represented cylinder limit. These
are the precise regularity inputs for the conditional pole and local
optical-family arguments. -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric Filter Function
open scoped Topology ContDiff NNReal Laplacian
open TruthMines.Core.Analysis.EllipticRegularity
open TruthMines.Core.Geometry.Lorentzian.Ernst.CircularNative
open TruthMines.Results.KerrDeSitterAreaAndTubeRigidity
open TruthMines.Results.KerrDeSitterUniqueness.RawCircular
open TruthMines.Results.KerrDeSitterUniqueness.RadialLift
open TruthMines.Results.KerrDeSitterUniqueness.AreaMetric
open TruthMines.Results.KerrDeSitterUniqueness.LocalDisk
namespace TruthMines.Results.KerrDeSitterUniqueness.BulkVariation

def translatedCylinderOrbitStrip (η:ℝ):Set OrbitPlane:=
  (univ:Set ℝ)×ˢIoo (-η) (Real.pi+η)

def translatedCylinderAreaFactor (v:Fin 4→E₂→ℝ)(p:OrbitPlane):ℝ:=
  v 1 (microscopicEuclidean p)*Real.exp (v 2 (microscopicEuclidean p))

def translatedCylinderOpticalLog (v:Fin 4→E₂→ℝ)(p:OrbitPlane):ℝ:=
  v 2 (microscopicEuclidean p)-Real.log (v 0 (microscopicEuclidean p))

theorem translatedCylinder_completionDensity_factor (J:ℝ)(v:Fin 4→E₂→ℝ):
    completionDensity (translatedCylinderComparisonFields J v)=
      fun p=>Real.sin p.2*translatedCylinderAreaFactor v p:=by
  funext p
  change v 1 (microscopicEuclidean p)*Real.sin p.2*Real.exp (v 2 (microscopicEuclidean p))=_
  unfold translatedCylinderAreaFactor
  ring

private theorem translatedCylinder_micro_maps (η:ℝ):
    MapsTo microscopicEuclidean (translatedCylinderOrbitStrip η) (nativeCornerStrip (-η) (Real.pi+η)):=
  fun _ hp=>hp.2

private theorem translatedCylinder_orbitStrip_open (η:ℝ):IsOpen (translatedCylinderOrbitStrip η):=
  isOpen_univ.prod isOpen_Ioo

private theorem translatedCylinder_principal_subset_orbitStrip {η:ℝ}(hη:0<η):
    infiniteAreaStrip⊆translatedCylinderOrbitStrip η:=by
  intro p hp
  exact ⟨mem_univ _,⟨by linarith [hp.2.1],by linarith [hp.2.2]⟩⟩

/-- Actual signed polar reflection for each packed profile on the
physical product strip. Only points within that strip are used. -/
theorem translatedCylinder_profile_even_on_orbitStrip {η:ℝ}{v:Fin 4→E₂→ℝ}
    (hr:∀i x y,microscopicEuclidean (x,y)∈nativeCornerStrip (-η) (Real.pi+η)→
        (microscopicEuclidean (x,-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,-y))=v i (microscopicEuclidean (x,y)))∧
        (microscopicEuclidean (x,2*Real.pi-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,2*Real.pi-y))=v i (microscopicEuclidean (x,y)))):
    ∀(i:Fin 4)(edge:ℝ),edge∈({0,Real.pi}:Set ℝ)→∀p∈translatedCylinderOrbitStrip η,
      (p.1,2*edge-p.2)∈translatedCylinderOrbitStrip η→
      v i (microscopicEuclidean (p.1,2*edge-p.2))=v i (microscopicEuclidean p):=by
  intro i edge he p hp hp'
  have hm:=translatedCylinder_micro_maps η hp
  rcases (show edge=0∨edge=Real.pi by simpa using he) with h|h
  · subst edge
    have e:2*(0:ℝ)-p.2= -p.2:=by ring
    rw [e] at hp' ⊢
    exact (hr i p.1 p.2 hm).1 (translatedCylinder_micro_maps η hp')
  · subst edge
    exact (hr i p.1 p.2 hm).2 (translatedCylinder_micro_maps η hp')

/-- Smooth genuine polar factor and optical logarithm on the signed
strip, and the true log-area metric on the positive principal band. -/
theorem translatedCylinder_geometry_regular {η J:ℝ}(hη:0<η)(hηπ:η≤Real.pi){v:Fin 4→E₂→ℝ}
    (hv:∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η)))
    (hf:∀K:Set E₂,IsCompact K→K⊆translatedCylinderPrincipal→∃m>0,∀z∈K,m≤v 0 z∧m≤v 1 z)
    (hr:∀i x y,microscopicEuclidean (x,y)∈nativeCornerStrip (-η) (Real.pi+η)→
        (microscopicEuclidean (x,-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,-y))=v i (microscopicEuclidean (x,y)))∧
        (microscopicEuclidean (x,2*Real.pi-y)∈nativeCornerStrip (-η) (Real.pi+η)→
          v i (microscopicEuclidean (x,2*Real.pi-y))=v i (microscopicEuclidean (x,y)))):
    let O:=translatedCylinderOrbitStrip η
    let A:=translatedCylinderAreaFactor v
    let b:=translatedCylinderOpticalLog v
    ContDiffOn ℝ ∞ A O∧(∀p∈O,0<A p)∧
      (∀edge∈({0,Real.pi}:Set ℝ),∀p∈O,(p.1,2*edge-p.2)∈O→A (p.1,2*edge-p.2)=A p)∧
      ContDiffOn ℝ ∞ b O∧
      (∀edge∈({0,Real.pi}:Set ℝ),∀p∈O,(p.1,2*edge-p.2)∈O→b (p.1,2*edge-p.2)=b p)∧
      ContDiffOn ℝ ∞ (translatedCylinderComparisonFields J v).k ((univ:Set ℝ)×ˢIoo 0 Real.pi):=by
  intro O A b
  have hP:=translatedCylinder_principal_subset_orbitStrip hη
  have hE:=translatedCylinder_profile_even_on_orbitStrip hr
  have hpos(p:OrbitPlane)(hp:p∈infiniteAreaStrip):
      0<v 0 (microscopicEuclidean p)∧0<v 1 (microscopicEuclidean p):=by
    have hK:({microscopicEuclidean p}:Set E₂)⊆translatedCylinderPrincipal:=singleton_subset_iff.mpr hp.2
    obtain ⟨m,hm,H⟩:=hf _ isCompact_singleton hK
    exact ⟨hm.trans_le (H _ (mem_singleton _)).1,hm.trans_le (H _ (mem_singleton _)).2⟩
  have hpos'(p:OrbitPlane)(hp:p∈O):
      0<v 0 (microscopicEuclidean p)∧0<v 1 (microscopicEuclidean p):=by
    by_cases h:p.2<0
    · have hp':(p.1,-p.2)∈infiniteAreaStrip:=⟨mem_univ _,⟨by linarith,by linarith [hp.2.1]⟩⟩
      have es:(p.1,2*(0:ℝ)-p.2)=(p.1,-p.2):=by congr 1;ring
      have e0:=hE 0 0 (by simp) p hp (by rw [es];exact hP hp')
      have e1:=hE 1 0 (by simp) p hp (by rw [es];exact hP hp')
      rw [es] at e0 e1
      have H:=hpos _ hp'
      exact ⟨e0 ▸ H.1,e1 ▸ H.2⟩
    by_cases h':Real.pi<p.2
    · have hp':(p.1,2*Real.pi-p.2)∈infiniteAreaStrip:=⟨mem_univ _,⟨by linarith [hp.2.2],by linarith⟩⟩
      have e0:=hE 0 Real.pi (by simp) p hp (hP hp')
      have e1:=hE 1 Real.pi (by simp) p hp (hP hp')
      have H:=hpos _ hp'
      exact ⟨e0 ▸ H.1,e1 ▸ H.2⟩
    exact hpos p ⟨mem_univ _,⟨le_of_not_gt h,le_of_not_gt h'⟩⟩
  have hs(i:Fin 4):ContDiffOn ℝ ∞ (v i∘microscopicEuclidean) O:=
    (hv i).comp microscopicEuclidean_smooth.contDiffOn (translatedCylinder_micro_maps η)
  refine ⟨(hs 1).mul (hs 2).exp,fun p hp=>mul_pos (hpos' p hp).2 (Real.exp_pos _),?_,
    (hs 2).sub ((hs 0).log (fun p hp=>(hpos' p hp).1.ne')),?_,?_⟩
  · intro edge he p hp hp'
    change v 1 (microscopicEuclidean (p.1,2*edge-p.2))*Real.exp (v 2 (microscopicEuclidean (p.1,2*edge-p.2)))=_
    rw [hE 1 edge he p hp hp',hE 2 edge he p hp hp']
    rfl
  · intro edge he p hp hp'
    change v 2 (microscopicEuclidean (p.1,2*edge-p.2))-Real.log (v 0 (microscopicEuclidean (p.1,2*edge-p.2)))=_
    rw [hE 0 edge he p hp hp',hE 2 edge he p hp hp']
    rfl
  · have sub:((univ:Set ℝ)×ˢIoo 0 Real.pi)⊆O:=fun p hp=>hP ⟨mem_univ _,Ioo_subset_Icc_self hp.2⟩
    change ContDiffOn ℝ ∞ (fun p:OrbitPlane=>v 2 (microscopicEuclidean p)+
      Real.log (v 1 (microscopicEuclidean p)*Real.sin p.2)) ((univ:Set ℝ)×ˢIoo 0 Real.pi)
    apply ((hs 2).mono sub).add
    apply (((hs 1).mono sub).mul (Real.contDiff_sin.comp contDiff_snd).contDiffOn).log
    intro p hp
    exact (mul_pos (hpos' p (sub hp)).2 (Real.sin_pos_of_pos_of_lt_pi hp.2.1 hp.2.2)).ne'

private theorem packed_horizontal_derivative_bound {η:ℝ}{f:E₂→ℝ}
    (hf:ContDiffOn ℝ ∞ f (nativeCornerStrip (-η) (Real.pi+η)))
    {p:OrbitPlane}(hp:p∈translatedCylinderOrbitStrip η){M:ℝ}
    (h:‖iteratedFDeriv ℝ 1 f (microscopicEuclidean p)‖≤M):
    |orbD 0 (f∘microscopicEuclidean) p|≤M:=by
  have hs:ContDiffOn ℝ ∞ (f∘microscopicEuclidean) (translatedCylinderOrbitStrip η):=
    hf.comp microscopicEuclidean_smooth.contDiffOn (translatedCylinder_micro_maps η)
  have hd:DifferentiableAt ℝ (f∘microscopicEuclidean) p:=
    (hs.contDiffAt ((translatedCylinder_orbitStrip_open η).mem_nhds hp)).differentiableAt (by simp)
  have ep:euclideanPlane (microscopicEuclidean p)=p:=rfl
  have E:((f∘microscopicEuclidean)∘euclideanPlane)=f:=by
    funext z
    change f (microscopicEuclidean (euclideanPlane z))=f z
    have e:microscopicEuclidean (euclideanPlane z)=z:=by ext i;fin_cases i <;> rfl
    rw [e]
  have H:=plane_partial (z:=microscopicEuclidean p) (by simpa only [ep] using hd) 0
  rw [E,ep] at H
  rw [←H,←Real.norm_eq_abs]
  unfold partialDeriv
  have hn:=h
  rw [norm_iteratedFDeriv_one] at hn
  exact ((fderiv ℝ f (microscopicEuclidean p)).le_opNorm (stdBasis 0)).trans
    (by rw [norm_stdBasis,mul_one];exact hn)

theorem translatedCylinder_weight_horizontal_derivative_bound {η J:ℝ}{v:Fin 4→E₂→ℝ}
    (hη:0<η)(hv:∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η)))
    {p:OrbitPlane}(hp:p∈infiniteAreaStrip){a M:ℝ}(ha:0<a)(hM:0≤M)
    (hv1:a≤v 1 (microscopicEuclidean p))
    (hD1:‖iteratedFDeriv ℝ 1 (v 1) (microscopicEuclidean p)‖≤M)
    (hD2:‖iteratedFDeriv ℝ 1 (v 2) (microscopicEuclidean p)‖≤M):
    |orbD 0 (completionDensity (translatedCylinderComparisonFields J v)) p|≤
      (M/a+M)*completionDensity (translatedCylinderComparisonFields J v) p:=by
  let O:=translatedCylinderOrbitStrip η
  let g:=v 1∘microscopicEuclidean
  let σ:=v 2∘microscopicEuclidean
  let A:=translatedCylinderAreaFactor v
  have hpO:p∈O:=translatedCylinder_principal_subset_orbitStrip hη hp
  have gs:ContDiffOn ℝ ∞ g O:=(hv 1).comp microscopicEuclidean_smooth.contDiffOn (translatedCylinder_micro_maps η)
  have σs:ContDiffOn ℝ ∞ σ O:=(hv 2).comp microscopicEuclidean_smooth.contDiffOn (translatedCylinder_micro_maps η)
  have gd:DifferentiableAt ℝ g p:=(gs.contDiffAt ((translatedCylinder_orbitStrip_open η).mem_nhds hpO)).differentiableAt (by simp)
  have σd:DifferentiableAt ℝ σ p:=(σs.contDiffAt ((translatedCylinder_orbitStrip_open η).mem_nhds hpO)).differentiableAt (by simp)
  have gD:|orbD 0 g p|≤M:=packed_horizontal_derivative_bound (hv 1) hpO hD1
  have σD:|orbD 0 σ p|≤M:=packed_horizontal_derivative_bound (hv 2) hpO hD2
  have gpos:0<g p:=ha.trans_le hv1
  have Eexp:orbD 0 (fun z=>Real.exp (σ z)) p=Real.exp (σ p)*orbD 0 σ p:=by
    change fderiv ℝ (Real.exp∘σ) p (planarBasis 0)=_
    rw [((Real.hasDerivAt_exp (σ p)).comp_hasFDerivAt p σd.hasFDerivAt).fderiv]
    simp [orbD]
  have AE:orbD 0 A p=orbD 0 g p*Real.exp (σ p)+g p*(Real.exp (σ p)*orbD 0 σ p):=by
    change orbD 0 (fun z=>g z*Real.exp (σ z)) p=_
    rw [orbD_mul_at gd σd.exp,Eexp]
  have hA:|orbD 0 A p|≤(M/a+M)*A p:=by
    have hratio:M≤(M/a)*g p:=by
      calc
        _=(M/a)*a:=(div_mul_cancel₀ _ ha.ne').symm
        _≤(M/a)*g p:=mul_le_mul_of_nonneg_left hv1 (div_nonneg hM ha.le)
    rw [AE]
    calc
      _≤|orbD 0 g p*Real.exp (σ p)|+|g p*(Real.exp (σ p)*orbD 0 σ p)|:=abs_add_le _ _
      _=|orbD 0 g p| *Real.exp (σ p)+g p*(Real.exp (σ p)*|orbD 0 σ p|):=by
        simp only [abs_mul,abs_of_pos (Real.exp_pos _),abs_of_pos gpos]
      _≤M*Real.exp (σ p)+g p*(Real.exp (σ p)*M):=by gcongr
      _=(M+g p*M)*Real.exp (σ p):=by ring
      _≤((M/a)*g p+g p*M)*Real.exp (σ p):=
        mul_le_mul_of_nonneg_right (add_le_add hratio le_rfl) (Real.exp_pos _).le
      _=(M/a+M)*A p:=by change _=(M/a+M)*(g p*Real.exp (σ p));ring
  have Ads:DifferentiableAt ℝ A p:=gd.mul σd.exp
  have Sd:DifferentiableAt ℝ (fun z:OrbitPlane=>Real.sin z.2) p:=(Real.contDiff_sin.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : OrbitPlane → ℝ))).differentiable (by simp) p
  have hsine:orbD 0 (fun z:OrbitPlane=>Real.sin z.2) p=0:=sineCoord_first 1 0 p
  have hw:0≤Real.sin p.2:=Real.sin_nonneg_of_nonneg_of_le_pi hp.2.1 hp.2.2
  rw [translatedCylinder_completionDensity_factor,orbD_mul_at Sd Ads,hsine,zero_mul,zero_add,abs_mul,abs_of_nonneg hw]
  calc
    _≤Real.sin p.2*((M/a+M)*A p):=mul_le_mul_of_nonneg_left hA hw
    _=_:=by ring

/-- A common horizontal derivative ratio for every actual represented
limit of the fixed-spin class. The vanishing sine factor is not
divided out at either axis. -/
theorem fixedSpin_translatedLimit_weight_derivative_bound {Λ J A δ η:ℝ}
    (hΛ:0<Λ)(hJ:J≠0)(hδ:0<δ)(hδπ:δ<Real.pi/2)(hη:0<η):
    ∃D≥0,∀(S:ℕ→Space)(T:(n:ℕ)→GlobalTwist (S n))(c:ℕ→ℝ),
      (∀n,(S n).Λ=Λ)→(∀n,(T n).J=J)→
      (∀n,(S n).horizonAreaLeft≤A)→(∀n,(S n).horizonAreaRight≤A)→
      Tendsto c atTop atTop→Tendsto (fun n=>(S n).μ*Real.pi-c n) atTop atTop→
      ∀v:Fin 4→E₂→ℝ,
      (∀i,ContDiffOn ℝ ∞ (v i) (nativeCornerStrip (-η) (Real.pi+η)))→
      (∀i (K:Set E₂),IsCompact K→K⊆nativeCornerStrip (-η) (Real.pi+η)→
        TendstoUniformlyOn (fun n=>translatedCylinderProfile (S n) (T n) (c n) i) (v i) atTop K∧
        ∀k:ℕ,TendstoUniformlyOn (fun n=>iteratedFDeriv ℝ k (translatedCylinderProfile (S n) (T n) (c n) i))
          (iteratedFDeriv ℝ k (v i)) atTop K)→
      ∀p∈infiniteAreaStrip,|orbD 0 (completionDensity (translatedCylinderComparisonFields J v)) p|≤
        D*completionDensity (translatedCylinderComparisonFields J v) p:=by
  obtain ⟨B,hB,K,hK,M,hM,H⟩:=fixedSpin_translatedLimit_uniform_regular_bounds (A:=A)
    hΛ hJ hδ hδπ hη 1
  refine ⟨M/Real.exp (-K)+M,by positivity,?_⟩
  intro S T c hS hT hAl hAr hleft hright v hv hconv p hp
  obtain ⟨hV,hσ,hjets⟩:=H S T c hS hT hAl hAr hleft hright v hconv (microscopicEuclidean p) hp.2
  exact translatedCylinder_weight_horizontal_derivative_bound hη hv hp (Real.exp_pos (-K)) hM
    hV.1 (hjets 1 (by decide) 1 le_rfl) (hjets 2 (by decide) 1 le_rfl)

end TruthMines.Results.KerrDeSitterUniqueness.BulkVariation
end
