/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.NativeBoostConnectionReference5

@[expose] public noncomputable section

open Filter Finset Function Matrix Set
open scoped ContDiff BigOperators InnerProductSpace Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
open UnadaptedReslicing TruthMines.Core.Geometry.Lorentzian.CoordinateTensor

def nativeNonzeroCalibratedDomain5 (S : CompactT2HorizonShell3) (g : Sym2Field5) : Set Vec5 :=
  {x∈S.collarDomain5 | calR5 S g x≠0}

lemma nativeNonzeroCalibratedDomain_open5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) :
    IsOpen (nativeNonzeroCalibratedDomain5 S g) := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  have hc := (contDiffOn_calR5 D).continuousOn.continuousAt (S.isOpen_collarDomain5.mem_nhds hx.1)
  exact inter_mem (S.isOpen_collarDomain5.mem_nhds hx.1)
    (hc (isOpen_compl_singleton.mem_nhds (show calR5 S g x∈({0}:Set ℝ)ᶜ from hx.2)))

lemma nativeBoostVector_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (w : Vec5) :
    ContDiffOn ℝ ∞ (fun x=>calibratedBoostVector5 S g x w) (nativeNonzeroCalibratedDomain5 S g) := by
  let U:=nativeNonzeroCalibratedDomain5 S g
  have hX : MapsTo proj4 U S.U_shell := fun _ hx=>hx.1
  have hρ := (contDiffOn_calR5 D).mono (show U⊆S.collarDomain5 from fun _ hx=>hx.1)
  have hΓ := (contDiffOn_collingFactor4 D).comp contDiff_proj4.contDiffOn hX
  have hν := S.contDiffOn_gradR4.comp contDiff_proj4.contDiffOn hX
  have hT := ((tangentProj4CLM_smooth S).comp contDiff_proj4.contDiffOn hX).clm_apply
    (contDiffOn_const (c:=proj4 w))
  have hR : ContDiffOn ℝ ∞ (fun x=>⟪S.gradR4 (proj4 x),proj4 w⟫_ℝ) U :=
    hν.inner ℝ contDiffOn_const
  have hdΓ := ((contDiffOn_collingFactor4 D).fderiv_of_isOpen S.isOpen_shell (by simp)).comp
    contDiff_proj4.contDiffOn hX
  unfold calibratedBoostVector5 calibratedBoostSpatial4
  have he := contDiff_embed4_5.comp_contDiffOn (((contDiffOn_const (c:=w 0)).div hρ (fun _ hx=>hx.2)).prodMk
    (hT.add ((((hΓ.mul hρ).mul hR).add (hρ.mul (hdΓ.clm_apply hT))).smul hν)))
  refine he.congr (fun x hx=>?_); simp [Function.comp_apply,calR5,tangentProj4CLM_apply]

lemma nativeBoostMatrix_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x=>nativeBoostFrameMatrix5 S g x i j) (nativeNonzeroCalibratedDomain5 S g) := by
  simp_rw [nativeBoostFrameMatrix_basis5]
  exact (proj5CLM i).contDiff.comp_contDiffOn (nativeBoostVector_smooth5 D (basisVec5 j))

lemma nativeDilationChange_det_nonzero5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {h : ℝ} (hh : |h|≤1) (hn : h≠0) {x : Vec5} (hx : x∈nativeNonzeroCalibratedDomain5 S g) :
    (nativeDilationBoostChangeMatrix5 S g h x).det≠0 := by
  have hd:=nativeBoostDilation5_jacobian_det S hh hn hx.1
  rw [nativeDilationChange_matrix_identity5 S g hh hn hx.1 hx.2,Matrix.det_mul] at hd
  exact (mul_ne_zero_iff.mp hd).2

lemma nativeDilationChange_maps_nonzero5 (S : CompactT2HorizonShell3) (g : Sym2Field5)
    {h : ℝ} (hh : |h|≤1) (hn : h≠0) :
    MapsTo (nativeBoostDilation5 S h) (nativeNonzeroCalibratedDomain5 S g)
      (nativeNonzeroCalibratedDomain5 S g) := by
  intro x hx
  refine ⟨nativeBoostDilation5_maps S hh hx.1,?_⟩
  rw [nativeBoostDilation5_calibrated_radius S g hh hx.1]
  exact mul_ne_zero hn hx.2

lemma nativeDilationChangeInv_slice_smooth5
    {S : CompactT2HorizonShell3} {g : Sym2Field5} {Ω₁ Ω₂ : ℝ}
    (D : FiveDimMeridianOrthogonalHorizonData S g Ω₁ Ω₂) {h : ℝ} (hh : |h|<1) (hn : h≠0)
    (i j : Fin 5) :
    ContDiffOn ℝ ∞ (fun x=>(nativeDilationBoostChangeMatrix5 S g h x)⁻¹ i j)
      (nativeNonzeroCalibratedDomain5 S g) := by
  apply (nativeDilationBoostChangeInv_smooth5 D i j).comp
    (contDiffOn_const.prodMk contDiffOn_id)
  exact fun x hx=>⟨⟨⟨abs_lt.mp hh,hx.1⟩,hx.2⟩,nativeDilationChange_det_nonzero5 S g hh.le hn hx⟩

/-- Coordinate covariant derivative of a matrix of vector fields. -/
def nativeFrameCovDeriv5 (g : Sym2Field5) (B : Vec5→Matrix (Fin 5) (Fin 5) ℝ)
    (x : Vec5) (a : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  fun k j=>pderiv5 a (fun z=>B z k j) x+∑ s,christoffel5 g x k a s*B x s j

/-- Coefficients of the actual Levi-Civita connection in the moving
boosted frame, differentiating each frame vector in the direction of
the i-th boosted vector. -/
def nativeBoostConnection5 (S : CompactT2HorizonShell3) (g : Sym2Field5) (x : Vec5)
    (i : Fin 5) : Matrix (Fin 5) (Fin 5) ℝ :=
  let B:=nativeBoostFrameMatrix5 S g
  (B x)⁻¹*(∑ a : Fin 5,B x a i • nativeFrameCovDeriv5 g B x a)

lemma sum_empty_slots5 {ι : Type*} [Fintype ι] {J : ι→ι→ℝ} {T : ι→ℝ}
    (k : ι) (i : Fin 0→ι) :
    lowerPull (κ:=Fin 0) J (fun a _=>T a) k i=T k := by
  unfold lowerPull lowerWeight
  simp

lemma nativeFrameCovDeriv_transform5
    {U V : Set Vec5} (hu : IsOpen U) (hv : IsOpen V)
    {F : Vec5→Vec5} (hf : ContDiffOn ℝ ∞ F U) (hm : MapsTo F U V)
    {g : Sym2Field5} (hg : ∀ i j,ContDiffOn ℝ ∞ (fun y=>g y i j) V)
    (hs : ∀ y∈V,(g y).IsSymm)
    (hdg : ∀ z∈U,(pullbackSym2_5 F g z).det≠0) (hdG : ∀ y∈V,(g y).det≠0)
    {P B : Vec5→Matrix (Fin 5) (Fin 5) ℝ}
    (hP : ∀ i j,ContDiffOn ℝ ∞ (fun x=>P x i j) U)
    (hB : ∀ i j,ContDiffOn ℝ ∞ (fun y=>B y i j) V)
    (he : ∀ x∈U,jacobianMat5 F x*P x=B (F x))
    {x : Vec5} (hx : x∈U) (a : Fin 5) :
    jacobianMat5 F x*nativeFrameCovDeriv5 (pullbackSym2_5 F g) P x a=
      ∑ p : Fin 5,jacobianMat5 F x p a • nativeFrameCovDeriv5 g B (F x) p := by
  ext k j
  let T:=fun z k (_ : Fin 0→Fin 5)=>P z k j
  let T':=fun z k (_ : Fin 0→Fin 5)=>B z k j
  have hEq (z : Vec5) (hz : z∈U) (k : Fin 5) (i : Fin 0→Fin 5) :
      vectorPush (fun a b=>Coordinate.jacobian basisVec5 proj5CLM F z a b) (T z) k i=
      lowerPull (fun a b=>Coordinate.jacobian basisVec5 proj5CLM F z a b) (T' (F z)) k i := by
    rw [show lowerPull (fun a b=>Coordinate.jacobian basisVec5 proj5CLM F z a b) (T' (F z)) k i=B (F z) k j
      from sum_empty_slots5 k i]
    exact congrFun (congrFun (he z hz) k) j
  have ht := coordinateCovariant_pullback basisVec5 proj5CLM vec5_eq_sum_proj_basis hu hv hf hm hg hs
    (fun _ _=>rfl) hdg hdG (fun k _=>hP k j) (fun k _=>hB k j) hEq hx a k (fun i : Fin 0=>Fin.elim0 i)
  change (∑ s,jacobianMat5 F x k s*coordinateCovariant basisVec5 (pullbackSym2_5 F g) T x a s (fun i : Fin 0=>Fin.elim0 i))=
    ∑ l,lowerWeight (fun a b=>jacobianMat5 F x a b) (fun i : Fin 0=>Fin.elim0 i) l*
      (∑ p,jacobianMat5 F x p a*coordinateCovariant basisVec5 g T' (F x) p k l) at ht
  unfold coordinateCovariant covariantSlot lowerWeight T T' at ht
  simp only [Finset.univ_eq_empty,Finset.sum_empty,Finset.prod_empty,sub_zero,one_mul,Fintype.sum_unique] at ht
  rw [Matrix.mul_apply,Matrix.sum_apply]
  simp only [Matrix.smul_apply,smul_eq_mul,nativeFrameCovDeriv5]
  exact ht

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
