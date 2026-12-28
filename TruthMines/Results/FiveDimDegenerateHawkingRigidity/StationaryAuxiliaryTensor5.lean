/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.AuxiliaryRadialFlow5

@[expose] public noncomputable section

open Filter Finset Set Function Matrix
open scoped ContDiff Real Topology
open TruthMines.Core.Geometry.Lorentzian

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity
namespace UnadaptedReslicing

def ikAuxConnectionAlong5 (g : Sym2Field5) (L : VecField5) (x : Vec5) : AuxMat5 :=
  fun k i => ∑ μ : Fin 5,L x μ*christoffel5 g x k μ i

def ikAuxSource5 (g : Sym2Field5) (Z L : VecField5) (x : Vec5) : AuxMat5 :=
  fun i j => (∑ μ : Fin 5,covDerivVec10_5 g L x j μ*lieDerivMetric5 Z g x i μ)-
    (∑ μ : Fin 5,covDerivVec10_5 g L x i μ*lieDerivMetric5 Z g x j μ)

lemma ikAuxSource5_skew (g : Sym2Field5) (Z L : VecField5) (x : Vec5) (i j : Fin 5) :
    ikAuxSource5 g Z L x j i= -ikAuxSource5 g Z L x i j := by
  unfold ikAuxSource5
  ring

/-- The genuine auxiliary antisymmetric tensor for the 5D
Ionescu–Klainerman system on a uniformly small stationary collar.
Constructed by the smooth radial flow, with actual metric connection
coefficients and zero initial value at every horizon point. -/
theorem exists_stationary_IK_aux5
    {S : CompactT2HorizonShell3} {g : Sym2Field5}
    (hg : SatisfiesEinsteinVacuum5 g S.collarDomain5)
    (hInv : ∀ s : ℝ,∀ x∈S.collarDomain5,g (x+s • basisVec5 0)=g x)
    (Ω₁ Ω₂ : ℝ) :
    ∃ r₁>0,r₁≤S.r₀ ∧ ∃ A : Sym2Field5,
      (∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>A x i j) (S.subcollarSet5 r₁)) ∧
      (∀ x i j,A x j i= -A x i j) ∧
      (∀ x∈S.horizonSet5,A x=0) ∧
      (∀ s : ℝ,∀ x : Vec5,A (x+s • basisVec5 0)=A x) ∧
      ∀ x∈S.subcollarSet5 r₁,∀ i j : Fin 5,
        (∑ μ : Fin 5,S.radialDir5 x μ*IKFive.covDerivSym2_5 g A x μ i j)=
          ikAuxSource5 g (torusLinGen5 Ω₁ Ω₂) S.radialDir5 x i j := by
  let Z := torusLinGen5 Ω₁ Ω₂
  let L := S.radialDir5
  let B := fun q : Vec4=>ikAuxConnectionAlong5 g L (embed4_5 0 q)
  let G := fun q : Vec4=>ikAuxSource5 g Z L (embed4_5 0 q)
  have hL := radialDir5_smooth S
  have hZ : ContDiffOn ℝ (⊤ : ℕ∞) Z S.collarDomain5 :=
    (contDiff_torusLinGen5 Ω₁ Ω₂).contDiffOn
  have hchr := IKFive.contDiffOn_christoffel5 S.isOpen_collarDomain5 hg.smooth
    (fun x hx=>(hg.lorentzian x hx).det_neg.ne)
  have hg0 : ContDiff ℝ (⊤ : ℕ∞) (embed4_5 0) :=
    contDiff_embed4_5.comp (contDiff_const.prodMk contDiff_id)
  have hEmbed : MapsTo (embed4_5 0) S.U_shell S.collarDomain5 := fun q hq=>embedSection_maps S hq
  have hcovL (i j : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>covDerivVec10_5 g L x i j) S.collarDomain5 :=
    (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (IKFive.smoothComponent5 hL j) i).add
      (ContDiffOn.sum fun k _ => (hchr j i k).mul (IKFive.smoothComponent5 hL k))
  have hlie (i j : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>lieDerivMetric5 Z g x i j) S.collarDomain5 :=
    ((ContDiffOn.sum fun k _=>(IKFive.smoothComponent5 hZ k).mul
      (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (hg.smooth i j) k)).add
      (ContDiffOn.sum fun k _=>(hg.smooth k j).mul
        (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (IKFive.smoothComponent5 hZ k) i))).add
      (ContDiffOn.sum fun k _=>(hg.smooth i k).mul
        (contDiffOn_pderiv5_of_isOpen S.isOpen_collarDomain5 (IKFive.smoothComponent5 hZ k) j))
  have hB (k i : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q=>B q k i) S.U_shell :=
    (ContDiffOn.sum fun μ _=>(IKFive.smoothComponent5 hL μ).mul (hchr k μ i)).comp hg0.contDiffOn hEmbed
  have hG (i j : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun q=>G q i j) S.U_shell :=
    ((ContDiffOn.sum fun μ _=>(hcovL j μ).mul (hlie i μ)).sub
      (ContDiffOn.sum fun μ _=>(hcovL i μ).mul (hlie j μ))).comp hg0.contDiffOn hEmbed
  obtain ⟨r₁,hr₁,hrLe,A₀,hA₀,hA₀zero,hA₀deriv⟩ := exists_auxRadialFlow5 S B G hB hG
  let U := S.subcollarSet5 r₁
  let Araw := fun x : Vec5=>A₀ (proj4 x)
  let A : Sym2Field5 := fun x i j=>(1/2:ℝ)*(Araw x i j-Araw x j i)
  have hU : IsOpen U := isOpen_subcollarDomain5 S r₁
  have hAs (i j : Fin 5) : ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>Araw x i j) U := by
    apply (hA₀ i j).comp contDiff_proj4.contDiffOn
    intro x hx
    exact ⟨hx.1,abs_lt.mp hx.2⟩
  have hA : ∀ i j,ContDiffOn ℝ (⊤ : ℕ∞) (fun x=>A x i j) U :=
    fun i j=>contDiffOn_const.mul ((hAs i j).sub (hAs j i))
  have hTime (x : Vec5) : embed4_5 0 (proj4 x)+x 0 • basisVec5 0=x := by
    ext i; fin_cases i <;> simp [embed4_5,proj4,mkVec4,mkVec5,basisVec5,EuclideanSpace.single]
  have hLI : ∀ s : ℝ,∀ x∈S.collarDomain5,L (x+s • basisVec5 0)=L x :=
    fun s x _=>radialDir5_time_invariant S s x
  have hZI : ∀ s : ℝ,∀ x∈S.collarDomain5,Z (x+s • basisVec5 0)=Z x :=
    fun s x _=>torusLinGen5_time_invariant Ω₁ Ω₂ s x
  have hBeq (x : Vec5) (hx : x∈S.collarDomain5) :
      B (proj4 x)=ikAuxConnectionAlong5 g L x := by
    ext k i
    unfold B ikAuxConnectionAlong5
    have heL := hLI (x 0) _ (hEmbed hx)
    have heC := christoffel5_time_invariant hg.smooth hInv (x 0) _ (hEmbed hx)
    rw [hTime x] at heL heC
    simp_rw [heL,heC]
  have hGeq (x : Vec5) (hx : x∈S.collarDomain5) :
      G (proj4 x)=ikAuxSource5 g Z L x := by
    ext i j
    unfold G ikAuxSource5
    have heL := covDerivVec10_5_time_invariant hg.smooth hL hInv hLI (x 0) _ (hEmbed hx)
    have heZ := lieDerivMetric5_time_invariant hg.smooth hZ hInv hZI (x 0) _ (hEmbed hx)
    rw [hTime x] at heL heZ
    change ∀ a b : Fin 5,covDerivVec10_5 g L x a b=covDerivVec10_5 g L (embed4_5 0 (proj4 x)) a b at heL
    simp_rw [heL,heZ]
  have hRawEq (x : Vec5) (hx : x∈U) (i j : Fin 5) :
      ∑ μ : Fin 5,L x μ*pderiv5 μ (fun z=>Araw z i j) x=
        auxLinearRHS5 (fun z=>ikAuxConnectionAlong5 g L (embed4_5 0 z))
          (fun z=>ikAuxSource5 g Z L (embed4_5 0 z)) (proj4 x) (Araw x) i j := by
    let f := fun q=>A₀ q i j
    have hq := S.isOpen_shell.mem_nhds hx.1
    have hd := (S.smooth_r.continuousOn _ hx.1).continuousAt hq
    have hN := inter_mem hq (hd.preimage_mem_nhds (isOpen_Ioo.mem_nhds (abs_lt.mp hx.2)))
    have hdf := ((hA₀ i j).contDiffAt hN).differentiableAt (by simp)
    have hproj : proj4=(spatialProj45CLM : Vec5→Vec4) :=
      funext fun z=>(spatialProj45CLM_apply z).symm
    have hdf' : DifferentiableAt ℝ f (spatialProj45CLM x) := by rw [spatialProj45CLM_apply]; exact hdf
    have hchain := hdf'.hasFDerivAt.comp x spatialProj45CLM.hasFDerivAt
    have he : (fun z=>Araw z i j)=f ∘ spatialProj45CLM := by rw [←hproj]; rfl
    have hsum : (∑ μ : Fin 5,L x μ*pderiv5 μ (fun z=>Araw z i j) x)=
        fderiv ℝ (fun z=>Araw z i j) x (L x) := by
      conv_rhs=>rw [vec5_eq_sum_proj_basis (L x)]
      simp only [map_sum,map_smul,smul_eq_mul,pderiv5,Coordinate.partialAlong]
      rfl
    rw [hsum,he,hchain.fderiv,ContinuousLinearMap.comp_apply,spatialProj45CLM_apply]
    rw [spatialProj45CLM_apply]
    change fderiv ℝ f (proj4 x) (proj4 (embed4_5 0 (S.gradR4 (proj4 x))))=_
    rw [proj4_embed4_5]
    exact hA₀deriv (proj4 x) hx.1 (abs_lt.mp hx.2) i j
  have hRaw (x : Vec5) (hx : x∈U) (i j : Fin 5) :
      ∑ μ : Fin 5,L x μ*pderiv5 μ (fun z=>Araw z i j) x=
        (∑ k : Fin 5,ikAuxConnectionAlong5 g L x k i*Araw x k j)+
        (∑ k : Fin 5,ikAuxConnectionAlong5 g L x k j*Araw x i k)+ikAuxSource5 g Z L x i j := by
    rw [hRawEq x hx i j]
    change auxLinearRHS5 B G (proj4 x) (Araw x) i j=_
    unfold auxLinearRHS5
    rw [hBeq x hx.1,hGeq x hx.1]
  refine ⟨r₁,hr₁,hrLe,A,hA,?_,?_,?_,?_⟩
  · intro x i j
    unfold A
    ring
  · intro x hx
    ext i j
    unfold A Araw
    rw [hA₀zero _ hx]
    simp
  · intro s x
    ext i j
    unfold A Araw
    rw [proj4_time_translation]
  · intro x hx i j
    have hdiff (a b : Fin 5) : DifferentiableAt ℝ (fun z=>Araw z a b) x :=
      ((hAs a b).contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)
    have hpart (μ : Fin 5) : pderiv5 μ (fun z=>A z i j) x=
        (1/2:ℝ)*(pderiv5 μ (fun z=>Araw z i j) x-pderiv5 μ (fun z=>Araw z j i) x) := by
      unfold A
      rw [pderiv5_const_mul _ ((hdiff i j).fun_sub (hdiff j i)),pderiv5_sub (hdiff i j) (hdiff j i)]
    have hdiffsum :
        (∑ μ : Fin 5,L x μ*pderiv5 μ (fun z=>A z i j) x)=
        (1/2:ℝ)*((∑ μ : Fin 5,L x μ*pderiv5 μ (fun z=>Araw z i j) x)-
          (∑ μ : Fin 5,L x μ*pderiv5 μ (fun z=>Araw z j i) x)) := by
      simp_rw [hpart]
      simp only [Fin.sum_univ_five]
      ring
    have hsum :
        (∑ μ : Fin 5,L x μ*IKFive.covDerivSym2_5 g A x μ i j)=
        (∑ μ : Fin 5,L x μ*pderiv5 μ (fun z=>A z i j) x)-
        (∑ k : Fin 5,ikAuxConnectionAlong5 g L x k i*A x k j)-
        (∑ k : Fin 5,ikAuxConnectionAlong5 g L x k j*A x i k) := by
      unfold IKFive.covDerivSym2_5 ikAuxConnectionAlong5
      simp only [Fin.sum_univ_five]
      ring
    change (∑ μ : Fin 5,L x μ*IKFive.covDerivSym2_5 g A x μ i j)=ikAuxSource5 g Z L x i j
    rw [hsum,hdiffsum,hRaw x hx i j,hRaw x hx j i,ikAuxSource5_skew]
    unfold A
    simp only [Fin.sum_univ_five]
    ring

end UnadaptedReslicing
end TruthMines.Results.FiveDimDegenerateHawkingRigidity
