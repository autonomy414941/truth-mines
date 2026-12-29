-- SPDX-License-Identifier: MIT
module

public import TruthMines.Results.GL4BeyondEndoscopy.BlockOrbitalUniform4
public import TruthMines.Results.GL4BeyondEndoscopy.PrincipalWeylTrace4
public import TruthMines.Results.GL4BeyondEndoscopy.QuarticDiscDetSlice4

/-! # True normalized real orbital integrals are uniformly bounded on the fixed determinant slice -/

@[expose] public noncomputable section
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Set Matrix Filter
open scoped Classical ENNReal Matrix BigOperators Polynomial
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.RealWhittaker
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.NumberTheory.Arith.MonogenicIdealZeta

namespace TruthMines.Results.GL4BeyondEndoscopy

local notation "V3" => Fin 3→ℝ
local notation "N6" => Fin 6→ℝ
local notation "G2" => Gn 2 ℝ
local notation "K2" => orthInGL 2
local notation "K4" => orthInGL 4
local notation "M2" => Matrix (Fin 2) (Fin 2) ℝ
local notation "YC" => PositiveScalar4×(ℝ×K2)
local notation "Z" => M2×K4

private theorem abelianOrbital_enorm_le_free4 {Y : Type*} [MeasurableSpace Y]
    (H : Subgroup RealGL4) (hComm : ∀ u v : H,u*v=v*u) (μ : Measure (RealGL4 ⧸ H))
    (ν : Measure Y) (T : Y→RealGL4) (hT : Measurable T) (κ : ℝ≥0∞)
    (hμ : μ=κ • Measure.map (fun y=>inverseCoset H (T y)) ν)
    (f : RealGL4→ℂ) (hf : Measurable f) (t : H) :
    ENNReal.ofReal ‖abelianTorusOrbital4 H hComm μ f t‖ ≤
      κ*(∫⁻ y,ENNReal.ofReal ‖f ((T y)⁻¹*t.val*T y)‖ ∂ν) := by
  let F := descend H (fun g=>f (g⁻¹*t.val*g)) (fun u g=>by
    congr 1
    have he : u.val*t.val=t.val*u.val := congrArg Subtype.val (hComm u t)
    calc _=g⁻¹*(u.val⁻¹*(u.val*t.val))*g := by
          rw [he]; group
      _=_ := by group)
  have hF : Measurable F := measurable_descend H
    (hf.comp ((continuous_inv.mul continuous_const).mul continuous_id).measurable) _
  change ENNReal.ofReal ‖∫ q,F q ∂μ‖≤_
  rw [ofReal_norm]
  calc
    _ ≤ ∫⁻ q,‖F q‖ₑ ∂μ := enorm_integral_le_lintegral_enorm _
    _ = _ := by
      have hm : Measurable (fun y=>inverseCoset H (T y)) := (measurable_inverseCoset H).comp hT
      rw [hμ,lintegral_smul_measure,smul_eq_mul,lintegral_map hF.enorm hm]
      congr 1
      apply lintegral_congr
      intro y
      simp only [F,descend_inverseCoset,ofReal_norm]

private theorem normalizedBlock_bound_scalar4 (O : ℂ) (d₁ d₂ d₃ L M U V W : ℝ) (κ : ℝ≥0∞)
    (hκ : κ≠⊤) (h1 : 0<d₁) (h2 : 0<d₂) (h3 : 0<d₃) (hL : 0≤L)
    (hM : 0≤M) (hU : 0≤U) (hV : 0≤V) (hW : 0≤W)
    (h : ENNReal.ofReal ‖O‖≤κ*(ENNReal.ofReal M * ENNReal.ofReal (U/d₁)*ENNReal.ofReal (V/d₂)*
      (ENNReal.ofReal d₃⁻¹*ENNReal.ofReal W))) :
    ‖((L*d₁*d₂*d₃:ℝ):ℂ)*O‖≤κ.toReal*L*M*U*V*W := by
  have hfin : κ*(ENNReal.ofReal M * ENNReal.ofReal (U/d₁)*ENNReal.ofReal (V/d₂)*
      (ENNReal.ofReal d₃⁻¹*ENNReal.ofReal W))≠⊤ := by
    exact ENNReal.mul_ne_top hκ (ENNReal.mul_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) ENNReal.ofReal_ne_top)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top))
  have hh := ENNReal.toReal_mono hfin h
  rw [ENNReal.toReal_ofReal (norm_nonneg _)] at hh
  simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hM,ENNReal.toReal_ofReal (div_nonneg hU h1.le),
    ENNReal.toReal_ofReal (div_nonneg hV h2.le),ENNReal.toReal_ofReal (inv_nonneg.mpr h3.le),
    ENNReal.toReal_ofReal hW] at hh
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (L*d₁*d₂*d₃)*(κ.toReal*(M*(U/d₁)*(V/d₂)*(d₃⁻¹*W))) :=
      mul_le_mul_of_nonneg_left hh (by positivity)
    _ = _ := by field_simp [h1.ne',h2.ne',h3.ne'] <;> ring

/-- The entire mixed-signature orbital family, with its exact normalized
cross discriminant and both free internal measures. -/
theorem mixedNormalized_uniform4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (M R : ℝ) (hM : 0<M) (hR : 0<R) (hB : ∀ g,‖f g‖≤M)
    (hS : ∀ (g : RealGL4) (k : K4),|g.val.det|=1 → f g≠0 →
      ∀ i j,|((k.val*g*k.val⁻¹).val) i j| ≤R)
    (ε : ℝ) (he : |ε|=1) (u : V3) (hd : quarticDiscPoly u ε≠0)
    (a b : ℝˣ) (z : ℂˣ) (ht : (mixedTorusHom4 (a,b,z)).val.charpoly=steinbergCharPoly 4 u ε) :
    ‖archNormalizedOrbital4 f ε u‖≤
      (((ENNReal.ofReal (8*Real.pi))⁻¹*(ENNReal.ofReal (2*Real.pi^4)*16)*(2:ℝ≥0∞)⁻¹).toReal)*
        2*M*(8*R)*(4*R)*(realMatrixMeasure 2 (entryBox2_4 R)).toReal := by
  let κ := (ENNReal.ofReal (8*Real.pi))⁻¹*(ENNReal.ofReal (2*Real.pi^4)*16)*(2:ℝ≥0∞)⁻¹
  let T : mixedTorus4 := ⟨mixedTorusHom4 (a,b,z),⟨(a,b,z),rfl⟩⟩
  let A := splitGL2_4 a b
  let B := complexGL2_4 z
  let d₁ := |a.val-b.val|
  let d₂ := |z.val.im|
  let d₃ := |(crossSylvesterMatrix4 A.val B.val).det|
  have hDisc : Real.sqrt |quarticDiscPoly u ε|=2*d₁*d₂*d₃ := mixedDisc_sqrt_cross4 a b z u ε ht
  have hDpos : 0<2*d₁*d₂*d₃ := hDisc ▸ Real.sqrt_pos.mpr (abs_pos.mpr hd)
  have h1 : 0<d₁ := by by_contra! h; have hh : d₁=0 := le_antisymm h (abs_nonneg _); simp [hh] at hDpos
  have h2 : 0<d₂ := by by_contra! h; have hh : d₂=0 := le_antisymm h (abs_nonneg _); simp [hh] at hDpos
  have h3 : 0<d₃ := by by_contra! h; have hh : d₃=0 := le_antisymm h (abs_nonneg _); simp [hh] at hDpos
  have hAB : |(realBlockDiag4 A B).val.det|=1 := by rw [←mixedTorusHom4_block,GL4_det_of_charpoly4 _ _ _ ht,he]
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let : SigmaFinite splitBlockFreeMeasure4 := inferInstanceAs (SigmaFinite ((volume:Measure ℝ).prod (realCompactHaar 2)))
  let : SigmaFinite complexBlockFreeMeasure4 := inferInstanceAs (SigmaFinite (positiveScalarLebesgue4.prod splitBlockFreeMeasure4))
  have hf' := (admissibleArchTest4_continuous f hf).measurable
  have hE : blockFreeIntegrand4 splitBlockFree4 complexBlockFree4 A B f=
      (fun q : mixedFreeSpace4=>ENNReal.ofReal ‖f ((mixedFreeGL4 q)⁻¹*T.val*mixedFreeGL4 q)‖) := by
    funext q
    rw [blockFreeIntegrand4_eq]
    change _=ENNReal.ofReal ‖f ((mixedFreeGL4 q)⁻¹*mixedTorusHom4 (a,b,z)*mixedFreeGL4 q)‖
    rw [mixedTorusHom4_block]
    rfl
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  have hF : Measurable (blockFreeIntegrand4 splitBlockFree4 complexBlockFree4 A B f) := by
    rw [hE]
    have hG : Measurable (fun q : mixedFreeSpace4=>(mixedFreeGL4 q)⁻¹*T.val*mixedFreeGL4 q) :=
      ((measurable_mixedFreeGL4.inv.mul measurable_const).mul measurable_mixedFreeGL4)
    exact (hf'.comp hG).norm.ennreal_ofReal
  have hest := freeBlockLIntegral_bound4 splitBlockFreeMeasure4 complexBlockFreeMeasure4
    splitBlockFree4 complexBlockFree4 A B f R M hB hS hAB (abs_pos.mp h3)
    (splitInternalRegion4 (4*R) d₁) (complexInternalRegion4 (R/d₂))
    (splitInternalRegion4_measurable _ _) (complexInternalRegion4_measurable _)
    (fun y hy=>splitInternalRegion4_contains a b y R hR.le (sub_ne_zero.mp (abs_pos.mp h1)) hy)
    (fun y hy=>complexInternalRegion4_contains z y R hR.le (abs_pos.mp h2) hy) hF
  let W := (realMatrixMeasure 2 (entryBox2_4 R)).toReal
  rw [splitInternalRegion4_measure _ _ (by positivity) h1,complexInternalRegion4_measure _ (div_pos hR h2),
    ←ENNReal.ofReal_toReal (entryBox2_4_finite R)] at hest
  have heq : ENNReal.ofReal |(crossSylvesterMatrix4 A.val B.val).det⁻¹|=ENNReal.ofReal d₃⁻¹ := by rw [abs_inv]
  rw [heq] at hest
  have hOrb := abelianOrbital_enorm_le_free4 mixedTorus4 mixedTorus_comm4 mixedTorusQuotientMeasure4
    mixedFreeMeasure4 mixedFreeGL4 measurable_mixedFreeGL4 κ
    (mixedTorusQuotientMeasure4_eq_blockFree a b z u ε hd ht) f hf' T
  have hOrb' : ENNReal.ofReal ‖mixedTorusOrbital4 f T‖≤κ*(∫⁻ q,blockFreeIntegrand4 splitBlockFree4 complexBlockFree4 A B f q ∂mixedFreeMeasure4) := by
    rw [hE]
    exact hOrb
  have hκ : κ≠⊤ := by
    unfold κ
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))) (by norm_num)
  have he0 : ε≠0 := abs_pos.mp (by rw [he]; norm_num)
  obtain ⟨_,_,_,hrep,_⟩ := clause3_quarticSignature_partition f u ε hd he0
  rw [archNormalizedOrbital4,ite_eq_left hd,(hrep T ht).2,hDisc]
  apply normalizedBlock_bound_scalar4 _ d₁ d₂ d₃ 2 M (8*R) (4*R) W κ hκ h1 h2 h3
    (by norm_num) hM.le (by positivity) (by positivity) ENNReal.toReal_nonneg
  apply hOrb'.trans
  gcongr
  simpa only [show 2*(4*R)/d₁=8*R/d₁ by ring,show 4*(R/d₂)=4*R/d₂ by ring,W,mixedFreeMeasure4] using hest

/-- The entire elliptic-signature orbital family, with its exact normalized
cross discriminant and both free internal measures. -/
theorem ellipticNormalized_uniform4 (f : RealGL4→ℂ) (hf : IsAdmissibleArchTest4 f)
    (M R : ℝ) (hM : 0<M) (hR : 0<R) (hB : ∀ g,‖f g‖≤M)
    (hS : ∀ (g : RealGL4) (k : K4),|g.val.det|=1 → f g≠0 →
      ∀ i j,|((k.val*g*k.val⁻¹).val) i j| ≤R)
    (ε : ℝ) (he : |ε|=1) (u : V3) (hd : quarticDiscPoly u ε≠0)
    (z w : ℂˣ) (ht : (ellipticTorusHom4 (z,w)).val.charpoly=steinbergCharPoly 4 u ε) :
    ‖archNormalizedOrbital4 f ε u‖≤
      (((ENNReal.ofReal (4*Real.pi^2))⁻¹*(ENNReal.ofReal (2*Real.pi^4)*16)*(4:ℝ≥0∞)⁻¹).toReal)*
        4*M*(4*R)*(4*R)*(realMatrixMeasure 2 (entryBox2_4 R)).toReal := by
  let κ := (ENNReal.ofReal (4*Real.pi^2))⁻¹*(ENNReal.ofReal (2*Real.pi^4)*16)*(4:ℝ≥0∞)⁻¹
  let T : ellipticTorus4 := ⟨ellipticTorusHom4 (z,w),⟨(z,w),rfl⟩⟩
  let A := complexGL2_4 z
  let B := complexGL2_4 w
  let d₁ := |z.val.im|
  let d₂ := |w.val.im|
  let d₃ := |(crossSylvesterMatrix4 A.val B.val).det|
  have hDisc : Real.sqrt |quarticDiscPoly u ε|=4*d₁*d₂*d₃ := ellipticDisc_sqrt_cross4 z w u ε ht
  have hDpos : 0<4*d₁*d₂*d₃ := hDisc ▸ Real.sqrt_pos.mpr (abs_pos.mpr hd)
  have h1 : 0<d₁ := by by_contra! h; have hh : d₁=0 := le_antisymm h (abs_nonneg _); simp [hh] at hDpos
  have h2 : 0<d₂ := by by_contra! h; have hh : d₂=0 := le_antisymm h (abs_nonneg _); simp [hh] at hDpos
  have h3 : 0<d₃ := by by_contra! h; have hh : d₃=0 := le_antisymm h (abs_nonneg _); simp [hh] at hDpos
  have hAB : |(realBlockDiag4 A B).val.det|=1 := by rw [←ellipticTorusHom4_block,GL4_det_of_charpoly4 _ _ _ ht,he]
  let : IsProbabilityMeasure (realCompactHaar 2) := realCompactHaar_isProbability 2
  let : SigmaFinite positiveScalarLebesgue4 := positiveScalarLebesgue4_sigmaFinite
  let : SigmaFinite splitBlockFreeMeasure4 := inferInstanceAs (SigmaFinite ((volume:Measure ℝ).prod (realCompactHaar 2)))
  let : SigmaFinite complexBlockFreeMeasure4 := inferInstanceAs (SigmaFinite (positiveScalarLebesgue4.prod splitBlockFreeMeasure4))
  have hf' := (admissibleArchTest4_continuous f hf).measurable
  have hE : blockFreeIntegrand4 complexBlockFree4 complexBlockFree4 A B f=
      (fun q : ellipticFreeSpace4=>ENNReal.ofReal ‖f ((ellipticFreeGL4 q)⁻¹*T.val*ellipticFreeGL4 q)‖) := by
    funext q
    rw [blockFreeIntegrand4_eq]
    change _=ENNReal.ofReal ‖f ((ellipticFreeGL4 q)⁻¹*ellipticTorusHom4 (z,w)*ellipticFreeGL4 q)‖
    rw [ellipticTorusHom4_block]
    rfl
  let : SecondCountableTopology RealGL4 := generalLinearGroup_secondCountable 4
  have hF : Measurable (blockFreeIntegrand4 complexBlockFree4 complexBlockFree4 A B f) := by
    rw [hE]
    have hG : Measurable (fun q : ellipticFreeSpace4=>(ellipticFreeGL4 q)⁻¹*T.val*ellipticFreeGL4 q) :=
      ((measurable_ellipticFreeGL4.inv.mul measurable_const).mul measurable_ellipticFreeGL4)
    exact (hf'.comp hG).norm.ennreal_ofReal
  have hest := freeBlockLIntegral_bound4 complexBlockFreeMeasure4 complexBlockFreeMeasure4
    complexBlockFree4 complexBlockFree4 A B f R M hB hS hAB (abs_pos.mp h3)
    (complexInternalRegion4 (R/d₁)) (complexInternalRegion4 (R/d₂))
    (complexInternalRegion4_measurable _) (complexInternalRegion4_measurable _)
    (fun y hy=>complexInternalRegion4_contains z y R hR.le (abs_pos.mp h1) hy)
    (fun y hy=>complexInternalRegion4_contains w y R hR.le (abs_pos.mp h2) hy) hF
  let W := (realMatrixMeasure 2 (entryBox2_4 R)).toReal
  rw [complexInternalRegion4_measure _ (div_pos hR h1),complexInternalRegion4_measure _ (div_pos hR h2),
    ←ENNReal.ofReal_toReal (entryBox2_4_finite R)] at hest
  have heq : ENNReal.ofReal |(crossSylvesterMatrix4 A.val B.val).det⁻¹|=ENNReal.ofReal d₃⁻¹ := by rw [abs_inv]
  rw [heq] at hest
  have hOrb := abelianOrbital_enorm_le_free4 ellipticTorus4 ellipticTorus_comm4 ellipticTorusQuotientMeasure4
    ellipticFreeMeasure4 ellipticFreeGL4 measurable_ellipticFreeGL4 κ
    (ellipticTorusQuotientMeasure4_eq_blockFree z w u ε hd ht) f hf' T
  have hOrb' : ENNReal.ofReal ‖ellipticTorusOrbital4 f T‖≤κ*(∫⁻ q,blockFreeIntegrand4 complexBlockFree4 complexBlockFree4 A B f q ∂ellipticFreeMeasure4) := by
    rw [hE]
    exact hOrb
  have hκ : κ≠⊤ := by
    unfold κ
    exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by positivity))
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by norm_num))) (by norm_num)
  have he0 : ε≠0 := abs_pos.mp (by rw [he]; norm_num)
  obtain ⟨_,_,_,_,hrep⟩ := clause3_quarticSignature_partition f u ε hd he0
  rw [archNormalizedOrbital4,ite_eq_left hd,(hrep T ht).2,hDisc]
  apply normalizedBlock_bound_scalar4 _ d₁ d₂ d₃ 4 M (4*R) (4*R) W κ hκ h1 h2 h3
    (by norm_num) hM.le (by positivity) (by positivity) ENNReal.toReal_nonneg
  apply hOrb'.trans
  gcongr
  simpa only [show 4*(R/d₁)=4*R/d₁ by ring,show 4*(R/d₂)=4*R/d₂ by ring,W,ellipticFreeMeasure4] using hest

end TruthMines.Results.GL4BeyondEndoscopy
