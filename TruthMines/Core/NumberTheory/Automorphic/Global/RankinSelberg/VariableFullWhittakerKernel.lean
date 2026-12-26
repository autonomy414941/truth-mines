/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.VariableWhittakerUnfolding
public import TruthMines.Core.NumberTheory.Automorphic.Global.RankinSelberg.FullWhittakerKernel

/-! # Full-group Whittaker kernel of the genuine row family -/

@[expose] public noncomputable section
set_option autoImplicit false
open Matrix NumberField Set Filter Topology MeasureTheory
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.RepresentationTheory
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.DiscreteQuotient TruthMines.Core.MeasureTheory.InverseCoset
open scoped Classical ENNReal BoundedContinuousFunction Matrix Matrix.Norms.Operator SchwartzMap
namespace TruthMines.Core.NumberTheory.Automorphic.Global

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}
local notation "NormOneG" => normOneGL (n+1) K
local notation "Rows" => ArchVector (Fin (n+1)) K
local notation "H" => multiplicativeQuotientHeight

variable (μ : Measure (normOneGL (n+1) K)) [μ.IsHaarMeasure]
variable (χ₁ χ₂ : Multiplicative ℝ→*Circle)
variable (S₁ S₂ : ClosedSubmodule ℂ (cuspHilbert μ))
variable (hS₁ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₁) S₁)
variable (hS₂ : IsClosedInvariant (cuspHilbertAction μ (Nat.succ_pos n) χ₂) S₂)
local notation "B₁" => boundedConstituent χ₁ μ S₁
local notation "B₂" => boundedConstituent χ₂ μ S₂
local notation "σ₁" => boundedArchAction μ χ₁ S₁ hS₁
local notation "σ₂" => boundedArchAction μ χ₂ S₂ hS₂

variable {F : Finset (FinPlace K)}
variable {f₁ : boundedConstituent χ₁ μ S₁} {f₂ : boundedConstituent χ₂ μ S₂}
variable (D : CompactCuspRowFamily μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ F f₁ f₂)

local notation "G" => AdelicGL (n+1) K
local notation "U" => Pattern.grp (Pattern.full (n+1)) (Adele K)
local notation "Q" => NormOneG⧸adelicUnipotentNormOne (n+1) K

/-- Actual full-group last-row parameter. -/
def fullArchMirabolicRow (g : G) : Rows :=
  fun v=>toLocal (Fin (n+1)) K (fun j=>g.val (Fin.last n) j) (.inf v)

theorem continuous_fullArchMirabolicRow : Continuous (fullArchMirabolicRow (K:=K) (n:=n)) := by
  have hM : Continuous (fun g : G=>(g.val : Matrix (Fin (n+1)) (Fin (n+1)) (Adele K))) :=
    Units.continuous_val
  have hr : Continuous (fun g : G=>fun j=>g.val (Fin.last n) j) :=
    (continuous_apply (Fin.last n)).comp hM
  unfold fullArchMirabolicRow
  exact continuous_pi fun v=>(RestrictedProduct.continuous_eval (Place.inf v)).comp
    ((toLocal_continuous (Fin (n+1)) K).comp hr)

set_option maxHeartbeats 700000 in
/-- On finite separated Schwartz tensors the joint row evaluation is
literally the classical fixed-vector, scalar-test Rankin--Selberg kernel.
The scalar test in each summand is the actual restricted Schwartz tensor. -/
theorem fullWhittakerKernel_separatedRowTests
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (T : RestrictedTest (Fin (n+1)) K)
    (u : ι→𝓢(Rows,ℝ)) (v : κ→𝓢(Rows,ℝ))
    (f : ι→B₁) (w : κ→B₂) :
    ∃ J : ι→κ→RestrictedTest (Fin (n+1)) K, ∀ s : ℂ,∀ g : G,
      Global.fullWhittakerKernel T.eval
        (∑ i,(u i (fullArchMirabolicRow g):ℂ) • f i).val.val
        (∑ j,(v j (fullArchMirabolicRow g):ℂ) • w j).val.val s g =
      ∑ i,∑ j,Global.fullWhittakerKernel (J i j).eval (f i).val.val (w j).val.val s g := by
  let a (i : ι) := SchwartzMap.postcompCLM Complex.ofRealCLM (u i)
  let b (j : κ) := SchwartzMap.postcompCLM Complex.ofRealCLM (v j)
  let J (i : ι) (j : κ) := T.withArch
    (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (b j).hasTemperateGrowth
      (SchwartzMap.bilinLeftCLM (ContinuousLinearMap.mul ℝ ℂ) (a i).hasTemperateGrowth T.arch))
  refine ⟨J,fun s g=>?_⟩
  let x := fullArchMirabolicRow g
  let row : Fin (n+1)→Adele K := fun j=>g.val (Fin.last n) j
  have hJ (i : ι) (j : κ) : (J i j).eval row=T.eval row*(u i x:ℂ)*(v j x:ℂ) := by
    change T.arch x*(u i x:ℂ)*(v j x:ℂ)*
      (∏ᶠ l : FinPlace K,T.fin l (toLocal (Fin (n+1)) K row (.fin l))) =
      (T.arch x*(∏ᶠ l : FinPlace K,T.fin l (toLocal (Fin (n+1)) K row (.fin l))))*
        (u i x:ℂ)*(v j x:ℂ)
    ring
  have hf : globalWhittakerCoeff (∑ i,(u i x:ℂ) • f i).val.val g =
      ∑ i,(u i x:ℂ)*globalWhittakerCoeff (f i).val.val g := by
    change boundedWhittakerAt μ χ₁ S₁ g (∑ i,(u i x:ℂ) • f i)=
      ∑ i,(u i x:ℂ)*boundedWhittakerAt μ χ₁ S₁ g (f i)
    simp only [map_sum,map_smul,smul_eq_mul]
  have hw : globalWhittakerCoeff (∑ j,(v j x:ℂ) • w j).val.val g =
      ∑ j,(v j x:ℂ)*globalWhittakerCoeff (w j).val.val g := by
    change boundedWhittakerAt μ χ₂ S₂ g (∑ j,(v j x:ℂ) • w j)=
      ∑ j,(v j x:ℂ)*boundedWhittakerAt μ χ₂ S₂ g (w j)
    simp only [map_sum,map_smul,smul_eq_mul]
  unfold Global.fullWhittakerKernel
  change globalWhittakerCoeff (∑ i,(u i x:ℂ) • f i).val.val g *
    star (globalWhittakerCoeff (∑ j,(v j x:ℂ) • w j).val.val g) * T.eval row *
      (determinantModulus (n+1) K g:ℂ)^s=_
  rw [hf,hw,star_sum]
  simp only [Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hJ,star_mul]
  simp <;> ring <;> simp

/-- The exact variable full Whittaker kernel; only its finite row
factors remain outside the actual compactly cut cusp representatives. -/
def CompactCuspRowFamily.fullWhittakerKernel (s : ℂ) (g : G) : ℂ :=
  let x:=fullArchMirabolicRow g
  Global.fullWhittakerKernel (D.finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂)
    (compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x).val.val
    (compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x).val.val s g

set_option maxHeartbeats 600000 in
theorem CompactCuspRowFamily.continuous_fullWhittakerKernel (s : ℂ) :
    Continuous (D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s) := by
  let Φ (x : Rows) (g : G) := (compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x).val.val g
  let Ψ (x : Rows) (g : G) := (compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x).val.val g
  have hΦc : Continuous (Function.uncurry Φ) :=
    continuous_compactArchCuspFamily_eval μ χ₁ S₁ hS₁ D.bump D.bump_smooth D.bump_domain f₁
  have hΨc : Continuous (Function.uncurry Ψ) :=
    continuous_compactArchCuspFamily_eval μ χ₂ S₂ hS₂ D.bump D.bump_smooth D.bump_domain f₂
  have hΦ := (continuous_columnWhittakerPeriod_family 1 hΦc).comp (continuous_fullArchMirabolicRow.prodMk continuous_id)
  have hΨ := (continuous_columnWhittakerPeriod_family 1 hΨc).comp (continuous_fullArchMirabolicRow.prodMk continuous_id)
  have hM : Continuous (fun g : G=>(g.val : Matrix (Fin (n+1)) (Fin (n+1)) (Adele K))) :=
    Units.continuous_val
  have hrow : Continuous (fun g : G=>fun j=>g.val (Fin.last n) j) :=
    (continuous_apply (Fin.last n)).comp hM
  have hd : Continuous (fun g : G=>(determinantModulus (n+1) K g:ℂ)^s) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr
      (determinantModulus_pos g).ne')).comp (continuous_determinantModulus (n+1)).continuousAt
  apply (((hΦ.mul (continuous_star.comp hΨ)).mul
      ((D.continuous_finiteRowWeight μ χ₁ χ₂ S₁ S₂ hS₁ hS₂).comp hrow)).mul hd).congr
  intro g
  simp only [CompactCuspRowFamily.fullWhittakerKernel,Global.fullWhittakerKernel,Φ,Ψ,
    Function.comp_def,columnWhittakerPeriod_one,Pi.mul_apply,id_eq]

theorem CompactCuspRowFamily.fullWhittakerKernel_unipotent (s : ℂ) (u : U) (g : G) :
    D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s (u.val*g)=
      D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s g := by
  have hr : fullArchMirabolicRow (u.val*g)=fullArchMirabolicRow g := by
    unfold fullArchMirabolicRow
    simp only [←rowScaleRight_one_lastRow]
    rw [rowScaleRight_lastMatrixRow_mirabolic 1 u.val g (N_le_mirabolicSubgroup _ _ u.property)]
  dsimp only [CompactCuspRowFamily.fullWhittakerKernel]
  rw [hr]
  exact Global.fullWhittakerKernel_unipotent
    (compactArchCuspFamily_isCuspidal μ χ₁ S₁ hS₁ D.bump f₁ _).left_invariant
    (compactArchCuspFamily_isCuspidal μ χ₂ S₂ hS₂ D.bump f₂ _).left_invariant s u g

set_option maxHeartbeats 600000 in
theorem CompactCuspRowFamily.fullWhittakerKernel_central (η : CFT.Hecke K)
    (η₁ η₂ : Idele K→*Circle)
    (hc₁ : ∀ t g,f₁.val.val (scalarAdelicGL (n+1) t*g)=(η₁ t:ℂ)*f₁.val.val g)
    (hc₂ : ∀ t g,f₂.val.val (scalarAdelicGL (n+1) t*g)=(η₂ t:ℂ)*f₂.val.val g)
    (hη : ∀ t,(η t:ℂ)=(η₁ t:ℂ)*star (η₂ t:ℂ))
    (s : ℂ) (p : Q×Idele K) :
    D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s
      (scalarAdelicGL (n+1) p.2*p.1.out⁻¹.val)=
    D.whittakerIntegrand μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η s p := by
  let x:=archMirabolicRowOf p.1.out⁻¹ p.2
  let φ := (compactArchCuspFamily μ χ₁ S₁ hS₁ D.bump f₁ x).val.val
  let ψ := (compactArchCuspFamily μ χ₂ S₂ hS₂ D.bump f₂ x).val.val
  have hφ (t : Idele K) (g : G) : φ (scalarAdelicGL (n+1) t*g)=(η₁ t:ℂ)*φ g := by
    dsimp only [φ]
    rw [compactArchCuspFamily_eval,compactArchCuspFamily_eval,mul_assoc,hc₁]
    ring
  have hψ (t : Idele K) (g : G) : ψ (scalarAdelicGL (n+1) t*g)=(η₂ t:ℂ)*ψ g := by
    dsimp only [ψ]
    rw [compactArchCuspFamily_eval,compactArchCuspFamily_eval,mul_assoc,hc₂]
    ring
  have hr : fullArchMirabolicRow (scalarAdelicGL (n+1) p.2*p.1.out⁻¹.val)=x := by
    unfold fullArchMirabolicRow x archMirabolicRowOf
    simp only [←rowScaleRight_one_lastRow]
    rw [rowScaleRight_scalarAdelicGL_mul,mul_one]
  dsimp only [CompactCuspRowFamily.fullWhittakerKernel]
  rw [hr,Global.fullWhittakerKernel_central η η₁ η₂ hφ hψ hη s p]
  unfold globalRankinSelbergWhittakerIntegrand CompactCuspRowFamily.whittakerIntegrand
    CompactCuspRowFamily.mirabolicWeight
  simp only [CFT.Hecke.zetaTwist_apply]
  ring

set_option maxHeartbeats 700000 in
theorem CompactCuspRowFamily.exists_fullGroup_integral
    (μC : Measure (GeneralLinearGroup (Fin (n+1)) ℂ)) [μC.IsHaarMeasure]
    (hf₁ : IsArchRapidSmooth μ χ₁ S₁ hS₁ f₁)
    (hf₂ : IsArchRapidSmooth μ χ₂ S₂ hS₂ f₂)
    (η : CFT.Hecke K) (η₁ η₂ : Idele K→*Circle)
    (hc₁ : ∀ t g,f₁.val.val (scalarAdelicGL (n+1) t*g)=(η₁ t:ℂ)*f₁.val.val g)
    (hc₂ : ∀ t g,f₂.val.val (scalarAdelicGL (n+1) t*g)=(η₂ t:ℂ)*f₂.val.val g)
    (hη : ∀ t,(η t:ℂ)=(η₁ t:ℂ)*star (η₂ t:ℂ)) :
    ∃ C : ℝ≥0∞, C≠0 ∧ C<∞ ∧
    ∀ (a : Idele K),Idele.moduleCharacter a≠1→∀ s : ℂ,3<s.re→
      Integrable (fun g=>(adelicGLWeilCutoff (n+1) g).toReal •
        D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s g)
        (adelicGLProductHaar (n+1) μC) ∧
      D.globalRaw μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η a s =
        C.toReal • (∫ g,(adelicGLWeilCutoff (n+1) g).toReal •
          D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s g ∂adelicGLProductHaar (n+1) μC) := by
  have hn := Nat.succ_pos n
  obtain ⟨C,hC,hCf,hint⟩ := exists_fullGroup_centralIntegral hn μ
  obtain ⟨r,hr,hscale⟩ := normOneCenterHaar_scale hn μ (adelicGLProductHaar (K:=K) (n+1) μC)
  let B := C/(r:ℝ≥0∞)
  have hr0 : (r:ℝ≥0∞)≠0 := ENNReal.coe_ne_zero.mpr hr.ne'
  have hB : B≠0 := ENNReal.div_ne_zero.mpr ⟨hC,ENNReal.coe_ne_top⟩
  have hBf : B<∞ := ENNReal.div_lt_top hCf.ne hr0
  refine ⟨B,hB,hBf,fun a ha s hs=>?_⟩
  let F := D.fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s
  have hFm := D.continuous_fullWhittakerKernel μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s
  have hFi := D.fullWhittakerKernel_unipotent μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ s
  have hg := D.fullWhittakerKernel_central μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ η η₁ η₂ hc₁ hc₂ hη s
  have hi := hint F hFm hFi
  simp_rw [F,hg] at hi
  have hI := D.whittaker_unfolding_and_integrable μ χ₁ χ₂ S₁ S₂ hS₁ hS₂ hf₁ hf₂ η ha hs
  constructor
  · rw [hscale]
    exact (hi.1.mp hI.1).smul_measure (by exact ENNReal.coe_ne_top)
  · rw [hI.2,hi.2,hscale,integral_smul_nnreal_measure]
    let I := ∫ g,(adelicGLWeilCutoff (n+1) g).toReal • F g ∂normOneCenterHaar hn μ
    change C.toReal • I = B.toReal • ((r:ℝ) • I)
    rw [smul_smul]
    congr 1
    change C.toReal=(C/(r:ℝ≥0∞)).toReal*(r:ℝ)
    rw [ENNReal.toReal_div,ENNReal.coe_toReal,div_mul_cancel₀ _ (by exact_mod_cast hr.ne')]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
