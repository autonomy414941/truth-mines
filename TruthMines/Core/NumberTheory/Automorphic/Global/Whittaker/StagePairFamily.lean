/- SPDX-License-Identifier: MIT -/
module
public import TruthMines.Core.NumberTheory.Automorphic.Global.Whittaker.StagePair
import TruthMines.Core.NumberTheory.Automorphic.Global.ConstantTerm.BlockQuotient

/-! # Mirabolic-invariant parameter families in the true Whittaker unfolding

All translations in the successive compact column averages and
rational coset sums preserve the last row. Thus the two genuine cusp
functions can depend on that row: the existing fixed-parameter
Parseval identity applies at every point without differentiating or
approximating the cusp family.
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
open Matrix Set NumberField _root_.MeasureTheory _root_.MeasureTheory.Measure Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Arith
open TruthMines.Core.NumberTheory.Automorphic.Whittaker
open TruthMines.Core.NumberTheory.Automorphic.GodementJacquet.AdelicPoisson
open TruthMines.Core.MeasureTheory.InverseCoset
open TruthMines.Core.MeasureTheory.DiscreteQuotient
open scoped Classical ENNReal
namespace TruthMines.Core.NumberTheory.Automorphic.Global
variable {n r : ℕ} {K : Type*} [Field K] [NumberField K]
local notation "G" => normOneGL n K

theorem continuous_columnWhittakerPeriod_family {X : Type*} [TopologicalSpace X]
    (r : ℕ) {φ : X→AdelicGL n K→ℂ}
    (hφ : Continuous (Function.uncurry φ)) :
    Continuous (fun p : X×AdelicGL n K=>columnWhittakerPeriod r (φ p.1) p.2) := by
  let p:=afterColumns n r
  obtain ⟨C,hC,hDC⟩:=PatternUnipotent.fundamentalDomain_subset_compact (K:=K) p
  have hD:=PatternUnipotent.adelicHaar_fundamentalDomain_eq_one p
    (PatternUnipotent.isFundamentalDomain_fundamentalDomain p K)
  have hDreal : (PatternUnipotent.adelicHaar p K).real (PatternUnipotent.fundamentalDomain p K)=1 := by
    rw [measureReal_def,hD,ENNReal.toReal_one]
  exact continuous_setIntegral_of_compact_superset
    (PatternUnipotent.measurableSet_fundamentalDomain p K)
    (hD.trans_lt ENNReal.one_lt_top) hDreal hC hDC
    ((hφ.comp ((continuous_fst.comp continuous_snd).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul (continuous_snd.comp continuous_snd)))).mul
      ((Units.continuous_val.comp (continuous_radicalGenericCharacter p _).inv).comp continuous_fst))

variable {X : Type*} [TopologicalSpace X]
variable (j : normOneGL n K→X)
variable (φ ψ : X→AdelicGL n K→ℂ)
variable (w : normOneGL n K→ℂ)
local notation "pair" => fun r g=>whittakerPairStage r (φ (j g)) (ψ (j g)) w g
local notation "diag" => fun φ r g=>whittakerPairStageDiagonal r (φ (j g)) w g

variable (hj : Continuous j)
variable (hjI : ∀ u : normOneGL n K,u.val∈mirabolicSubgroup n (Adele K)→∀ g,j (u*g)=j g)
variable (hφc : Continuous (Function.uncurry φ)) (hψc : Continuous (Function.uncurry ψ))
variable (hφ : ∀ x,IsCuspidalAutomorphicFunction (φ x))
variable (hψ : ∀ x,IsCuspidalAutomorphicFunction (ψ x))
variable (hwc : Continuous w)
variable (hw : ∀ u : normOneGL n K,u.val∈mirabolicSubgroup n (Adele K)→∀ g,w (u*g)=w g)

include hj hφc hψc hwc in
private theorem continuous_familyPair (r : ℕ) : Continuous (pair r) :=
  ((((continuous_columnWhittakerPeriod_family r hφc).comp (hj.prodMk continuous_subtype_val)).mul
    (continuous_star.comp ((continuous_columnWhittakerPeriod_family r hψc).comp
      (hj.prodMk continuous_subtype_val)))).mul hwc)

include hj hφc hwc in
private theorem measurable_familyDiag (r : ℕ) : Measurable (diag φ r) :=
  ((((continuous_columnWhittakerPeriod_family r hφc).comp
    (hj.prodMk continuous_subtype_val)).norm.pow 2).mul hwc.norm).measurable.ennreal_ofReal

include hjI hφ hψ hw in
private theorem familyPair_rational_invariant (h : r+1≤n)
    (u : rationalWhittakerNormOne (K:=K) h) (g : G) :
    pair (r+1) (u.val*g)=pair (r+1) g := by
  dsimp only
  rw [hjI _ (mem_mirabolic_rationalWhittakerNormOne h u) g]
  exact whittakerPairStage_rational_invariant h (hφ (j g)).left_invariant
    (hψ (j g)).left_invariant hw u g

include hjI hφ hw in
private theorem familyDiag_rational_invariant (h : r+1≤n)
    (u : rationalWhittakerNormOne (K:=K) h) (g : G) :
    diag φ (r+1) (u.val*g)=diag φ (r+1) g := by
  simp only [←whittakerPairStage_diag_enorm]
  exact congrArg (fun z : ℂ=>‖z‖ₑ) (familyPair_rational_invariant j φ φ w hjI hφ hφ hw h u g)

include hjI hφ hψ hwc hw in
private theorem familyPair_average_split (h : r+1<n) (g : G) :
    (∫ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        pair (r+2) (u.val*g) ∂radicalNormOneHaar (afterColumns n (r+1))) =
      ∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
        pair (r+1) (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g) := by
  simpa only [hjI _ (mem_mirabolic_radicalNormOne (r+1) _) _,
    hjI _ (rationalLeadingNormOne_mem_mirabolic h _) _] using
    whittakerPairStage_average_split h (hφ (j g)) (hψ (j g)).continuous
      (hψ (j g)).left_invariant hwc hw g

include hjI hφ hwc hw in
private theorem familyDiag_average_split (h : r+1<n) (g : G) :
    (∫⁻ u in radicalNormOneDomain (K:=K) (afterColumns n (r+1)),
        diag φ (r+2) (u.val*g) ∂radicalNormOneHaar (afterColumns n (r+1))) =
      ∑' c : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
        diag φ (r+1) (rationalLeadingNormOne (Nat.le_of_lt h) c.out⁻¹*g) := by
  simpa only [hjI _ (mem_mirabolic_radicalNormOne (r+1) _) _,
    hjI _ (rationalLeadingNormOne_mem_mirabolic h _) _] using
    whittakerPairStageDiagonal_average_split h (hφ (j g)) hwc hw g

include hj hjI hφc hφ hwc hw in
private theorem familyDiag_step (h : r+1<n) (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt h)),
        diag φ (r+1) g ∂μ)=
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        diag φ (r+2) g ∂μ := by
  let h₁:=Nat.le_of_lt h
  let h₂:=Nat.succ_le_of_lt h
  let F₁:=diag φ (r+1)
  let F₂:=diag φ (r+2)
  have hF₁ : Measurable F₁ := measurable_familyDiag j φ w hj hφc hwc _
  have hF₂ : Measurable F₂ := measurable_familyDiag j φ w hj hφc hwc _
  have hInv₁ (u : rationalWhittakerNormOne (K:=K) h₁) g : F₁ (u.val*g)=F₁ g :=
    familyDiag_rational_invariant j φ w hjI hφ hw h₁ u g
  have hInv₂ (u : tailLeviNormOneTop (K:=K) h₁) g : F₂ (u.val*g)=F₂ g := by
    let u' : rationalWhittakerNormOne (K:=K) h₂ :=
      ⟨u.val,(rationalWhittakerNormOne_step (K:=K) h).symm ▸ u.property⟩
    exact familyDiag_rational_invariant j φ w hjI hφ hw h₂ u' g
  calc
    _ = ∫⁻ g in exactDomain (tailLeviNormOneTop h₁),
        ∑' q : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
          F₁ (rationalLeadingNormOne h₁ q.out⁻¹*g) ∂μ :=
      stageRelative_lintegral h₁ μ F₁ hF₁ hInv₁
    _ = ∫⁻ g in exactDomain (tailLeviNormOneTop h₁),
        ∫⁻ u in radicalNormOneDomain (afterColumns n (r+1)),F₂ (u.val*g)
          ∂radicalNormOneHaar (afterColumns n (r+1)) ∂μ := by
      exact lintegral_congr fun g=>(familyDiag_average_split j φ w hjI hφ hwc hw h g).symm
    _ = ∫⁻ g in exactDomain (tailLeviNormOneTop h₁),F₂ g ∂μ :=
      stageNormalizedAverage_lintegral h₁ μ F₂ hF₂ hInv₂
    _ = _ := by rw [←exactDomain_congr (rationalWhittakerNormOne_step (K:=K) h)]

include hj hφc hψc hwc in
private theorem familyPair_integrable_of_diags (r : ℕ) (μ : Measure G) (D : Set G)
    (hD₁ : (∫⁻ g in D,diag φ r g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in D,diag ψ r g ∂μ)<⊤) :
    IntegrableOn (pair r) D μ := by
  refine ⟨(continuous_familyPair j φ ψ w hj hφc hψc hwc r).aestronglyMeasurable,?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  calc
    _ ≤ ∫⁻ g in D,diag φ r g+diag ψ r g ∂μ :=
      lintegral_mono fun g=>whittakerPairStage_enorm_le_diagonal r (φ (j g)) (ψ (j g)) w g
    _ = _ + _ := lintegral_add_left (measurable_familyDiag j φ w hj hφc hwc r) _
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨hD₁,hD₂⟩

include hj hjI hφc hψc hφ hψ hwc hw in
private theorem familyPair_step (h : r+1<n) (μ : Measure G) [μ.IsHaarMeasure]
    (hD₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        diag φ (r+2) g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        diag ψ (r+2) g ∂μ)<⊤) :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt h)),
        pair (r+1) g ∂μ)=
      ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.succ_le_of_lt h)),
        pair (r+2) g ∂μ := by
  let h₁:=Nat.le_of_lt h
  let h₂:=Nat.succ_le_of_lt h
  let F₁:=pair (r+1)
  let F₂:=pair (r+2)
  have hI₁ : IntegrableOn F₁ (exactDomain (rationalWhittakerNormOne (K:=K) h₁)) μ := by
    apply familyPair_integrable_of_diags j φ ψ w hj hφc hψc hwc _ μ
    · rw [familyDiag_step j φ w hj hjI hφc hφ hwc hw h μ]; exact hD₁
    · rw [familyDiag_step j ψ w hj hjI hψc hψ hwc hw h μ]; exact hD₂
  have hI₂ : IntegrableOn F₂ (exactDomain (tailLeviNormOneTop (K:=K) h₁)) μ := by
    rw [←exactDomain_congr (rationalWhittakerNormOne_step (K:=K) h)]
    exact familyPair_integrable_of_diags j φ ψ w hj hφc hψc hwc _ μ _ hD₁ hD₂
  have hInv₁ (u : rationalWhittakerNormOne (K:=K) h₁) g : F₁ (u.val*g)=F₁ g :=
    familyPair_rational_invariant j φ ψ w hjI hφ hψ hw h₁ u g
  have hInv₂ (u : tailLeviNormOneTop (K:=K) h₁) g : F₂ (u.val*g)=F₂ g := by
    let u' : rationalWhittakerNormOne (K:=K) h₂ :=
      ⟨u.val,(rationalWhittakerNormOne_step (K:=K) h).symm ▸ u.property⟩
    exact familyPair_rational_invariant j φ ψ w hjI hφ hψ hw h₂ u' g
  have hF₁ := (continuous_familyPair j φ ψ w hj hφc hψc hwc (r+1)).measurable
  have hF₂ := (continuous_familyPair j φ ψ w hj hφc hψc hwc (r+2)).measurable
  calc
    _ = ∫ g in exactDomain (tailLeviNormOneTop h₁),
        ∑' q : Gn (r+1) K ⧸ mirabolicSubgroup (r+1) K,
          F₁ (rationalLeadingNormOne h₁ q.out⁻¹*g) ∂μ :=
      stageRelative_integral h₁ μ F₁ hF₁ hInv₁ hI₁
    _ = ∫ g in exactDomain (tailLeviNormOneTop h₁),
        ∫ u in radicalNormOneDomain (afterColumns n (r+1)),F₂ (u.val*g)
          ∂radicalNormOneHaar (afterColumns n (r+1)) ∂μ :=
      integral_congr_ae (.of_forall fun g=>
        (familyPair_average_split j φ ψ w hjI hφ hψ hwc hw h g).symm)
    _ = ∫ g in exactDomain (tailLeviNormOneTop h₁),F₂ g ∂μ :=
      stageNormalizedAverage_integral h₁ μ F₂ hF₂ hInv₂ hI₂
    _ = _ := by rw [←exactDomain_congr (rationalWhittakerNormOne_step (K:=K) h)]

include hj hjI hφc hφ hwc hw in
theorem whittakerFamilyDiag_induction (h : r+1≤n) (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n)),
        diag φ 1 g ∂μ)=
      ∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),diag φ (r+1) g ∂μ := by
  induction r with
  | zero=>rfl
  | succ m ih=>
    have hm : m+1<n := by omega
    exact (ih (Nat.le_of_lt hm)).trans (familyDiag_step j φ w hj hjI hφc hφ hwc hw hm μ)

include hj hjI hφc hψc hφ hψ hwc hw in
theorem whittakerFamilyPair_induction (h : r+1≤n) (μ : Measure G) [μ.IsHaarMeasure]
    (hD₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),diag φ (r+1) g ∂μ)<⊤)
    (hD₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) h),diag ψ (r+1) g ∂μ)<⊤) :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) (by omega : 1≤n)),
        pair 1 g ∂μ)=
      ∫ g in exactDomain (rationalWhittakerNormOne (K:=K) h),pair (r+1) g ∂μ := by
  induction r with
  | zero=>rfl
  | succ m ih=>
    have hm : m+1<n := by omega
    have h₁ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt hm)),
        diag φ (m+1) g ∂μ)<⊤ := by
      rw [familyDiag_step j φ w hj hjI hφc hφ hwc hw hm μ]; exact hD₁
    have h₂ : (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) (Nat.le_of_lt hm)),
        diag ψ (m+1) g ∂μ)<⊤ := by
      rw [familyDiag_step j ψ w hj hjI hψc hψ hwc hw hm μ]; exact hD₂
    exact (ih (Nat.le_of_lt hm) h₁ h₂).trans
      (familyPair_step j φ ψ w hj hjI hφc hψc hφ hψ hwc hw hm μ hD₁ hD₂)

include hjI hφ hψ hw in
private theorem familyPair_one_radical_invariant (u : adelicUnipotentNormOne n K) (g : G) :
    pair 1 (u.val*g)=pair 1 g := by
  have he : adelicUnipotentNormOne n K=(radicalNormOne (K:=K) (afterColumns n 1)).range := by
    rw [afterColumns_one]
  let v : (radicalNormOne (K:=K) (afterColumns n 1)).range := ⟨u.val,he ▸ u.property⟩
  dsimp only
  rw [hjI _ (mem_mirabolic_radicalNormOne 1 v) g]
  exact whittakerPairStage_one_radical_invariant (hφ (j g)).left_invariant
    (hψ (j g)).left_invariant hw u g

include hj hjI hφc hψc hφ hψ hwc hw in
/-- The parameterized first stage descends through the same genuine
Weil quotient as the ordinary Whittaker pair. -/
theorem whittakerFamilyPair_one_to_adelicQuotient (hn : 1≤n)
    (μ : Measure G) [μ.IsHaarMeasure] :
    (∫ g in exactDomain (rationalWhittakerNormOne (K:=K) hn),pair 1 g ∂μ)=
      ∫ q : G⧸adelicUnipotentNormOne n K,
        (globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val*
          starRingEnd ℂ (globalWhittakerCoeff (ψ (j q.out⁻¹)) q.out⁻¹.val))*w q.out⁻¹
        ∂unipotentQuotientMeasure μ := by
  let H:=adelicUnipotentNormOne n K
  let F:=pair 1
  have hF : Measurable F := (continuous_familyPair j φ ψ w hj hφc hψc hwc _).measurable
  have hInv (u : H) (g : G) : F (u.val*g)=F g :=
    familyPair_one_radical_invariant j φ ψ w hjI hφ hψ hw u g
  calc
    _ = ∫ q,descend H F hInv q ∂unipotentQuotientMeasure μ := by
      rw [←map_whittakerStageOne_quotient hn μ,
        integral_map (measurable_inverseCoset H).aemeasurable
          (measurable_descend H hF hInv).aestronglyMeasurable]
      simp only [descend_inverseCoset]
      rfl
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with q
      conv_lhs => rw [←inverseCoset_out_inv H q,descend_inverseCoset]
      simp only [F,whittakerPairStage,columnWhittakerPeriod_one]

include hj hjI hφc hφ hwc hw in
theorem whittakerFamilyDiag_one_to_adelicQuotient (hn : 1≤n)
    (μ : Measure G) [μ.IsHaarMeasure] :
    (∫⁻ g in exactDomain (rationalWhittakerNormOne (K:=K) hn),diag φ 1 g ∂μ)=
      ∫⁻ q : G⧸adelicUnipotentNormOne n K,
        ENNReal.ofReal (‖globalWhittakerCoeff (φ (j q.out⁻¹)) q.out⁻¹.val‖^2*‖w q.out⁻¹‖)
        ∂unipotentQuotientMeasure μ := by
  let H:=adelicUnipotentNormOne n K
  let F:=diag φ 1
  have hF : Measurable F := measurable_familyDiag j φ w hj hφc hwc _
  have hInv (u : H) (g : G) : F (u.val*g)=F g := by
    simp only [F,←whittakerPairStage_diag_enorm,
      familyPair_one_radical_invariant j φ φ w hjI hφ hφ hw u g]
  calc
    _ = ∫⁻ q,descend H F hInv q ∂unipotentQuotientMeasure μ := by
      rw [←map_whittakerStageOne_quotient hn μ,
        lintegral_map (measurable_descend H hF hInv) (measurable_inverseCoset H)]
      simp only [descend_inverseCoset]
      rfl
    _ = _ := by
      apply lintegral_congr
      intro q
      conv_lhs => rw [←inverseCoset_out_inv H q,descend_inverseCoset]
      simp only [F,whittakerPairStageDiagonal,whittakerPairStageDiagonalReal,columnWhittakerPeriod_one]

end TruthMines.Core.NumberTheory.Automorphic.Global
end
