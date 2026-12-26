module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyFredholm

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### 4C-2c. Global Lifted Operators `kerrF2..kerrF5`, `+1` Sobolev Smoothing, and `𝒬_shear` / `𝒫_sub` -/

/-- `+1` Sobolev smoothing predicate on `SphereH`: `T : E →L[ℝ] SphereH s` factors through
`sphereIncl (s + 1) s : SphereH (s + 1) →L[ℝ] SphereH s` (hence is automatically compact and
bootstraps kernel elements by `+1` Sobolev derivative at every step). -/
def FactorsThroughSphereIncl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (T : E →L[ℝ] SphereH s) : Prop :=
  ∃ R : E →L[ℝ] SphereH (s + 1), T = (sphereIncl (s + 1) s (by omega)).comp R

/-- `+1` Sobolev smoothing predicate on `Sym2KillingH`: `T : E →L[ℝ] Sym2KillingH s` factors through
`sym2KillingIncl (s + 1) s`. -/
def FactorsThroughSym2KillingIncl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) (T : E →L[ℝ] Sym2KillingH s) : Prop :=
  ∃ R : E →L[ℝ] Sym2KillingH (s + 1), T = (sym2KillingIncl (s + 1) s (by omega)).comp R

lemma FactorsThroughSphereIncl.isCompactOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {T : E →L[ℝ] SphereH s} (hT : FactorsThroughSphereIncl s T) :
    IsCompactOperator T := by
  rcases hT with ⟨R, rfl⟩
  exact (isCompactOperator_sphereIncl (by omega : s < s + 1)).comp_clm R

lemma FactorsThroughSym2KillingIncl.isCompactOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {T : E →L[ℝ] Sym2KillingH s} (hT : FactorsThroughSym2KillingIncl s T) :
    IsCompactOperator T := by
  rcases hT with ⟨R, rfl⟩
  exact (isCompactOperator_sym2KillingIncl (by omega : s < s + 1)).comp_clm R

lemma FactorsThroughSphereIncl.zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℕ) :
    FactorsThroughSphereIncl s (0 : E →L[ℝ] SphereH s) :=
  ⟨0, by ext; simp⟩

lemma FactorsThroughSphereIncl.add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {T₁ T₂ : E →L[ℝ] SphereH s}
    (h₁ : FactorsThroughSphereIncl s T₁) (h₂ : FactorsThroughSphereIncl s T₂) :
    FactorsThroughSphereIncl s (T₁ + T₂) := by
  rcases h₁ with ⟨R₁, rfl⟩
  rcases h₂ with ⟨R₂, rfl⟩
  exact ⟨R₁ + R₂, by ext x; simp⟩

lemma FactorsThroughSphereIncl.sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {T₁ T₂ : E →L[ℝ] SphereH s}
    (h₁ : FactorsThroughSphereIncl s T₁) (h₂ : FactorsThroughSphereIncl s T₂) :
    FactorsThroughSphereIncl s (T₁ - T₂) := by
  rcases h₁ with ⟨R₁, rfl⟩
  rcases h₂ with ⟨R₂, rfl⟩
  exact ⟨R₁ - R₂, by ext x; simp⟩

lemma FactorsThroughSphereIncl.neg
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {T : E →L[ℝ] SphereH s} (h : FactorsThroughSphereIncl s T) :
    FactorsThroughSphereIncl s (-T) := by
  rcases h with ⟨R, rfl⟩
  exact ⟨-R, by ext x; simp⟩

lemma FactorsThroughSphereIncl.smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (c : ℝ) {T : E →L[ℝ] SphereH s} (h : FactorsThroughSphereIncl s T) :
    FactorsThroughSphereIncl s (c • T) := by
  rcases h with ⟨R, rfl⟩
  exact ⟨c • R, by ext x; simp⟩

lemma FactorsThroughSphereIncl.finset_sum
    {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (S : Finset ι) {F : ι → E →L[ℝ] SphereH s}
    (hF : ∀ i ∈ S, FactorsThroughSphereIncl s (F i)) :
    FactorsThroughSphereIncl s (∑ i ∈ S, F i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using FactorsThroughSphereIncl.zero s
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a S)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma FactorsThroughSphereIncl.comp_right
    {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {s : ℕ} {T : E₁ →L[ℝ] SphereH s} (hT : FactorsThroughSphereIncl s T)
    (A : E₀ →L[ℝ] E₁) :
    FactorsThroughSphereIncl s (T.comp A) := by
  rcases hT with ⟨R, rfl⟩
  exact ⟨R.comp A, rfl⟩

lemma FactorsThroughSphereIncl.of_incl_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s r : ℕ} (hrs : s + 1 ≤ r) (R : E →L[ℝ] SphereH r) :
    FactorsThroughSphereIncl s ((sphereIncl r s (by omega)).comp R) :=
  ⟨(sphereIncl r (s + 1) hrs).comp R, by
    ext x; simp [sphereIncl_comp_apply]⟩

lemma FactorsThroughSym2KillingIncl.of_slots
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {L : Fin 3 → Fin 3 → E →L[ℝ] SphereH s}
    (hL : ∀ a d : Fin 3, FactorsThroughSphereIncl s (L a d)) :
    FactorsThroughSym2KillingIncl s (mkSym2KillingCLM L) := by
  choose R hR using hL
  refine ⟨mkSym2KillingCLM R, ?_⟩
  ext x a d
  change L a d x = sphereIncl (s + 1) s _ (R a d x)
  rw [hR a d]; rfl

lemma FactorsThroughSym2KillingIncl.slot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {T : E →L[ℝ] Sym2KillingH s}
    (hT : FactorsThroughSym2KillingIncl s T) (a d : Fin 3) :
    FactorsThroughSphereIncl s ((projKillingMatCLM s a d).comp T) := by
  rcases hT with ⟨R, rfl⟩
  exact ⟨(projKillingMatCLM (s + 1) a d).comp R, rfl⟩

lemma FactorsThroughSym2KillingIncl.zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (s : ℕ) :
    FactorsThroughSym2KillingIncl s (0 : E →L[ℝ] Sym2KillingH s) :=
  ⟨0, by ext; simp⟩

lemma FactorsThroughSym2KillingIncl.add
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {T₁ T₂ : E →L[ℝ] Sym2KillingH s}
    (h₁ : FactorsThroughSym2KillingIncl s T₁) (h₂ : FactorsThroughSym2KillingIncl s T₂) :
    FactorsThroughSym2KillingIncl s (T₁ + T₂) := by
  rcases h₁ with ⟨R₁, rfl⟩
  rcases h₂ with ⟨R₂, rfl⟩
  exact ⟨R₁ + R₂, by ext x a d; simp⟩

lemma FactorsThroughSym2KillingIncl.sub
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {T₁ T₂ : E →L[ℝ] Sym2KillingH s}
    (h₁ : FactorsThroughSym2KillingIncl s T₁) (h₂ : FactorsThroughSym2KillingIncl s T₂) :
    FactorsThroughSym2KillingIncl s (T₁ - T₂) := by
  rcases h₁ with ⟨R₁, rfl⟩
  rcases h₂ with ⟨R₂, rfl⟩
  exact ⟨R₁ - R₂, by ext x a d; simp⟩

lemma FactorsThroughSym2KillingIncl.smul
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} (c : ℝ) {T : E →L[ℝ] Sym2KillingH s}
    (h : FactorsThroughSym2KillingIncl s T) :
    FactorsThroughSym2KillingIncl s (c • T) := by
  rcases h with ⟨R, rfl⟩
  exact ⟨c • R, by ext x a d; simp⟩

lemma FactorsThroughSym2KillingIncl.comp_right
    {E₀ E₁ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    {s : ℕ} {T : E₁ →L[ℝ] Sym2KillingH s} (hT : FactorsThroughSym2KillingIncl s T)
    (A : E₀ →L[ℝ] E₁) :
    FactorsThroughSym2KillingIncl s (T.comp A) := by
  rcases hT with ⟨R, rfl⟩
  exact ⟨R.comp A, rfl⟩

lemma mulSmoothCLM_comp_sphereIncl (a : SmoothSphereFn) (s r : ℕ) (hrs : r ≤ s) :
    (mulSmoothCLM a r).comp (sphereIncl s r hrs) =
      (sphereIncl s r hrs).comp (mulSmoothCLM a s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma thetaPullbackCLM_comp_sphereIncl (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (thetaPullbackCLM b hb r).comp (sphereIncl s r hrs) =
      (sphereIncl s r hrs).comp (thetaPullbackCLM b hb s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma thetaPushforwardCLM_comp_sphereIncl (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (thetaPushforwardCLM b hb r).comp (sphereIncl s r hrs) =
      (sphereIncl s r hrs).comp (thetaPushforwardCLM b hb s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma tangentialGradLH_comp_sphereIncl (a : Fin 3) (s r : ℕ) (hrs : r ≤ s) :
    (tangentialGradLH a r).comp (sphereIncl (s + 1) (r + 1) (by omega)) =
      (sphereIncl s r hrs).comp (tangentialGradLH a s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma sphereLapH_comp_sphereIncl (s r : ℕ) (hrs : r ≤ s) :
    (sphereLapH r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (sphereLapH s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma killWordLH_comp_sphereIncl (α : List (Fin 3)) (s r : ℕ) (hrs : r ≤ s) :
    (killWordLH α r).comp (sphereIncl (s + α.length) (r + α.length) (by omega)) =
      (sphereIncl s r hrs).comp (killWordLH α s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma extendChartDiffOpCLM_comp_sphereIncl (d n : ℕ) (s r : ℕ) (hrs : r ≤ s)
    (c : Bool → Fin n → Pt2 → ℝ)
    (hc : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool)
    (hdirs : ∀ i : Fin n, (dirs i).length ≤ d) :
    (extendChartDiffOpCLM d n r c hc dirs hdirs).comp
        (sphereIncl (s + d) (r + d) (by omega)) =
      (sphereIncl s r hrs).comp (extendChartDiffOpCLM d n s c hc dirs hdirs) := by
  apply clm_eq_of_smoothToSphereH_eq
  intro f
  unfold extendChartDiffOpCLM
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    sphereIncl_smooth, killWordLH_smooth, mulSmoothCLM_smooth]

lemma FactorsThroughSphereIncl.comp_left_of_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s : ℕ} {D₀ : SphereH r →L[ℝ] SphereH s} {D₁ : SphereH (r + 1) →L[ℝ] SphereH (s + 1)}
    (hcomm : D₀.comp (sphereIncl (r + 1) r (by omega)) =
      (sphereIncl (s + 1) s (by omega)).comp D₁)
    {T : E →L[ℝ] SphereH r} (hT : FactorsThroughSphereIncl r T) :
    FactorsThroughSphereIncl s (D₀.comp T) := by
  rcases hT with ⟨R, rfl⟩
  exact ⟨D₁.comp R, by rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.comp_assoc]⟩

lemma divDivKillingH_comp_sym2KillingIncl (s r : ℕ) (hrs : r ≤ s) :
    (divDivKillingH r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (divDivKillingH s) := by
  ext T
  unfold divDivKillingH
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    projKillingMatCLM_apply, sym2KillingIncl_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  have h1 := congrFun (congrArg DFunLike.coe (killLH_comp_sphereIncl d (s + 1) (r + 1) (by omega))) (T a d)
  have h2 := congrFun (congrArg DFunLike.coe (killLH_comp_sphereIncl a s r hrs))
    (killLH d (s + 1) (T a d))
  dsimp at h1 h2
  rw [h1, h2]

lemma curlDivKillingH_comp_sym2KillingIncl (s r : ℕ) (hrs : r ≤ s) :
    (curlDivKillingH r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (curlDivKillingH s) := by
  ext T
  unfold curlDivKillingH
  simp only [_root_.neg_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    map_neg, map_sum, projKillingMatCLM_apply, sym2KillingIncl_apply]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  have h1 := congrFun (congrArg DFunLike.coe (killLH_comp_sphereIncl d (s + 1) (r + 1) (by omega))) (T a d)
  have h2 := congrFun (congrArg DFunLike.coe (tangentialGradLH_comp_sphereIncl a s r hrs))
    (killLH d (s + 1) (T a d))
  dsimp at h1 h2
  rw [h1, h2]

lemma kerrHorTraceCLM_comp_sym2KillingIncl (b : ℝ) (s r : ℕ) (hrs : r ≤ s) :
    (kerrHorTraceCLM b r).comp (sym2KillingIncl s r hrs) =
      (sphereIncl s r hrs).comp (kerrHorTraceCLM b s) := by
  ext T
  unfold kerrHorTraceCLM
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum,
    projKillingMatCLM_apply, sym2KillingIncl_apply]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
  exact congrFun (congrArg DFunLike.coe (mulSmoothCLM_comp_sphereIncl _ s r hrs)) (T a d)

lemma kerrHorTracefreeCLM_comp_sym2KillingIncl (b : ℝ) (s r : ℕ) (hrs : r ≤ s) :
    (kerrHorTracefreeCLM b r).comp (sym2KillingIncl s r hrs) =
      (sym2KillingIncl s r hrs).comp (kerrHorTracefreeCLM b s) := by
  ext T a d
  have ht := congrFun (congrArg DFunLike.coe (kerrHorTraceCLM_comp_sym2KillingIncl b s r hrs)) T
  have hm := congrFun (congrArg DFunLike.coe
    (mulSmoothCLM_comp_sphereIncl (kerrHorMetricSym2Smooth b a d) s r hrs)) (kerrHorTraceCLM b s T)
  dsimp at ht hm
  simp only [kerrHorTracefreeCLM, ContinuousLinearMap.comp_apply, _root_.sub_apply,
    ContinuousLinearMap.id_apply, Pi.sub_apply, mkSym2KillingCLM_apply, sym2KillingIncl_apply,
    _root_.smul_apply, map_sub, map_smul, ht, hm]

lemma unifPushWeightedTracefreeCLM_comp_sym2KillingIncl (k : ℕ) (b : ℝ) (hb : |b| < 1)
    (s r : ℕ) (hrs : r ≤ s) :
    (unifPushWeightedTracefreeCLM k b hb r).comp (sym2KillingIncl s r hrs) =
      (sym2KillingIncl s r hrs).comp (unifPushWeightedTracefreeCLM k b hb s) := by
  ext T a m
  unfold unifPushWeightedTracefreeCLM
  have htf := congrFun (congrArg DFunLike.coe (kerrHorTracefreeCLM_comp_sym2KillingIncl b s r hrs)) T
  dsimp at htf
  simp only [ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, sym2KillingIncl_apply, htf]
  have hpush := congrFun (congrArg DFunLike.coe (thetaPushforwardCLM_comp_sphereIncl b hb s r hrs))
    (∑ d : Fin 3, ∑ e : Fin 3,
      mulSmoothCLM ((thetaConfSmooth b) ^ k * thetaPushMatSmooth b a d * thetaPushMatSmooth b m e) s
        (kerrHorTracefreeCLM b s T d e))
  dsimp at hpush
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply,
    sym2KillingIncl_apply]
  rw [← hpush]
  congr 1
  rw [map_sum]; refine Finset.sum_congr rfl fun d _ => ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun e _ => ?_
  exact congrFun (congrArg DFunLike.coe (mulSmoothCLM_comp_sphereIncl _ s r hrs)) _

lemma unifPushTraceCLM_comp_sym2KillingIncl (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (unifPushTraceCLM b hb r).comp (sym2KillingIncl s r hrs) =
      (sphereIncl s r hrs).comp (unifPushTraceCLM b hb s) := by
  ext T
  unfold unifPushTraceCLM
  have ht := congrFun (congrArg DFunLike.coe (kerrHorTraceCLM_comp_sym2KillingIncl b s r hrs)) T
  have hm := congrFun (congrArg DFunLike.coe
    (mulSmoothCLM_comp_sphereIncl ((thetaConfSmooth b) ^ 3) s r hrs)) (kerrHorTraceCLM b s T)
  have hp := congrFun (congrArg DFunLike.coe (thetaPushforwardCLM_comp_sphereIncl b hb s r hrs))
    (mulSmoothCLM ((thetaConfSmooth b) ^ 3) s (kerrHorTraceCLM b s T))
  dsimp at ht hm hp ⊢
  rw [ht, hm, hp]

/-- `+1` Sobolev smoothing upgrade of `isCompactOperator_extendChartDiffOpCLM_sub_of_top_eq`. -/
theorem factorsThroughSphereIncl_extendChartDiffOpCLM_sub_of_top_eq (d n : ℕ) (s : ℕ)
    (c₁ c₂ : Bool → Fin n → Pt2 → ℝ)
    (hc₁ : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c₁ b i) (stereoDisk2 4))
    (hc₂ : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c₂ b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool)
    (hdirs : ∀ i : Fin n, (dirs i).length ≤ d)
    (htop : ∀ (b : Bool) (i : Fin n), ¬ (dirs i).length < d →
      ∀ p ∈ stereoDisk2 4, c₁ b i p = c₂ b i p) :
    FactorsThroughSphereIncl s
      (extendChartDiffOpCLM d n s c₁ hc₁ dirs hdirs -
       extendChartDiffOpCLM d n s c₂ hc₂ dirs hdirs) := by
  unfold extendChartDiffOpCLM
  simp_rw [← Finset.sum_sub_distrib]
  refine FactorsThroughSphereIncl.finset_sum Finset.univ fun b _ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun i _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun k _ => ?_
  by_cases hlt : (dirs i).length < d
  · have hspec :=
      (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
    have hα : ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k).length + 1 ≤ d :=
      lt_of_le_of_lt (hspec.2.1 k) hlt
    have hterm : ∀ (a : SmoothSphereFn),
        FactorsThroughSphereIncl s
          ((mulSmoothCLM a s).comp
            ((killWordLH ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k) s).comp
              (sphereIncl (s + d) _ (by omega)))) := fun a =>
      ⟨(mulSmoothCLM a (s + 1)).comp
        ((killWordLH ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k) (s + 1)).comp
          (sphereIncl (s + d) (s + 1 + ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k).length)
            (by omega))),
       clm_eq_of_smoothToSphereH_eq fun f => by simp⟩
    exact (hterm _).sub (hterm _)
  · have hspec :=
      (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
    have hlift :
        mulPsiLift b (fun p => c₁ b i p *
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
          ((hc₁ b i).mul (hspec.1 k).contDiffOn) =
        mulPsiLift b (fun p => c₂ b i p *
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
          ((hc₂ b i).mul (hspec.1 k).contDiffOn) :=
      mulPsiLift_congr_on_stereoDisk4 b _ _ fun p hp => by rw [htop b i hlt p hp]
    rw [hlift, sub_self]
    exact FactorsThroughSphereIncl.zero s

theorem factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub (s : ℕ)
    (c₁ c₂ : Bool → Fin 6 → Pt2 → ℝ)
    (hc₁ : ∀ (b : Bool) (i : Fin 6), ContDiffOn ℝ smoothOrder (c₁ b i) (stereoDisk2 4))
    (hc₂ : ∀ (b : Bool) (i : Fin 6), ContDiffOn ℝ smoothOrder (c₂ b i) (stereoDisk2 4))
    (htop3 : ∀ (b : Bool), ∀ p ∈ stereoDisk2 4, c₁ b 3 p = c₂ b 3 p)
    (htop4 : ∀ (b : Bool), ∀ p ∈ stereoDisk2 4, c₁ b 4 p = c₂ b 4 p)
    (htop5 : ∀ (b : Bool), ∀ p ∈ stereoDisk2 4, c₁ b 5 p = c₂ b 5 p) :
    FactorsThroughSphereIncl s
      (extendChartDiffOpCLM 2 6 s c₁ hc₁ dirs2 dirs2_length_le -
       extendChartDiffOpCLM 2 6 s c₂ hc₂ dirs2 dirs2_length_le) := by
  refine factorsThroughSphereIncl_extendChartDiffOpCLM_sub_of_top_eq 2 6 s c₁ c₂ hc₁ hc₂
    dirs2 dirs2_length_le fun b i hnot p hp => ?_
  fin_cases i
  · exact absurd (by decide : (dirs2 0).length < 2) hnot
  · exact absurd (by decide : (dirs2 1).length < 2) hnot
  · exact absurd (by decide : (dirs2 2).length < 2) hnot
  · exact htop3 b p hp
  · exact htop4 b p hp
  · exact htop5 b p hp

theorem factorsThroughSphereIncl_extendChartDiffOpCLM_lt (d n : ℕ) (s : ℕ)
    (c : Bool → Fin n → Pt2 → ℝ)
    (hc : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool)
    (hdirs_lt : ∀ i : Fin n, (dirs i).length < d) :
    FactorsThroughSphereIncl s
      (extendChartDiffOpCLM d n s c hc dirs (fun i => le_of_lt (hdirs_lt i))) := by
  unfold extendChartDiffOpCLM
  refine FactorsThroughSphereIncl.finset_sum Finset.univ fun b _ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun i _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun k _ => ?_
  have hspec :=
    (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
  have hα : ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k).length + 1 ≤ d :=
    lt_of_le_of_lt (hspec.2.1 k) (hdirs_lt i)
  exact ⟨(mulSmoothCLM (mulPsiLift b (fun p => c b i p * (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p) ((hc b i).mul (hspec.1 k).contDiffOn)) (s + 1)).comp
    ((killWordLH ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k) (s + 1)).comp
      (sphereIncl (s + d) (s + 1 + ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k).length)
        (by omega))),
    clm_eq_of_smoothToSphereH_eq fun f => by simp⟩

/-- `+1` Sobolev smoothing upgrade of `isCompactOperator_thetaConj_kill2_sub`. -/
lemma factorsThroughSphereIncl_thetaConj_kill2_sub (b : ℝ) (hb : |b| < 1)
    (Ψ : SmoothSphereFn) (m n : Fin 3) (s : ℕ) :
    FactorsThroughSphereIncl s
      ((mulSmoothCLM Ψ s).comp
        ((thetaPullbackCLM b hb s).comp
          ((killLH m s).comp ((killLH n (s + 1)).comp (thetaPushforwardCLM b hb (s + 2))))) -
       so3SecondOrderCLM
        (fun j l => Ψ * thetaPushMatSmooth b m j * thetaPushMatSmooth b n l) s) := by
  have hpush_pull : ∀ r : ℕ,
      (thetaPushforwardCLM b hb r).comp (thetaPullbackCLM b hb r) =
      ContinuousLinearMap.id ℝ (SphereH r) := fun r => by
    ext u; exact (thetaPullbackSphereEquiv b hb r).symm_apply_apply u
  have hcomm_mul : ∀ (j : Fin 3) (a : SmoothSphereFn),
      (killLH j s).comp (mulSmoothCLM a (s + 1)) - (mulSmoothCLM a s).comp (killLH j s) =
      (mulSmoothCLM (killL j a) s).comp (sphereIncl (s + 1) s (by omega)) := by
    intro j a
    apply clm_eq_of_smoothToSphereH_eq; intro g
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, mulSmoothCLM_smooth,
      killLH_smooth, sphereIncl_smooth, ← smoothToSphereH_sub, killL_mul]
    congr 1; ext c p; simp [SmoothSphereFn.sub_chart, SmoothSphereFn.add_chart]
  have heq :
      (mulSmoothCLM Ψ s).comp
        ((thetaPullbackCLM b hb s).comp
          ((killLH m s).comp ((killLH n (s + 1)).comp (thetaPushforwardCLM b hb (s + 2))))) -
      so3SecondOrderCLM
        (fun j l => Ψ * thetaPushMatSmooth b m j * thetaPushMatSmooth b n l) s =
      ∑ j : Fin 3, ∑ l : Fin 3,
        ((mulSmoothCLM (Ψ * thetaPushMatSmooth b m j) s).comp
          ((mulSmoothCLM (killL j (thetaPushMatSmooth b n l)) s).comp
            ((sphereIncl (s + 1) s (by omega)).comp (killLH l (s + 1))))) := by
    apply clm_eq_of_smoothToSphereH_eq; intro f
    have h1 := congrFun (congrArg DFunLike.coe
      (thetaPullbackCLM_comp_killLH_comp_thetaPushforwardCLM b hb n (s + 1)))
      (smoothToSphereH (s + 2) f)
    have h2 : (killLH n (s + 1)) (thetaPushforwardCLM b hb (s + 2) (smoothToSphereH (s + 2) f)) =
        thetaPushforwardCLM b hb (s + 1)
          (thetaPullbackCLM b hb (s + 1)
            ((killLH n (s + 1)) (thetaPushforwardCLM b hb (s + 2) (smoothToSphereH (s + 2) f)))) :=
      (congrFun (congrArg DFunLike.coe (hpush_pull (s + 1))) _).symm
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply] at h1
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply]
    rw [h2, h1, map_sum, map_sum, map_sum, map_sum]
    have h3 : ∀ l : Fin 3,
        thetaPullbackCLM b hb s
          (killLH m s
            (thetaPushforwardCLM b hb (s + 1)
              (mulSmoothCLM (thetaPushMatSmooth b n l) (s + 1)
                (killLH l (s + 1) (smoothToSphereH (s + 2) f))))) =
        ∑ j : Fin 3,
          mulSmoothCLM (thetaPushMatSmooth b m j) s
            (killLH j s
              (mulSmoothCLM (thetaPushMatSmooth b n l) (s + 1)
                (killLH l (s + 1) (smoothToSphereH (s + 2) f)))) := fun l => by
      simpa only [_root_.sum_apply, ContinuousLinearMap.comp_apply] using
        congrFun (congrArg DFunLike.coe
          (thetaPullbackCLM_comp_killLH_comp_thetaPushforwardCLM b hb m s))
          (mulSmoothCLM (thetaPushMatSmooth b n l) (s + 1)
            (killLH l (s + 1) (smoothToSphereH (s + 2) f)))
    simp_rw [h3, map_sum]
    rw [Finset.sum_comm]
    unfold so3SecondOrderCLM
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
    have hc := congrFun (congrArg DFunLike.coe (hcomm_mul j (thetaPushMatSmooth b n l)))
      (killLH l (s + 1) (smoothToSphereH (s + 2) f))
    simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply] at hc
    have hmul_assoc : ∀ (a₁ a₂ : SmoothSphereFn) (u : SphereH s),
        mulSmoothCLM (a₁ * a₂) s u = mulSmoothCLM a₁ s (mulSmoothCLM a₂ s u) := fun a₁ a₂ u =>
      congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
        (L₁ := mulSmoothCLM (a₁ * a₂) s)
        (L₂ := (mulSmoothCLM a₁ s).comp (mulSmoothCLM a₂ s)) fun g => by simp [mul_assoc])) u
    rw [hmul_assoc (Ψ * thetaPushMatSmooth b m j) (thetaPushMatSmooth b n l),
        hmul_assoc Ψ (thetaPushMatSmooth b m j), ← map_sub, ← map_sub, hc,
        ← hmul_assoc Ψ (thetaPushMatSmooth b m j)]
  rw [heq]
  refine FactorsThroughSphereIncl.finset_sum Finset.univ fun j _ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun l _ => ?_
  have h1 : FactorsThroughSphereIncl s ((sphereIncl (s + 1) s (by omega)).comp (killLH l (s + 1))) :=
    ⟨killLH l (s + 1), rfl⟩
  exact (h1.comp_left_of_comm (mulSmoothCLM_comp_sphereIncl _ (s + 1) s (by omega))).comp_left_of_comm
    (mulSmoothCLM_comp_sphereIncl _ (s + 1) s (by omega))

/-! #### 1. `iterPDeriv` Linearity, `slotPlanar`, and Pointwise Taylor Expansion -/

lemma iterPDeriv_add (dirs : List Bool) {f g : Pt2 → ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g) :
    iterPDeriv dirs (fun q => f q + g q) = fun q => iterPDeriv dirs f q + iterPDeriv dirs g q := by
  induction dirs with
  | nil => rfl
  | cons d tl ih =>
    ext p
    change pderivDir d (iterPDeriv tl (fun q => f q + g q)) p = _
    rw [ih]
    exact pderivDir_add d
      ((contDiff_smooth_iterPDeriv tl hf).differentiable (by simp [smoothOrder]) p)
      ((contDiff_smooth_iterPDeriv tl hg).differentiable (by simp [smoothOrder]) p)

lemma iterPDeriv_const_mul (dirs : List Bool) (a : ℝ) {f : Pt2 → ℝ}
    (hf : ContDiff ℝ smoothOrder f) :
    iterPDeriv dirs (fun q => a * f q) = fun q => a * iterPDeriv dirs f q := by
  induction dirs with
  | nil => rfl
  | cons d tl ih =>
    ext p
    change pderivDir d (iterPDeriv tl (fun q => a * f q)) p = _
    rw [ih, pderivDir_mul d (differentiableAt_const a)
      ((contDiff_smooth_iterPDeriv tl hf).differentiable (by simp [smoothOrder]) p)]
    have hc0 : pderivDir d (fun _ : Pt2 => a) p = 0 := by
      cases d <;> simp [pderivDir, pderivX_const, pderivY_const]
    rw [hc0]; simp only [iterPDeriv]; ring

lemma iterPDeriv_sub (dirs : List Bool) {f g : Pt2 → ℝ}
    (hf : ContDiff ℝ smoothOrder f) (hg : ContDiff ℝ smoothOrder g) :
    iterPDeriv dirs (fun q => f q - g q) = fun q => iterPDeriv dirs f q - iterPDeriv dirs g q := by
  have hrew : (fun q => f q - g q) = fun q => f q + (-1 : ℝ) * g q := by ext q; ring
  rw [hrew, iterPDeriv_add dirs hf (contDiff_const.mul hg), iterPDeriv_const_mul dirs (-1) hg]
  ext q; ring

lemma iterPDeriv_finset_sum {ι : Type*} (dirs : List Bool) (S : Finset ι) {F : ι → Pt2 → ℝ}
    (hF : ∀ i ∈ S, ContDiff ℝ smoothOrder (F i)) :
    iterPDeriv dirs (fun q => ∑ i ∈ S, F i q) =
      fun q => ∑ i ∈ S, iterPDeriv dirs (F i) q := by
  classical
  have hzero_dirs : ∀ l : List Bool, iterPDeriv l (fun _ : Pt2 => (0 : ℝ)) = fun _ => (0 : ℝ) := by
    intro l; induction l with
    | nil => rfl
    | cons d tl ih =>
      ext p; change pderivDir d (iterPDeriv tl (fun _ => (0 : ℝ))) p = 0
      rw [ih]; cases d <;> simp [pderivDir, pderivX_const, pderivY_const]
  induction S using Finset.induction_on with
  | empty =>
    have h0 : (fun q : Pt2 => ∑ i ∈ (∅ : Finset ι), F i q) = fun _ => (0 : ℝ) := by ext; simp
    have h0' : (fun q : Pt2 => ∑ i ∈ (∅ : Finset ι), iterPDeriv dirs (F i) q) = fun _ => (0 : ℝ) := by
      ext; simp
    rw [h0, h0']; exact hzero_dirs dirs
  | @insert a S ha ih =>
    have hrew : (fun q => ∑ i ∈ insert a S, F i q) =
        fun q => F a q + ∑ i ∈ S, F i q := by ext q; exact Finset.sum_insert ha
    rw [hrew, iterPDeriv_add dirs (hF a (Finset.mem_insert_self a S))
      (ContDiff.sum fun i hi => hF i (Finset.mem_insert_of_mem hi)),
      ih (fun i hi => hF i (Finset.mem_insert_of_mem hi))]
    ext q; exact (Finset.sum_insert (f := fun i => iterPDeriv dirs (F i) q) ha).symm

lemma contDiff_taylorMon2 (l : Fin 6) (p₀ : Pt2) :
    ContDiff ℝ smoothOrder (taylorMon2 l p₀) :=
  (contDiff_uncurry_taylorMon2 l).comp (contDiff_const.prodMk contDiff_id)

lemma contDiff_taylorMon3 (l : Fin 10) (p₀ : Pt2) :
    ContDiff ℝ smoothOrder (taylorMon3 l p₀) :=
  (contDiff_uncurry_taylorMon3 l).comp (contDiff_const.prodMk contDiff_id)

lemma taylorRem2_dirs2_zero {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f)
    (p₀ : Pt2) (m : Fin 6) :
    iterPDeriv (dirs2 m)
      (fun q => f q - ∑ l : Fin 6, iterPDeriv (dirs2 l) f p₀ * taylorMon2 l p₀ q) p₀ = 0 := by
  have hsum_cd : ContDiff ℝ smoothOrder
      (fun q => ∑ l : Fin 6, iterPDeriv (dirs2 l) f p₀ * taylorMon2 l p₀ q) :=
    ContDiff.sum fun l _ => contDiff_const.mul (contDiff_taylorMon2 l p₀)
  have h1 := congrFun (iterPDeriv_sub (dirs2 m) hf hsum_cd) p₀
  have h2 := congrFun (iterPDeriv_finset_sum (dirs2 m) Finset.univ
    (F := fun l q => iterPDeriv (dirs2 l) f p₀ * taylorMon2 l p₀ q)
    (fun l _ => contDiff_const.mul (contDiff_taylorMon2 l p₀))) p₀
  rw [h1, h2]
  have h3 : (∑ l : Fin 6,
      iterPDeriv (dirs2 m) (fun q => iterPDeriv (dirs2 l) f p₀ * taylorMon2 l p₀ q) p₀) =
      iterPDeriv (dirs2 m) f p₀ := by
    calc (∑ l : Fin 6,
          iterPDeriv (dirs2 m) (fun q => iterPDeriv (dirs2 l) f p₀ * taylorMon2 l p₀ q) p₀)
        = ∑ l : Fin 6, iterPDeriv (dirs2 l) f p₀ * iterPDeriv (dirs2 m) (taylorMon2 l p₀) p₀ := by
          refine Finset.sum_congr rfl fun l _ =>
            congrFun (iterPDeriv_const_mul (dirs2 m) _ (contDiff_taylorMon2 l p₀)) p₀
      _ = iterPDeriv (dirs2 m) f p₀ := by
          simp_rw [iterPDeriv_taylorMon2]; simp
  rw [h3, sub_self]

lemma taylorRem3_dirs3_zero {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f)
    (p₀ : Pt2) (m : Fin 10) :
    iterPDeriv (dirs3 m)
      (fun q => f q - ∑ l : Fin 10, iterPDeriv (dirs3 l) f p₀ * taylorMon3 l p₀ q) p₀ = 0 := by
  have hsum_cd : ContDiff ℝ smoothOrder
      (fun q => ∑ l : Fin 10, iterPDeriv (dirs3 l) f p₀ * taylorMon3 l p₀ q) :=
    ContDiff.sum fun l _ => contDiff_const.mul (contDiff_taylorMon3 l p₀)
  have h1 := congrFun (iterPDeriv_sub (dirs3 m) hf hsum_cd) p₀
  have h2 := congrFun (iterPDeriv_finset_sum (dirs3 m) Finset.univ
    (F := fun l q => iterPDeriv (dirs3 l) f p₀ * taylorMon3 l p₀ q)
    (fun l _ => contDiff_const.mul (contDiff_taylorMon3 l p₀))) p₀
  rw [h1, h2]
  have h3 : (∑ l : Fin 10,
      iterPDeriv (dirs3 m) (fun q => iterPDeriv (dirs3 l) f p₀ * taylorMon3 l p₀ q) p₀) =
      iterPDeriv (dirs3 m) f p₀ := by
    calc (∑ l : Fin 10,
          iterPDeriv (dirs3 m) (fun q => iterPDeriv (dirs3 l) f p₀ * taylorMon3 l p₀ q) p₀)
        = ∑ l : Fin 10, iterPDeriv (dirs3 l) f p₀ * iterPDeriv (dirs3 m) (taylorMon3 l p₀) p₀ := by
          refine Finset.sum_congr rfl fun l _ =>
            congrFun (iterPDeriv_const_mul (dirs3 m) _ (contDiff_taylorMon3 l p₀)) p₀
      _ = iterPDeriv (dirs3 m) f p₀ := by
          simp_rw [iterPDeriv_taylorMon3]; simp
  rw [h3, sub_self]

lemma iterPDeriv_zero_of_xyJetZeroAt :
    ∀ (dirs : List Bool) {p₀ : Pt2} {g : Pt2 → ℝ},
      ContDiff ℝ smoothOrder g →
      XYJetZeroAt dirs.length p₀ (fun z : Vec4 => g (z 2, z 3)) →
      iterPDeriv dirs g p₀ = 0
  | [], p₀, g, _, hxy => by
    have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
    simpa [iterPDeriv] using hxy 1 hv1
  | d :: tl, p₀, g, hg, hxy => by
    have hrec : ∀ (l : List Bool) {h : Pt2 → ℝ},
        ContDiff ℝ smoothOrder h →
        XYJetZeroAt l.length p₀ (fun z : Vec4 => h (z 2, z 3)) →
        (∀ v ∈ Ioo (0 : ℝ) 2, (fun z : Vec4 => iterPDeriv l h (z 2, z 3)) (mkVec4 0 v p₀.1 p₀.2) = 0) := by
      intro l; induction l with
      | nil => intro h _ hx v hv; exact hx v hv
      | cons d' l' ih =>
        intro h hh hx
        -- Push `l'` inside `XYJetZeroAt (l'.length + 1)` to get `XYJetZeroAt 1` of `iterPDeriv l' h`:
        have hpush : ∀ (r : List Bool) (k : ℕ) {u : Pt2 → ℝ},
            ContDiff ℝ smoothOrder u →
            XYJetZeroAt (r.length + k) p₀ (fun z : Vec4 => u (z 2, z 3)) →
            XYJetZeroAt k p₀ (fun z : Vec4 => iterPDeriv r u (z 2, z 3)) := by
          intro r; induction r with
          | nil => intro k u _ hxu; simpa [iterPDeriv] using hxu
          | cons dr rl ihr =>
            intro k u hu hxu
            have h1 : XYJetZeroAt (rl.length + (k + 1)) p₀ (fun z : Vec4 => u (z 2, z 3)) := by
              simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1 k] using hxu
            have h2 := ihr (k + 1) hu h1
            have hu_rl := contDiff_smooth_iterPDeriv rl hu
            cases dr
            · have heq : pderiv4 3 (fun w : Vec4 => iterPDeriv rl u (w 2, w 3)) =
                  fun w : Vec4 => iterPDeriv (false :: rl) u (w 2, w 3) := by
                ext w; exact (pderiv4_two_three_liftPt2 hu_rl w).2
              rw [← heq]; exact h2.2.2
            · have heq : pderiv4 2 (fun w : Vec4 => iterPDeriv rl u (w 2, w 3)) =
                  fun w : Vec4 => iterPDeriv (true :: rl) u (w 2, w 3) := by
                ext w; exact (pderiv4_two_three_liftPt2 hu_rl w).1
              rw [← heq]; exact h2.2.1
        have h0 := hpush (d' :: l') 0 hh (by simpa using hx)
        exact h0
    exact hrec (d :: tl) hg hxy 1 (by norm_num)

lemma iterPDeriv_dirs2_mul_zero {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {a f : Pt2 → ℝ} (ha : ContDiff ℝ smoothOrder a) (hf : ContDiff ℝ smoothOrder f)
    (hz : ∀ l : Fin 6, iterPDeriv (dirs2 l) f p₀ = 0) (m : Fin 6) :
    iterPDeriv (dirs2 m) (fun q => a q * f q) p₀ = 0 := by
  have hxy_f := xyJetZeroAt_of_dirs2_zero hf hz
  have hcd_a : ContDiffOn ℝ smoothOrder (fun z : Vec4 => a (z 2, z 3)) (cylH4 0 2) :=
    (ha.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have hcd_f : ContDiffOn ℝ smoothOrder (fun z : Vec4 => f (z 2, z 3)) (cylH4 0 2) :=
    (hf.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have hxy_af : XYJetZeroAt (dirs2 m).length p₀ (fun z : Vec4 => (a (z 2, z 3) * f (z 2, z 3))) :=
    (hxy_f.mul hp₀ hcd_a hcd_f).of_le (dirs2_length_le m)
  exact iterPDeriv_zero_of_xyJetZeroAt (dirs2 m) (ha.mul hf) hxy_af

lemma iterPDeriv_dirs3_mul_zero {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {a f : Pt2 → ℝ} (ha : ContDiff ℝ smoothOrder a) (hf : ContDiff ℝ smoothOrder f)
    (hz : ∀ l : Fin 10, iterPDeriv (dirs3 l) f p₀ = 0) (m : Fin 10) :
    iterPDeriv (dirs3 m) (fun q => a q * f q) p₀ = 0 := by
  have hxy_f := xyJetZeroAt_of_dirs3_zero hf hz
  have hcd_a : ContDiffOn ℝ smoothOrder (fun z : Vec4 => a (z 2, z 3)) (cylH4 0 2) :=
    (ha.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have hcd_f : ContDiffOn ℝ smoothOrder (fun z : Vec4 => f (z 2, z 3)) (cylH4 0 2) :=
    (hf.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))).contDiffOn
  have hle3 : (dirs3 m).length ≤ 3 := Nat.le_of_lt_succ (dirs3_length_lt_four m)
  have hxy_af : XYJetZeroAt (dirs3 m).length p₀ (fun z : Vec4 => (a (z 2, z 3) * f (z 2, z 3))) :=
    (hxy_f.mul hp₀ hcd_a hcd_f).of_le hle3
  exact iterPDeriv_zero_of_xyJetZeroAt (dirs3 m) (ha.mul hf) hxy_af

lemma taylor_expand_dirs2_of_linear_jet_zero {p₀ : Pt2}
    {Op : (Pt2 → ℝ) → ℝ}
    (hadd : ∀ {f g : Pt2 → ℝ}, ContDiff ℝ smoothOrder f → ContDiff ℝ smoothOrder g →
      Op (fun q => f q + g q) = Op f + Op g)
    (hsmul : ∀ (a : ℝ) {f : Pt2 → ℝ}, ContDiff ℝ smoothOrder f →
      Op (fun q => a * f q) = a * Op f)
    (hzero : ∀ {f : Pt2 → ℝ}, ContDiff ℝ smoothOrder f →
      (∀ l : Fin 6, iterPDeriv (dirs2 l) f p₀ = 0) → Op f = 0)
    {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    Op f = ∑ l : Fin 6, Op (taylorMon2 l p₀) * iterPDeriv (dirs2 l) f p₀ := by
  let S_fn : Pt2 → ℝ := fun q => ∑ l : Fin 6, iterPDeriv (dirs2 l) f p₀ * taylorMon2 l p₀ q
  let R_fn : Pt2 → ℝ := fun q => f q - S_fn q
  have hS_cd : ContDiff ℝ smoothOrder S_fn :=
    ContDiff.sum fun l _ => contDiff_const.mul (contDiff_taylorMon2 l p₀)
  have hR_cd : ContDiff ℝ smoothOrder R_fn := hf.sub hS_cd
  have hf_eq : f = fun q => R_fn q + S_fn q := by ext q; dsimp [R_fn]; ring
  have hOp_R : Op R_fn = 0 := hzero hR_cd (taylorRem2_dirs2_zero hf p₀)
  have hOp_sum : ∀ (U : Finset (Fin 6)),
      Op (fun q => ∑ l ∈ U, iterPDeriv (dirs2 l) f p₀ * taylorMon2 l p₀ q) =
        ∑ l ∈ U, Op (taylorMon2 l p₀) * iterPDeriv (dirs2 l) f p₀ := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      have h0 : (fun _ : Pt2 => ∑ _l ∈ (∅ : Finset (Fin 6)), (0 : ℝ)) =
          fun q => (0 : ℝ) * taylorMon2 0 p₀ q := by ext q; simp
      change Op (fun _ => 0) = 0
      have hz := hsmul 0 (contDiff_taylorMon2 0 p₀)
      simpa using hz
    | @insert a U ha ih =>
      have hrew : (fun q => ∑ l ∈ insert a U, iterPDeriv (dirs2 l) f p₀ * taylorMon2 l p₀ q) =
          fun q => (iterPDeriv (dirs2 a) f p₀ * taylorMon2 a p₀ q) +
            ∑ l ∈ U, iterPDeriv (dirs2 l) f p₀ * taylorMon2 l p₀ q := by
        ext q; exact Finset.sum_insert ha
      rw [hrew, hadd (contDiff_const.mul (contDiff_taylorMon2 a p₀))
          (ContDiff.sum fun l _ => contDiff_const.mul (contDiff_taylorMon2 l p₀)),
        hsmul _ (contDiff_taylorMon2 a p₀), ih, Finset.sum_insert ha]
      ring
  conv_lhs => rw [hf_eq]
  rw [hadd hR_cd hS_cd, hOp_R, zero_add]
  exact hOp_sum Finset.univ

lemma taylor_expand_dirs3_of_linear_jet_zero {p₀ : Pt2}
    {Op : (Pt2 → ℝ) → ℝ}
    (hadd : ∀ {f g : Pt2 → ℝ}, ContDiff ℝ smoothOrder f → ContDiff ℝ smoothOrder g →
      Op (fun q => f q + g q) = Op f + Op g)
    (hsmul : ∀ (a : ℝ) {f : Pt2 → ℝ}, ContDiff ℝ smoothOrder f →
      Op (fun q => a * f q) = a * Op f)
    (hzero : ∀ {f : Pt2 → ℝ}, ContDiff ℝ smoothOrder f →
      (∀ l : Fin 10, iterPDeriv (dirs3 l) f p₀ = 0) → Op f = 0)
    {f : Pt2 → ℝ} (hf : ContDiff ℝ smoothOrder f) :
    Op f = ∑ l : Fin 10, Op (taylorMon3 l p₀) * iterPDeriv (dirs3 l) f p₀ := by
  let S_fn : Pt2 → ℝ := fun q => ∑ l : Fin 10, iterPDeriv (dirs3 l) f p₀ * taylorMon3 l p₀ q
  let R_fn : Pt2 → ℝ := fun q => f q - S_fn q
  have hS_cd : ContDiff ℝ smoothOrder S_fn :=
    ContDiff.sum fun l _ => contDiff_const.mul (contDiff_taylorMon3 l p₀)
  have hR_cd : ContDiff ℝ smoothOrder R_fn := hf.sub hS_cd
  have hf_eq : f = fun q => R_fn q + S_fn q := by ext q; dsimp [R_fn]; ring
  have hOp_R : Op R_fn = 0 := hzero hR_cd (taylorRem3_dirs3_zero hf p₀)
  have hOp_sum : ∀ (U : Finset (Fin 10)),
      Op (fun q => ∑ l ∈ U, iterPDeriv (dirs3 l) f p₀ * taylorMon3 l p₀ q) =
        ∑ l ∈ U, Op (taylorMon3 l p₀) * iterPDeriv (dirs3 l) f p₀ := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      change Op (fun _ => 0) = 0
      simpa using hsmul 0 (contDiff_taylorMon3 0 p₀)
    | @insert a U ha ih =>
      have hrew : (fun q => ∑ l ∈ insert a U, iterPDeriv (dirs3 l) f p₀ * taylorMon3 l p₀ q) =
          fun q => (iterPDeriv (dirs3 a) f p₀ * taylorMon3 a p₀ q) +
            ∑ l ∈ U, iterPDeriv (dirs3 l) f p₀ * taylorMon3 l p₀ q := by
        ext q; exact Finset.sum_insert ha
      rw [hrew, hadd (contDiff_const.mul (contDiff_taylorMon3 a p₀))
          (ContDiff.sum fun l _ => contDiff_const.mul (contDiff_taylorMon3 l p₀)),
        hsmul _ (contDiff_taylorMon3 a p₀), ih, Finset.sum_insert ha]
      ring
  conv_lhs => rw [hf_eq]
  rw [hadd hR_cd hS_cd, hOp_R, zero_add]
  exact hOp_sum Finset.univ
/-- Local congruence on `stereoDisk2 4` and `ℝ`-linearity of `kerrBSubKOnlyPointwise` and
`kerrBSubW1Pointwise` on `ContDiffOn ℝ smoothOrder _ (stereoDisk2 4)` inputs. -/
lemma kerrBSub_congr_and_linear_on_disk4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4) (i : Fin 3) :
    (∀ {K0 K1 K2 K0' K1' K2' : Pt2 → ℝ},
      (∀ q ∈ stereoDisk2 4, K0 q = K0' q) →
      (∀ q ∈ stereoDisk2 4, K1 q = K1' q) →
      (∀ q ∈ stereoDisk2 4, K2 q = K2' q) →
      kerrBSubKOnlyPointwise b hb c K0 K1 K2 i p₀ =
        kerrBSubKOnlyPointwise b hb c K0' K1' K2' i p₀) ∧
    (∀ {W1 W1' : Pt2 → ℝ},
      (∀ q ∈ stereoDisk2 4, W1 q = W1' q) →
      kerrBSubW1Pointwise b hb c W1 i p₀ = kerrBSubW1Pointwise b hb c W1' i p₀) ∧
    (∀ {K0 K1 K2 L0 L1 L2 : Pt2 → ℝ},
      ContDiffOn ℝ smoothOrder K0 (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K1 (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K2 (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder L0 (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder L1 (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder L2 (stereoDisk2 4) →
      kerrBSubKOnlyPointwise b hb c (fun q => K0 q + L0 q) (fun q => K1 q + L1 q)
          (fun q => K2 q + L2 q) i p₀ =
        kerrBSubKOnlyPointwise b hb c K0 K1 K2 i p₀ +
          kerrBSubKOnlyPointwise b hb c L0 L1 L2 i p₀ ∧
      ∀ a : ℝ,
        kerrBSubKOnlyPointwise b hb c (fun q => a * K0 q) (fun q => a * K1 q)
            (fun q => a * K2 q) i p₀ =
          a * kerrBSubKOnlyPointwise b hb c K0 K1 K2 i p₀) ∧
    (∀ {W1 W2 : Pt2 → ℝ},
      ContDiffOn ℝ smoothOrder W1 (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder W2 (stereoDisk2 4) →
      kerrBSubW1Pointwise b hb c (fun q => W1 q + W2 q) i p₀ =
        kerrBSubW1Pointwise b hb c W1 i p₀ + kerrBSubW1Pointwise b hb c W2 i p₀ ∧
      ∀ a : ℝ,
        kerrBSubW1Pointwise b hb c (fun q => a * W1 q) i p₀ =
          a * kerrBSubW1Pointwise b hb c W1 i p₀) := by
  have hopen := isOpen_cylH4 0 2
  have hproj : ∀ w ∈ cylH4 0 2, projH4 w ∈ cylH4 0 2 := fun _ hw => projH4_mem_cylH4.mpr hw
  have hz₀_cyl := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  have hdisk_of_cyl : ∀ z ∈ cylH4 0 2, (z 2, z 3) ∈ stereoDisk2 4 :=
    fun z hz => by simpa [stereoDisk2, normSq2] using hz.2
  have lift_on : ∀ {F : Pt2 → ℝ}, ContDiffOn ℝ smoothOrder F (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F q.2) (Set.univ ×ˢ stereoDisk2 4) :=
    fun hF => hF.comp contDiff_snd.contDiffOn fun _ hq => hq.2
  refine ⟨fun {K0 K1 K2 K0' K1' K2'} h0 h1 h2 => ?_, fun {W1 W1'} hw => ?_,
          fun {K0 K1 K2 L0 L1 L2} hK0 hK1 hK2 hL0 hL1 hL2 => ?_, fun {W1 W2} hW1 hW2 => ?_⟩
  · have heq : JetDataEqOn4 (cylH4 0 2)
        (pSubKOnlyJet3 b K0 K1 K2) (pSubKOnlyJet3 b K0' K1' K2') := fun z hz => by
      have hq := hdisk_of_cyl z hz
      dsimp only [pSubKOnlyJet3, zeroJetData4]
      rw [h0 _ hq, h1 _ hq, h2 _ hq]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hc4 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c heq).2.2.2.2.1
    exact (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c hc4).2.2.2.2.2 (slicePt4 p₀) hz₀_cyl i
  · have heq : JetDataEqOn4 (cylH4 0 2)
        (pSubW1OnlyJet3 b W1) (pSubW1OnlyJet3 b W1') := fun z hz => by
      have hq := hdisk_of_cyl z hz
      dsimp only [pSubW1OnlyJet3, zeroJetData4]
      rw [hw _ hq]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    have hc4 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c heq).2.2.2.2.1
    exact (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c hc4).2.2.2.2.2 (slicePt4 p₀) hz₀_cyl i
  · have hJK : JetSmoothOn4 (pSubKOnlyJet3 b K0 K1 K2) :=
      jetFamilySmoothOn4_pSubKOnly_on b (lift_on hK0) (lift_on hK1) (lift_on hK2)
    have hJL : JetSmoothOn4 (pSubKOnlyJet3 b L0 L1 L2) :=
      jetFamilySmoothOn4_pSubKOnly_on b (lift_on hL0) (lift_on hL1) (lift_on hL2)
    have hlin3 := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJK hJL
    have hlin4 := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c
      (jetSmoothOn4_linStage4Step b hb c hJK) (jetSmoothOn4_linStage4Step b hb c hJL)
    constructor
    · have heq_add : JetDataEqOn4 (cylH4 0 2)
          (pSubKOnlyJet3 b (fun q => K0 q + L0 q) (fun q => K1 q + L1 q) (fun q => K2 q + L2 q))
          (addJetData4 (pSubKOnlyJet3 b K0 K1 K2) (pSubKOnlyJet3 b L0 L1 L2)) := fun z _ => by
        dsimp only [pSubKOnlyJet3, addJetData4, zeroJetData4]
        exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
          by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      have hc1 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c
        ((linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c heq_add).2.2.2.2.1)).2.2.2.2.2
        (slicePt4 p₀) hz₀_cyl i
      have hc2 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c
        hlin3.2.2.2.2.2.2.2.2.1).2.2.2.2.2 (slicePt4 p₀) hz₀_cyl i
      unfold kerrBSubKOnlyPointwise
      rw [hc1, hc2, hlin4.2.2.2.2.2.2.2.2.2.2.1 (slicePt4 p₀) hz₀_cyl i]
    · intro a
      have heq_sm : JetDataEqOn4 (cylH4 0 2)
          (pSubKOnlyJet3 b (fun q => a * K0 q) (fun q => a * K1 q) (fun q => a * K2 q))
          (smulJetData4 a (pSubKOnlyJet3 b K0 K1 K2)) := fun z _ => by
        dsimp only [pSubKOnlyJet3, smulJetData4, zeroJetData4]
        exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
          by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      have hc1 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c
        ((linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c heq_sm).2.2.2.2.1)).2.2.2.2.2
        (slicePt4 p₀) hz₀_cyl i
      have hc2 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c
        (hlin3.2.2.2.2.2.2.2.2.2.1 a)).2.2.2.2.2 (slicePt4 p₀) hz₀_cyl i
      unfold kerrBSubKOnlyPointwise
      rw [hc1, hc2, hlin4.2.2.2.2.2.2.2.2.2.2.2 a (slicePt4 p₀) hz₀_cyl i]
  · have hJW1 : JetSmoothOn4 (pSubW1OnlyJet3 b W1) :=
      jetFamilySmoothOn4_pSubW1Only_on b (lift_on hW1)
    have hJW2 : JetSmoothOn4 (pSubW1OnlyJet3 b W2) :=
      jetFamilySmoothOn4_pSubW1Only_on b (lift_on hW2)
    have hlin3 := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c hJW1 hJW2
    have hlin4 := linStages_linear_on_cylH4 (-unitKerrKappa b) b hb c
      (jetSmoothOn4_linStage4Step b hb c hJW1) (jetSmoothOn4_linStage4Step b hb c hJW2)
    constructor
    · have heq_add : JetDataEqOn4 (cylH4 0 2)
          (pSubW1OnlyJet3 b (fun q => W1 q + W2 q))
          (addJetData4 (pSubW1OnlyJet3 b W1) (pSubW1OnlyJet3 b W2)) := fun z _ => by
        dsimp only [pSubW1OnlyJet3, addJetData4, zeroJetData4]
        exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
          by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      have hc1 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c
        ((linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c heq_add).2.2.2.2.1)).2.2.2.2.2
        (slicePt4 p₀) hz₀_cyl i
      have hc2 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c
        hlin3.2.2.2.2.2.2.2.2.1).2.2.2.2.2 (slicePt4 p₀) hz₀_cyl i
      unfold kerrBSubW1Pointwise
      rw [hc1, hc2, hlin4.2.2.2.2.2.2.2.2.2.2.1 (slicePt4 p₀) hz₀_cyl i]
    · intro a
      have heq_sm : JetDataEqOn4 (cylH4 0 2)
          (pSubW1OnlyJet3 b (fun q => a * W1 q))
          (smulJetData4 a (pSubW1OnlyJet3 b W1)) := fun z _ => by
        dsimp only [pSubW1OnlyJet3, smulJetData4, zeroJetData4]
        exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
          by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      have hc1 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c
        ((linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c heq_sm).2.2.2.2.1)).2.2.2.2.2
        (slicePt4 p₀) hz₀_cyl i
      have hc2 := (linStages_congr_on hopen hproj (-unitKerrKappa b) b hb c
        (hlin3.2.2.2.2.2.2.2.2.2.1 a)).2.2.2.2.2 (slicePt4 p₀) hz₀_cyl i
      unfold kerrBSubW1Pointwise
      rw [hc1, hc2, hlin4.2.2.2.2.2.2.2.2.2.2.2 a (slicePt4 p₀) hz₀_cyl i]
/-- Pointwise `ℝ`-linearity on `stereoDisk2 4` of all remaining planar operators
(`kerrF2Sym2Pointwise`, `kerrF2OmegaPointwise`, `kerrKFullPointwise`, `kerrW1RawPointwise`,
`kerrF5Pointwise`, and `kerrRSub3Pointwise`) for `ContDiff ℝ smoothOrder` inputs. -/
lemma kerrPlanarOps_linear_on_disk4 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4) :
    (∀ {H0 H1 H2 L0 L1 L2 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder H0 → ContDiff ℝ smoothOrder H1 → ContDiff ℝ smoothOrder H2 →
      ContDiff ℝ smoothOrder L0 → ContDiff ℝ smoothOrder L1 → ContDiff ℝ smoothOrder L2 →
      (∀ i : Fin 3,
        kerrF2Sym2Pointwise b hb c (fun q => H0 q + L0 q) (fun q => H1 q + L1 q)
            (fun q => H2 q + L2 q) i p₀ =
          kerrF2Sym2Pointwise b hb c H0 H1 H2 i p₀ +
            kerrF2Sym2Pointwise b hb c L0 L1 L2 i p₀) ∧
      (∀ (a : ℝ) (i : Fin 3),
        kerrF2Sym2Pointwise b hb c (fun q => a * H0 q) (fun q => a * H1 q)
            (fun q => a * H2 q) i p₀ =
          a * kerrF2Sym2Pointwise b hb c H0 H1 H2 i p₀) ∧
      (∀ i : Fin 3,
        kerrKFullPointwise b hb c (fun q => H0 q + L0 q) (fun q => H1 q + L1 q)
            (fun q => H2 q + L2 q) i p₀ =
          kerrKFullPointwise b hb c H0 H1 H2 i p₀ +
            kerrKFullPointwise b hb c L0 L1 L2 i p₀) ∧
      (∀ (a : ℝ) (i : Fin 3),
        kerrKFullPointwise b hb c (fun q => a * H0 q) (fun q => a * H1 q)
            (fun q => a * H2 q) i p₀ =
          a * kerrKFullPointwise b hb c H0 H1 H2 i p₀) ∧
      (kerrW1RawPointwise b hb c (fun q => H0 q + L0 q) (fun q => H1 q + L1 q)
          (fun q => H2 q + L2 q) p₀ =
        kerrW1RawPointwise b hb c H0 H1 H2 p₀ +
          kerrW1RawPointwise b hb c L0 L1 L2 p₀) ∧
      (∀ a : ℝ,
        kerrW1RawPointwise b hb c (fun q => a * H0 q) (fun q => a * H1 q)
            (fun q => a * H2 q) p₀ =
          a * kerrW1RawPointwise b hb c H0 H1 H2 p₀) ∧
      (∀ i : Fin 3,
        kerrF5Pointwise b hb c (fun q => H0 q + L0 q) (fun q => H1 q + L1 q)
            (fun q => H2 q + L2 q) i p₀ =
          kerrF5Pointwise b hb c H0 H1 H2 i p₀ +
            kerrF5Pointwise b hb c L0 L1 L2 i p₀) ∧
      (∀ (a : ℝ) (i : Fin 3),
        kerrF5Pointwise b hb c (fun q => a * H0 q) (fun q => a * H1 q)
            (fun q => a * H2 q) i p₀ =
          a * kerrF5Pointwise b hb c H0 H1 H2 i p₀) ∧
      (∀ i : Fin 3,
        kerrRSub3Pointwise b hb c (fun q => H0 q + L0 q) (fun q => H1 q + L1 q)
            (fun q => H2 q + L2 q) i p₀ =
          kerrRSub3Pointwise b hb c H0 H1 H2 i p₀ +
            kerrRSub3Pointwise b hb c L0 L1 L2 i p₀) ∧
      (∀ (a : ℝ) (i : Fin 3),
        kerrRSub3Pointwise b hb c (fun q => a * H0 q) (fun q => a * H1 q)
            (fun q => a * H2 q) i p₀ =
          a * kerrRSub3Pointwise b hb c H0 H1 H2 i p₀)) ∧
    (∀ {om₁ om₂ : Pt2 → ℝ},
      ContDiff ℝ smoothOrder om₁ → ContDiff ℝ smoothOrder om₂ →
      (∀ i : Fin 3,
        kerrF2OmegaPointwise b hb c (fun q => om₁ q + om₂ q) i p₀ =
          kerrF2OmegaPointwise b hb c om₁ i p₀ + kerrF2OmegaPointwise b hb c om₂ i p₀) ∧
      (∀ (a : ℝ) (i : Fin 3),
        kerrF2OmegaPointwise b hb c (fun q => a * om₁ q) i p₀ =
          a * kerrF2OmegaPointwise b hb c om₁ i p₀)) := by
  have hopen := isOpen_cylH4 0 2
  have hproj : ∀ w ∈ cylH4 0 2, projH4 w ∈ cylH4 0 2 := fun _ hw => projH4_mem_cylH4.mpr hw
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  -- Helper propagating `JetDataEqOn4 (cylH4 0 2)` through Stages 1–5:
  have hcascade_add : ∀ (μ_div : ℝ) {J_sum J_H J_L : DoubleNullJetData4},
      JetSmoothOn4 J_H → JetSmoothOn4 J_L →
      JetDataEqOn4 (cylH4 0 2) J_sum (addJetData4 J_H J_L) →
      (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
        linStage2RHS b hb c (linStage1Step μ_div b hb c J_sum) z i =
          linStage2RHS b hb c (linStage1Step μ_div b hb c J_H) z i +
          linStage2RHS b hb c (linStage1Step μ_div b hb c J_L) z i) ∧
      (∀ z ∈ cylH4 0 2,
        let J₂s := linStage2Step b hb c (linStage1Step μ_div b hb c J_sum)
        let J₂H := linStage2Step b hb c (linStage1Step μ_div b hb c J_H)
        let J₂L := linStage2Step b hb c (linStage1Step μ_div b hb c J_L)
        (J₂s.k22 z = J₂H.k22 z + J₂L.k22 z ∧
         J₂s.k23 z = J₂H.k23 z + J₂L.k23 z ∧
         J₂s.k33 z = J₂H.k33 z + J₂L.k33 z) ∧
        (linStage3Step b hb c J₂s).w1 z =
          (linStage3Step b hb c J₂H).w1 z + (linStage3Step b hb c J₂L).w1 z ∧
        ∀ i : Fin 3,
          linStage5SymRHS b hb c (linStage4Step b hb c (linStage3Step b hb c J₂s)) z i =
            linStage5SymRHS b hb c (linStage4Step b hb c (linStage3Step b hb c J₂H)) z i +
            linStage5SymRHS b hb c (linStage4Step b hb c (linStage3Step b hb c J₂L)) z i) := by
    intro μ_div J_sum J_H J_L hJH hJL heq0
    have h1H := jetSmoothOn4_linStage1Step μ_div b hb c hJH
    have h1L := jetSmoothOn4_linStage1Step μ_div b hb c hJL
    have h2H := jetSmoothOn4_linStage2Step b hb c h1H
    have h2L := jetSmoothOn4_linStage2Step b hb c h1L
    have h3H := jetSmoothOn4_linStage3Step b hb c h2H
    have h3L := jetSmoothOn4_linStage3Step b hb c h2L
    have h4H := jetSmoothOn4_linStage4Step b hb c h3H
    have h4L := jetSmoothOn4_linStage4Step b hb c h3L
    have hl0 := linStages_linear_on_cylH4 μ_div b hb c hJH hJL
    have hl1 := linStages_linear_on_cylH4 μ_div b hb c h1H h1L
    have hl2 := linStages_linear_on_cylH4 μ_div b hb c h2H h2L
    have hl3 := linStages_linear_on_cylH4 μ_div b hb c h3H h3L
    have hl4 := linStages_linear_on_cylH4 μ_div b hb c h4H h4L
    have hst1 : JetDataEqOn4 (cylH4 0 2)
        (linStage1Step μ_div b hb c J_sum)
        (addJetData4 (linStage1Step μ_div b hb c J_H) (linStage1Step μ_div b hb c J_L)) :=
      fun z hz => by
        have a := (linStages_congr_on hopen hproj μ_div b hb c heq0).1 z hz
        have d := hl0.1 z hz
        exact ⟨a.1.trans d.1, a.2.1.trans d.2.1, a.2.2.1.trans d.2.2.1, a.2.2.2.1.trans d.2.2.2.1,
          a.2.2.2.2.1.trans d.2.2.2.2.1, a.2.2.2.2.2.1.trans d.2.2.2.2.2.1,
          a.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
          a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have htrans_eq : ∀ {A B C : DoubleNullJetData4},
        JetDataEqOn4 (cylH4 0 2) A B → JetDataEqOn4 (cylH4 0 2) B C →
        JetDataEqOn4 (cylH4 0 2) A C := fun hAB hBC z hz => by
      have a := hAB z hz; have d := hBC z hz
      exact ⟨a.1.trans d.1, a.2.1.trans d.2.1, a.2.2.1.trans d.2.2.1, a.2.2.2.1.trans d.2.2.2.1,
        a.2.2.2.2.1.trans d.2.2.2.2.1, a.2.2.2.2.2.1.trans d.2.2.2.2.2.1,
        a.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.1, a.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        a.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans d.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hst2 := htrans_eq
      (linStages_congr_on hopen hproj μ_div b hb c hst1).2.2.1 hl1.2.2.2.2.1
    have hst3 := htrans_eq
      (linStages_congr_on hopen hproj μ_div b hb c hst2).2.2.2.1 hl2.2.2.2.2.2.2.1
    have hst4 := htrans_eq
      (linStages_congr_on hopen hproj μ_div b hb c hst3).2.2.2.2.1 hl3.2.2.2.2.2.2.2.2.1
    refine ⟨fun z hz i =>
      ((linStages_congr_on hopen hproj μ_div b hb c hst1).2.1 z hz i).trans (hl1.2.2.1 z hz i),
      fun z hz => ⟨?_, ?_, fun i =>
        ((linStages_congr_on hopen hproj μ_div b hb c hst4).2.2.2.2.2 z hz i).trans
          (hl4.2.2.2.2.2.2.2.2.2.2.1 z hz i)⟩⟩
    · have e2 := hst2 z hz
      exact ⟨e2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.2.1⟩
    · exact (hst3 z hz).2.2.2.2.2.2.2.2.2.1
  have hcascade_smul : ∀ (μ_div a : ℝ) {J_sm J_H : DoubleNullJetData4},
      JetSmoothOn4 J_H →
      JetDataEqOn4 (cylH4 0 2) J_sm (smulJetData4 a J_H) →
      (∀ z ∈ cylH4 0 2, ∀ i : Fin 3,
        linStage2RHS b hb c (linStage1Step μ_div b hb c J_sm) z i =
          a * linStage2RHS b hb c (linStage1Step μ_div b hb c J_H) z i) ∧
      (∀ z ∈ cylH4 0 2,
        let J₂s := linStage2Step b hb c (linStage1Step μ_div b hb c J_sm)
        let J₂H := linStage2Step b hb c (linStage1Step μ_div b hb c J_H)
        (J₂s.k22 z = a * J₂H.k22 z ∧
         J₂s.k23 z = a * J₂H.k23 z ∧
         J₂s.k33 z = a * J₂H.k33 z) ∧
        (linStage3Step b hb c J₂s).w1 z = a * (linStage3Step b hb c J₂H).w1 z ∧
        ∀ i : Fin 3,
          linStage5SymRHS b hb c (linStage4Step b hb c (linStage3Step b hb c J₂s)) z i =
            a * linStage5SymRHS b hb c (linStage4Step b hb c (linStage3Step b hb c J₂H)) z i) := by
    intro μ_div a J_sm J_H hJH heq0
    have h1H := jetSmoothOn4_linStage1Step μ_div b hb c hJH
    have h2H := jetSmoothOn4_linStage2Step b hb c h1H
    have h3H := jetSmoothOn4_linStage3Step b hb c h2H
    have h4H := jetSmoothOn4_linStage4Step b hb c h3H
    have hl0 := linStages_linear_on_cylH4 μ_div b hb c hJH hJH
    have hl1 := linStages_linear_on_cylH4 μ_div b hb c h1H h1H
    have hl2 := linStages_linear_on_cylH4 μ_div b hb c h2H h2H
    have hl3 := linStages_linear_on_cylH4 μ_div b hb c h3H h3H
    have hl4 := linStages_linear_on_cylH4 μ_div b hb c h4H h4H
    have htrans_eq : ∀ {A B C : DoubleNullJetData4},
        JetDataEqOn4 (cylH4 0 2) A B → JetDataEqOn4 (cylH4 0 2) B C →
        JetDataEqOn4 (cylH4 0 2) A C := fun hAB hBC z hz => by
      have x := hAB z hz; have y := hBC z hz
      exact ⟨x.1.trans y.1, x.2.1.trans y.2.1, x.2.2.1.trans y.2.2.1, x.2.2.2.1.trans y.2.2.2.1,
        x.2.2.2.2.1.trans y.2.2.2.2.1, x.2.2.2.2.2.1.trans y.2.2.2.2.2.1,
        x.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.1, x.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        x.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.trans y.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
    have hst1 := htrans_eq
      (linStages_congr_on hopen hproj μ_div b hb c heq0).1 (hl0.2.1 a)
    have hst2 := htrans_eq
      (linStages_congr_on hopen hproj μ_div b hb c hst1).2.2.1 (hl1.2.2.2.2.2.1 a)
    have hst3 := htrans_eq
      (linStages_congr_on hopen hproj μ_div b hb c hst2).2.2.2.1 (hl2.2.2.2.2.2.2.2.1 a)
    have hst4 := htrans_eq
      (linStages_congr_on hopen hproj μ_div b hb c hst3).2.2.2.2.1 (hl3.2.2.2.2.2.2.2.2.2.1 a)
    refine ⟨fun z hz i =>
      ((linStages_congr_on hopen hproj μ_div b hb c hst1).2.1 z hz i).trans (hl1.2.2.2.1 a z hz i),
      fun z hz => ⟨?_, ?_, fun i =>
        ((linStages_congr_on hopen hproj μ_div b hb c hst4).2.2.2.2.2 z hz i).trans
          (hl4.2.2.2.2.2.2.2.2.2.2.2 a z hz i)⟩⟩
    · have e2 := hst2 z hz
      exact ⟨e2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.1, e2.2.2.2.2.2.2.2.2.1⟩
    · exact (hst3 z hz).2.2.2.2.2.2.2.2.2.1
  refine ⟨fun {H0 H1 H2 L0 L1 L2} hH0 hH1 hH2 hL0 hL1 hL2 => ?_,
          fun {om₁ om₂} hom₁ hom₂ => ?_⟩
  · have hJqH : JetSmoothOn4 (qShearSym2InitJet b H0 H1 H2) :=
      jetFamilySmoothOn4_qShearSym2 b (lift_sm hH0) (lift_sm hH1) (lift_sm hH2)
    have hJqL : JetSmoothOn4 (qShearSym2InitJet b L0 L1 L2) :=
      jetFamilySmoothOn4_qShearSym2 b (lift_sm hL0) (lift_sm hL1) (lift_sm hL2)
    have hJpH : JetSmoothOn4 (pSubInitJet b H0 H1 H2) :=
      jetFamilySmoothOn4_pSub b (lift_sm hH0) (lift_sm hH1) (lift_sm hH2)
    have hJpL : JetSmoothOn4 (pSubInitJet b L0 L1 L2) :=
      jetFamilySmoothOn4_pSub b (lift_sm hL0) (lift_sm hL1) (lift_sm hL2)
    have hca_q := hcascade_add (-unitKerrKappa b) hJqH hJqL
      (J_sum := qShearSym2InitJet b (fun q => H0 q + L0 q) (fun q => H1 q + L1 q) (fun q => H2 q + L2 q))
      fun z _ => by
        dsimp [qShearSym2InitJet, addJetData4, zeroJetData4]
        exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
          by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
    have hca_p_all : ∀ {q₀ : Pt2}, q₀ ∈ stereoDisk2 4 →
        (∀ i : Fin 3,
          kerrKFullPointwise b hb c (fun q => H0 q + L0 q) (fun q => H1 q + L1 q)
              (fun q => H2 q + L2 q) i q₀ =
            kerrKFullPointwise b hb c H0 H1 H2 i q₀ +
              kerrKFullPointwise b hb c L0 L1 L2 i q₀) ∧
        (kerrW1RawPointwise b hb c (fun q => H0 q + L0 q) (fun q => H1 q + L1 q)
            (fun q => H2 q + L2 q) q₀ =
          kerrW1RawPointwise b hb c H0 H1 H2 q₀ +
            kerrW1RawPointwise b hb c L0 L1 L2 q₀) ∧
        (∀ i : Fin 3,
          kerrF5Pointwise b hb c (fun q => H0 q + L0 q) (fun q => H1 q + L1 q)
              (fun q => H2 q + L2 q) i q₀ =
            kerrF5Pointwise b hb c H0 H1 H2 i q₀ +
              kerrF5Pointwise b hb c L0 L1 L2 i q₀) := by
      have hca_p := hcascade_add (-2 * unitKerrKappa b) hJpH hJpL
        (J_sum := pSubInitJet b (fun q => H0 q + L0 q) (fun q => H1 q + L1 q) (fun q => H2 q + L2 q))
        fun z _ => by
          dsimp [pSubInitJet, addJetData4, zeroJetData4]
          exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
            by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      intro q₀ hq₀
      have h2 := hca_p.2 (slicePt4 q₀) (slicePt4_mem_cylH4_of_disk4 hq₀).1
      refine ⟨fun i => by fin_cases i <;> [exact h2.1.1; exact h2.1.2.1; exact h2.1.2.2],
        h2.2.1, h2.2.2⟩
    have hcs_p_all : ∀ (a : ℝ) {q₀ : Pt2}, q₀ ∈ stereoDisk2 4 →
        (∀ i : Fin 3,
          kerrKFullPointwise b hb c (fun q => a * H0 q) (fun q => a * H1 q)
              (fun q => a * H2 q) i q₀ =
            a * kerrKFullPointwise b hb c H0 H1 H2 i q₀) ∧
        (kerrW1RawPointwise b hb c (fun q => a * H0 q) (fun q => a * H1 q)
            (fun q => a * H2 q) q₀ =
          a * kerrW1RawPointwise b hb c H0 H1 H2 q₀) ∧
        (∀ i : Fin 3,
          kerrF5Pointwise b hb c (fun q => a * H0 q) (fun q => a * H1 q)
              (fun q => a * H2 q) i q₀ =
            a * kerrF5Pointwise b hb c H0 H1 H2 i q₀) := by
      intro a
      have hcs_p := hcascade_smul (-2 * unitKerrKappa b) a hJpH
        (J_sm := pSubInitJet b (fun q => a * H0 q) (fun q => a * H1 q) (fun q => a * H2 q))
        fun z _ => by
          dsimp [pSubInitJet, smulJetData4, zeroJetData4]
          exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
            by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
      intro q₀ hq₀
      have h2 := hcs_p.2 (slicePt4 q₀) (slicePt4_mem_cylH4_of_disk4 hq₀).1
      refine ⟨fun i => by fin_cases i <;> [exact h2.1.1; exact h2.1.2.1; exact h2.1.2.2],
        h2.2.1, h2.2.2⟩
    obtain ⟨hops_3, _⟩ := contDiffOn_uncurry_kerrPlanarOps b hb c
    obtain ⟨_, hKH_cd, hWH_cd, _, _⟩ := hops_3 (lift_sm hH0) (lift_sm hH1) (lift_sm hH2)
    obtain ⟨_, hKL_cd, hWL_cd, _, _⟩ := hops_3 (lift_sm hL0) (lift_sm hL1) (lift_sm hL2)
    have hK_cd_H : ∀ j : Fin 3, ContDiffOn ℝ smoothOrder (kerrKFullPointwise b hb c H0 H1 H2 j) (stereoDisk2 4) :=
      fun j => (hKH_cd j).2
    have hK_cd_L : ∀ j : Fin 3, ContDiffOn ℝ smoothOrder (kerrKFullPointwise b hb c L0 L1 L2 j) (stereoDisk2 4) :=
      fun j => (hKL_cd j).2
    refine ⟨fun i => hca_q.1 (slicePt4 p₀) (slicePt4_mem_cylH4_of_disk4 hp₀).1 i,
      fun a i => (hcascade_smul (-unitKerrKappa b) a hJqH
        (J_sm := qShearSym2InitJet b (fun q => a * H0 q) (fun q => a * H1 q) (fun q => a * H2 q))
        fun z _ => by
          dsimp [qShearSym2InitJet, smulJetData4, zeroJetData4]
          exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
            by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩).1
        (slicePt4 p₀) (slicePt4_mem_cylH4_of_disk4 hp₀).1 i,
      (hca_p_all hp₀).1, fun a => (hcs_p_all a hp₀).1,
      (hca_p_all hp₀).2.1, fun a => (hcs_p_all a hp₀).2.1,
      (hca_p_all hp₀).2.2, fun a => (hcs_p_all a hp₀).2.2,
      fun i => ?_, fun a i => ?_⟩
    · obtain ⟨hcK, hcW, hlK, hlW⟩ := kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i
      unfold kerrRSub3Pointwise
      rw [(hca_p_all hp₀).2.2 i,
          hcK (fun q hq => (hca_p_all hq).1 0) (fun q hq => (hca_p_all hq).1 1)
            (fun q hq => (hca_p_all hq).1 2),
          (hlK (hK_cd_H 0) (hK_cd_H 1) (hK_cd_H 2) (hK_cd_L 0) (hK_cd_L 1) (hK_cd_L 2)).1,
          hcW (fun q hq => (hca_p_all hq).2.1),
          (hlW hWH_cd.2 hWL_cd.2).1]
      ring
    · obtain ⟨hcK, hcW, hlK, hlW⟩ := kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i
      unfold kerrRSub3Pointwise
      rw [(hcs_p_all a hp₀).2.2 i,
          hcK (fun q hq => (hcs_p_all a hq).1 0) (fun q hq => (hcs_p_all a hq).1 1)
            (fun q hq => (hcs_p_all a hq).1 2),
          (hlK (hK_cd_H 0) (hK_cd_H 1) (hK_cd_H 2) (hK_cd_H 0) (hK_cd_H 1) (hK_cd_H 2)).2 a,
          hcW (fun q hq => (hcs_p_all a hq).2.1),
          (hlW hWH_cd.2 hWH_cd.2).2 a]
      ring
  · have hJom₁ : JetSmoothOn4 (qShearOmegaInitJet b om₁) :=
      jetFamilySmoothOn4_qShearOmega b (lift_sm hom₁)
    have hJom₂ : JetSmoothOn4 (qShearOmegaInitJet b om₂) :=
      jetFamilySmoothOn4_qShearOmega b (lift_sm hom₂)
    refine ⟨fun i => (hcascade_add (-unitKerrKappa b) hJom₁ hJom₂
      (J_sum := qShearOmegaInitJet b (fun q => om₁ q + om₂ q)) fun z _ => by
        dsimp [qShearOmegaInitJet, addJetData4, zeroJetData4]
        exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
          by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩).1
      (slicePt4 p₀) (slicePt4_mem_cylH4_of_disk4 hp₀).1 i,
      fun a i => (hcascade_smul (-unitKerrKappa b) a hJom₁
        (J_sm := qShearOmegaInitJet b (fun q => a * om₁ q)) fun z _ => by
          dsimp [qShearOmegaInitJet, smulJetData4, zeroJetData4]
          exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
            by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩).1
        (slicePt4 p₀) (slicePt4_mem_cylH4_of_disk4 hp₀).1 i⟩

/-- Smooth planar `(2, 2), (2, 3), (3, 3)` extraction weights for a single Killing-frame slot `(a₁, d₁)`. -/
def slotPlanar22 (c : Bool) (a₁ d₁ : Fin 3) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) * (killVecX c a₁ p * killVecX c d₁ p)

def slotPlanar23 (c : Bool) (a₁ d₁ : Fin 3) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) *
    ((1 / 2 : ℝ) * (killVecX c a₁ p * killVecY c d₁ p + killVecY c a₁ p * killVecX c d₁ p))

def slotPlanar33 (c : Bool) (a₁ d₁ : Fin 3) (p : Pt2) : ℝ :=
  (16 / (1 + normSq2 p) ^ 4) * (killVecY c a₁ p * killVecY c d₁ p)

lemma contDiff_slotPlanar (c : Bool) (a₁ d₁ : Fin 3) :
    ContDiff ℝ smoothOrder (slotPlanar22 c a₁ d₁) ∧
    ContDiff ℝ smoothOrder (slotPlanar23 c a₁ d₁) ∧
    ContDiff ℝ smoothOrder (slotPlanar33 c a₁ d₁) := by
  have hw : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
    contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
      fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
  exact ⟨hw.mul ((contDiff_killVecX c a₁).mul (contDiff_killVecX c d₁)),
    hw.mul (contDiff_const.mul
      (((contDiff_killVecX c a₁).mul (contDiff_killVecY c d₁)).add
       ((contDiff_killVecY c a₁).mul (contDiff_killVecX c d₁)))),
    hw.mul ((contDiff_killVecY c a₁).mul (contDiff_killVecY c d₁))⟩

/-- Single-slot `Sym2KillingL` tensor placing `f` in slot `(a₁, d₁)` and `0` elsewhere. -/
def singleSym2KillingL (a₁ d₁ : Fin 3) (f : SmoothSphereFn) : Sym2KillingL :=
  fun a d => if a = a₁ ∧ d = d₁ then f else 0

lemma planarOfKilling_singleSym2KillingL (c : Bool) (a₁ d₁ : Fin 3) (f : SmoothSphereFn) :
    planar22OfKilling c (fun a d => (singleSym2KillingL a₁ d₁ f a d).chart c) =
      (fun p => slotPlanar22 c a₁ d₁ p * f.chart c p) ∧
    planar23OfKilling c (fun a d => (singleSym2KillingL a₁ d₁ f a d).chart c) =
      (fun p => slotPlanar23 c a₁ d₁ p * f.chart c p) ∧
    planar33OfKilling c (fun a d => (singleSym2KillingL a₁ d₁ f a d).chart c) =
      (fun p => slotPlanar33 c a₁ d₁ p * f.chart c p) := by
  refine ⟨?_, ?_, ?_⟩
  · ext p; unfold planar22OfKilling slotPlanar22 singleSym2KillingL
    fin_cases a₁ <;> fin_cases d₁ <;>
      (simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, SmoothSphereFn.zero_chart]; ring)
  · ext p; unfold planar23OfKilling slotPlanar23 singleSym2KillingL
    fin_cases a₁ <;> fin_cases d₁ <;>
      (simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, SmoothSphereFn.zero_chart]; ring)
  · ext p; unfold planar33OfKilling slotPlanar33 singleSym2KillingL
    fin_cases a₁ <;> fin_cases d₁ <;>
      (simp only [Fin.sum_univ_three, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte, SmoothSphereFn.zero_chart]; ring)

lemma sym2KillingL_eq_sum_single (T : Sym2KillingL) :
    ∀ (c : Bool) (p : Pt2),
      planar22OfKilling c (fun a d => (T a d).chart c) p =
        (∑ a₁ : Fin 3, ∑ d₁ : Fin 3, slotPlanar22 c a₁ d₁ p * (T a₁ d₁).chart c p) ∧
      planar23OfKilling c (fun a d => (T a d).chart c) p =
        (∑ a₁ : Fin 3, ∑ d₁ : Fin 3, slotPlanar23 c a₁ d₁ p * (T a₁ d₁).chart c p) ∧
      planar33OfKilling c (fun a d => (T a d).chart c) p =
        (∑ a₁ : Fin 3, ∑ d₁ : Fin 3, slotPlanar33 c a₁ d₁ p * (T a₁ d₁).chart c p) := by
  intro c p
  unfold planar22OfKilling planar23OfKilling planar33OfKilling
    slotPlanar22 slotPlanar23 slotPlanar33
  simp only [Fin.sum_univ_three]
  exact ⟨by ring, by ring, by ring⟩

end TruthMines.SubextremalKerrHorizonGluing
