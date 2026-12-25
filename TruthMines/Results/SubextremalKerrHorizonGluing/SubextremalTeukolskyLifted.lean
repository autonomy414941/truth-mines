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

private lemma taylor_expand_dirs2_of_linear_jet_zero {p₀ : Pt2}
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

private lemma taylor_expand_dirs3_of_linear_jet_zero {p₀ : Pt2}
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


/-! #### 2. `stereoTransition4` & `halfTurnPolar4` Covariance of Linearized Stages 1–5 -/

lemma linRicci4_symm_on {U : Set Vec4} (hU : IsOpen U)
    {g₀ g₁ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ 4 (fun z => g₀ z a d) U)
    (hg₁ : ∀ a d : Fin 4, ContDiffOn ℝ 4 (fun z => g₁ z a d) U)
    (hsy₀ : ∀ z ∈ U, (g₀ z).IsSymm)
    (hsy₁ : ∀ z ∈ U, (g₁ z).IsSymm)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0) :
    (∀ w ∈ U, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₁ w ν μ) ∧
    (∀ w ∈ U, ∀ α μ ν : Fin 4,
      pderiv4 α (fun z => linRicci4 g₀ g₁ z μ ν) w =
        pderiv4 α (fun z => linRicci4 g₀ g₁ z ν μ) w) := by
  have hpt : ∀ w ∈ U, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₁ w ν μ := by
    intro w hw μ ν
    let gt : ℝ → Sym2Field4 := fun t z => g₀ z + t • g₁ z
    have hgt_cont : ContinuousOn (fun q : ℝ × Vec4 => (gt q.1 q.2).det) (Set.univ ×ˢ U) := by
      have hfn : (fun q : ℝ × Vec4 => (gt q.1 q.2).det) =
          fun q : ℝ × Vec4 => ∑ σ : Equiv.Perm (Fin 4),
            (Equiv.Perm.sign σ : ℝ) *
              (gt q.1 q.2 (σ 0) 0 * gt q.1 q.2 (σ 1) 1 *
               gt q.1 q.2 (σ 2) 2 * gt q.1 q.2 (σ 3) 3) := by
        ext q; rw [Matrix.det_apply']
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp [Fin.prod_univ_four, Int.cast_smul_eq_zsmul, zsmul_eq_mul]
      rw [hfn]
      have he : ∀ i j : Fin 4, ContinuousOn (fun q : ℝ × Vec4 => gt q.1 q.2 i j) (Set.univ ×ˢ U) :=
        fun i j => ((hg₀ i j).continuousOn.comp continuous_snd.continuousOn fun _ hq => hq.2).add
          (continuous_fst.continuousOn.mul
            ((hg₁ i j).continuousOn.comp continuous_snd.continuousOn fun _ hq => hq.2))
      exact continuousOn_finsetSum Finset.univ fun σ _ =>
        continuousOn_const.mul
          ((((he (σ 0) 0).mul (he (σ 1) 1)).mul (he (σ 2) 2)).mul (he (σ 3) 3))
    have hnhds : ∀ᶠ q : ℝ × Vec4 in 𝓝 ((0 : ℝ), w), q.2 ∈ U ∧ (gt q.1 q.2).det ≠ 0 := by
      have h1 : Set.univ ×ˢ U ∈ 𝓝 ((0 : ℝ), w) :=
        (isOpen_univ.prod hU).mem_nhds ⟨trivial, hw⟩
      have h2 := (hgt_cont.continuousAt h1).preimage_mem_nhds
        (isOpen_ne.mem_nhds (by simpa [gt] using hdet₀ w hw))
      filter_upwards [h1, h2] with q hq1 hq2 using ⟨hq1.2, hq2⟩
    rcases mem_nhds_prod_iff.mp hnhds with ⟨S_t, hSt, V_w, hVw, hsub_prod⟩
    rcases mem_nhds_iff.mp hVw with ⟨V, hV_subV, hV_open, hw_V⟩
    have hev_t : (fun t : ℝ => ricci4 (gt t) w μ ν) =ᶠ[𝓝 (0 : ℝ)]
        (fun t : ℝ => ricci4 (gt t) w ν μ) := by
      filter_upwards [hSt] with t ht
      have hV_sub : V ⊆ {z : Vec4 | z ∈ U ∧ (gt t z).det ≠ 0} := fun z hz =>
        hsub_prod (show (t, z) ∈ S_t ×ˢ V_w from ⟨ht, hV_subV hz⟩)
      exact ricci4_symm_on hV_open
        (fun p q => (((hg₀ p q).of_le (by norm_num)).mono fun _ hz => (hV_sub hz).1).add
          (contDiffOn_const.mul (((hg₁ p q).of_le (by norm_num)).mono fun _ hz => (hV_sub hz).1)))
        (fun z hz => by
          ext i j
          change g₀ z j i + t * g₁ z j i = g₀ z i j + t * g₁ z i j
          rw [(hsy₀ z (hV_sub hz).1).apply i j, (hsy₁ z (hV_sub hz).1).apply i j])
        (fun z hz => (hV_sub hz).2) hw_V μ ν
    have hd1 := (hasDerivAt_ricci4_and_pderiv4 hU hg₀ hg₁ hdet₀ hw μ ν).1
    have hd2 := (hasDerivAt_ricci4_and_pderiv4 hU hg₀ hg₁ hdet₀ hw ν μ).1
    exact (hd1.congr_of_eventuallyEq hev_t.symm).unique hd2
  refine ⟨hpt, fun w hw α μ ν => ?_⟩
  have hev : (fun z => linRicci4 g₀ g₁ z μ ν) =ᶠ[𝓝 w] (fun z => linRicci4 g₀ g₁ z ν μ) := by
    filter_upwards [hU.mem_nhds hw] with z hz using hpt z hz μ ν
  unfold pderiv4
  rw [hev.fderiv_eq]

/-- Pure 2D algebraic covariance of `Δ₀`, Stage-1 drift trace, Stage-1/4 vector inversion, and
Stage-2/5 `linStage2MatEntry` contraction under any invertible `2 × 2` symmetric Jacobian matrix
`M = [[m22, m23], [m23, m33]]` with inverse `N = [[n22, n23], [n23, n33]]`. -/
private lemma linStages_alg_pull2D
    {m22 m23 m33 n22 n23 n33 : ℝ}
    (hmn1 : m22 * n22 + m23 * n23 = 1)
    (hmn2 : m22 * n23 + m23 * n33 = 0)
    (hmn3 : m23 * n22 + m33 * n23 = 0)
    (hmn4 : m23 * n23 + m33 * n33 = 1)
    {g0 g1 g2 : ℝ} (hΔ : g0 * g2 - g1 ^ 2 ≠ 0) :
    let ps0 := fun t0 t1 t2 : ℝ => m22 ^ 2 * t0 + 2 * m22 * m23 * t1 + m23 ^ 2 * t2
    let ps1 := fun t0 t1 t2 : ℝ => m22 * m23 * t0 + (m22 * m33 + m23 ^ 2) * t1 + m23 * m33 * t2
    let ps2 := fun t0 t1 t2 : ℝ => m23 ^ 2 * t0 + 2 * m23 * m33 * t1 + m33 ^ 2 * t2
    let pv2 := fun v2 v3 : ℝ => n22 * v2 + n23 * v3
    let pv3 := fun v2 v3 : ℝ => n23 * v2 + n33 * v3
    let gN0 := ps0 g0 g1 g2
    let gN1 := ps1 g0 g1 g2
    let gN2 := ps2 g0 g1 g2
    let Δ := g0 * g2 - g1 ^ 2
    let ΔN := gN0 * gN2 - gN1 ^ 2
    (∀ dg0 dg1 dg2 : ℝ,
      (gN2 * ps0 dg0 dg1 dg2 + gN0 * ps2 dg0 dg1 dg2 - 2 * gN1 * ps1 dg0 dg1 dg2) / (2 * ΔN) =
        (g2 * dg0 + g0 * dg2 - 2 * g1 * dg1) / (2 * Δ)) ∧
    (∀ δg0 δg1 δg2 b2 b3 : ℝ,
      ps0 δg0 δg1 δg2 * pv2 b2 b3 + ps1 δg0 δg1 δg2 * pv3 b2 b3 =
        m22 * (δg0 * b2 + δg1 * b3) + m23 * (δg1 * b2 + δg2 * b3) ∧
      ps1 δg0 δg1 δg2 * pv2 b2 b3 + ps2 δg0 δg1 δg2 * pv3 b2 b3 =
        m23 * (δg0 * b2 + δg1 * b3) + m33 * (δg1 * b2 + δg2 * b3)) ∧
    (∀ q2 q3 : ℝ,
      -(gN2 * (m22 * q2 + m23 * q3) - gN1 * (m23 * q2 + m33 * q3)) / ΔN =
        pv2 (-(g2 * q2 - g1 * q3) / Δ) (-(-g1 * q2 + g0 * q3) / Δ) ∧
      -(-gN1 * (m22 * q2 + m23 * q3) + gN0 * (m23 * q2 + m33 * q3)) / ΔN =
        pv3 (-(g2 * q2 - g1 * q3) / Δ) (-(-g1 * q2 + g0 * q3) / Δ)) ∧
    (∀ dg0 dg1 dg2 k0 k1 k2 : ℝ,
      let dgN0 := ps0 dg0 dg1 dg2
      let dgN1 := ps1 dg0 dg1 dg2
      let dgN2 := ps2 dg0 dg1 dg2
      let kN : Fin 3 → ℝ := ![ps0 k0 k1 k2, ps1 k0 k1 k2, ps2 k0 k1 k2]
      let kS : Fin 3 → ℝ := ![k0, k1, k2]
      let rS := fun i : Fin 3 => ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 i j * kS j
      (∑ j : Fin 3, linStage2MatEntry gN0 gN1 gN2 dgN0 dgN1 dgN2 0 j * kN j) =
        ps0 (rS 0) (rS 1) (rS 2) ∧
      (∑ j : Fin 3, linStage2MatEntry gN0 gN1 gN2 dgN0 dgN1 dgN2 1 j * kN j) =
        ps1 (rS 0) (rS 1) (rS 2) ∧
      (∑ j : Fin 3, linStage2MatEntry gN0 gN1 gN2 dgN0 dgN1 dgN2 2 j * kN j) =
        ps2 (rS 0) (rS 1) (rS 2)) := by
  intro ps0 ps1 ps2 pv2 pv3 gN0 gN1 gN2 Δ ΔN
  let detM := m22 * m33 - m23 ^ 2
  have hdet_prod : detM * (n22 * n33 - n23 ^ 2) = 1 := by
    dsimp [detM]
    calc (m22 * m33 - m23 ^ 2) * (n22 * n33 - n23 ^ 2)
        = (m22 * n22 + m23 * n23) * (m23 * n23 + m33 * n33) -
          (m22 * n23 + m23 * n33) * (m23 * n22 + m33 * n23) := by ring
      _ = 1 := by rw [hmn1, hmn2, hmn3, hmn4]; ring
  have hdetM_ne : detM ≠ 0 := left_ne_zero_of_mul_eq_one hdet_prod
  have hm33_eq : m33 = detM * n22 := by
    dsimp [detM]; linear_combination -m33 * hmn1 + m23 * hmn3
  have hm23_eq : m23 = -detM * n23 := by
    dsimp [detM]; linear_combination m33 * hmn2 - m23 * hmn4
  have hm22_eq : m22 = detM * n33 := by
    dsimp [detM]; linear_combination -m22 * hmn4 + m23 * hmn2
  have hΔN_eq : ΔN = detM ^ 2 * Δ := by
    dsimp [ΔN, Δ, gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring
  have hΔN_ne : ΔN ≠ 0 := by rw [hΔN_eq]; exact mul_ne_zero (pow_ne_zero 2 hdetM_ne) hΔ
  refine ⟨fun dg0 dg1 dg2 => ?_, fun δg0 δg1 δg2 b2 b3 => ?_,
          fun q2 q3 => ?_, fun dg0 dg1 dg2 k0 k1 k2 => ?_⟩
  · have hnum : gN2 * ps0 dg0 dg1 dg2 + gN0 * ps2 dg0 dg1 dg2 - 2 * gN1 * ps1 dg0 dg1 dg2 =
        detM ^ 2 * (g2 * dg0 + g0 * dg2 - 2 * g1 * dg1) := by
      dsimp [gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring
    rw [hnum, hΔN_eq]; field_simp [hdetM_ne, hΔ]
  · dsimp [ps0, ps1, ps2, pv2, pv3]
    constructor
    · linear_combination
        (m22 * δg0 + m23 * δg1) * b2 * hmn1 + (m22 * δg0 + m23 * δg1) * b3 * hmn2 +
        (m22 * δg1 + m23 * δg2) * b2 * hmn3 + (m22 * δg1 + m23 * δg2) * b3 * hmn4
    · linear_combination
        (m23 * δg0 + m33 * δg1) * b2 * hmn1 + (m23 * δg0 + m33 * δg1) * b3 * hmn2 +
        (m23 * δg1 + m33 * δg2) * b2 * hmn3 + (m23 * δg1 + m33 * δg2) * b3 * hmn4
  · constructor
    · have hnum : gN2 * (m22 * q2 + m23 * q3) - gN1 * (m23 * q2 + m33 * q3) =
          detM * (m33 * (g2 * q2 - g1 * q3) - m23 * (-g1 * q2 + g0 * q3)) := by
        dsimp [gN1, gN2, ps1, ps2, detM]; ring
      rw [hnum, hm33_eq, hm23_eq, hΔN_eq]
      dsimp [pv2]; field_simp [hdetM_ne, hΔ]; ring
    · have hnum : -gN1 * (m22 * q2 + m23 * q3) + gN0 * (m23 * q2 + m33 * q3) =
          detM * (-m23 * (g2 * q2 - g1 * q3) + m22 * (-g1 * q2 + g0 * q3)) := by
        dsimp [gN0, gN1, ps0, ps1, detM]; ring
      rw [hnum, hm23_eq, hm22_eq, hΔN_eq]
      dsimp [pv3]; field_simp [hdetM_ne, hΔ]; ring
  · dsimp only
    have hsum_eq : ∀ (a0 a1 a2 d0 d1 d2 c0 c1 c2 : ℝ), a0 * a2 - a1 ^ 2 ≠ 0 →
        ((4 * (a0 * a2 - a1 ^ 2)) *
          (∑ j : Fin 3, linStage2MatEntry a0 a1 a2 d0 d1 d2 0 j * (![c0, c1, c2] : Fin 3 → ℝ) j) =
          -(a0 * d2 + 2 * a1 * d1 - 2 * a2 * d0) * c0 - (-4 * a0 * d1 + 2 * a1 * d0) * c1 - (a0 * d0) * c2) ∧
        ((4 * (a0 * a2 - a1 ^ 2)) *
          (∑ j : Fin 3, linStage2MatEntry a0 a1 a2 d0 d1 d2 1 j * (![c0, c1, c2] : Fin 3 → ℝ) j) =
          -(2 * a1 * d2 - a2 * d1) * c0 - (-a0 * d2 - a2 * d0) * c1 - (-a0 * d1 + 2 * a1 * d0) * c2) ∧
        ((4 * (a0 * a2 - a1 ^ 2)) *
          (∑ j : Fin 3, linStage2MatEntry a0 a1 a2 d0 d1 d2 2 j * (![c0, c1, c2] : Fin 3 → ℝ) j) =
          -(a2 * d2) * c0 - (2 * a1 * d2 - 4 * a2 * d1) * c1 - (-2 * a0 * d2 + 2 * a1 * d1 + a2 * d0) * c2) := by
      intro a0 a1 a2 d0 d1 d2 c0 c1 c2 ha
      refine ⟨?_, ?_, ?_⟩ <;>
        (simp only [Fin.sum_univ_three, linStage2MatEntry, Fin.zero_eta, Fin.mk_one,
           Fin.reduceFinMk, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.isValue,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
         field_simp [ha]; ring)
    have h4ΔN_ne : 4 * ΔN ≠ 0 := mul_ne_zero (by norm_num) hΔN_ne
    obtain ⟨eN0, eN1, eN2⟩ := hsum_eq gN0 gN1 gN2 (ps0 dg0 dg1 dg2) (ps1 dg0 dg1 dg2) (ps2 dg0 dg1 dg2)
      (ps0 k0 k1 k2) (ps1 k0 k1 k2) (ps2 k0 k1 k2) hΔN_ne
    obtain ⟨eS0, eS1, eS2⟩ := hsum_eq g0 g1 g2 dg0 dg1 dg2 k0 k1 k2 hΔ
    change (4 * ΔN) * _ = _ at eN0 eN1 eN2
    change (4 * Δ) * _ = _ at eS0 eS1 eS2
    refine ⟨mul_left_cancel₀ h4ΔN_ne ?_, mul_left_cancel₀ h4ΔN_ne ?_, mul_left_cancel₀ h4ΔN_ne ?_⟩
    · rw [eN0, hΔN_eq]
      have hr : (4 * (detM ^ 2 * Δ)) * ps0
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) =
          detM ^ 2 * ps0 ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) := by
        dsimp [ps0]; ring
      rw [hr, eS0, eS1, eS2]
      dsimp [gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring
    · rw [eN1, hΔN_eq]
      have hr : (4 * (detM ^ 2 * Δ)) * ps1
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) =
          detM ^ 2 * ps1 ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) := by
        dsimp [ps1]; ring
      rw [hr, eS0, eS1, eS2]
      dsimp [gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring
    · rw [eN2, hΔN_eq]
      have hr : (4 * (detM ^ 2 * Δ)) * ps2
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
          (∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) =
          detM ^ 2 * ps2 ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 0 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 1 j * (![k0, k1, k2] : Fin 3 → ℝ) j)
            ((4 * Δ) * ∑ j : Fin 3, linStage2MatEntry g0 g1 g2 dg0 dg1 dg2 2 j * (![k0, k1, k2] : Fin 3 → ℝ) j) := by
        dsimp [ps2]; ring
      rw [hr, eS0, eS1, eS2]
      dsimp [gN0, gN1, gN2, ps0, ps1, ps2, detM]; ring

private lemma pderiv4_one_comp_vShift {Φ : Vec4 → Vec4} {U : Set Vec4} (hU : IsOpen U)
    (hΦ_cd : ContDiffOn ℝ 1 Φ U)
    (hshift : ∀ y : Vec4, ∀ s : ℝ, Φ (y + s • basisVec4 1) = Φ y + s • basisVec4 1)
    {f : Vec4 → ℝ} {y : Vec4} (hy : y ∈ U) (hf : DifferentiableAt ℝ f (Φ y)) :
    pderiv4 1 (fun w => f (Φ w)) y = pderiv4 1 f (Φ y) := by
  have hd_Φ : DifferentiableAt ℝ Φ y :=
    (hΦ_cd.contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero
  have hline : HasDerivAt (fun s : ℝ => f (Φ (y + s • basisVec4 1))) (pderiv4 1 f (Φ y)) 0 := by
    simp_rw [hshift]
    have hfd : HasFDerivAt f (fderiv ℝ f (Φ y)) (Φ y + (0 : ℝ) • basisVec4 1) := by
      simpa using hf.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (Φ y) 1 0)
  exact pderiv4_eq_of_hasDerivAt (hf.comp y hd_Φ) hline

private lemma pderiv4_one_stereoPullSym {t22 t23 t33 : Vec4 → ℝ} {y : Vec4}
    (hy : y ∈ annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
    (h22 : DifferentiableAt ℝ t22 (stereoTransition4 y))
    (h23 : DifferentiableAt ℝ t23 (stereoTransition4 y))
    (h33 : DifferentiableAt ℝ t33 (stereoTransition4 y)) :
    pderiv4 1 (stereoPullSym22 t22 t23 t33) y =
      stereoPullSym22 (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y ∧
    pderiv4 1 (stereoPullSym23 t22 t23 t33) y =
      stereoPullSym23 (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y ∧
    pderiv4 1 (stereoPullSym33 t22 t23 t33) y =
      stereoPullSym33 (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have hWa_open : IsOpen Wa := isOpen_annulusCylH4 _ _ _
  have hΦ_cd : ContDiffOn ℝ 1 stereoTransition4 Wa :=
    contDiffOn_stereoTransition4.mono fun z hz => ne_of_gt (by linarith [hz.2])
  have hshift1 : ∀ w : Vec4, ∀ s : ℝ,
      stereoTransition4 (w + s • basisVec4 1) = stereoTransition4 w + s • basisVec4 1 := by
    intro w s; ext m; fin_cases m <;> simp [stereoTransition4, basisVec4_apply]
  have hj_shift : ∀ s : ℝ,
      stereoJac22 (y + s • basisVec4 1) = stereoJac22 y ∧
      stereoJac23 (y + s • basisVec4 1) = stereoJac23 y ∧
      stereoJac33 (y + s • basisVec4 1) = stereoJac33 y := fun s => by
    simp [stereoJac22, stereoJac23, stereoJac33, basisVec4_apply]
  have hd_Φ : DifferentiableAt ℝ stereoTransition4 y :=
    (hΦ_cd.contDiffAt (hWa_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hc2 := contDiffOn_coord4 (n := 1) 2 Wa
  have hc3 := contDiffOn_coord4 (n := 1) 3 Wa
  have hρ_sq := ((hc2.pow 2).add (hc3.pow 2)).pow 2
  have hρ2_ne : ∀ z ∈ Wa, ((z 2) ^ 2 + (z 3) ^ 2) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (ne_of_gt (by linarith [hz.2]))
  have hd_j22 : DifferentiableAt ℝ stereoJac22 y :=
    ((((hc3.pow 2).sub (hc2.pow 2)).div hρ_sq hρ2_ne).contDiffAt (hWa_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hd_j23 : DifferentiableAt ℝ stereoJac23 y :=
    (((((contDiffOn_const (c := (-2 : ℝ))).mul hc2).mul hc3).div hρ_sq hρ2_ne).contDiffAt (hWa_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hd_j33 : DifferentiableAt ℝ stereoJac33 y :=
    ((((hc2.pow 2).sub (hc3.pow 2)).div hρ_sq hρ2_ne).contDiffAt (hWa_open.mem_nhds hy)).differentiableAt one_ne_zero
  have hl22 : HasDerivAt (fun s : ℝ => t22 (stereoTransition4 (y + s • basisVec4 1)))
      (pderiv4 1 t22 (stereoTransition4 y)) 0 := by
    simp_rw [hshift1]
    have hfd : HasFDerivAt t22 (fderiv ℝ t22 (stereoTransition4 y))
        (stereoTransition4 y + (0 : ℝ) • basisVec4 1) := by simpa using h22.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (stereoTransition4 y) 1 0)
  have hl23 : HasDerivAt (fun s : ℝ => t23 (stereoTransition4 (y + s • basisVec4 1)))
      (pderiv4 1 t23 (stereoTransition4 y)) 0 := by
    simp_rw [hshift1]
    have hfd : HasFDerivAt t23 (fderiv ℝ t23 (stereoTransition4 y))
        (stereoTransition4 y + (0 : ℝ) • basisVec4 1) := by simpa using h23.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (stereoTransition4 y) 1 0)
  have hl33 : HasDerivAt (fun s : ℝ => t33 (stereoTransition4 (y + s • basisVec4 1)))
      (pderiv4 1 t33 (stereoTransition4 y)) 0 := by
    simp_rw [hshift1]
    have hfd : HasFDerivAt t33 (fderiv ℝ t33 (stereoTransition4 y))
        (stereoTransition4 y + (0 : ℝ) • basisVec4 1) := by simpa using h33.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (stereoTransition4 y) 1 0)
  refine ⟨pderiv4_eq_of_hasDerivAt
      ((((hd_j22.pow 2).fun_mul (h22.comp y hd_Φ)).fun_add
        ((((differentiableAt_const (2 : ℝ)).fun_mul hd_j22).fun_mul hd_j23).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j23.pow 2).fun_mul (h33.comp y hd_Φ))) ?_,
    pderiv4_eq_of_hasDerivAt
      ((((hd_j22.fun_mul hd_j23).fun_mul (h22.comp y hd_Φ)).fun_add
        (((hd_j22.fun_mul hd_j33).fun_add (hd_j23.pow 2)).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j23.fun_mul hd_j33).fun_mul (h33.comp y hd_Φ))) ?_,
    pderiv4_eq_of_hasDerivAt
      ((((hd_j23.pow 2).fun_mul (h22.comp y hd_Φ)).fun_add
        ((((differentiableAt_const (2 : ℝ)).fun_mul hd_j23).fun_mul hd_j33).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j33.pow 2).fun_mul (h33.comp y hd_Φ))) ?_⟩
  · have hfn : (fun s : ℝ => stereoPullSym22 t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (stereoJac22 y) ^ 2 * t22 (stereoTransition4 (y + s • basisVec4 1))) +
          (fun s : ℝ => (2 * stereoJac22 y * stereoJac23 y) * t23 (stereoTransition4 (y + s • basisVec4 1)))) +
         (fun s : ℝ => (stereoJac23 y) ^ 2 * t33 (stereoTransition4 (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, stereoPullSym22, (hj_shift s).1, (hj_shift s).2.1]
    rw [hfn]; unfold stereoPullSym22
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
  · have hfn : (fun s : ℝ => stereoPullSym23 t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (stereoJac22 y * stereoJac23 y) * t22 (stereoTransition4 (y + s • basisVec4 1))) +
          (fun s : ℝ => (stereoJac22 y * stereoJac33 y + (stereoJac23 y) ^ 2) *
            t23 (stereoTransition4 (y + s • basisVec4 1)))) +
         (fun s : ℝ => (stereoJac23 y * stereoJac33 y) * t33 (stereoTransition4 (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, stereoPullSym23, (hj_shift s).1, (hj_shift s).2.1, (hj_shift s).2.2]
    rw [hfn]; unfold stereoPullSym23
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
  · have hfn : (fun s : ℝ => stereoPullSym33 t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (stereoJac23 y) ^ 2 * t22 (stereoTransition4 (y + s • basisVec4 1))) +
          (fun s : ℝ => (2 * stereoJac23 y * stereoJac33 y) * t23 (stereoTransition4 (y + s • basisVec4 1)))) +
         (fun s : ℝ => (stereoJac33 y) ^ 2 * t33 (stereoTransition4 (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, stereoPullSym33, (hj_shift s).2.1, (hj_shift s).2.2]
    rw [hfn]; unfold stereoPullSym33
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
private lemma linStage_curv_stereoPullback_on (b : ℝ) (hb : |b| < 1)
    {δJ_N δJ_S : DoubleNullJetData4}
    (hN : JetSmoothOn4 δJ_N) (hS : JetSmoothOn4 δJ_S)
    (heq : JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      δJ_N (stereoPullbackJetData4 δJ_S))
    (J_N J_S : DoubleNullJetData4)
    (hJN_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_N)
    (hJS_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_S)
    (hJN_0 : J_N.toStage0 = (unitKerrVacJet b hb true).toStage0)
    (hJS_0 : J_S.toStage0 = (unitKerrVacJet b hb false).toStage0)
    (hJN_sm : JetSmoothOn4 J_N) (hJS_sm : JetSmoothOn4 J_S)
    (hJ_eq : JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      J_N (stereoPullbackJetData4 J_S))
    {p : Vec4} (hp : p ∈ annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)) (hp0 : p 0 = 0) :
    let sp := stereoTransition4 p
    (ricci4 (jetDoubleNullMetric4 J_N) p 1 2 =
      stereoJac22 p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 2 +
        stereoJac23 p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J_N) p 1 3 =
      stereoJac23 p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 2 +
        stereoJac33 p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J_N) p 2 2 =
      stereoPullSym22 (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p ∧
     ricci4 (jetDoubleNullMetric4 J_N) p 2 3 =
      stereoPullSym23 (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p ∧
     ricci4 (jetDoubleNullMetric4 J_N) p 3 3 =
      stereoPullSym33 (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p) ∧
    (linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 0 1 =
      linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 1 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 1 2 =
      stereoJac22 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 2 +
        stereoJac23 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 1 3 =
      stereoJac23 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 2 +
        stereoJac33 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 0 2 =
      stereoJac22 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 2 +
        stereoJac23 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 0 3 =
      stereoJac23 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 2 +
        stereoJac33 p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 2 2 =
      stereoPullSym22 (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 2 3 =
      stereoPullSym23 (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p ∧
     linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) p 3 3 =
      stereoPullSym33 (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p) ∧
    (pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) w 2 2) p =
      stereoPullSym22
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) w 2 3) p =
      stereoPullSym23
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_N) (linJetMetric4 J_N δJ_N) w 3 3) p =
      stereoPullSym33
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p) := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have hWa_open : IsOpen Wa := isOpen_annulusCylH4 _ _ _
  have hWa_sub : Wa ⊆ cylH4 0 2 := fun z hz =>
    ⟨⟨by linarith [hz.1.1.1], by linarith [hz.1.1.2]⟩, hz.1.2⟩
  have hWa_proj : ∀ w ∈ Wa, projH4 w ∈ Wa := fun w hw =>
    ⟨projH4_mem_cylH4.mpr hw.1, by simpa [projH4_eq_mkVec4] using hw.2⟩
  have hS_maps : MapsTo stereoTransition4 Wa (cylH4 0 2) := fun z hz => by
    have h1 := (stereoTransition4_mem_cylH4_of_annulus hz).1
    exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, h1.2⟩
  have hρ_ne : ∀ y ∈ Wa, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 := fun y hy => ne_of_gt (by linarith [hy.2])
  obtain ⟨hUN_open, hHN_mem, hgN_cd, hgN_det, _⟩ :=
    unitKerrStage_domain_and_smooth b hb true J_N hJN_m hJN_0
  obtain ⟨hUS_open, hHS_mem, hgS_cd, hgS_det, hgS_symm⟩ :=
    unitKerrStage_domain_and_smooth b hb false J_S hJS_m hJS_0
  let U' := {y ∈ Wa ∩ jetDoubleNullDomain4 0 2 J_N |
    stereoTransition4 y ∈ jetDoubleNullDomain4 0 2 J_S}
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨⟨hyWa, hyN⟩, hyS⟩
    have hst_cont : ContinuousAt stereoTransition4 y :=
      (contDiffOn_stereoTransition4 (r := (1 : WithTop ℕ∞)).continuousOn).continuousAt
        ((isOpen_ne_fun (((coordCLM4 2).continuous.pow 2).add ((coordCLM4 3).continuous.pow 2))
          continuous_const).mem_nhds (hρ_ne y hyWa))
    exact Filter.inter_mem
      (Filter.inter_mem (hWa_open.mem_nhds hyWa) (hUN_open.mem_nhds hyN))
      (hst_cont.preimage_mem_nhds (hUS_open.mem_nhds hyS))
  have hp_U' : p ∈ U' :=
    ⟨⟨hp, hHN_mem p (hWa_sub hp) hp0⟩,
     hHS_mem (stereoTransition4 p) (hS_maps hp) (by simp [stereoTransition4, hp0])⟩
  have hpb₀ : ∀ y ∈ U',
      jetDoubleNullMetric4 J_N y =
        pullbackSym2_4 stereoTransition4 (jetDoubleNullMetric4 J_S) y := fun y hy => by
    rw [pullback_stereoTransition4_jetDoubleNullMetric4_eq _ (hρ_ne y hy.1.1)]
    exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hWa_proj hJ_eq y hy.1.1
  have hpb₁ : ∀ y ∈ U',
      linJetMetric4 J_N δJ_N y =
        pullbackSym2_4 stereoTransition4 (linJetMetric4 J_S δJ_S) y := fun y hy => by
    rw [pullback_stereoTransition4_linJetMetric4_eq J_S δJ_S (hρ_ne y hy.1.1)]
    have h1 := linJetMetric4_eq_on_of_jetDataEqOn4 hWa_proj J_N heq y hy.1.1
    have h2 : linJetMetric4 J_N (stereoPullbackJetData4 δJ_S) y =
        linJetMetric4 (stereoPullbackJetData4 J_S) (stereoPullbackJetData4 δJ_S) y := by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19⟩ :=
        hJ_eq (projH4 y) (hWa_proj y hy.1.1)
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp only [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    exact h1.trans h2
  have h4le : (4 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have h2le : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have hgS_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J_S z r s) (jetDoubleNullDomain4 0 2 J_S) :=
    fun r s => ((hgS_cd r s).of_le h4le).mono fun _ hw => hw.1
  have hgN_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J_N z r s) U' :=
    fun r s => ((hgN_cd r s).of_le h4le).mono fun _ hw => hw.1.2.1
  have hhS_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J_S δJ_S z r s) (jetDoubleNullDomain4 0 2 J_S) :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJS_sm hS r s).of_le h4le).mono
      fun _ hw => hw.1
  have hhN_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J_N δJ_N z r s) U' :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJN_sm hN r s).of_le h4le).mono
      fun _ hw => hw.1.2.1
  have hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 stereoTransition4 y).det := fun y hy => by
    rw [det_jacobianMat4_stereoTransition4 (hρ_ne y hy.1.1)]
    exact isUnit_iff_ne_zero.mpr (div_ne_zero (by norm_num) (pow_ne_zero 2 (hρ_ne y hy.1.1)))
  have hjac_p : jacobianMat4 stereoTransition4 p =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, stereoJac22 p, stereoJac23 p;
         0, 0, stereoJac23 p, stereoJac33 p] := by
    simpa [stereoJac22, stereoJac23, stereoJac33] using jacobianMat4_stereoTransition4 (hρ_ne p hp)
  have hric_pb : ∀ a d : Fin 4,
      ricci4 (jetDoubleNullMetric4 J_N) p a d =
        ∑ r : Fin 4, ∑ s : Fin 4,
          ricci4 (jetDoubleNullMetric4 J_S) (stereoTransition4 p) r s *
            jacobianMat4 stereoTransition4 p r a * jacobianMat4 stereoTransition4 p s d := by
    intro a d
    rw [(ricci4_and_pderiv4_eq_on_open hU'_open hpb₀).1 p hp_U' a d,
        ricci4_pullback_on hU'_open hUS_open (fun _ hy => hy.2)
          ((contDiffOn_stereoTransition4 (r := (3 : WithTop ℕ∞))).mono fun y hy => hρ_ne y hy.1.1)
          (fun r s => ((hgS_cd r s).of_le h2le).mono fun _ hw => hw.1)
          hgS_symm hp_U' (hJ_unit p hp_U') (isUnit_iff_ne_zero.mpr (hgS_det _ hp_U'.2)) a d]
  have hlin_pb := fun a d : Fin 4 =>
    linRicci4_and_pderiv4_zero_pullback_on hU'_open hUS_open (fun _ hy => hy.2)
      ((contDiffOn_stereoTransition4 (r := (4 : WithTop ℕ∞))).mono fun y hy => hρ_ne y hy.1.1)
      hJ_unit stereoTransition4_shift_basis0
      (fun y hy t ht => by
        rw [jacobianMat4_stereoTransition4 (hρ_ne _ ht.1.1),
            jacobianMat4_stereoTransition4 (hρ_ne _ hy.1.1)]
        simp [basisVec4_apply])
      hgS_cd4 hhS_cd4 hgN_cd4 hhN_cd4 hgS_symm
      (fun z _ => isSymm_linJetMetric4 J_S δJ_S z)
      hgS_det (fun y hy => hgN_det y hy.1.2) hpb₀ hpb₁ hp_U' a d
  have hric_sy : ricci4 (jetDoubleNullMetric4 J_S) (stereoTransition4 p) 3 2 =
      ricci4 (jetDoubleNullMetric4 J_S) (stereoTransition4 p) 2 3 :=
    ricci4_symm_on hUS_open (fun r s => (hgS_cd4 r s).of_le (by norm_num))
      hgS_symm hgS_det hp_U'.2 3 2
  obtain ⟨hlin_sy0, hlin_sy1⟩ := linRicci4_symm_on hUS_open hgS_cd4 hhS_cd4
    hgS_symm (fun z _ => isSymm_linJetMetric4 J_S δJ_S z) hgS_det
  have hls0 := hlin_sy0 (stereoTransition4 p) hp_U'.2 3 2
  have hls1 := hlin_sy1 (stereoTransition4 p) hp_U'.2 0 3 2
  have hcontract : ∀ (R : Fin 4 → Fin 4 → ℝ), R 3 2 = R 2 3 →
      let S := fun a d : Fin 4 =>
        ∑ r : Fin 4, ∑ s : Fin 4,
          R r s * jacobianMat4 stereoTransition4 p r a * jacobianMat4 stereoTransition4 p s d
      S 0 1 = R 0 1 ∧
      S 1 2 = stereoJac22 p * R 1 2 + stereoJac23 p * R 1 3 ∧
      S 1 3 = stereoJac23 p * R 1 2 + stereoJac33 p * R 1 3 ∧
      S 0 2 = stereoJac22 p * R 0 2 + stereoJac23 p * R 0 3 ∧
      S 0 3 = stereoJac23 p * R 0 2 + stereoJac33 p * R 0 3 ∧
      S 2 2 = (stereoJac22 p) ^ 2 * R 2 2 + 2 * stereoJac22 p * stereoJac23 p * R 2 3 +
        (stereoJac23 p) ^ 2 * R 3 3 ∧
      S 2 3 = stereoJac22 p * stereoJac23 p * R 2 2 +
        (stereoJac22 p * stereoJac33 p + (stereoJac23 p) ^ 2) * R 2 3 +
        stereoJac23 p * stereoJac33 p * R 3 3 ∧
      S 3 3 = (stereoJac23 p) ^ 2 * R 2 2 + 2 * stereoJac23 p * stereoJac33 p * R 2 3 +
        (stereoJac33 p) ^ 2 * R 3 3 := by
    intro R hR32
    dsimp only
    simp only [hjac_p, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, hR32]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  obtain ⟨_, cR12, cR13, _, _, cR22, cR23, cR33⟩ :=
    hcontract (ricci4 (jetDoubleNullMetric4 J_S) (stereoTransition4 p)) hric_sy
  obtain ⟨cL01, cL12, cL13, cL02, cL03, cL22, cL23, cL33⟩ :=
    hcontract (linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) (stereoTransition4 p)) hls0
  obtain ⟨_, _, _, _, _, cD22, cD23, cD33⟩ :=
    hcontract (fun r s => pderiv4 0
      (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u r s)
      (stereoTransition4 p)) hls1
  exact ⟨⟨(hric_pb 1 2).trans cR12, (hric_pb 1 3).trans cR13,
    (hric_pb 2 2).trans cR22, (hric_pb 2 3).trans cR23, (hric_pb 3 3).trans cR33⟩,
    ⟨(hlin_pb 0 1).1.trans cL01, (hlin_pb 1 2).1.trans cL12, (hlin_pb 1 3).1.trans cL13,
     (hlin_pb 0 2).1.trans cL02, (hlin_pb 0 3).1.trans cL03,
     (hlin_pb 2 2).1.trans cL22, (hlin_pb 2 3).1.trans cL23, (hlin_pb 3 3).1.trans cL33⟩,
    ⟨(hlin_pb 2 2).2.trans cD22, (hlin_pb 2 3).2.trans cD23, (hlin_pb 3 3).2.trans cD33⟩⟩

private lemma linStage_deriv1_stereoPullback_on (b : ℝ) (hb : |b| < 1)
    {δJ_N δJ_S : DoubleNullJetData4}
    (hS : JetSmoothOn4 δJ_S)
    (heq : JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      δJ_N (stereoPullbackJetData4 δJ_S))
    {p : Vec4} (hp : p ∈ annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)) :
    pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / (unitKerrVacJet b hb true).Ω₀ w) p =
      pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / (unitKerrVacJet b hb false).Ω₀ w) (stereoTransition4 p) ∧
    pderiv4 1 δJ_N.g22 p =
      stereoPullSym22 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
    pderiv4 1 δJ_N.g23 p =
      stereoPullSym23 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
    pderiv4 1 δJ_N.g33 p =
      stereoPullSym33 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have hWa_open : IsOpen Wa := isOpen_annulusCylH4 _ _ _
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  have hS_maps : MapsTo stereoTransition4 Wa (cylH4 0 2) := fun z hz => by
    have h1 := (stereoTransition4_mem_cylH4_of_annulus hz).1
    exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, h1.2⟩
  have hρ_ne : ∀ y ∈ Wa, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 := fun y hy => ne_of_gt (by linarith [hy.2])
  have hbg_st := (unitKerrVacJet_compat b hb).2
  obtain ⟨hS_Ω, hS_22, hS_23, hS_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hS
  obtain ⟨hbgS_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb false
  have hsp_cyl : stereoTransition4 p ∈ cylH4 0 2 := hS_maps hp
  have hΩS_ne : ∀ u ∈ cylH4 0 2, (unitKerrVacJet b hb false).Ω₀ u ≠ 0 := fun u _ =>
    ne_of_gt (by dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]; exact collarOmega0_pos 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 u))
  have hdivS_diff : DifferentiableAt ℝ (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb false).Ω₀ u) (stereoTransition4 p) :=
    (((contDiffOn_const.mul hS_Ω).div hbgS_Ω hΩS_ne).contDiffAt
      (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hev_Ω : (fun w => 2 * δJ_N.Ω₀ w / (unitKerrVacJet b hb true).Ω₀ w) =ᶠ[𝓝 p]
      (fun w => 2 * δJ_S.Ω₀ (stereoTransition4 w) / (unitKerrVacJet b hb false).Ω₀ (stereoTransition4 w)) := by
    filter_upwards [hWa_open.mem_nhds hp] with w hw
    rw [(heq w hw).1, (hbg_st w hw).1]; rfl
  have hev_22 : δJ_N.g22 =ᶠ[𝓝 p] stereoPullSym22 δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWa_open.mem_nhds hp] with w hw using (heq w hw).2.1
  have hev_23 : δJ_N.g23 =ᶠ[𝓝 p] stereoPullSym23 δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWa_open.mem_nhds hp] with w hw using (heq w hw).2.2.1
  have hev_33 : δJ_N.g33 =ᶠ[𝓝 p] stereoPullSym33 δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWa_open.mem_nhds hp] with w hw using (heq w hw).2.2.2.1
  have hd22 : DifferentiableAt ℝ δJ_S.g22 (stereoTransition4 p) :=
    (hS_22.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hd23 : DifferentiableAt ℝ δJ_S.g23 (stereoTransition4 p) :=
    (hS_23.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hd33 : DifferentiableAt ℝ δJ_S.g33 (stereoTransition4 p) :=
    (hS_33.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hps := pderiv4_one_stereoPullSym hp hd22 hd23 hd33
  have hshift1 : ∀ w : Vec4, ∀ s : ℝ,
      stereoTransition4 (w + s • basisVec4 1) = stereoTransition4 w + s • basisVec4 1 := by
    intro w s; ext m; fin_cases m <;> simp [stereoTransition4, basisVec4_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / (unitKerrVacJet b hb true).Ω₀ w) p =
        pderiv4 1 (fun w => (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb false).Ω₀ u) (stereoTransition4 w)) p := by
      unfold pderiv4; rw [hev_Ω.fderiv_eq]
    rw [h1]
    exact pderiv4_one_comp_vShift hWa_open
      (contDiffOn_stereoTransition4.mono fun z hz => hρ_ne z hz) hshift1 hp hdivS_diff
  · have h1 : pderiv4 1 δJ_N.g22 p = pderiv4 1 (stereoPullSym22 δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_22.fderiv_eq]
    exact h1.trans hps.1
  · have h1 : pderiv4 1 δJ_N.g23 p = pderiv4 1 (stereoPullSym23 δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_23.fderiv_eq]
    exact h1.trans hps.2.1
  · have h1 : pderiv4 1 δJ_N.g33 p = pderiv4 1 (stereoPullSym33 δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_33.fderiv_eq]
    exact h1.trans hps.2.2

/-- **North-South `stereoTransition4` Covariance of All 5 Linearized Collar Stages**
on `annulusCylH4 (1 / 2) (3 / 2) (1 / 4)`. -/
theorem linStages_stereoPullback_on (μ_div b : ℝ) (hb : |b| < 1)
    {δJ_N δJ_S : DoubleNullJetData4}
    (hN : JetSmoothOn4 δJ_N) (hS : JetSmoothOn4 δJ_S)
    (heq : JetDataEqOn4 (annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ))
      δJ_N (stereoPullbackJetData4 δJ_S)) :
    let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
    JetDataEqOn4 Wa
      (linStage1Step μ_div b hb true δJ_N)
      (stereoPullbackJetData4 (linStage1Step μ_div b hb false δJ_S)) ∧
    (∀ z ∈ Wa,
      linStage2RHS b hb true δJ_N z 0 =
        stereoPullSym22 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z ∧
      linStage2RHS b hb true δJ_N z 1 =
        stereoPullSym23 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z ∧
      linStage2RHS b hb true δJ_N z 2 =
        stereoPullSym33 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z) ∧
    JetDataEqOn4 Wa
      (linStage2Step b hb true δJ_N)
      (stereoPullbackJetData4 (linStage2Step b hb false δJ_S)) ∧
    JetDataEqOn4 Wa
      (linStage3Step b hb true δJ_N)
      (stereoPullbackJetData4 (linStage3Step b hb false δJ_S)) ∧
    JetDataEqOn4 Wa
      (linStage4Step b hb true δJ_N)
      (stereoPullbackJetData4 (linStage4Step b hb false δJ_S)) ∧
    (∀ z ∈ Wa,
      linStage5SymRHS b hb true δJ_N z 0 =
        stereoPullSym22 (fun w => linStage5SymRHS b hb false δJ_S w 0)
          (fun w => linStage5SymRHS b hb false δJ_S w 1)
          (fun w => linStage5SymRHS b hb false δJ_S w 2) z ∧
      linStage5SymRHS b hb true δJ_N z 1 =
        stereoPullSym23 (fun w => linStage5SymRHS b hb false δJ_S w 0)
          (fun w => linStage5SymRHS b hb false δJ_S w 1)
          (fun w => linStage5SymRHS b hb false δJ_S w 2) z ∧
      linStage5SymRHS b hb true δJ_N z 2 =
        stereoPullSym33 (fun w => linStage5SymRHS b hb false δJ_S w 0)
          (fun w => linStage5SymRHS b hb false δJ_S w 1)
          (fun w => linStage5SymRHS b hb false δJ_S w 2) z) := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have hWa_proj : ∀ w ∈ Wa, projH4 w ∈ Wa := fun w hw =>
    ⟨projH4_mem_cylH4.mpr hw.1, by simpa [projH4_eq_mkVec4] using hw.2⟩
  have hS_maps : MapsTo stereoTransition4 Wa (cylH4 0 2) := fun z hz => by
    have h1 := (stereoTransition4_mem_cylH4_of_annulus hz).1
    exact ⟨⟨by linarith [h1.1.1], by linarith [h1.1.2]⟩, h1.2⟩
  have hρ_ne : ∀ y ∈ Wa, (y 2) ^ 2 + (y 3) ^ 2 ≠ 0 := fun y hy => ne_of_gt (by linarith [hy.2])
  have hbg_st := (unitKerrVacJet_compat b hb).2
  set JN_bg := unitKerrVacJet b hb true with hJN_def
  set JS_bg := unitKerrVacJet b hb false with hJS_def
  have hcurv_pull := fun (J_N J_S : DoubleNullJetData4)
      (hJN_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_N)
      (hJS_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_S)
      (hJN_0 : J_N.toStage0 = JN_bg.toStage0)
      (hJS_0 : J_S.toStage0 = JS_bg.toStage0)
      (hJN_sm : JetSmoothOn4 J_N) (hJS_sm : JetSmoothOn4 J_S)
      (hJ_eq : JetDataEqOn4 Wa J_N (stereoPullbackJetData4 J_S))
      (p : Vec4) (hp : p ∈ Wa) (hp0 : p 0 = 0) =>
    linStage_curv_stereoPullback_on b hb hN hS heq J_N J_S hJN_m hJS_m hJN_0 hJS_0 hJN_sm hJS_sm hJ_eq hp hp0
  have hderiv1_pull : ∀ p ∈ Wa,
      pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p =
        pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) ∧
      pderiv4 1 δJ_N.g22 p =
        stereoPullSym22 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
      pderiv4 1 δJ_N.g23 p =
        stereoPullSym23 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
      pderiv4 1 δJ_N.g33 p =
        stereoPullSym33 (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p :=
    fun _ hp => linStage_deriv1_stereoPullback_on b hb hS heq hp
  -- Helper lifting stage truncations of `hbg_st`:
  have hbg_st0 : JetDataEqOn4 Wa JN_bg.toStage0 (stereoPullbackJetData4 JS_bg.toStage0) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, _⟩ := hbg_st z hz
    exact ⟨e1, e2, e3, e4,
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec3],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec3],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage0, stereoPullbackJetData4, stereoPullVec3], rfl⟩
  have hbg_st1 : JetDataEqOn4 Wa JN_bg.toStage1 (stereoPullbackJetData4 JS_bg.toStage1) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := hbg_st z hz
    exact ⟨e1, e2, e3, e4, e5, e6,
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullVec3],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage1, stereoPullbackJetData4, stereoPullVec3], rfl⟩
  have hbg_st2 : JetDataEqOn4 Wa JN_bg.toStage2 (stereoPullbackJetData4 JS_bg.toStage2) :=
    jetDataEqOn4_toStage2_stereoPullback hbg_st
  have hbg_st3 : JetDataEqOn4 Wa JN_bg.toStage3 (stereoPullbackJetData4 JS_bg.toStage3) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := hbg_st z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullVec3],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage3, stereoPullbackJetData4, stereoPullVec3], rfl⟩
  have hbg_st4 : JetDataEqOn4 Wa JN_bg.toStage4 (stereoPullbackJetData4 JS_bg.toStage4) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _⟩ := hbg_st z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullSym22],
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullSym23],
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullSym33],
      rfl,
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullVec2],
      by simp [DoubleNullJetData4.toStage4, stereoPullbackJetData4, stereoPullVec3], rfl⟩
  obtain ⟨_, hN0_f, hN1_f, hN2_f, hN3_f, hN4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb true
  obtain ⟨_, hS0_f, hS1_f, hS2_f, hS3_f, hS4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb false
  have hΔS_ne : ∀ w ∈ cylH4 0 2, JS_bg.g22 w * JS_bg.g33 w - (JS_bg.g23 w) ^ 2 ≠ 0 := fun w _ => by
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) false w
    rw [hJS_def]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hmn : ∀ p ∈ Wa,
      (stereoJac22 p * stereoInvJac22 p + stereoJac23 p * stereoInvJac23 p = 1) ∧
      (stereoJac22 p * stereoInvJac23 p + stereoJac23 p * stereoInvJac33 p = 0) ∧
      (stereoJac23 p * stereoInvJac22 p + stereoJac33 p * stereoInvJac23 p = 0) ∧
      (stereoJac23 p * stereoInvJac23 p + stereoJac33 p * stereoInvJac33 p = 1) := fun p hp => by
    have hz := hρ_ne p hp
    unfold stereoJac22 stereoJac23 stereoJac33 stereoInvJac22 stereoInvJac23 stereoInvJac33
    exact ⟨by field_simp [hz]; ring, by field_simp [hz]; ring,
           by field_simp [hz]; ring, by field_simp [hz]; ring⟩
  have hjac_proj : ∀ z : Vec4,
      stereoJac22 (projH4 z) = stereoJac22 z ∧
      stereoJac23 (projH4 z) = stereoJac23 z ∧
      stereoJac33 (projH4 z) = stereoJac33 z ∧
      stereoInvJac22 (projH4 z) = stereoInvJac22 z ∧
      stereoInvJac23 (projH4 z) = stereoInvJac23 z ∧
      stereoInvJac33 (projH4 z) = stereoInvJac33 z := fun z => by
    simp [stereoJac22, stereoJac23, stereoJac33, stereoInvJac22, stereoInvJac23, stereoInvJac33]
  have hzero_vec : ∀ z : Vec4,
      stereoPullVec2 (fun _ => 0) (fun _ => 0) z = 0 ∧
      stereoPullVec3 (fun _ => 0) (fun _ => 0) z = 0 := fun _ => by
    simp [stereoPullVec2, stereoPullVec3]
  have hzero_sym : ∀ z : Vec4,
      stereoPullSym22 (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 ∧
      stereoPullSym23 (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 ∧
      stereoPullSym33 (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 := fun _ => by
    simp [stereoPullSym22, stereoPullSym23, stereoPullSym33]
  -- Now prove each of the 6 conjuncts cleanly:
  have hst2_rhs : ∀ z ∈ Wa,
      linStage2RHS b hb true δJ_N z 0 =
        stereoPullSym22 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z ∧
      linStage2RHS b hb true δJ_N z 1 =
        stereoPullSym23 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z ∧
      linStage2RHS b hb true δJ_N z 2 =
        stereoPullSym33 (fun w => linStage2RHS b hb false δJ_S w 0)
          (fun w => linStage2RHS b hb false δJ_S w 1)
          (fun w => linStage2RHS b hb false δJ_S w 2) z := by
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (stereoTransition4 z) = stereoTransition4 p := projH4_stereoTransition4 z
    obtain ⟨m1, m2, m3, m4⟩ := hmn p hp
    have halg := linStages_alg_pull2D m1 m2 m3 m4 (hΔS_ne (stereoTransition4 p) (hS_maps hp))
    obtain ⟨hR1, hL1, _⟩ := hcurv_pull JN_bg.toStage1 JS_bg.toStage1
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage1)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage1)
      rfl rfl hN1_f hS1_f hbg_st1 p hp hp0
    obtain ⟨_, hdg22, hdg23, hdg33⟩ := hderiv1_pull p hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, ek0, ek1, ek2, _⟩ := hbg_st p hp
    obtain ⟨dΩ, _⟩ := heq p hp
    obtain ⟨jm22, jm23, jm33, _⟩ := hjac_proj z
    have hmat := halg.2.2.2 (pderiv4 1 δJ_S.g22 (stereoTransition4 p))
      (pderiv4 1 δJ_S.g23 (stereoTransition4 p)) (pderiv4 1 δJ_S.g33 (stereoTransition4 p))
      (JS_bg.k22 (stereoTransition4 p)) (JS_bg.k23 (stereoTransition4 p)) (JS_bg.k33 (stereoTransition4 p))
    have hpp : projH4 p = p := projH4_idem z
    unfold linStage2RHS linStage2Mat4
    dsimp only [tanPairA, tanPairB]
    simp only [← hJN_def, ← hJS_def, hpp, projH4_idem, show projH4 z = p from rfl]
    rw [eg22, eg23, eg33, hdg22, hdg23, hdg33, ek0, ek1, ek2, eΩ, dΩ,
        hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2, hL1.2.2.2.2.2.1, hL1.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.2]
    dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33]
    rw [hmat.1, hmat.2.1, hmat.2.2]
    simp_rw [hsp_eq, ← jm22, ← jm23, ← jm33]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨?_, hst2_rhs, ?_, ?_, ?_, ?_⟩
  · -- Stage 1:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (stereoTransition4 z) = stereoTransition4 p := projH4_stereoTransition4 z
    obtain ⟨m1, m2, m3, m4⟩ := hmn p hp
    have halg := linStages_alg_pull2D m1 m2 m3 m4 (hΔS_ne (stereoTransition4 p) (hS_maps hp))
    obtain ⟨hR0, hL0, _⟩ := hcurv_pull JN_bg.toStage0 JS_bg.toStage0
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage0)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage0)
      rfl rfl hN0_f hS0_f hbg_st0 p hp hp0
    obtain ⟨hdΩ, hdg22, hdg23, hdg33⟩ := hderiv1_pull p hp
    obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, _⟩ := hbg_st p hp
    obtain ⟨dΩ, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, _⟩ := heq z hz
    obtain ⟨_, _, _, jn22, jn23, jn33⟩ := hjac_proj z
    have hP_bg := halg.2.1 (JS_bg.g22 (stereoTransition4 p)) (JS_bg.g23 (stereoTransition4 p))
      (JS_bg.g33 (stereoTransition4 p)) (JS_bg.b12 (stereoTransition4 p)) (JS_bg.b13 (stereoTransition4 p))
    have hδg_b := halg.2.1 (δJ_S.g22 (stereoTransition4 p)) (δJ_S.g23 (stereoTransition4 p))
      (δJ_S.g33 (stereoTransition4 p)) (JS_bg.b12 (stereoTransition4 p)) (JS_bg.b13 (stereoTransition4 p))
    have htr := halg.1 (pderiv4 1 δJ_S.g22 (stereoTransition4 p))
      (pderiv4 1 δJ_S.g23 (stereoTransition4 p)) (pderiv4 1 δJ_S.g33 (stereoTransition4 p))
    refine ⟨dzΩ, dz22, dz23, dz33, ?_, ?_,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · unfold linStage1Step stereoPullbackJetData4 stereoPullVec2
      dsimp only
      simp only [← hJN_def, ← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn22, ← jn23]
      have hq2_eq :
          ((pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p -
            (JN_bg.g33 p * pderiv4 1 δJ_N.g22 p + JN_bg.g22 p * pderiv4 1 δJ_N.g33 p -
              2 * JN_bg.g23 p * pderiv4 1 δJ_N.g23 p) /
            (2 * (JN_bg.g22 p * JN_bg.g33 p - (JN_bg.g23 p) ^ 2))) *
            (-(JN_bg.g22 p * JN_bg.b12 p + JN_bg.g23 p * JN_bg.b13 p)) -
            4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage0) (linJetMetric4 JN_bg.toStage0 δJ_N) p 1 2 -
            8 * JN_bg.Ω₀ p * δJ_N.Ω₀ p * ricci4 (jetDoubleNullMetric4 JN_bg.toStage0) p 1 2) / μ_div +
          δJ_N.g22 p * JN_bg.b12 p + δJ_N.g23 p * JN_bg.b13 p =
          stereoJac22 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 2 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 2) / μ_div +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) +
          stereoJac23 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 3 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 3) / μ_div +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) := by
        rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg22, dg23, eΩ, dΩ,
            hR0.1, hL0.2.1]
        dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3]
        rw [htr, hP_bg.1]
        have hb1 := hδg_b.1; dsimp only at hb1
        linear_combination hb1
      have hq3_eq :
          ((pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p -
            (JN_bg.g33 p * pderiv4 1 δJ_N.g22 p + JN_bg.g22 p * pderiv4 1 δJ_N.g33 p -
              2 * JN_bg.g23 p * pderiv4 1 δJ_N.g23 p) /
            (2 * (JN_bg.g22 p * JN_bg.g33 p - (JN_bg.g23 p) ^ 2))) *
            (-(JN_bg.g23 p * JN_bg.b12 p + JN_bg.g33 p * JN_bg.b13 p)) -
            4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage0) (linJetMetric4 JN_bg.toStage0 δJ_N) p 1 3 -
            8 * JN_bg.Ω₀ p * δJ_N.Ω₀ p * ricci4 (jetDoubleNullMetric4 JN_bg.toStage0) p 1 3) / μ_div +
          δJ_N.g23 p * JN_bg.b12 p + δJ_N.g33 p * JN_bg.b13 p =
          stereoJac23 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 2 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 2) / μ_div +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) +
          stereoJac33 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 3 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 3) / μ_div +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) := by
        rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg23, dg33, eΩ, dΩ,
            hR0.2.1, hL0.2.2.1]
        dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3]
        rw [htr, hP_bg.2]
        have hb2 := hδg_b.2; dsimp only at hb2
        linear_combination hb2
      rw [hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).1
    · unfold linStage1Step stereoPullbackJetData4 stereoPullVec3
      dsimp only
      simp only [← hJN_def, ← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn23, ← jn33]
      have hq2_eq :
          ((pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p -
            (JN_bg.g33 p * pderiv4 1 δJ_N.g22 p + JN_bg.g22 p * pderiv4 1 δJ_N.g33 p -
              2 * JN_bg.g23 p * pderiv4 1 δJ_N.g23 p) /
            (2 * (JN_bg.g22 p * JN_bg.g33 p - (JN_bg.g23 p) ^ 2))) *
            (-(JN_bg.g22 p * JN_bg.b12 p + JN_bg.g23 p * JN_bg.b13 p)) -
            4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage0) (linJetMetric4 JN_bg.toStage0 δJ_N) p 1 2 -
            8 * JN_bg.Ω₀ p * δJ_N.Ω₀ p * ricci4 (jetDoubleNullMetric4 JN_bg.toStage0) p 1 2) / μ_div +
          δJ_N.g22 p * JN_bg.b12 p + δJ_N.g23 p * JN_bg.b13 p =
          stereoJac22 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 2 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 2) / μ_div +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) +
          stereoJac23 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 3 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 3) / μ_div +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) := by
        rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg22, dg23, eΩ, dΩ,
            hR0.1, hL0.2.1]
        dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3]
        rw [htr, hP_bg.1]
        have hb1 := hδg_b.1; dsimp only at hb1
        linear_combination hb1
      have hq3_eq :
          ((pderiv4 1 (fun w => 2 * δJ_N.Ω₀ w / JN_bg.Ω₀ w) p -
            (JN_bg.g33 p * pderiv4 1 δJ_N.g22 p + JN_bg.g22 p * pderiv4 1 δJ_N.g33 p -
              2 * JN_bg.g23 p * pderiv4 1 δJ_N.g23 p) /
            (2 * (JN_bg.g22 p * JN_bg.g33 p - (JN_bg.g23 p) ^ 2))) *
            (-(JN_bg.g23 p * JN_bg.b12 p + JN_bg.g33 p * JN_bg.b13 p)) -
            4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage0) (linJetMetric4 JN_bg.toStage0 δJ_N) p 1 3 -
            8 * JN_bg.Ω₀ p * δJ_N.Ω₀ p * ricci4 (jetDoubleNullMetric4 JN_bg.toStage0) p 1 3) / μ_div +
          δJ_N.g23 p * JN_bg.b12 p + δJ_N.g33 p * JN_bg.b13 p =
          stereoJac23 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 2 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 2) / μ_div +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) +
          stereoJac33 p *
            (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (stereoTransition4 p) -
              (JS_bg.g33 (stereoTransition4 p) * pderiv4 1 δJ_S.g22 (stereoTransition4 p) +
                JS_bg.g22 (stereoTransition4 p) * pderiv4 1 δJ_S.g33 (stereoTransition4 p) -
                2 * JS_bg.g23 (stereoTransition4 p) * pderiv4 1 δJ_S.g23 (stereoTransition4 p)) /
              (2 * (JS_bg.g22 (stereoTransition4 p) * JS_bg.g33 (stereoTransition4 p) -
                (JS_bg.g23 (stereoTransition4 p)) ^ 2))) *
              (-(JS_bg.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
                JS_bg.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p))) -
              4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
                linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (stereoTransition4 p) 1 3 -
              8 * JS_bg.Ω₀ (stereoTransition4 p) * δJ_S.Ω₀ (stereoTransition4 p) *
                ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (stereoTransition4 p) 1 3) / μ_div +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b12 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b13 (stereoTransition4 p)) := by
        rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg23, dg33, eΩ, dΩ,
            hR0.2.1, hL0.2.2.1]
        dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
          stereoPullVec2, stereoPullVec3]
        rw [htr, hP_bg.2]
        have hb2 := hδg_b.2; dsimp only at hb2
        linear_combination hb2
      rw [hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).2
  · -- Stage 2 step:
    intro z hz
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, _⟩ := heq z hz
    obtain ⟨hr0, hr1, hr2⟩ := hst2_rhs z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, ?_, ?_, ?_, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · dsimp only [linStage2Step, stereoPullbackJetData4, stereoPullSym22]; rw [hr0]; unfold stereoPullSym22; ring
    · dsimp only [linStage2Step, stereoPullbackJetData4, stereoPullSym23]; rw [hr1]; unfold stereoPullSym23; ring
    · dsimp only [linStage2Step, stereoPullbackJetData4, stereoPullSym33]; rw [hr2]; unfold stereoPullSym33; ring
  · -- Stage 3 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨_, hL2, _⟩ := hcurv_pull JN_bg.toStage2 JS_bg.toStage2
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage2)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage2)
      rfl rfl hN2_f hS2_f hbg_st2 p hp hp0
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, ?_,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    unfold linStage3Step stereoPullbackJetData4
    dsimp only
    simp only [← hJN_def, ← hJS_def]
    rw [projH4_stereoTransition4, show projH4 z = p from rfl, hL2.1]; simp
  · -- Stage 4 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (stereoTransition4 z) = stereoTransition4 p := projH4_stereoTransition4 z
    obtain ⟨m1, m2, m3, m4⟩ := hmn p hp
    have halg := linStages_alg_pull2D m1 m2 m3 m4 (hΔS_ne (stereoTransition4 p) (hS_maps hp))
    obtain ⟨_, hL3, _⟩ := hcurv_pull JN_bg.toStage3 JS_bg.toStage3
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage3)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage3)
      rfl rfl hN3_f hS3_f hbg_st3 p hp hp0
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, eb22, eb23, _⟩ := hbg_st p hp
    obtain ⟨_, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, _⟩ := heq z hz
    obtain ⟨_, _, _, jn22, jn23, jn33⟩ := hjac_proj z
    have hδg_b2 := halg.2.1 (δJ_S.g22 (stereoTransition4 p)) (δJ_S.g23 (stereoTransition4 p))
      (δJ_S.g33 (stereoTransition4 p)) (JS_bg.b22 (stereoTransition4 p)) (JS_bg.b23 (stereoTransition4 p))
    have hq2_eq :
        4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage3) (linJetMetric4 JN_bg.toStage3 δJ_N) p 0 2 +
          δJ_N.g22 p * JN_bg.b22 p + δJ_N.g23 p * JN_bg.b23 p =
        stereoJac22 p *
          (4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (stereoTransition4 p) 0 2 +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b22 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b23 (stereoTransition4 p)) +
        stereoJac23 p *
          (4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (stereoTransition4 p) 0 3 +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b22 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b23 (stereoTransition4 p)) := by
      rw [eΩ, hL3.2.2.2.1, dg22, dg23, eb22, eb23]
      dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
        stereoPullVec2, stereoPullVec3]
      have hb1 := hδg_b2.1; dsimp only at hb1
      linear_combination hb1
    have hq3_eq :
        4 * (JN_bg.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 JN_bg.toStage3) (linJetMetric4 JN_bg.toStage3 δJ_N) p 0 3 +
          δJ_N.g23 p * JN_bg.b22 p + δJ_N.g33 p * JN_bg.b23 p =
        stereoJac23 p *
          (4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (stereoTransition4 p) 0 2 +
            δJ_S.g22 (stereoTransition4 p) * JS_bg.b22 (stereoTransition4 p) +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b23 (stereoTransition4 p)) +
        stereoJac33 p *
          (4 * (JS_bg.Ω₀ (stereoTransition4 p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (stereoTransition4 p) 0 3 +
            δJ_S.g23 (stereoTransition4 p) * JS_bg.b22 (stereoTransition4 p) +
            δJ_S.g33 (stereoTransition4 p) * JS_bg.b23 (stereoTransition4 p)) := by
      rw [eΩ, hL3.2.2.2.2.1, dg23, dg33, eb22, eb23]
      dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33,
        stereoPullVec2, stereoPullVec3]
      have hb2 := hδg_b2.2; dsimp only at hb2
      linear_combination hb2
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, ?_, ?_,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · unfold linStage4Step stereoPullbackJetData4 stereoPullVec2
      dsimp only
      simp only [← hJN_def, ← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn22, ← jn23, hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).1
    · unfold linStage4Step stereoPullbackJetData4 stereoPullVec3
      dsimp only
      simp only [← hJN_def, ← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn23, ← jn33, hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).2
  · -- Stage 5 RHS:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wa := hWa_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (stereoTransition4 z) = stereoTransition4 p := projH4_stereoTransition4 z
    obtain ⟨m1, m2, m3, m4⟩ := hmn p hp
    have halg := linStages_alg_pull2D m1 m2 m3 m4 (hΔS_ne (stereoTransition4 p) (hS_maps hp))
    obtain ⟨_, _, hD4⟩ := hcurv_pull JN_bg.toStage4 JS_bg.toStage4
      (fun m => (unitKerrVacJet_forall_nat_cd b hb true m).toStage4)
      (fun m => (unitKerrVacJet_forall_nat_cd b hb false m).toStage4)
      rfl rfl hN4_f hS4_f hbg_st4 p hp hp0
    obtain ⟨_, hdg22, hdg23, hdg33⟩ := hderiv1_pull p hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, _, _, eh0, eh1, eh2, _⟩ := hbg_st p hp
    obtain ⟨jm22, jm23, jm33, _⟩ := hjac_proj z
    have hmat := halg.2.2.2 (pderiv4 1 δJ_S.g22 (stereoTransition4 p))
      (pderiv4 1 δJ_S.g23 (stereoTransition4 p)) (pderiv4 1 δJ_S.g33 (stereoTransition4 p))
      (JS_bg.h22 (stereoTransition4 p)) (JS_bg.h23 (stereoTransition4 p)) (JS_bg.h33 (stereoTransition4 p))
    have hpp : projH4 p = p := projH4_idem z
    unfold linStage5SymRHS linStage2Mat4
    dsimp only [tanPairA, tanPairB]
    simp only [← hJN_def, ← hJS_def, hpp, projH4_idem, show projH4 z = p from rfl]
    rw [eg22, eg23, eg33, hdg22, hdg23, hdg33, eh0, eh1, eh2, eΩ,
        hD4.1, hD4.2.1, hD4.2.2]
    dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33]
    rw [hmat.1, hmat.2.1, hmat.2.2]
    simp_rw [hsp_eq, ← jm22, ← jm23, ← jm33]
    exact ⟨by ring, by ring, by ring⟩

/-! #### 3. Single-Slot Taylor Coefficient Families, Global Lifted Operators, and Smooth Evaluation -/

/-- Planar `dirs2` coefficients of `kerrF2Sym2CLM` from input slot `(a₁, d₁)` to output slot `(a₂, d₂)`. -/
def kerrF2Sym2SlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  let H22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon2 l p q
  let H23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon2 l p q
  let H33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon2 l p q
  killingChartOfPlanar c
    (fun q => kerrF2Sym2Pointwise b hb c H22 H23 H33 0 q)
    (fun q => kerrF2Sym2Pointwise b hb c H22 H23 H33 1 q)
    (fun q => kerrF2Sym2Pointwise b hb c H22 H23 H33 2 q) a₂ d₂ p

/-- Planar `dirs2` coefficients of `kerrF2OmegaCLM` to output slot `(a₂, d₂)`. -/
def kerrF2OmegaCoeff (b : ℝ) (hb : |b| < 1) (a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  killingChartOfPlanar c
    (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 0)
    (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 1)
    (kerrF2OmegaPointwise b hb c (taylorMon2 l p) 2) a₂ d₂ p

/-- Planar `dirs2` coefficients of `kerrKFullCLM` from input slot `(a₁, d₁)` to output slot `(a₂, d₂)`. -/
def kerrKFullSlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  let H22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon2 l p q
  let H23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon2 l p q
  let H33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon2 l p q
  killingChartOfPlanar c
    (fun q => kerrKFullPointwise b hb c H22 H23 H33 0 q)
    (fun q => kerrKFullPointwise b hb c H22 H23 H33 1 q)
    (fun q => kerrKFullPointwise b hb c H22 H23 H33 2 q) a₂ d₂ p

/-- Planar `dirs2` coefficients of `kerrW1RawCLM` from input slot `(a₁, d₁)`. -/
def kerrW1RawSlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  let H22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon2 l p q
  let H23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon2 l p q
  let H33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon2 l p q
  kerrW1RawPointwise b hb c H22 H23 H33 p

/-- Planar `dirs2` coefficients of `kerrBSubKOnlyCLM` from input slot `(a₁, d₁)` to output slot `(a₂, d₂)`. -/
def kerrBSubKOnlySlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  let K22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon2 l p q
  let K23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon2 l p q
  let K33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon2 l p q
  killingChartOfPlanar c
    (fun q => kerrBSubKOnlyPointwise b hb c K22 K23 K33 0 q)
    (fun q => kerrBSubKOnlyPointwise b hb c K22 K23 K33 1 q)
    (fun q => kerrBSubKOnlyPointwise b hb c K22 K23 K33 2 q) a₂ d₂ p

/-- Planar `dirs2` coefficients of `kerrBSubW1CLM` to output slot `(a₂, d₂)`. -/
def kerrBSubW1Coeff (b : ℝ) (hb : |b| < 1) (a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 6) (p : Pt2) : ℝ :=
  killingChartOfPlanar c
    (kerrBSubW1Pointwise b hb c (taylorMon2 l p) 0)
    (kerrBSubW1Pointwise b hb c (taylorMon2 l p) 1)
    (kerrBSubW1Pointwise b hb c (taylorMon2 l p) 2) a₂ d₂ p

/-- Planar `dirs3` coefficients of `kerrRSub3CLM` from input slot `(a₁, d₁)` to output slot `(a₂, d₂)`. -/
def kerrRSub3SlotCoeff (b : ℝ) (hb : |b| < 1) (a₁ d₁ a₂ d₂ : Fin 3)
    (c : Bool) (l : Fin 10) (p : Pt2) : ℝ :=
  let H22 := fun q => slotPlanar22 c a₁ d₁ q * taylorMon3 l p q
  let H23 := fun q => slotPlanar23 c a₁ d₁ q * taylorMon3 l p q
  let H33 := fun q => slotPlanar33 c a₁ d₁ q * taylorMon3 l p q
  killingChartOfPlanar c
    (fun q => kerrRSub3Pointwise b hb c H22 H23 H33 0 q)
    (fun q => kerrRSub3Pointwise b hb c H22 H23 H33 1 q)
    (fun q => kerrRSub3Pointwise b hb c H22 H23 H33 2 q) a₂ d₂ p

private lemma contDiffOn_killingChartOfPlanar_diag_on_disk4 (c : Bool) (a₂ d₂ : Fin 3)
    {G0 G1 G2 : Pt2 → Pt2 → ℝ}
    (h0 : ContDiffOn ℝ smoothOrder (fun p => G0 p p) (stereoDisk2 4))
    (h1 : ContDiffOn ℝ smoothOrder (fun p => G1 p p) (stereoDisk2 4))
    (h2 : ContDiffOn ℝ smoothOrder (fun p => G2 p p) (stereoDisk2 4)) :
    ContDiffOn ℝ smoothOrder
      (fun p => killingChartOfPlanar c (G0 p) (G1 p) (G2 p) a₂ d₂ p) (stereoDisk2 4) := by
  unfold killingChartOfPlanar
  have ax : ContDiffOn ℝ smoothOrder (killVecX c a₂) (stereoDisk2 4) := (contDiff_killVecX c a₂).contDiffOn
  have ay : ContDiffOn ℝ smoothOrder (killVecY c a₂) (stereoDisk2 4) := (contDiff_killVecY c a₂).contDiffOn
  have dx : ContDiffOn ℝ smoothOrder (killVecX c d₂) (stereoDisk2 4) := (contDiff_killVecX c d₂).contDiffOn
  have dy : ContDiffOn ℝ smoothOrder (killVecY c d₂) (stereoDisk2 4) := (contDiff_killVecY c d₂).contDiffOn
  exact (((ax.mul dx).mul h0).add (((ax.mul dy).add (ay.mul dx)).mul h1)).add ((ay.mul dy).mul h2)

lemma contDiffOn_kerrSlotCoeffs (b : ℝ) (hb : |b| < 1) :
    (∀ (a₁ d₁ a₂ d₂ : Fin 3) (c : Bool) (l : Fin 6),
      ContDiffOn ℝ smoothOrder (kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l) (stereoDisk2 4) ∧
      ContDiffOn ℝ smoothOrder (kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l) (stereoDisk2 4) ∧
      ContDiffOn ℝ smoothOrder (kerrW1RawSlotCoeff b hb a₁ d₁ c l) (stereoDisk2 4) ∧
      ContDiffOn ℝ smoothOrder (kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ c l) (stereoDisk2 4)) ∧
    (∀ (a₂ d₂ : Fin 3) (c : Bool) (l : Fin 6),
      ContDiffOn ℝ smoothOrder (kerrF2OmegaCoeff b hb a₂ d₂ c l) (stereoDisk2 4) ∧
      ContDiffOn ℝ smoothOrder (kerrBSubW1Coeff b hb a₂ d₂ c l) (stereoDisk2 4)) ∧
    (∀ (a₁ d₁ a₂ d₂ : Fin 3) (c : Bool) (l : Fin 10),
      ContDiffOn ℝ smoothOrder (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ c l) (stereoDisk2 4)) := by
  refine ⟨fun a₁ d₁ a₂ d₂ c l => ?_, fun a₂ d₂ c l => ?_, fun a₁ d₁ a₂ d₂ c l => ?_⟩
  · obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c a₁ d₁
    have hF22 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar22 c a₁ d₁ q * taylorMon2 l p q) :=
      (hs22.comp contDiff_snd).mul (contDiff_uncurry_taylorMon2 l)
    have hF23 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar23 c a₁ d₁ q * taylorMon2 l p q) :=
      (hs23.comp contDiff_snd).mul (contDiff_uncurry_taylorMon2 l)
    have hF33 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar33 c a₁ d₁ q * taylorMon2 l p q) :=
      (hs33.comp contDiff_snd).mul (contDiff_uncurry_taylorMon2 l)
    obtain ⟨hF2, hK, hW, hBK, _⟩ := (contDiffOn_uncurry_kerrPlanarOps b hb c).1 hF22 hF23 hF33
    refine ⟨by unfold kerrF2Sym2SlotCoeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hF2 0).2 (hF2 1).2 (hF2 2).2,
            by unfold kerrKFullSlotCoeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hK 0).2 (hK 1).2 (hK 2).2,
            by unfold kerrW1RawSlotCoeff; exact hW.2,
            by unfold kerrBSubKOnlySlotCoeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hBK 0).2 (hBK 1).2 (hBK 2).2⟩
  · obtain ⟨hFom, hBW⟩ := (contDiffOn_uncurry_kerrPlanarOps b hb c).2 (Fω := taylorMon2 l) (contDiff_uncurry_taylorMon2 l)
    refine ⟨by unfold kerrF2OmegaCoeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hFom 0).2 (hFom 1).2 (hFom 2).2,
            by unfold kerrBSubW1Coeff; exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hBW 0).2 (hBW 1).2 (hBW 2).2⟩
  · obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c a₁ d₁
    have hF22 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar22 c a₁ d₁ q * taylorMon3 l p q) :=
      (hs22.comp contDiff_snd).mul (contDiff_uncurry_taylorMon3 l)
    have hF23 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar23 c a₁ d₁ q * taylorMon3 l p q) :=
      (hs23.comp contDiff_snd).mul (contDiff_uncurry_taylorMon3 l)
    have hF33 : ContDiff ℝ smoothOrder (Function.uncurry fun p q : Pt2 =>
        slotPlanar33 c a₁ d₁ q * taylorMon3 l p q) :=
      (hs33.comp contDiff_snd).mul (contDiff_uncurry_taylorMon3 l)
    obtain ⟨_, _, _, _, hR3⟩ := (contDiffOn_uncurry_kerrPlanarOps b hb c).1 hF22 hF23 hF33
    unfold kerrRSub3SlotCoeff
    exact contDiffOn_killingChartOfPlanar_diag_on_disk4 c a₂ d₂ (hR3 0).2 (hR3 1).2 (hR3 2).2

/-- Global lifted Stage-2 symmetric-tensor block `Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒬_shear`. -/
def kerrF2Sym2CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      (extendChartDiffOpCLM 2 6 r (kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1)
        dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁)

/-- Global lifted Stage-2 lapse-scalar block `SphereH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒬_shear`. -/
def kerrF2OmegaCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    SphereH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    extendChartDiffOpCLM 2 6 r (kerrF2OmegaCoeff b hb a₂ d₂)
      (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).1)
      dirs2 dirs2_length_le

/-- Global lifted Stage-2 `K` extractor `Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrKFullCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      (extendChartDiffOpCLM 2 6 r (kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1)
        dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁)

/-- Global lifted Stage-3 `W₁` extractor `Sym2KillingH (r + 2) →L[ℝ] SphereH r` for `𝒫_sub`. -/
def kerrW1RawCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 2) →L[ℝ] SphereH r :=
  ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
    (extendChartDiffOpCLM 2 6 r (kerrW1RawSlotCoeff b hb a₁ d₁)
      (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ 0 0 c l).2.2.1)
      dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁)

/-- Global lifted Stage 4–5 pure-`K` operator `Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrBSubKOnlyCLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      (extendChartDiffOpCLM 2 6 r (kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.2.2)
        dirs2 dirs2_length_le).comp (projKillingMatCLM (r + 2) a₁ d₁)

/-- Global lifted Stage 4–5 pure-`W₁` operator `SphereH (r + 2) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrBSubW1CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    SphereH (r + 2) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    extendChartDiffOpCLM 2 6 r (kerrBSubW1Coeff b hb a₂ d₂)
      (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).2)
      dirs2 dirs2_length_le

/-- Global lifted order-`≤ 3` remainder `Sym2KillingH (r + 4) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrRSub3CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 4) →L[ℝ] Sym2KillingH r :=
  mkSym2KillingCLM fun a₂ d₂ =>
    ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      (extendChartDiffOpCLM 4 10 r (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂)
        (fun c l => (contDiffOn_kerrSlotCoeffs b hb).2.2 a₁ d₁ a₂ d₂ c l)
        dirs3 (fun l => le_of_lt (dirs3_length_lt_four l))).comp (projKillingMatCLM (r + 4) a₁ d₁)

/-- Global lifted full Stage 1–5 4th-order cascade `Sym2KillingH (r + 4) →L[ℝ] Sym2KillingH r` for `𝒫_sub`. -/
def kerrF5CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    Sym2KillingH (r + 4) →L[ℝ] Sym2KillingH r :=
  (kerrBSubKOnlyCLM b hb r).comp (kerrKFullCLM b hb (r + 2)) +
    (kerrBSubW1CLM b hb r).comp (kerrW1RawCLM b hb (r + 2)) +
    kerrRSub3CLM b hb r

lemma factorsThroughSym2KillingIncl_kerrRSub3CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSym2KillingIncl r (kerrRSub3CLM b hb r) := by
  unfold kerrRSub3CLM
  refine FactorsThroughSym2KillingIncl.of_slots fun a₂ d₂ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun a₁ _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun d₁ _ =>
        (factorsThroughSphereIncl_extendChartDiffOpCLM_lt 4 10 r
          (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂)
          (fun c l => (contDiffOn_kerrSlotCoeffs b hb).2.2 a₁ d₁ a₂ d₂ c l)
          dirs3 dirs3_length_lt_four).comp_right (projKillingMatCLM (r + 4) a₁ d₁)

lemma isCompactOperator_kerrRSub3CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    IsCompactOperator (kerrRSub3CLM b hb r) :=
  (factorsThroughSym2KillingIncl_kerrRSub3CLM b hb r).isCompactOperator

/-- **Operator 2 (`subextremalQShearCLM`)**:
Global continuous linear incoming shear/trace collar operator
`((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]`
`((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2))` across all `b ∈ (-1, 1)`. -/
def subextremalQShearCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) :
    ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      ((SphereEvenL2H s × SphereEvenL2H s) × SphereEvenH (s + 2)) :=
  let fst_u1 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      SphereH (s + 6) :=
    (SphereEvenSubmodule (s + 6)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
  let snd_u2 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      SphereH (s + 6) :=
    (SphereEvenSubmodule (s + 6)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _)))
  let trd_G : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
      SphereH (s + 4) :=
    (SphereEvenSubmodule (s + 4)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)
  let W0 := (roundSpin2SynthH (s + 4)).comp (fst_u1.prod snd_u2)
  let H1 := (unifPullSym2CLM b hb (s + 4)).comp W0
  let om_in := (2 : ℝ) • ((unifPullScalarCLM b hb (s + 4)).comp trd_G)
  let F2_tot := (kerrF2Sym2CLM b hb (s + 2)).comp H1 + (kerrF2OmegaCLM b hb (s + 2)).comp om_in
  let S2 := (unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp F2_tot
  let projL2 := (retractEvenL2CLM s).comp (evenRetractCLM s)
  let out1 := (-1 / 2 : ℝ) • (projL2.comp ((divDivKillingH s).comp S2))
  let out2 := (-1 / 2 : ℝ) • (projL2.comp ((curlDivKillingH s).comp S2))
  let out3 := (-1 / 2 : ℝ) • ((evenRetractCLM (s + 2)).comp ((unifPushTraceCLM b hb (s + 2)).comp F2_tot))
  (out1.prod out2).prod out3

/-- **Operator 1 (`subextremalPSubCLM`)**:
Global continuous linear 4th-order incoming-Bianchi / Teukolsky–Starobinsky collar operator
`(SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] (SphereEvenL2H s × SphereEvenL2H s)`
across all `b ∈ (-1, 1)`. -/
def subextremalPSubCLM (b : ℝ) (hb : |b| < 1) (s : ℕ) :
    (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ]
      (SphereEvenL2H s × SphereEvenL2H s) :=
  let fst_u1 : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] SphereH (s + 8) :=
    (SphereEvenSubmodule (s + 8)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _))
  let snd_u2 : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] SphereH (s + 8) :=
    (SphereEvenSubmodule (s + 8)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))
  let W0 := (roundSpin2SynthH (s + 6)).comp (fst_u1.prod snd_u2)
  let H2 := (unifPullSym2CLM b hb (s + 6)).comp W0
  let F5 := (kerrF5CLM b hb (s + 2)).comp H2
  let S5 := (unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp F5
  let projL2 := (retractEvenL2CLM s).comp (evenRetractCLM s)
  let out1 := (1 / 2 : ℝ) • (projL2.comp ((divDivKillingH s).comp S5))
  let out2 := (-1 / 2 : ℝ) • (projL2.comp ((curlDivKillingH s).comp S5))
  out1.prod out2

/-! #### 4. Smooth Chart Evaluation Theorems & Sobolev Inclusion Commutation -/
private lemma kerrSlot2_comp_incl {s r : ℕ} (hrs : r ≤ s)
    (C : Fin 3 → Fin 3 → Bool → Fin 6 → Pt2 → ℝ)
    (hC : ∀ a₁ d₁ c l, ContDiffOn ℝ smoothOrder (C a₁ d₁ c l) (stereoDisk2 4))
    (T : Sym2KillingH (s + 2)) :
    (∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      extendChartDiffOpCLM 2 6 r (C a₁ d₁) (hC a₁ d₁) dirs2 dirs2_length_le
        (sphereIncl (s + 2) (r + 2) (by omega) (T a₁ d₁))) =
    sphereIncl s r hrs (∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
      extendChartDiffOpCLM 2 6 s (C a₁ d₁) (hC a₁ d₁) dirs2 dirs2_length_le (T a₁ d₁)) := by
  rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ => ?_
  exact congrFun (congrArg DFunLike.coe
    (extendChartDiffOpCLM_comp_sphereIncl 2 6 s r hrs (C a₁ d₁) (hC a₁ d₁) dirs2 dirs2_length_le))
    (T a₁ d₁)

private lemma kerrLiftedCLMs_comp_incl_part1 (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (kerrF2Sym2CLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF2Sym2CLM b hb s) ∧
    (kerrF2OmegaCLM b hb r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF2OmegaCLM b hb s) ∧
    (kerrKFullCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrKFullCLM b hb s) ∧
    (kerrW1RawCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (kerrW1RawCLM b hb s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext T a₂ d₂
    exact kerrSlot2_comp_incl hrs (fun a₁ d₁ => kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂)
      (fun a₁ d₁ c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1) T
  · ext u a₂ d₂
    exact congrFun (congrArg DFunLike.coe
      (extendChartDiffOpCLM_comp_sphereIncl 2 6 s r hrs (kerrF2OmegaCoeff b hb a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).1) dirs2 dirs2_length_le)) u
  · ext T a₂ d₂
    exact kerrSlot2_comp_incl hrs (fun a₁ d₁ => kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂)
      (fun a₁ d₁ c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1) T
  · ext T
    exact kerrSlot2_comp_incl hrs (fun a₁ d₁ => kerrW1RawSlotCoeff b hb a₁ d₁)
      (fun a₁ d₁ c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ 0 0 c l).2.2.1) T

private lemma kerrLiftedCLMs_comp_incl_part2 (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (kerrBSubKOnlyCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrBSubKOnlyCLM b hb s) ∧
    (kerrBSubW1CLM b hb r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrBSubW1CLM b hb s) ∧
    (kerrRSub3CLM b hb r).comp (sym2KillingIncl (s + 4) (r + 4) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrRSub3CLM b hb s) := by
  refine ⟨?_, ?_, ?_⟩
  · ext T a₂ d₂
    exact kerrSlot2_comp_incl hrs (fun a₁ d₁ => kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂)
      (fun a₁ d₁ c l => ((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.2.2) T
  · ext u a₂ d₂
    exact congrFun (congrArg DFunLike.coe
      (extendChartDiffOpCLM_comp_sphereIncl 2 6 s r hrs (kerrBSubW1Coeff b hb a₂ d₂)
        (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).2) dirs2 dirs2_length_le)) u
  · ext T a₂ d₂
    unfold kerrRSub3CLM
    simp only [ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, _root_.sum_apply,
      projKillingMatCLM_apply, sym2KillingIncl_apply, map_sum]
    refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun d₁ _ =>
      congrFun (congrArg DFunLike.coe
        (extendChartDiffOpCLM_comp_sphereIncl 4 10 s r hrs (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂)
          (fun c l => (contDiffOn_kerrSlotCoeffs b hb).2.2 a₁ d₁ a₂ d₂ c l) dirs3 _)) (T a₁ d₁)

lemma kerrLiftedCLMs_comp_incl (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (kerrF2Sym2CLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF2Sym2CLM b hb s) ∧
    (kerrF2OmegaCLM b hb r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF2OmegaCLM b hb s) ∧
    (kerrKFullCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrKFullCLM b hb s) ∧
    (kerrW1RawCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (kerrW1RawCLM b hb s) ∧
    (kerrBSubKOnlyCLM b hb r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrBSubKOnlyCLM b hb s) ∧
    (kerrBSubW1CLM b hb r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrBSubW1CLM b hb s) ∧
    (kerrRSub3CLM b hb r).comp (sym2KillingIncl (s + 4) (r + 4) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrRSub3CLM b hb s) ∧
    (kerrF5CLM b hb r).comp (sym2KillingIncl (s + 4) (r + 4) (by omega)) =
      (sym2KillingIncl s r hrs).comp (kerrF5CLM b hb s) := by
  obtain ⟨h1, h2, h3, h4⟩ := kerrLiftedCLMs_comp_incl_part1 b hb s r hrs
  obtain ⟨h5, h6, h7⟩ := kerrLiftedCLMs_comp_incl_part2 b hb s r hrs
  obtain ⟨_, _, h3', h4'⟩ := kerrLiftedCLMs_comp_incl_part1 b hb (s + 2) (r + 2) (by omega)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, ?_⟩
  unfold kerrF5CLM
  have cK := congrArg (fun L => (kerrBSubKOnlyCLM b hb r).comp L) h3'
  have cW := congrArg (fun L => (kerrBSubW1CLM b hb r).comp L) h4'
  ext T a₂ d₂
  simp only [Pi.add_apply, _root_.add_apply, ContinuousLinearMap.comp_apply, sym2KillingIncl_apply, map_add]
  have e1 := congrFun (congrFun (congrArg DFunLike.coe cK) T) a₂ |> fun h => congrFun h d₂
  have e1' := congrFun (congrFun (congrArg DFunLike.coe h5) (kerrKFullCLM b hb (s + 2) T)) a₂
    |> fun h => congrFun h d₂
  have e2 := congrFun (congrFun (congrArg DFunLike.coe cW) T) a₂ |> fun h => congrFun h d₂
  have e2' := congrFun (congrFun (congrArg DFunLike.coe h6) (kerrW1RawCLM b hb (s + 2) T)) a₂
    |> fun h => congrFun h d₂
  have e3 := congrFun (congrFun (congrArg DFunLike.coe h7) T) a₂ |> fun h => congrFun h d₂
  dsimp at e1 e1' e2 e2' e3
  rw [e1, e1', e2, e2', e3]

private lemma killingChartOfPlanar_add (c : Bool) (A0 A1 A2 B0 B1 B2 : Pt2 → ℝ)
    (a₂ d₂ : Fin 3) (p : Pt2) :
    killingChartOfPlanar c (fun q => A0 q + B0 q) (fun q => A1 q + B1 q)
        (fun q => A2 q + B2 q) a₂ d₂ p =
      killingChartOfPlanar c A0 A1 A2 a₂ d₂ p + killingChartOfPlanar c B0 B1 B2 a₂ d₂ p := by
  unfold killingChartOfPlanar; ring

private lemma killingChartOfPlanar_const_mul (c : Bool) (r : ℝ) (A0 A1 A2 : Pt2 → ℝ)
    (a₂ d₂ : Fin 3) (p : Pt2) :
    killingChartOfPlanar c (fun q => r * A0 q) (fun q => r * A1 q)
        (fun q => r * A2 q) a₂ d₂ p =
      r * killingChartOfPlanar c A0 A1 A2 a₂ d₂ p := by
  unfold killingChartOfPlanar; ring

private lemma killingChartOfPlanar_zero (c : Bool) (a₂ d₂ : Fin 3) (p : Pt2) :
    killingChartOfPlanar c (fun _ => 0) (fun _ => 0) (fun _ => 0) a₂ d₂ p = 0 := by
  unfold killingChartOfPlanar; ring
private lemma kerrPlanarOps_stereoTransition2 (b : ℝ) (hb : |b| < 1)
    (S : Sym2KillingL) {p : Pt2} (h14 : (1 / 4 : ℝ) < normSq2 p) (hp4 : normSq2 p < 4) :
    let S22 := fun c => planar22OfKilling c (fun a d => (S a d).chart c)
    let S23 := fun c => planar23OfKilling c (fun a d => (S a d).chart c)
    let S33 := fun c => planar33OfKilling c (fun a d => (S a d).chart c)
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrF2Sym2Pointwise b hb false (S22 false) (S23 false) (S33 false) 0)
        (kerrF2Sym2Pointwise b hb false (S22 false) (S23 false) (S33 false) 1)
        (kerrF2Sym2Pointwise b hb false (S22 false) (S23 false) (S33 false) 2) a₂ d₂
        (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrF2Sym2Pointwise b hb true (S22 true) (S23 true) (S33 true) 0)
        (kerrF2Sym2Pointwise b hb true (S22 true) (S23 true) (S33 true) 1)
        (kerrF2Sym2Pointwise b hb true (S22 true) (S23 true) (S33 true) 2) a₂ d₂ p) ∧
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrKFullPointwise b hb false (S22 false) (S23 false) (S33 false) 0)
        (kerrKFullPointwise b hb false (S22 false) (S23 false) (S33 false) 1)
        (kerrKFullPointwise b hb false (S22 false) (S23 false) (S33 false) 2) a₂ d₂
        (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrKFullPointwise b hb true (S22 true) (S23 true) (S33 true) 0)
        (kerrKFullPointwise b hb true (S22 true) (S23 true) (S33 true) 1)
        (kerrKFullPointwise b hb true (S22 true) (S23 true) (S33 true) 2) a₂ d₂ p) ∧
    (kerrW1RawPointwise b hb false (S22 false) (S23 false) (S33 false) (stereoTransition2 p) =
      kerrW1RawPointwise b hb true (S22 true) (S23 true) (S33 true) p) ∧
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrBSubKOnlyPointwise b hb false (S22 false) (S23 false) (S33 false) 0)
        (kerrBSubKOnlyPointwise b hb false (S22 false) (S23 false) (S33 false) 1)
        (kerrBSubKOnlyPointwise b hb false (S22 false) (S23 false) (S33 false) 2) a₂ d₂
        (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrBSubKOnlyPointwise b hb true (S22 true) (S23 true) (S33 true) 0)
        (kerrBSubKOnlyPointwise b hb true (S22 true) (S23 true) (S33 true) 1)
        (kerrBSubKOnlyPointwise b hb true (S22 true) (S23 true) (S33 true) 2) a₂ d₂ p) ∧
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrRSub3Pointwise b hb false (S22 false) (S23 false) (S33 false) 0)
        (kerrRSub3Pointwise b hb false (S22 false) (S23 false) (S33 false) 1)
        (kerrRSub3Pointwise b hb false (S22 false) (S23 false) (S33 false) 2) a₂ d₂
        (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrRSub3Pointwise b hb true (S22 true) (S23 true) (S33 true) 0)
        (kerrRSub3Pointwise b hb true (S22 true) (S23 true) (S33 true) 1)
        (kerrRSub3Pointwise b hb true (S22 true) (S23 true) (S33 true) 2) a₂ d₂ p) := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have hp_ne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
  have hS_cd : ∀ c : Bool,
      ContDiff ℝ smoothOrder (planar22OfKilling c (fun a d => (S a d).chart c)) ∧
      ContDiff ℝ smoothOrder (planar23OfKilling c (fun a d => (S a d).chart c)) ∧
      ContDiff ℝ smoothOrder (planar33OfKilling c (fun a d => (S a d).chart c)) := fun c => by
    have heq := sym2KillingL_eq_sum_single S c
    have e1 : planar22OfKilling c (fun a d => (S a d).chart c) =
        fun q => ∑ a₁ : Fin 3, ∑ d₁ : Fin 3, slotPlanar22 c a₁ d₁ q * (S a₁ d₁).chart c q :=
      funext fun q => (heq q).1
    have e2 : planar23OfKilling c (fun a d => (S a d).chart c) =
        fun q => ∑ a₁ : Fin 3, ∑ d₁ : Fin 3, slotPlanar23 c a₁ d₁ q * (S a₁ d₁).chart c q :=
      funext fun q => (heq q).2.1
    have e3 : planar33OfKilling c (fun a d => (S a d).chart c) =
        fun q => ∑ a₁ : Fin 3, ∑ d₁ : Fin 3, slotPlanar33 c a₁ d₁ q * (S a₁ d₁).chart c q :=
      funext fun q => (heq q).2.2
    rw [e1, e2, e3]
    exact ⟨ContDiff.sum fun a₁ _ => ContDiff.sum fun d₁ _ =>
        (contDiff_slotPlanar c a₁ d₁).1.mul ((S a₁ d₁).smooth c),
      ContDiff.sum fun a₁ _ => ContDiff.sum fun d₁ _ =>
        (contDiff_slotPlanar c a₁ d₁).2.1.mul ((S a₁ d₁).smooth c),
      ContDiff.sum fun a₁ _ => ContDiff.sum fun d₁ _ =>
        (contDiff_slotPlanar c a₁ d₁).2.2.mul ((S a₁ d₁).smooth c)⟩
  have hsl_Wa : slicePt4 p ∈ Wa :=
    ⟨(slicePt4_mem_cylH4_of_disk4 hp4).2, by simpa [slicePt4, normSq2] using h14⟩
  have hsl_st : stereoTransition4 (slicePt4 p) = slicePt4 (stereoTransition2 p) := by
    ext m; fin_cases m <;> simp [stereoTransition4, stereoTransition2, slicePt4, normSq2]
  have hjac_sl : ∀ {q : Pt2}, normSq2 q ≠ 0 →
      stereoJac22 (slicePt4 q) = stereoJac2D11 q ∧
      stereoJac23 (slicePt4 q) = stereoJac2D12 q ∧
      stereoJac33 (slicePt4 q) = -stereoJac2D11 q := fun _ => by
    refine ⟨by simp [stereoJac22, stereoJac2D11, slicePt4, normSq2], by simp [stereoJac23, stereoJac2D12, slicePt4, normSq2], by simp [stereoJac33, stereoJac2D11, slicePt4, normSq2]; ring⟩
  have hpul_S : ∀ z ∈ Wa,
      let q : Pt2 := (z 2, z 3)
      let sq : Pt2 := ((stereoTransition4 z) 2, (stereoTransition4 z) 3)
      sq = stereoTransition2 q ∧
      stereoJac22 z = stereoJac2D11 q ∧
      stereoJac23 z = stereoJac2D12 q ∧
      stereoJac33 z = -stereoJac2D11 q ∧
      kerrExpWeight b (-1) (stereoTransition4 z) = kerrExpWeight b (-1) z ∧
      kerrExpWeight b (-2) (stereoTransition4 z) = kerrExpWeight b (-2) z := fun z _ =>
    ⟨by ext <;> simp [stereoTransition4, stereoTransition2, normSq2],
     by simp [stereoJac22, stereoJac2D11, normSq2],
     by simp [stereoJac23, stereoJac2D12, normSq2],
     by simp [stereoJac33, stereoJac2D11, normSq2]; ring,
     by simp [kerrExpWeight, stereoTransition4],
     by simp [kerrExpWeight, stereoTransition4]⟩
  have hJqN : JetSmoothOn4 (qShearSym2InitJet b
      (planar22OfKilling true (fun a d => (S a d).chart true))
      (planar23OfKilling true (fun a d => (S a d).chart true))
      (planar33OfKilling true (fun a d => (S a d).chart true))) :=
    jetFamilySmoothOn4_qShearSym2 b (lift_sm (hS_cd true).1) (lift_sm (hS_cd true).2.1)
      (lift_sm (hS_cd true).2.2)
  have hJqS : JetSmoothOn4 (qShearSym2InitJet b
      (planar22OfKilling false (fun a d => (S a d).chart false))
      (planar23OfKilling false (fun a d => (S a d).chart false))
      (planar33OfKilling false (fun a d => (S a d).chart false))) :=
    jetFamilySmoothOn4_qShearSym2 b (lift_sm (hS_cd false).1) (lift_sm (hS_cd false).2.1)
      (lift_sm (hS_cd false).2.2)
  have heq_Jq : JetDataEqOn4 Wa
      (qShearSym2InitJet b
        (planar22OfKilling true (fun a d => (S a d).chart true))
        (planar23OfKilling true (fun a d => (S a d).chart true))
        (planar33OfKilling true (fun a d => (S a d).chart true)))
      (stereoPullbackJetData4 (qShearSym2InitJet b
        (planar22OfKilling false (fun a d => (S a d).chart false))
        (planar23OfKilling false (fun a d => (S a d).chart false))
        (planar33OfKilling false (fun a d => (S a d).chart false)))) := fun z hz => by
    have hq_ne : normSq2 ((z 2, z 3) : Pt2) ≠ 0 :=
      ne_of_gt (by simpa [normSq2] using (by linarith [hz.2] : (0 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2))
    obtain ⟨hsq, j22, j23, j33, ew1, _⟩ := hpul_S z hz
    obtain ⟨tr22, tr23, tr33⟩ := planarOfKilling_stereoTransition2 S hq_ne
    dsimp only [qShearSym2InitJet, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
      stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
    rw [hsq, j22, j23, j33, ew1, ← tr22, ← tr23, ← tr33]
    exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      rfl, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
  have h1_Jq := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJqN hJqS heq_Jq).1
  have h2_Jq := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
    (jetSmoothOn4_linStage1Step _ b hb true hJqN)
    (jetSmoothOn4_linStage1Step _ b hb false hJqS) h1_Jq).2.1 (slicePt4 p) hsl_Wa
  have hJpN : JetSmoothOn4 (pSubInitJet b
      (planar22OfKilling true (fun a d => (S a d).chart true))
      (planar23OfKilling true (fun a d => (S a d).chart true))
      (planar33OfKilling true (fun a d => (S a d).chart true))) :=
    jetFamilySmoothOn4_pSub b (lift_sm (hS_cd true).1) (lift_sm (hS_cd true).2.1)
      (lift_sm (hS_cd true).2.2)
  have hJpS : JetSmoothOn4 (pSubInitJet b
      (planar22OfKilling false (fun a d => (S a d).chart false))
      (planar23OfKilling false (fun a d => (S a d).chart false))
      (planar33OfKilling false (fun a d => (S a d).chart false))) :=
    jetFamilySmoothOn4_pSub b (lift_sm (hS_cd false).1) (lift_sm (hS_cd false).2.1)
      (lift_sm (hS_cd false).2.2)
  have heq_Jp : JetDataEqOn4 Wa
      (pSubInitJet b
        (planar22OfKilling true (fun a d => (S a d).chart true))
        (planar23OfKilling true (fun a d => (S a d).chart true))
        (planar33OfKilling true (fun a d => (S a d).chart true)))
      (stereoPullbackJetData4 (pSubInitJet b
        (planar22OfKilling false (fun a d => (S a d).chart false))
        (planar23OfKilling false (fun a d => (S a d).chart false))
        (planar33OfKilling false (fun a d => (S a d).chart false)))) := fun z hz => by
    have hq_ne : normSq2 ((z 2, z 3) : Pt2) ≠ 0 :=
      ne_of_gt (by simpa [normSq2] using (by linarith [hz.2] : (0 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2))
    obtain ⟨hsq, j22, j23, j33, _, ew2⟩ := hpul_S z hz
    obtain ⟨tr22, tr23, tr33⟩ := planarOfKilling_stereoTransition2 S hq_ne
    dsimp only [pSubInitJet, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
      stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
    rw [hsq, j22, j23, j33, ew2, ← tr22, ← tr23, ← tr33]
    exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      rfl, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
  have hp1N := jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb true hJpN
  have hp1S := jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb false hJpS
  have heq_p1 := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hJpN hJpS heq_Jp).1
  have hp2N := jetSmoothOn4_linStage2Step b hb true hp1N
  have hp2S := jetSmoothOn4_linStage2Step b hb false hp1S
  have heq_p2 := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hp1N hp1S heq_p1).2.2.1
  have hp3N := jetSmoothOn4_linStage3Step b hb true hp2N
  have hp3S := jetSmoothOn4_linStage3Step b hb false hp2S
  have heq_p3 := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hp2N hp2S heq_p2).2.2.2.1
  have hp4N := jetSmoothOn4_linStage4Step b hb true hp3N
  have hp4S := jetSmoothOn4_linStage4Step b hb false hp3S
  have heq_p4 := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hp3N hp3S heq_p3).2.2.2.2.1
  have h5_Jp := (linStages_stereoPullback_on (-2 * unitKerrKappa b) b hb hp4N hp4S heq_p4).2.2.2.2.2
    (slicePt4 p) hsl_Wa
  have hBK_pull : ∀ {K0N K1N K2N K0S K1S K2S : Pt2 → ℝ},
      ContDiffOn ℝ smoothOrder K0N (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K1N (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K2N (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K0S (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K1S (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder K2S (stereoDisk2 4) →
      (∀ z ∈ Wa,
        let q : Pt2 := (z 2, z 3)
        let sq := stereoTransition2 q
        K0N q = (stereoJac2D11 q) ^ 2 * K0S sq + 2 * stereoJac2D11 q * stereoJac2D12 q * K1S sq +
          (stereoJac2D12 q) ^ 2 * K2S sq ∧
        K1N q = stereoJac2D11 q * stereoJac2D12 q * K0S sq +
          ((stereoJac2D12 q) ^ 2 - (stereoJac2D11 q) ^ 2) * K1S sq -
          stereoJac2D11 q * stereoJac2D12 q * K2S sq ∧
        K2N q = (stereoJac2D12 q) ^ 2 * K0S sq - 2 * stereoJac2D11 q * stereoJac2D12 q * K1S sq +
          (stereoJac2D11 q) ^ 2 * K2S sq) →
      kerrBSubKOnlyPointwise b hb true K0N K1N K2N 0 p =
        (stereoJac2D11 p) ^ 2 * kerrBSubKOnlyPointwise b hb false K0S K1S K2S 0 (stereoTransition2 p) +
        2 * stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 1 (stereoTransition2 p) +
        (stereoJac2D12 p) ^ 2 * kerrBSubKOnlyPointwise b hb false K0S K1S K2S 2 (stereoTransition2 p) ∧
      kerrBSubKOnlyPointwise b hb true K0N K1N K2N 1 p =
        stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 0 (stereoTransition2 p) +
        ((stereoJac2D12 p) ^ 2 - (stereoJac2D11 p) ^ 2) *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 1 (stereoTransition2 p) -
        stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 2 (stereoTransition2 p) ∧
      kerrBSubKOnlyPointwise b hb true K0N K1N K2N 2 p =
        (stereoJac2D12 p) ^ 2 * kerrBSubKOnlyPointwise b hb false K0S K1S K2S 0 (stereoTransition2 p) -
        2 * stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubKOnlyPointwise b hb false K0S K1S K2S 1 (stereoTransition2 p) +
        (stereoJac2D11 p) ^ 2 * kerrBSubKOnlyPointwise b hb false K0S K1S K2S 2 (stereoTransition2 p) := by
    intro K0N K1N K2N K0S K1S K2S c0N c1N c2N c0S c1S c2S hKtr
    have lo : ∀ {F : Pt2 → ℝ}, ContDiffOn ℝ smoothOrder F (stereoDisk2 4) →
        ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F q.2) (Set.univ ×ˢ stereoDisk2 4) :=
      fun hF => hF.comp contDiff_snd.contDiffOn fun _ hq => hq.2
    have hJKN := jetFamilySmoothOn4_pSubKOnly_on b (F22 := fun _ q => K0N q) (F23 := fun _ q => K1N q) (F33 := fun _ q => K2N q) (lo c0N) (lo c1N) (lo c2N)
    have hJKS := jetFamilySmoothOn4_pSubKOnly_on b (F22 := fun _ q => K0S q) (F23 := fun _ q => K1S q) (F33 := fun _ q => K2S q) (lo c0S) (lo c1S) (lo c2S)
    have heq_JK : JetDataEqOn4 Wa (pSubKOnlyJet3 b K0N K1N K2N)
        (stereoPullbackJetData4 (pSubKOnlyJet3 b K0S K1S K2S)) := fun z hz => by
      obtain ⟨hsq, j22, j23, j33, ew1, _⟩ := hpul_S z hz
      obtain ⟨t0, t1, t2⟩ := hKtr z hz
      dsimp only [pSubKOnlyJet3, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
        stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
      rw [hsq, j22, j23, j33, ew1, t0, t1, t2]
      exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
        rfl, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
    have h4 := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJKN hJKS heq_JK).2.2.2.2.1
    have h5 := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
      (jetSmoothOn4_linStage4Step b hb true hJKN)
      (jetSmoothOn4_linStage4Step b hb false hJKS) h4).2.2.2.2.2 (slicePt4 p) hsl_Wa
    obtain ⟨jp22, jp23, jp33⟩ := hjac_sl hp_ne
    unfold kerrBSubKOnlyPointwise
    rw [h5.1, h5.2.1, h5.2.2]; unfold stereoPullSym22 stereoPullSym23 stereoPullSym33
    rw [hsl_st, jp22, jp23, jp33]; exact ⟨by ring, by ring, by ring⟩
  have hBW_pull : ∀ {WN WS : Pt2 → ℝ},
      ContDiffOn ℝ smoothOrder WN (stereoDisk2 4) →
      ContDiffOn ℝ smoothOrder WS (stereoDisk2 4) →
      (∀ z ∈ Wa, WN (z 2, z 3) = WS (stereoTransition2 (z 2, z 3))) →
      kerrBSubW1Pointwise b hb true WN 0 p =
        (stereoJac2D11 p) ^ 2 * kerrBSubW1Pointwise b hb false WS 0 (stereoTransition2 p) +
        2 * stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubW1Pointwise b hb false WS 1 (stereoTransition2 p) +
        (stereoJac2D12 p) ^ 2 * kerrBSubW1Pointwise b hb false WS 2 (stereoTransition2 p) ∧
      kerrBSubW1Pointwise b hb true WN 1 p =
        stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubW1Pointwise b hb false WS 0 (stereoTransition2 p) +
        ((stereoJac2D12 p) ^ 2 - (stereoJac2D11 p) ^ 2) *
          kerrBSubW1Pointwise b hb false WS 1 (stereoTransition2 p) -
        stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubW1Pointwise b hb false WS 2 (stereoTransition2 p) ∧
      kerrBSubW1Pointwise b hb true WN 2 p =
        (stereoJac2D12 p) ^ 2 * kerrBSubW1Pointwise b hb false WS 0 (stereoTransition2 p) -
        2 * stereoJac2D11 p * stereoJac2D12 p *
          kerrBSubW1Pointwise b hb false WS 1 (stereoTransition2 p) +
        (stereoJac2D11 p) ^ 2 * kerrBSubW1Pointwise b hb false WS 2 (stereoTransition2 p) := by
    intro WN WS cWN cWS hWtr
    have lo : ∀ {F : Pt2 → ℝ}, ContDiffOn ℝ smoothOrder F (stereoDisk2 4) →
        ContDiffOn ℝ smoothOrder (fun q : Pt2 × Pt2 => F q.2) (Set.univ ×ˢ stereoDisk2 4) :=
      fun hF => hF.comp contDiff_snd.contDiffOn fun _ hq => hq.2
    have hJWN := jetFamilySmoothOn4_pSubW1Only_on b (FW := fun _ q => WN q) (lo cWN)
    have hJWS := jetFamilySmoothOn4_pSubW1Only_on b (FW := fun _ q => WS q) (lo cWS)
    have heq_JW : JetDataEqOn4 Wa (pSubW1OnlyJet3 b WN)
        (stereoPullbackJetData4 (pSubW1OnlyJet3 b WS)) := fun z hz => by
      obtain ⟨hsq, _, _, _, ew1, _⟩ := hpul_S z hz
      dsimp only [pSubW1OnlyJet3, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
        stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
      rw [hsq, ew1, hWtr z hz]
      exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
        by ring, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
    have h4 := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJWN hJWS heq_JW).2.2.2.2.1
    have h5 := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
      (jetSmoothOn4_linStage4Step b hb true hJWN)
      (jetSmoothOn4_linStage4Step b hb false hJWS) h4).2.2.2.2.2 (slicePt4 p) hsl_Wa
    obtain ⟨jp22, jp23, jp33⟩ := hjac_sl hp_ne
    unfold kerrBSubW1Pointwise
    rw [h5.1, h5.2.1, h5.2.2]; unfold stereoPullSym22 stereoPullSym23 stereoPullSym33
    rw [hsl_st, jp22, jp23, jp33]; exact ⟨by ring, by ring, by ring⟩
  obtain ⟨jp22, jp23, jp33⟩ := hjac_sl hp_ne
  have hK_tr_all : ∀ q : Pt2, (1 / 4 : ℝ) < normSq2 q → normSq2 q < 4 →
      let sq := stereoTransition2 q
      kerrKFullPointwise b hb true (planar22OfKilling true (fun a d => (S a d).chart true))
          (planar23OfKilling true (fun a d => (S a d).chart true))
          (planar33OfKilling true (fun a d => (S a d).chart true)) 0 q =
        (stereoJac2D11 q) ^ 2 *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 0 sq +
        2 * stereoJac2D11 q * stereoJac2D12 q *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 1 sq +
        (stereoJac2D12 q) ^ 2 *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 2 sq ∧
      kerrKFullPointwise b hb true (planar22OfKilling true (fun a d => (S a d).chart true))
          (planar23OfKilling true (fun a d => (S a d).chart true))
          (planar33OfKilling true (fun a d => (S a d).chart true)) 1 q =
        stereoJac2D11 q * stereoJac2D12 q *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 0 sq +
        ((stereoJac2D12 q) ^ 2 - (stereoJac2D11 q) ^ 2) *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 1 sq -
        stereoJac2D11 q * stereoJac2D12 q *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 2 sq ∧
      kerrKFullPointwise b hb true (planar22OfKilling true (fun a d => (S a d).chart true))
          (planar23OfKilling true (fun a d => (S a d).chart true))
          (planar33OfKilling true (fun a d => (S a d).chart true)) 2 q =
        (stereoJac2D12 q) ^ 2 *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 0 sq -
        2 * stereoJac2D11 q * stereoJac2D12 q *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 1 sq +
        (stereoJac2D11 q) ^ 2 *
          kerrKFullPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
            (planar23OfKilling false (fun a d => (S a d).chart false))
            (planar33OfKilling false (fun a d => (S a d).chart false)) 2 sq ∧
      kerrW1RawPointwise b hb true (planar22OfKilling true (fun a d => (S a d).chart true))
          (planar23OfKilling true (fun a d => (S a d).chart true))
          (planar33OfKilling true (fun a d => (S a d).chart true)) q =
        kerrW1RawPointwise b hb false (planar22OfKilling false (fun a d => (S a d).chart false))
          (planar23OfKilling false (fun a d => (S a d).chart false))
          (planar33OfKilling false (fun a d => (S a d).chart false)) sq := by
    intro q hq1 hq4
    have hq_ne : normSq2 q ≠ 0 := ne_of_gt (by linarith)
    have hq_Wa : slicePt4 q ∈ Wa :=
      ⟨(slicePt4_mem_cylH4_of_disk4 hq4).2, by simpa [slicePt4, normSq2] using hq1⟩
    have hq_st : stereoTransition4 (slicePt4 q) = slicePt4 (stereoTransition2 q) := by
      ext m; fin_cases m <;> simp [stereoTransition4, stereoTransition2, slicePt4, normSq2]
    obtain ⟨jq22, jq23, jq33⟩ := hjac_sl hq_ne
    obtain ⟨_, _, _, _, _, _, ek0, ek1, ek2, _⟩ := heq_p2 (slicePt4 q) hq_Wa
    obtain ⟨_, _, _, _, _, _, _, _, _, ew1, _⟩ := heq_p3 (slicePt4 q) hq_Wa
    dsimp only [stereoPullbackJetData4, stereoPullSym22, stereoPullSym23, stereoPullSym33] at ek0 ek1 ek2 ew1
    simp only [hq_st, jq22, jq23, jq33] at ek0 ek1 ek2 ew1
    exact ⟨by simpa only [kerrKFullPointwise] using ek0.trans (by ring),
           by simpa only [kerrKFullPointwise] using ek1.trans (by ring),
           by simpa only [kerrKFullPointwise] using ek2.trans (by ring),
           by simpa only [kerrW1RawPointwise] using ew1⟩
  obtain ⟨_, hKN_cd, hWN_cd, _, _⟩ :=
    (contDiffOn_uncurry_kerrPlanarOps b hb true).1
      (lift_sm (hS_cd true).1) (lift_sm (hS_cd true).2.1) (lift_sm (hS_cd true).2.2)
  obtain ⟨_, hKS_cd, hWS_cd, _, _⟩ :=
    (contDiffOn_uncurry_kerrPlanarOps b hb false).1
      (lift_sm (hS_cd false).1) (lift_sm (hS_cd false).2.1) (lift_sm (hS_cd false).2.2)
  have hBK_S := hBK_pull
    (hS_cd true).1.contDiffOn (hS_cd true).2.1.contDiffOn (hS_cd true).2.2.contDiffOn
    (hS_cd false).1.contDiffOn (hS_cd false).2.1.contDiffOn (hS_cd false).2.2.contDiffOn
    fun z hz => by
      have hq_ne : normSq2 ((z 2, z 3) : Pt2) ≠ 0 :=
        ne_of_gt (by simpa [normSq2] using (by linarith [hz.2] : (0 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2))
      obtain ⟨t0, t1, t2⟩ := planarOfKilling_stereoTransition2 S hq_ne
      exact ⟨t0.symm, t1.symm, t2.symm⟩
  have hBK_K := hBK_pull (hKN_cd 0).2 (hKN_cd 1).2 (hKN_cd 2).2
    (hKS_cd 0).2 (hKS_cd 1).2 (hKS_cd 2).2
    fun z hz => by
      have hq := hK_tr_all (z 2, z 3) (by simpa [normSq2] using hz.2)
        (by simpa [stereoDisk2, normSq2] using hz.1.2)
      exact ⟨hq.1, hq.2.1, hq.2.2.1⟩
  have hBW_W := hBW_pull hWN_cd.2 hWS_cd.2 fun z hz =>
    (hK_tr_all (z 2, z 3) (by simpa [normSq2] using hz.2)
      (by simpa [stereoDisk2, normSq2] using hz.1.2)).2.2.2
  refine ⟨fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrF2Sym2Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 0)
      (fun c => kerrF2Sym2Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 1)
      (fun c => kerrF2Sym2Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 2) a₂ d₂ hp_ne ?_ ?_ ?_,
    fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrKFullPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 0)
      (fun c => kerrKFullPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 1)
      (fun c => kerrKFullPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 2) a₂ d₂ hp_ne
      (hK_tr_all p h14 hp4).1 (hK_tr_all p h14 hp4).2.1 (hK_tr_all p h14 hp4).2.2.1,
    (hK_tr_all p h14 hp4).2.2.2.symm,
    fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrBSubKOnlyPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 0)
      (fun c => kerrBSubKOnlyPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 1)
      (fun c => kerrBSubKOnlyPointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 2) a₂ d₂ hp_ne
      hBK_S.1 hBK_S.2.1 hBK_S.2.2,
    fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrRSub3Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 0)
      (fun c => kerrRSub3Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 1)
      (fun c => kerrRSub3Pointwise b hb c (planar22OfKilling c (fun a d => (S a d).chart c))
        (planar23OfKilling c (fun a d => (S a d).chart c))
        (planar33OfKilling c (fun a d => (S a d).chart c)) 2) a₂ d₂ hp_ne ?_ ?_ ?_⟩
  · unfold kerrF2Sym2Pointwise; rw [h2_Jq.1]; unfold stereoPullSym22; rw [hsl_st, jp22, jp23]
  · unfold kerrF2Sym2Pointwise; rw [h2_Jq.2.1]; unfold stereoPullSym23; rw [hsl_st, jp22, jp23, jp33]; try ring
  · unfold kerrF2Sym2Pointwise; rw [h2_Jq.2.2]; unfold stereoPullSym33; rw [hsl_st, jp23, jp33]; try ring
  · unfold kerrRSub3Pointwise kerrF5Pointwise; rw [h5_Jp.1, hBK_K.1, hBW_W.1]
    unfold stereoPullSym22; rw [hsl_st, jp22, jp23]; try ring
  · unfold kerrRSub3Pointwise kerrF5Pointwise; rw [h5_Jp.2.1, hBK_K.2.1, hBW_W.2.1]
    unfold stereoPullSym23; rw [hsl_st, jp22, jp23, jp33]; try ring
  · unfold kerrRSub3Pointwise kerrF5Pointwise; rw [h5_Jp.2.2, hBK_K.2.2, hBW_W.2.2]
    unfold stereoPullSym33; rw [hsl_st, jp23, jp33]; try ring

private lemma kerrScalarOps_stereoTransition2 (b : ℝ) (hb : |b| < 1)
    (om : SmoothSphereFn) {p : Pt2} (h14 : (1 / 4 : ℝ) < normSq2 p) (hp4 : normSq2 p < 4) :
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrF2OmegaPointwise b hb false (om.chart false) 0)
        (kerrF2OmegaPointwise b hb false (om.chart false) 1)
        (kerrF2OmegaPointwise b hb false (om.chart false) 2) a₂ d₂ (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrF2OmegaPointwise b hb true (om.chart true) 0)
        (kerrF2OmegaPointwise b hb true (om.chart true) 1)
        (kerrF2OmegaPointwise b hb true (om.chart true) 2) a₂ d₂ p) ∧
    (∀ a₂ d₂ : Fin 3,
      killingChartOfPlanar false
        (kerrBSubW1Pointwise b hb false (om.chart false) 0)
        (kerrBSubW1Pointwise b hb false (om.chart false) 1)
        (kerrBSubW1Pointwise b hb false (om.chart false) 2) a₂ d₂ (stereoTransition2 p) =
      killingChartOfPlanar true
        (kerrBSubW1Pointwise b hb true (om.chart true) 0)
        (kerrBSubW1Pointwise b hb true (om.chart true) 1)
        (kerrBSubW1Pointwise b hb true (om.chart true) 2) a₂ d₂ p) := by
  let Wa := annulusCylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) (1 / 4 : ℝ)
  have lift_sm : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H →
      ContDiff ℝ smoothOrder (Function.uncurry fun (_ : Pt2) (q : Pt2) => H q) :=
    fun hH => hH.comp contDiff_snd
  have hp_ne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
  have hsl_Wa : slicePt4 p ∈ Wa :=
    ⟨(slicePt4_mem_cylH4_of_disk4 hp4).2, by simpa [slicePt4, normSq2] using h14⟩
  have hsl_st : stereoTransition4 (slicePt4 p) = slicePt4 (stereoTransition2 p) := by
    ext m; fin_cases m <;> simp [stereoTransition4, stereoTransition2, slicePt4, normSq2]
  have jp22 : stereoJac22 (slicePt4 p) = stereoJac2D11 p := by
    simp [stereoJac22, stereoJac2D11, slicePt4, normSq2]
  have jp23 : stereoJac23 (slicePt4 p) = stereoJac2D12 p := by
    simp [stereoJac23, stereoJac2D12, slicePt4, normSq2]
  have jp33 : stereoJac33 (slicePt4 p) = -stereoJac2D11 p := by
    simp [stereoJac33, stereoJac2D11, slicePt4, normSq2]; ring
  have hom_tr : ∀ z ∈ Wa,
      om.chart false ((stereoTransition4 z) 2, (stereoTransition4 z) 3) = om.chart true (z 2, z 3) := by
    intro z hz
    have hsq : ((stereoTransition4 z) 2, (stereoTransition4 z) 3) = stereoTransition2 (z 2, z 3) := by
      ext <;> simp [stereoTransition4, stereoTransition2, normSq2]
    rw [hsq]
    exact om.transition (z 2, z 3)
      (ne_of_gt (by simpa [normSq2] using (by linarith [hz.2] : (0 : ℝ) < (z 2) ^ 2 + (z 3) ^ 2)))
  have hJomN := jetFamilySmoothOn4_qShearOmega b (lift_sm (om.smooth true))
  have hJomS := jetFamilySmoothOn4_qShearOmega b (lift_sm (om.smooth false))
  have heq_Jom : JetDataEqOn4 Wa (qShearOmegaInitJet b (om.chart true))
      (stereoPullbackJetData4 (qShearOmegaInitJet b (om.chart false))) := fun z hz => by
    dsimp only [qShearOmegaInitJet, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
      stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
    rw [hom_tr z hz, show kerrExpWeight b (-1 / 2) (stereoTransition4 z) = kerrExpWeight b (-1 / 2) z
      by simp [kerrExpWeight, stereoTransition4]]
    exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      rfl, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
  have h1_om := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJomN hJomS heq_Jom).1
  have h2_om := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
    (jetSmoothOn4_linStage1Step _ b hb true hJomN)
    (jetSmoothOn4_linStage1Step _ b hb false hJomS) h1_om).2.1 (slicePt4 p) hsl_Wa
  have hJWN := jetFamilySmoothOn4_pSubW1Only b (lift_sm (om.smooth true))
  have hJWS := jetFamilySmoothOn4_pSubW1Only b (lift_sm (om.smooth false))
  have heq_JW : JetDataEqOn4 Wa (pSubW1OnlyJet3 b (om.chart true))
      (stereoPullbackJetData4 (pSubW1OnlyJet3 b (om.chart false))) := fun z hz => by
    dsimp only [pSubW1OnlyJet3, stereoPullbackJetData4, stereoPullSym22, stereoPullSym23,
      stereoPullSym33, stereoPullVec2, stereoPullVec3, zeroJetData4]
    rw [hom_tr z hz, show kerrExpWeight b (-1) (stereoTransition4 z) = kerrExpWeight b (-1) z
      by simp [kerrExpWeight, stereoTransition4]]
    exact ⟨rfl, by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
      by ring, by ring, by ring, by ring, by ring, by ring, rfl, by ring, by ring, rfl⟩
  have h4_W := (linStages_stereoPullback_on (-unitKerrKappa b) b hb hJWN hJWS heq_JW).2.2.2.2.1
  have h5_W := (linStages_stereoPullback_on (-unitKerrKappa b) b hb
    (jetSmoothOn4_linStage4Step b hb true hJWN)
    (jetSmoothOn4_linStage4Step b hb false hJWS) h4_W).2.2.2.2.2 (slicePt4 p) hsl_Wa
  refine ⟨fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrF2OmegaPointwise b hb c (om.chart c) 0)
      (fun c => kerrF2OmegaPointwise b hb c (om.chart c) 1)
      (fun c => kerrF2OmegaPointwise b hb c (om.chart c) 2) a₂ d₂ hp_ne ?_ ?_ ?_,
    fun a₂ d₂ => killingChartOfPlanar_stereoTransition2
      (fun c => kerrBSubW1Pointwise b hb c (om.chart c) 0)
      (fun c => kerrBSubW1Pointwise b hb c (om.chart c) 1)
      (fun c => kerrBSubW1Pointwise b hb c (om.chart c) 2) a₂ d₂ hp_ne ?_ ?_ ?_⟩
  · unfold kerrF2OmegaPointwise; rw [h2_om.1]; unfold stereoPullSym22; rw [hsl_st, jp22, jp23]
  · unfold kerrF2OmegaPointwise; rw [h2_om.2.1]; unfold stereoPullSym23; rw [hsl_st, jp22, jp23, jp33]; try ring
  · unfold kerrF2OmegaPointwise; rw [h2_om.2.2]; unfold stereoPullSym33; rw [hsl_st, jp23, jp33]; try ring
  · unfold kerrBSubW1Pointwise; rw [h5_W.1]; unfold stereoPullSym22; rw [hsl_st, jp22, jp23]
  · unfold kerrBSubW1Pointwise; rw [h5_W.2.1]; unfold stereoPullSym23; rw [hsl_st, jp22, jp23, jp33]; try ring
  · unfold kerrBSubW1Pointwise; rw [h5_W.2.2]; unfold stereoPullSym33; rw [hsl_st, jp23, jp33]; try ring

private lemma kerrSlotCoeffs_taylor_eq (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4) :
    (∀ (a₁ d₁ : Fin 3) {g : Pt2 → ℝ} (_hg : ContDiff ℝ smoothOrder g),
      let H22 := fun q => slotPlanar22 c a₁ d₁ q * g q
      let H23 := fun q => slotPlanar23 c a₁ d₁ q * g q
      let H33 := fun q => slotPlanar33 c a₁ d₁ q * g q
      (∀ a₂ d₂ : Fin 3,
        (∑ l : Fin 6, kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
          killingChartOfPlanar c (kerrF2Sym2Pointwise b hb c H22 H23 H33 0)
            (kerrF2Sym2Pointwise b hb c H22 H23 H33 1)
            (kerrF2Sym2Pointwise b hb c H22 H23 H33 2) a₂ d₂ p₀) ∧
      (∀ a₂ d₂ : Fin 3,
        (∑ l : Fin 6, kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
          killingChartOfPlanar c (kerrKFullPointwise b hb c H22 H23 H33 0)
            (kerrKFullPointwise b hb c H22 H23 H33 1)
            (kerrKFullPointwise b hb c H22 H23 H33 2) a₂ d₂ p₀) ∧
      ((∑ l : Fin 6, kerrW1RawSlotCoeff b hb a₁ d₁ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
          kerrW1RawPointwise b hb c H22 H23 H33 p₀) ∧
      (∀ a₂ d₂ : Fin 3,
        (∑ l : Fin 6, kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
          killingChartOfPlanar c (kerrBSubKOnlyPointwise b hb c H22 H23 H33 0)
            (kerrBSubKOnlyPointwise b hb c H22 H23 H33 1)
            (kerrBSubKOnlyPointwise b hb c H22 H23 H33 2) a₂ d₂ p₀) ∧
      (∀ a₂ d₂ : Fin 3,
        (∑ l : Fin 10, kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ c l p₀ * iterPDeriv (dirs3 l) g p₀) =
          killingChartOfPlanar c (kerrRSub3Pointwise b hb c H22 H23 H33 0)
            (kerrRSub3Pointwise b hb c H22 H23 H33 1)
            (kerrRSub3Pointwise b hb c H22 H23 H33 2) a₂ d₂ p₀)) ∧
    (∀ {g : Pt2 → ℝ} (_hg : ContDiff ℝ smoothOrder g) (a₂ d₂ : Fin 3),
      (∑ l : Fin 6, kerrF2OmegaCoeff b hb a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
        killingChartOfPlanar c (kerrF2OmegaPointwise b hb c g 0)
          (kerrF2OmegaPointwise b hb c g 1) (kerrF2OmegaPointwise b hb c g 2) a₂ d₂ p₀ ∧
      (∑ l : Fin 6, kerrBSubW1Coeff b hb a₂ d₂ c l p₀ * iterPDeriv (dirs2 l) g p₀) =
        killingChartOfPlanar c (kerrBSubW1Pointwise b hb c g 0)
          (kerrBSubW1Pointwise b hb c g 1) (kerrBSubW1Pointwise b hb c g 2) a₂ d₂ p₀) := by
  have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp₀
  have hjz := kerrPlanarOps_jet_zero b hb c hp₀
  refine ⟨fun a₁ d₁ {g} hg => ?_, fun {g} hg a₂ d₂ => ?_⟩
  · obtain ⟨hs22, hs23, hs33⟩ := contDiff_slotPlanar c a₁ d₁
    have radd : ∀ (u v : Pt2 → ℝ),
        (fun q => slotPlanar22 c a₁ d₁ q * (u q + v q)) =
          (fun q => slotPlanar22 c a₁ d₁ q * u q + slotPlanar22 c a₁ d₁ q * v q) ∧
        (fun q => slotPlanar23 c a₁ d₁ q * (u q + v q)) =
          (fun q => slotPlanar23 c a₁ d₁ q * u q + slotPlanar23 c a₁ d₁ q * v q) ∧
        (fun q => slotPlanar33 c a₁ d₁ q * (u q + v q)) =
          (fun q => slotPlanar33 c a₁ d₁ q * u q + slotPlanar33 c a₁ d₁ q * v q) :=
      fun _ _ => ⟨by ext q; ring, by ext q; ring, by ext q; ring⟩
    have rsm : ∀ (a : ℝ) (u : Pt2 → ℝ),
        (fun q => slotPlanar22 c a₁ d₁ q * (a * u q)) =
          (fun q => a * (slotPlanar22 c a₁ d₁ q * u q)) ∧
        (fun q => slotPlanar23 c a₁ d₁ q * (a * u q)) =
          (fun q => a * (slotPlanar23 c a₁ d₁ q * u q)) ∧
        (fun q => slotPlanar33 c a₁ d₁ q * (a * u q)) =
          (fun q => a * (slotPlanar33 c a₁ d₁ q * u q)) :=
      fun _ _ => ⟨by ext q; ring, by ext q; ring, by ext q; ring⟩
    refine ⟨fun a₂ d₂ => (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c
          (kerrF2Sym2Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 0)
          (kerrF2Sym2Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 1)
          (kerrF2Sym2Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 2)
          a₂ d₂ p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hv) (hs23.mul hv) (hs33.mul hv)).1
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)).2.1 a
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs33 hu hzu)).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm,
      fun a₂ d₂ => (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c
          (kerrKFullPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 0)
          (kerrKFullPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 1)
          (kerrKFullPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 2)
          a₂ d₂ p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hv) (hs23.mul hv) (hs33.mul hv)).2.2.1
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)).2.2.2.1 a
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs33 hu hzu)).2.1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm,
      (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => kerrW1RawPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
          (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          rw [r0, r1, r2]
          exact (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hv) (hs23.mul hv) (hs33.mul hv)).2.2.2.2.1)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          rw [r0, r1, r2]
          exact (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)).2.2.2.2.2.1 a)
        (fun {u} hu hzu =>
          (hjz.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs33 hu hzu)).2.2.1) hg).symm,
      fun a₂ d₂ => (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c
          (kerrBSubKOnlyPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 0)
          (kerrBSubKOnlyPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 1)
          (kerrBSubKOnlyPointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 2)
          a₂ d₂ p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i).2.2.1
              (hs22.mul hu).contDiffOn (hs23.mul hu).contDiffOn (hs33.mul hu).contDiffOn
              (hs22.mul hv).contDiffOn (hs23.mul hv).contDiffOn (hs33.mul hv).contDiffOn).1
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i).2.2.1
              (hs22.mul hu).contDiffOn (hs23.mul hu).contDiffOn (hs33.mul hu).contDiffOn
              (hs22.mul hu).contDiffOn (hs23.mul hu).contDiffOn (hs33.mul hu).contDiffOn).2 a
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs2_mul_zero hp₀ hs33 hu hzu)).2.2.2
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm,
      fun a₂ d₂ => (taylor_expand_dirs3_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c
          (kerrRSub3Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 0)
          (kerrRSub3Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 1)
          (kerrRSub3Pointwise b hb c (fun q => slotPlanar22 c a₁ d₁ q * u q)
            (fun q => slotPlanar23 c a₁ d₁ q * u q) (fun q => slotPlanar33 c a₁ d₁ q * u q) 2)
          a₂ d₂ p₀)
        (fun hu hv => by
          obtain ⟨r0, r1, r2⟩ := radd _ _
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hv) (hs23.mul hv) (hs33.mul hv)).2.2.2.2.2.2.2.2.1
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          obtain ⟨r0, r1, r2⟩ := rsm a u
          have e := (hlin.1 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)).2.2.2.2.2.2.2.2.2 a
          unfold killingChartOfPlanar; rw [r0, r1, r2, e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := hjz.2.2 (hs22.mul hu) (hs23.mul hu) (hs33.mul hu)
            (iterPDeriv_dirs3_mul_zero hp₀ hs22 hu hzu)
            (iterPDeriv_dirs3_mul_zero hp₀ hs23 hu hzu)
            (iterPDeriv_dirs3_mul_zero hp₀ hs33 hu hzu)
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm⟩
  · exact ⟨(taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c (kerrF2OmegaPointwise b hb c u 0)
          (kerrF2OmegaPointwise b hb c u 1) (kerrF2OmegaPointwise b hb c u 2) a₂ d₂ p₀)
        (fun hu hv => by
          have e := (hlin.2 hu hv).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          have e := (hlin.2 hu hu).2 a
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.2.1 hu hzu).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm,
      (taylor_expand_dirs2_of_linear_jet_zero (p₀ := p₀)
        (Op := fun u => killingChartOfPlanar c (kerrBSubW1Pointwise b hb c u 0)
          (kerrBSubW1Pointwise b hb c u 1) (kerrBSubW1Pointwise b hb c u 2) a₂ d₂ p₀)
        (fun hu hv => by
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i).2.2.2
              hu.contDiffOn hv.contDiffOn).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (fun a {u} hu => by
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp₀ i).2.2.2
              hu.contDiffOn hu.contDiffOn).2 a
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (fun {u} hu hzu => by
          have e := (hjz.2.1 hu hzu).2
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring) hg).symm⟩

/-- Finite-sum linearity helper for any 3-argument planar operator `Op` at `p₀ ∈ stereoDisk2 4`. -/
private lemma planarOp_sum_slots_eq {Op : (Pt2 → ℝ) → (Pt2 → ℝ) → (Pt2 → ℝ) → ℝ}
    (hadd : ∀ {A0 A1 A2 B0 B1 B2 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder A0 → ContDiff ℝ smoothOrder A1 → ContDiff ℝ smoothOrder A2 →
      ContDiff ℝ smoothOrder B0 → ContDiff ℝ smoothOrder B1 → ContDiff ℝ smoothOrder B2 →
      Op (fun q => A0 q + B0 q) (fun q => A1 q + B1 q) (fun q => A2 q + B2 q) =
        Op A0 A1 A2 + Op B0 B1 B2)
    (hzero : Op (fun _ => 0) (fun _ => 0) (fun _ => 0) = 0)
    (c : Bool) (T : Sym2KillingL) :
    Op (planar22OfKilling c (fun a d => (T a d).chart c))
       (planar23OfKilling c (fun a d => (T a d).chart c))
       (planar33OfKilling c (fun a d => (T a d).chart c)) =
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        Op (fun q => slotPlanar22 c a₁ d₁ q * (T a₁ d₁).chart c q)
           (fun q => slotPlanar23 c a₁ d₁ q * (T a₁ d₁).chart c q)
           (fun q => slotPlanar33 c a₁ d₁ q * (T a₁ d₁).chart c q) := by
  have heq := sym2KillingL_eq_sum_single T c
  have h0 : planar22OfKilling c (fun a d => (T a d).chart c) =
      fun q => ∑ x : Fin 3 × Fin 3, slotPlanar22 c x.1 x.2 q * (T x.1 x.2).chart c q := by
    ext q; rw [(heq q).1, ← Finset.sum_product']; rfl
  have h1 : planar23OfKilling c (fun a d => (T a d).chart c) =
      fun q => ∑ x : Fin 3 × Fin 3, slotPlanar23 c x.1 x.2 q * (T x.1 x.2).chart c q := by
    ext q; rw [(heq q).2.1, ← Finset.sum_product']; rfl
  have h2 : planar33OfKilling c (fun a d => (T a d).chart c) =
      fun q => ∑ x : Fin 3 × Fin 3, slotPlanar33 c x.1 x.2 q * (T x.1 x.2).chart c q := by
    ext q; rw [(heq q).2.2, ← Finset.sum_product']; rfl
  rw [h0, h1, h2]
  have hind : ∀ (U : Finset (Fin 3 × Fin 3)),
      Op (fun q => ∑ x ∈ U, slotPlanar22 c x.1 x.2 q * (T x.1 x.2).chart c q)
         (fun q => ∑ x ∈ U, slotPlanar23 c x.1 x.2 q * (T x.1 x.2).chart c q)
         (fun q => ∑ x ∈ U, slotPlanar33 c x.1 x.2 q * (T x.1 x.2).chart c q) =
      ∑ x ∈ U, Op (fun q => slotPlanar22 c x.1 x.2 q * (T x.1 x.2).chart c q)
                  (fun q => slotPlanar23 c x.1 x.2 q * (T x.1 x.2).chart c q)
                  (fun q => slotPlanar33 c x.1 x.2 q * (T x.1 x.2).chart c q) := by
    intro U
    induction U using Finset.induction_on with
    | empty => simpa using hzero
    | @insert x U hx ih =>
      have r0 : (fun q => ∑ y ∈ insert x U, slotPlanar22 c y.1 y.2 q * (T y.1 y.2).chart c q) =
          fun q => slotPlanar22 c x.1 x.2 q * (T x.1 x.2).chart c q +
            ∑ y ∈ U, slotPlanar22 c y.1 y.2 q * (T y.1 y.2).chart c q := by
        ext q; exact Finset.sum_insert hx
      have r1 : (fun q => ∑ y ∈ insert x U, slotPlanar23 c y.1 y.2 q * (T y.1 y.2).chart c q) =
          fun q => slotPlanar23 c x.1 x.2 q * (T x.1 x.2).chart c q +
            ∑ y ∈ U, slotPlanar23 c y.1 y.2 q * (T y.1 y.2).chart c q := by
        ext q; exact Finset.sum_insert hx
      have r2 : (fun q => ∑ y ∈ insert x U, slotPlanar33 c y.1 y.2 q * (T y.1 y.2).chart c q) =
          fun q => slotPlanar33 c x.1 x.2 q * (T x.1 x.2).chart c q +
            ∑ y ∈ U, slotPlanar33 c y.1 y.2 q * (T y.1 y.2).chart c q := by
        ext q; exact Finset.sum_insert hx
      rw [r0, r1, r2, hadd
        ((contDiff_slotPlanar c x.1 x.2).1.mul ((T x.1 x.2).smooth c))
        ((contDiff_slotPlanar c x.1 x.2).2.1.mul ((T x.1 x.2).smooth c))
        ((contDiff_slotPlanar c x.1 x.2).2.2.mul ((T x.1 x.2).smooth c))
        (ContDiff.sum fun y _ => (contDiff_slotPlanar c y.1 y.2).1.mul ((T y.1 y.2).smooth c))
        (ContDiff.sum fun y _ => (contDiff_slotPlanar c y.1 y.2).2.1.mul ((T y.1 y.2).smooth c))
        (ContDiff.sum fun y _ => (contDiff_slotPlanar c y.1 y.2).2.2.mul ((T y.1 y.2).smooth c)),
        ih, Finset.sum_insert hx]
  rw [hind Finset.univ, ← Finset.sum_product']
  rfl
private lemma kerrLiftedCLMs_smooth_eval_sym2 (b : ℝ) (hb : |b| < 1) :
    ∀ (r : ℕ) (T : Sym2KillingL),
      let H22 := fun c => planar22OfKilling c (fun a d => (T a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (T a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (T a d).chart c)
      (∃ F : Sym2KillingL,
        kerrF2Sym2CLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r F ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (F a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ K : Sym2KillingL,
        kerrKFullCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r K ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (K a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ W : SmoothSphereFn,
        kerrW1RawCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSphereH r W ∧
        ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          W.chart c p = kerrW1RawPointwise b hb c (H22 c) (H23 c) (H33 c) p) ∧
      (∃ B : Sym2KillingL,
        kerrBSubKOnlyCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r B ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (B a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ R3 : Sym2KillingL,
        kerrRSub3CLM b hb r (smoothToSym2KillingH (r + 4) T) = smoothToSym2KillingH r R3 ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (R3 a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) := by
    intro r T
    -- Single-slot evaluation via `extendChartDiffOpCLM_smooth_eq_ofDiskSmooth`:
    have hsl_tr (a₁ d₁ : Fin 3) {p : Pt2} (h14 : (1 / 4 : ℝ) < normSq2 p) (hp4 : normSq2 p < 4) :=
      kerrPlanarOps_stereoTransition2 b hb (singleSym2KillingL a₁ d₁ (T a₁ d₁)) h14 hp4
    have hps_eq : ∀ (c : Bool) (a₁ d₁ : Fin 3),
        planar22OfKilling c (fun a d => (singleSym2KillingL a₁ d₁ (T a₁ d₁) a d).chart c) =
          (fun q => slotPlanar22 c a₁ d₁ q * (T a₁ d₁).chart c q) ∧
        planar23OfKilling c (fun a d => (singleSym2KillingL a₁ d₁ (T a₁ d₁) a d).chart c) =
          (fun q => slotPlanar23 c a₁ d₁ q * (T a₁ d₁).chart c q) ∧
        planar33OfKilling c (fun a d => (singleSym2KillingL a₁ d₁ (T a₁ d₁) a d).chart c) =
          (fun q => slotPlanar33 c a₁ d₁ q * (T a₁ d₁).chart c q) :=
      fun c a₁ d₁ => planarOfKilling_singleSym2KillingL c a₁ d₁ (T a₁ d₁)
    -- 1. `kerrF2Sym2CLM`:
    have htr_F2 : ∀ (a₁ d₁ a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ true l p *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).1 a₂ d₂,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).1 a₂ d₂]
      have e := (hsl_tr a₁ d₁ h14 hp4).1 a₂ d₂
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let F2_fn : Sym2KillingL := fun a₂ d₂ =>
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 6, kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂ c l p *
            iterPDeriv (dirs2 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).1).mul
              (contDiff_smooth_iterPDeriv (dirs2 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_F2 a₁ d₁ a₂ d₂)
    -- 2. `kerrKFullCLM`:
    have htr_K : ∀ (a₁ d₁ a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ true l p *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).2.1 a₂ d₂,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).2.1 a₂ d₂]
      have e := (hsl_tr a₁ d₁ h14 hp4).2.1 a₂ d₂
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let K_fn : Sym2KillingL := fun a₂ d₂ =>
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 6, kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂ c l p *
            iterPDeriv (dirs2 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.1).mul
              (contDiff_smooth_iterPDeriv (dirs2 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_K a₁ d₁ a₂ d₂)
    -- 3. `kerrW1RawCLM`:
    have htr_W : ∀ (a₁ d₁ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrW1RawSlotCoeff b hb a₁ d₁ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrW1RawSlotCoeff b hb a₁ d₁ true l p *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).2.2.1,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).2.2.1]
      have e := (hsl_tr a₁ d₁ h14 hp4).2.2.1
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let W_fn : SmoothSphereFn :=
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 6, kerrW1RawSlotCoeff b hb a₁ d₁ c l p *
            iterPDeriv (dirs2 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ 0 0 c l).2.2.1).mul
              (contDiff_smooth_iterPDeriv (dirs2 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_W a₁ d₁)
    -- 4. `kerrBSubKOnlyCLM`:
    have htr_BK : ∀ (a₁ d₁ a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ true l p *
          iterPDeriv (dirs2 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).2.2.2.1 a₂ d₂,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).2.2.2.1 a₂ d₂]
      have e := (hsl_tr a₁ d₁ h14 hp4).2.2.2.1 a₂ d₂
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let BK_fn : Sym2KillingL := fun a₂ d₂ =>
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 6, kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂ c l p *
            iterPDeriv (dirs2 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            (((contDiffOn_kerrSlotCoeffs b hb).1 a₁ d₁ a₂ d₂ c l).2.2.2).mul
              (contDiff_smooth_iterPDeriv (dirs2 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_BK a₁ d₁ a₂ d₂)
    -- 5. `kerrRSub3CLM`:
    have htr_R3 : ∀ (a₁ d₁ a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 10, kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs3 l) ((T a₁ d₁).chart false) (stereoTransition2 p)) =
        (∑ l : Fin 10, kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ true l p *
          iterPDeriv (dirs3 l) ((T a₁ d₁).chart true) p) := by
      intro a₁ d₁ a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).1 a₁ d₁ ((T a₁ d₁).smooth false)).2.2.2.2 a₂ d₂,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).1 a₁ d₁ ((T a₁ d₁).smooth true)).2.2.2.2 a₂ d₂]
      have e := (hsl_tr a₁ d₁ h14 hp4).2.2.2.2 a₂ d₂
      dsimp only at e
      rwa [(hps_eq false a₁ d₁).1, (hps_eq false a₁ d₁).2.1, (hps_eq false a₁ d₁).2.2,
           (hps_eq true a₁ d₁).1, (hps_eq true a₁ d₁).2.1, (hps_eq true a₁ d₁).2.2] at e
    let R3_fn : Sym2KillingL := fun a₂ d₂ =>
      ∑ a₁ : Fin 3, ∑ d₁ : Fin 3,
        SmoothSphereFn.ofDiskSmooth
          (fun c p => ∑ l : Fin 10, kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂ c l p *
            iterPDeriv (dirs3 l) ((T a₁ d₁).chart c) p)
          (fun c => ContDiffOn.sum fun l _ =>
            ((contDiffOn_kerrSlotCoeffs b hb).2.2 a₁ d₁ a₂ d₂ c l).mul
              (contDiff_smooth_iterPDeriv (dirs3 l) ((T a₁ d₁).smooth c)).contDiffOn)
          (htr_R3 a₁ d₁ a₂ d₂)
    refine ⟨⟨F2_fn, ?_, ?_⟩, ⟨K_fn, ?_, ?_⟩, ⟨W_fn, ?_, ?_⟩, ⟨BK_fn, ?_, ?_⟩, ⟨R3_fn, ?_, ?_⟩⟩
    · ext a₂ d₂
      unfold kerrF2Sym2CLM
      simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r (F2_fn a₂ d₂)
      dsimp only [F2_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrF2Sym2SlotCoeff b hb a₁ d₁ a₂ d₂)
          _ dirs2 dirs2_length_le (T a₁ d₁) (htr_F2 a₁ d₁ a₂ d₂)
    · intro c a₂ d₂ p hp
      have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp
      dsimp only [F2_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).1 a₂ d₂]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => killingChartOfPlanar c
          (kerrF2Sym2Pointwise b hb c A0 A1 A2 0) (kerrF2Sym2Pointwise b hb c A0 A1 A2 1)
          (kerrF2Sym2Pointwise b hb c A0 A1 A2 2) a₂ d₂ p)
        (fun c0 c1 c2 d0 d1 d2 => by
          have e := (hlin.1 c0 c1 c2 d0 d1 d2).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (by
          have hc0 : ContDiff ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) := contDiff_const
          have e := (hlin.1 hc0 hc0 hc0 hc0 hc0 hc0).2.1 0
          have z : ∀ i : Fin 3, kerrF2Sym2Pointwise b hb c (fun _ => 0) (fun _ => 0) (fun _ => 0) i p = 0 :=
            fun i => by simpa using e i
          unfold killingChartOfPlanar; rw [z 0, z 1, z 2]; ring) c T).symm
    · ext a₂ d₂
      unfold kerrKFullCLM
      simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r (K_fn a₂ d₂)
      dsimp only [K_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrKFullSlotCoeff b hb a₁ d₁ a₂ d₂)
          _ dirs2 dirs2_length_le (T a₁ d₁) (htr_K a₁ d₁ a₂ d₂)
    · intro c a₂ d₂ p hp
      have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp
      dsimp only [K_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).2.1 a₂ d₂]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => killingChartOfPlanar c
          (kerrKFullPointwise b hb c A0 A1 A2 0) (kerrKFullPointwise b hb c A0 A1 A2 1)
          (kerrKFullPointwise b hb c A0 A1 A2 2) a₂ d₂ p)
        (fun c0 c1 c2 d0 d1 d2 => by
          have e := (hlin.1 c0 c1 c2 d0 d1 d2).2.2.1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (by
          have hc0 : ContDiff ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) := contDiff_const
          have e := (hlin.1 hc0 hc0 hc0 hc0 hc0 hc0).2.2.2.1 0
          have z : ∀ i : Fin 3, kerrKFullPointwise b hb c (fun _ => 0) (fun _ => 0) (fun _ => 0) i p = 0 :=
            fun i => by simpa using e i
          unfold killingChartOfPlanar; rw [z 0, z 1, z 2]; ring) c T).symm
    · unfold kerrW1RawCLM
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r W_fn
      dsimp only [W_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrW1RawSlotCoeff b hb a₁ d₁)
          _ dirs2 dirs2_length_le (T a₁ d₁) (htr_W a₁ d₁)
    · intro c p hp
      have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp
      dsimp only [W_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).2.2.1]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => kerrW1RawPointwise b hb c A0 A1 A2 p)
        (fun c0 c1 c2 d0 d1 d2 => (hlin.1 c0 c1 c2 d0 d1 d2).2.2.2.2.1)
        (by
          have hc0 : ContDiff ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) := contDiff_const
          have e := (hlin.1 hc0 hc0 hc0 hc0 hc0 hc0).2.2.2.2.2.1 0
          simpa using e) c T).symm
    · ext a₂ d₂
      unfold kerrBSubKOnlyCLM
      simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r (BK_fn a₂ d₂)
      dsimp only [BK_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrBSubKOnlySlotCoeff b hb a₁ d₁ a₂ d₂)
          _ dirs2 dirs2_length_le (T a₁ d₁) (htr_BK a₁ d₁ a₂ d₂)
    · intro c a₂ d₂ p hp
      dsimp only [BK_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).2.2.2.1 a₂ d₂]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => killingChartOfPlanar c
          (kerrBSubKOnlyPointwise b hb c A0 A1 A2 0) (kerrBSubKOnlyPointwise b hb c A0 A1 A2 1)
          (kerrBSubKOnlyPointwise b hb c A0 A1 A2 2) a₂ d₂ p)
        (fun c0 c1 c2 d0 d1 d2 => by
          have e : ∀ i : Fin 3, _ := fun i =>
            ((kerrBSub_congr_and_linear_on_disk4 b hb c hp i).2.2.1
              c0.contDiffOn c1.contDiffOn c2.contDiffOn
              d0.contDiffOn d1.contDiffOn d2.contDiffOn).1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (by
          have hc0_on : ContDiffOn ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) (stereoDisk2 4) := contDiffOn_const
          have z : ∀ i : Fin 3, kerrBSubKOnlyPointwise b hb c (fun _ => 0) (fun _ => 0) (fun _ => 0) i p = 0 :=
            fun i => by
              simpa using ((kerrBSub_congr_and_linear_on_disk4 b hb c hp i).2.2.1
                hc0_on hc0_on hc0_on hc0_on hc0_on hc0_on).2 0
          unfold killingChartOfPlanar; rw [z 0, z 1, z 2]; ring) c T).symm
    · ext a₂ d₂
      unfold kerrRSub3CLM
      simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
        projKillingMatCLM_apply]
      change _ = smoothToSphereHLM r (R3_fn a₂ d₂)
      dsimp only [R3_fn]
      rw [map_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [map_sum]; refine Finset.sum_congr rfl fun d₁ _ =>
        extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 4 10 r (kerrRSub3SlotCoeff b hb a₁ d₁ a₂ d₂)
          _ dirs3 _ (T a₁ d₁) (htr_R3 a₁ d₁ a₂ d₂)
    · intro c a₂ d₂ p hp
      have hlin := kerrPlanarOps_linear_on_disk4 b hb c hp
      dsimp only [R3_fn]
      rw [SmoothSphereFn.sum_chart]
      simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
        ((kerrSlotCoeffs_taylor_eq b hb c hp).1 _ _ ((T _ _).smooth c)).2.2.2.2 a₂ d₂]
      refine (planarOp_sum_slots_eq
        (Op := fun A0 A1 A2 => killingChartOfPlanar c
          (kerrRSub3Pointwise b hb c A0 A1 A2 0) (kerrRSub3Pointwise b hb c A0 A1 A2 1)
          (kerrRSub3Pointwise b hb c A0 A1 A2 2) a₂ d₂ p)
        (fun c0 c1 c2 d0 d1 d2 => by
          have e := (hlin.1 c0 c1 c2 d0 d1 d2).2.2.2.2.2.2.2.2.1
          unfold killingChartOfPlanar; rw [e 0, e 1, e 2]; ring)
        (by
          have hc0 : ContDiff ℝ smoothOrder (fun _ : Pt2 => (0 : ℝ)) := contDiff_const
          have e := (hlin.1 hc0 hc0 hc0 hc0 hc0 hc0).2.2.2.2.2.2.2.2.2 0
          have z : ∀ i : Fin 3, kerrRSub3Pointwise b hb c (fun _ => 0) (fun _ => 0) (fun _ => 0) i p = 0 :=
            fun i => by simpa using e i
          unfold killingChartOfPlanar; rw [z 0, z 1, z 2]; ring) c T).symm
private lemma kerrLiftedCLMs_smooth_eval_scalar (b : ℝ) (hb : |b| < 1) :
    ∀ (r : ℕ) (om : SmoothSphereFn),
      (∃ Fom : Sym2KillingL,
        kerrF2OmegaCLM b hb r (smoothToSphereH (r + 2) om) = smoothToSym2KillingH r Fom ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (Fom a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF2OmegaPointwise b hb c (om.chart c) 0)
              (kerrF2OmegaPointwise b hb c (om.chart c) 1)
              (kerrF2OmegaPointwise b hb c (om.chart c) 2) a₂ d₂ p) ∧
      (∃ BW : Sym2KillingL,
        kerrBSubW1CLM b hb r (smoothToSphereH (r + 2) om) = smoothToSym2KillingH r BW ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (BW a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrBSubW1Pointwise b hb c (om.chart c) 0)
              (kerrBSubW1Pointwise b hb c (om.chart c) 1)
              (kerrBSubW1Pointwise b hb c (om.chart c) 2) a₂ d₂ p) := by
    intro r om
    have htr_Fom : ∀ (a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrF2OmegaCoeff b hb a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) (om.chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrF2OmegaCoeff b hb a₂ d₂ true l p *
          iterPDeriv (dirs2 l) (om.chart true) p) := by
      intro a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).2 (om.smooth false) a₂ d₂).1,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).2 (om.smooth true) a₂ d₂).1]
      exact (kerrScalarOps_stereoTransition2 b hb om h14 hp4).1 a₂ d₂
    have htr_BW : ∀ (a₂ d₂ : Fin 3) (p : Pt2), (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
        (∑ l : Fin 6, kerrBSubW1Coeff b hb a₂ d₂ false l (stereoTransition2 p) *
          iterPDeriv (dirs2 l) (om.chart false) (stereoTransition2 p)) =
        (∑ l : Fin 6, kerrBSubW1Coeff b hb a₂ d₂ true l p *
          iterPDeriv (dirs2 l) (om.chart true) p) := by
      intro a₂ d₂ p h14 hp4
      have hτ4 : normSq2 (stereoTransition2 p) < 4 := by
        rw [normSq2_stereoTransition2 (ne_of_gt (by linarith)), div_lt_iff₀ (by linarith)]; linarith
      rw [((kerrSlotCoeffs_taylor_eq b hb false hτ4).2 (om.smooth false) a₂ d₂).2,
          ((kerrSlotCoeffs_taylor_eq b hb true hp4).2 (om.smooth true) a₂ d₂).2]
      exact (kerrScalarOps_stereoTransition2 b hb om h14 hp4).2 a₂ d₂
    let Fom_fn : Sym2KillingL := fun a₂ d₂ =>
      SmoothSphereFn.ofDiskSmooth
        (fun c p => ∑ l : Fin 6, kerrF2OmegaCoeff b hb a₂ d₂ c l p *
          iterPDeriv (dirs2 l) (om.chart c) p)
        (fun c => ContDiffOn.sum fun l _ =>
          (((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).1).mul
            (contDiff_smooth_iterPDeriv (dirs2 l) (om.smooth c)).contDiffOn)
        (htr_Fom a₂ d₂)
    let BW_fn : Sym2KillingL := fun a₂ d₂ =>
      SmoothSphereFn.ofDiskSmooth
        (fun c p => ∑ l : Fin 6, kerrBSubW1Coeff b hb a₂ d₂ c l p *
          iterPDeriv (dirs2 l) (om.chart c) p)
        (fun c => ContDiffOn.sum fun l _ =>
          (((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).2).mul
            (contDiff_smooth_iterPDeriv (dirs2 l) (om.smooth c)).contDiffOn)
        (htr_BW a₂ d₂)
    refine ⟨⟨Fom_fn, ?_, ?_⟩, ⟨BW_fn, ?_, ?_⟩⟩
    · ext a₂ d₂
      unfold kerrF2OmegaCLM; simp only [mkSym2KillingCLM_apply]
      exact extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrF2OmegaCoeff b hb a₂ d₂)
        _ dirs2 dirs2_length_le om (htr_Fom a₂ d₂)
    · intro c a₂ d₂ p hp
      dsimp only [Fom_fn]
      rw [SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
          ((kerrSlotCoeffs_taylor_eq b hb c hp).2 (om.smooth c) a₂ d₂).1]
    · ext a₂ d₂
      unfold kerrBSubW1CLM; simp only [mkSym2KillingCLM_apply]
      exact extendChartDiffOpCLM_smooth_eq_ofDiskSmooth 2 6 r (kerrBSubW1Coeff b hb a₂ d₂)
        _ dirs2 dirs2_length_le om (htr_BW a₂ d₂)
    · intro c a₂ d₂ p hp
      dsimp only [BW_fn]
      rw [SmoothSphereFn.ofDiskSmooth_eq_on_disk4 _ _ _ c hp,
          ((kerrSlotCoeffs_taylor_eq b hb c hp).2 (om.smooth c) a₂ d₂).2]

/-- **Exact Smooth Chart Evaluation of All Lifted Global Kerr Operators on `stereoDisk2 4`**:
On any smooth `T : Sym2KillingL` and `ω : SmoothSphereFn`, `kerrF2Sym2CLM`, `kerrF2OmegaCLM`,
`kerrKFullCLM`, `kerrW1RawCLM`, `kerrBSubKOnlyCLM`, `kerrBSubW1CLM`, `kerrRSub3CLM`, and
`kerrF5CLM` evaluate to `SmoothSphereFn` / `Sym2KillingL` elements whose charts on `stereoDisk2 4`
coincide identically with the pointwise linearized Stage 1–5 formulas! -/
theorem kerrLiftedCLMs_smooth_eval (b : ℝ) (hb : |b| < 1) :
    (∀ (r : ℕ) (T : Sym2KillingL),
      let H22 := fun c => planar22OfKilling c (fun a d => (T a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (T a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (T a d).chart c)
      (∃ F : Sym2KillingL,
        kerrF2Sym2CLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r F ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (F a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ K : Sym2KillingL,
        kerrKFullCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r K ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (K a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrKFullPointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ W : SmoothSphereFn,
        kerrW1RawCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSphereH r W ∧
        ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          W.chart c p = kerrW1RawPointwise b hb c (H22 c) (H23 c) (H33 c) p) ∧
      (∃ B : Sym2KillingL,
        kerrBSubKOnlyCLM b hb r (smoothToSym2KillingH (r + 2) T) = smoothToSym2KillingH r B ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (B a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrBSubKOnlyPointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) ∧
      (∃ R3 : Sym2KillingL,
        kerrRSub3CLM b hb r (smoothToSym2KillingH (r + 4) T) = smoothToSym2KillingH r R3 ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (R3 a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrRSub3Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p)) ∧
    (∀ (r : ℕ) (om : SmoothSphereFn),
      (∃ Fom : Sym2KillingL,
        kerrF2OmegaCLM b hb r (smoothToSphereH (r + 2) om) = smoothToSym2KillingH r Fom ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (Fom a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF2OmegaPointwise b hb c (om.chart c) 0)
              (kerrF2OmegaPointwise b hb c (om.chart c) 1)
              (kerrF2OmegaPointwise b hb c (om.chart c) 2) a₂ d₂ p) ∧
      (∃ BW : Sym2KillingL,
        kerrBSubW1CLM b hb r (smoothToSphereH (r + 2) om) = smoothToSym2KillingH r BW ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (BW a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrBSubW1Pointwise b hb c (om.chart c) 0)
              (kerrBSubW1Pointwise b hb c (om.chart c) 1)
              (kerrBSubW1Pointwise b hb c (om.chart c) 2) a₂ d₂ p)) ∧
    (∀ (r : ℕ) (T : Sym2KillingL),
      let H22 := fun c => planar22OfKilling c (fun a d => (T a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (T a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (T a d).chart c)
      ∃ F5 : Sym2KillingL,
        kerrF5CLM b hb r (smoothToSym2KillingH (r + 4) T) = smoothToSym2KillingH r F5 ∧
        ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
          (F5 a₂ d₂).chart c p =
            killingChartOfPlanar c (kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
              (kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
              (kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2) a₂ d₂ p) := by
  have h1 := kerrLiftedCLMs_smooth_eval_sym2 b hb
  have h2 := kerrLiftedCLMs_smooth_eval_scalar b hb
  refine ⟨h1, h2, fun r T => ?_⟩
  obtain ⟨_, ⟨K, hK_eq, hK_ch⟩, ⟨W, hW_eq, hW_ch⟩, _, _⟩ := h1 (r + 2) T
  obtain ⟨_, _, _, ⟨BK, hBK_eq, hBK_ch⟩, ⟨R3, hR3_eq, hR3_ch⟩⟩ := h1 r K
  obtain ⟨_, _, _, _, ⟨R3_T, hR3T_eq, hR3T_ch⟩⟩ := h1 r T
  obtain ⟨_, ⟨BW, hBW_eq, hBW_ch⟩⟩ := h2 r W
  refine ⟨fun a₂ d₂ => BK a₂ d₂ + BW a₂ d₂ + R3_T a₂ d₂, ?_, ?_⟩
  · ext a₂ d₂
    unfold kerrF5CLM
    simp only [_root_.add_apply, ContinuousLinearMap.comp_apply]
    rw [hK_eq, hBK_eq, hW_eq, hBW_eq, hR3T_eq]
    dsimp [smoothToSym2KillingH]
    rw [smoothToSphereH_add, smoothToSphereH_add]
  · intro c a₂ d₂ p hp
    simp only [SmoothSphereFn.add_chart]
    rw [hBK_ch c a₂ d₂ p hp, hBW_ch c a₂ d₂ p hp, hR3T_ch c a₂ d₂ p hp]
    -- Show `planar..OfKilling c (K.chart c) q = kerrKFullPointwise ... q` on `stereoDisk2 4`:
    have hKp_eq : ∀ q ∈ stereoDisk2 4,
        planar22OfKilling c (fun a d => (K a d).chart c) q =
          kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 0 q ∧
        planar23OfKilling c (fun a d => (K a d).chart c) q =
          kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 1 q ∧
        planar33OfKilling c (fun a d => (K a d).chart c) q =
          kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 2 q := by
      intro q hq
      have hfn : (fun a d => (K a d).chart c q) =
          fun a d => killingChartOfPlanar c
            (kerrKFullPointwise b hb c
              (planar22OfKilling c (fun a d => (T a d).chart c))
              (planar23OfKilling c (fun a d => (T a d).chart c))
              (planar33OfKilling c (fun a d => (T a d).chart c)) 0)
            (kerrKFullPointwise b hb c
              (planar22OfKilling c (fun a d => (T a d).chart c))
              (planar23OfKilling c (fun a d => (T a d).chart c))
              (planar33OfKilling c (fun a d => (T a d).chart c)) 1)
            (kerrKFullPointwise b hb c
              (planar22OfKilling c (fun a d => (T a d).chart c))
              (planar23OfKilling c (fun a d => (T a d).chart c))
              (planar33OfKilling c (fun a d => (T a d).chart c)) 2) a d q := by
        ext a d; exact hK_ch c a d q hq
      have hp_inv := planarOfKilling_killingChartOfPlanar c
        (kerrKFullPointwise b hb c
          (planar22OfKilling c (fun a d => (T a d).chart c))
          (planar23OfKilling c (fun a d => (T a d).chart c))
          (planar33OfKilling c (fun a d => (T a d).chart c)) 0)
        (kerrKFullPointwise b hb c
          (planar22OfKilling c (fun a d => (T a d).chart c))
          (planar23OfKilling c (fun a d => (T a d).chart c))
          (planar33OfKilling c (fun a d => (T a d).chart c)) 1)
        (kerrKFullPointwise b hb c
          (planar22OfKilling c (fun a d => (T a d).chart c))
          (planar23OfKilling c (fun a d => (T a d).chart c))
          (planar33OfKilling c (fun a d => (T a d).chart c)) 2) q
      refine ⟨?_, ?_, ?_⟩
      · unfold planar22OfKilling at hp_inv ⊢; simp_rw [congrFun (congrFun hfn _) _]; exact hp_inv.1
      · unfold planar23OfKilling at hp_inv ⊢; simp_rw [congrFun (congrFun hfn _) _]; exact hp_inv.2.1
      · unfold planar33OfKilling at hp_inv ⊢; simp_rw [congrFun (congrFun hfn _) _]; exact hp_inv.2.2
    have hcK : ∀ i : Fin 3,
        kerrBSubKOnlyPointwise b hb c
          (planar22OfKilling c (fun a d => (K a d).chart c))
          (planar23OfKilling c (fun a d => (K a d).chart c))
          (planar33OfKilling c (fun a d => (K a d).chart c)) i p =
        kerrBSubKOnlyPointwise b hb c
          (kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 0)
          (kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 1)
          (kerrKFullPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c)) 2) i p :=
      fun i => (kerrBSub_congr_and_linear_on_disk4 b hb c hp i).1
        (fun q hq => (hKp_eq q hq).1) (fun q hq => (hKp_eq q hq).2.1) (fun q hq => (hKp_eq q hq).2.2)
    have hcW : ∀ i : Fin 3,
        kerrBSubW1Pointwise b hb c (W.chart c) i p =
        kerrBSubW1Pointwise b hb c
          (kerrW1RawPointwise b hb c
            (planar22OfKilling c (fun a d => (T a d).chart c))
            (planar23OfKilling c (fun a d => (T a d).chart c))
            (planar33OfKilling c (fun a d => (T a d).chart c))) i p :=
      fun i => (kerrBSub_congr_and_linear_on_disk4 b hb c hp i).2.1 (hW_ch c)
    unfold killingChartOfPlanar kerrRSub3Pointwise
    rw [hcK 0, hcK 1, hcK 2, hcW 0, hcW 1, hcW 2]
    ring

end TruthMines.SubextremalKerrHorizonGluing
