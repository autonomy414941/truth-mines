module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyLifted

/-!
# Principal Symbols, `+1` Sobolev Smoothing, and Compact Perturbation of `𝒬_shear` and `𝒫_sub`

Proves Section `4C-3` of the subextremal Kerr event-horizon Teukolsky–Starobinsky invertibility
chain across the entire subextremal spin range `b ∈ (-1, 1)`:
1. Evaluates the top-order planar Taylor symbols (`l ∈ {3, 4, 5}`) of `kerrBSubW1CLM` (`= 0`),
   `kerrF2OmegaCLM`, `kerrF2Sym2CLM`, `kerrKFullCLM` (`= -kerrF2Sym2CLM`), and `kerrBSubKOnlyCLM`.
2. Connects the uniformized 2nd-order Kerr horizon blocks to their exact round-sphere principal
   models (`sym2KillingLapH`, `divDivKillingH`, `tracefreeHessSym2H`, `sphereLapH`) up to `+1`
   Sobolev smoothing (`FactorsThroughSphereIncl` / `FactorsThroughSym2KillingIncl`).
3. Establishes `+1` Sobolev smoothing (hence Rellich `IsCompactOperator`) of both
   `subextremalQShearCLM b hb s - qShearPrincipalCLM s` and
   `subextremalPSubCLM b hb s - (pSubPrincipalEquiv s).toContinuousLinearMap`.
-/

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option backward.isDefEq.respectTransparency false

/-! ### 1. `+1` Sobolev Smoothing Commutators and `extendChartDiffOpCLM` Algebra -/

lemma factorsThroughSphereIncl_tangentialGradLH_sphereLapH_sub (a : Fin 3) (s : ℕ) :
    FactorsThroughSphereIncl s
      ((tangentialGradLH a s).comp (sphereLapH (s + 1)) -
       (sphereLapH s).comp (tangentialGradLH a (s + 2))) := by
  have heq :
      (tangentialGradLH a s).comp (sphereLapH (s + 1)) -
        (sphereLapH s).comp (tangentialGradLH a (s + 2)) =
      ∑ b : Fin 3, ∑ c : Fin 3,
        (-leviCivita3 a b c) •
          ((sphereIncl (s + 1) s (by omega)).comp
            ((lapMulCommH (SmoothSphereFn.sphereOmega b) (s + 1)).comp
              ((killLH c (s + 2)).comp (sphereIncl (s + 1 + 2) (s + 2 + 1) (by omega))))) := by
    apply clm_eq_of_smoothToSphereH_eq
    intro f
    unfold tangentialGradLH lapMulCommH
    simp only [_root_.sub_apply, _root_.sum_apply, _root_.smul_apply, _root_.add_apply,
      ContinuousLinearMap.comp_apply, map_sum, map_smul, map_add,
      sphereIncl_smooth, sphereLapH_smooth, killLH_smooth, mulSmoothCLM_smooth,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
    rw [killL_sphereLap_comm, ← smul_sub]
    have hneg_sub :
        smoothToSphereH s (SmoothSphereFn.sphereOmega b * sphereLap (killL c f)) -
          smoothToSphereH s (sphereLap (SmoothSphereFn.sphereOmega b * killL c f)) =
        -(smoothToSphereH s (sphereLap (SmoothSphereFn.sphereOmega b * killL c f) -
          SmoothSphereFn.sphereOmega b * sphereLap (killL c f))) := by
      rw [smoothToSphereH_sub]; abel
    rw [hneg_sub, sphereLap_mul_sub, smul_neg, ← neg_smul]
    congr 1
    change smoothToSphereHLM s _ = _
    rw [map_sum]
    exact Finset.sum_congr rfl fun m _ => by simp [smoothToSphereH_add, smoothToSphereH_smul]
  rw [heq]
  refine FactorsThroughSphereIncl.finset_sum Finset.univ fun b _ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun c _ =>
      (FactorsThroughSphereIncl.of_incl_le (le_refl (s + 1))
        ((lapMulCommH (SmoothSphereFn.sphereOmega b) (s + 1)).comp
          ((killLH c (s + 2)).comp (sphereIncl (s + 1 + 2) (s + 2 + 1) (by omega))))).smul _

/-- `+1` Sobolev smoothing upgrade of `isCompactOperator_curlDivKillingH_sym2KillingLapH_sub`. -/
theorem factorsThroughSphereIncl_curlDivKillingH_sym2KillingLapH_sub (s : ℕ) :
    FactorsThroughSphereIncl s
      ((curlDivKillingH s).comp (sym2KillingLapH (s + 2)) -
       (sphereLapH s).comp (curlDivKillingH (s + 2))) := by
  have heq :
      (curlDivKillingH s).comp (sym2KillingLapH (s + 2)) -
        (sphereLapH s).comp (curlDivKillingH (s + 2)) =
      (-1 : ℝ) • ∑ a : Fin 3, ∑ b : Fin 3,
        (((tangentialGradLH a s).comp (sphereLapH (s + 1)) -
          (sphereLapH s).comp (tangentialGradLH a (s + 2)))).comp
          ((killLH b (s + 3)).comp (projKillingMatCLM (s + 4) a b)) := by
    ext T
    unfold curlDivKillingH
    simp only [_root_.sub_apply, _root_.neg_apply, _root_.smul_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, map_neg, map_sum, projKillingMatCLM_apply,
      sym2KillingLapH_apply, neg_one_smul]
    have hsub : ∀ x y : SphereH s, -x - -y = -(x - y) := fun x y => by abel
    rw [hsub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hk := congrFun (congrArg DFunLike.coe (killLH_sphereLapH_comm b (s + 1))) (T a b)
    dsimp at hk
    rw [hk]
  rw [heq]
  exact (FactorsThroughSphereIncl.finset_sum Finset.univ fun a _ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun b _ =>
      (factorsThroughSphereIncl_tangentialGradLH_sphereLapH_sub a s).comp_right _).smul (-1)

lemma mulSmooth_mulPsiLift (A : SmoothSphereFn) (b : Bool) {g : Pt2 → ℝ}
    (hg : ContDiffOn ℝ smoothOrder g (stereoDisk2 4)) :
    A * mulPsiLift b g hg =
      mulPsiLift b (fun p => A.chart b p * g p) ((A.smooth b).contDiffOn.mul hg) := by
  ext b₀ p
  by_cases hb0 : b₀ = b
  · subst hb0
    simp only [SmoothSphereFn.mul_chart, mulPsiLift_chart_same]; ring
  · have hb0_opp : b₀ = !b := by cases b₀ <;> cases b <;> simp_all
    subst hb0_opp
    simp only [SmoothSphereFn.mul_chart, mulPsiLift_chart_opp]
    split_ifs with h13
    · have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
      have htr := A.transition_bool (!b) hne
      simp only [Bool.not_not] at htr
      rw [← htr]; ring
    · ring

lemma mulPsiLift_zero (b : Bool) :
    mulPsiLift b (fun _ => (0 : ℝ)) contDiffOn_const = 0 := by
  ext b₀ p
  by_cases hb0 : b₀ = b
  · subst hb0; simp [mulPsiLift_chart_same, SmoothSphereFn.zero_chart]
  · have hb0_opp : b₀ = !b := by cases b₀ <;> cases b <;> simp_all
    subst hb0_opp; simp [mulPsiLift_chart_opp, SmoothSphereFn.zero_chart]

lemma mulPsiLift_add (b : Bool) {g₁ g₂ : Pt2 → ℝ}
    (hg₁ : ContDiffOn ℝ smoothOrder g₁ (stereoDisk2 4))
    (hg₂ : ContDiffOn ℝ smoothOrder g₂ (stereoDisk2 4)) :
    mulPsiLift b (fun p => g₁ p + g₂ p) (hg₁.add hg₂) =
      mulPsiLift b g₁ hg₁ + mulPsiLift b g₂ hg₂ := by
  ext b₀ p
  by_cases hb0 : b₀ = b
  · subst hb0; simp only [SmoothSphereFn.add_chart, mulPsiLift_chart_same]; ring
  · have hb0_opp : b₀ = !b := by cases b₀ <;> cases b <;> simp_all
    subst hb0_opp
    simp only [SmoothSphereFn.add_chart, mulPsiLift_chart_opp]
    split_ifs <;> ring

lemma mulPsiLift_smul (b : Bool) (r : ℝ) {g : Pt2 → ℝ}
    (hg : ContDiffOn ℝ smoothOrder g (stereoDisk2 4)) :
    mulPsiLift b (fun p => r * g p) (contDiffOn_const.mul hg) =
      r • mulPsiLift b g hg := by
  ext b₀ p
  by_cases hb0 : b₀ = b
  · subst hb0; simp only [SmoothSphereFn.smul_chart, mulPsiLift_chart_same]; ring
  · have hb0_opp : b₀ = !b := by cases b₀ <;> cases b <;> simp_all
    subst hb0_opp
    simp only [SmoothSphereFn.smul_chart, mulPsiLift_chart_opp]
    split_ifs <;> ring

lemma extendChartDiffOpCLM_zero (d n s : ℕ)
    (dirs : Fin n → List Bool) (hdirs : ∀ i : Fin n, (dirs i).length ≤ d) :
    extendChartDiffOpCLM d n s (fun _ _ _ => (0 : ℝ)) (fun _ _ => contDiffOn_const) dirs hdirs = 0 := by
  have hm0 : mulSmoothCLM (0 : SmoothSphereFn) s = 0 := by
    apply clm_eq_of_smoothToSphereH_eq; intro g
    simp [mulSmoothCLM_smooth, smoothToSphereH_zero]
  unfold extendChartDiffOpCLM
  simp only [zero_mul, mulPsiLift_zero, hm0, ContinuousLinearMap.zero_comp, Finset.sum_const_zero]

lemma extendChartDiffOpCLM_add (d n s : ℕ)
    (c₁ c₂ : Bool → Fin n → Pt2 → ℝ)
    (hc₁ : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c₁ b i) (stereoDisk2 4))
    (hc₂ : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c₂ b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool) (hdirs : ∀ i : Fin n, (dirs i).length ≤ d) :
    extendChartDiffOpCLM d n s c₁ hc₁ dirs hdirs +
      extendChartDiffOpCLM d n s c₂ hc₂ dirs hdirs =
    extendChartDiffOpCLM d n s (fun b i p => c₁ b i p + c₂ b i p)
      (fun b i => (hc₁ b i).add (hc₂ b i)) dirs hdirs := by
  apply clm_eq_of_smoothToSphereH_eq; intro f
  unfold extendChartDiffOpCLM
  simp only [_root_.add_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    mulSmoothCLM_smooth, killWordLH_smooth, sphereIncl_smooth, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have hκ : ContDiffOn ℝ smoothOrder
      ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k) (stereoDisk2 4) :=
    ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec.1 k).contDiffOn
  have hadd :
      mulPsiLift b (fun p => (c₁ b i p + c₂ b i p) *
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
        (((hc₁ b i).add (hc₂ b i)).mul hκ) =
      mulPsiLift b (fun p => c₁ b i p *
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
        ((hc₁ b i).mul hκ) +
      mulPsiLift b (fun p => c₂ b i p *
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
        ((hc₂ b i).mul hκ) := by
    rw [← mulPsiLift_add]
    exact mulPsiLift_congr_on_stereoDisk4 b _ _ fun p _ => by ring
  rw [hadd, add_mul, smoothToSphereH_add]

lemma extendChartDiffOpCLM_smul (d n s : ℕ) (r : ℝ)
    (c : Bool → Fin n → Pt2 → ℝ)
    (hc : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool) (hdirs : ∀ i : Fin n, (dirs i).length ≤ d) :
    r • extendChartDiffOpCLM d n s c hc dirs hdirs =
      extendChartDiffOpCLM d n s (fun b i p => r * c b i p)
        (fun b i => contDiffOn_const.mul (hc b i)) dirs hdirs := by
  apply clm_eq_of_smoothToSphereH_eq; intro f
  unfold extendChartDiffOpCLM
  simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    mulSmoothCLM_smooth, killWordLH_smooth, sphereIncl_smooth, Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun k _ => ?_
  have hκ : ContDiffOn ℝ smoothOrder
      ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k) (stereoDisk2 4) :=
    ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec.1 k).contDiffOn
  have hsm :
      mulPsiLift b (fun p => (r * c b i p) *
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
        ((contDiffOn_const.mul (hc b i)).mul hκ) =
      r • mulPsiLift b (fun p => c b i p *
          (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
        ((hc b i).mul hκ) := by
    rw [← mulPsiLift_smul]
    exact mulPsiLift_congr_on_stereoDisk4 b _ _ fun p _ => by ring
  rw [hsm, smul_mul_assoc, smoothToSphereH_smul]

lemma extendChartDiffOpCLM_finset_sum {ι : Type*} (S : Finset ι) (d n s : ℕ)
    (C : ι → Bool → Fin n → Pt2 → ℝ)
    (hC : ∀ (x : ι) (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (C x b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool) (hdirs : ∀ i : Fin n, (dirs i).length ≤ d) :
    (∑ x ∈ S, extendChartDiffOpCLM d n s (C x) (hC x) dirs hdirs) =
      extendChartDiffOpCLM d n s (fun b i p => ∑ x ∈ S, C x b i p)
        (fun b i => ContDiffOn.sum fun x _ => hC x b i) dirs hdirs := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (extendChartDiffOpCLM_zero d n s dirs hdirs).symm
  | @insert a S ha ih =>
    rw [Finset.sum_insert ha, ih, extendChartDiffOpCLM_add]
    unfold extendChartDiffOpCLM
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun k _ => ?_
    have hκ : ContDiffOn ℝ smoothOrder
        ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k) (stereoDisk2 4) :=
      ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec.1 k).contDiffOn
    have hlift :
        mulPsiLift b (fun p => (C a b i p + ∑ x ∈ S, C x b i p) *
            (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
          (((hC a b i).add (ContDiffOn.sum fun x _ => hC x b i)).mul hκ) =
        mulPsiLift b (fun p => (∑ x ∈ insert a S, C x b i p) *
            (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
          ((ContDiffOn.sum fun x _ => hC x b i).mul hκ) :=
      mulPsiLift_congr_on_stereoDisk4 b _ _ fun p _ => by rw [Finset.sum_insert ha]
    rw [hlift]

lemma factorsThroughSphereIncl_killWordLH_mulSmooth_sub (α : List (Fin 3))
    (B : SmoothSphereFn) (s : ℕ) :
    FactorsThroughSphereIncl s
      ((killWordLH α s).comp (mulSmoothCLM B (s + α.length)) -
       (mulSmoothCLM B s).comp (killWordLH α s)) := by
  induction α generalizing s with
  | nil =>
    have h0 : (killWordLH [] s).comp (mulSmoothCLM B (s + [].length)) -
        (mulSmoothCLM B s).comp (killWordLH [] s) = 0 := by
      apply clm_eq_of_smoothToSphereH_eq; intro f; simp [killWordLH]
    rw [h0]; exact FactorsThroughSphereIncl.zero s
  | cons j tl ih =>
    have hcomm_j :
        (killLH j s).comp (mulSmoothCLM B (s + 1)) - (mulSmoothCLM B s).comp (killLH j s) =
        (mulSmoothCLM (killL j B) s).comp (sphereIncl (s + 1) s (by omega)) := by
      apply clm_eq_of_smoothToSphereH_eq; intro f
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, mulSmoothCLM_smooth,
        killLH_smooth, sphereIncl_smooth, ← smoothToSphereH_sub, killL_mul]
      congr 1; ext c p; simp
    have hsplit :
        (killWordLH (j :: tl) s).comp (mulSmoothCLM B (s + (j :: tl).length)) -
          (mulSmoothCLM B s).comp (killWordLH (j :: tl) s) =
        (killLH j s).comp
          (((killWordLH tl (s + 1)).comp (mulSmoothCLM B (s + 1 + tl.length)) -
            (mulSmoothCLM B (s + 1)).comp (killWordLH tl (s + 1))).comp
            (sphereIncl (s + (j :: tl).length) (s + 1 + tl.length) (by simp; omega))) +
        (((killLH j s).comp (mulSmoothCLM B (s + 1)) -
          (mulSmoothCLM B s).comp (killLH j s))).comp
          ((killWordLH tl (s + 1)).comp
            (sphereIncl (s + (j :: tl).length) (s + 1 + tl.length) (by simp; omega))) := by
      apply clm_eq_of_smoothToSphereH_eq; intro f
      simp [killWordLH, sub_add_sub_cancel]
    rw [hsplit, hcomm_j]
    have h1 : FactorsThroughSphereIncl s
        ((killLH j s).comp
          (((killWordLH tl (s + 1)).comp (mulSmoothCLM B (s + 1 + tl.length)) -
            (mulSmoothCLM B (s + 1)).comp (killWordLH tl (s + 1))).comp
            (sphereIncl (s + (j :: tl).length) (s + 1 + tl.length) (by simp; omega)))) :=
      ((ih (s + 1)).comp_right _).comp_left_of_comm (killLH_comp_sphereIncl j (s + 1) s (by omega))
    have h2 : FactorsThroughSphereIncl s
        (((mulSmoothCLM (killL j B) s).comp (sphereIncl (s + 1) s (by omega))).comp
          ((killWordLH tl (s + 1)).comp
            (sphereIncl (s + (j :: tl).length) (s + 1 + tl.length) (by simp; omega)))) := by
      rw [ContinuousLinearMap.comp_assoc]
      exact (FactorsThroughSphereIncl.of_incl_le (le_refl (s + 1)) _).comp_left_of_comm
        (mulSmoothCLM_comp_sphereIncl (killL j B) (s + 1) s (by omega))
    exact h1.add h2

/-- Pre- and post-multiplying `extendChartDiffOpCLM` by `mulSmoothCLM A` and `mulSmoothCLM B`
absorbs `A.chart b p * B.chart b p` directly into the chart coefficients up to `+1` Sobolev
smoothing (`FactorsThroughSphereIncl`). -/
theorem factorsThroughSphereIncl_mul_extendChartDiffOpCLM_mul (d n s : ℕ)
    (A B : SmoothSphereFn)
    (c : Bool → Fin n → Pt2 → ℝ)
    (hc : ∀ (b : Bool) (i : Fin n), ContDiffOn ℝ smoothOrder (c b i) (stereoDisk2 4))
    (dirs : Fin n → List Bool) (hdirs : ∀ i : Fin n, (dirs i).length ≤ d) :
    FactorsThroughSphereIncl s
      ((mulSmoothCLM A s).comp
        ((extendChartDiffOpCLM d n s c hc dirs hdirs).comp (mulSmoothCLM B (s + d))) -
       extendChartDiffOpCLM d n s (fun b i p => A.chart b p * B.chart b p * c b i p)
        (fun b i => ((A.smooth b).contDiffOn.mul (B.smooth b).contDiffOn).mul (hc b i))
        dirs hdirs) := by
  unfold extendChartDiffOpCLM
  have hrew :
      (mulSmoothCLM A s).comp
        ((∑ b : Bool, ∑ i : Fin n, ∑ k,
          (mulSmoothCLM (mulPsiLift b (fun p => c b i p *
              (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
            ((hc b i).mul ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec.1 k).contDiffOn)) s).comp
            ((killWordLH ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k) s).comp
              (sphereIncl (s + d) _ (by
                have := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec.2.1 k
                have := hdirs i; omega)))).comp (mulSmoothCLM B (s + d))) =
      ∑ b : Bool, ∑ i : Fin n, ∑ k,
        (mulSmoothCLM A s).comp
          ((mulSmoothCLM (mulPsiLift b (fun p => c b i p *
              (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k p)
            ((hc b i).mul ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec.1 k).contDiffOn)) s).comp
            (((killWordLH ((exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k) s).comp
              (mulSmoothCLM B _)).comp (sphereIncl (s + d) _ (by
                have := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec.2.1 k
                have := hdirs i; omega)))) := by
    apply clm_eq_of_smoothToSphereH_eq; intro f
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, map_sum,
      mulSmoothCLM_smooth, killWordLH_smooth, sphereIncl_smooth]
  rw [hrew]
  simp_rw [← Finset.sum_sub_distrib]
  refine FactorsThroughSphereIncl.finset_sum Finset.univ fun b _ =>
    FactorsThroughSphereIncl.finset_sum Finset.univ fun i _ =>
      FactorsThroughSphereIncl.finset_sum Finset.univ fun k _ => ?_
  let κ := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose k
  let α := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose k
  have hspec := (exists_iterPDeriv_chart_killing_decomp b (dirs i)).choose_spec.choose_spec.choose_spec
  have hα_le : s + α.length ≤ s + d := by dsimp only [α]; have := hspec.2.1 k; have := hdirs i; omega
  let P := mulPsiLift b (fun p => c b i p * κ p) ((hc b i).mul (hspec.1 k).contDiffOn)
  have hABP : A * (P * B) =
      mulPsiLift b (fun p => A.chart b p * B.chart b p * c b i p * κ p)
        ((((A.smooth b).contDiffOn.mul (B.smooth b).contDiffOn).mul (hc b i)).mul (hspec.1 k).contDiffOn) := by
    have hcomm : A * (P * B) = (A * B) * P := by
      ext c₀ q; simp only [SmoothSphereFn.mul_chart]; ring
    rw [hcomm, mulSmooth_mulPsiLift (A * B) b ((hc b i).mul (hspec.1 k).contDiffOn)]
    exact mulPsiLift_congr_on_stereoDisk4 b _ _ fun p _ => by
      simp only [SmoothSphereFn.mul_chart]; ring
  have hdiff_eq :
      (mulSmoothCLM A s).comp
        ((mulSmoothCLM P s).comp
          (((killWordLH α s).comp (mulSmoothCLM B (s + α.length))).comp
            (sphereIncl (s + d) (s + α.length) hα_le))) -
      (mulSmoothCLM (mulPsiLift b (fun p => A.chart b p * B.chart b p * c b i p * κ p)
          ((((A.smooth b).contDiffOn.mul (B.smooth b).contDiffOn).mul (hc b i)).mul (hspec.1 k).contDiffOn)) s).comp
        ((killWordLH α s).comp (sphereIncl (s + d) (s + α.length) hα_le)) =
      (mulSmoothCLM A s).comp
        ((mulSmoothCLM P s).comp
          ((((killWordLH α s).comp (mulSmoothCLM B (s + α.length)) -
             (mulSmoothCLM B s).comp (killWordLH α s))).comp
            (sphereIncl (s + d) (s + α.length) hα_le))) := by
    rw [← hABP]
    apply clm_eq_of_smoothToSphereH_eq; intro f
    simp [mul_assoc]
  change FactorsThroughSphereIncl s
    ((mulSmoothCLM A s).comp
        ((mulSmoothCLM P s).comp
          (((killWordLH α s).comp (mulSmoothCLM B (s + α.length))).comp
            (sphereIncl (s + d) (s + α.length) hα_le))) -
      (mulSmoothCLM (mulPsiLift b (fun p => A.chart b p * B.chart b p * c b i p * κ p)
          ((((A.smooth b).contDiffOn.mul (B.smooth b).contDiffOn).mul (hc b i)).mul (hspec.1 k).contDiffOn)) s).comp
        ((killWordLH α s).comp (sphereIncl (s + d) (s + α.length) hα_le)))
  rw [hdiff_eq]
  exact (((factorsThroughSphereIncl_killWordLH_mulSmooth_sub α B s).comp_right _).comp_left_of_comm
    (mulSmoothCLM_comp_sphereIncl P (s + 1) s (by omega))).comp_left_of_comm
    (mulSmoothCLM_comp_sphereIncl A (s + 1) s (by omega))

/-! ### 2. Master Principal-Part Evaluation Lemmas for `linRicci4` and `pderiv4 α (linRicci4)` -/

/-- Whenever `g₁` vanishes to order `1` at `z₀` (`g₁ z₀ = 0` and `pderiv4 α g₁ z₀ = 0`), every
lower-order background Christoffel term in `linRicci4 g₀ g₁ z₀ μ ν` vanishes identically, leaving
only `(g₀ z₀)⁻¹` contracted against first derivatives of `christoffelB4 g₁` at `z₀`. -/
theorem linRicci4_eq_of_jet4ZeroAt_one {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {g₀ g₁ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₀ z a d) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₁ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁ z a d) U)
    (hjet : ∀ a d : Fin 4, Jet4ZeroAt 1 z₀ (fun z => g₁ z a d))
    (μ ν : Fin 4) :
    linRicci4 g₀ g₁ z₀ μ ν =
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ z₀)⁻¹ σ ρ *
        (pderiv4 σ (fun z => christoffelB4 g₁ z ρ ν μ) z₀ -
         pderiv4 ν (fun z => christoffelB4 g₁ z ρ σ μ) z₀) := by
  have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => M w i j) U) →
      ContDiffOn ℝ smoothOrder (fun w => (M w).det) U := by
    intro M hM
    have hfn : (fun w => (M w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
      ext w; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four]
    rw [hfn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  have hinv₀_cd : ∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => (g₀ w)⁻¹ i j) U := by
    intro i j
    have heq : (fun w => (g₀ w)⁻¹ i j) =
        fun w => ((g₀ w).det)⁻¹ * ((g₀ w).updateRow j (Pi.single i 1)).det := by
      ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    refine ((hdet_cd g₀ hg₀).inv hdet₀).mul (hdet_cd _ fun r s => ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hg₀ r s
  have hB₀_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₀ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hU r (hg₀ s ρ)).add
        (contDiffOn_smooth_pderiv4 hU s (hg₀ r ρ))).sub
        (contDiffOn_smooth_pderiv4 hU ρ (hg₀ r s))
  have hB₁_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₁ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ)).add
        (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ))).sub
        (contDiffOn_smooth_pderiv4 hU ρ (hg₁ r s))
  have hB₁_z : ∀ ρ r s : Fin 4, christoffelB4 g₁ z₀ ρ r s = 0 := fun ρ r s => by
    unfold christoffelB4
    rw [(hjet s ρ).2 r, (hjet r ρ).2 s, (hjet r s).2 ρ]; ring
  have hlinInv_cd : ∀ σ ρ : Fin 4, ContDiffOn ℝ smoothOrder (fun w => linInv4 g₀ g₁ w σ ρ) U := by
    intro σ ρ
    have hexp : (fun w => linInv4 g₀ g₁ w σ ρ) =
        fun w => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ k ρ) * g₁ w i k := by
      ext w; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
      ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁ i k)).neg
  have hlinInv_jet : ∀ σ ρ : Fin 4, Jet4ZeroAt 1 z₀ (fun w => linInv4 g₀ g₁ w σ ρ) := by
    intro σ ρ
    have hexp : (fun w => linInv4 g₀ g₁ w σ ρ) =
        fun w => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ k ρ) * g₁ w i k := by
      ext w; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
      (fun k _ => ContDiffOn.sum fun i _ => ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁ i k))
      fun k _ => Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
        (fun i _ => ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁ i k))
        fun i _ => Jet4ZeroAt.mul hU hz₀ ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)) (hg₁ i k)
          (hjet i k)).neg hU hz₀
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
        ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁ i k))
  have hlinInv_z : ∀ σ ρ : Fin 4, linInv4 g₀ g₁ z₀ σ ρ = 0 := fun σ ρ => (hlinInv_jet σ ρ).1
  have hlinInv_d1 : ∀ α σ ρ : Fin 4, pderiv4 α (fun z => linInv4 g₀ g₁ z σ ρ) z₀ = 0 :=
    fun α σ ρ => (hlinInv_jet σ ρ).2 α
  have hGam_z : ∀ σ r s : Fin 4, linChristoffel4 g₀ g₁ z₀ σ r s = 0 := fun σ r s => by
    unfold linChristoffel4
    simp only [hB₁_z, hlinInv_z, mul_zero, zero_mul, add_zero, Finset.sum_const_zero]
  have hd_at : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f U → DifferentiableAt ℝ f z₀ :=
    fun hf => (hf.contDiffAt (hU.mem_nhds hz₀)).differentiableAt (by simp [smoothOrder])
  have hp_Gam : ∀ α σ r s : Fin 4,
      pderiv4 α (fun z => linChristoffel4 g₀ g₁ z σ r s) z₀ =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g₀ z₀)⁻¹ σ ρ *
          pderiv4 α (fun z => christoffelB4 g₁ z ρ r s) z₀ := by
    intro α σ r s
    unfold linChristoffel4
    rw [pderiv4_const_mul
          (DifferentiableAt.fun_sum fun ρ _ =>
            ((hd_at (hinv₀_cd σ ρ)).fun_mul (hd_at (hB₁_cd ρ r s))).fun_add
              ((hd_at (hlinInv_cd σ ρ)).fun_mul (hd_at (hB₀_cd ρ r s)))) (1 / 2 : ℝ) α,
        pderiv4_sum Finset.univ
          (fun ρ _ =>
            ((hd_at (hinv₀_cd σ ρ)).fun_mul (hd_at (hB₁_cd ρ r s))).fun_add
              ((hd_at (hlinInv_cd σ ρ)).fun_mul (hd_at (hB₀_cd ρ r s)))) α]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_add ((hd_at (hinv₀_cd σ ρ)).fun_mul (hd_at (hB₁_cd ρ r s)))
          ((hd_at (hlinInv_cd σ ρ)).fun_mul (hd_at (hB₀_cd ρ r s))) α,
        pderiv4_mul (hd_at (hinv₀_cd σ ρ)) (hd_at (hB₁_cd ρ r s)) α,
        pderiv4_mul (hd_at (hlinInv_cd σ ρ)) (hd_at (hB₀_cd ρ r s)) α,
        hB₁_z ρ r s, hlinInv_z σ ρ, hlinInv_d1 α σ ρ]
    ring
  unfold linRicci4 linRiemann4
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [hGam_z, zero_mul, mul_zero, add_zero, sub_zero, Finset.sum_const_zero,
    hp_Gam σ σ ν μ, hp_Gam ν σ σ μ, Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]

/-- Whenever `g₁` vanishes to order `2` at `z₀` (`Jet4ZeroAt 2 z₀`), every lower-order background
Christoffel term in `pderiv4 α (linRicci4 g₀ g₁ · μ ν) z₀` vanishes identically for EVERY direction
`α : Fin 4` (covering both Stage 4 with `α ∈ {2, 3}` and Stage 5 with `α = 0`). -/
theorem pderiv4_linRicci4_eq_of_jet4ZeroAt_two {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {g₀ g₁ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₀ z a d) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₁ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁ z a d) U)
    (hjet : ∀ a d : Fin 4, Jet4ZeroAt 2 z₀ (fun z => g₁ z a d))
    (α μ ν : Fin 4) :
    pderiv4 α (fun w => linRicci4 g₀ g₁ w μ ν) z₀ =
      (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, (g₀ z₀)⁻¹ σ ρ *
        (pderiv4 α (fun w => pderiv4 σ (fun z => christoffelB4 g₁ z ρ ν μ) w) z₀ -
         pderiv4 α (fun w => pderiv4 ν (fun z => christoffelB4 g₁ z ρ σ μ) w) z₀) := by
  have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => M w i j) U) →
      ContDiffOn ℝ smoothOrder (fun w => (M w).det) U := by
    intro M hM
    have hfn : (fun w => (M w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
      ext w; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four]
    rw [hfn]
    exact ContDiffOn.sum fun σ _ =>
      contDiffOn_const.mul ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  have hinv₀_cd : ∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => (g₀ w)⁻¹ i j) U := by
    intro i j
    have heq : (fun w => (g₀ w)⁻¹ i j) =
        fun w => ((g₀ w).det)⁻¹ * ((g₀ w).updateRow j (Pi.single i 1)).det := by
      ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
    rw [heq]
    refine ((hdet_cd g₀ hg₀).inv hdet₀).mul (hdet_cd _ fun r s => ?_)
    by_cases hr : r = j
    · subst hr; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne hr]; exact hg₀ r s
  have hB₀_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₀ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hU r (hg₀ s ρ)).add
        (contDiffOn_smooth_pderiv4 hU s (hg₀ r ρ))).sub
        (contDiffOn_smooth_pderiv4 hU ρ (hg₀ r s))
  have hGam₀_cd : ∀ σ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffel4 g₀ w σ r s) U :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv₀_cd σ ρ).mul (hB₀_cd ρ r s))
  have hB₁_cd : ∀ ρ r s : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₁ w ρ r s) U :=
    fun ρ r s =>
      ((contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ)).add
        (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ))).sub
        (contDiffOn_smooth_pderiv4 hU ρ (hg₁ r s))
  have hB₁_jet : ∀ ρ r s : Fin 4, Jet4ZeroAt 1 z₀ (fun w => christoffelB4 g₁ w ρ r s) :=
    fun ρ r s =>
      (((hjet s ρ).2 r).add hU hz₀
        (contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ))
        (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ))
        ((hjet r ρ).2 s)).sub hU hz₀
        ((contDiffOn_smooth_pderiv4 hU r (hg₁ s ρ)).add (contDiffOn_smooth_pderiv4 hU s (hg₁ r ρ)))
        (contDiffOn_smooth_pderiv4 hU ρ (hg₁ r s))
        ((hjet r s).2 ρ)
  have hlinInv_cd : ∀ σ ρ : Fin 4, ContDiffOn ℝ smoothOrder (fun w => linInv4 g₀ g₁ w σ ρ) U := by
    intro σ ρ
    have hexp : (fun w => linInv4 g₀ g₁ w σ ρ) =
        fun w => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ k ρ) * g₁ w i k := by
      ext w; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
      ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁ i k)).neg
  have hlinInv_jet : ∀ σ ρ : Fin 4, Jet4ZeroAt 2 z₀ (fun w => linInv4 g₀ g₁ w σ ρ) := by
    intro σ ρ
    have hexp : (fun w => linInv4 g₀ g₁ w σ ρ) =
        fun w => -∑ k : Fin 4, ∑ i : Fin 4, ((g₀ w)⁻¹ σ i * (g₀ w)⁻¹ k ρ) * g₁ w i k := by
      ext w; simp [linInv4, Matrix.mul_apply, Finset.sum_mul]; congr 1
      ext k; exact Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    exact (Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
      (fun k _ => ContDiffOn.sum fun i _ => ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁ i k))
      fun k _ => Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
        (fun i _ => ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁ i k))
        fun i _ => Jet4ZeroAt.mul hU hz₀ ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)) (hg₁ i k)
          (hjet i k)).neg hU hz₀
      (ContDiffOn.sum fun k _ => ContDiffOn.sum fun i _ =>
        ((hinv₀_cd σ i).mul (hinv₀_cd k ρ)).mul (hg₁ i k))
  have hlinGam_cd : ∀ σ r s : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => linChristoffel4 g₀ g₁ w σ r s) U :=
    fun σ r s =>
      contDiffOn_const.mul (ContDiffOn.sum fun ρ _ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
  have hlinGam_jet : ∀ σ r s : Fin 4,
      Jet4ZeroAt 1 z₀ (fun w => linChristoffel4 g₀ g₁ w σ r s) := by
    intro σ r s
    unfold linChristoffel4
    exact (Jet4ZeroAt.finset_sum hU hz₀ Finset.univ
      (fun ρ _ => ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
      fun ρ _ =>
        (Jet4ZeroAt.mul hU hz₀ (hinv₀_cd σ ρ) (hB₁_cd ρ r s) (hB₁_jet ρ r s)).add hU hz₀
          ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)) ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s))
          (by
            have hc : (fun w => linInv4 g₀ g₁ w σ ρ * christoffelB4 g₀ w ρ r s) =
                fun w => christoffelB4 g₀ w ρ r s * linInv4 g₀ g₁ w σ ρ := by ext w; ring
            rw [hc]
            exact Jet4ZeroAt.mul hU hz₀ (hB₀_cd ρ r s) (hlinInv_cd σ ρ)
              ((hlinInv_jet σ ρ).of_le (by omega)))).const_mul hU hz₀ (1 / 2 : ℝ)
      (ContDiffOn.sum fun ρ _ =>
        ((hinv₀_cd σ ρ).mul (hB₁_cd ρ r s)).add ((hlinInv_cd σ ρ).mul (hB₀_cd ρ r s)))
  have hd_at_w : ∀ {w : Vec4}, w ∈ U → ∀ {f : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder f U → DifferentiableAt ℝ f w :=
    fun {_} hw {_} hf => (hf.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
  have hB₁_z : ∀ ρ r s : Fin 4, christoffelB4 g₁ z₀ ρ r s = 0 := fun ρ r s => (hB₁_jet ρ r s).1
  have hB₁_d1 : ∀ γ ρ r s : Fin 4, pderiv4 γ (fun w => christoffelB4 g₁ w ρ r s) z₀ = 0 :=
    fun γ ρ r s => (hB₁_jet ρ r s).2 γ
  have hlinInv_z : ∀ σ ρ : Fin 4, linInv4 g₀ g₁ z₀ σ ρ = 0 := fun σ ρ => (hlinInv_jet σ ρ).1.1
  have hlinInv_d1 : ∀ γ σ ρ : Fin 4, pderiv4 γ (fun w => linInv4 g₀ g₁ w σ ρ) z₀ = 0 :=
    fun γ σ ρ => (hlinInv_jet σ ρ).1.2 γ
  have hlinInv_d2 : ∀ γ δ σ ρ : Fin 4,
      pderiv4 γ (pderiv4 δ (fun w => linInv4 g₀ g₁ w σ ρ)) z₀ = 0 :=
    fun γ δ σ ρ => ((hlinInv_jet σ ρ).2 δ).2 γ
  have hp2_Gam : ∀ β σ r s : Fin 4,
      pderiv4 α (fun w => pderiv4 β (fun z => linChristoffel4 g₀ g₁ z σ r s) w) z₀ =
        (1 / 2 : ℝ) * ∑ ρ : Fin 4, (g₀ z₀)⁻¹ σ ρ *
          pderiv4 α (fun w => pderiv4 β (fun z => christoffelB4 g₁ z ρ r s) w) z₀ := by
    intro β σ r s
    have heq_on : EqOn (fun w => pderiv4 β (fun z => linChristoffel4 g₀ g₁ z σ r s) w)
        (fun w => (1 / 2 : ℝ) * ∑ ρ : Fin 4,
          (pderiv4 β (fun z => (g₀ z)⁻¹ σ ρ) w * christoffelB4 g₁ w ρ r s +
           (g₀ w)⁻¹ σ ρ * pderiv4 β (fun z => christoffelB4 g₁ z ρ r s) w +
           pderiv4 β (fun z => linInv4 g₀ g₁ z σ ρ) w * christoffelB4 g₀ w ρ r s +
           linInv4 g₀ g₁ w σ ρ * pderiv4 β (fun z => christoffelB4 g₀ z ρ r s) w)) U := by
      intro w hw
      dsimp only
      unfold linChristoffel4
      rw [pderiv4_const_mul
            (DifferentiableAt.fun_sum fun ρ _ =>
              ((hd_at_w hw (hinv₀_cd σ ρ)).fun_mul (hd_at_w hw (hB₁_cd ρ r s))).fun_add
                ((hd_at_w hw (hlinInv_cd σ ρ)).fun_mul (hd_at_w hw (hB₀_cd ρ r s)))) (1 / 2 : ℝ) β,
          pderiv4_sum Finset.univ
            (fun ρ _ =>
              ((hd_at_w hw (hinv₀_cd σ ρ)).fun_mul (hd_at_w hw (hB₁_cd ρ r s))).fun_add
                ((hd_at_w hw (hlinInv_cd σ ρ)).fun_mul (hd_at_w hw (hB₀_cd ρ r s)))) β]
      congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [pderiv4_add ((hd_at_w hw (hinv₀_cd σ ρ)).fun_mul (hd_at_w hw (hB₁_cd ρ r s)))
            ((hd_at_w hw (hlinInv_cd σ ρ)).fun_mul (hd_at_w hw (hB₀_cd ρ r s))) β,
          pderiv4_mul (hd_at_w hw (hinv₀_cd σ ρ)) (hd_at_w hw (hB₁_cd ρ r s)) β,
          pderiv4_mul (hd_at_w hw (hlinInv_cd σ ρ)) (hd_at_w hw (hB₀_cd ρ r s)) β]
      ring
    rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hz₀) heq_on) α]
    have ht1 : ∀ ρ : Fin 4, ContDiffOn ℝ smoothOrder
        (fun w => pderiv4 β (fun z => (g₀ z)⁻¹ σ ρ) w * christoffelB4 g₁ w ρ r s) U :=
      fun ρ => (contDiffOn_smooth_pderiv4 hU β (hinv₀_cd σ ρ)).mul (hB₁_cd ρ r s)
    have ht2 : ∀ ρ : Fin 4, ContDiffOn ℝ smoothOrder
        (fun w => (g₀ w)⁻¹ σ ρ * pderiv4 β (fun z => christoffelB4 g₁ z ρ r s) w) U :=
      fun ρ => (hinv₀_cd σ ρ).mul (contDiffOn_smooth_pderiv4 hU β (hB₁_cd ρ r s))
    have ht3 : ∀ ρ : Fin 4, ContDiffOn ℝ smoothOrder
        (fun w => pderiv4 β (fun z => linInv4 g₀ g₁ z σ ρ) w * christoffelB4 g₀ w ρ r s) U :=
      fun ρ => (contDiffOn_smooth_pderiv4 hU β (hlinInv_cd σ ρ)).mul (hB₀_cd ρ r s)
    have ht4 : ∀ ρ : Fin 4, ContDiffOn ℝ smoothOrder
        (fun w => linInv4 g₀ g₁ w σ ρ * pderiv4 β (fun z => christoffelB4 g₀ z ρ r s) w) U :=
      fun ρ => (hlinInv_cd σ ρ).mul (contDiffOn_smooth_pderiv4 hU β (hB₀_cd ρ r s))
    rw [pderiv4_const_mul
          (DifferentiableAt.fun_sum fun ρ _ =>
            (((hd_at_w hz₀ (ht1 ρ)).fun_add (hd_at_w hz₀ (ht2 ρ))).fun_add
              (hd_at_w hz₀ (ht3 ρ))).fun_add (hd_at_w hz₀ (ht4 ρ))) (1 / 2 : ℝ) α,
        pderiv4_sum Finset.univ
          (fun ρ _ =>
            (((hd_at_w hz₀ (ht1 ρ)).fun_add (hd_at_w hz₀ (ht2 ρ))).fun_add
              (hd_at_w hz₀ (ht3 ρ))).fun_add (hd_at_w hz₀ (ht4 ρ))) α]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [pderiv4_add (((hd_at_w hz₀ (ht1 ρ)).fun_add (hd_at_w hz₀ (ht2 ρ))).fun_add (hd_at_w hz₀ (ht3 ρ)))
          (hd_at_w hz₀ (ht4 ρ)) α,
        pderiv4_add ((hd_at_w hz₀ (ht1 ρ)).fun_add (hd_at_w hz₀ (ht2 ρ))) (hd_at_w hz₀ (ht3 ρ)) α,
        pderiv4_add (hd_at_w hz₀ (ht1 ρ)) (hd_at_w hz₀ (ht2 ρ)) α,
        pderiv4_mul (hd_at_w hz₀ (contDiffOn_smooth_pderiv4 hU β (hinv₀_cd σ ρ))) (hd_at_w hz₀ (hB₁_cd ρ r s)) α,
        pderiv4_mul (hd_at_w hz₀ (hinv₀_cd σ ρ)) (hd_at_w hz₀ (contDiffOn_smooth_pderiv4 hU β (hB₁_cd ρ r s))) α,
        pderiv4_mul (hd_at_w hz₀ (contDiffOn_smooth_pderiv4 hU β (hlinInv_cd σ ρ))) (hd_at_w hz₀ (hB₀_cd ρ r s)) α,
        pderiv4_mul (hd_at_w hz₀ (hlinInv_cd σ ρ)) (hd_at_w hz₀ (contDiffOn_smooth_pderiv4 hU β (hB₀_cd ρ r s))) α,
        hB₁_z ρ r s, hB₁_d1 α ρ r s, hB₁_d1 β ρ r s,
        hlinInv_z σ ρ, hlinInv_d1 α σ ρ, hlinInv_d1 β σ ρ, hlinInv_d2 α β σ ρ]
    ring
  have hquad_zero : ∀ σ lam : Fin 4,
      pderiv4 α (fun w =>
        linChristoffel4 g₀ g₁ w σ σ lam * christoffel4 g₀ w lam ν μ +
        christoffel4 g₀ w σ σ lam * linChristoffel4 g₀ g₁ w lam ν μ -
        linChristoffel4 g₀ g₁ w σ ν lam * christoffel4 g₀ w lam σ μ -
        christoffel4 g₀ w σ ν lam * linChristoffel4 g₀ g₁ w lam σ μ) z₀ = 0 := by
    intro σ lam
    have mul_r : ∀ {A B : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder A U → ContDiffOn ℝ smoothOrder B U →
        Jet4ZeroAt 1 z₀ A → Jet4ZeroAt 1 z₀ (fun w => A w * B w) := fun {A B} hA hB hAz => by
      have hc : (fun w => A w * B w) = fun w => B w * A w := by ext w; ring
      rw [hc]; exact Jet4ZeroAt.mul hU hz₀ hB hA hAz
    have j1 := mul_r (hlinGam_cd σ σ lam) (hGam₀_cd lam ν μ) (hlinGam_jet σ σ lam)
    have j2 := Jet4ZeroAt.mul hU hz₀ (hGam₀_cd σ σ lam) (hlinGam_cd lam ν μ) (hlinGam_jet lam ν μ)
    have j3 := mul_r (hlinGam_cd σ ν lam) (hGam₀_cd lam σ μ) (hlinGam_jet σ ν lam)
    have j4 := Jet4ZeroAt.mul hU hz₀ (hGam₀_cd σ ν lam) (hlinGam_cd lam σ μ) (hlinGam_jet lam σ μ)
    have jtot := ((j1.add hU hz₀ ((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ))
      ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ)) j2).sub hU hz₀
      (((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ)))
      ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ)) j3).sub hU hz₀
      ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
        ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
        ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ)))
      ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ)) j4
    exact jtot.2 α
  unfold linRicci4 linRiemann4
  have hterm_cd : ∀ σ : Fin 4, ContDiffOn ℝ smoothOrder
      (fun w => pderiv4 σ (fun z => linChristoffel4 g₀ g₁ z σ ν μ) w -
        pderiv4 ν (fun z => linChristoffel4 g₀ g₁ z σ σ μ) w +
        ∑ lam : Fin 4,
          (linChristoffel4 g₀ g₁ w σ σ lam * christoffel4 g₀ w lam ν μ +
           christoffel4 g₀ w σ σ lam * linChristoffel4 g₀ g₁ w lam ν μ -
           linChristoffel4 g₀ g₁ w σ ν lam * christoffel4 g₀ w lam σ μ -
           christoffel4 g₀ w σ ν lam * linChristoffel4 g₀ g₁ w lam σ μ)) U :=
    fun σ =>
      ((contDiffOn_smooth_pderiv4 hU σ (hlinGam_cd σ ν μ)).sub
        (contDiffOn_smooth_pderiv4 hU ν (hlinGam_cd σ σ μ))).add
        (ContDiffOn.sum fun lam _ =>
          ((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
            ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
            ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ))).sub
            ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ)))
  rw [pderiv4_sum Finset.univ (fun σ _ => hd_at_w hz₀ (hterm_cd σ)) α, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hd_s1 := hd_at_w hz₀ (contDiffOn_smooth_pderiv4 hU σ (hlinGam_cd σ ν μ))
  have hd_s2 := hd_at_w hz₀ (contDiffOn_smooth_pderiv4 hU ν (hlinGam_cd σ σ μ))
  have hd_q : ∀ lam : Fin 4, DifferentiableAt ℝ
      (fun w => linChristoffel4 g₀ g₁ w σ σ lam * christoffel4 g₀ w lam ν μ +
        christoffel4 g₀ w σ σ lam * linChristoffel4 g₀ g₁ w lam ν μ -
        linChristoffel4 g₀ g₁ w σ ν lam * christoffel4 g₀ w lam σ μ -
        christoffel4 g₀ w σ ν lam * linChristoffel4 g₀ g₁ w lam σ μ) z₀ :=
    fun lam => hd_at_w hz₀
      (((((hlinGam_cd σ σ lam).mul (hGam₀_cd lam ν μ)).add
        ((hGam₀_cd σ σ lam).mul (hlinGam_cd lam ν μ))).sub
        ((hlinGam_cd σ ν lam).mul (hGam₀_cd lam σ μ))).sub
        ((hGam₀_cd σ ν lam).mul (hlinGam_cd lam σ μ)))
  rw [pderiv4_add (hd_s1.fun_sub hd_s2) (DifferentiableAt.fun_sum fun lam _ => hd_q lam) α,
      pderiv4_sub hd_s1 hd_s2 α,
      pderiv4_sum Finset.univ (fun lam _ => hd_q lam) α]
  simp only [hquad_zero, Finset.sum_const_zero, add_zero, hp2_Gam σ σ ν μ, hp2_Gam ν σ σ μ,
    Finset.mul_sum, ← Finset.sum_sub_distrib, mul_sub]

/-! ### 3. Exact Top-Order (`l ∈ {3, 4, 5}`) Planar Symbols of the Kerr Stage Operators -/

@[simp] lemma pderiv4_zero_fn (μ : Fin 4) :
    pderiv4 μ (fun _ : Vec4 => (0 : ℝ)) = fun _ => 0 := by
  ext z; exact pderiv4_const μ 0 z

/-- Upgraded product rule for `Jet4ZeroAt`: if `a z₀ = 0` (`Jet4ZeroAt 0 z₀ a`) and `g` vanishes to
order `m` at `z₀`, then `a * g` vanishes to order `m + 1` at `z₀`. -/
lemma Jet4ZeroAt.mul_of_zero_left {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {m : ℕ} {a g : Vec4 → ℝ}
    (ha_cd : ContDiffOn ℝ smoothOrder a U) (hg_cd : ContDiffOn ℝ smoothOrder g U)
    (ha0 : a z₀ = 0) (hg : Jet4ZeroAt m z₀ g) :
    Jet4ZeroAt (m + 1) z₀ (fun z => a z * g z) := by
  induction m generalizing g with
  | zero =>
    dsimp only [Jet4ZeroAt] at hg
    refine ⟨by dsimp only [Jet4ZeroAt]; rw [ha0, zero_mul], fun μ => ?_⟩
    dsimp only [Jet4ZeroAt]
    rw [pderiv4_mul
          ((ha_cd.contDiffAt (hU.mem_nhds hz₀)).differentiableAt (by simp [smoothOrder]))
          ((hg_cd.contDiffAt (hU.mem_nhds hz₀)).differentiableAt (by simp [smoothOrder])) μ,
        ha0, hg]
    ring
  | succ m ih =>
    refine ⟨ih hg_cd hg.1, fun μ => ?_⟩
    have hda := contDiffOn_smooth_pderiv4 hU μ ha_cd
    have hdg := contDiffOn_smooth_pderiv4 hU μ hg_cd
    have h1 : Jet4ZeroAt (m + 1) z₀ (fun z => pderiv4 μ a z * g z) :=
      Jet4ZeroAt.mul hU hz₀ hda hg_cd hg
    have h2 : Jet4ZeroAt (m + 1) z₀ (fun z => a z * pderiv4 μ g z) :=
      ih hdg (hg.2 μ)
    refine (h1.add hU hz₀ (hda.mul hg_cd) (ha_cd.mul hdg) h2).congr_on hU hz₀ fun w hw => ?_
    exact (pderiv4_mul
      ((ha_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder]))
      ((hg_cd.contDiffAt (hU.mem_nhds hw)).differentiableAt (by simp [smoothOrder])) μ).symm

/-- Jet-perturbation congruence for `linRicci4`: two metric perturbations differing by
`Jet4ZeroAt 2 z₀` have identical `linRicci4` at `z₀`. -/
lemma linRicci4_eq_of_sub_jet4ZeroAt_two {U : Set Vec4} (hU : IsOpen U) {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {g₀ g₁ g₂ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₀ z a d) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₁ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁ z a d) U)
    (hg₂ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₂ z a d) U)
    (hsub : ∀ a d : Fin 4, Jet4ZeroAt 2 z₀ (fun z => g₁ z a d - g₂ z a d))
    (μ ν : Fin 4) :
    linRicci4 g₀ g₁ z₀ μ ν = linRicci4 g₀ g₂ z₀ μ ν := by
  let δg : Sym2Field4 := fun w => g₁ w - g₂ w
  have hδg : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => δg z a d) U :=
    fun a d => (hg₁ a d).sub (hg₂ a d)
  have hlin := linRicci4_and_pderiv4_linear_on (g₀ := g₀) (g₁ := δg) (g₂ := g₂) hU
    (fun a d => (hg₀ a d).of_le (WithTop.coe_le_coe.mpr le_top)) hdet₀
    (fun a d => (hδg a d).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun a d => (hg₂ a d).of_le (WithTop.coe_le_coe.mpr le_top))
  have hsum : (fun w : Vec4 => δg w + g₂ w) = g₁ := by ext w a d; simp [δg]
  have hadd := hlin.1 z₀ hz₀ μ ν
  rw [hsum] at hadd
  have hzero : linRicci4 g₀ δg z₀ μ ν = 0 :=
    Jet4ZeroAt.linRicci4 hU hz₀ hg₀ hdet₀ hδg (m := 0) hsub μ ν
  rw [hadd, hzero, zero_add]

/-- Jet-perturbation congruence for `pderiv4 α (linRicci4)`: two metric perturbations differing by
`Jet4ZeroAt 3 z₀` have identical `pderiv4 α (linRicci4)` at `z₀`. -/
lemma pderiv4_linRicci4_eq_of_sub_jet4ZeroAt_three {U : Set Vec4} (hU : IsOpen U)
    {z₀ : Vec4} (hz₀ : z₀ ∈ U)
    {g₀ g₁ g₂ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₀ z a d) U)
    (hdet₀ : ∀ z ∈ U, (g₀ z).det ≠ 0)
    (hg₁ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₁ z a d) U)
    (hg₂ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₂ z a d) U)
    (hsub : ∀ a d : Fin 4, Jet4ZeroAt 3 z₀ (fun z => g₁ z a d - g₂ z a d))
    (α μ ν : Fin 4) :
    pderiv4 α (fun w => linRicci4 g₀ g₁ w μ ν) z₀ =
      pderiv4 α (fun w => linRicci4 g₀ g₂ w μ ν) z₀ := by
  let δg : Sym2Field4 := fun w => g₁ w - g₂ w
  have hδg : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => δg z a d) U :=
    fun a d => (hg₁ a d).sub (hg₂ a d)
  have hlin := linRicci4_and_pderiv4_linear_on (g₀ := g₀) (g₁ := δg) (g₂ := g₂) hU
    (fun a d => (hg₀ a d).of_le (WithTop.coe_le_coe.mpr le_top)) hdet₀
    (fun a d => (hδg a d).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun a d => (hg₂ a d).of_le (WithTop.coe_le_coe.mpr le_top))
  have hsum : (fun w : Vec4 => δg w + g₂ w) = g₁ := by ext w a d; simp [δg]
  have hadd := hlin.2.2.1 z₀ hz₀ α μ ν
  rw [hsum] at hadd
  have hzero : pderiv4 α (fun w => linRicci4 g₀ δg w μ ν) z₀ = 0 :=
    (Jet4ZeroAt.linRicci4 hU hz₀ hg₀ hdet₀ hδg (m := 1) hsub μ ν).2 α
  rw [hadd, hzero, zero_add]

/-- Planar function lifted to `Vec4` via `(z 2, z 3)`. -/
def liftPt2_4 (g : Pt2 → ℝ) (z : Vec4) : ℝ := g (z 2, z 3)

/-- `z 0`-multiplied planar function lifted to `Vec4`: `z ↦ z 0 * g (z 2, z 3)`. -/
def uMulPt2_4 (g : Pt2 → ℝ) (z : Vec4) : ℝ := z 0 * g (z 2, z 3)

/-- `(1/2) (z 0)^2`-multiplied horizon function: `z ↦ (1/2) * (z 0)^2 * q (projH4 z)`. -/
def uSqHalfProj4 (q : Vec4 → ℝ) (z : Vec4) : ℝ := (1 / 2 : ℝ) * (z 0) ^ 2 * q (projH4 z)

lemma contDiff_liftPt2_4 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (liftPt2_4 g) :=
  hg.comp (((coordCLM4 2).contDiff).prodMk ((coordCLM4 3).contDiff))

lemma contDiff_uMulPt2_4 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (uMulPt2_4 g) :=
  (coordCLM4 0).contDiff.mul (contDiff_liftPt2_4 hg)

lemma liftPt2_4_comp_projH4 (g : Pt2 → ℝ) :
    (fun z => liftPt2_4 g (projH4 z)) = liftPt2_4 g := by
  ext z; simp [liftPt2_4]

lemma differentiableAt_coord0 (z : Vec4) :
    DifferentiableAt ℝ (fun w : Vec4 => w 0) z :=
  (coordCLM4 0).differentiableAt

@[simp] lemma liftPt2_4_slicePt4 (g : Pt2 → ℝ) (p : Pt2) :
    liftPt2_4 g (slicePt4 p) = g p := by
  simp [liftPt2_4, slicePt4]

@[simp] lemma uMulPt2_4_slicePt4 (g : Pt2 → ℝ) (p : Pt2) :
    uMulPt2_4 g (slicePt4 p) = 0 := by
  simp [uMulPt2_4, slicePt4]

@[simp] lemma pderiv4_zero_liftPt2_4 (g : Pt2 → ℝ) :
    pderiv4 0 (liftPt2_4 g) = fun _ => 0 := by
  ext z
  have hfn : liftPt2_4 g = fun w => liftPt2_4 g (projH4 w) := by
    ext w; simp [liftPt2_4]
  rw [hfn]; exact pderiv4_comp_projH4_zero (liftPt2_4 g) z

@[simp] lemma pderiv4_one_liftPt2_4 (g : Pt2 → ℝ) :
    pderiv4 1 (liftPt2_4 g) = fun _ => 0 := by
  ext z
  have hline : HasDerivAt (fun s : ℝ => liftPt2_4 g (z + s • basisVec4 1)) 0 0 := by
    have hconst : (fun s : ℝ => liftPt2_4 g (z + s • basisVec4 1)) = fun _ => g (z 2, z 3) := by
      ext s; simp [liftPt2_4, basisVec4_apply]
    rw [hconst]; exact hasDerivAt_const 0 _
  by_cases hd : DifferentiableAt ℝ (liftPt2_4 g) z
  · exact pderiv4_eq_of_hasDerivAt hd hline
  · unfold pderiv4; rw [fderiv_zero_of_not_differentiableAt hd]; simp

lemma pderiv4_two_liftPt2_4 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    pderiv4 2 (liftPt2_4 g) = liftPt2_4 (pderivX g) := by
  ext z; exact (pderiv4_two_three_liftPt2 hg z).1

lemma pderiv4_three_liftPt2_4 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    pderiv4 3 (liftPt2_4 g) = liftPt2_4 (pderivY g) := by
  ext z; exact (pderiv4_two_three_liftPt2 hg z).2

lemma pderiv4_zero_uMulPt2_4 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    pderiv4 0 (uMulPt2_4 g) = liftPt2_4 g := by
  ext z
  change pderiv4 0 (fun w : Vec4 => w 0 * liftPt2_4 g w) z = liftPt2_4 g z
  rw [pderiv4_mul (differentiableAt_coord0 z)
        ((contDiff_liftPt2_4 hg).differentiable (by simp [smoothOrder]) z) 0,
      pderiv4_coord 0 0 z, pderiv4_zero_liftPt2_4]
  simp

lemma pderiv4_one_uMulPt2_4 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    pderiv4 1 (uMulPt2_4 g) = fun _ => 0 := by
  ext z
  change pderiv4 1 (fun w : Vec4 => w 0 * liftPt2_4 g w) z = 0
  rw [pderiv4_mul (differentiableAt_coord0 z)
        ((contDiff_liftPt2_4 hg).differentiable (by simp [smoothOrder]) z) 1,
      pderiv4_coord 1 0 z, pderiv4_one_liftPt2_4]
  simp

lemma pderiv4_two_uMulPt2_4 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    pderiv4 2 (uMulPt2_4 g) = uMulPt2_4 (pderivX g) := by
  ext z
  change pderiv4 2 (fun w : Vec4 => w 0 * liftPt2_4 g w) z = z 0 * pderivX g (z 2, z 3)
  rw [pderiv4_mul (differentiableAt_coord0 z)
        ((contDiff_liftPt2_4 hg).differentiable (by simp [smoothOrder]) z) 2,
      pderiv4_coord 2 0 z, pderiv4_two_liftPt2_4 hg]
  simp [liftPt2_4]

lemma pderiv4_three_uMulPt2_4 {g : Pt2 → ℝ} (hg : ContDiff ℝ smoothOrder g) :
    pderiv4 3 (uMulPt2_4 g) = uMulPt2_4 (pderivY g) := by
  ext z
  change pderiv4 3 (fun w : Vec4 => w 0 * liftPt2_4 g w) z = z 0 * pderivY g (z 2, z 3)
  rw [pderiv4_mul (differentiableAt_coord0 z)
        ((contDiff_liftPt2_4 hg).differentiable (by simp [smoothOrder]) z) 3,
      pderiv4_coord 3 0 z, pderiv4_three_liftPt2_4 hg]
  simp [liftPt2_4]

lemma pderiv4_two_coord0_mul_at_slicePt4 {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {q : Vec4 → ℝ} (hq_cd : ContDiffOn ℝ smoothOrder q (cylH4 0 2))
    (hq0 : q (slicePt4 p₀) = 0) (α β : Fin 4) :
    pderiv4 α (pderiv4 β (fun z => z 0 * q (projH4 z))) (slicePt4 p₀) =
      (if α = 0 ∧ β ≠ 0 then pderiv4 β q (slicePt4 p₀) else 0) +
      (if β = 0 ∧ α ≠ 0 then pderiv4 α q (slicePt4 p₀) else 0) := by
  have hopen := isOpen_cylH4 0 2
  have hz₀ : slicePt4 p₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  have hqp_cd : ContDiffOn ℝ smoothOrder (fun z => q (projH4 z)) (cylH4 0 2) :=
    hq_cd.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
    (coordCLM4 0).contDiff.contDiffOn
  have hd_w : ∀ {w : Vec4}, w ∈ cylH4 0 2 → ∀ {f : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder f (cylH4 0 2) → DifferentiableAt ℝ f w :=
    fun {_} hw {_} hf => (hf.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
  have hp_c0 : ∀ (γ : Fin 4) (w : Vec4),
      pderiv4 γ (fun z : Vec4 => z 0) w = if γ = 0 then 1 else 0 := by
    intro γ w
    rw [pderiv4_coord γ 0 w]
    fin_cases γ <;> simp
  have heq_β : EqOn (pderiv4 β (fun z => z 0 * q (projH4 z)))
      (fun w => (if β = 0 then (1 : ℝ) else 0) * q (projH4 w) +
        w 0 * pderiv4 β (fun z => q (projH4 z)) w) (cylH4 0 2) := by
    intro w hw
    rw [pderiv4_mul (hd_w hw hu) (hd_w hw hqp_cd) β, hp_c0 β w]
  rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hz₀) heq_β) α,
      pderiv4_add ((differentiableAt_const _).fun_mul (hd_w hz₀ hqp_cd))
        ((hd_w hz₀ hu).fun_mul (hd_w hz₀ (contDiffOn_smooth_pderiv4 hopen β hqp_cd))) α,
      pderiv4_const_mul (hd_w hz₀ hqp_cd) _ α,
      pderiv4_mul (hd_w hz₀ hu) (hd_w hz₀ (contDiffOn_smooth_pderiv4 hopen β hqp_cd)) α,
      hp_c0 α (slicePt4 p₀), slicePt4_zero, zero_mul, add_zero]
  have hp_proj : ∀ γ : Fin 4,
      pderiv4 γ (fun z => q (projH4 z)) (slicePt4 p₀) =
        if γ = 0 then 0 else pderiv4 γ q (slicePt4 p₀) := by
    intro γ
    by_cases hγ : γ = 0
    · subst hγ; simp [pderiv4_comp_projH4_zero]
    · simp only [hγ, ↓reduceIte]
      have hd_proj : DifferentiableAt ℝ q (projH4 (slicePt4 p₀)) := by
        rw [projH4_slicePt4]; exact hd_w hz₀ hq_cd
      simpa [projH4_slicePt4] using pderiv4_comp_projH4_ne_zero hd_proj hγ
  let _ := hq0
  rw [hp_proj α, hp_proj β]
  by_cases hα : α = 0 <;> by_cases hβ : β = 0 <;> simp [hα, hβ]

lemma pderiv4_zero_two_uSqHalfProj4_at_slicePt4 {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {q : Vec4 → ℝ} (hq_cd : ContDiffOn ℝ smoothOrder q (cylH4 0 2))
    (hq0 : q (slicePt4 p₀) = 0) (α β : Fin 4) :
    pderiv4 0 (pderiv4 α (pderiv4 β (uSqHalfProj4 q))) (slicePt4 p₀) =
      (if α = 0 ∧ β ≠ 0 then pderiv4 β q (slicePt4 p₀) else 0) +
      (if β = 0 ∧ α ≠ 0 then pderiv4 α q (slicePt4 p₀) else 0) := by
  have hopen := isOpen_cylH4 0 2
  have hz₀ : slicePt4 p₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  have hqp_cd : ContDiffOn ℝ smoothOrder (fun z => q (projH4 z)) (cylH4 0 2) :=
    hq_cd.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
    (coordCLM4 0).contDiff.contDiffOn
  have husq : ContDiffOn ℝ smoothOrder (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) (cylH4 0 2) :=
    contDiffOn_const.mul (hu.pow 2)
  have hd_w : ∀ {w : Vec4}, w ∈ cylH4 0 2 → ∀ {f : Vec4 → ℝ},
      ContDiffOn ℝ smoothOrder f (cylH4 0 2) → DifferentiableAt ℝ f w :=
    fun {_} hw {_} hf => (hf.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
  have hp_usq : ∀ (γ : Fin 4) (w : Vec4),
      pderiv4 γ (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) w =
        if γ = 0 then w 0 else 0 := by
    intro γ w
    have hrew : (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) =
        fun z => (1 / 2 : ℝ) * (z 0 * z 0) := by ext z; ring
    rw [hrew, pderiv4_const_mul ((differentiableAt_coord0 w).fun_mul (differentiableAt_coord0 w)) _ γ,
        pderiv4_mul (differentiableAt_coord0 w) (differentiableAt_coord0 w) γ,
        pderiv4_coord γ 0 w]
    fin_cases γ <;> simp; ring
  by_cases hβ : β = 0
  · subst hβ
    have heq1 : EqOn (pderiv4 0 (uSqHalfProj4 q))
        (fun w => w 0 * q (projH4 w)) (cylH4 0 2) := by
      intro w hw
      unfold uSqHalfProj4
      rw [pderiv4_mul (hd_w hw husq) (hd_w hw hqp_cd) 0, hp_usq 0 w,
          pderiv4_comp_projH4_zero]
      simp
    have heq2 : EqOn (pderiv4 α (pderiv4 0 (uSqHalfProj4 q)))
        (pderiv4 α (fun w => w 0 * q (projH4 w))) (cylH4 0 2) := fun w hw =>
      pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hw) heq1) α
    rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hz₀) heq2) 0,
        pderiv4_comm 0 α (((contDiffOn_smooth_pderiv4 hopen α (hu.mul hqp_cd)) |> fun _ =>
          ((hu.mul hqp_cd).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt (hopen.mem_nhds hz₀))),
        pderiv4_two_coord0_mul_at_slicePt4 hp₀ hq_cd hq0 α 0]
  · have heq1 : EqOn (pderiv4 β (uSqHalfProj4 q))
        (uSqHalfProj4 (pderiv4 β q)) (cylH4 0 2) := by
      intro w hw
      unfold uSqHalfProj4
      rw [pderiv4_mul (hd_w hw husq) (hd_w hw hqp_cd) β, hp_usq β w,
          pderiv4_comp_projH4_ne_zero (hd_w (projH4_mem_cylH4.mpr hw) hq_cd) hβ]
      simp [hβ]
    have heq2 : EqOn (pderiv4 α (pderiv4 β (uSqHalfProj4 q)))
        (pderiv4 α (uSqHalfProj4 (pderiv4 β q))) (cylH4 0 2) := fun w hw =>
      pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hw) heq1) α
    rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hz₀) heq2) 0]
    have hdq_cd := contDiffOn_smooth_pderiv4 hopen β hq_cd
    have hdqp_cd : ContDiffOn ℝ smoothOrder (fun z => pderiv4 β q (projH4 z)) (cylH4 0 2) :=
      hdq_cd.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
    by_cases hα : α = 0
    · subst hα
      have heq3 : EqOn (pderiv4 0 (uSqHalfProj4 (pderiv4 β q)))
          (fun w => w 0 * pderiv4 β q (projH4 w)) (cylH4 0 2) := by
        intro w hw
        unfold uSqHalfProj4
        rw [pderiv4_mul (hd_w hw husq) (hd_w hw hdqp_cd) 0, hp_usq 0 w,
            pderiv4_comp_projH4_zero]
        simp
      have hp0_c0 : pderiv4 0 (fun z : Vec4 => z 0) (slicePt4 p₀) = 1 := by
        rw [pderiv4_coord 0 0 (slicePt4 p₀)]; simp
      rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hz₀) heq3) 0,
          pderiv4_mul (hd_w hz₀ hu) (hd_w hz₀ hdqp_cd) 0,
          hp0_c0, pderiv4_comp_projH4_zero]
      simp [hβ, projH4_slicePt4]
    · have heq3 : EqOn (pderiv4 α (uSqHalfProj4 (pderiv4 β q)))
          (uSqHalfProj4 (pderiv4 α (pderiv4 β q))) (cylH4 0 2) := by
        intro w hw
        unfold uSqHalfProj4
        rw [pderiv4_mul (hd_w hw husq) (hd_w hw hdqp_cd) α, hp_usq α w,
            pderiv4_comp_projH4_ne_zero (hd_w (projH4_mem_cylH4.mpr hw) hdq_cd) hα]
        simp [hα]
      have hd2q_cd := contDiffOn_smooth_pderiv4 hopen α hdq_cd
      have hd2qp_cd : ContDiffOn ℝ smoothOrder (fun z => pderiv4 α (pderiv4 β q) (projH4 z)) (cylH4 0 2) :=
        hd2q_cd.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
      rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hz₀) heq3) 0]
      unfold uSqHalfProj4
      rw [pderiv4_mul (hd_w hz₀ husq) (hd_w hz₀ hd2qp_cd) 0, hp_usq 0 (slicePt4 p₀),
          pderiv4_comp_projH4_zero]
      simp [hα, hβ]

lemma taylorMon2_top_derivs (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5) (p₀ : Pt2) :
    let M := taylorMon2 l p₀
    M p₀ = 0 ∧ pderivX M p₀ = 0 ∧ pderivY M p₀ = 0 ∧
    pderivX (pderivX M) p₀ = (if l = 3 then 1 else 0) ∧
    pderivX (pderivY M) p₀ = (if l = 4 then 1 else 0) ∧
    pderivY (pderivX M) p₀ = (if l = 4 then 1 else 0) ∧
    pderivY (pderivY M) p₀ = (if l = 5 then 1 else 0) ∧
    XYJetZeroAt 1 p₀ (liftPt2_4 M) := by
  have h0 := iterPDeriv_taylorMon2 l 0 p₀
  have h1 := iterPDeriv_taylorMon2 l 1 p₀
  have h2 := iterPDeriv_taylorMon2 l 2 p₀
  have h3 := iterPDeriv_taylorMon2 l 3 p₀
  have h4 := iterPDeriv_taylorMon2 l 4 p₀
  have h5 := iterPDeriv_taylorMon2 l 5 p₀
  simp only [dirs2, iterPDeriv, pderivDir, ↓reduceIte, Bool.false_eq_true] at h0 h1 h2 h3 h4 h5
  have hl0 : l ≠ 0 := by rcases hl with rfl | rfl | rfl <;> decide
  have hl1 : l ≠ 1 := by rcases hl with rfl | rfl | rfl <;> decide
  have hl2 : l ≠ 2 := by rcases hl with rfl | rfl | rfl <;> decide
  simp only [hl0, hl1, hl2, ↓reduceIte] at h0 h1 h2
  have h4' : pderivY (pderivX (taylorMon2 l p₀)) p₀ = if l = 4 then 1 else 0 :=
    (pderivX_pderivY_comm (contDiff_taylorMon2 l p₀) p₀).symm.trans h4
  refine ⟨h0, h1, h2, h3, h4, h4', h5, ?_⟩
  refine ⟨fun v _ => by simpa [liftPt2_4] using h0, ?_, ?_⟩
  · rw [pderiv4_two_liftPt2_4 (contDiff_taylorMon2 l p₀)]
    intro v _; simpa [liftPt2_4] using h1
  · rw [pderiv4_three_liftPt2_4 (contDiff_taylorMon2 l p₀)]
    intro v _; simpa [liftPt2_4] using h2

lemma mul_taylorMon2_top_derivs (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5) (p₀ : Pt2)
    {S : Pt2 → ℝ} (hS : ContDiff ℝ smoothOrder S) :
    let H := fun q => S q * taylorMon2 l p₀ q
    H p₀ = 0 ∧ pderivX H p₀ = 0 ∧ pderivY H p₀ = 0 ∧
    pderivX (pderivX H) p₀ = S p₀ * (if l = 3 then 1 else 0) ∧
    pderivX (pderivY H) p₀ = S p₀ * (if l = 4 then 1 else 0) ∧
    pderivY (pderivX H) p₀ = S p₀ * (if l = 4 then 1 else 0) ∧
    pderivY (pderivY H) p₀ = S p₀ * (if l = 5 then 1 else 0) ∧
    XYJetZeroAt 1 p₀ (liftPt2_4 H) := by
  obtain ⟨hM0, hMX, hMY, hMXX, hMXY, hMYX, hMYY, hM_xy⟩ := taylorMon2_top_derivs l hl p₀
  have hM := contDiff_taylorMon2 l p₀
  set M := taylorMon2 l p₀
  have hdS : Differentiable ℝ S := hS.differentiable (by simp [smoothOrder])
  have hdM : Differentiable ℝ M := hM.differentiable (by simp [smoothOrder])
  have hdSX : Differentiable ℝ (pderivX S) := (contDiff_smooth_pderivX hS).differentiable (by simp [smoothOrder])
  have hdSY : Differentiable ℝ (pderivY S) := (contDiff_smooth_pderivY hS).differentiable (by simp [smoothOrder])
  have hdMX : Differentiable ℝ (pderivX M) := (contDiff_smooth_pderivX hM).differentiable (by simp [smoothOrder])
  have hdMY : Differentiable ℝ (pderivY M) := (contDiff_smooth_pderivY hM).differentiable (by simp [smoothOrder])
  have eX : pderivX (fun q => S q * M q) = fun q => pderivX S q * M q + S q * pderivX M q := by
    ext q; exact pderivX_mul (hdS q) (hdM q)
  have eY : pderivY (fun q => S q * M q) = fun q => pderivY S q * M q + S q * pderivY M q := by
    ext q; exact pderivY_mul (hdS q) (hdM q)
  have hHX0 : pderivX (fun q => S q * M q) p₀ = 0 := by rw [eX]; simp [hM0, hMX]
  have hHY0 : pderivY (fun q => S q * M q) p₀ = 0 := by rw [eY]; simp [hM0, hMY]
  have hHXX : pderivX (pderivX (fun q => S q * M q)) p₀ = S p₀ * (if l = 3 then 1 else 0) := by
    rw [eX, pderivX_add ((hdSX p₀).fun_mul (hdM p₀)) ((hdS p₀).fun_mul (hdMX p₀)),
        pderivX_mul (hdSX p₀) (hdM p₀), pderivX_mul (hdS p₀) (hdMX p₀),
        hM0, hMX, hMXX]; ring
  have hHXY : pderivX (pderivY (fun q => S q * M q)) p₀ = S p₀ * (if l = 4 then 1 else 0) := by
    rw [eY, pderivX_add ((hdSY p₀).fun_mul (hdM p₀)) ((hdS p₀).fun_mul (hdMY p₀)),
        pderivX_mul (hdSY p₀) (hdM p₀), pderivX_mul (hdS p₀) (hdMY p₀),
        hM0, hMX, hMY, hMXY]; ring
  have hHYX : pderivY (pderivX (fun q => S q * M q)) p₀ = S p₀ * (if l = 4 then 1 else 0) :=
    (pderivX_pderivY_comm (hS.mul hM) p₀).symm.trans hHXY
  have hHYY : pderivY (pderivY (fun q => S q * M q)) p₀ = S p₀ * (if l = 5 then 1 else 0) := by
    rw [eY, pderivY_add ((hdSY p₀).fun_mul (hdM p₀)) ((hdS p₀).fun_mul (hdMY p₀)),
        pderivY_mul (hdSY p₀) (hdM p₀), pderivY_mul (hdS p₀) (hdMY p₀),
        hM0, hMY, hMYY]; ring
  have hH0 : S p₀ * M p₀ = 0 := by rw [hM0, mul_zero]
  refine ⟨hH0, hHX0, hHY0, hHXX, hHXY, hHYX, hHYY, ?_⟩
  refine ⟨fun v _ => by simpa [liftPt2_4] using hH0, ?_, ?_⟩
  · rw [pderiv4_two_liftPt2_4 (hS.mul hM)]; intro v _; simpa [liftPt2_4] using hHX0
  · rw [pderiv4_three_liftPt2_4 (hS.mul hM)]; intro v _; simpa [liftPt2_4] using hHY0

@[simp] lemma unitKerrVacJet_Ω₀_slicePt4 (b : ℝ) (hb : |b| < 1) (c : Bool) (p : Pt2) :
    (unitKerrVacJet b hb c).Ω₀ (slicePt4 p) = 1 := by
  change collarOmega0 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 (slicePt4 p)) = 1
  simp [collarOmega0, slicePt4]

lemma unitKerrVacJet_g_eq (b : ℝ) (hb : |b| < 1) (c : Bool) (z : Vec4) :
    (unitKerrVacJet b hb c).g22 z = unitKerrHorG22 b (z 2, z 3) ∧
    (unitKerrVacJet b hb c).g23 z = unitKerrHorG23 b (z 2, z 3) ∧
    (unitKerrVacJet b hb c).g33 z = unitKerrHorG33 b (z 2, z 3) :=
  unitKerrSlice_collarG_eq b (le_of_lt hb) c z
private abbrev stage3TopPertJet (b : ℝ) (W1 K22 K23 K33 : Pt2 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    k22 := fun z => kerrExpWeight b (-1) z * K22 (z 2, z 3)
    k23 := fun z => kerrExpWeight b (-1) z * K23 (z 2, z 3)
    k33 := fun z => kerrExpWeight b (-1) z * K33 (z 2, z 3)
    w1  := fun z => kerrExpWeight b (-1) z * W1 (z 2, z 3) }

private abbrev stage3TopMod (W1 K22 K23 K33 : Pt2 → ℝ) : Sym2Field4 := fun z =>
  !![0, -4 * uMulPt2_4 W1 z, 0, 0;
     -4 * uMulPt2_4 W1 z, 0, 0, 0;
     0, 0, uMulPt2_4 K22 z, uMulPt2_4 K23 z;
     0, 0, uMulPt2_4 K23 z, uMulPt2_4 K33 z]

private abbrev stage3TopQ (b : ℝ) (hb : |b| < 1) (c : Bool)
    (δJ₃ : DoubleNullJetData4) (A : Fin 4) (z : Vec4) : ℝ :=
  4 * ((unitKerrVacJet b hb c).Ω₀ (projH4 z)) ^ 2 *
    linRicci4 (jetDoubleNullMetric4 (unitKerrVacJet b hb c).toStage3)
      (linJetMetric4 (unitKerrVacJet b hb c).toStage3 δJ₃) (projH4 z) 0 A

private abbrev stage4TopQMod (q2 q3 : Vec4 → ℝ) : Sym2Field4 := fun z =>
  !![0, 0, 0, 0;
     0, 0, uSqHalfProj4 q2 z, uSqHalfProj4 q3 z;
     0, uSqHalfProj4 q2 z, 0, 0;
     0, uSqHalfProj4 q3 z, 0, 0]

private lemma stage3TopMod_jet3_and_R3_zero (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {W1 K22 K23 K33 : Pt2 → ℝ}
    (hW1_cd : ContDiff ℝ smoothOrder W1) (hK22_cd : ContDiff ℝ smoothOrder K22)
    (hK23_cd : ContDiff ℝ smoothOrder K23) (hK33_cd : ContDiff ℝ smoothOrder K33)
    (hW_xy : XYJetZeroAt 1 p₀ (liftPt2_4 W1)) (h22_xy : XYJetZeroAt 1 p₀ (liftPt2_4 K22))
    (h23_xy : XYJetZeroAt 1 p₀ (liftPt2_4 K23)) (h33_xy : XYJetZeroAt 1 p₀ (liftPt2_4 K33)) :
    let z₀ := slicePt4 p₀
    let J₃ := (unitKerrVacJet b hb c).toStage3
    let δJ₃ := stage3TopPertJet b W1 K22 K23 K33
    let g₃_mod := stage3TopMod W1 K22 K23 K33
    JetSmoothOn4 δJ₃ ∧
    (∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₃_mod z a d) (cylH4 0 2)) ∧
    (∀ a d : Fin 4, Jet4ZeroAt 2 z₀ (fun z => g₃_mod z a d)) ∧
    (∀ a d : Fin 4, Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₃ δJ₃ z a d - g₃_mod z a d)) ∧
    (∀ A : Fin 4, linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) z₀ 0 A = 0) := by
  intro z₀ J₃ δJ₃ g₃_mod
  have hopen := isOpen_cylH4 0 2
  have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  let J_bg := unitKerrVacJet b hb c
  obtain ⟨_, _, _, _, hst3_f, _⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hbg_Ω, _, _, _, hbg_b12, hbg_b13, _, _, _, hbg_w1, _⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨hU3_open, hH3_mem, hg3_cd, hg3_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₃
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage3) rfl
  have hz₀_U3 : z₀ ∈ jetDoubleNullDomain4 0 2 J₃ := hH3_mem z₀ hz₀_cyl (slicePt4_zero p₀)
  have hsub3 : jetDoubleNullDomain4 0 2 J₃ ⊆ cylH4 0 2 := fun _ hw => hw.1
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
    (coordCLM4 0).contDiff.contDiffOn
  have hbg_Ω_z0 : J_bg.Ω₀ z₀ = 1 := unitKerrVacJet_Ω₀_slicePt4 b hb c p₀
  have ew1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
    (contDiff_kerrExpWeight b (-1)).contDiffOn
  have hδJ₃_sm : JetSmoothOn4 δJ₃ := by
    have lift_f : ∀ {g : Pt2 → ℝ}, ContDiff ℝ smoothOrder g →
        ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => kerrExpWeight b (-1) q.2 * g (q.2 2, q.2 3))
          (Set.univ ×ˢ cylH4 0 2) := fun hg =>
      ((contDiff_kerrExpWeight b (-1)).comp contDiff_snd).contDiffOn.mul
        ((contDiff_liftPt2_4 hg).comp contDiff_snd).contDiffOn
    exact ⟨contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, lift_f hK22_cd, lift_f hK23_cd, lift_f hK33_cd,
      lift_f hW1_cd, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const,
      contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const, contDiffOn_const⟩
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hjet1_lift : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
      Jet4ZeroAt 1 z₀ (fun z => kerrExpWeight b (-1) (projH4 z) * H ((projH4 z) 2, (projH4 z) 3)) := by
    intro H hH hxy
    have hcd : ContDiffOn ℝ smoothOrder (fun z => kerrExpWeight b (-1) z * liftPt2_4 H z) (cylH4 0 2) :=
      ew1.mul (contDiff_liftPt2_4 hH).contDiffOn
    simpa [z₀, slicePt4, liftPt2_4] using
      Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 hcd (hxy.mul hp₀ ew1 (contDiff_liftPt2_4 hH).contDiffOn)
  have hg₃_mod_cd : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₃_mod z a d) (cylH4 0 2) := by
    intro a d
    fin_cases a <;> fin_cases d <;>
      simp only [g₃_mod, stage3TopMod, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact contDiffOn_const
      | exact (contDiff_const.mul (contDiff_uMulPt2_4 hW1_cd)).contDiffOn
      | exact (contDiff_uMulPt2_4 hK22_cd).contDiffOn
      | exact (contDiff_uMulPt2_4 hK23_cd).contDiffOn
      | exact (contDiff_uMulPt2_4 hK33_cd).contDiffOn
  have hg₃_mod_jet2 : ∀ a d : Fin 4, Jet4ZeroAt 2 z₀ (fun z => g₃_mod z a d) := by
    have u_j2 : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
        Jet4ZeroAt 2 z₀ (uMulPt2_4 H) := fun {H} hH hxy => by
      have hj1 : Jet4ZeroAt 1 z₀ (liftPt2_4 H) := by
        have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 (contDiff_liftPt2_4 hH).contDiffOn hxy
        simpa [z₀, slicePt4, liftPt2_4_comp_projH4] using this
      exact hj1.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (contDiff_liftPt2_4 hH).contDiffOn
    intro a d
    fin_cases a <;> fin_cases d <;>
      simp only [g₃_mod, stage3TopMod, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact Jet4ZeroAt.zero _ _
      | exact (u_j2 hW1_cd hW_xy).const_mul hopen hz₀_cyl (-4) (contDiff_uMulPt2_4 hW1_cd).contDiffOn
      | exact u_j2 hK22_cd h22_xy
      | exact u_j2 hK23_cd h23_xy
      | exact u_j2 hK33_cd h33_xy
  have hfreeze_u : ∀ {W : Vec4 → ℝ} {H : Pt2 → ℝ},
      ContDiffOn ℝ smoothOrder W (cylH4 0 2) → W z₀ = 1 →
      ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
      Jet4ZeroAt 3 z₀ (fun z => z 0 * (W z * H (z 2, z 3) - H (z 2, z 3))) := by
    intro W H hW hWz0 hH hxy
    have hj1 : Jet4ZeroAt 1 z₀ (liftPt2_4 H) := by
      have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 (contDiff_liftPt2_4 hH).contDiffOn hxy
      simpa [z₀, slicePt4, liftPt2_4_comp_projH4] using this
    have hrew : (fun z => z 0 * (W z * H (z 2, z 3) - H (z 2, z 3))) =
        fun z => z 0 * ((W z - 1) * liftPt2_4 H z) := by ext z; dsimp only [liftPt2_4]; ring
    rw [hrew]
    have hj2 := Jet4ZeroAt.mul_of_zero_left hopen hz₀_cyl (hW.sub contDiffOn_const)
      (contDiff_liftPt2_4 hH).contDiffOn (by change W z₀ - 1 = 0; rw [hWz0, sub_self]) hj1
    exact hj2.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀)
      ((hW.sub contDiffOn_const).mul (contDiff_liftPt2_4 hH).contDiffOn)
  have hu2_j3 : ∀ {W : Vec4 → ℝ} {H : Pt2 → ℝ},
      ContDiffOn ℝ smoothOrder W (cylH4 0 2) →
      ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
      Jet4ZeroAt 3 z₀ (fun z => (z 0) ^ 2 * (W z * H (z 2, z 3))) := by
    intro W H hW hH hxy
    have hj1 : Jet4ZeroAt 1 z₀ (liftPt2_4 H) := by
      have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 (contDiff_liftPt2_4 hH).contDiffOn hxy
      simpa [z₀, slicePt4, liftPt2_4_comp_projH4] using this
    have h1 : Jet4ZeroAt 1 z₀ (fun z => W z * liftPt2_4 H z) :=
      Jet4ZeroAt.mul hopen hz₀_cyl hW (contDiff_liftPt2_4 hH).contDiffOn hj1
    have h2 := h1.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hW.mul (contDiff_liftPt2_4 hH).contDiffOn)
    have h3 := h2.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀)
      (hu.mul (hW.mul (contDiff_liftPt2_4 hH).contDiffOn))
    have hrew : (fun z => (z 0) ^ 2 * (W z * H (z 2, z 3))) =
        fun z => z 0 * (z 0 * (W z * liftPt2_4 H z)) := by ext z; dsimp only [liftPt2_4]; ring
    rw [hrew]; exact h3
  have hsub3_jet3 : ∀ a d : Fin 4,
      Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₃ δJ₃ z a d - g₃_mod z a d) := by
    have hew_cd : ContDiffOn ℝ smoothOrder
        (fun z => Real.exp (z 0 * J_bg.w1 (projH4 z))) (cylH4 0 2) :=
      Real.contDiff_exp.comp_contDiffOn (hu.mul (hp hbg_w1))
    have hW_om_cd : ContDiffOn ℝ smoothOrder
        (fun z => (J_bg.Ω₀ (projH4 z) * Real.exp (z 0 * J_bg.w1 (projH4 z))) ^ 2 *
          kerrExpWeight b (-1) z) (cylH4 0 2) :=
      (((hp hbg_Ω).mul hew_cd).pow 2).mul ew1
    have hW_om_z0 : (J_bg.Ω₀ (projH4 z₀) * Real.exp (z₀ 0 * J_bg.w1 (projH4 z₀))) ^ 2 *
        kerrExpWeight b (-1) z₀ = 1 := by
      simp [z₀, projH4_slicePt4, hbg_Ω_z0]
    have h01_j3 : Jet4ZeroAt 3 z₀
        (fun z => linJetMetric4 J₃ δJ₃ z 0 1 - (-4 * uMulPt2_4 W1 z)) := by
      have hrew : (fun z => linJetMetric4 J₃ δJ₃ z 0 1 - (-4 * uMulPt2_4 W1 z)) =
          fun z => (-4 : ℝ) * (z 0 * (((J_bg.Ω₀ (projH4 z) * Real.exp (z 0 * J_bg.w1 (projH4 z))) ^ 2 *
            kerrExpWeight b (-1) z) * W1 (z 2, z 3) - W1 (z 2, z 3))) := by
        ext z; simp [linJetMetric4, J₃, DoubleNullJetData4.toStage3, δJ₃, stage3TopPertJet, zeroJetData4, uMulPt2_4]; ring
      rw [hrew]
      exact (hfreeze_u hW_om_cd hW_om_z0 hW1_cd hW_xy).const_mul hopen hz₀_cyl (-4)
        (hu.mul ((hW_om_cd.mul (contDiff_liftPt2_4 hW1_cd).contDiffOn).sub
          (contDiff_liftPt2_4 hW1_cd).contDiffOn))
    have h11_j3 : Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₃ δJ₃ z 1 1 - 0) := by
      have hrew : (fun z => linJetMetric4 J₃ δJ₃ z 1 1 - 0) =
          fun z => (z 0) ^ 2 * ((z 0 * kerrExpWeight b (-1) z * (J_bg.b12 (projH4 z)) ^ 2) * K22 (z 2, z 3)) +
            ((z 0) ^ 2 * ((2 * z 0 * kerrExpWeight b (-1) z * J_bg.b12 (projH4 z) * J_bg.b13 (projH4 z)) * K23 (z 2, z 3)) +
             (z 0) ^ 2 * ((z 0 * kerrExpWeight b (-1) z * (J_bg.b13 (projH4 z)) ^ 2) * K33 (z 2, z 3))) := by
        ext z
        simp [linJetMetric4, jetBeta2, jetBeta3, J₃, DoubleNullJetData4.toStage3, δJ₃, stage3TopPertJet, zeroJetData4]
        ring
      rw [hrew]
      have w1_cd := (hu.mul ew1).mul ((hp hbg_b12).pow 2)
      have w2_cd := ((((contDiffOn_const (c := (2 : ℝ))).mul hu).mul ew1).mul (hp hbg_b12)).mul (hp hbg_b13)
      have w3_cd := (hu.mul ew1).mul ((hp hbg_b13).pow 2)
      have c1 := (hu.pow 2).mul (w1_cd.mul (contDiff_liftPt2_4 hK22_cd).contDiffOn)
      have c2 := (hu.pow 2).mul (w2_cd.mul (contDiff_liftPt2_4 hK23_cd).contDiffOn)
      have c3 := (hu.pow 2).mul (w3_cd.mul (contDiff_liftPt2_4 hK33_cd).contDiffOn)
      exact (hu2_j3 w1_cd hK22_cd h22_xy).add hopen hz₀_cyl c1 (c2.add c3)
        ((hu2_j3 w2_cd hK23_cd h23_xy).add hopen hz₀_cyl c2 c3 (hu2_j3 w3_cd hK33_cd h33_xy))
    have h12_j3 : Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₃ δJ₃ z 1 2 - 0) := by
      have hrew : (fun z => linJetMetric4 J₃ δJ₃ z 1 2 - 0) =
          fun z => (z 0) ^ 2 * ((-kerrExpWeight b (-1) z * J_bg.b12 (projH4 z)) * K22 (z 2, z 3)) +
            (z 0) ^ 2 * ((-kerrExpWeight b (-1) z * J_bg.b13 (projH4 z)) * K23 (z 2, z 3)) := by
        ext z
        simp [linJetMetric4, jetBeta2, jetBeta3, J₃, DoubleNullJetData4.toStage3, δJ₃, stage3TopPertJet, zeroJetData4]
        ring
      rw [hrew]
      exact (hu2_j3 (ew1.neg.mul (hp hbg_b12)) hK22_cd h22_xy).add hopen hz₀_cyl
        ((hu.pow 2).mul ((ew1.neg.mul (hp hbg_b12)).mul (contDiff_liftPt2_4 hK22_cd).contDiffOn))
        ((hu.pow 2).mul ((ew1.neg.mul (hp hbg_b13)).mul (contDiff_liftPt2_4 hK23_cd).contDiffOn))
        (hu2_j3 (ew1.neg.mul (hp hbg_b13)) hK23_cd h23_xy)
    have h13_j3 : Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₃ δJ₃ z 1 3 - 0) := by
      have hrew : (fun z => linJetMetric4 J₃ δJ₃ z 1 3 - 0) =
          fun z => (z 0) ^ 2 * ((-kerrExpWeight b (-1) z * J_bg.b12 (projH4 z)) * K23 (z 2, z 3)) +
            (z 0) ^ 2 * ((-kerrExpWeight b (-1) z * J_bg.b13 (projH4 z)) * K33 (z 2, z 3)) := by
        ext z
        simp [linJetMetric4, jetBeta2, jetBeta3, J₃, DoubleNullJetData4.toStage3, δJ₃, stage3TopPertJet, zeroJetData4]
        ring
      rw [hrew]
      exact (hu2_j3 (ew1.neg.mul (hp hbg_b12)) hK23_cd h23_xy).add hopen hz₀_cyl
        ((hu.pow 2).mul ((ew1.neg.mul (hp hbg_b12)).mul (contDiff_liftPt2_4 hK23_cd).contDiffOn))
        ((hu.pow 2).mul ((ew1.neg.mul (hp hbg_b13)).mul (contDiff_liftPt2_4 hK33_cd).contDiffOn))
        (hu2_j3 (ew1.neg.mul (hp hbg_b13)) hK33_cd h33_xy)
    have hAB_j3 : ∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
        Jet4ZeroAt 3 z₀ (fun z => z 0 * (kerrExpWeight b (-1) (projH4 z) * H ((projH4 z) 2, (projH4 z) 3)) -
          uMulPt2_4 H z) := fun {H} hH hxy => by
      have hrew : (fun z => z 0 * (kerrExpWeight b (-1) (projH4 z) * H ((projH4 z) 2, (projH4 z) 3)) -
          uMulPt2_4 H z) =
          fun z => z 0 * (kerrExpWeight b (-1) z * H (z 2, z 3) - H (z 2, z 3)) := by
        ext z; simp [uMulPt2_4]; ring
      rw [hrew]
      exact hfreeze_u ew1 (by simp [z₀]) hH hxy
    have hz3 : Jet4ZeroAt 3 z₀ (fun _ : Vec4 => (0 : ℝ)) := Jet4ZeroAt.zero _ _
    intro a d
    fin_cases a <;> fin_cases d <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · refine hz3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · exact h01_j3
    · refine hz3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · refine hz3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · refine h01_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · exact h11_j3
    · exact h12_j3
    · exact h13_j3
    · refine hz3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · refine h12_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · refine (hAB_j3 hK22_cd h22_xy).congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod, δJ₃, stage3TopPertJet, zeroJetData4]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · refine (hAB_j3 hK23_cd h23_xy).congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod, δJ₃, stage3TopPertJet, zeroJetData4]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · refine hz3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · refine h13_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    · refine (hAB_j3 hK23_cd h23_xy).congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod, δJ₃, stage3TopPertJet, zeroJetData4]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
    · refine (hAB_j3 hK33_cd h33_xy).congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₃_mod, stage3TopMod, δJ₃, stage3TopPertJet, zeroJetData4]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]; ring
  have hg₃_actual_jet2 : ∀ a d : Fin 4, Jet4ZeroAt 2 z₀ (fun z => linJetMetric4 J₃ δJ₃ z a d) :=
    fun a d => jet4ZeroAt_linJetMetric4_of_fields hst3_f hδJ₃_sm
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hz₀_cyl (slicePt4_zero p₀) (m := 1) (le_refl 1)
      ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩
      ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _,
       hjet1_lift hK22_cd h22_xy, hjet1_lift hK23_cd h23_xy,
       hjet1_lift hK33_cd h33_xy, hjet1_lift hW1_cd hW_xy⟩
      ⟨Jet4ZeroAt.zero _ _, Jet4ZeroAt.zero _ _⟩ a d
  have hR3_zero : ∀ A : Fin 4,
      linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) z₀ 0 A = 0 := fun A =>
    Jet4ZeroAt.linRicci4 hU3_open hz₀_U3 (fun r s => (hg3_cd r s).mono hsub3) hg3_det
      (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst3_f hδJ₃_sm r s).mono hsub3)
      (m := 0) (fun r s => (hg₃_actual_jet2 r s).congr_on hU3_open hz₀_U3 fun _ _ => rfl) 0 A
  exact ⟨hδJ₃_sm, hg₃_mod_cd, hg₃_mod_jet2, hsub3_jet3, hR3_zero⟩

private lemma stage3TopMod_d3_and_B {p₀ : Pt2} {W1 K22 K23 K33 : Pt2 → ℝ}
    (hW1_cd : ContDiff ℝ smoothOrder W1) (hK22_cd : ContDiff ℝ smoothOrder K22)
    (hK23_cd : ContDiff ℝ smoothOrder K23) (hK33_cd : ContDiff ℝ smoothOrder K33) :
    let z₀ := slicePt4 p₀
    let g₃_mod := stage3TopMod W1 K22 K23 K33
    (∀ (γ α β r s : Fin 4),
      pderiv4 γ (pderiv4 α (pderiv4 β (fun z => g₃_mod z r s))) z₀ =
        (if (r = 0 ∧ s = 1) ∨ (r = 1 ∧ s = 0) then
          -4 * ((if γ = 0 then pderiv4 α (pderiv4 β (liftPt2_4 W1)) z₀ else 0) +
                (if α = 0 then pderiv4 γ (pderiv4 β (liftPt2_4 W1)) z₀ else 0) +
                (if β = 0 then pderiv4 γ (pderiv4 α (liftPt2_4 W1)) z₀ else 0))
         else if r = 2 ∧ s = 2 then
          (if γ = 0 then pderiv4 α (pderiv4 β (liftPt2_4 K22)) z₀ else 0) +
          (if α = 0 then pderiv4 γ (pderiv4 β (liftPt2_4 K22)) z₀ else 0) +
          (if β = 0 then pderiv4 γ (pderiv4 α (liftPt2_4 K22)) z₀ else 0)
         else if (r = 2 ∧ s = 3) ∨ (r = 3 ∧ s = 2) then
          (if γ = 0 then pderiv4 α (pderiv4 β (liftPt2_4 K23)) z₀ else 0) +
          (if α = 0 then pderiv4 γ (pderiv4 β (liftPt2_4 K23)) z₀ else 0) +
          (if β = 0 then pderiv4 γ (pderiv4 α (liftPt2_4 K23)) z₀ else 0)
         else if r = 3 ∧ s = 3 then
          (if γ = 0 then pderiv4 α (pderiv4 β (liftPt2_4 K33)) z₀ else 0) +
          (if α = 0 then pderiv4 γ (pderiv4 β (liftPt2_4 K33)) z₀ else 0) +
          (if β = 0 then pderiv4 γ (pderiv4 α (liftPt2_4 K33)) z₀ else 0)
         else 0)) ∧
    (∀ {H : Pt2 → ℝ}, ContDiff ℝ smoothOrder H → ∀ (α β : Fin 4),
      pderiv4 α (pderiv4 β (liftPt2_4 H)) z₀ =
        if α = 2 ∧ β = 2 then pderivX (pderivX H) p₀
        else if α = 2 ∧ β = 3 then pderivX (pderivY H) p₀
        else if α = 3 ∧ β = 2 then pderivY (pderivX H) p₀
        else if α = 3 ∧ β = 3 then pderivY (pderivY H) p₀
        else 0) ∧
    (∀ (γ α ρ r s : Fin 4),
      pderiv4 γ (fun w => pderiv4 α (fun z => christoffelB4 g₃_mod z ρ r s) w) z₀ =
        pderiv4 γ (pderiv4 α (pderiv4 r (fun z => g₃_mod z s ρ))) z₀ +
        pderiv4 γ (pderiv4 α (pderiv4 s (fun z => g₃_mod z r ρ))) z₀ -
        pderiv4 γ (pderiv4 α (pderiv4 ρ (fun z => g₃_mod z r s))) z₀) := by
  intro z₀ g₃_mod
  refine ⟨?_, ?_, ?_⟩
  · have hu3 : ∀ {H : Pt2 → ℝ} (hH : ContDiff ℝ smoothOrder H) (γ α β : Fin 4),
        pderiv4 γ (pderiv4 α (pderiv4 β (uMulPt2_4 H))) z₀ =
          (if γ = 0 then pderiv4 α (pderiv4 β (liftPt2_4 H)) z₀ else 0) +
          (if α = 0 then pderiv4 γ (pderiv4 β (liftPt2_4 H)) z₀ else 0) +
          (if β = 0 then pderiv4 γ (pderiv4 α (liftPt2_4 H)) z₀ else 0) := by
      intro H hH γ α β
      have hX := contDiff_smooth_pderivX hH
      have hY := contDiff_smooth_pderivY hH
      have hXX := contDiff_smooth_pderivX hX
      have hXY := contDiff_smooth_pderivX hY
      have hYX := contDiff_smooth_pderivY hX
      have hYY := contDiff_smooth_pderivY hY
      fin_cases β <;> fin_cases α <;> fin_cases γ <;>
        simp [z₀, pderiv4_zero_uMulPt2_4, pderiv4_one_uMulPt2_4, pderiv4_two_uMulPt2_4,
          pderiv4_three_uMulPt2_4, pderiv4_zero_liftPt2_4, pderiv4_one_liftPt2_4,
          pderiv4_two_liftPt2_4, pderiv4_three_liftPt2_4,
          hH, hX, hY, hXX, hXY, hYX, hYY, pderiv4_const]
    have hu3_m4 : ∀ (γ α β : Fin 4),
        pderiv4 γ (pderiv4 α (pderiv4 β (fun z => -4 * uMulPt2_4 W1 z))) z₀ =
          -4 * ((if γ = 0 then pderiv4 α (pderiv4 β (liftPt2_4 W1)) z₀ else 0) +
                (if α = 0 then pderiv4 γ (pderiv4 β (liftPt2_4 W1)) z₀ else 0) +
                (if β = 0 then pderiv4 γ (pderiv4 α (liftPt2_4 W1)) z₀ else 0)) := by
      intro γ α β
      have h1 : pderiv4 β (fun z => (-4 : ℝ) * uMulPt2_4 W1 z) = fun z => (-4 : ℝ) * pderiv4 β (uMulPt2_4 W1) z := by
        ext z; exact pderiv4_const_mul ((contDiff_uMulPt2_4 hW1_cd).differentiable (by simp [smoothOrder]) z) (-4) β
      have h2 : pderiv4 α (fun z => (-4 : ℝ) * pderiv4 β (uMulPt2_4 W1) z) =
          fun z => (-4 : ℝ) * pderiv4 α (pderiv4 β (uMulPt2_4 W1)) z := by
        ext z
        exact pderiv4_const_mul
          (((contDiffOn_smooth_pderiv4 isOpen_univ β (contDiff_uMulPt2_4 hW1_cd).contDiffOn).contDiffAt
            Filter.univ_mem).differentiableAt (by simp [smoothOrder])) (-4) α
      rw [h1, h2, pderiv4_const_mul
            (((contDiffOn_smooth_pderiv4 isOpen_univ α
              (contDiffOn_smooth_pderiv4 isOpen_univ β (contDiff_uMulPt2_4 hW1_cd).contDiffOn)).contDiffAt
              Filter.univ_mem).differentiableAt (by simp [smoothOrder])) (-4) γ,
          hu3 hW1_cd γ α β]
    intro γ α β r s
    fin_cases r <;> fin_cases s <;>
      simp only [g₃_mod, stage3TopMod, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte]
    all_goals
      first
      | simp only [pderiv4_zero_fn]
      | exact hu3_m4 γ α β
      | exact hu3 hK22_cd γ α β
      | exact hu3 hK23_cd γ α β
      | exact hu3 hK33_cd γ α β
  · intro H hH α β
    have hX := contDiff_smooth_pderivX hH
    have hY := contDiff_smooth_pderivY hH
    fin_cases β <;> fin_cases α <;>
      simp [z₀, pderiv4_zero_liftPt2_4, pderiv4_one_liftPt2_4, pderiv4_two_liftPt2_4,
        pderiv4_three_liftPt2_4, hH, hX, hY, pderiv4_const]
  · intro γ α ρ r s
    have hd1 : ∀ (k i j : Fin 4), ContDiff ℝ smoothOrder (pderiv4 k (fun z => g₃_mod z i j)) := by
      intro k i j
      rw [contDiff_iff_contDiffAt]; intro w
      exact (contDiffOn_smooth_pderiv4 isOpen_univ k
        (by
          fin_cases i <;> fin_cases j <;>
            simp only [g₃_mod, stage3TopMod, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
              Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
          all_goals
            first
            | exact contDiffOn_const
            | exact (contDiff_const.mul (contDiff_uMulPt2_4 hW1_cd)).contDiffOn
            | exact (contDiff_uMulPt2_4 hK22_cd).contDiffOn
            | exact (contDiff_uMulPt2_4 hK23_cd).contDiffOn
            | exact (contDiff_uMulPt2_4 hK33_cd).contDiffOn)).contDiffAt Filter.univ_mem
    have hd2 : ∀ (m k i j : Fin 4), Differentiable ℝ (pderiv4 m (pderiv4 k (fun z => g₃_mod z i j))) :=
      fun m k i j => ((contDiffOn_smooth_pderiv4 isOpen_univ m (hd1 k i j).contDiffOn) |> fun hc => by
        intro w; exact (hc.contDiffAt Filter.univ_mem).differentiableAt (by simp [smoothOrder]))
    have heq_α : (fun w => pderiv4 α (fun z => christoffelB4 g₃_mod z ρ r s) w) =
        fun w => pderiv4 α (pderiv4 r (fun z => g₃_mod z s ρ)) w +
          pderiv4 α (pderiv4 s (fun z => g₃_mod z r ρ)) w -
          pderiv4 α (pderiv4 ρ (fun z => g₃_mod z r s)) w := by
      ext w; unfold christoffelB4
      have d1 := (hd1 r s ρ).differentiable (by simp [smoothOrder]) w
      have d2 := (hd1 s r ρ).differentiable (by simp [smoothOrder]) w
      have d3 := (hd1 ρ r s).differentiable (by simp [smoothOrder]) w
      rw [pderiv4_sub (d1.fun_add d2) d3 α, pderiv4_add d1 d2 α]
    rw [heq_α, pderiv4_sub ((hd2 α r s ρ z₀).fun_add (hd2 α s r ρ z₀)) (hd2 α ρ r s z₀) γ,
        pderiv4_add (hd2 α r s ρ z₀) (hd2 α s r ρ z₀) γ]

private lemma stage4TopMod_jet3 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    {W1 K22 K23 K33 : Pt2 → ℝ}
    (hK22_cd : ContDiff ℝ smoothOrder K22) (hK23_cd : ContDiff ℝ smoothOrder K23)
    (hK33_cd : ContDiff ℝ smoothOrder K33)
    (h22_xy : XYJetZeroAt 1 p₀ (liftPt2_4 K22)) (h23_xy : XYJetZeroAt 1 p₀ (liftPt2_4 K23))
    (h33_xy : XYJetZeroAt 1 p₀ (liftPt2_4 K33))
    (hδJ₃_sm : JetSmoothOn4 (stage3TopPertJet b W1 K22 K23 K33))
    (_hg₃_mod_cd : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => stage3TopMod W1 K22 K23 K33 z a d) (cylH4 0 2))
    (_hg₃_mod_jet2 : ∀ a d : Fin 4, Jet4ZeroAt 2 (slicePt4 p₀) (fun z => stage3TopMod W1 K22 K23 K33 z a d))
    (hsub3_jet3 : ∀ a d : Fin 4, Jet4ZeroAt 3 (slicePt4 p₀)
      (fun z => linJetMetric4 (unitKerrVacJet b hb c).toStage3 (stage3TopPertJet b W1 K22 K23 K33) z a d -
        stage3TopMod W1 K22 K23 K33 z a d))
    (hR3_zero : ∀ A : Fin 4, linRicci4 (jetDoubleNullMetric4 (unitKerrVacJet b hb c).toStage3)
      (linJetMetric4 (unitKerrVacJet b hb c).toStage3 (stage3TopPertJet b W1 K22 K23 K33)) (slicePt4 p₀) 0 A = 0)
    (hq2_cd : ContDiffOn ℝ smoothOrder (stage3TopQ b hb c (stage3TopPertJet b W1 K22 K23 K33) 2) (cylH4 0 2))
    (hq3_cd : ContDiffOn ℝ smoothOrder (stage3TopQ b hb c (stage3TopPertJet b W1 K22 K23 K33) 3) (cylH4 0 2))
    (hq2_z0 : stage3TopQ b hb c (stage3TopPertJet b W1 K22 K23 K33) 2 (slicePt4 p₀) = 0)
    (hq3_z0 : stage3TopQ b hb c (stage3TopPertJet b W1 K22 K23 K33) 3 (slicePt4 p₀) = 0) :
    let z₀ := slicePt4 p₀
    let J₄ := (unitKerrVacJet b hb c).toStage4
    let δJ₃ := stage3TopPertJet b W1 K22 K23 K33
    let δJ₄ := linStage4Step b hb c δJ₃
    let q2 := stage3TopQ b hb c δJ₃ 2
    let q3 := stage3TopQ b hb c δJ₃ 3
    let g₄_q := stage4TopQMod q2 q3
    let g₄_mod : Sym2Field4 := fun z => stage3TopMod W1 K22 K23 K33 z + g₄_q z
    (∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₄_q z a d) (cylH4 0 2)) ∧
    (∀ a d : Fin 4, Jet4ZeroAt 2 z₀ (fun z => g₄_q z a d)) ∧
    (∀ a d : Fin 4, Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₄ δJ₄ z a d - g₄_mod z a d)) ∧
    (∀ (α β r s : Fin 4),
      pderiv4 0 (pderiv4 α (pderiv4 β (fun z => g₄_q z r s))) z₀ =
        if (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) then
          (if α = 0 ∧ β ≠ 0 then pderiv4 β q2 z₀ else 0) +
          (if β = 0 ∧ α ≠ 0 then pderiv4 α q2 z₀ else 0)
        else if (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1) then
          (if α = 0 ∧ β ≠ 0 then pderiv4 β q3 z₀ else 0) +
          (if β = 0 ∧ α ≠ 0 then pderiv4 α q3 z₀ else 0)
        else 0) ∧
    (∀ (α ρ r s : Fin 4),
      pderiv4 0 (fun w => pderiv4 α (fun z => christoffelB4 g₄_q z ρ r s) w) z₀ =
        pderiv4 0 (pderiv4 α (pderiv4 r (fun z => g₄_q z s ρ))) z₀ +
        pderiv4 0 (pderiv4 α (pderiv4 s (fun z => g₄_q z r ρ))) z₀ -
        pderiv4 0 (pderiv4 α (pderiv4 ρ (fun z => g₄_q z r s))) z₀) := by
  intro z₀ J₄ δJ₃ δJ₄ q2 q3 g₄_q g₄_mod
  have hopen := isOpen_cylH4 0 2
  have hdiff_cyl : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ w ∈ cylH4 0 2, DifferentiableAt ℝ f w :=
    fun hf w hw => (hf.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
  have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  let J_bg := unitKerrVacJet b hb c
  let J₃ := J_bg.toStage3
  let g₃_mod := stage3TopMod W1 K22 K23 K33
  have hδJ₄_sm : JetSmoothOn4 δJ₄ := jetSmoothOn4_linStage4Step b hb c hδJ₃_sm
  obtain ⟨_, hbg_22, hbg_23, hbg_33, hbg_b12, hbg_b13, hbg_k22, hbg_k23, hbg_k33, _, hbg_b22, hbg_b23, _⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
    (coordCLM4 0).contDiff.contDiffOn
  have ew1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
    (contDiff_kerrExpWeight b (-1)).contDiffOn
  have hv1 : (1 : ℝ) ∈ Ioo (0 : ℝ) 2 := by norm_num
  have hu2_j3 : ∀ {W : Vec4 → ℝ} {H : Pt2 → ℝ},
      ContDiffOn ℝ smoothOrder W (cylH4 0 2) →
      ContDiff ℝ smoothOrder H → XYJetZeroAt 1 p₀ (liftPt2_4 H) →
      Jet4ZeroAt 3 z₀ (fun z => (z 0) ^ 2 * (W z * H (z 2, z 3))) := by
    intro W H hW hH hxy
    have hj1 : Jet4ZeroAt 1 z₀ (liftPt2_4 H) := by
      have := Jet4ZeroAt.of_xyJetZeroAt_projH4 hp₀ hv1 (contDiff_liftPt2_4 hH).contDiffOn hxy
      simpa [z₀, slicePt4, liftPt2_4_comp_projH4] using this
    have h1 : Jet4ZeroAt 1 z₀ (fun z => W z * liftPt2_4 H z) :=
      Jet4ZeroAt.mul hopen hz₀_cyl hW (contDiff_liftPt2_4 hH).contDiffOn hj1
    have h2 := h1.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hW.mul (contDiff_liftPt2_4 hH).contDiffOn)
    have h3 := h2.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀)
      (hu.mul (hW.mul (contDiff_liftPt2_4 hH).contDiffOn))
    have hrew : (fun z => (z 0) ^ 2 * (W z * H (z 2, z 3))) =
        fun z => z 0 * (z 0 * (W z * liftPt2_4 H z)) := by ext z; dsimp only [liftPt2_4]; ring
    rw [hrew]; exact h3
  have husq_cd : ContDiffOn ℝ smoothOrder (fun z : Vec4 => (1 / 2 : ℝ) * (z 0) ^ 2) (cylH4 0 2) :=
    contDiffOn_const.mul (hu.pow 2)
  have hg₄_q_cd : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₄_q z a d) (cylH4 0 2) := by
    intro a d
    fin_cases a <;> fin_cases d <;>
      simp only [g₄_q, stage4TopQMod, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact contDiffOn_const
      | exact husq_cd.mul (hp hq2_cd)
      | exact husq_cd.mul (hp hq3_cd)
  have hg₄_q_jet2 : ∀ a d : Fin 4, Jet4ZeroAt 2 z₀ (fun z => g₄_q z a d) := by
    have usq_j2 : ∀ {q : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder q (cylH4 0 2) → q z₀ = 0 →
        Jet4ZeroAt 2 z₀ (uSqHalfProj4 q) := fun {q} hq hqz => by
      have hqp : Jet4ZeroAt 0 z₀ (fun z => q (projH4 z)) := by
        dsimp [Jet4ZeroAt]; rw [projH4_slicePt4]; exact hqz
      have h1 := hqp.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hp hq)
      have h2 := h1.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hu.mul (hp hq))
      have hrew : uSqHalfProj4 q = fun z => (1 / 2 : ℝ) * (z 0 * (z 0 * q (projH4 z))) := by
        ext z; unfold uSqHalfProj4; ring
      rw [hrew]; exact h2.const_mul hopen hz₀_cyl (1 / 2 : ℝ) (hu.mul (hu.mul (hp hq)))
    intro a d
    fin_cases a <;> fin_cases d <;>
      simp only [g₄_q, stage4TopQMod, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    all_goals
      first
      | exact Jet4ZeroAt.zero _ _
      | exact usq_j2 hq2_cd hq2_z0
      | exact usq_j2 hq3_cd hq3_z0
  have hu3_zero_j3 : ∀ {F : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder F (cylH4 0 2) → F z₀ = 0 →
      Jet4ZeroAt 3 z₀ (fun z => (z 0) ^ 3 * F z) := fun {F} hF hF0 => by
    have h0 : Jet4ZeroAt 0 z₀ F := hF0
    have h1 := h0.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) hF
    have h2 := h1.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hu.mul hF)
    have h3 := h2.coord0_mul hopen hz₀_cyl (slicePt4_zero p₀) (hu.mul (hu.mul hF))
    have hrew : (fun z => (z 0) ^ 3 * F z) = fun z => z 0 * (z 0 * (z 0 * F z)) := by ext z; ring
    rw [hrew]; exact h3
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h4_b22, h4_b23, _⟩ :=
    contDiffOn_cylH4_of_jetSmoothOn4 hδJ₄_sm
  have hR3_2_p : linRicci4 (jetDoubleNullMetric4 (unitKerrVacJet b hb c).toStage3)
      (linJetMetric4 (unitKerrVacJet b hb c).toStage3 δJ₃) (projH4 z₀) 0 2 = 0 := by
    dsimp only [z₀]; rw [projH4_slicePt4]; exact hR3_zero 2
  have hR3_3_p : linRicci4 (jetDoubleNullMetric4 (unitKerrVacJet b hb c).toStage3)
      (linJetMetric4 (unitKerrVacJet b hb c).toStage3 δJ₃) (projH4 z₀) 0 3 = 0 := by
    dsimp only [z₀]; rw [projH4_slicePt4]; exact hR3_zero 3
  have hd3_g : δJ₃.g22 = (fun _ => 0) ∧ δJ₃.g23 = (fun _ => 0) ∧ δJ₃.g33 = (fun _ => 0) :=
    ⟨rfl, rfl, rfl⟩
  have hb22_z0 : δJ₄.b22 (projH4 z₀) = 0 := by
    dsimp only [δJ₄, linStage4Step]
    rw [hd3_g.1, hd3_g.2.1, hd3_g.2.2, projH4_idem, hR3_2_p, hR3_3_p]; ring
  have hb23_z0 : δJ₄.b23 (projH4 z₀) = 0 := by
    dsimp only [δJ₄, linStage4Step]
    rw [hd3_g.1, hd3_g.2.1, hd3_g.2.2, projH4_idem, hR3_2_p, hR3_3_p]; ring
  have hgb2_cancel : ∀ z : Vec4,
      -(J_bg.g22 (projH4 z) * δJ₄.b22 (projH4 z) + J_bg.g23 (projH4 z) * δJ₄.b23 (projH4 z)) =
        q2 (projH4 z) ∧
      -(J_bg.g23 (projH4 z) * δJ₄.b22 (projH4 z) + J_bg.g33 (projH4 z) * δJ₄.b23 (projH4 z)) =
        q3 (projH4 z) := by
    intro z
    have hΔz : (unitKerrVacJet b hb c).g22 (projH4 z) * (unitKerrVacJet b hb c).g33 (projH4 z) -
        ((unitKerrVacJet b hb c).g23 (projH4 z)) ^ 2 ≠ 0 := by
      obtain ⟨e1, e2, e3⟩ := unitKerrVacJet_g_eq b hb c (projH4 z)
      rw [e1, e2, e3, unitKerrHor_det_eq]; exact ne_of_gt (unitKerrHorDet_pos b _)
    have halg : ∀ (a22 a23 a33 x2 x3 : ℝ), a22 * a33 - a23 ^ 2 ≠ 0 →
        -(a22 * (-(a33 * x2 - a23 * x3) / (a22 * a33 - a23 ^ 2)) +
          a23 * (-(-a23 * x2 + a22 * x3) / (a22 * a33 - a23 ^ 2))) = x2 ∧
        -(a23 * (-(a33 * x2 - a23 * x3) / (a22 * a33 - a23 ^ 2)) +
          a33 * (-(-a23 * x2 + a22 * x3) / (a22 * a33 - a23 ^ 2))) = x3 := by
      intro a22 a23 a33 x2 x3 hd
      have calc_div : ∀ u v w : ℝ, -(u / (a22 * a33 - a23 ^ 2) + v / (a22 * a33 - a23 ^ 2)) = w ↔
          -(u + v) = w * (a22 * a33 - a23 ^ 2) := fun u v w => by
        rw [← add_div, ← neg_div, div_eq_iff hd]
      simp only [mul_div_assoc', calc_div]
      constructor <;> ring
    dsimp only [J_bg, J₃, δJ₄, linStage4Step, δJ₃, stage3TopPertJet, zeroJetData4, q2, q3, stage3TopQ]
    simp only [projH4_idem, zero_mul, add_zero]
    exact halg _ _ _ _ _ hΔz
  have hsub4_jet3 : ∀ a d : Fin 4,
      Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₄ δJ₄ z a d - g₄_mod z a d) := by
    have h01_eq : ∀ z : Vec4,
        linJetMetric4 J₄ δJ₄ z 0 1 - g₄_mod z 0 1 =
          linJetMetric4 J₃ δJ₃ z 0 1 - (-4 * uMulPt2_4 W1 z) := by
      intro z
      dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod, Matrix.add_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        J₄, J₃, DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
        δJ₄, linStage4Step, δJ₃, stage3TopPertJet, zeroJetData4]
      ring
    have h10_eq : ∀ z : Vec4,
        linJetMetric4 J₄ δJ₄ z 1 0 - g₄_mod z 1 0 =
          linJetMetric4 J₃ δJ₃ z 0 1 - (-4 * uMulPt2_4 W1 z) := by
      intro z
      dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod, Matrix.add_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons,
        J₄, J₃, DoubleNullJetData4.toStage4, DoubleNullJetData4.toStage3,
        δJ₄, linStage4Step, δJ₃, stage3TopPertJet, zeroJetData4]
      ring
    have b2_bg_cd : ContDiffOn ℝ smoothOrder
        (fun z => J_bg.b12 (projH4 z) + (1 / 2 : ℝ) * z 0 * J_bg.b22 (projH4 z)) (cylH4 0 2) :=
      (hp hbg_b12).add ((contDiffOn_const.mul hu).mul (hp hbg_b22))
    have b3_bg_cd : ContDiffOn ℝ smoothOrder
        (fun z => J_bg.b13 (projH4 z) + (1 / 2 : ℝ) * z 0 * J_bg.b23 (projH4 z)) (cylH4 0 2) :=
      (hp hbg_b13).add ((contDiffOn_const.mul hu).mul (hp hbg_b23))
    have g22_bg_cd : ContDiffOn ℝ smoothOrder (jetGamma22 J₄) (cylH4 0 2) := by
      have hr : jetGamma22 J₄ = fun z => J_bg.g22 (projH4 z) + z 0 * J_bg.k22 (projH4 z) := by
        ext z; simp [jetGamma22, J₄, J_bg, DoubleNullJetData4.toStage4]
      rw [hr]; exact (hp hbg_22).add (hu.mul (hp hbg_k22))
    have g23_bg_cd : ContDiffOn ℝ smoothOrder (jetGamma23 J₄) (cylH4 0 2) := by
      have hr : jetGamma23 J₄ = fun z => J_bg.g23 (projH4 z) + z 0 * J_bg.k23 (projH4 z) := by
        ext z; simp [jetGamma23, J₄, J_bg, DoubleNullJetData4.toStage4]
      rw [hr]; exact (hp hbg_23).add (hu.mul (hp hbg_k23))
    have g33_bg_cd : ContDiffOn ℝ smoothOrder (jetGamma33 J₄) (cylH4 0 2) := by
      have hr : jetGamma33 J₄ = fun z => J_bg.g33 (projH4 z) + z 0 * J_bg.k33 (projH4 z) := by
        ext z; simp [jetGamma33, J₄, J_bg, DoubleNullJetData4.toStage4]
      rw [hr]; exact (hp hbg_33).add (hu.mul (hp hbg_k33))
    have h11_j3 : Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₄ δJ₄ z 1 1 - 0) := by
      let B2 := fun z => J_bg.b12 (projH4 z) + (1 / 2 : ℝ) * z 0 * J_bg.b22 (projH4 z)
      let B3 := fun z => J_bg.b13 (projH4 z) + (1 / 2 : ℝ) * z 0 * J_bg.b23 (projH4 z)
      let F_db := fun z =>
        jetGamma22 J₄ z * B2 z * δJ₄.b22 (projH4 z) +
        jetGamma23 J₄ z * B3 z * δJ₄.b22 (projH4 z) +
        jetGamma23 J₄ z * B2 z * δJ₄.b23 (projH4 z) +
        jetGamma33 J₄ z * B3 z * δJ₄.b23 (projH4 z)
      have hF_db_cd : ContDiffOn ℝ smoothOrder F_db (cylH4 0 2) :=
        ((((g22_bg_cd.mul b2_bg_cd).mul (hp h4_b22)).add
          ((g23_bg_cd.mul b3_bg_cd).mul (hp h4_b22))).add
          ((g23_bg_cd.mul b2_bg_cd).mul (hp h4_b23))).add
          ((g33_bg_cd.mul b3_bg_cd).mul (hp h4_b23))
      have hF_db_z0 : F_db z₀ = 0 := by dsimp [F_db]; rw [hb22_z0, hb23_z0]; ring
      have hrew : (fun z => linJetMetric4 J₄ δJ₄ z 1 1 - 0) =
          fun z => ((z 0) ^ 2 * ((z 0 * kerrExpWeight b (-1) z * (B2 z) ^ 2) * K22 (z 2, z 3)) +
            ((z 0) ^ 2 * ((2 * z 0 * kerrExpWeight b (-1) z * B2 z * B3 z) * K23 (z 2, z 3)) +
             (z 0) ^ 2 * ((z 0 * kerrExpWeight b (-1) z * (B3 z) ^ 2) * K33 (z 2, z 3)))) +
            (z 0) ^ 3 * F_db z := by
        ext z
        simp [linJetMetric4, jetBeta2, jetBeta3, J₄, DoubleNullJetData4.toStage4,
          δJ₄, linStage4Step, δJ₃, stage3TopPertJet, zeroJetData4, B2, B3, F_db]
        ring
      rw [hrew]
      have w1_cd := (hu.mul ew1).mul (b2_bg_cd.pow 2)
      have w2_cd := ((((contDiffOn_const (c := (2 : ℝ))).mul hu).mul ew1).mul b2_bg_cd).mul b3_bg_cd
      have w3_cd := (hu.mul ew1).mul (b3_bg_cd.pow 2)
      have c1 := (hu.pow 2).mul (w1_cd.mul (contDiff_liftPt2_4 hK22_cd).contDiffOn)
      have c2 := (hu.pow 2).mul (w2_cd.mul (contDiff_liftPt2_4 hK23_cd).contDiffOn)
      have c3 := (hu.pow 2).mul (w3_cd.mul (contDiff_liftPt2_4 hK33_cd).contDiffOn)
      exact ((hu2_j3 w1_cd hK22_cd h22_xy).add hopen hz₀_cyl c1 (c2.add c3)
        ((hu2_j3 w2_cd hK23_cd h23_xy).add hopen hz₀_cyl c2 c3 (hu2_j3 w3_cd hK33_cd h33_xy))).add
        hopen hz₀_cyl (c1.add (c2.add c3)) ((hu.pow 3).mul hF_db_cd)
        (hu3_zero_j3 hF_db_cd hF_db_z0)
    have h12_j3 : Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₄ δJ₄ z 1 2 - uSqHalfProj4 q2 z) := by
      let B2 := fun z => J_bg.b12 (projH4 z) + (1 / 2 : ℝ) * z 0 * J_bg.b22 (projH4 z)
      let B3 := fun z => J_bg.b13 (projH4 z) + (1 / 2 : ℝ) * z 0 * J_bg.b23 (projH4 z)
      let F12 := fun z => -(1 / 2 : ℝ) *
        (J_bg.k22 (projH4 z) * δJ₄.b22 (projH4 z) + J_bg.k23 (projH4 z) * δJ₄.b23 (projH4 z))
      have hF12_cd : ContDiffOn ℝ smoothOrder F12 (cylH4 0 2) :=
        contDiffOn_const.mul (((hp hbg_k22).mul (hp h4_b22)).add ((hp hbg_k23).mul (hp h4_b23)))
      have hF12_z0 : F12 z₀ = 0 := by dsimp [F12]; rw [hb22_z0, hb23_z0]; ring
      have hrew : (fun z => linJetMetric4 J₄ δJ₄ z 1 2 - uSqHalfProj4 q2 z) =
          fun z => ((z 0) ^ 2 * ((-kerrExpWeight b (-1) z * B2 z) * K22 (z 2, z 3)) +
            (z 0) ^ 2 * ((-kerrExpWeight b (-1) z * B3 z) * K23 (z 2, z 3))) +
            (z 0) ^ 3 * F12 z := by
        ext z
        have hcanc := (hgb2_cancel z).1
        simp only [linJetMetric4, jetGamma22, jetGamma23, jetBeta2, jetBeta3,
          J_bg, J₃, J₄, DoubleNullJetData4.toStage4, δJ₄, linStage4Step, δJ₃, stage3TopPertJet, zeroJetData4,
          uSqHalfProj4, B2, B3, F12, kerrExpWeight_projH4,
          projH4_idem, projH4_two, projH4_three] at hcanc ⊢
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination (1 / 2 : ℝ) * (z 0) ^ 2 * hcanc
      rw [hrew]
      have c1 := (hu.pow 2).mul ((ew1.neg.mul b2_bg_cd).mul (contDiff_liftPt2_4 hK22_cd).contDiffOn)
      have c2 := (hu.pow 2).mul ((ew1.neg.mul b3_bg_cd).mul (contDiff_liftPt2_4 hK23_cd).contDiffOn)
      exact ((hu2_j3 (ew1.neg.mul b2_bg_cd) hK22_cd h22_xy).add hopen hz₀_cyl c1 c2
        (hu2_j3 (ew1.neg.mul b3_bg_cd) hK23_cd h23_xy)).add hopen hz₀_cyl (c1.add c2)
        ((hu.pow 3).mul hF12_cd) (hu3_zero_j3 hF12_cd hF12_z0)
    have h13_j3 : Jet4ZeroAt 3 z₀ (fun z => linJetMetric4 J₄ δJ₄ z 1 3 - uSqHalfProj4 q3 z) := by
      let B2 := fun z => J_bg.b12 (projH4 z) + (1 / 2 : ℝ) * z 0 * J_bg.b22 (projH4 z)
      let B3 := fun z => J_bg.b13 (projH4 z) + (1 / 2 : ℝ) * z 0 * J_bg.b23 (projH4 z)
      let F13 := fun z => -(1 / 2 : ℝ) *
        (J_bg.k23 (projH4 z) * δJ₄.b22 (projH4 z) + J_bg.k33 (projH4 z) * δJ₄.b23 (projH4 z))
      have hF13_cd : ContDiffOn ℝ smoothOrder F13 (cylH4 0 2) :=
        contDiffOn_const.mul (((hp hbg_k23).mul (hp h4_b22)).add ((hp hbg_k33).mul (hp h4_b23)))
      have hF13_z0 : F13 z₀ = 0 := by dsimp [F13]; rw [hb22_z0, hb23_z0]; ring
      have hrew : (fun z => linJetMetric4 J₄ δJ₄ z 1 3 - uSqHalfProj4 q3 z) =
          fun z => ((z 0) ^ 2 * ((-kerrExpWeight b (-1) z * B2 z) * K23 (z 2, z 3)) +
            (z 0) ^ 2 * ((-kerrExpWeight b (-1) z * B3 z) * K33 (z 2, z 3))) +
            (z 0) ^ 3 * F13 z := by
        ext z
        have hcanc := (hgb2_cancel z).2
        simp only [linJetMetric4, jetGamma23, jetGamma33, jetBeta2, jetBeta3,
          J_bg, J₃, J₄, DoubleNullJetData4.toStage4, δJ₄, linStage4Step, δJ₃, stage3TopPertJet, zeroJetData4,
          uSqHalfProj4, B2, B3, F13, kerrExpWeight_projH4,
          projH4_idem, projH4_two, projH4_three] at hcanc ⊢
        simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        linear_combination (1 / 2 : ℝ) * (z 0) ^ 2 * hcanc
      rw [hrew]
      have c1 := (hu.pow 2).mul ((ew1.neg.mul b2_bg_cd).mul (contDiff_liftPt2_4 hK23_cd).contDiffOn)
      have c2 := (hu.pow 2).mul ((ew1.neg.mul b3_bg_cd).mul (contDiff_liftPt2_4 hK33_cd).contDiffOn)
      exact ((hu2_j3 (ew1.neg.mul b2_bg_cd) hK23_cd h23_xy).add hopen hz₀_cyl c1 c2
        (hu2_j3 (ew1.neg.mul b3_bg_cd) hK33_cd h33_xy)).add hopen hz₀_cyl (c1.add c2)
        ((hu.pow 3).mul hF13_cd) (hu3_zero_j3 hF13_cd hF13_z0)
    have h21_eq4 : (fun z => linJetMetric4 J₄ δJ₄ z 2 1 - g₄_mod z 2 1) =
        fun z => linJetMetric4 J₄ δJ₄ z 1 2 - uSqHalfProj4 q2 z := by
      ext z
      dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have h31_eq4 : (fun z => linJetMetric4 J₄ δJ₄ z 3 1 - g₄_mod z 3 1) =
        fun z => linJetMetric4 J₄ δJ₄ z 1 3 - uSqHalfProj4 q3 z := by
      ext z
      dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      ring
    have hAB_eq4 : ∀ i j : Fin 4, (i = 2 ∨ i = 3) → (j = 2 ∨ j = 3) →
        (fun z => linJetMetric4 J₄ δJ₄ z i j - g₄_mod z i j) =
        (fun z => linJetMetric4 J₃ δJ₃ z i j - g₃_mod z i j) := by
      intro i j hi hj; ext z
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
        (dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod, δJ₄, linStage4Step, δJ₃, stage3TopPertJet, zeroJetData4]
         simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
           Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
           Matrix.head_cons, Matrix.tail_cons]
         ring)
    have hz_j3 : Jet4ZeroAt 3 z₀ (fun _ : Vec4 => (0 : ℝ)) := Jet4ZeroAt.zero _ _
    intro a d
    fin_cases a <;> fin_cases d <;>
      dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · refine hz_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    · simp_rw [h01_eq]; exact hsub3_jet3 0 1
    · refine hz_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    · refine hz_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    · simp_rw [h10_eq]; exact hsub3_jet3 0 1
    · refine h11_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    · refine h12_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    · refine h13_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    · refine hz_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    · rw [h21_eq4]; exact h12_j3
    · rw [hAB_eq4 2 2 (Or.inl rfl) (Or.inl rfl)]; exact hsub3_jet3 2 2
    · rw [hAB_eq4 2 3 (Or.inl rfl) (Or.inr rfl)]; exact hsub3_jet3 2 3
    · refine hz_j3.congr_on hopen hz₀_cyl fun z _ => ?_
      dsimp only [linJetMetric4, g₄_mod, g₃_mod, stage3TopMod, g₄_q, stage4TopQMod]
      simp only [Fin.isValue, Matrix.add_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]; ring
    · rw [h31_eq4]; exact h13_j3
    · rw [hAB_eq4 3 2 (Or.inr rfl) (Or.inl rfl)]; exact hsub3_jet3 3 2
    · rw [hAB_eq4 3 3 (Or.inr rfl) (Or.inr rfl)]; exact hsub3_jet3 3 3
  have hd_g₄_q : ∀ (α β r s : Fin 4),
      pderiv4 0 (pderiv4 α (pderiv4 β (fun z => g₄_q z r s))) z₀ =
        if (r = 1 ∧ s = 2) ∨ (r = 2 ∧ s = 1) then
          (if α = 0 ∧ β ≠ 0 then pderiv4 β q2 z₀ else 0) +
          (if β = 0 ∧ α ≠ 0 then pderiv4 α q2 z₀ else 0)
        else if (r = 1 ∧ s = 3) ∨ (r = 3 ∧ s = 1) then
          (if α = 0 ∧ β ≠ 0 then pderiv4 β q3 z₀ else 0) +
          (if β = 0 ∧ α ≠ 0 then pderiv4 α q3 z₀ else 0)
        else 0 := by
    intro α β r s
    fin_cases r <;> fin_cases s <;>
      simp only [g₄_q, stage4TopQMod, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte]
    all_goals
      first
      | simp only [pderiv4_zero_fn]
      | exact pderiv4_zero_two_uSqHalfProj4_at_slicePt4 hp₀ hq2_cd hq2_z0 α β
      | exact pderiv4_zero_two_uSqHalfProj4_at_slicePt4 hp₀ hq3_cd hq3_z0 α β
  have hd2_B_g₄_q : ∀ (α ρ r s : Fin 4),
      pderiv4 0 (fun w => pderiv4 α (fun z => christoffelB4 g₄_q z ρ r s) w) z₀ =
        pderiv4 0 (pderiv4 α (pderiv4 r (fun z => g₄_q z s ρ))) z₀ +
        pderiv4 0 (pderiv4 α (pderiv4 s (fun z => g₄_q z r ρ))) z₀ -
        pderiv4 0 (pderiv4 α (pderiv4 ρ (fun z => g₄_q z r s))) z₀ := by
    intro α ρ r s
    have hd1 : ∀ (k i j : Fin 4), ContDiffOn ℝ smoothOrder
        (pderiv4 k (fun z => g₄_q z i j)) (cylH4 0 2) :=
      fun k i j => contDiffOn_smooth_pderiv4 hopen k (hg₄_q_cd i j)
    have hd2 : ∀ (m k i j : Fin 4), DifferentiableAt ℝ
        (pderiv4 m (pderiv4 k (fun z => g₄_q z i j))) z₀ :=
      fun m k i j => hdiff_cyl (contDiffOn_smooth_pderiv4 hopen m (hd1 k i j)) z₀ hz₀_cyl
    have heq_α : EqOn (fun w => pderiv4 α (fun z => christoffelB4 g₄_q z ρ r s) w)
        (fun w => pderiv4 α (pderiv4 r (fun z => g₄_q z s ρ)) w +
          pderiv4 α (pderiv4 s (fun z => g₄_q z r ρ)) w -
          pderiv4 α (pderiv4 ρ (fun z => g₄_q z r s)) w) (cylH4 0 2) := by
      intro w hw
      have d1 := hdiff_cyl (hd1 r s ρ) w hw
      have d2 := hdiff_cyl (hd1 s r ρ) w hw
      have d3 := hdiff_cyl (hd1 ρ r s) w hw
      change pderiv4 α (fun z =>
        pderiv4 r (fun z' => g₄_q z' s ρ) z +
        pderiv4 s (fun z' => g₄_q z' r ρ) z -
        pderiv4 ρ (fun z' => g₄_q z' r s) z) w =
        pderiv4 α (pderiv4 r (fun z => g₄_q z s ρ)) w +
          pderiv4 α (pderiv4 s (fun z => g₄_q z r ρ)) w -
          pderiv4 α (pderiv4 ρ (fun z => g₄_q z r s)) w
      rw [pderiv4_sub (d1.fun_add d2) d3 α, pderiv4_add d1 d2 α]
    rw [pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen.mem_nhds hz₀_cyl) heq_α) 0,
        pderiv4_sub ((hd2 α r s ρ).fun_add (hd2 α s r ρ)) (hd2 α ρ r s) 0,
        pderiv4_add (hd2 α r s ρ) (hd2 α s r ρ) 0]
  exact ⟨hg₄_q_cd, hg₄_q_jet2, hsub4_jet3, hd_g₄_q, hd2_B_g₄_q⟩

/-- Top-order (`l ∈ {3, 4, 5}`) evaluation of `kerrBSubW1Pointwise` and `kerrBSubKOnlyPointwise`
at `p₀ ∈ stereoDisk2 4`:
- `kerrBSubW1Pointwise b hb c (taylorMon2 l p₀) i p₀ = 0` identically;
- `kerrBSubKOnlyPointwise` matches the exact covariant 2nd-order symbol on `(K22, K23, K33)`. -/
theorem kerrBSub_pointwise_top_eval (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p₀ : Pt2} (hp₀ : p₀ ∈ stereoDisk2 4)
    (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5) :
    (∀ i : Fin 3, kerrBSubW1Pointwise b hb c (taylorMon2 l p₀) i p₀ = 0) ∧
    (∀ {S22 S23 S33 : Pt2 → ℝ},
      ContDiff ℝ smoothOrder S22 → ContDiff ℝ smoothOrder S23 → ContDiff ℝ smoothOrder S33 →
      let K22 := fun q => S22 q * taylorMon2 l p₀ q
      let K23 := fun q => S23 q * taylorMon2 l p₀ q
      let K33 := fun q => S33 q * taylorMon2 l p₀ q
      let g22 := unitKerrHorG22 b p₀
      let g23 := unitKerrHorG23 b p₀
      let g33 := unitKerrHorG33 b p₀
      let Δ₀ := g22 * g33 - g23 ^ 2
      let dxx := if l = 3 then (1 : ℝ) else 0
      let dxy := if l = 4 then (1 : ℝ) else 0
      let dyy := if l = 5 then (1 : ℝ) else 0
      kerrBSubKOnlyPointwise b hb c K22 K23 K33 0 p₀ =
        (g22 * (S22 p₀ * dyy) - g22 * (S33 p₀ * dxx) +
          2 * g23 * (S23 p₀ * dxx) - 2 * g23 * (S22 p₀ * dxy)) / Δ₀ ∧
      kerrBSubKOnlyPointwise b hb c K22 K23 K33 1 p₀ =
        (g22 * (S23 p₀ * dyy) - g22 * (S33 p₀ * dxy) +
          g33 * (S23 p₀ * dxx) - g33 * (S22 p₀ * dxy)) / Δ₀ ∧
      kerrBSubKOnlyPointwise b hb c K22 K23 K33 2 p₀ =
        (2 * g23 * (S23 p₀ * dyy) - 2 * g23 * (S33 p₀ * dxy) -
          g33 * (S22 p₀ * dyy) + g33 * (S33 p₀ * dxx)) / Δ₀) := by
  have hopen := isOpen_cylH4 0 2
  have hdiff_cyl : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ∀ w ∈ cylH4 0 2, DifferentiableAt ℝ f w :=
    fun hf w hw => (hf.contDiffAt (hopen.mem_nhds hw)).differentiableAt (by simp [smoothOrder])
  let z₀ := slicePt4 p₀
  have hz₀_cyl : z₀ ∈ cylH4 0 2 := (slicePt4_mem_cylH4_of_disk4 hp₀).1
  let J_bg := unitKerrVacJet b hb c
  let J₃ := J_bg.toStage3
  let J₄ := J_bg.toStage4
  obtain ⟨_, _, _, _, hst3_f, hst4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  obtain ⟨hbg_Ω, hbg_22, hbg_23, hbg_33, hbg_b12, hbg_b13, _, _, _, hbg_w1, hbg_b22, hbg_b23, _⟩ :=
    contDiffOn_unitKerrVacJet_fields b hb c
  obtain ⟨hU3_open, hH3_mem, hg3_cd, hg3_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₃
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage3) rfl
  obtain ⟨hU4_open, hH4_mem, hg4_cd, hg4_det, _⟩ := unitKerrStage_domain_and_smooth b hb c J₄
    (fun k => (unitKerrVacJet_forall_nat_cd b hb c k).toStage4) rfl
  have hz₀_U3 : z₀ ∈ jetDoubleNullDomain4 0 2 J₃ := hH3_mem z₀ hz₀_cyl (slicePt4_zero p₀)
  have hz₀_U4 : z₀ ∈ jetDoubleNullDomain4 0 2 J₄ := hH4_mem z₀ hz₀_cyl (slicePt4_zero p₀)
  have hsub3 : jetDoubleNullDomain4 0 2 J₃ ⊆ cylH4 0 2 := fun _ hw => hw.1
  have hsub4 : jetDoubleNullDomain4 0 2 J₄ ⊆ cylH4 0 2 := fun _ hw => hw.1
  have hp : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f (cylH4 0 2) →
      ContDiffOn ℝ smoothOrder (fun z => f (projH4 z)) (cylH4 0 2) :=
    fun hf => hf.comp contDiff_projH4.contDiffOn fun _ hw => projH4_mem_cylH4.mpr hw
  have hu : ContDiffOn ℝ smoothOrder (fun z : Vec4 => z 0) (cylH4 0 2) :=
    (coordCLM4 0).contDiff.contDiffOn
  have hbg_Ω_z0 : J_bg.Ω₀ z₀ = 1 := unitKerrVacJet_Ω₀_slicePt4 b hb c p₀
  obtain ⟨hbg_g22_z0, hbg_g23_z0, hbg_g33_z0⟩ := unitKerrVacJet_g_eq b hb c z₀
  simp only [z₀, slicePt4_two, slicePt4_three, Prod.mk.eta] at hbg_g22_z0 hbg_g23_z0 hbg_g33_z0
  have hΔ_pos : 0 < unitKerrHorG22 b p₀ * unitKerrHorG33 b p₀ - (unitKerrHorG23 b p₀) ^ 2 := by
    rw [unitKerrHor_det_eq]; exact unitKerrHorDet_pos b p₀
  have hΔ_ne : unitKerrHorG22 b p₀ * unitKerrHorG33 b p₀ - (unitKerrHorG23 b p₀) ^ 2 ≠ 0 :=
    ne_of_gt hΔ_pos
  have hinv3 : (jetDoubleNullMetric4 J₃ z₀)⁻¹ = invStage0Mat4 J_bg z₀ := by
    rw [inv_jetDoubleNullMetric4_eq_invStage0Mat4 J₃ z₀
      (by dsimp [J₃, DoubleNullJetData4.toStage3]; rw [projH4_slicePt4, hbg_Ω_z0]; norm_num)
      (by dsimp [J₃, DoubleNullJetData4.toStage3]; rw [projH4_slicePt4, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]; exact hΔ_ne)
      (Or.inl (slicePt4_zero p₀))]
    rfl
  have hinv4 : (jetDoubleNullMetric4 J₄ z₀)⁻¹ = invStage0Mat4 J_bg z₀ := by
    rw [inv_jetDoubleNullMetric4_eq_invStage0Mat4 J₄ z₀
      (by dsimp [J₄, DoubleNullJetData4.toStage4]; rw [projH4_slicePt4, hbg_Ω_z0]; norm_num)
      (by dsimp [J₄, DoubleNullJetData4.toStage4]; rw [projH4_slicePt4, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]; exact hΔ_ne)
      (Or.inl (slicePt4_zero p₀))]
    rfl
  have eval_stage45 : ∀ (SW S22 S23 S33 : Pt2 → ℝ),
      ContDiff ℝ smoothOrder SW → ContDiff ℝ smoothOrder S22 →
      ContDiff ℝ smoothOrder S23 → ContDiff ℝ smoothOrder S33 →
      let W1 := fun q => SW q * taylorMon2 l p₀ q
      let K22 := fun q => S22 q * taylorMon2 l p₀ q
      let K23 := fun q => S23 q * taylorMon2 l p₀ q
      let K33 := fun q => S33 q * taylorMon2 l p₀ q
      let δJ₃ : DoubleNullJetData4 := stage3TopPertJet b W1 K22 K23 K33
      let g22 := unitKerrHorG22 b p₀
      let g23 := unitKerrHorG23 b p₀
      let g33 := unitKerrHorG33 b p₀
      let Δ₀ := g22 * g33 - g23 ^ 2
      let dxx := if l = 3 then (1 : ℝ) else 0
      let dxy := if l = 4 then (1 : ℝ) else 0
      let dyy := if l = 5 then (1 : ℝ) else 0
      linStage5SymRHS b hb c (linStage4Step b hb c δJ₃) z₀ 0 =
        (g22 * (S22 p₀ * dyy) - g22 * (S33 p₀ * dxx) +
          2 * g23 * (S23 p₀ * dxx) - 2 * g23 * (S22 p₀ * dxy)) / Δ₀ ∧
      linStage5SymRHS b hb c (linStage4Step b hb c δJ₃) z₀ 1 =
        (g22 * (S23 p₀ * dyy) - g22 * (S33 p₀ * dxy) +
          g33 * (S23 p₀ * dxx) - g33 * (S22 p₀ * dxy)) / Δ₀ ∧
      linStage5SymRHS b hb c (linStage4Step b hb c δJ₃) z₀ 2 =
        (2 * g23 * (S23 p₀ * dyy) - 2 * g23 * (S33 p₀ * dxy) -
          g33 * (S22 p₀ * dyy) + g33 * (S33 p₀ * dxx)) / Δ₀ := by
    intro SW S22 S23 S33 hSW hS22 hS23 hS33 W1 K22 K23 K33 δJ₃ g22 g23 g33 Δ₀ dxx dxy dyy
    have hW1_cd : ContDiff ℝ smoothOrder W1 := hSW.mul (contDiff_taylorMon2 l p₀)
    have hK22_cd : ContDiff ℝ smoothOrder K22 := hS22.mul (contDiff_taylorMon2 l p₀)
    have hK23_cd : ContDiff ℝ smoothOrder K23 := hS23.mul (contDiff_taylorMon2 l p₀)
    have hK33_cd : ContDiff ℝ smoothOrder K33 := hS33.mul (contDiff_taylorMon2 l p₀)
    obtain ⟨hW0, hWX, hWY, hWXX, hWXY, hWYX, hWYY, hW_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hSW
    obtain ⟨h22_0, h22_X, h22_Y, h22_XX, h22_XY, h22_YX, h22_YY, h22_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS22
    obtain ⟨h23_0, h23_X, h23_Y, h23_XX, h23_XY, h23_YX, h23_YY, h23_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS23
    obtain ⟨h33_0, h33_X, h33_Y, h33_XX, h33_XY, h33_YX, h33_YY, h33_xy⟩ := mul_taylorMon2_top_derivs l hl p₀ hS33
    have ew1 : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) (cylH4 0 2) :=
      (contDiff_kerrExpWeight b (-1)).contDiffOn
    let g₃_mod : Sym2Field4 := stage3TopMod W1 K22 K23 K33
    obtain ⟨hδJ₃_sm, hg₃_mod_cd, hg₃_mod_jet2, hsub3_jet3, hR3_zero⟩ :=
      stage3TopMod_jet3_and_R3_zero b hb c hp₀ hW1_cd hK22_cd hK23_cd hK33_cd
        hW_xy h22_xy h23_xy h33_xy
    let δJ₄ := linStage4Step b hb c δJ₃
    have hδJ₄_sm : JetSmoothOn4 δJ₄ := jetSmoothOn4_linStage4Step b hb c hδJ₃_sm
    obtain ⟨hd_g₃, hd2_lift, hd2_B_g₃⟩ :=
      stage3TopMod_d3_and_B (p₀ := p₀) hW1_cd hK22_cd hK23_cd hK33_cd
    let q2 : Vec4 → ℝ := stage3TopQ b hb c δJ₃ 2
    let q3 : Vec4 → ℝ := stage3TopQ b hb c δJ₃ 3
    have hR3_cd : ∀ A : Fin 4, ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) z 0 A)
        (jetDoubleNullDomain4 0 2 J₃) := fun A =>
      (contDiffOn_uncurry_linRicci4 (W := Set.univ ×ˢ jetDoubleNullDomain4 0 2 J₃)
        (g₀ := jetDoubleNullMetric4 J₃) (g₁ := fun (_ : Pt2) => linJetMetric4 J₃ δJ₃)
        (isOpen_univ.prod hU3_open)
        (fun r s => (hg3_cd r s).comp contDiff_snd.contDiffOn fun _ hq => hq.2.1)
        (fun _ hq => hg3_det _ hq.2)
        (fun r s => (contDiffOn_uncurry_linJetMetric4 (J₀ := J₃) (δJ := fun _ => δJ₃) hst3_f hδJ₃_sm r s).mono
          fun _ hq => ⟨trivial, hq.2.1⟩)).1 0 A
      |> fun hc => hc.comp ((contDiff_const (c := ((0 : ℝ), (0 : ℝ)))).prodMk contDiff_id).contDiffOn
          fun _ hz => ⟨trivial, hz⟩
    have hR3_p_cd : ∀ A : Fin 4, ContDiffOn ℝ smoothOrder
        (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) (projH4 z) 0 A)
        (cylH4 0 2) := fun A =>
      (hR3_cd A).comp contDiff_projH4.contDiffOn fun _ hw =>
        hH3_mem (projH4 _) (projH4_mem_cylH4.mpr hw) (projH4_zero _)
    have hq2_cd : ContDiffOn ℝ smoothOrder q2 (cylH4 0 2) :=
      (contDiffOn_const.mul ((hp hbg_Ω).pow 2)).mul (hR3_p_cd 2)
    have hq3_cd : ContDiffOn ℝ smoothOrder q3 (cylH4 0 2) :=
      (contDiffOn_const.mul ((hp hbg_Ω).pow 2)).mul (hR3_p_cd 3)
    have hq2_z0 : q2 z₀ = 0 := by dsimp [q2, stage3TopQ, z₀]; rw [projH4_slicePt4, hR3_zero 2, mul_zero]
    have hq3_z0 : q3 z₀ = 0 := by dsimp [q3, stage3TopQ, z₀]; rw [projH4_slicePt4, hR3_zero 3, mul_zero]
    have hp_q : ∀ (C : Fin 4), C ≠ 0 → ∀ (A : Fin 4),
        pderiv4 C (fun z => 4 * (J_bg.Ω₀ (projH4 z)) ^ 2 *
          linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) (projH4 z) 0 A) z₀ =
        4 * pderiv4 C (fun w => linRicci4 (jetDoubleNullMetric4 J₃) g₃_mod w 0 A) z₀ := by
      intro C hC A
      have hd_om : DifferentiableAt ℝ (fun z => 4 * (J_bg.Ω₀ (projH4 z)) ^ 2) z₀ :=
        ((contDiffOn_const.mul ((hp hbg_Ω).pow 2)).contDiffAt (hopen.mem_nhds hz₀_cyl)).differentiableAt
          (by simp [smoothOrder])
      have hd_R : DifferentiableAt ℝ
          (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) (projH4 z) 0 A) z₀ :=
        ((hR3_p_cd A).contDiffAt (hopen.mem_nhds hz₀_cyl)).differentiableAt (by simp [smoothOrder])
      have hd_Run : DifferentiableAt ℝ
          (fun w => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) w 0 A) z₀ :=
        ((hR3_cd A).contDiffAt (hU3_open.mem_nhds hz₀_U3)).differentiableAt (by simp [smoothOrder])
      rw [pderiv4_mul hd_om hd_R C]
      have hR0 : linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) (projH4 z₀) 0 A = 0 := by
        rw [projH4_slicePt4]; exact hR3_zero A
      have hp_R : pderiv4 C (fun z => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) (projH4 z) 0 A) z₀ =
          pderiv4 C (fun w => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) w 0 A) z₀ := by
        have hd_Run' : DifferentiableAt ℝ
            (fun w => linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) w 0 A) (projH4 z₀) := by
          rw [projH4_slicePt4]; exact hd_Run
        simpa [z₀, projH4_slicePt4] using pderiv4_comp_projH4_ne_zero hd_Run' hC
      rw [hR0, mul_zero, zero_add, projH4_slicePt4, hbg_Ω_z0, one_pow, mul_one, hp_R,
          pderiv4_linRicci4_eq_of_sub_jet4ZeroAt_three hU3_open hz₀_U3
            (fun r s => (hg3_cd r s).mono hsub3) hg3_det
            (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst3_f hδJ₃_sm r s).mono hsub3)
            (fun r s => (hg₃_mod_cd r s).mono hsub3)
            (fun r s => (hsub3_jet3 r s).congr_on hU3_open hz₀_U3 fun _ _ => rfl) C 0 A]
    have hq2_d : pderiv4 2 q2 z₀ = -4 * pderivX (pderivX W1) p₀ +
          2 * (g22 * (pderivY (pderivX K23) p₀ - pderivX (pderivX K33) p₀) +
               g23 * (pderivX (pderivX K23) p₀ - pderivY (pderivX K22) p₀)) / Δ₀ ∧
        pderiv4 3 q2 z₀ = -4 * pderivY (pderivX W1) p₀ +
          2 * (g22 * (pderivY (pderivY K23) p₀ - pderivY (pderivX K33) p₀) +
               g23 * (pderivY (pderivX K23) p₀ - pderivY (pderivY K22) p₀)) / Δ₀ ∧
        pderiv4 2 q3 z₀ = -4 * pderivX (pderivY W1) p₀ +
          2 * (g23 * (pderivY (pderivX K23) p₀ - pderivX (pderivX K33) p₀) +
               g33 * (pderivX (pderivX K23) p₀ - pderivY (pderivX K22) p₀)) / Δ₀ ∧
        pderiv4 3 q3 z₀ = -4 * pderivY (pderivY W1) p₀ +
          2 * (g23 * (pderivY (pderivY K23) p₀ - pderivY (pderivX K33) p₀) +
               g33 * (pderivY (pderivX K23) p₀ - pderivY (pderivY K22) p₀)) / Δ₀ := by
      have eval_C_A : ∀ (C A : Fin 4), C = 2 ∨ C = 3 → A = 2 ∨ A = 3 →
          pderiv4 C (fun w => linRicci4 (jetDoubleNullMetric4 J₃) g₃_mod w 0 A) z₀ =
            (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, invStage0Mat4 J_bg z₀ σ ρ *
              (pderiv4 C (fun w => pderiv4 σ (fun z => christoffelB4 g₃_mod z ρ A 0) w) z₀ -
               pderiv4 C (fun w => pderiv4 A (fun z => christoffelB4 g₃_mod z ρ σ 0) w) z₀) := by
        intro C A _ _
        rw [pderiv4_linRicci4_eq_of_jet4ZeroAt_two hU3_open hz₀_U3
              (fun r s => (hg3_cd r s).mono hsub3) hg3_det
              (fun r s => (hg₃_mod_cd r s).mono hsub3)
              (fun r s => (hg₃_mod_jet2 r s).congr_on hU3_open hz₀_U3 fun _ _ => rfl) C 0 A,
            hinv3]
      have hcomm23 : pderivX (pderivY K23) p₀ = pderivY (pderivX K23) p₀ :=
        pderivX_pderivY_comm hK23_cd p₀
      have hcomm22 : pderivX (pderivY K22) p₀ = pderivY (pderivX K22) p₀ :=
        pderivX_pderivY_comm hK22_cd p₀
      have hcomm33 : pderivX (pderivY K33) p₀ = pderivY (pderivX K33) p₀ :=
        pderivX_pderivY_comm hK33_cd p₀
      have hcommW : pderivX (pderivY W1) p₀ = pderivY (pderivX W1) p₀ :=
        pderivX_pderivY_comm hW1_cd p₀
      have hbg_Ω_s : (unitKerrVacJet b hb c).Ω₀ (slicePt4 p₀) = 1 := hbg_Ω_z0
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hp_q 2 (by decide) 2, eval_C_A 2 2 (Or.inl rfl) (Or.inl rfl)]
        simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          zero_mul, add_zero, zero_add]
        dsimp only [g₃_mod, z₀]; simp only [hd2_B_g₃, hd_g₃, hd2_lift hW1_cd, hd2_lift hK22_cd, hd2_lift hK23_cd, hd2_lift hK33_cd,
          Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte]
        dsimp only [J_bg, z₀]
        simp only [projH4_slicePt4, hbg_Ω_s, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
        repeat' first | rw [hcomm23] | rw [hcomm22] | rw [hcomm33] | rw [hcommW]
        dsimp only [g22, g23, g33, Δ₀]; field_simp [hΔ_ne]; ring
      · rw [hp_q 3 (by decide) 2, eval_C_A 3 2 (Or.inr rfl) (Or.inl rfl)]
        simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          zero_mul, add_zero, zero_add]
        dsimp only [g₃_mod, z₀]; simp only [hd2_B_g₃, hd_g₃, hd2_lift hW1_cd, hd2_lift hK22_cd, hd2_lift hK23_cd, hd2_lift hK33_cd,
          Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte]
        dsimp only [J_bg, z₀]
        simp only [projH4_slicePt4, hbg_Ω_s, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
        repeat' first | rw [hcomm23] | rw [hcomm22] | rw [hcomm33] | rw [hcommW]
        dsimp only [g22, g23, g33, Δ₀]; field_simp [hΔ_ne]; ring
      · rw [hp_q 2 (by decide) 3, eval_C_A 2 3 (Or.inl rfl) (Or.inr rfl)]
        simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          zero_mul, add_zero, zero_add]
        dsimp only [g₃_mod, z₀]; simp only [hd2_B_g₃, hd_g₃, hd2_lift hW1_cd, hd2_lift hK22_cd, hd2_lift hK23_cd, hd2_lift hK33_cd,
          Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte]
        dsimp only [J_bg, z₀]
        simp only [projH4_slicePt4, hbg_Ω_s, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
        repeat' first | rw [hcomm23] | rw [hcomm22] | rw [hcomm33] | rw [hcommW]
        dsimp only [g22, g23, g33, Δ₀]; field_simp [hΔ_ne]; ring
      · rw [hp_q 3 (by decide) 3, eval_C_A 3 3 (Or.inr rfl) (Or.inr rfl)]
        simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          zero_mul, add_zero, zero_add]
        dsimp only [g₃_mod, z₀]; simp only [hd2_B_g₃, hd_g₃, hd2_lift hW1_cd, hd2_lift hK22_cd, hd2_lift hK23_cd, hd2_lift hK33_cd,
          Fin.isValue, Fin.reduceEq, or_self, or_true, or_false, and_self, and_true, and_false, ↓reduceIte]
        dsimp only [J_bg, z₀]
        simp only [projH4_slicePt4, hbg_Ω_s, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
        repeat' first | rw [hcomm23] | rw [hcomm22] | rw [hcomm33] | rw [hcommW]
        dsimp only [g22, g23, g33, Δ₀]; field_simp [hΔ_ne]; ring
    -- Stage 5 model metric `g₄_mod = g₃_mod + uSqHalfProj4` in `(1, 2), (2, 1), (1, 3), (3, 1)`:
    let g₄_q : Sym2Field4 := stage4TopQMod q2 q3
    let g₄_mod : Sym2Field4 := fun z => g₃_mod z + g₄_q z
    obtain ⟨hg₄_q_cd, hg₄_q_jet2, hsub4_jet3, hd_g₄_q, hd2_B_g₄_q⟩ :=
      stage4TopMod_jet3 b hb c hp₀ hK22_cd hK23_cd hK33_cd h22_xy h23_xy h33_xy
        hδJ₃_sm hg₃_mod_cd hg₃_mod_jet2 hsub3_jet3 hR3_zero hq2_cd hq3_cd hq2_z0 hq3_z0
    have hg₄_mod_cd : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun z => g₄_mod z a d) (cylH4 0 2) :=
      fun a d => (hg₃_mod_cd a d).add (hg₄_q_cd a d)
    -- Evaluate `linStage5SymRHS b hb c δJ₄ z₀ i` for `i = 0, 1, 2`!
    have hmat_zero : ∀ i j : Fin 3,
        linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j (projH4 z₀) = 0 := by
      intro i j
      have h0_g : δJ₄.g22 = (fun _ => 0) ∧ δJ₄.g23 = (fun _ => 0) ∧ δJ₄.g33 = (fun _ => 0) :=
        ⟨rfl, rfl, rfl⟩
      rw [h0_g.1, h0_g.2.1, h0_g.2.2]
      fin_cases i <;> fin_cases j <;>
        (simp only [linStage2Mat4, linStage2MatEntry, pderiv4_zero_fn,
          Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.val_zero, Fin.val_one]
         ring)
    have hrhs5_eq : ∀ i : Fin 3,
        linStage5SymRHS b hb c δJ₄ z₀ i =
          -2 * (pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J₄) g₃_mod w (tanPairA i) (tanPairB i)) z₀ +
                pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J₄) g₄_q w (tanPairA i) (tanPairB i)) z₀) := by
      intro i
      have hm0 : ∀ j : Fin 3,
          linStage2Mat4 (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
            (unitKerrVacJet b hb c).g33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j (projH4 z₀) = 0 :=
        fun j => hmat_zero i j
      have hpz : projH4 z₀ = z₀ := projH4_slicePt4 p₀
      have hΩ1 : (unitKerrVacJet b hb c).Ω₀ z₀ = 1 := hbg_Ω_z0
      unfold linStage5SymRHS
      dsimp only
      simp_rw [hm0, zero_mul, Finset.sum_const_zero, zero_sub]
      rw [hpz, hΩ1, one_pow, mul_one]
      change -(2 * pderiv4 0 (fun w =>
        linRicci4 (jetDoubleNullMetric4 J₄) (linJetMetric4 J₄ δJ₄) w
          (tanPairA i) (tanPairB i)) z₀) = _
      rw [pderiv4_linRicci4_eq_of_sub_jet4ZeroAt_three hU4_open hz₀_U4
            (fun r s => (hg4_cd r s).mono hsub4) hg4_det
            (fun r s => (contDiffOn_linJetMetric4_of_jetSmoothOn4 hst4_f hδJ₄_sm r s).mono hsub4)
            (fun r s => (hg₄_mod_cd r s).mono hsub4)
            (fun r s => (hsub4_jet3 r s).congr_on hU4_open hz₀_U4 fun _ _ => rfl)
            0 (tanPairA i) (tanPairB i),
          (linRicci4_and_pderiv4_linear_on hU4_open
            (fun r s => ((hg4_cd r s).mono hsub4).of_le (WithTop.coe_le_coe.mpr le_top)) hg4_det
            (fun r s => ((hg₃_mod_cd r s).mono hsub4).of_le (WithTop.coe_le_coe.mpr le_top))
            (fun r s => ((hg₄_q_cd r s).mono hsub4).of_le (WithTop.coe_le_coe.mpr le_top))).2.2.1
            z₀ hz₀_U4 0 (tanPairA i) (tanPairB i)]
      ring
    have eval_p0_g₃ : ∀ A B : Fin 4,
        pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J₄) g₃_mod w A B) z₀ =
          (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, invStage0Mat4 J_bg z₀ σ ρ *
            (pderiv4 0 (fun w => pderiv4 σ (fun z => christoffelB4 g₃_mod z ρ B A) w) z₀ -
             pderiv4 0 (fun w => pderiv4 B (fun z => christoffelB4 g₃_mod z ρ σ A) w) z₀) := by
      intro A B
      rw [pderiv4_linRicci4_eq_of_jet4ZeroAt_two hU4_open hz₀_U4
            (fun r s => (hg4_cd r s).mono hsub4) hg4_det
            (fun r s => (hg₃_mod_cd r s).mono hsub4)
            (fun r s => (hg₃_mod_jet2 r s).congr_on hU4_open hz₀_U4 fun _ _ => rfl) 0 A B,
          hinv4]
    have eval_p0_g₄_q : ∀ A B : Fin 4,
        pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J₄) g₄_q w A B) z₀ =
          (1 / 2 : ℝ) * ∑ σ : Fin 4, ∑ ρ : Fin 4, invStage0Mat4 J_bg z₀ σ ρ *
            (pderiv4 0 (fun w => pderiv4 σ (fun z => christoffelB4 g₄_q z ρ B A) w) z₀ -
             pderiv4 0 (fun w => pderiv4 B (fun z => christoffelB4 g₄_q z ρ σ A) w) z₀) := by
      intro A B
      rw [pderiv4_linRicci4_eq_of_jet4ZeroAt_two hU4_open hz₀_U4
            (fun r s => (hg4_cd r s).mono hsub4) hg4_det
            (fun r s => (hg₄_q_cd r s).mono hsub4)
            (fun r s => (hg₄_q_jet2 r s).congr_on hU4_open hz₀_U4 fun _ _ => rfl) 0 A B,
          hinv4]
    obtain ⟨hq2_2, hq2_3, hq3_2, hq3_3⟩ := hq2_d
    dsimp only [q2, q3, δJ₃, z₀] at hq2_2 hq2_3 hq3_2 hq3_3
    refine ⟨?_, ?_, ?_⟩
    · rw [hrhs5_eq 0]; dsimp only [tanPairA, tanPairB]
      rw [eval_p0_g₃ 2 2, eval_p0_g₄_q 2 2]
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, add_zero, zero_add]
      dsimp only [g₃_mod, g₄_q, q2, q3, δJ₃, z₀]; simp only [hd2_B_g₃, hd_g₃, hd2_B_g₄_q, hd_g₄_q,
        hd2_lift hW1_cd, hd2_lift hK22_cd, hd2_lift hK23_cd, hd2_lift hK33_cd,
        Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      repeat' first | rw [hq2_2] | rw [hq2_3] | rw [hq3_2] | rw [hq3_3]
      have hbg_Ω_s : (unitKerrVacJet b hb c).Ω₀ (slicePt4 p₀) = 1 := hbg_Ω_z0
      dsimp only [J_bg, z₀]
      simp only [projH4_slicePt4, hbg_Ω_s, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
      dsimp only [W1, K22, K23, K33]
      repeat' first
        | rw [hWXX] | rw [hWXY] | rw [hWYX] | rw [hWYY]
        | rw [h22_XX] | rw [h22_XY] | rw [h22_YX] | rw [h22_YY]
        | rw [h23_XX] | rw [h23_XY] | rw [h23_YX] | rw [h23_YY]
        | rw [h33_XX] | rw [h33_XY] | rw [h33_YX] | rw [h33_YY]
      dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy]; field_simp [hΔ_ne]; ring
    · rw [hrhs5_eq 1]; dsimp only [tanPairA, tanPairB]
      rw [eval_p0_g₃ 2 3, eval_p0_g₄_q 2 3]
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, add_zero, zero_add]
      dsimp only [g₃_mod, g₄_q, q2, q3, δJ₃, z₀]; simp only [hd2_B_g₃, hd_g₃, hd2_B_g₄_q, hd_g₄_q,
        hd2_lift hW1_cd, hd2_lift hK22_cd, hd2_lift hK23_cd, hd2_lift hK33_cd,
        Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      repeat' first | rw [hq2_2] | rw [hq2_3] | rw [hq3_2] | rw [hq3_3]
      have hbg_Ω_s : (unitKerrVacJet b hb c).Ω₀ (slicePt4 p₀) = 1 := hbg_Ω_z0
      dsimp only [J_bg, z₀]
      simp only [projH4_slicePt4, hbg_Ω_s, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
      dsimp only [W1, K22, K23, K33]
      repeat' first
        | rw [hWXX] | rw [hWXY] | rw [hWYX] | rw [hWYY]
        | rw [h22_XX] | rw [h22_XY] | rw [h22_YX] | rw [h22_YY]
        | rw [h23_XX] | rw [h23_XY] | rw [h23_YX] | rw [h23_YY]
        | rw [h33_XX] | rw [h33_XY] | rw [h33_YX] | rw [h33_YY]
      dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy]; field_simp [hΔ_ne]; ring
    · rw [hrhs5_eq 2]; dsimp only [tanPairA, tanPairB]
      rw [eval_p0_g₃ 3 3, eval_p0_g₄_q 3 3]
      simp only [Fin.sum_univ_four, invStage0Mat4, Fin.isValue,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        zero_mul, add_zero, zero_add]
      dsimp only [g₃_mod, g₄_q, q2, q3, δJ₃, z₀]; simp only [hd2_B_g₃, hd_g₃, hd2_B_g₄_q, hd_g₄_q,
        hd2_lift hW1_cd, hd2_lift hK22_cd, hd2_lift hK23_cd, hd2_lift hK33_cd,
        Fin.isValue, Fin.reduceEq, or_self, or_true, or_false,
        and_self, and_true, and_false, ne_eq, not_true_eq_false, not_false_eq_true, ↓reduceIte]
      repeat' first | rw [hq2_2] | rw [hq2_3] | rw [hq3_2] | rw [hq3_3]
      have hbg_Ω_s : (unitKerrVacJet b hb c).Ω₀ (slicePt4 p₀) = 1 := hbg_Ω_z0
      dsimp only [J_bg, z₀]
      simp only [projH4_slicePt4, hbg_Ω_s, hbg_g22_z0, hbg_g23_z0, hbg_g33_z0]
      dsimp only [W1, K22, K23, K33]
      repeat' first
        | rw [hWXX] | rw [hWXY] | rw [hWYX] | rw [hWYY]
        | rw [h22_XX] | rw [h22_XY] | rw [h22_YX] | rw [h22_YY]
        | rw [h23_XX] | rw [h23_XY] | rw [h23_YX] | rw [h23_YY]
        | rw [h33_XX] | rw [h33_XY] | rw [h33_YX] | rw [h33_YY]
      dsimp only [g22, g23, g33, Δ₀, dxx, dxy, dyy]; field_simp [hΔ_ne]; ring
  have hz0_fn : (fun z : Vec4 => kerrExpWeight b (-1) z * (0 * taylorMon2 l p₀ (z 2, z 3))) =
      fun _ => 0 := by ext z; ring
  have h1_fn : (fun z : Vec4 => kerrExpWeight b (-1) z * (1 * taylorMon2 l p₀ (z 2, z 3))) =
      fun z => kerrExpWeight b (-1) z * taylorMon2 l p₀ (z 2, z 3) := by ext z; ring
  constructor
  · intro i
    have hW := eval_stage45 (fun _ => 1) (fun _ => 0) (fun _ => 0) (fun _ => 0)
      contDiff_const contDiff_const contDiff_const contDiff_const
    dsimp only [z₀, stage3TopPertJet, zeroJetData4] at hW
    simp_rw [hz0_fn, h1_fn] at hW
    unfold kerrBSubW1Pointwise
    dsimp only [pSubW1OnlyJet3, zeroJetData4]
    fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    · rw [hW.1]; ring
    · rw [hW.2.1]; ring
    · rw [hW.2.2]; ring
  · intro S22 S23 S33 hS22 hS23 hS33
    have hK := eval_stage45 (fun _ => 0) S22 S23 S33 contDiff_const hS22 hS23 hS33
    dsimp only [z₀, stage3TopPertJet, zeroJetData4] at hK ⊢
    simp_rw [hz0_fn] at hK
    unfold kerrBSubKOnlyPointwise
    dsimp only [pSubKOnlyJet3, zeroJetData4]
    exact hK

lemma kerrBSubW1Coeff_top_eq_zero (b : ℝ) (hb : |b| < 1) (a₂ d₂ : Fin 3) (c : Bool)
    (l : Fin 6) (hl : l = 3 ∨ l = 4 ∨ l = 5) {p : Pt2} (hp : p ∈ stereoDisk2 4) :
    kerrBSubW1Coeff b hb a₂ d₂ c l p = 0 := by
  have h0 := (kerrBSub_pointwise_top_eval b hb c hp l hl).1
  unfold kerrBSubW1Coeff killingChartOfPlanar
  rw [h0 0, h0 1, h0 2]; ring

/-- **`+1` Sobolev Smoothing of `kerrBSubW1CLM`**:
Because `kerrBSubW1Pointwise` has identically vanishing 2nd-order symbol, `kerrBSubW1CLM b hb r`
is a 1st-order operator factoring through `sym2KillingIncl (r + 1) r`! -/
theorem factorsThroughSym2KillingIncl_kerrBSubW1CLM (b : ℝ) (hb : |b| < 1) (r : ℕ) :
    FactorsThroughSym2KillingIncl r (kerrBSubW1CLM b hb r) := by
  unfold kerrBSubW1CLM
  refine FactorsThroughSym2KillingIncl.of_slots fun a₂ d₂ => ?_
  have hz := extendChartDiffOpCLM_zero 2 6 r dirs2 dirs2_length_le
  have hsub := factorsThroughSphereIncl_extendChartDiffOpCLM_dirs2_sub r
    (kerrBSubW1Coeff b hb a₂ d₂) (fun _ _ _ => 0)
    (fun c l => ((contDiffOn_kerrSlotCoeffs b hb).2.1 a₂ d₂ c l).2)
    (fun _ _ => contDiffOn_const)
    (fun c p hp => kerrBSubW1Coeff_top_eq_zero b hb a₂ d₂ c 3 (Or.inl rfl) hp)
    (fun c p hp => kerrBSubW1Coeff_top_eq_zero b hb a₂ d₂ c 4 (Or.inr (Or.inl rfl)) hp)
    (fun c p hp => kerrBSubW1Coeff_top_eq_zero b hb a₂ d₂ c 5 (Or.inr (Or.inr rfl)) hp)
  rw [hz, sub_zero] at hsub
  exact hsub

end TruthMines.SubextremalKerrHorizonGluing
end
