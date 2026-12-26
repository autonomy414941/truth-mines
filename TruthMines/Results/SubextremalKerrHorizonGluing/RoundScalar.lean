module

public import TruthMines.Results.SubextremalKerrHorizonGluing.RoundPrincipal

@[expose] public section

noncomputable section

open Filter Finset Function Matrix MeasureTheory Real Set Topology
open scoped BoundedContinuousFunction ContDiff RealInnerProductSpace Topology

namespace TruthMines.SubextremalKerrHorizonGluing

open TruthMines.BlackHoleUniqueness

set_option linter.unusedSimpArgs false
set_option backward.isDefEq.respectTransparency false

/-! ### Scalar harmonic functions on the two-chart sphere -/

lemma convex_openBox2 : Convex ℝ openBox2 :=
  (convex_Ioo (-2 : ℝ) 2).prod (convex_Ioo (-2 : ℝ) 2)

lemma zero_mem_openBox2 : ((0 : ℝ), (0 : ℝ)) ∈ openBox2 :=
  ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩

lemma eq_at_origin_on_openBox2_of_pderiv_zero {f : Pt2 → ℝ}
    (hf : ∀ p ∈ openBox2, DifferentiableAt ℝ f p)
    (hX : ∀ p ∈ openBox2, pderivX f p = 0)
    (hY : ∀ p ∈ openBox2, pderivY f p = 0) :
    ∀ p ∈ openBox2, f p = f (0, 0) := by
  have hdiffOn : DifferentiableOn ℝ f openBox2 :=
    fun q hq => (hf q hq).differentiableWithinAt
  have hfd0 : ∀ q ∈ openBox2, fderivWithin ℝ f openBox2 q = 0 := by
    intro q hq
    rw [fderivWithin_of_isOpen isOpen_openBox2 hq]
    refine ContinuousLinearMap.ext fun v => ?_
    rw [fderiv_pt2_apply, hX q hq, hY q hq]
    simp
  intro p hp
  exact convex_openBox2.is_const_of_fderivWithin_eq_zero hdiffOn hfd0 hp zero_mem_openBox2

lemma sum_killVec_mul_killChart (g : Pt2 → ℝ) (b : Bool) (p : Pt2) :
    (∑ j : Fin 3, killVecX b j p * killChart b j g p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivX g p) ∧
    (∑ j : Fin 3, killVecY b j p * killChart b j g p =
      ((1 + normSq2 p) ^ 2 / 4) * pderivY g p) := by
  cases b <;>
    (simp only [Fin.sum_univ_three]
     dsimp [killChart, killVecX, killVecY, poleSign, normSq2]
     constructor <;> ring)

lemma sphereLapH_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (sphereLapH r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (sphereLapH s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma oneSubSphereLapCLM_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (oneSubSphereLapCLM r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (oneSubSphereLapCLM s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma evalChartH_sphereIncl {s r : ℕ} (hr : 2 ≤ r) (hrs : r ≤ s)
    (u : SphereH s) (b : Bool) (p : Pt2) :
    evalChartH r hr (sphereIncl s r hrs u) b p = evalChartH s (hr.trans hrs) u b p := by
  have hs : ([] : List Bool).length + 2 ≤ s := by simp; omega
  by_cases hp : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2
  · rw [evalChartH_eq_box r hr _ b hp, evalChartH_eq_box s (hr.trans hrs) u b hp]
    refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (evalIterPDerivCLM r [] hr b p hp).comp (sphereIncl s r hrs))
      (L₂ := evalIterPDerivCLM s [] hs b p hp) fun f => ?_)) u
    simp
  · have hp_gt4 : 4 < normSq2 p := by
      by_contra hle
      exact hp (mem_box2_of_normSq2_le_four (not_lt.mp hle))
    have hne : normSq2 p ≠ 0 := ne_of_gt (by linarith)
    have htr_mem : stereoTransition2 p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := by
      apply mem_box2_of_normSq2_le_four
      rw [normSq2_stereoTransition2 hne, div_le_iff₀ (by linarith : 0 < normSq2 p)]
      linarith
    unfold evalChartH
    simp only [hp, ↓reduceDIte]
    refine congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
      (L₁ := (evalIterPDerivCLM r [] hr (!b) (stereoTransition2 p) htr_mem).comp (sphereIncl s r hrs))
      (L₂ := evalIterPDerivCLM s [] hs (!b) (stereoTransition2 p) htr_mem) fun f => ?_)) u
    simp

lemma inner_sphereLapH_zero_self (u : SphereH 2) :
    inner ℝ (sphereLapH 0 u) (sphereIncl 2 0 (by omega) u) =
      -∑ j : Fin 3, ‖killLH j 0 (sphereIncl 2 1 (by omega) u)‖ ^ 2 := by
  let Φ₁ : SphereH 2 → ℝ := fun w => inner ℝ (sphereLapH 0 w) (sphereIncl 2 0 (by omega) w)
  let Φ₂ : SphereH 2 → ℝ := fun w =>
    -∑ j : Fin 3, ‖killLH j 0 (sphereIncl 2 1 (by omega) w)‖ ^ 2
  refine congrFun (eq_of_smoothToSphereH_eq
    ((sphereLapH 0).continuous.inner (sphereIncl 2 0 _).continuous)
    ((continuous_finsetSum _ fun j _ =>
      (continuous_norm.comp ((killLH j 0).comp (sphereIncl 2 1 _)).continuous).pow 2).neg)
    fun f => ?_) u
  dsimp [Φ₁, Φ₂]
  simp only [sphereLapH_smooth, sphereIncl_smooth, killLH_smooth, inner_smoothToSphereH,
    norm_sq_smoothToSphereH, sphereSobolevInner, sphereLap_apply]
  trans ∑ j : Fin 3, sphereIntegral (killL j (killL j f) * f)
  · change sphereIntegralLM ((∑ j : Fin 3, killL j (killL j f)) * f) = _
    have hmul : (∑ j : Fin 3, killL j (killL j f)) * f =
        ∑ j : Fin 3, (killL j (killL j f) * f) := Finset.sum_mul _ _ _
    rw [hmul, map_sum]; rfl
  · rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => sphereIntegral_killL_mul j (killL j f) f


theorem harmonic_constant (s : ℕ) (u : SphereH (s + 2)) (hlap_s : sphereLapH s u = 0) :
    ∃ c : ℝ, u = c • smoothToSphereH (s + 2) 1 := by
  let v2 : SphereH 2 := sphereIncl (s + 2) 2 (by omega) u
  have hlap_2 : sphereLapH 0 v2 = 0 := by
    have hc := congrFun (congrArg DFunLike.coe (sphereLapH_comp_incl s 0 (Nat.zero_le s))) u
    dsimp [v2] at hc ⊢
    rw [hc, hlap_s, map_zero]
  let v4 : SphereH 4 := (oneSubSphereLapEquiv 2).symm v2
  have hv4_incl : sphereIncl 4 2 (by omega) v4 = v2 := by
    apply (oneSubSphereLapEquiv 0).injective
    simp only [oneSubSphereLapEquiv_apply]
    have hc := congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl 2 0 (by omega))) v4
    dsimp at hc
    rw [hc, ← oneSubSphereLapEquiv_apply 2 v4, (oneSubSphereLapEquiv 2).apply_symm_apply]
    simp [oneSubSphereLapCLM, hlap_2]
  let v3 : SphereH 3 := sphereIncl 4 3 (by omega) v4
  have hv3_to_2 : sphereIncl 3 2 (by omega) v3 = v2 := by
    dsimp [v3]
    rw [← ContinuousLinearMap.comp_apply, sphereIncl_comp, hv4_incl]
  have hv3_to_1 : sphereIncl 3 1 (by omega) v3 = sphereIncl 2 1 (by omega) v2 := by
    rw [← hv3_to_2, ← ContinuousLinearMap.comp_apply (sphereIncl 2 1 _) (sphereIncl 3 2 _),
        sphereIncl_comp]
  have hkill_zero : ∀ j : Fin 3, killLH j 2 v3 = 0 := by
    have hen := inner_sphereLapH_zero_self v2
    rw [hlap_2, inner_zero_left] at hen
    have hsum0 : ∑ j : Fin 3, ‖killLH j 0 (sphereIncl 2 1 (by omega) v2)‖ ^ 2 = 0 := by
      linarith
    intro j
    have hj_sq : ‖killLH j 0 (sphereIncl 2 1 (by omega) v2)‖ ^ 2 = 0 :=
      le_antisymm
        (by
          rw [← hsum0]
          exact Finset.single_le_sum
            (f := fun i : Fin 3 => ‖killLH i 0 (sphereIncl 2 1 (by omega) v2)‖ ^ 2)
            (fun i _ => sq_nonneg _) (Finset.mem_univ j))
        (sq_nonneg _)
    have hj0 : killLH j 0 (sphereIncl 2 1 (by omega) v2) = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hj_sq)
    apply sphereIncl_injective 2 0 (by omega)
    rw [map_zero]
    have hcomm := congrFun (congrArg DFunLike.coe (killLH_comp_sphereIncl j 2 0 (by omega))) v3
    dsimp at hcomm
    rw [← hcomm, hv3_to_1, hj0]
  let F : Bool → Pt2 → ℝ := evalChartH 3 (by omega) v3
  have hF_cd : ∀ b : Bool, ContDiffOn ℝ (1 : WithTop ℕ∞) (F b) openBox2 :=
    fun b => contDiffOn_evalChartH_openBox2 (k := 1) (s := 3) (by omega) v3 b
  have hF_diff : ∀ (b : Bool), ∀ p ∈ openBox2, DifferentiableAt ℝ (F b) p := fun b p hp =>
    ((hF_cd b).contDiffAt (isOpen_openBox2.mem_nhds hp)).differentiableAt one_ne_zero
  have hF_const : ∀ (b : Bool), ∀ p ∈ openBox2, F b p = F b (0, 0) := by
    intro b
    refine eq_at_origin_on_openBox2_of_pderiv_zero (hF_diff b) (fun p hp => ?_) (fun p hp => ?_)
    · have hk : ∀ j : Fin 3, killChart b j (F b) p = 0 := fun j => by
        rw [← evalChartH_killLH_eq_killChart (by omega : 2 ≤ 2) j v3 b hp, hkill_zero j]
        have h0 : (0 : SphereH 2) = smoothToSphereH 2 0 := (smoothToSphereH_zero 2).symm
        rw [h0, evalChartH_smooth]; rfl
      have hsum := (sum_killVec_mul_killChart (F b) b p).1
      simp only [hk, mul_zero, Finset.sum_const_zero] at hsum
      have hpos : 0 < (1 + normSq2 p) ^ 2 / 4 := by
        have h1 := one_add_normSq2_pos p; positivity
      nlinarith
    · have hk : ∀ j : Fin 3, killChart b j (F b) p = 0 := fun j => by
        rw [← evalChartH_killLH_eq_killChart (by omega : 2 ≤ 2) j v3 b hp, hkill_zero j]
        have h0 : (0 : SphereH 2) = smoothToSphereH 2 0 := (smoothToSphereH_zero 2).symm
        rw [h0, evalChartH_smooth]; rfl
      have hsum := (sum_killVec_mul_killChart (F b) b p).2
      simp only [hk, mul_zero, Finset.sum_const_zero] at hsum
      have hpos : 0 < (1 + normSq2 p) ^ 2 / 4 := by
        have h1 := one_add_normSq2_pos p; positivity
      nlinarith
  let c : ℝ := F true (0, 0)
  have hfalse_c : F false (0, 0) = c := by
    have hp10_box : ((1 : ℝ), (0 : ℝ)) ∈ openBox2 :=
      ⟨⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
    have htr10 : stereoTransition2 (1, 0) = (1, 0) := by
      ext <;> simp [stereoTransition2, normSq2]
    have hnorm10 : normSq2 (1, 0) = 1 := by simp [normSq2]
    have htr := evalChartH_transition 3 (by omega) v3 (p := (1, 0))
      (by rw [hnorm10]; norm_num) (by rw [hnorm10]; norm_num)
    rw [htr10] at htr
    calc F false (0, 0) = F false (1, 0) := (hF_const false (1, 0) hp10_box).symm
      _ = F true (1, 0) := htr
      _ = c := hF_const true (1, 0) hp10_box
  have hv3_eq : v3 = c • smoothToSphereH 3 1 := by
    apply sub_eq_zero.mp
    refine eq_zero_of_evalChartH_eq_zero (by omega : 2 ≤ 3) fun b p hp2 => ?_
    have hp_open : p ∈ openBox2 := stereoDisk2_four_subset_openBox2 (by change normSq2 p < 4; linarith)
    have hp_box : p ∈ Icc (-2 : ℝ) 2 ×ˢ Icc (-2 : ℝ) 2 := openBox2_subset_box2 hp_open
    rw [evalChartH_eq_box 3 (by omega) _ b hp_box, map_sub, map_smul,
        ← evalChartH_eq_box 3 (by omega) v3 b hp_box,
        ← evalChartH_eq_box 3 (by omega) (smoothToSphereH 3 1) b hp_box,
        evalChartH_smooth]
    change F b p - c * 1 = 0
    rw [mul_one, hF_const b p hp_open]
    cases b
    · rw [hfalse_c, sub_self]
    · exact sub_self c
  have hv2_eq : v2 = c • smoothToSphereH 2 1 := by
    rw [← hv3_to_2, hv3_eq, map_smul, sphereIncl_smooth]
  refine ⟨c, sphereIncl_injective (s + 2) 2 (by omega) ?_⟩
  rw [map_smul, sphereIncl_smooth]
  exact hv2_eq

end TruthMines.SubextremalKerrHorizonGluing
