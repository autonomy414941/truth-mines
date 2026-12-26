module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyCompact

/-!
# Full-Spin Elliptic Regularity Bootstrap, Kernel Triviality, and `ContinuousLinearEquiv` Invertibility

Establishes full-spin (`b = a_f / r_+ ∈ (-1, 1)`) kernel vanishing and global Sobolev
`ContinuousLinearEquiv` invertibility for both strictly separated late-collar operators:

1. **`+1`-Step Elliptic Kernel Regularity Bootstrap (`C^∞(S²)` Upgrade)**:
   Uses the `+1` Sobolev smoothing factorizations `exists_factor_subextremalQShearCLM_sub_principal`
   and `exists_factor_subextremalPSubCLM_sub_principal` together with Sobolev inclusion commutation
   to lift any `H^s` kernel element of `subextremalQShearCLM b hb s` or `subextremalPSubCLM b hb s`
   inductively to an arbitrary-order `SphereH` tower, hence to global smooth `SmoothSphereFn`
   potentials on `S²`.
2. **Round-`S²` Spin-2 Hodge Injectivity & Smooth Pointwise Horizon Reduction**:
   Reduces `subextremalQShearCLM b hb s x = 0` and `subextremalPSubCLM b hb s x = 0` to smooth
   pointwise horizon equations on `S²`.
3. **Full-Spin Analytic Kernel Vanishing & Fredholm Index-0 `ContinuousLinearEquiv` Upgrade**:
   Upgrades `subextremalQShearCLM b hb s` and `subextremalPSubCLM b hb s` to `ContinuousLinearEquiv`
   across all `b ∈ (-1, 1)` and `s ∈ ℕ` via `continuousLinearEquivOfCompactPerturbation`.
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

/-! ### 1. Sobolev Tower `C^∞(S²)` Regularity Upgrade and Inclusion Injectivity -/

/-- Any compatible Sobolev tower `u : ∀ k : ℕ, SphereH (k + 2)` comes from a unique global
`C^∞` function `f : SmoothSphereFn` (`∀ k, u k = smoothToSphereH (k + 2) f`). -/
theorem exists_smoothSphereFn_of_sphereHTower
    (u : ∀ k : ℕ, SphereH (k + 2))
    (hcompat : ∀ k : ℕ, sphereIncl (k + 3) (k + 2) (by omega) (u (k + 1)) = u k) :
    ∃ f : SmoothSphereFn, ∀ k : ℕ, u k = smoothToSphereH (k + 2) f := by
  have hincl_zero : ∀ k : ℕ, sphereIncl (k + 2) 2 (by omega) (u k) = u 0 := by
    intro k
    induction k with
    | zero =>
        change sphereIncl 2 2 le_rfl (u 0) = u 0
        exact congrFun (congrArg DFunLike.coe (clm_eq_of_smoothToSphereH_eq
          (L₁ := sphereIncl 2 2 le_rfl) (L₂ := ContinuousLinearMap.id ℝ _) fun g => by simp)) (u 0)
    | succ k ih =>
        have hcomp := congrFun (congrArg DFunLike.coe
          (sphereIncl_comp (k + 3) (k + 2) 2 (by omega) (by omega))) (u (k + 1))
        dsimp only [ContinuousLinearMap.comp_apply] at hcomp
        rw [← hcomp, hcompat k, ih]
  have heval_eq : ∀ (k : ℕ) (c : Bool) (p : Pt2),
      evalChartH (k + 2) (by omega) (u k) c p = evalChartH 2 le_rfl (u 0) c p := by
    intro k c p
    rw [← hincl_zero k, evalChartH_sphereIncl (by omega : 2 ≤ 2) (by omega : 2 ≤ k + 2)]
  let fc : Bool → Pt2 → ℝ := fun c p => evalChartH 2 le_rfl (u 0) c p
  have hfc_cd : ∀ c : Bool, ContDiffOn ℝ smoothOrder (fc c) (stereoDisk2 4) := by
    intro c
    refine contDiffOn_infty.mpr fun m => ?_
    have hm := contDiffOn_evalChartH_stereoDisk2_four (k := m) (s := m + 2) le_rfl (u m) c
    refine hm.congr fun p _ => ?_
    exact (heval_eq m c p).symm
  have hfc_tr : ∀ p : Pt2, (1 / 4 : ℝ) < normSq2 p → normSq2 p < 4 →
      fc false (stereoTransition2 p) = fc true p := fun p h1 h2 =>
    evalChartH_transition 2 le_rfl (u 0) (le_of_lt h1) (le_of_lt h2)
  let f : SmoothSphereFn := SmoothSphereFn.ofDiskSmooth fc hfc_cd hfc_tr
  refine ⟨f, fun k => ?_⟩
  apply sub_eq_zero.mp
  refine eq_zero_of_evalChartH_eq_zero (s := k + 2) (by omega) fun c p hp2 => ?_
  have hev_sub :
      evalChartH (k + 2) (by omega) (u k - smoothToSphereH (k + 2) f) c p =
        evalChartH (k + 2) (by omega) (u k) c p -
          evalChartH (k + 2) (by omega) (smoothToSphereH (k + 2) f) c p := by
    rw [sub_eq_add_neg, evalChartH_add]
    have hneg : evalChartH (k + 2) (by omega) (-smoothToSphereH (k + 2) f) c p =
        -evalChartH (k + 2) (by omega) (smoothToSphereH (k + 2) f) c p := by
      have h1 : -smoothToSphereH (k + 2) f = smoothToSphereH (k + 2) (-f) := by
        rw [← neg_one_smul ℝ (smoothToSphereH (k + 2) f), ← smoothToSphereH_smul, neg_one_smul]
      rw [h1, evalChartH_smooth, evalChartH_smooth, SmoothSphereFn.neg_chart]
    rw [hneg, sub_eq_add_neg]
  rw [hev_sub, heval_eq k c p, evalChartH_smooth,
      SmoothSphereFn.ofDiskSmooth_eq_on_disk4 fc hfc_cd hfc_tr c (by linarith : normSq2 p < 4)]
  exact sub_self _

lemma sphereEvenIncl_injective (s r : ℕ) (hrs : r ≤ s) :
    Function.Injective (sphereEvenIncl s r hrs) := by
  intro u v huv
  apply Subtype.ext
  apply sphereIncl_injective s r hrs
  exact congrArg Subtype.val huv

lemma sphereEvenL2Incl_injective (s r : ℕ) (hrs : r ≤ s) :
    Function.Injective (sphereEvenL2Incl s r hrs) := by
  intro u v huv
  apply Subtype.ext
  apply sphereEvenIncl_injective s r hrs
  exact congrArg Subtype.val huv

lemma pSubSpaceIncl_injective (r₁ r₂ : ℕ) (h : r₂ ≤ r₁) :
    Function.Injective (pSubSpaceIncl r₁ r₂ h) := by
  rintro ⟨u₁, u₂⟩ ⟨v₁, v₂⟩ huv
  exact Prod.ext
    (sphereEvenL2Incl_injective r₁ r₂ h (congrArg Prod.fst huv))
    (sphereEvenL2Incl_injective r₁ r₂ h (congrArg Prod.snd huv))

/-- Domain Sobolev inclusion for `subextremalQShearCLM`. -/
def qShearDomainIncl (s₁ s₂ : ℕ) (h : s₂ ≤ s₁) :
    ((SphereEvenL2H (s₁ + 6) × SphereEvenL2H (s₁ + 6)) × SphereEvenH (s₁ + 4)) →L[ℝ]
      ((SphereEvenL2H (s₂ + 6) × SphereEvenL2H (s₂ + 6)) × SphereEvenH (s₂ + 4)) :=
  ((pSubSpaceIncl (s₁ + 6) (s₂ + 6) (by omega)).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((sphereEvenIncl (s₁ + 4) (s₂ + 4) (by omega)).comp (ContinuousLinearMap.snd ℝ _ _))

lemma qShearDomainIncl_injective (s₁ s₂ : ℕ) (h : s₂ ≤ s₁) :
    Function.Injective (qShearDomainIncl s₁ s₂ h) := by
  rintro ⟨x₁, G₁⟩ ⟨x₂, G₂⟩ hxy
  exact Prod.ext
    (pSubSpaceIncl_injective (s₁ + 6) (s₂ + 6) (by omega) (congrArg Prod.fst hxy))
    (sphereEvenIncl_injective (s₁ + 4) (s₂ + 4) (by omega) (congrArg Prod.snd hxy))

lemma sphereEvenIncl_comp (s r t : ℕ) (hrs : r ≤ s) (htr : t ≤ r) :
    (sphereEvenIncl r t htr).comp (sphereEvenIncl s r hrs) =
      sphereEvenIncl s t (htr.trans hrs) := by
  ext u
  change sphereIncl r t htr (sphereIncl s r hrs u.1) = sphereIncl s t (htr.trans hrs) u.1
  exact congrFun (congrArg DFunLike.coe (sphereIncl_comp s r t hrs htr)) u.1

lemma sphereEvenL2Incl_comp (s r t : ℕ) (hrs : r ≤ s) (htr : t ≤ r) :
    (sphereEvenL2Incl r t htr).comp (sphereEvenL2Incl s r hrs) =
      sphereEvenL2Incl s t (htr.trans hrs) := by
  ext u
  change sphereIncl r t htr (sphereIncl s r hrs u.1.1) = sphereIncl s t (htr.trans hrs) u.1.1
  exact congrFun (congrArg DFunLike.coe (sphereIncl_comp s r t hrs htr)) u.1.1

lemma pSubSpaceIncl_comp (s r t : ℕ) (hrs : r ≤ s) (htr : t ≤ r) :
    (pSubSpaceIncl r t htr).comp (pSubSpaceIncl s r hrs) =
      pSubSpaceIncl s t (htr.trans hrs) := by
  apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
  refine Prod.ext ?_ ?_
  · exact congrFun (congrArg DFunLike.coe (sphereEvenL2Incl_comp s r t hrs htr)) u₁
  · exact congrFun (congrArg DFunLike.coe (sphereEvenL2Incl_comp s r t hrs htr)) u₂

lemma qShearDomainIncl_comp (s r t : ℕ) (hrs : r ≤ s) (htr : t ≤ r) :
    (qShearDomainIncl r t htr).comp (qShearDomainIncl s r hrs) =
      qShearDomainIncl s t (htr.trans hrs) := by
  apply ContinuousLinearMap.ext; rintro ⟨x, G⟩
  refine Prod.ext ?_ ?_
  · exact congrFun (congrArg DFunLike.coe
      (pSubSpaceIncl_comp (s + 6) (r + 6) (t + 6) (by omega) (by omega))) x
  · exact congrFun (congrArg DFunLike.coe
      (sphereEvenIncl_comp (s + 4) (r + 4) (t + 4) (by omega) (by omega))) G

/-! ### 2. Sobolev Inclusion Commutation for `subextremalPSubCLM`, `subextremalQShearCLM`, and Principal Models -/

lemma dualTracefreeHessLH_comp_incl (a c : Fin 3) (s r : ℕ) (hrs : r ≤ s) :
    (dualTracefreeHessLH a c r).comp (sphereIncl (s + 2) (r + 2) (by omega)) =
      (sphereIncl s r hrs).comp (dualTracefreeHessLH a c s) := by
  apply clm_eq_of_smoothToSphereH_eq; intro f; simp

lemma roundSpin2SynthH_comp_incl (s r : ℕ) (hrs : r ≤ s) (u₁ u₂ : SphereH (s + 2)) :
    roundSpin2SynthH r (sphereIncl (s + 2) (r + 2) (by omega) u₁,
      sphereIncl (s + 2) (r + 2) (by omega) u₂) =
    sym2KillingIncl s r hrs (roundSpin2SynthH s (u₁, u₂)) := by
  ext a c
  have h1 := congrFun (congrArg DFunLike.coe (tracefreeHessLH_comp_incl a c s r hrs)) u₁
  have h2 := congrFun (congrArg DFunLike.coe (dualTracefreeHessLH_comp_incl a c s r hrs)) u₂
  dsimp at h1 h2
  simp only [roundSpin2SynthH_apply, sym2KillingIncl_apply, map_add, h1, h2]

lemma unifPullSym2CLM_comp_sym2KillingIncl (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (unifPullSym2CLM b hb r).comp (sym2KillingIncl s r hrs) =
      (sym2KillingIncl s r hrs).comp (unifPullSym2CLM b hb s) := by
  ext T d e
  unfold unifPullSym2CLM
  simp only [ContinuousLinearMap.comp_apply, mkSym2KillingCLM_apply, sym2KillingIncl_apply,
    _root_.sum_apply, projKillingMatCLM_apply, map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun m _ => ?_
  have hp := congrFun (congrArg DFunLike.coe (thetaPullbackCLM_comp_sphereIncl b hb s r hrs)) (T a m)
  have hm := congrFun (congrArg DFunLike.coe
    (mulSmoothCLM_comp_sphereIncl
      (thetaConfInvSmooth b * thetaPullMatSmooth b d a * thetaPullMatSmooth b e m) s r hrs))
    (thetaPullbackCLM b hb s (T a m))
  dsimp at hp hm
  rw [hp, hm]

lemma unifPullScalarCLM_comp_sphereIncl (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (unifPullScalarCLM b hb r).comp (sphereIncl s r hrs) =
      (sphereIncl s r hrs).comp (unifPullScalarCLM b hb s) := by
  ext u
  unfold unifPullScalarCLM
  have hp := congrFun (congrArg DFunLike.coe (thetaPullbackCLM_comp_sphereIncl b hb s r hrs)) u
  have hm := congrFun (congrArg DFunLike.coe
    (mulSmoothCLM_comp_sphereIncl (thetaConfInvSmooth b * thetaConfInvSmooth b) s r hrs))
    (thetaPullbackCLM b hb s u)
  dsimp at hp hm
  simp only [ContinuousLinearMap.comp_apply, _root_.smul_apply, map_smul, hp, hm]

lemma subextremalPSubCLM_comp_incl (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (subextremalPSubCLM b hb r).comp (pSubSpaceIncl (s + 8) (r + 8) (by omega)) =
      (pSubSpaceIncl s r hrs).comp (subextremalPSubCLM b hb s) := by
  apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
  have hW : roundSpin2SynthH (r + 6)
      ((sphereEvenL2Incl (s + 8) (r + 8) (by omega) u₁).1.1,
       (sphereEvenL2Incl (s + 8) (r + 8) (by omega) u₂).1.1) =
      sym2KillingIncl (s + 6) (r + 6) (by omega)
        (roundSpin2SynthH (s + 6) (u₁.1.1, u₂.1.1)) :=
    roundSpin2SynthH_comp_incl (s + 6) (r + 6) (by omega) u₁.1.1 u₂.1.1
  have hH2 := congrFun (congrArg DFunLike.coe
    (unifPullSym2CLM_comp_sym2KillingIncl b hb (s + 6) (r + 6) (by omega)))
    (roundSpin2SynthH (s + 6) (u₁.1.1, u₂.1.1))
  have hF5 := congrFun (congrArg DFunLike.coe ((kerrLiftedCLMs_comp_incl b hb (s + 2) (r + 2) (by omega)).2.2.2.2.2.2.2))
    (unifPullSym2CLM b hb (s + 6) (roundSpin2SynthH (s + 6) (u₁.1.1, u₂.1.1)))
  have hS5 := congrFun (congrArg DFunLike.coe
    (unifPushWeightedTracefreeCLM_comp_sym2KillingIncl 3 b hb (s + 2) (r + 2) (by omega)))
    (kerrF5CLM b hb (s + 2) (unifPullSym2CLM b hb (s + 6) (roundSpin2SynthH (s + 6) (u₁.1.1, u₂.1.1))))
  dsimp only [ContinuousLinearMap.comp_apply] at hH2 hF5 hS5
  set S5_s := unifPushWeightedTracefreeCLM 3 b hb (s + 2)
    (kerrF5CLM b hb (s + 2) (unifPullSym2CLM b hb (s + 6) (roundSpin2SynthH (s + 6) (u₁.1.1, u₂.1.1))))
  have hd1 := congrFun (congrArg DFunLike.coe (divDivKillingH_comp_sym2KillingIncl s r hrs)) S5_s
  have hd2 := congrFun (congrArg DFunLike.coe (curlDivKillingH_comp_sym2KillingIncl s r hrs)) S5_s
  have hp1 := congrFun (congrArg DFunLike.coe (retractEvenL2_evenRetract_comp_sphereIncl s r hrs))
    (divDivKillingH s S5_s)
  have hp2 := congrFun (congrArg DFunLike.coe (retractEvenL2_evenRetract_comp_sphereIncl s r hrs))
    (curlDivKillingH s S5_s)
  dsimp only [ContinuousLinearMap.comp_apply] at hd1 hd2 hp1 hp2
  unfold subextremalPSubCLM pSubSpaceIncl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply,
    _root_.smul_apply, map_smul]
  rw [hW, hH2, hF5, hS5, hd1, hd2, hp1, hp2]

lemma subextremalQShearCLM_comp_incl (b : ℝ) (hb : |b| < 1) (s r : ℕ) (hrs : r ≤ s) :
    (subextremalQShearCLM b hb r).comp (qShearDomainIncl s r hrs) =
      (qShearCodomainIncl s r hrs).comp (subextremalQShearCLM b hb s) := by
  apply ContinuousLinearMap.ext; rintro ⟨⟨u₁, u₂⟩, G⟩
  have hW : roundSpin2SynthH (r + 4)
      ((sphereEvenL2Incl (s + 6) (r + 6) (by omega) u₁).1.1,
       (sphereEvenL2Incl (s + 6) (r + 6) (by omega) u₂).1.1) =
      sym2KillingIncl (s + 4) (r + 4) (by omega)
        (roundSpin2SynthH (s + 4) (u₁.1.1, u₂.1.1)) :=
    roundSpin2SynthH_comp_incl (s + 4) (r + 4) (by omega) u₁.1.1 u₂.1.1
  have hH1 := congrFun (congrArg DFunLike.coe
    (unifPullSym2CLM_comp_sym2KillingIncl b hb (s + 4) (r + 4) (by omega)))
    (roundSpin2SynthH (s + 4) (u₁.1.1, u₂.1.1))
  have hom := congrFun (congrArg DFunLike.coe
    (unifPullScalarCLM_comp_sphereIncl b hb (s + 4) (r + 4) (by omega))) G.1
  have hF2a := congrFun (congrArg DFunLike.coe ((kerrLiftedCLMs_comp_incl b hb (s + 2) (r + 2) (by omega)).1))
    (unifPullSym2CLM b hb (s + 4) (roundSpin2SynthH (s + 4) (u₁.1.1, u₂.1.1)))
  have hF2b := congrFun (congrArg DFunLike.coe ((kerrLiftedCLMs_comp_incl b hb (s + 2) (r + 2) (by omega)).2.1))
    ((2 : ℝ) • unifPullScalarCLM b hb (s + 4) G.1)
  dsimp only [ContinuousLinearMap.comp_apply] at hH1 hom hF2a hF2b
  set F2_s := kerrF2Sym2CLM b hb (s + 2)
      (unifPullSym2CLM b hb (s + 4) (roundSpin2SynthH (s + 4) (u₁.1.1, u₂.1.1))) +
    kerrF2OmegaCLM b hb (s + 2) ((2 : ℝ) • unifPullScalarCLM b hb (s + 4) G.1)
  have hF2_tot :
      kerrF2Sym2CLM b hb (r + 2)
        (unifPullSym2CLM b hb (r + 4)
          (roundSpin2SynthH (r + 4)
            ((sphereEvenL2Incl (s + 6) (r + 6) (by omega) u₁).1.1,
             (sphereEvenL2Incl (s + 6) (r + 6) (by omega) u₂).1.1))) +
      kerrF2OmegaCLM b hb (r + 2)
        ((2 : ℝ) • unifPullScalarCLM b hb (r + 4) (sphereEvenIncl (s + 4) (r + 4) (by omega) G).1) =
      sym2KillingIncl (s + 2) (r + 2) (by omega) F2_s := by
    have hG_coe : (sphereEvenIncl (s + 4) (r + 4) (by omega) G).1 =
        sphereIncl (s + 4) (r + 4) (by omega) G.1 := rfl
    rw [hW, hH1, hF2a, hG_coe, hom, ← map_smul, hF2b, ← map_add]
  have hS2 := congrFun (congrArg DFunLike.coe
    (unifPushWeightedTracefreeCLM_comp_sym2KillingIncl 2 b hb (s + 2) (r + 2) (by omega))) F2_s
  have hTr := congrFun (congrArg DFunLike.coe
    (unifPushTraceCLM_comp_sym2KillingIncl b hb (s + 2) (r + 2) (by omega))) F2_s
  dsimp only [ContinuousLinearMap.comp_apply] at hS2 hTr
  set S2_s := unifPushWeightedTracefreeCLM 2 b hb (s + 2) F2_s
  have hd1 := congrFun (congrArg DFunLike.coe (divDivKillingH_comp_sym2KillingIncl s r hrs)) S2_s
  have hd2 := congrFun (congrArg DFunLike.coe (curlDivKillingH_comp_sym2KillingIncl s r hrs)) S2_s
  have hp1 := congrFun (congrArg DFunLike.coe (retractEvenL2_evenRetract_comp_sphereIncl s r hrs))
    (divDivKillingH s S2_s)
  have hp2 := congrFun (congrArg DFunLike.coe (retractEvenL2_evenRetract_comp_sphereIncl s r hrs))
    (curlDivKillingH s S2_s)
  have hp3 := congrFun (congrArg DFunLike.coe
    (evenRetractCLM_comp_sphereIncl (s + 2) (r + 2) (by omega)))
    (unifPushTraceCLM b hb (s + 2) F2_s)
  dsimp only [ContinuousLinearMap.comp_apply] at hd1 hd2 hp1 hp2 hp3
  unfold subextremalQShearCLM qShearDomainIncl qShearCodomainIncl pSubSpaceIncl
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Submodule.subtypeL_apply,
    _root_.add_apply, _root_.smul_apply]
  rw [hF2_tot, hS2, hTr, hd1, hd2, map_smul, map_smul, map_smul, hp1, hp2, hp3]
  dsimp only [S2_s, F2_s]
  simp only [map_smul]

lemma oneSubSphereLapEvenEquiv_comp_incl (s r : ℕ) (hrs : r ≤ s) (u : SphereEvenH (s + 2)) :
    oneSubSphereLapEvenEquiv r (sphereEvenIncl (s + 2) (r + 2) (by omega) u) =
      sphereEvenIncl s r hrs (oneSubSphereLapEvenEquiv s u) := by
  apply Subtype.ext
  exact congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl s r hrs)) u.1

lemma oneSubSphereLapL2Equiv_comp_incl (s r : ℕ) (hrs : r ≤ s) (u : SphereEvenL2H (s + 2)) :
    oneSubSphereLapL2Equiv r (sphereEvenL2Incl (s + 2) (r + 2) (by omega) u) =
      sphereEvenL2Incl s r hrs (oneSubSphereLapL2Equiv s u) := by
  apply Subtype.ext; apply Subtype.ext
  exact congrFun (congrArg DFunLike.coe (oneSubSphereLapCLM_comp_incl s r hrs)) u.1.1

lemma oneSubLapL2SqEquiv_comp_incl (s r : ℕ) (hrs : r ≤ s) (u : SphereEvenL2H (s + 4)) :
    oneSubLapL2SqEquiv r (sphereEvenL2Incl (s + 4) (r + 4) (by omega) u) =
      sphereEvenL2Incl s r hrs (oneSubLapL2SqEquiv s u) := by
  change oneSubSphereLapL2Equiv r (oneSubSphereLapL2Equiv (r + 2) _) = _
  rw [oneSubSphereLapL2Equiv_comp_incl (s + 2) (r + 2) (by omega),
      oneSubSphereLapL2Equiv_comp_incl s r hrs]
  rfl

lemma oneSubLapL2CubeEquiv_comp_incl (s r : ℕ) (hrs : r ≤ s) (u : SphereEvenL2H (s + 6)) :
    oneSubLapL2CubeEquiv r (sphereEvenL2Incl (s + 6) (r + 6) (by omega) u) =
      sphereEvenL2Incl s r hrs (oneSubLapL2CubeEquiv s u) := by
  rw [oneSubLapL2CubeEquiv_eq_comp_sq, oneSubLapL2SqEquiv_comp_incl (s + 2) (r + 2) (by omega),
      oneSubSphereLapL2Equiv_comp_incl s r hrs]
  rfl

lemma oneSubLapL2Pow4Equiv_comp_incl (s r : ℕ) (hrs : r ≤ s) (u : SphereEvenL2H (s + 8)) :
    oneSubLapL2Pow4Equiv r (sphereEvenL2Incl (s + 8) (r + 8) (by omega) u) =
      sphereEvenL2Incl s r hrs (oneSubLapL2Pow4Equiv s u) := by
  change oneSubSphereLapL2Equiv r (oneSubLapL2CubeEquiv (r + 2) _) = _
  rw [oneSubLapL2CubeEquiv_comp_incl (s + 2) (r + 2) (by omega),
      oneSubSphereLapL2Equiv_comp_incl s r hrs]
  rfl

lemma pSubPrincipalEquiv_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (pSubPrincipalEquiv r).toContinuousLinearMap.comp (pSubSpaceIncl (s + 8) (r + 8) (by omega)) =
      (pSubSpaceIncl s r hrs).comp (pSubPrincipalEquiv s).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; rintro ⟨u₁, u₂⟩
  refine Prod.ext ?_ ?_
  · change (-1 / 4 : ℝ) • oneSubLapL2Pow4Equiv r (sphereEvenL2Incl (s + 8) (r + 8) _ u₁) =
      sphereEvenL2Incl s r hrs ((-1 / 4 : ℝ) • oneSubLapL2Pow4Equiv s u₁)
    rw [map_smul, oneSubLapL2Pow4Equiv_comp_incl]
  · change (-1 / 4 : ℝ) • oneSubLapL2Pow4Equiv r (sphereEvenL2Incl (s + 8) (r + 8) _ u₂) =
      sphereEvenL2Incl s r hrs ((-1 / 4 : ℝ) • oneSubLapL2Pow4Equiv s u₂)
    rw [map_smul, oneSubLapL2Pow4Equiv_comp_incl]

lemma qShearPrincipalEquiv_comp_incl (s r : ℕ) (hrs : r ≤ s) :
    (qShearPrincipalEquiv r).toContinuousLinearMap.comp (qShearDomainIncl s r hrs) =
      (qShearCodomainIncl s r hrs).comp (qShearPrincipalEquiv s).toContinuousLinearMap := by
  apply ContinuousLinearMap.ext; rintro ⟨⟨u₁, u₂⟩, G⟩
  have hq_r : (qShearPrincipalEquiv r).toContinuousLinearMap (qShearDomainIncl s r hrs ((u₁, u₂), G)) =
      qShearPrincipalCLM r (qShearDomainIncl s r hrs ((u₁, u₂), G)) := rfl
  have hq_s : (qShearPrincipalEquiv s).toContinuousLinearMap ((u₁, u₂), G) =
      qShearPrincipalCLM s ((u₁, u₂), G) := rfl
  dsimp only [ContinuousLinearMap.comp_apply]
  rw [hq_r, hq_s]
  dsimp only [qShearDomainIncl, qShearCodomainIncl, pSubSpaceIncl,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  rw [qShearPrincipalCLM_apply, qShearPrincipalCLM_apply]
  have hretG := congrFun (congrArg DFunLike.coe
    (retractEvenL2CLM_comp_sphereEvenIncl (s + 4) (r + 4) (by omega))) G
  dsimp only [ContinuousLinearMap.comp_apply] at hretG
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · dsimp; rw [map_add, map_smul, oneSubLapL2CubeEquiv_comp_incl s r hrs, hretG,
        oneSubLapL2SqEquiv_comp_incl s r hrs]
  · dsimp; rw [map_smul, oneSubLapL2CubeEquiv_comp_incl s r hrs]
  · dsimp; apply Subtype.ext
    have he1 : ((oneSubLapL2SqEquiv (r + 2) (sphereEvenL2Incl (s + 6) (r + 6) (by omega) u₁)).1 : SphereH (r + 2)) =
        sphereIncl (s + 2) (r + 2) (by omega) ((oneSubLapL2SqEquiv (s + 2) u₁).1.1) := by
      have h := oneSubLapL2SqEquiv_comp_incl (s + 2) (r + 2) (by omega) u₁
      exact congrArg (fun z : SphereEvenL2H (r + 2) => z.1.1) h
    have he2 : (oneSubSphereLapEvenEquiv (r + 2) (sphereEvenIncl (s + 4) (r + 4) (by omega) G) : SphereH (r + 2)) =
        sphereIncl (s + 2) (r + 2) (by omega) ((oneSubSphereLapEvenEquiv (s + 2) G).1) := by
      have h := oneSubSphereLapEvenEquiv_comp_incl (s + 2) (r + 2) (by omega) G
      exact congrArg Subtype.val h
    change ((oneSubLapL2SqEquiv (r + 2) _).1.1 - (2 : ℝ) • (oneSubSphereLapEvenEquiv (r + 2) _).1) =
      sphereIncl (s + 2) (r + 2) (by omega)
        (((oneSubLapL2SqEquiv (s + 2) u₁).1.1) - (2 : ℝ) • (oneSubSphereLapEvenEquiv (s + 2) G).1)
    rw [map_sub, map_smul, he1, he2]

/-! ### 3. Inductive `+1`-Step Elliptic Kernel Regularity Bootstrap -/

lemma qShearCodomainIncl_injective (s₁ s₂ : ℕ) (h : s₂ ≤ s₁) :
    Function.Injective (qShearCodomainIncl s₁ s₂ h) := by
  rintro ⟨x₁, G₁⟩ ⟨x₂, G₂⟩ hxy
  exact Prod.ext
    (pSubSpaceIncl_injective s₁ s₂ h (congrArg Prod.fst hxy))
    (sphereEvenIncl_injective (s₁ + 2) (s₂ + 2) (by omega) (congrArg Prod.snd hxy))

/-- Abstract `+1`-step elliptic kernel bootstrap: if `L_r = P_r + I_r ∘ R_r` commutes with
injective inclusions `J` and `I`, any `x` with `L_s x = 0` lifts to a compatible tower across all `k : ℕ`. -/
lemma exists_ker_tower_of_step_factor
    (Dom Cod : ℕ → Type*)
    [∀ r, NormedAddCommGroup (Dom r)] [∀ r, NormedSpace ℝ (Dom r)]
    [∀ r, NormedAddCommGroup (Cod r)] [∀ r, NormedSpace ℝ (Cod r)]
    (J : ∀ r₁ r₂, r₂ ≤ r₁ → Dom r₁ →L[ℝ] Dom r₂)
    (I : ∀ r₁ r₂, r₂ ≤ r₁ → Cod r₁ →L[ℝ] Cod r₂)
    (hJ_inj : ∀ r₁ r₂ (h : r₂ ≤ r₁), Function.Injective (J r₁ r₂ h))
    (hI_inj : ∀ r₁ r₂ (h : r₂ ≤ r₁), Function.Injective (I r₁ r₂ h))
    (hJ_id : ∀ r (z : Dom r), J r r le_rfl z = z)
    (hJ_comp : ∀ s r t (hrs : r ≤ s) (htr : t ≤ r),
      (J r t htr).comp (J s r hrs) = J s t (htr.trans hrs))
    (L : ∀ r, Dom r →L[ℝ] Cod r)
    (P : ∀ r, Dom r ≃L[ℝ] Cod r)
    (hL_comm : ∀ s r (h : r ≤ s), (L r).comp (J s r h) = (I s r h).comp (L s))
    (hP_comm : ∀ r, (P r).toContinuousLinearMap.comp (J (r + 1) r (by omega)) =
      (I (r + 1) r (by omega)).comp (P (r + 1)).toContinuousLinearMap)
    (hfactor : ∀ r, ∃ R : Dom r →L[ℝ] Cod (r + 1),
      L r - (P r).toContinuousLinearMap = (I (r + 1) r (by omega)).comp R)
    (s : ℕ) (x : Dom s) (hx : L s x = 0) :
    ∃ x_tower : ∀ k : ℕ, Dom k,
      x_tower s = x ∧
      (∀ k : ℕ, J (k + 1) k (by omega) (x_tower (k + 1)) = x_tower k) ∧
      (∀ k : ℕ, L k (x_tower k) = 0) := by
  have hstep : ∀ (r : ℕ) (y : Dom r), L r y = 0 →
      ∃ y' : Dom (r + 1), J (r + 1) r (by omega) y' = y ∧ L (r + 1) y' = 0 := by
    intro r y hy
    obtain ⟨R, hR⟩ := hfactor r
    let y' : Dom (r + 1) := (P (r + 1)).symm (-(R y))
    have hJy : J (r + 1) r (by omega) y' = y := by
      apply (P r).injective
      have hc := congrFun (congrArg DFunLike.coe (hP_comm r)) y'
      dsimp only [ContinuousLinearMap.comp_apply] at hc
      change (P r).toContinuousLinearMap (J (r + 1) r (by omega) y') = (P r).toContinuousLinearMap y
      rw [hc]
      have hPy' : (P (r + 1)).toContinuousLinearMap y' = -(R y) := (P (r + 1)).apply_symm_apply _
      rw [hPy', map_neg]
      have hsub := congrFun (congrArg DFunLike.coe hR) y
      simp only [_root_.sub_apply, ContinuousLinearMap.comp_apply, hy, zero_sub] at hsub
      rw [← hsub, neg_neg]
    have hLy' : L (r + 1) y' = 0 := by
      apply hI_inj (r + 1) r (by omega)
      rw [map_zero]
      have hc := congrFun (congrArg DFunLike.coe (hL_comm (r + 1) r (by omega))) y'
      dsimp only [ContinuousLinearMap.comp_apply] at hc
      rw [← hc, hJy, hy]
    exact ⟨y', hJy, hLy'⟩
  -- Project `x` down to `x₀ : Dom 0`, then build `x_tower` upward by `Nat.rec`:
  let x₀ : Dom 0 := J s 0 (Nat.zero_le s) x
  have hx₀ : L 0 x₀ = 0 := by
    have hc := congrFun (congrArg DFunLike.coe (hL_comm s 0 (Nat.zero_le s))) x
    dsimp only [ContinuousLinearMap.comp_apply] at hc
    dsimp only [x₀]
    rw [hc, hx, map_zero]
  let tower_pair : ∀ k : ℕ, { z : Dom k // L k z = 0 } :=
    Nat.rec ⟨x₀, hx₀⟩ fun k ih =>
      ⟨(hstep k ih.1 ih.2).choose, (hstep k ih.1 ih.2).choose_spec.2⟩
  let x_tower : ∀ k : ℕ, Dom k := fun k => (tower_pair k).1
  have htower_L : ∀ k : ℕ, L k (x_tower k) = 0 := fun k => (tower_pair k).2
  have htower_step : ∀ k : ℕ, J (k + 1) k (by omega) (x_tower (k + 1)) = x_tower k :=
    fun k => (hstep k (tower_pair k).1 (tower_pair k).2).choose_spec.1
  have htower_zero : ∀ k : ℕ, J k 0 (Nat.zero_le k) (x_tower k) = x₀ := by
    intro k
    induction k with
    | zero => exact hJ_id 0 x₀
    | succ k ih =>
        have hc := congrFun (congrArg DFunLike.coe
          (hJ_comp (k + 1) k 0 (by omega) (Nat.zero_le k))) (x_tower (k + 1))
        dsimp only [ContinuousLinearMap.comp_apply] at hc
        rw [← hc, htower_step k, ih]
  have htower_s : x_tower s = x :=
    hJ_inj s 0 (Nat.zero_le s) (htower_zero s)
  exact ⟨x_tower, htower_s, htower_step, htower_L⟩

lemma pSubSpaceIncl_id (r : ℕ) (z : SphereEvenL2H r × SphereEvenL2H r) :
    pSubSpaceIncl r r le_rfl z = z := by
  rcases z with ⟨u₁, u₂⟩
  have hid : sphereIncl r r le_rfl = ContinuousLinearMap.id ℝ (SphereH r) :=
    clm_eq_of_smoothToSphereH_eq fun g => by simp
  refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext (Subtype.ext ?_))
  · change sphereIncl r r le_rfl u₁.1.1 = u₁.1.1; rw [hid]; rfl
  · change sphereIncl r r le_rfl u₂.1.1 = u₂.1.1; rw [hid]; rfl

lemma qShearDomainIncl_id (r : ℕ)
    (z : (SphereEvenL2H (r + 6) × SphereEvenL2H (r + 6)) × SphereEvenH (r + 4)) :
    qShearDomainIncl r r le_rfl z = z := by
  rcases z with ⟨x, G⟩
  have hid : sphereIncl (r + 4) (r + 4) le_rfl = ContinuousLinearMap.id ℝ (SphereH (r + 4)) :=
    clm_eq_of_smoothToSphereH_eq fun g => by simp
  refine Prod.ext (pSubSpaceIncl_id (r + 6) x) (Subtype.ext ?_)
  change sphereIncl (r + 4) (r + 4) le_rfl G.1 = G.1; rw [hid]; rfl

/-- Helper extracting smooth `R_π`-even and `L²`-orthogonal properties from `smoothToSphereH`. -/
lemma smoothSphereFn_even_of_evenSubmodule {r : ℕ} {f : SmoothSphereFn}
    (hmem : smoothToSphereH r f ∈ SphereEvenSubmodule r) :
    SmoothSphereFn.halfTurnLinear f = f := by
  apply smoothToSphereH_injective r
  rw [← halfTurnCLM_smooth]
  exact (mem_sphereEvenSubmodule_iff r _).mp hmem

lemma smoothSphereFn_l2_orthog_of_evenL2Submodule {r : ℕ} {f : SmoothSphereFn}
    (u : SphereEvenL2H r) (hu : u.1.1 = smoothToSphereH r f) :
    l2PairOneCLM 0 (smoothToSphereH 0 f) = 0 ∧
    l2PairOmega2CLM 0 (smoothToSphereH 0 f) = 0 := by
  obtain ⟨h1, h2⟩ := (mem_sphereEvenL2Submodule_iff r u.1).mp u.2
  change l2PairOneCLM r u.1.1 = 0 at h1
  change l2PairOmega2CLM r u.1.1 = 0 at h2
  rw [hu] at h1 h2
  have c1 := congrFun (congrArg DFunLike.coe (l2PairOneCLM_comp_incl r 0 (Nat.zero_le r)))
    (smoothToSphereH r f)
  have c2 := congrFun (congrArg DFunLike.coe (l2PairOmega2CLM_comp_incl r 0 (Nat.zero_le r)))
    (smoothToSphereH r f)
  dsimp only [ContinuousLinearMap.comp_apply] at c1 c2
  rw [sphereIncl_smooth] at c1 c2
  exact ⟨c1.trans h1, c2.trans h2⟩

/-- **`C^∞(S²)` Elliptic Kernel Regularity for `subextremalPSubCLM`**:
Every `x = (u₁, u₂) ∈ SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)` in `ker (subextremalPSubCLM b hb s)`
is represented by a global smooth pair `(f₁, f₂) : SmoothSphereFn × SmoothSphereFn` that is
`R_π`-even and `L²`-orthogonal to `{1, ω₂}`, and its `s = 0` projection also lies in the kernel. -/
theorem exists_smooth_of_ker_subextremalPSubCLM (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (hx : subextremalPSubCLM b hb s x = 0) :
    ∃ (f₁ f₂ : SmoothSphereFn) (x₀ : SphereEvenL2H (0 + 8) × SphereEvenL2H (0 + 8)),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      x.1.1.1 = smoothToSphereH (s + 8) f₁ ∧
      x.2.1.1 = smoothToSphereH (s + 8) f₂ ∧
      x₀.1.1.1 = smoothToSphereH (0 + 8) f₁ ∧
      x₀.2.1.1 = smoothToSphereH (0 + 8) f₂ ∧
      subextremalPSubCLM b hb 0 x₀ = 0 := by
  obtain ⟨xt, hxt_s, hxt_step, hxt_L⟩ :=
    exists_ker_tower_of_step_factor
      (fun r => SphereEvenL2H (r + 8) × SphereEvenL2H (r + 8))
      (fun r => SphereEvenL2H r × SphereEvenL2H r)
      (fun r₁ r₂ h => pSubSpaceIncl (r₁ + 8) (r₂ + 8) (by omega))
      (fun r₁ r₂ h => pSubSpaceIncl r₁ r₂ h)
      (fun r₁ r₂ h => pSubSpaceIncl_injective (r₁ + 8) (r₂ + 8) (by omega))
      (fun r₁ r₂ h => pSubSpaceIncl_injective r₁ r₂ h)
      (fun r z => pSubSpaceIncl_id (r + 8) z)
      (fun s₁ r₁ t₁ hs hr => pSubSpaceIncl_comp (s₁ + 8) (r₁ + 8) (t₁ + 8) (by omega) (by omega))
      (subextremalPSubCLM b hb)
      pSubPrincipalEquiv
      (subextremalPSubCLM_comp_incl b hb)
      (fun r => pSubPrincipalEquiv_comp_incl (r + 1) r (by omega))
      (exists_factor_subextremalPSubCLM_sub_principal b hb)
      s x hx
  -- Build `SphereH (k + 2)` towers for `u₁` and `u₂` by projecting from `xt k : H^{k + 8}`:
  let u1_t : ∀ k : ℕ, SphereH (k + 2) :=
    fun k => sphereIncl (k + 8) (k + 2) (by omega) (xt k).1.1.1
  let u2_t : ∀ k : ℕ, SphereH (k + 2) :=
    fun k => sphereIncl (k + 8) (k + 2) (by omega) (xt k).2.1.1
  have hu1_compat : ∀ k : ℕ, sphereIncl (k + 3) (k + 2) (by omega) (u1_t (k + 1)) = u1_t k := by
    intro k
    dsimp only [u1_t]
    have hstep1 : sphereIncl (k + 9) (k + 8) (by omega) (xt (k + 1)).1.1.1 = (xt k).1.1.1 :=
      congrArg (fun z : SphereEvenL2H (k + 8) × SphereEvenL2H (k + 8) => z.1.1.1) (hxt_step k)
    have hc1 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 9) (k + 3) (k + 2) (by omega) (by omega))) (xt (k + 1)).1.1.1
    have hc2 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 9) (k + 8) (k + 2) (by omega) (by omega))) (xt (k + 1)).1.1.1
    dsimp only [ContinuousLinearMap.comp_apply] at hc1 hc2
    rw [hc1, ← hc2, hstep1]
  have hu2_compat : ∀ k : ℕ, sphereIncl (k + 3) (k + 2) (by omega) (u2_t (k + 1)) = u2_t k := by
    intro k
    dsimp only [u2_t]
    have hstep2 : sphereIncl (k + 9) (k + 8) (by omega) (xt (k + 1)).2.1.1 = (xt k).2.1.1 :=
      congrArg (fun z : SphereEvenL2H (k + 8) × SphereEvenL2H (k + 8) => z.2.1.1) (hxt_step k)
    have hc1 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 9) (k + 3) (k + 2) (by omega) (by omega))) (xt (k + 1)).2.1.1
    have hc2 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 9) (k + 8) (k + 2) (by omega) (by omega))) (xt (k + 1)).2.1.1
    dsimp only [ContinuousLinearMap.comp_apply] at hc1 hc2
    rw [hc1, ← hc2, hstep2]
  obtain ⟨f₁, hf₁⟩ := exists_smoothSphereFn_of_sphereHTower u1_t hu1_compat
  obtain ⟨f₂, hf₂⟩ := exists_smoothSphereFn_of_sphereHTower u2_t hu2_compat
  have hxt_eq1 : ∀ k : ℕ, (xt k).1.1.1 = smoothToSphereH (k + 8) f₁ := by
    intro k
    apply sphereIncl_injective (k + 8) (k + 2) (by omega)
    rw [sphereIncl_smooth]
    exact hf₁ k
  have hxt_eq2 : ∀ k : ℕ, (xt k).2.1.1 = smoothToSphereH (k + 8) f₂ := by
    intro k
    apply sphereIncl_injective (k + 8) (k + 2) (by omega)
    rw [sphereIncl_smooth]
    exact hf₂ k
  have hx1 : x.1.1.1 = smoothToSphereH (s + 8) f₁ := by rw [← hxt_s, hxt_eq1 s]
  have hx2 : x.2.1.1 = smoothToSphereH (s + 8) f₂ := by rw [← hxt_s, hxt_eq2 s]
  have hev1 : SmoothSphereFn.halfTurnLinear f₁ = f₁ :=
    smoothSphereFn_even_of_evenSubmodule (hx1 ▸ x.1.1.2)
  have hev2 : SmoothSphereFn.halfTurnLinear f₂ = f₂ :=
    smoothSphereFn_even_of_evenSubmodule (hx2 ▸ x.2.1.2)
  obtain ⟨ho1, hw1⟩ := smoothSphereFn_l2_orthog_of_evenL2Submodule x.1 hx1
  obtain ⟨ho2, hw2⟩ := smoothSphereFn_l2_orthog_of_evenL2Submodule x.2 hx2
  exact ⟨f₁, f₂, xt 0, hev1, hev2, ho1, hw1, ho2, hw2, hx1, hx2,
    hxt_eq1 0, hxt_eq2 0, hxt_L 0⟩

/-- **`C^∞(S²)` Elliptic Kernel Regularity for `subextremalQShearCLM`**:
Every `x = ((u₁, u₂), G)` in `ker (subextremalQShearCLM b hb s)` is represented by a global
smooth triple `(f₁, f₂, g₀) : SmoothSphereFn` (`R_π`-even, with `f₁, f₂ ⊥ {1, ω₂}`), and its
`s = 0` projection also lies in the kernel. -/
theorem exists_smooth_of_ker_subextremalQShearCLM (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (hx : subextremalQShearCLM b hb s x = 0) :
    ∃ (f₁ f₂ g₀ : SmoothSphereFn)
      (x₀ : (SphereEvenL2H (0 + 6) × SphereEvenL2H (0 + 6)) × SphereEvenH (0 + 4)),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      SmoothSphereFn.halfTurnLinear g₀ = g₀ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      x.1.1.1.1 = smoothToSphereH (s + 6) f₁ ∧
      x.1.2.1.1 = smoothToSphereH (s + 6) f₂ ∧
      x.2.1 = smoothToSphereH (s + 4) g₀ ∧
      x₀.1.1.1.1 = smoothToSphereH (0 + 6) f₁ ∧
      x₀.1.2.1.1 = smoothToSphereH (0 + 6) f₂ ∧
      x₀.2.1 = smoothToSphereH (0 + 4) g₀ ∧
      subextremalQShearCLM b hb 0 x₀ = 0 := by
  obtain ⟨xt, hxt_s, hxt_step, hxt_L⟩ :=
    exists_ker_tower_of_step_factor
      (fun r => (SphereEvenL2H (r + 6) × SphereEvenL2H (r + 6)) × SphereEvenH (r + 4))
      (fun r => (SphereEvenL2H r × SphereEvenL2H r) × SphereEvenH (r + 2))
      qShearDomainIncl
      qShearCodomainIncl
      qShearDomainIncl_injective
      qShearCodomainIncl_injective
      qShearDomainIncl_id
      qShearDomainIncl_comp
      (subextremalQShearCLM b hb)
      qShearPrincipalEquiv
      (subextremalQShearCLM_comp_incl b hb)
      (fun r => qShearPrincipalEquiv_comp_incl (r + 1) r (by omega))
      (exists_factor_subextremalQShearCLM_sub_principal b hb)
      s x hx
  let u1_t : ∀ k : ℕ, SphereH (k + 2) :=
    fun k => sphereIncl (k + 6) (k + 2) (by omega) (xt k).1.1.1.1
  let u2_t : ∀ k : ℕ, SphereH (k + 2) :=
    fun k => sphereIncl (k + 6) (k + 2) (by omega) (xt k).1.2.1.1
  let g_t : ∀ k : ℕ, SphereH (k + 2) :=
    fun k => sphereIncl (k + 4) (k + 2) (by omega) (xt k).2.1
  have hu1_compat : ∀ k : ℕ, sphereIncl (k + 3) (k + 2) (by omega) (u1_t (k + 1)) = u1_t k := by
    intro k; dsimp only [u1_t]
    have hstep1 : sphereIncl (k + 7) (k + 6) (by omega) (xt (k + 1)).1.1.1.1 = (xt k).1.1.1.1 :=
      congrArg (fun z : (SphereEvenL2H (k + 6) × SphereEvenL2H (k + 6)) × SphereEvenH (k + 4) =>
        z.1.1.1.1) (hxt_step k)
    have hc1 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 7) (k + 3) (k + 2) (by omega) (by omega))) (xt (k + 1)).1.1.1.1
    have hc2 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 7) (k + 6) (k + 2) (by omega) (by omega))) (xt (k + 1)).1.1.1.1
    dsimp only [ContinuousLinearMap.comp_apply] at hc1 hc2
    rw [hc1, ← hc2, hstep1]
  have hu2_compat : ∀ k : ℕ, sphereIncl (k + 3) (k + 2) (by omega) (u2_t (k + 1)) = u2_t k := by
    intro k; dsimp only [u2_t]
    have hstep2 : sphereIncl (k + 7) (k + 6) (by omega) (xt (k + 1)).1.2.1.1 = (xt k).1.2.1.1 :=
      congrArg (fun z : (SphereEvenL2H (k + 6) × SphereEvenL2H (k + 6)) × SphereEvenH (k + 4) =>
        z.1.2.1.1) (hxt_step k)
    have hc1 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 7) (k + 3) (k + 2) (by omega) (by omega))) (xt (k + 1)).1.2.1.1
    have hc2 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 7) (k + 6) (k + 2) (by omega) (by omega))) (xt (k + 1)).1.2.1.1
    dsimp only [ContinuousLinearMap.comp_apply] at hc1 hc2
    rw [hc1, ← hc2, hstep2]
  have hg_compat : ∀ k : ℕ, sphereIncl (k + 3) (k + 2) (by omega) (g_t (k + 1)) = g_t k := by
    intro k; dsimp only [g_t]
    have hstepG : sphereIncl (k + 5) (k + 4) (by omega) (xt (k + 1)).2.1 = (xt k).2.1 :=
      congrArg (fun z : (SphereEvenL2H (k + 6) × SphereEvenL2H (k + 6)) × SphereEvenH (k + 4) =>
        z.2.1) (hxt_step k)
    have hc1 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 5) (k + 3) (k + 2) (by omega) (by omega))) (xt (k + 1)).2.1
    have hc2 := congrFun (congrArg DFunLike.coe
      (sphereIncl_comp (k + 5) (k + 4) (k + 2) (by omega) (by omega))) (xt (k + 1)).2.1
    dsimp only [ContinuousLinearMap.comp_apply] at hc1 hc2
    rw [hc1, ← hc2, hstepG]
  obtain ⟨f₁, hf₁⟩ := exists_smoothSphereFn_of_sphereHTower u1_t hu1_compat
  obtain ⟨f₂, hf₂⟩ := exists_smoothSphereFn_of_sphereHTower u2_t hu2_compat
  obtain ⟨g₀, hg₀⟩ := exists_smoothSphereFn_of_sphereHTower g_t hg_compat
  have hxt_eq1 : ∀ k : ℕ, (xt k).1.1.1.1 = smoothToSphereH (k + 6) f₁ := fun k => by
    apply sphereIncl_injective (k + 6) (k + 2) (by omega)
    rw [sphereIncl_smooth]; exact hf₁ k
  have hxt_eq2 : ∀ k : ℕ, (xt k).1.2.1.1 = smoothToSphereH (k + 6) f₂ := fun k => by
    apply sphereIncl_injective (k + 6) (k + 2) (by omega)
    rw [sphereIncl_smooth]; exact hf₂ k
  have hxt_eqG : ∀ k : ℕ, (xt k).2.1 = smoothToSphereH (k + 4) g₀ := fun k => by
    apply sphereIncl_injective (k + 4) (k + 2) (by omega)
    rw [sphereIncl_smooth]; exact hg₀ k
  have hx1 : x.1.1.1.1 = smoothToSphereH (s + 6) f₁ := by rw [← hxt_s, hxt_eq1 s]
  have hx2 : x.1.2.1.1 = smoothToSphereH (s + 6) f₂ := by rw [← hxt_s, hxt_eq2 s]
  have hxG : x.2.1 = smoothToSphereH (s + 4) g₀ := by rw [← hxt_s, hxt_eqG s]
  have hev1 : SmoothSphereFn.halfTurnLinear f₁ = f₁ :=
    smoothSphereFn_even_of_evenSubmodule (hx1 ▸ x.1.1.1.2)
  have hev2 : SmoothSphereFn.halfTurnLinear f₂ = f₂ :=
    smoothSphereFn_even_of_evenSubmodule (hx2 ▸ x.1.2.1.2)
  have hevG : SmoothSphereFn.halfTurnLinear g₀ = g₀ :=
    smoothSphereFn_even_of_evenSubmodule (hxG ▸ x.2.2)
  obtain ⟨ho1, hw1⟩ := smoothSphereFn_l2_orthog_of_evenL2Submodule x.1.1 hx1
  obtain ⟨ho2, hw2⟩ := smoothSphereFn_l2_orthog_of_evenL2Submodule x.1.2 hx2
  exact ⟨f₁, f₂, g₀, xt 0, hev1, hev2, hevG, ho1, hw1, ho2, hw2,
    hx1, hx2, hxG, hxt_eq1 0, hxt_eq2 0, hxt_eqG 0, hxt_L 0⟩

/-! ### 4. Coordinate-Free `SO(3)` Vector & Spin-2 Bochner Identities and Hodge Injectivity on `S²` -/

lemma SmoothSphereFn.ext_of_eq_on_disk4 {g₁ g₂ : SmoothSphereFn}
    (heq : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4, g₁.chart c p = g₂.chart c p) :
    g₁ = g₂ := by
  ext c p
  by_cases hp : normSq2 p < 4
  · exact heq c p hp
  · have hpos : 0 < normSq2 p := by linarith
    have hne : normSq2 p ≠ 0 := ne_of_gt hpos
    have htr_lt : normSq2 (stereoTransition2 p) < 4 := by
      rw [normSq2_stereoTransition2 hne]
      have hle : 1 / normSq2 p ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (not_lt.mp hp)
      linarith
    rw [← g₁.transition_bool c hne, ← g₂.transition_bool c hne]
    exact heq (!c) (stereoTransition2 p) htr_lt

/-- If all three `SO(3)` Killing derivatives `killL j f` vanish on `S²`, `f` is a global constant. -/
lemma eq_const_of_killL_eq_zero (f : SmoothSphereFn) (hf : ∀ j : Fin 3, killL j f = 0) :
    ∃ c₀ : ℝ, f = SmoothSphereFn.const c₀ := by
  have hchart_const : ∀ (c : Bool) (p : Pt2), f.chart c p = f.chart c (0, 0) := by
    intro c p
    have hk0 : ∀ (j : Fin 3) (q : Pt2), killChart c j (f.chart c) q = 0 := fun j q => by
      have h := congrFun (congrArg (fun g => g.chart c) (hf j)) q
      simpa using h
    have hpX : ∀ q : Pt2, pderivX (f.chart c) q = 0 := fun q => by
      have h := (sum_killVec_mul_killChart (f.chart c) c q).1
      simp only [hk0, mul_zero, Finset.sum_const_zero] at h
      have hpos : (1 + normSq2 q) ^ 2 / 4 ≠ 0 :=
        div_ne_zero (pow_ne_zero 2 (one_add_normSq2_ne_zero q)) (by norm_num)
      exact (mul_eq_zero.mp h.symm).resolve_left hpos
    have hpY : ∀ q : Pt2, pderivY (f.chart c) q = 0 := fun q => by
      have h := (sum_killVec_mul_killChart (f.chart c) c q).2
      simp only [hk0, mul_zero, Finset.sum_const_zero] at h
      have hpos : (1 + normSq2 q) ^ 2 / 4 ≠ 0 :=
        div_ne_zero (pow_ne_zero 2 (one_add_normSq2_ne_zero q)) (by norm_num)
      exact (mul_eq_zero.mp h.symm).resolve_left hpos
    have hfd0 : ∀ q ∈ (Set.univ : Set Pt2), fderivWithin ℝ (f.chart c) Set.univ q = 0 := by
      intro q _
      rw [fderivWithin_univ]
      refine ContinuousLinearMap.ext fun v => ?_
      rw [fderiv_pt2_apply, hpX q, hpY q]
      simp
    exact convex_univ.is_const_of_fderivWithin_eq_zero
      (f.differentiable_chart c).differentiableOn hfd0 (Set.mem_univ p) (Set.mem_univ (0, 0))
  refine ⟨f.chart true (0, 0), ?_⟩
  have hmatch : f.chart false (0, 0) = f.chart true (0, 0) := by
    have htr := f.transition (1, 0) (by simp [normSq2])
    have hst : stereoTransition2 (1, 0) = (1, 0) := by ext <;> simp [stereoTransition2, normSq2]
    rw [hst, hchart_const false (1, 0), hchart_const true (1, 0)] at htr
    exact htr
  ext c p
  cases c
  · simp [SmoothSphereFn.const, SmoothSphereFn.smul_chart, hchart_const false p, hmatch]
  · simp [SmoothSphereFn.const, SmoothSphereFn.smul_chart, hchart_const true p]

/-- A tangential vector field `V` (`∑_a ω_a V_a = 0`) with `killL k (V a) = 0` vanishes identically. -/
lemma eq_zero_of_tangential_and_killL_eq_zero (V : Fin 3 → SmoothSphereFn)
    (htan : ∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a = 0)
    (hk : ∀ k a : Fin 3, killL k (V a) = 0) :
    ∀ a : Fin 3, V a = 0 := by
  choose c hc using fun a => eq_const_of_killL_eq_zero (V a) (fun k => hk k a)
  have hev : ∀ p : Pt2,
      (SmoothSphereFn.sphereOmega 0).chart true p * c 0 +
      (SmoothSphereFn.sphereOmega 1).chart true p * c 1 +
      (SmoothSphereFn.sphereOmega 2).chart true p * c 2 = 0 := fun p => by
    have h := congrFun (congrArg (fun g => g.chart true) htan) p
    simp only [Fin.sum_univ_three, hc, SmoothSphereFn.const, SmoothSphereFn.add_chart,
      SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.one_chart,
      SmoothSphereFn.zero_chart, mul_one] at h
    exact h
  have h00 := hev (0, 0)
  have h10 := hev (1, 0)
  have h01 := hev (0, 1)
  simp only [SmoothSphereFn.sphereOmega, poleSign, normSq2] at h00 h10 h01
  norm_num at h00 h10 h01
  intro a
  rw [hc a]
  fin_cases a <;> (ext ch p; simp [SmoothSphereFn.const, SmoothSphereFn.smul_chart, h00, h10, h01])

/-- **Coordinate-Free `SO(3)` Vector Bochner Identity on `S²`**:
For every tangential smooth vector field `V : Fin 3 → SmoothSphereFn` (`∑_a ω_a V_a = 0`),
`∫ (∑_a L_a V_a)² + ∫ (∑_a D_a V_a)² = ∑_{k, a} ∫ (L_k V_a)²`. -/
theorem sphereIntegral_div_sq_add_curl_sq_of_tangential (V : Fin 3 → SmoothSphereFn)
    (htan : ∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a = 0) :
    sphereIntegral ((∑ a : Fin 3, killL a (V a)) * (∑ a : Fin 3, killL a (V a))) +
      sphereIntegral ((∑ a : Fin 3, tangentialGradL a (V a)) *
        (∑ a : Fin 3, tangentialGradL a (V a))) =
    ∑ k : Fin 3, ∑ a : Fin 3, sphereIntegral (killL k (V a) * killL k (V a)) := by
  -- Step 1: Integrate `∫ (L_a V_a)(L_b V_b)` by parts twice using `[L_a, L_b] = -ε_{abc} L_c`:
  have hibp_pair : ∀ (a b : Fin 3),
      sphereIntegral (killL a (V a) * killL b (V b)) =
        sphereIntegral (killL b (V a) * killL a (V b)) -
          sphereIntegral (V a * (killL a (killL b (V b)) - killL b (killL a (V b)))) := by
    intro a b
    have h1 := sphereIntegral_killL_mul a (killL b (V b)) (V a)
    have h2 := sphereIntegral_killL_mul b (V a) (killL a (V b))
    rw [mul_comm (killL a (killL b (V b))) (V a), mul_comm (killL b (V b)) (killL a (V a))] at h1
    have hsplit : V a * killL a (killL b (V b)) =
        V a * killL b (killL a (V b)) + V a * (killL a (killL b (V b)) - killL b (killL a (V b))) := by
      ring
    have hlin := map_add sphereIntegralLM (V a * killL b (killL a (V b)))
      (V a * (killL a (killL b (V b)) - killL b (killL a (V b))))
    simp only [sphereIntegralLM_apply] at hlin
    rw [hsplit] at h1
    linarith
  have hneg_int : ∀ g : SmoothSphereFn, sphereIntegral (-g) = -sphereIntegral g :=
    map_neg sphereIntegralLM
  have hdiv_ibp :
      sphereIntegral ((∑ a : Fin 3, killL a (V a)) * (∑ b : Fin 3, killL b (V b))) =
        sphereIntegral
          ((∑ a : Fin 3, ∑ b : Fin 3, killL b (V a) * killL a (V b)) +
           ((V 0 * killL 2 (V 1) - V 1 * killL 2 (V 0)) +
            (V 1 * killL 0 (V 2) - V 2 * killL 0 (V 1)) +
            (V 2 * killL 1 (V 0) - V 0 * killL 1 (V 2)))) := by
    have hexp_l : (∑ a : Fin 3, killL a (V a)) * (∑ b : Fin 3, killL b (V b)) =
        ∑ a : Fin 3, ∑ b : Fin 3, killL a (V a) * killL b (V b) := by
      simp only [Fin.sum_univ_three]; ring
    rw [hexp_l]
    change sphereIntegralLM _ = sphereIntegralLM _
    rw [map_sum]; simp_rw [map_sum]
    rw [map_add, map_sum]; simp_rw [map_sum]
    simp only [Fin.sum_univ_three, sphereIntegralLM_apply,
      hibp_pair 0 1, hibp_pair 1 0, hibp_pair 1 2, hibp_pair 2 1, hibp_pair 2 0, hibp_pair 0 2,
      killL_comm_01, killL_comm_12, killL_comm_20]
    have c10 : killL 1 (killL 0 (V 0)) - killL 0 (killL 1 (V 0)) = killL 2 (V 0) := by
      rw [← neg_sub, killL_comm_01, neg_neg]
    have c21 : killL 2 (killL 1 (V 1)) - killL 1 (killL 2 (V 1)) = killL 0 (V 1) := by
      rw [← neg_sub, killL_comm_12, neg_neg]
    have c02 : killL 0 (killL 2 (V 2)) - killL 2 (killL 0 (V 2)) = killL 1 (V 2) := by
      rw [← neg_sub, killL_comm_20, neg_neg]
    rw [c10, c21, c02]
    change _ = _ + sphereIntegralLM _
    simp only [mul_neg, hneg_int, map_add, map_sub, map_neg, sphereIntegralLM_apply]
    linarith
  -- Step 2: Prove the exact pointwise algebraic identity on `SmoothSphereFn`:
  have hpointwise :
      ((∑ a : Fin 3, ∑ b : Fin 3, killL b (V a) * killL a (V b)) +
       ((V 0 * killL 2 (V 1) - V 1 * killL 2 (V 0)) +
        (V 1 * killL 0 (V 2) - V 2 * killL 0 (V 1)) +
        (V 2 * killL 1 (V 0) - V 0 * killL 1 (V 2)))) +
      (∑ a : Fin 3, tangentialGradL a (V a)) * (∑ a : Fin 3, tangentialGradL a (V a)) =
      ∑ k : Fin 3, ∑ a : Fin 3, killL k (V a) * killL k (V a) := by
    obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ := killL_sphereOmega
    have hL0_tan : killL 0 (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a) = 0 := by
      rw [htan, map_zero]
    have hL1_tan : killL 1 (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a) = 0 := by
      rw [htan, map_zero]
    have hL2_tan : killL 2 (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a) = 0 := by
      rw [htan, map_zero]
    simp only [Fin.sum_univ_three, map_add, killL_mul,
      k00, k01, k02, k10, k11, k12, k20, k21, k22] at hL0_tan hL1_tan hL2_tan
    have ho0 := sum_sphereOmega_mul_killL (V 0)
    have ho1 := sum_sphereOmega_mul_killL (V 1)
    have ho2 := sum_sphereOmega_mul_killL (V 2)
    have hsq := sum_sphereOmega_sq_eq_one
    simp only [Fin.sum_univ_three, tangentialGradL_0, tangentialGradL_1, tangentialGradL_2] at ho0 ho1 ho2 hsq htan ⊢
    ext ch p
    have e_sq := congrFun (congrArg (fun g => g.chart ch) hsq) p
    have e_tan := congrFun (congrArg (fun g => g.chart ch) htan) p
    have em0 := congrFun (congrArg (fun g => g.chart ch) hL0_tan) p
    have em1 := congrFun (congrArg (fun g => g.chart ch) hL1_tan) p
    have em2 := congrFun (congrArg (fun g => g.chart ch) hL2_tan) p
    have eo0 := congrFun (congrArg (fun g => g.chart ch) ho0) p
    have eo1 := congrFun (congrArg (fun g => g.chart ch) ho1) p
    have eo2 := congrFun (congrArg (fun g => g.chart ch) ho2) p
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
      SmoothSphereFn.mul_chart, SmoothSphereFn.pow_chart, SmoothSphereFn.one_chart,
      SmoothSphereFn.zero_chart] at e_sq e_tan em0 em1 em2 eo0 eo1 eo2 ⊢
    let om0 := (SmoothSphereFn.sphereOmega 0).chart ch p
    let om1 := (SmoothSphereFn.sphereOmega 1).chart ch p
    let om2 := (SmoothSphereFn.sphereOmega 2).chart ch p
    let V0 := (V 0).chart ch p
    let V1 := (V 1).chart ch p
    let V2 := (V 2).chart ch p
    let M00 := (killL 0 (V 0)).chart ch p
    let M01 := (killL 0 (V 1)).chart ch p
    let M02 := (killL 0 (V 2)).chart ch p
    let M10 := (killL 1 (V 0)).chart ch p
    let M11 := (killL 1 (V 1)).chart ch p
    let M12 := (killL 1 (V 2)).chart ch p
    let M20 := (killL 2 (V 0)).chart ch p
    let M21 := (killL 2 (V 1)).chart ch p
    let M22 := (killL 2 (V 2)).chart ch p
    linear_combination (
      -((M00 * M00 + M01 * M10 + M02 * M20 + (M10 * M01 + M11 * M11 + M12 * M21) +
         (M20 * M02 + M21 * M12 + M22 * M22)) +
        (V0 * M21 - V1 * M20 + (V1 * M02 - V2 * M01) + (V2 * M10 - V0 * M12)) -
        (M00 ^ 2 + M01 ^ 2 + M02 ^ 2 + (M10 ^ 2 + M11 ^ 2 + M12 ^ 2) +
         (M20 ^ 2 + M21 ^ 2 + M22 ^ 2))) * e_sq -
      ((om1 * M20 - om2 * M10) + (om2 * M01 - om0 * M21) + (om0 * M12 - om1 * M02)) * e_tan +
      (om1 * (M10 - M01) + om2 * (M20 - M02)) * em0 +
      (om0 * (M01 - M10) + om2 * (M21 - M12)) * em1 +
      (om0 * (M02 - M20) + om1 * (M12 - M21)) * em2 +
      (om1 * (M01 - M10) + om2 * (M02 - M20)) * eo0 +
      (om0 * (M10 - M01) + om2 * (M12 - M21)) * eo1 +
      (om0 * (M20 - M02) + om1 * (M21 - M12)) * eo2)
  rw [hdiv_ibp]
  have hlin_end := map_add sphereIntegralLM
    ((∑ a : Fin 3, ∑ b : Fin 3, killL b (V a) * killL a (V b)) +
      ((V 0 * killL 2 (V 1) - V 1 * killL 2 (V 0)) +
       (V 1 * killL 0 (V 2) - V 2 * killL 0 (V 1)) +
       (V 2 * killL 1 (V 0) - V 0 * killL 1 (V 2))))
    ((∑ a : Fin 3, tangentialGradL a (V a)) * (∑ a : Fin 3, tangentialGradL a (V a)))
  simp only [sphereIntegralLM_apply] at hlin_end
  rw [← hlin_end, hpointwise]
  change sphereIntegralLM _ = ∑ k : Fin 3, ∑ a : Fin 3, sphereIntegralLM _
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => map_sum sphereIntegralLM _ _

/-- **Pointwise Spin-2 Row Curl-Divergence Duality on `S²`**:
For every symmetric, tangential, tracefree smooth `3 × 3` tensor `S` on `S²`,
`∑_a (∑_b D_b S_{ab})² = ∑_a (∑_b L_b S_{ab})²` identically on `S²`. -/
lemma sum_row_curl_sq_eq_sum_row_div_sq (S : Fin 3 → Fin 3 → SmoothSphereFn)
    (hsym : ∀ a b : Fin 3, S a b = S b a)
    (htan : ∀ a : Fin 3, ∑ b : Fin 3, SmoothSphereFn.sphereOmega b * S a b = 0)
    (htr : ∑ a : Fin 3, S a a = 0) :
    (∑ a : Fin 3, (∑ b : Fin 3, tangentialGradL b (S a b)) *
      (∑ b : Fin 3, tangentialGradL b (S a b))) =
    (∑ a : Fin 3, (∑ b : Fin 3, killL b (S a b)) *
      (∑ b : Fin 3, killL b (S a b))) := by
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ := killL_sphereOmega
  have hNom : ∀ (k a : Fin 3),
      killL k (∑ b : Fin 3, SmoothSphereFn.sphereOmega b * S a b) = 0 := fun k a => by
    rw [htan a, map_zero]
  have homN : ∀ (a b : Fin 3),
      ∑ k : Fin 3, SmoothSphereFn.sphereOmega k * killL k (S a b) = 0 :=
    fun a b => sum_sphereOmega_mul_killL (S a b)
  have htrN : ∀ k : Fin 3, ∑ a : Fin 3, killL k (S a a) = 0 := fun k => by
    rw [← map_sum, htr, map_zero]
  have hsq := sum_sphereOmega_sq_eq_one
  have s10 : S 1 0 = S 0 1 := hsym 1 0
  have s20 : S 2 0 = S 0 2 := hsym 2 0
  have s21 : S 2 1 = S 1 2 := hsym 2 1
  ext ch p
  have e_sq := congrFun (congrArg (fun g => g.chart ch) hsq) p
  have e_trS := congrFun (congrArg (fun g => g.chart ch) htr) p
  have e_trN0 := congrFun (congrArg (fun g => g.chart ch) (htrN 0)) p
  have e_trN1 := congrFun (congrArg (fun g => g.chart ch) (htrN 1)) p
  have e_trN2 := congrFun (congrArg (fun g => g.chart ch) (htrN 2)) p
  have e_st0 := congrFun (congrArg (fun g => g.chart ch) (htan 0)) p
  have e_st1 := congrFun (congrArg (fun g => g.chart ch) (htan 1)) p
  have e_st2 := congrFun (congrArg (fun g => g.chart ch) (htan 2)) p
  have en00 := congrFun (congrArg (fun g => g.chart ch) (hNom 0 0)) p
  have en01 := congrFun (congrArg (fun g => g.chart ch) (hNom 0 1)) p
  have en02 := congrFun (congrArg (fun g => g.chart ch) (hNom 0 2)) p
  have en10 := congrFun (congrArg (fun g => g.chart ch) (hNom 1 0)) p
  have en11 := congrFun (congrArg (fun g => g.chart ch) (hNom 1 1)) p
  have en12 := congrFun (congrArg (fun g => g.chart ch) (hNom 1 2)) p
  have en20 := congrFun (congrArg (fun g => g.chart ch) (hNom 2 0)) p
  have en21 := congrFun (congrArg (fun g => g.chart ch) (hNom 2 1)) p
  have en22 := congrFun (congrArg (fun g => g.chart ch) (hNom 2 2)) p
  have eo00 := congrFun (congrArg (fun g => g.chart ch) (homN 0 0)) p
  have eo01 := congrFun (congrArg (fun g => g.chart ch) (homN 0 1)) p
  have eo02 := congrFun (congrArg (fun g => g.chart ch) (homN 0 2)) p
  have eo11 := congrFun (congrArg (fun g => g.chart ch) (homN 1 1)) p
  have eo12 := congrFun (congrArg (fun g => g.chart ch) (homN 1 2)) p
  have eo22 := congrFun (congrArg (fun g => g.chart ch) (homN 2 2)) p
  simp only [Fin.sum_univ_three, map_add, killL_mul,
    k00, k01, k02, k10, k11, k12, k20, k21, k22,
    tangentialGradL_0, tangentialGradL_1, tangentialGradL_2,
    s10, s20, s21,
    SmoothSphereFn.sum_chart, SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
    SmoothSphereFn.neg_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.pow_chart,
    SmoothSphereFn.one_chart, SmoothSphereFn.zero_chart] at e_sq e_trS e_trN0 e_trN1 e_trN2 e_st0 e_st1 e_st2 en00 en01 en02 en10 en11 en12 en20 en21 en22 eo00 eo01 eo02 eo11 eo12 eo22 ⊢
  set om0 := (SmoothSphereFn.sphereOmega 0).chart ch p
  set om1 := (SmoothSphereFn.sphereOmega 1).chart ch p
  set om2 := (SmoothSphereFn.sphereOmega 2).chart ch p
  set S00 := (S 0 0).chart ch p
  set S01 := (S 0 1).chart ch p
  set S02 := (S 0 2).chart ch p
  set S11 := (S 1 1).chart ch p
  set S12 := (S 1 2).chart ch p
  have hs22 : (S 2 2).chart ch p = -S00 - S11 := by linarith
  set N000 := (killL 0 (S 0 0)).chart ch p
  set N001 := (killL 0 (S 0 1)).chart ch p
  set N002 := (killL 0 (S 0 2)).chart ch p
  set N011 := (killL 0 (S 1 1)).chart ch p
  set N012 := (killL 0 (S 1 2)).chart ch p
  have hn022 : (killL 0 (S 2 2)).chart ch p = -N000 - N011 := by linarith
  set N100 := (killL 1 (S 0 0)).chart ch p
  set N101 := (killL 1 (S 0 1)).chart ch p
  set N102 := (killL 1 (S 0 2)).chart ch p
  set N111 := (killL 1 (S 1 1)).chart ch p
  set N112 := (killL 1 (S 1 2)).chart ch p
  have hn122 : (killL 1 (S 2 2)).chart ch p = -N100 - N111 := by linarith
  set N200 := (killL 2 (S 0 0)).chart ch p
  set N201 := (killL 2 (S 0 1)).chart ch p
  set N202 := (killL 2 (S 0 2)).chart ch p
  set N211 := (killL 2 (S 1 1)).chart ch p
  set N212 := (killL 2 (S 1 2)).chart ch p
  have hn222 : (killL 2 (S 2 2)).chart ch p = -N200 - N211 := by linarith
  simp only [hs22, hn022, hn122, hn222] at e_st2 en02 en12 en20 en21 en22 eo22 ⊢
  let rd0 := N000 + N101 + N202
  let rd1 := N001 + N111 + N212
  let rd2 := N002 + N112 + (-N200 - N211)
  let om_rd := om0 * rd0 + om1 * rd1 + om2 * rd2
  linear_combination (
    (rd0 ^ 2 + rd1 ^ 2 + rd2 ^ 2) * e_sq +
    (2 * (om1 * rd2 - om2 * rd1) + (om0 * S00 + om1 * S01 + om2 * S02)) * e_st0 +
    (2 * (om2 * rd0 - om0 * rd2) + (om0 * S01 + om1 * S11 + om2 * S12)) * e_st1 +
    (2 * (om0 * rd1 - om1 * rd0) + (om0 * S02 + om1 * S12 + om2 * (-S00 - S11))) * e_st2 +
    (2 * om0 * rd0 - om_rd) * en00 +
    (om0 * (N001 - N100) + om1 * (N011 - N101) + om2 * (N012 - N102) + 2 * om1 * rd0 -
       (om0 * S02 + om1 * S12 + om2 * (-S00 - S11))) * en01 +
    (om0 * (N002 - N200) + om1 * (N012 - N201) + om2 * ((-N000 - N011) - N202) + 2 * om2 * rd0 +
       (om0 * S01 + om1 * S11 + om2 * S12)) * en02 +
    (om0 * (N100 - N001) + om1 * (N101 - N011) + om2 * (N102 - N012) + 2 * om0 * rd1 +
       (om0 * S02 + om1 * S12 + om2 * (-S00 - S11))) * en10 +
    (2 * om1 * rd1 - om_rd) * en11 +
    (om0 * (N102 - N201) + om1 * (N112 - N211) + om2 * ((-N100 - N111) - N212) + 2 * om2 * rd1 -
       (om0 * S00 + om1 * S01 + om2 * S02)) * en12 +
    (om0 * (N200 - N002) + om1 * (N201 - N012) + om2 * (N202 - (-N000 - N011)) + 2 * om0 * rd2 -
       (om0 * S01 + om1 * S11 + om2 * S12)) * en20 +
    (om0 * (N201 - N102) + om1 * (N211 - N112) + om2 * (N212 - (-N100 - N111)) + 2 * om1 * rd2 +
       (om0 * S00 + om1 * S01 + om2 * S02)) * en21 +
    (2 * om2 * rd2 - om_rd) * en22 -
    (2 * om0 * rd0) * eo00 -
    2 * (om0 * rd1 + om1 * rd0) * eo01 -
    2 * (om0 * rd2 + om2 * rd0) * eo02 -
    (2 * om1 * rd1) * eo11 -
    2 * (om1 * rd2 + om2 * rd1) * eo12 -
    (2 * om2 * rd2) * eo22)

/-- The divergence vector `V_a = ∑_b L_b S_{ab}` of a symmetric tangential tensor `S` is tangential. -/
lemma sum_sphereOmega_div_symm_tangential (S : Fin 3 → Fin 3 → SmoothSphereFn)
    (hsym : ∀ a b : Fin 3, S a b = S b a)
    (htan : ∀ a : Fin 3, ∑ b : Fin 3, SmoothSphereFn.sphereOmega b * S a b = 0) :
    ∑ a : Fin 3, SmoothSphereFn.sphereOmega a * (∑ b : Fin 3, killL b (S a b)) = 0 := by
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ := killL_sphereOmega
  have hL : ∀ b : Fin 3, killL b (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * S a b) = 0 := fun b => by
    have hba : (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * S a b) =
        ∑ a : Fin 3, SmoothSphereFn.sphereOmega a * S b a :=
      Finset.sum_congr rfl fun a _ => by rw [hsym a b]
    rw [hba, htan b, map_zero]
  have h0 := hL 0; have h1 := hL 1; have h2 := hL 2
  simp only [Fin.sum_univ_three, map_add, killL_mul,
    k00, k01, k02, k10, k11, k12, k20, k21, k22,
    hsym 1 0, hsym 2 0, hsym 2 1] at h0 h1 h2 ⊢
  ext ch p
  have e0 := congrFun (congrArg (fun g => g.chart ch) h0) p
  have e1 := congrFun (congrArg (fun g => g.chart ch) h1) p
  have e2 := congrFun (congrArg (fun g => g.chart ch) h2) p
  simp only [SmoothSphereFn.add_chart, SmoothSphereFn.neg_chart, SmoothSphereFn.mul_chart,
    SmoothSphereFn.zero_chart] at e0 e1 e2 ⊢
  linarith

/-- **Round-`S²` Spin-2 Hodge Injectivity on `SmoothSphereFn`**:
Any smooth symmetric, tangential, `γ₀`-tracefree tensor `S` on `S²` with `divDivKillingL S = 0`
and `curlDivKillingL S = 0` vanishes identically (`∀ a b, S a b = 0`). -/
theorem eq_zero_of_divDiv_curlDiv_eq_zero (S : Fin 3 → Fin 3 → SmoothSphereFn)
    (hsym : ∀ a b : Fin 3, S a b = S b a)
    (htan : ∀ a : Fin 3, ∑ b : Fin 3, SmoothSphereFn.sphereOmega b * S a b = 0)
    (htr : ∑ a : Fin 3, S a a = 0)
    (hdiv : divDivKillingL S = 0)
    (hcurl : curlDivKillingL S = 0) :
    ∀ a b : Fin 3, S a b = 0 := by
  let V : Fin 3 → SmoothSphereFn := fun a => ∑ b : Fin 3, killL b (S a b)
  have hV_tan : ∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a = 0 :=
    sum_sphereOmega_div_symm_tangential S hsym htan
  have hV_div : ∑ a : Fin 3, killL a (V a) = 0 := hdiv
  have hV_curl : ∑ a : Fin 3, tangentialGradL a (V a) = 0 :=
    neg_eq_zero.mp hcurl
  -- Step 1: Deduce `V a = 0` for all `a`:
  have h0_int : sphereIntegral (0 : SmoothSphereFn) = 0 := map_zero sphereIntegralLM
  have hV_boch := sphereIntegral_div_sq_add_curl_sq_of_tangential V hV_tan
  rw [hV_div, hV_curl, zero_mul, h0_int, add_zero] at hV_boch
  have hV_kill0 : ∀ k a : Fin 3, killL k (V a) = 0 := by
    intro k a
    rw [← sphereIntegral_mul_self_eq_zero_iff]
    have hnn : ∀ i j : Fin 3, 0 ≤ sphereIntegral (killL i (V j) * killL i (V j)) :=
      fun i j => sphereIntegral_nonneg fun ch p => by
        rw [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _
    have hle1 : sphereIntegral (killL k (V a) * killL k (V a)) ≤
        ∑ j : Fin 3, sphereIntegral (killL k (V j) * killL k (V j)) :=
      Finset.single_le_sum (fun j _ => hnn k j) (Finset.mem_univ a)
    have hle2 : ∑ j : Fin 3, sphereIntegral (killL k (V j) * killL k (V j)) ≤
        ∑ i : Fin 3, ∑ j : Fin 3, sphereIntegral (killL i (V j) * killL i (V j)) :=
      Finset.single_le_sum (fun i _ => Finset.sum_nonneg fun j _ => hnn i j) (Finset.mem_univ k)
    exact le_antisymm ((hle1.trans hle2).trans (le_of_eq hV_boch.symm)) (hnn k a)
  have hV_zero : ∀ a : Fin 3, V a = 0 :=
    eq_zero_of_tangential_and_killL_eq_zero V hV_tan hV_kill0
  -- Step 2: Apply the vector Bochner identity to each row `S a` and sum over `a`:
  have hrow_sum :
      ∑ a : Fin 3, ∑ k : Fin 3, ∑ b : Fin 3,
        sphereIntegral (killL k (S a b) * killL k (S a b)) = 0 := by
    have hrow_boch : ∀ a : Fin 3,
        ∑ k : Fin 3, ∑ b : Fin 3, sphereIntegral (killL k (S a b) * killL k (S a b)) =
        sphereIntegral ((V a) * (V a)) +
          sphereIntegral ((∑ b : Fin 3, tangentialGradL b (S a b)) *
            (∑ b : Fin 3, tangentialGradL b (S a b))) :=
      fun a => (sphereIntegral_div_sq_add_curl_sq_of_tangential (S a) (htan a)).symm
    simp_rw [hrow_boch, hV_zero, zero_mul, h0_int, zero_add]
    change ∑ a : Fin 3, sphereIntegralLM _ = 0
    rw [← map_sum, sum_row_curl_sq_eq_sum_row_div_sq S hsym htan htr]
    have hsum_V : (∑ a : Fin 3, (∑ b : Fin 3, killL b (S a b)) * (∑ b : Fin 3, killL b (S a b))) = 0 := by
      refine Finset.sum_eq_zero fun a _ => ?_
      change V a * V a = 0; rw [hV_zero a, zero_mul]
    rw [hsum_V, map_zero]
  have hS_kill0 : ∀ a k b : Fin 3, killL k (S a b) = 0 := by
    intro a k b
    rw [← sphereIntegral_mul_self_eq_zero_iff]
    have hnn : ∀ a' k' b' : Fin 3, 0 ≤ sphereIntegral (killL k' (S a' b') * killL k' (S a' b')) :=
      fun a' k' b' => sphereIntegral_nonneg fun ch p => by
        rw [SmoothSphereFn.mul_chart]; exact mul_self_nonneg _
    have h1 : sphereIntegral (killL k (S a b) * killL k (S a b)) ≤
        ∑ b' : Fin 3, sphereIntegral (killL k (S a b') * killL k (S a b')) :=
      Finset.single_le_sum (fun b' _ => hnn a k b') (Finset.mem_univ b)
    have h2 : ∑ b' : Fin 3, sphereIntegral (killL k (S a b') * killL k (S a b')) ≤
        ∑ k' : Fin 3, ∑ b' : Fin 3, sphereIntegral (killL k' (S a b') * killL k' (S a b')) :=
      Finset.single_le_sum (fun k' _ => Finset.sum_nonneg fun b' _ => hnn a k' b') (Finset.mem_univ k)
    have h3 : ∑ k' : Fin 3, ∑ b' : Fin 3, sphereIntegral (killL k' (S a b') * killL k' (S a b')) ≤
        ∑ a' : Fin 3, ∑ k' : Fin 3, ∑ b' : Fin 3,
          sphereIntegral (killL k' (S a' b') * killL k' (S a' b')) :=
      Finset.single_le_sum
        (fun a' _ => Finset.sum_nonneg fun k' _ => Finset.sum_nonneg fun b' _ => hnn a' k' b')
        (Finset.mem_univ a)
    exact le_antisymm (((h1.trans h2).trans h3).trans (le_of_eq hrow_sum)) (hnn a k b)
  intro a b
  exact eq_zero_of_tangential_and_killL_eq_zero (S a) (htan a) (fun k b' => hS_kill0 a k b') b

/-! ### 5. Smooth Pointwise Horizon Reduction of `ker (subextremalPSubCLM)` and `ker (subextremalQShearCLM)` -/

lemma killHalfTurnSign_eq_halfTurnKillSign (j : Fin 3) :
    killHalfTurnSign j = halfTurnKillSign j := by
  fin_cases j <;> norm_num [killHalfTurnSign, halfTurnKillSign]

lemma killHalfTurnSign_sq (j : Fin 3) : (killHalfTurnSign j) ^ 2 = 1 := by
  rw [killHalfTurnSign_eq_halfTurnKillSign]; exact halfTurnKillSign_sq j

lemma halfTurnLinear_sphereOmega (j : Fin 3) :
    SmoothSphereFn.halfTurnLinear (SmoothSphereFn.sphereOmega j) =
      killHalfTurnSign j • SmoothSphereFn.sphereOmega j := by
  ext c p
  fin_cases j <;>
    (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      SmoothSphereFn.halfTurnLinear_chart, SmoothSphereFn.smul_chart,
      SmoothSphereFn.sphereOmega, killHalfTurnSign, halfTurn2, normSq2]
     ring)

lemma halfTurnLinear_tangentialGradL (j : Fin 3) (f : SmoothSphereFn) :
    tangentialGradL j (SmoothSphereFn.halfTurnLinear f) =
      killHalfTurnSign j • SmoothSphereFn.halfTurnLinear (tangentialGradL j f) := by
  have hk : ∀ i : Fin 3, killL i (SmoothSphereFn.halfTurnLinear f) =
      killHalfTurnSign i • SmoothSphereFn.halfTurnLinear (killL i f) := fun i => by
    rw [halfTurnLinear_killL, killHalfTurnSign_eq_halfTurnKillSign]
  have ho : ∀ i : Fin 3, SmoothSphereFn.sphereOmega i =
      killHalfTurnSign i • SmoothSphereFn.halfTurnLinear (SmoothSphereFn.sphereOmega i) := fun i => by
    rw [halfTurnLinear_sphereOmega, smul_smul, ← sq, killHalfTurnSign_sq, one_smul]
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, tangentialGradL_0, hk 2, hk 1]
    nth_rw 1 [ho 1, ho 2]
    ext c p
    simp only [killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      map_sub, SmoothSphereFn.halfTurnLinear_mul]; ring
  · simp only [Fin.mk_one, Fin.isValue, tangentialGradL_1, hk 0, hk 2]
    nth_rw 1 [ho 2, ho 0]
    ext c p
    simp only [killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      map_sub, SmoothSphereFn.halfTurnLinear_mul]; ring
  · simp only [Fin.reduceFinMk, Fin.isValue, tangentialGradL_2, hk 1, hk 0]
    nth_rw 1 [ho 0, ho 1]
    ext c p
    simp only [killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
      map_sub, SmoothSphereFn.halfTurnLinear_mul]; ring

/-- Automatic `R_π`-evenness and `L²`-orthogonality to `{1, ω₂}` of `divDivKillingL S` and
`curlDivKillingL S` for any `R_π`-covariant symmetric, tangential, `γ₀`-tracefree `S`. -/
lemma divDiv_curlDiv_even_and_l2_orthog (S : Sym2KillingL)
    (hsym : ∀ a d : Fin 3, S a d = S d a)
    (htan : ∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * S a d = 0)
    (htr : ∑ a : Fin 3, S a a = 0)
    (hht : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (S a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • S a d) :
    SmoothSphereFn.halfTurnLinear (divDivKillingL S) = divDivKillingL S ∧
    SmoothSphereFn.halfTurnLinear (curlDivKillingL S) = curlDivKillingL S ∧
    sphereIntegral (divDivKillingL S) = 0 ∧
    sphereIntegral (curlDivKillingL S) = 0 ∧
    sphereIntegral (SmoothSphereFn.sphereOmega 2 * divDivKillingL S) = 0 ∧
    sphereIntegral (SmoothSphereFn.sphereOmega 2 * curlDivKillingL S) = 0 := by
  have hk_comm : ∀ (i : Fin 3) (g : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear (killL i g) =
        killHalfTurnSign i • killL i (SmoothSphereFn.halfTurnLinear g) := fun i g => by
    rw [halfTurnLinear_killL, ← killHalfTurnSign_eq_halfTurnKillSign, smul_smul,
        ← sq, killHalfTurnSign_sq, one_smul]
  have hd_comm : ∀ (i : Fin 3) (g : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear (tangentialGradL i g) =
        killHalfTurnSign i • tangentialGradL i (SmoothSphereFn.halfTurnLinear g) := fun i g => by
    rw [halfTurnLinear_tangentialGradL, smul_smul, ← sq, killHalfTurnSign_sq, one_smul]
  obtain ⟨k00, k01, k02, k10, k11, k12, k20, k21, k22⟩ := killL_sphereOmega
  let V : Fin 3 → SmoothSphereFn := fun a => ∑ d : Fin 3, killL d (S a d)
  have hV_tan : ∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a = 0 :=
    sum_sphereOmega_div_symm_tangential S hsym htan
  have hV_ht : ∀ a : Fin 3, SmoothSphereFn.halfTurnLinear (V a) =
      killHalfTurnSign a • V a := fun a => by
    dsimp only [V]; rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [hk_comm d (S a d), hht a d, map_smul, smul_smul]
    congr 1
    have hsq := killHalfTurnSign_sq d
    linear_combination (killHalfTurnSign a) * hsq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · change SmoothSphereFn.halfTurnLinear (∑ a : Fin 3, killL a (V a)) = ∑ a : Fin 3, killL a (V a)
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hk_comm a (V a), hV_ht a, map_smul, smul_smul, ← sq, killHalfTurnSign_sq, one_smul]
  · change SmoothSphereFn.halfTurnLinear (-∑ a : Fin 3, tangentialGradL a (V a)) =
      -∑ a : Fin 3, tangentialGradL a (V a)
    rw [map_neg, neg_inj, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hd_comm a (V a), hV_ht a, map_smul, smul_smul, ← sq, killHalfTurnSign_sq, one_smul]
  · change sphereIntegralLM (∑ a : Fin 3, killL a (V a)) = 0
    rw [map_sum]
    exact Finset.sum_eq_zero fun a _ => sphereIntegral_killL_eq_zero a (V a)
  · have hcurl_id : curlDivKillingL S =
        -((killL 2 (SmoothSphereFn.sphereOmega 1 * V 0) -
           killL 1 (SmoothSphereFn.sphereOmega 2 * V 0)) +
          (killL 0 (SmoothSphereFn.sphereOmega 2 * V 1) -
           killL 2 (SmoothSphereFn.sphereOmega 0 * V 1)) +
          (killL 1 (SmoothSphereFn.sphereOmega 0 * V 2) -
           killL 0 (SmoothSphereFn.sphereOmega 1 * V 2)) -
          (2 : ℝ) • (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a)) := by
      unfold curlDivKillingL
      change -(∑ a : Fin 3, tangentialGradL a (V a)) = _
      simp only [Fin.sum_univ_three, tangentialGradL_0, tangentialGradL_1, tangentialGradL_2,
        killL_mul, k01, k02, k10, k12, k20, k21]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart]
      ring
    rw [hcurl_id, hV_tan, smul_zero, sub_zero]
    change sphereIntegralLM _ = 0
    simp only [map_neg, map_add, map_sub, sphereIntegralLM_apply,
      sphereIntegral_killL_eq_zero]
    ring
  · -- `∫ ω₂ * divDivKillingL S = 0`:
    have hibp1 :
        sphereIntegral (SmoothSphereFn.sphereOmega 2 * divDivKillingL S) =
          sphereIntegral (SmoothSphereFn.sphereOmega 0 * V 1 -
            SmoothSphereFn.sphereOmega 1 * V 0) := by
      have hexp : SmoothSphereFn.sphereOmega 2 * divDivKillingL S =
          SmoothSphereFn.sphereOmega 2 * killL 0 (V 0) +
          SmoothSphereFn.sphereOmega 2 * killL 1 (V 1) +
          SmoothSphereFn.sphereOmega 2 * killL 2 (V 2) := by
        change SmoothSphereFn.sphereOmega 2 * (∑ a : Fin 3, killL a (V a)) = _
        simp only [Fin.sum_univ_three]; ring
      have e0 := sphereIntegral_killL_mul 0 (V 0) (SmoothSphereFn.sphereOmega 2)
      have e1 := sphereIntegral_killL_mul 1 (V 1) (SmoothSphereFn.sphereOmega 2)
      have e2 := sphereIntegral_killL_mul 2 (V 2) (SmoothSphereFn.sphereOmega 2)
      rw [k02] at e0; rw [k12] at e1
      rw [k22, mul_zero] at e2
      have h0_int : sphereIntegral (0 : SmoothSphereFn) = 0 := map_zero sphereIntegralLM
      rw [h0_int, neg_zero] at e2
      rw [mul_comm (killL 0 (V 0)), mul_comm (V 0)] at e0
      rw [mul_comm (killL 1 (V 1)), mul_comm (V 1), neg_mul] at e1
      rw [mul_comm (killL 2 (V 2))] at e2
      have hlin1 := map_add sphereIntegralLM
        (SmoothSphereFn.sphereOmega 2 * killL 0 (V 0) +
          SmoothSphereFn.sphereOmega 2 * killL 1 (V 1))
        (SmoothSphereFn.sphereOmega 2 * killL 2 (V 2))
      have hlin2 := map_add sphereIntegralLM
        (SmoothSphereFn.sphereOmega 2 * killL 0 (V 0))
        (SmoothSphereFn.sphereOmega 2 * killL 1 (V 1))
      have hlin3 := map_sub sphereIntegralLM
        (SmoothSphereFn.sphereOmega 0 * V 1) (SmoothSphereFn.sphereOmega 1 * V 0)
      have hneg := map_neg sphereIntegralLM (SmoothSphereFn.sphereOmega 0 * V 1)
      simp only [sphereIntegralLM_apply] at hlin1 hlin2 hlin3 hneg
      rw [hexp]; linarith
    rw [hibp1]
    have hexp2 :
        SmoothSphereFn.sphereOmega 0 * V 1 - SmoothSphereFn.sphereOmega 1 * V 0 =
        (killL 0 (SmoothSphereFn.sphereOmega 0 * S 1 0) +
         killL 1 (SmoothSphereFn.sphereOmega 0 * S 1 1) +
         killL 2 (SmoothSphereFn.sphereOmega 0 * S 1 2)) -
        (killL 0 (SmoothSphereFn.sphereOmega 1 * S 0 0) +
         killL 1 (SmoothSphereFn.sphereOmega 1 * S 0 1) +
         killL 2 (SmoothSphereFn.sphereOmega 1 * S 0 2)) -
        (SmoothSphereFn.sphereOmega 2 * (∑ a : Fin 3, S a a) -
         (∑ d : Fin 3, SmoothSphereFn.sphereOmega d * S 2 d)) := by
      dsimp only [V]
      simp only [Fin.sum_univ_three, killL_mul, k00, k10, k20, k01, k11, k21,
        hsym 1 0, hsym 2 0, hsym 2 1]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.zero_chart]
      ring
    rw [hexp2, htr, htan 2, mul_zero, sub_self, sub_zero]
    change sphereIntegralLM _ = 0
    simp only [map_sub, map_add, sphereIntegralLM_apply, sphereIntegral_killL_eq_zero]
    ring
  · -- `∫ ω₂ * curlDivKillingL S = 0`:
    have hexp_c :
        SmoothSphereFn.sphereOmega 2 * curlDivKillingL S =
        -(killL 2 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 1 * V 0) -
          killL 1 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 2 * V 0) +
          killL 0 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 2 * V 1) -
          killL 2 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 0 * V 1) +
          killL 1 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 0 * V 2) -
          killL 0 (SmoothSphereFn.sphereOmega 2 * SmoothSphereFn.sphereOmega 1 * V 2)) +
        ((3 : ℝ) • SmoothSphereFn.sphereOmega 2 *
          (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * V a) -
         (∑ a : Fin 3, SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega a) * V 2) := by
      unfold curlDivKillingL
      change SmoothSphereFn.sphereOmega 2 * -(∑ a : Fin 3, tangentialGradL a (V a)) = _
      simp only [Fin.sum_univ_three, tangentialGradL_0, tangentialGradL_1, tangentialGradL_2,
        killL_mul, k00, k01, k02, k10, k11, k12, k20, k21, k22]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.neg_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.zero_chart]
      ring
    rw [hexp_c, hV_tan, sum_sphereOmega_sq_eq_one, mul_zero, one_mul, zero_sub]
    dsimp only [V]
    change sphereIntegralLM _ = 0
    simp only [Fin.sum_univ_three, map_add, map_sub, map_neg, sphereIntegralLM_apply,
      sphereIntegral_killL_eq_zero]
    ring

lemma eq_zero_of_evenRetract_smooth {r : ℕ} {g : SmoothSphereFn}
    (hev : SmoothSphereFn.halfTurnLinear g = g)
    (h0 : evenRetractCLM r (smoothToSphereH r g) = 0) :
    g = 0 := by
  let ue : SphereEvenH r := ⟨smoothToSphereH r g,
    (mem_sphereEvenSubmodule_iff r _).mpr (by rw [halfTurnCLM_smooth, hev])⟩
  have heq : evenRetractCLM r (smoothToSphereH r g) = ue := evenRetractCLM_subtype ue
  rw [heq] at h0
  exact smoothToSphereH_injective r (congrArg Subtype.val h0)

lemma eq_zero_of_retractEvenL2_smooth {g : SmoothSphereFn}
    (hev : SmoothSphereFn.halfTurnLinear g = g)
    (h1 : sphereIntegral g = 0)
    (h2 : sphereIntegral (SmoothSphereFn.sphereOmega 2 * g) = 0)
    (h0 : retractEvenL2CLM 0 (evenRetractCLM 0 (smoothToSphereH 0 g)) = 0) :
    g = 0 := by
  let ue : SphereEvenH 0 := ⟨smoothToSphereH 0 g,
    (mem_sphereEvenSubmodule_iff 0 _).mpr (by rw [halfTurnCLM_smooth, hev])⟩
  have heq1 : evenRetractCLM 0 (smoothToSphereH 0 g) = ue := evenRetractCLM_subtype ue
  let ul : SphereEvenL2H 0 := ⟨ue, (mem_sphereEvenL2Submodule_iff 0 ue).mpr
    ⟨by change l2PairOneCLM 0 (smoothToSphereH 0 g) = 0; rw [l2PairOneCLM_smooth]; exact h1,
     by change l2PairOmega2CLM 0 (smoothToSphereH 0 g) = 0; rw [l2PairOmega2CLM_smooth]; exact h2⟩⟩
  have heq2 : retractEvenL2CLM 0 ue = ul := retractEvenL2CLM_subtype ul
  rw [heq1, heq2] at h0
  exact smoothToSphereH_injective 0 (congrArg (fun z : SphereEvenL2H 0 => z.1.1) h0)

/-- Any `R_π`-covariant symmetric, tangential, `γ₀`-tracefree `S : Sym2KillingL` whose projected
`divDivKillingH 0` and `curlDivKillingH 0` outputs vanish in `SphereEvenL2H 0` is identically zero. -/
lemma eq_zero_of_retractEvenL2_divDiv_curlDiv_eq_zero (S : Sym2KillingL)
    (hsym : ∀ a d : Fin 3, S a d = S d a)
    (htan : ∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * S a d = 0)
    (htr : ∑ a : Fin 3, S a a = 0)
    (hht : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (S a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • S a d)
    (hdiv : retractEvenL2CLM 0 (evenRetractCLM 0
      (divDivKillingH 0 (smoothToSym2KillingH (0 + 2) S))) = 0)
    (hcurl : retractEvenL2CLM 0 (evenRetractCLM 0
      (curlDivKillingH 0 (smoothToSym2KillingH (0 + 2) S))) = 0) :
    ∀ a d : Fin 3, S a d = 0 := by
  obtain ⟨hev1, hev2, hi1, hc1, hi2, hc2⟩ :=
    divDiv_curlDiv_even_and_l2_orthog S hsym htan htr hht
  have hd_sm : divDivKillingH 0 (smoothToSym2KillingH (0 + 2) S) = smoothToSphereH 0 (divDivKillingL S) :=
    divDivKillingH_smooth 0 S
  have hc_sm : curlDivKillingH 0 (smoothToSym2KillingH (0 + 2) S) = smoothToSphereH 0 (curlDivKillingL S) :=
    curlDivKillingH_smooth 0 S
  rw [hd_sm] at hdiv
  rw [hc_sm] at hcurl
  exact eq_zero_of_divDiv_curlDiv_eq_zero S hsym htan htr
    (eq_zero_of_retractEvenL2_smooth hev1 hi1 hi2 hdiv)
    (eq_zero_of_retractEvenL2_smooth hev2 hc1 hc2 hcurl)

/-- Smooth round-`S²` spin-2 synthesis `(f₁, f₂) ↦ S(f₁) + (*S)(f₂)`. -/
def roundSpin2SynthSmooth (f₁ f₂ : SmoothSphereFn) : Sym2KillingL :=
  fun a d => tracefreeHessL a d f₁ + dualTracefreeHessL a d f₂

lemma roundSpin2SynthH_smooth (r : ℕ) (f₁ f₂ : SmoothSphereFn) :
    roundSpin2SynthH r (smoothToSphereH (r + 2) f₁, smoothToSphereH (r + 2) f₂) =
      smoothToSym2KillingH r (roundSpin2SynthSmooth f₁ f₂) := by
  ext a d
  simp [roundSpin2SynthH, roundSpin2SynthSmooth, smoothToSym2KillingH, smoothToSphereH_add]

lemma roundSpin2SynthSmooth_props (f₁ f₂ : SmoothSphereFn)
    (hf₁ : SmoothSphereFn.halfTurnLinear f₁ = f₁)
    (hf₂ : SmoothSphereFn.halfTurnLinear f₂ = f₂) :
    let W₀ := roundSpin2SynthSmooth f₁ f₂
    (∀ a d : Fin 3, W₀ a d = W₀ d a) ∧
    (∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * W₀ a d = 0) ∧
    (∑ a : Fin 3, W₀ a a = 0) ∧
    (∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (W₀ a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • W₀ a d) ∧
    (∀ (c : Bool) (d e : Fin 3) (q : Pt2),
      let W22 := fun q' => (1 / 2 : ℝ) *
        (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
         planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
      let W23 := planar23OfKilling c (fun a m => (W₀ a m).chart c)
      (W₀ d e).chart c q =
        killingChartOfPlanar c W22 W23 (fun q' => -W22 q') d e q) := by
  intro W₀
  have hsym : ∀ a d : Fin 3, W₀ a d = W₀ d a := fun a d => by
    dsimp [W₀, roundSpin2SynthSmooth]
    rw [tracefreeHessL_symm a d f₁, dualTracefreeHessL_symm a d f₂]
  have htan : ∀ a : Fin 3, ∑ d : Fin 3, SmoothSphereFn.sphereOmega d * W₀ a d = 0 := fun a => by
    have hrew : (∑ d : Fin 3, SmoothSphereFn.sphereOmega d * W₀ a d) =
        (∑ d : Fin 3, SmoothSphereFn.sphereOmega d * tracefreeHessL d a f₁) +
        (∑ d : Fin 3, SmoothSphereFn.sphereOmega d * dualTracefreeHessL d a f₂) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d _ => ?_
      dsimp [W₀, roundSpin2SynthSmooth]
      rw [tracefreeHessL_symm a d f₁, dualTracefreeHessL_symm a d f₂, mul_add]
    rw [hrew, sum_sphereOmega_tracefreeHessL a f₁, sum_sphereOmega_dualTracefreeHessL a f₂, add_zero]
  have htr : ∑ a : Fin 3, W₀ a a = 0 := by
    dsimp [W₀, roundSpin2SynthSmooth]
    rw [Finset.sum_add_distrib, sum_tracefreeHessL_diag f₁, sum_dualTracefreeHessL_diag f₂, add_zero]
  have hk_comm : ∀ (i : Fin 3) (g : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear (killL i g) =
        killHalfTurnSign i • killL i (SmoothSphereFn.halfTurnLinear g) := fun i g => by
    rw [halfTurnLinear_killL, ← killHalfTurnSign_eq_halfTurnKillSign, smul_smul,
        ← sq, killHalfTurnSign_sq, one_smul]
  have hth_ht : ∀ (g : SmoothSphereFn), SmoothSphereFn.halfTurnLinear g = g →
      ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (tracefreeHessL a d g) =
        (killHalfTurnSign a * killHalfTurnSign d) • tracefreeHessL a d g := by
    intro g hg a d
    have hlap : SmoothSphereFn.halfTurnLinear (sphereLap g) = sphereLap g := by
      rw [← halfTurnLinear_sphereLap, hg]
    have h1 : SmoothSphereFn.halfTurnLinear (killL a (killL d g)) =
        (killHalfTurnSign a * killHalfTurnSign d) • killL a (killL d g) := by
      rw [hk_comm a _, hk_comm d g, hg, map_smul, smul_smul]
    have h2 : SmoothSphereFn.halfTurnLinear (killL d (killL a g)) =
        (killHalfTurnSign a * killHalfTurnSign d) • killL d (killL a g) := by
      rw [hk_comm d _, hk_comm a g, hg, map_smul, smul_smul, mul_comm (killHalfTurnSign d)]
    have htg : ∀ i : Fin 3, SmoothSphereFn.halfTurnLinear (tangentialGradL i g) =
        killHalfTurnSign i • tangentialGradL i g := fun i => by
      have h := halfTurnLinear_tangentialGradL i g
      rw [hg] at h
      have h' : killHalfTurnSign i • tangentialGradL i g =
          killHalfTurnSign i • (killHalfTurnSign i •
            SmoothSphereFn.halfTurnLinear (tangentialGradL i g)) :=
        congrArg (fun z => killHalfTurnSign i • z) h
      rw [smul_smul, ← sq, killHalfTurnSign_sq, one_smul] at h'
      exact h'.symm
    have h1_ht : SmoothSphereFn.halfTurnLinear (1 : SmoothSphereFn) = 1 := by
      ext c p; rfl
    have hexp : tracefreeHessL a d g =
        (1 / 2 : ℝ) • (killL a (killL d g) + killL d (killL a g)) -
          (1 / 2 : ℝ) • (((if a = d then (1 : SmoothSphereFn) else 0) -
            SmoothSphereFn.sphereOmega a * SmoothSphereFn.sphereOmega d) * sphereLap g) +
          (1 / 2 : ℝ) • (SmoothSphereFn.sphereOmega a * tangentialGradL d g +
            SmoothSphereFn.sphereOmega d * tangentialGradL a g) := by
      unfold tracefreeHessL
      simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.comp_apply, LinearMap.mulLeft_apply]
    rw [hexp]
    simp only [map_add, map_sub, map_smul, SmoothSphereFn.halfTurnLinear_mul,
      halfTurnLinear_sphereOmega, h1, h2, hlap, htg a, htg d]
    by_cases had : a = d
    · subst had
      have ha : killHalfTurnSign a = -1 ∨ killHalfTurnSign a = 1 := by
        fin_cases a <;> simp [killHalfTurnSign]
      simp only [↓reduceIte, h1_ht]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.one_chart]
      rcases ha with ha | ha <;> (rw [ha]; ring)
    · simp only [had, ↓reduceIte, map_zero]
      ext c p
      simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart,
        SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart, SmoothSphereFn.zero_chart]
      ring
  have hdth_ht : ∀ (g : SmoothSphereFn), SmoothSphereFn.halfTurnLinear g = g →
      ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (dualTracefreeHessL a d g) =
        (killHalfTurnSign a * killHalfTurnSign d) • dualTracefreeHessL a d g := by
    intro g hg a d
    have ht := hth_ht g hg
    have ha : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    rcases ha with rfl | rfl | rfl
    · rw [dualTracefreeHessL_0, map_sub, SmoothSphereFn.halfTurnLinear_mul,
          SmoothSphereFn.halfTurnLinear_mul, halfTurnLinear_sphereOmega, halfTurnLinear_sphereOmega,
          ht 1 d, ht 2 d]
      ext c p
      simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
        killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    · rw [dualTracefreeHessL_1, map_sub, SmoothSphereFn.halfTurnLinear_mul,
          SmoothSphereFn.halfTurnLinear_mul, halfTurnLinear_sphereOmega, halfTurnLinear_sphereOmega,
          ht 2 d, ht 0 d]
      ext c p
      simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
        killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
    · rw [dualTracefreeHessL_2, map_sub, SmoothSphereFn.halfTurnLinear_mul,
          SmoothSphereFn.halfTurnLinear_mul, halfTurnLinear_sphereOmega, halfTurnLinear_sphereOmega,
          ht 0 d, ht 1 d]
      ext c p
      simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart,
        killHalfTurnSign, Fin.isValue, Fin.reduceEq, ↓reduceIte]; ring
  refine ⟨hsym, htan, htr, fun a d => ?_, fun c d e q => ?_⟩
  · dsimp [W₀, roundSpin2SynthSmooth]
    rw [map_add, hth_ht f₁ hf₁ a d, hdth_ht f₂ hf₂ a d, ← smul_add]
  · have hfix := congrFun (congrArg DFunLike.coe (roundTanTracefreeCLM_comp_roundSpin2SynthH 0))
      (smoothToSphereH 2 f₁, smoothToSphereH 2 f₂)
    dsimp only [ContinuousLinearMap.comp_apply] at hfix
    rw [roundSpin2SynthH_smooth 0 f₁ f₂] at hfix
    have hfix_d := congrFun hfix d
    have hfix_de := congrFun hfix_d e
    simp only [roundTanTracefreeCLM, mkSym2KillingCLM_apply, _root_.sum_apply,
      ContinuousLinearMap.comp_apply, projKillingMatCLM_apply, smoothToSym2KillingH,
      mulSmoothCLM_smooth] at hfix_de
    have hsum_sm : (∑ a : Fin 3, ∑ m : Fin 3,
        smoothToSphereH 0 (roundTanTracefreeWeight d e a m * W₀ a m)) =
        smoothToSphereH 0 (∑ a : Fin 3, ∑ m : Fin 3, roundTanTracefreeWeight d e a m * W₀ a m) := by
      change (∑ a : Fin 3, ∑ m : Fin 3, smoothToSphereHLM 0 _) = smoothToSphereHLM 0 _
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ => (map_sum (smoothToSphereHLM 0) _ _).symm
    rw [hsum_sm] at hfix_de
    have hfn := smoothToSphereH_injective 0 hfix_de
    have hq := congrFun (congrArg (fun g => g.chart c) hfn) q
    rw [← hq, SmoothSphereFn.sum_chart]
    simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, roundTanTracefreeWeight_chart_eq]
    obtain ⟨es0, es1, es2⟩ := sym2KillingL_eq_sum_single W₀ c q
    unfold killingChartOfPlanar slotTf22 slotTf23
    dsimp only
    rw [es0, es1, es2]
    simp only [Fin.sum_univ_three]; ring

/-- Smooth uniformization pullbacks `unifPullSym2Smooth` and `unifPullScalarSmooth`. -/
def unifPullSym2Smooth (b : ℝ) (W : Sym2KillingL) : Sym2KillingL :=
  fun d e => ∑ a : Fin 3, ∑ m : Fin 3,
    (thetaConfInvSmooth b * thetaPullMatSmooth b d a * thetaPullMatSmooth b e m) *
      thetaPullSmooth b (W a m)

def unifPullScalarSmooth (b : ℝ) (g₀ : SmoothSphereFn) : SmoothSphereFn :=
  (-1 / 2 : ℝ) • ((thetaConfInvSmooth b * thetaConfInvSmooth b) * thetaPullSmooth b g₀)

lemma unifPullSym2CLM_smooth (b : ℝ) (hb : |b| < 1) (r : ℕ) (W : Sym2KillingL) :
    unifPullSym2CLM b hb r (smoothToSym2KillingH r W) =
      smoothToSym2KillingH r (unifPullSym2Smooth b W) := by
  ext d e
  unfold unifPullSym2CLM unifPullSym2Smooth
  simp only [mkSym2KillingCLM_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
    projKillingMatCLM_apply, smoothToSym2KillingH, thetaPullbackCLM_smooth, mulSmoothCLM_smooth]
  change (∑ a : Fin 3, ∑ m : Fin 3, smoothToSphereHLM r _) = smoothToSphereHLM r _
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => (map_sum (smoothToSphereHLM r) _ _).symm

lemma unifPullScalarCLM_smooth (b : ℝ) (hb : |b| < 1) (r : ℕ) (g₀ : SmoothSphereFn) :
    unifPullScalarCLM b hb r (smoothToSphereH r g₀) =
      smoothToSphereH r (unifPullScalarSmooth b g₀) := by
  unfold unifPullScalarCLM unifPullScalarSmooth
  simp [thetaPullbackCLM_smooth, mulSmoothCLM_smooth, smoothToSphereH_smul, thetaPullSmooth]

lemma halfTurnLinear_thetaPullSmooth (b : ℝ) (g : SmoothSphereFn) :
    SmoothSphereFn.halfTurnLinear (thetaPullSmooth b g) =
      thetaPullSmooth b (SmoothSphereFn.halfTurnLinear g) := by
  ext c p
  change g.chart c (thetaFwd b (halfTurn2 p)) = g.chart c (halfTurn2 (thetaFwd b p))
  rw [thetaFwd_halfTurn2]

lemma halfTurnLinear_unifPullSym2Smooth (b : ℝ) (W : Sym2KillingL)
    (hht : ∀ a m : Fin 3, SmoothSphereFn.halfTurnLinear (W a m) =
      (killHalfTurnSign a * killHalfTurnSign m) • W a m) :
    ∀ d e : Fin 3, SmoothSphereFn.halfTurnLinear (unifPullSym2Smooth b W d e) =
      (killHalfTurnSign d * killHalfTurnSign e) • unifPullSym2Smooth b W d e := by
  intro d e
  unfold unifPullSym2Smooth
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  have htp : thetaPullSmooth b ((killHalfTurnSign a * killHalfTurnSign m) • W a m) =
      (killHalfTurnSign a * killHalfTurnSign m) • thetaPullSmooth b (W a m) := by
    ext c p; rfl
  simp only [SmoothSphereFn.halfTurnLinear_mul, halfTurnLinear_thetaConfInvSmooth,
    halfTurnLinear_thetaPullMatSmooth, halfTurnLinear_thetaPullSmooth, hht a m, htp]
  ext c p
  simp only [SmoothSphereFn.mul_chart, SmoothSphereFn.smul_chart]
  have hsa := killHalfTurnSign_sq a
  have hsm := killHalfTurnSign_sq m
  linear_combination
    (killHalfTurnSign d * killHalfTurnSign e * killHalfTurnSign m ^ 2 *
      (thetaConfInvSmooth b).chart c p * (thetaPullMatSmooth b d a).chart c p *
      (thetaPullMatSmooth b e m).chart c p * (thetaPullSmooth b (W a m)).chart c p) * hsa +
    (killHalfTurnSign d * killHalfTurnSign e *
      (thetaConfInvSmooth b).chart c p * (thetaPullMatSmooth b d a).chart c p *
      (thetaPullMatSmooth b e m).chart c p * (thetaPullSmooth b (W a m)).chart c p) * hsm

lemma halfTurnLinear_unifPullScalarSmooth (b : ℝ) (g₀ : SmoothSphereFn)
    (hg₀ : SmoothSphereFn.halfTurnLinear g₀ = g₀) :
    SmoothSphereFn.halfTurnLinear (unifPullScalarSmooth b g₀) = unifPullScalarSmooth b g₀ := by
  unfold unifPullScalarSmooth
  rw [map_smul, SmoothSphereFn.halfTurnLinear_mul, SmoothSphereFn.halfTurnLinear_mul,
      halfTurnLinear_thetaConfInvSmooth, halfTurnLinear_thetaPullSmooth, hg₀]

/-- Explicit planar representation, `g_ℋ(b)`-tracefreeness, and injectivity of `unifPullSym2Smooth b W₀`
for `W₀ = roundSpin2SynthSmooth f₁ f₂`. -/
lemma planar_unifPullSym2Smooth_tracefree_and_inj (b : ℝ) (hb : |b| < 1)
    (f₁ f₂ : SmoothSphereFn)
    (hf₁ : SmoothSphereFn.halfTurnLinear f₁ = f₁)
    (hf₂ : SmoothSphereFn.halfTurnLinear f₂ = f₂) :
    let W₀ := roundSpin2SynthSmooth f₁ f₂
    let H := unifPullSym2Smooth b W₀
    let H22 := fun c => planar22OfKilling c (fun a d => (H a d).chart c)
    let H23 := fun c => planar23OfKilling c (fun a d => (H a d).chart c)
    let H33 := fun c => planar33OfKilling c (fun a d => (H a d).chart c)
    (∀ (c : Bool) (p : Pt2),
      H22 c (halfTurn2 p) = H22 c p ∧
      H23 c (halfTurn2 p) = H23 c p ∧
      H33 c (halfTurn2 p) = H33 c p) ∧
    (∀ (c : Bool) (p : Pt2),
      unitKerrHorInv22 b p * H22 c p + 2 * unitKerrHorInv23 b p * H23 c p +
        unitKerrHorInv33 b p * H33 c p = 0) ∧
    ((∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
        H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0) →
      ∀ a d : Fin 3, W₀ a d = 0) := by
  intro W₀ H H22 H23 H33
  obtain ⟨_, _, _, hW_ht, hW_ch⟩ := roundSpin2SynthSmooth_props f₁ f₂ hf₁ hf₂
  have hH_ht := halfTurnLinear_unifPullSym2Smooth b W₀ hW_ht
  let W22 : Bool → Pt2 → ℝ := fun c q' =>
    (1 / 2 : ℝ) *
      (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
       planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
  let W23 : Bool → Pt2 → ℝ := fun c => planar23OfKilling c (fun a m => (W₀ a m).chart c)
  have hH_chart : ∀ (c : Bool) (d e : Fin 3) (p : Pt2),
      (H d e).chart c p =
        let q := thetaFwd b p
        let J11 := dThetaFwd11 b p
        let J12 := dThetaFwd12 b p
        let J22 := dThetaFwd22 b p
        killingChartOfPlanar c
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 ^ 2 * W22 c q + 2 * J11 * J12 * W23 c q - J12 ^ 2 * W22 c q))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 * J12 * W22 c q + (J11 * J22 + J12 ^ 2) * W23 c q - J12 * J22 * W22 c q))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J12 ^ 2 * W22 c q + 2 * J12 * J22 * W23 c q - J22 ^ 2 * W22 c q))
          d e p := by
    intro c d e p
    have hinv_c : (thetaConfInvSmooth b).chart c p = (thetaConfFactor b p)⁻¹ := rfl
    have hpull_c : ∀ i j : Fin 3, (thetaPullMatSmooth b i j).chart c p = thetaPullMatChart b i j c p :=
      fun _ _ => rfl
    have hW_at_q : ∀ a m : Fin 3, (W₀ a m).chart c (thetaFwd b p) =
        killingChartOfPlanar c (W22 c) (W23 c) (fun q' => -W22 c q') a m (thetaFwd b p) :=
      fun a m => hW_ch c a m (thetaFwd b p)
    have hsum_eq :
        (H d e).chart c p =
          (thetaConfFactor b p)⁻¹ *
            ∑ a : Fin 3, ∑ m : Fin 3,
              thetaPullMatChart b d a c p * thetaPullMatChart b e m c p *
                killingChartOfPlanar c (W22 c) (W23 c) (fun q' => -W22 c q') a m (thetaFwd b p) := by
      dsimp [H]; unfold unifPullSym2Smooth
      simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, thetaPullSmooth_chart,
        hinv_c, hpull_c, hW_at_q]
      simp only [Fin.sum_univ_three]; ring
    rw [hsum_eq, sum_thetaPullMat_killingChartOfPlanar]
    unfold killingChartOfPlanar; dsimp only; ring
  have hH_planar : ∀ (c : Bool) (p : Pt2),
      let q := thetaFwd b p
      let J11 := dThetaFwd11 b p
      let J12 := dThetaFwd12 b p
      let J22 := dThetaFwd22 b p
      H22 c p = (thetaConfFactor b p)⁻¹ *
        (J11 ^ 2 * W22 c q + 2 * J11 * J12 * W23 c q - J12 ^ 2 * W22 c q) ∧
      H23 c p = (thetaConfFactor b p)⁻¹ *
        (J11 * J12 * W22 c q + (J11 * J22 + J12 ^ 2) * W23 c q - J12 * J22 * W22 c q) ∧
      H33 c p = (thetaConfFactor b p)⁻¹ *
        (J12 ^ 2 * W22 c q + 2 * J12 * J22 * W23 c q - J22 ^ 2 * W22 c q) := by
    intro c p
    have hp := planarOfKilling_killingChartOfPlanar c
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd11 b p) ^ 2 * W22 c (thetaFwd b p) +
         2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 c (thetaFwd b p) -
         (dThetaFwd12 b p) ^ 2 * W22 c (thetaFwd b p)))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        (dThetaFwd11 b p * dThetaFwd12 b p * W22 c (thetaFwd b p) +
         (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 c (thetaFwd b p) -
         dThetaFwd12 b p * dThetaFwd22 b p * W22 c (thetaFwd b p)))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd12 b p) ^ 2 * W22 c (thetaFwd b p) +
         2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 c (thetaFwd b p) -
         (dThetaFwd22 b p) ^ 2 * W22 c (thetaFwd b p))) p
    dsimp [H22, H23, H33]
    unfold planar22OfKilling planar23OfKilling planar33OfKilling at hp ⊢
    simp_rw [hH_chart c _ _ p]
    exact hp
  refine ⟨fun c p => planarOfKilling_halfTurn2 c H hH_ht p, fun c p => ?_, fun hzero => ?_⟩
  · obtain ⟨e0, e1, e2⟩ := hH_planar c p
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    rw [e0, e1, e2]
    unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
    rw [hg22, hg23, hg33, hgdet]
    field_simp [hΦ, hγq, hdet]
    unfold dThetaFwdDet; ring
  · have hH_zero : ∀ d e : Fin 3, H d e = 0 := by
      intro d e
      refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
      obtain ⟨e0, e1, e2⟩ := hH_planar c p
      obtain ⟨z0, z1, z2⟩ := hzero c p hp
      rw [hH_chart c d e p]
      dsimp only
      rw [← e0, ← e1, ← e2, z0, z1, z2]
      unfold killingChartOfPlanar; rw [SmoothSphereFn.zero_chart]; ring
    intro a d
    ext c q
    rw [hW_ch c a d q, SmoothSphereFn.zero_chart]
    let p := thetaInv b q
    have hpq : thetaFwd b p = q := thetaFwd_thetaInv hb q
    have hHp : H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0 := by
      dsimp [H22, H23, H33]
      simp [hH_zero, planar22OfKilling, planar23OfKilling, planar33OfKilling]
    obtain ⟨e0, e1, e2⟩ := hH_planar c p
    rw [hpq, hHp.1] at e0
    rw [hpq, hHp.2.1] at e1
    rw [hpq, hHp.2.2] at e2
    have hΦ : (thetaConfFactor b p)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (thetaConfFactor_pos b p))
    have m0 : (dThetaFwd11 b p) ^ 2 * W22 c q + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 c q -
        (dThetaFwd12 b p) ^ 2 * W22 c q = 0 := (mul_eq_zero.mp e0.symm).resolve_left hΦ
    have m1 : dThetaFwd11 b p * dThetaFwd12 b p * W22 c q +
        (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 c q -
        dThetaFwd12 b p * dThetaFwd22 b p * W22 c q = 0 := (mul_eq_zero.mp e1.symm).resolve_left hΦ
    have m2 : (dThetaFwd12 b p) ^ 2 * W22 c q + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 c q -
        (dThetaFwd22 b p) ^ 2 * W22 c q = 0 := (mul_eq_zero.mp e2.symm).resolve_left hΦ
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    have hdet2 : (dThetaFwdDet b p) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    have hw22 : W22 c q = 0 := by
      apply mul_left_cancel₀ hdet2
      rw [mul_zero]
      unfold dThetaFwdDet
      linear_combination
        ((dThetaFwd22 b p) ^ 2) * m0 -
        (2 * dThetaFwd22 b p * dThetaFwd12 b p) * m1 +
        ((dThetaFwd12 b p) ^ 2) * m2
    have hw23 : W23 c q = 0 := by
      apply mul_left_cancel₀ hdet2
      rw [mul_zero]
      unfold dThetaFwdDet
      linear_combination
        (-dThetaFwd12 b p * dThetaFwd22 b p) * m0 +
        (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * m1 -
        (dThetaFwd11 b p * dThetaFwd12 b p) * m2
    unfold killingChartOfPlanar
    dsimp only [W22, W23, W₀] at hw22 hw23 ⊢
    rw [hw22, hw23]; ring

lemma eq_zero_of_unifPullScalarSmooth_disk4_eq_zero (b : ℝ) (hb : |b| < 1)
    (g₀ : SmoothSphereFn)
    (hzero : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      ((2 : ℝ) • unifPullScalarSmooth b g₀).chart c p = 0) :
    g₀ = 0 := by
  have h1 : (2 : ℝ) • unifPullScalarSmooth b g₀ = 0 :=
    SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => by
      rw [hzero c p hp, SmoothSphereFn.zero_chart]
  ext c q
  let p := thetaInv b q
  have hev := congrFun (congrArg (fun g => g.chart c) h1) p
  simp only [unifPullScalarSmooth, SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart,
    thetaPullSmooth_chart, SmoothSphereFn.zero_chart, p, thetaFwd_thetaInv hb q] at hev
  have hinv_c : (thetaConfInvSmooth b).chart c p = (thetaConfFactor b p)⁻¹ := rfl
  rw [hinv_c] at hev
  have hp_ne : (thetaConfFactor b p)⁻¹ ≠ 0 := inv_ne_zero (ne_of_gt (thetaConfFactor_pos b p))
  have hrew : 2 * ((-1 / 2 : ℝ) * ((thetaConfFactor b p)⁻¹ * (thetaConfFactor b p)⁻¹ * g₀.chart c q)) =
      -((thetaConfFactor b p)⁻¹ * ((thetaConfFactor b p)⁻¹ * g₀.chart c q)) := by ring
  rw [hrew, neg_eq_zero] at hev
  exact (mul_eq_zero.mp ((mul_eq_zero.mp hev).resolve_left hp_ne)).resolve_left hp_ne

/-- If `roundSpin2SynthSmooth f₁ f₂ = 0` for smooth representatives `(f₁, f₂)` of
`u₁, u₂ : SphereEvenL2H (r + 4)`, then `u₁ = 0 ∧ u₂ = 0`. -/
lemma eq_zero_of_roundSpin2SynthSmooth_eq_zero {r : ℕ}
    (u₁ u₂ : SphereEvenL2H (r + 4)) (f₁ f₂ : SmoothSphereFn)
    (hu₁ : u₁.1.1 = smoothToSphereH (r + 4) f₁)
    (hu₂ : u₂.1.1 = smoothToSphereH (r + 4) f₂)
    (hW0 : ∀ a d : Fin 3, roundSpin2SynthSmooth f₁ f₂ a d = 0) :
    u₁ = 0 ∧ u₂ = 0 := by
  have hW_H : roundSpin2SynthH (r + 2) (u₁.1.1, u₂.1.1) = 0 := by
    rw [hu₁, hu₂, roundSpin2SynthH_smooth (r + 2) f₁ f₂]
    ext a d
    simp [smoothToSym2KillingH, hW0 a d]
  have hb1 : biharmonicSpin2H r u₁.1.1 = 0 := by
    rw [← divDivKillingH_roundSpin2SynthH r u₁.1.1 u₂.1.1, hW_H, map_zero]
  have hb2 : biharmonicSpin2H r u₂.1.1 = 0 := by
    rw [← curlDivKillingH_roundSpin2SynthH r u₁.1.1 u₂.1.1, hW_H, map_zero]
  have hL1 : biharmonicSpin2L2CLM r u₁ = 0 :=
    Subtype.ext (Subtype.ext (by simpa [biharmonicSpin2L2CLM] using hb1))
  have hL2 : biharmonicSpin2L2CLM r u₂ = 0 :=
    Subtype.ext (Subtype.ext (by simpa [biharmonicSpin2L2CLM] using hb2))
  exact ⟨ker_biharmonicSpin2L2CLM r u₁ hL1, ker_biharmonicSpin2L2CLM r u₂ hL2⟩

private lemma pderiv4_one_comp_halfTurnPolar4 {f : Vec4 → ℝ} {p : Vec4}
    (hf : DifferentiableAt ℝ f (halfTurnPolar4 p)) :
    pderiv4 1 (fun w => f (halfTurnPolar4 w)) p = pderiv4 1 f (halfTurnPolar4 p) := by
  have hd_ht : DifferentiableAt ℝ halfTurnPolar4 p :=
    (contDiff_halfTurnPolar4 (r := (1 : WithTop ℕ∞))).differentiable one_ne_zero p
  have hshift : ∀ s : ℝ,
      halfTurnPolar4 (p + s • basisVec4 1) = halfTurnPolar4 p + s • basisVec4 1 := by
    intro s; ext m; fin_cases m <;> simp [halfTurnPolar4, basisVec4_apply]
  have hline : HasDerivAt (fun s : ℝ => f (halfTurnPolar4 (p + s • basisVec4 1)))
      (pderiv4 1 f (halfTurnPolar4 p)) 0 := by
    simp_rw [hshift]
    have hfd : HasFDerivAt f (fderiv ℝ f (halfTurnPolar4 p))
        (halfTurnPolar4 p + (0 : ℝ) • basisVec4 1) := by simpa using hf.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (halfTurnPolar4 p) 1 0)
  exact pderiv4_eq_of_hasDerivAt (hf.comp p hd_ht) hline

private lemma linStage_curv_halfTurn_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ)
    (heq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) δJ (halfTurnJetData4 δJ))
    (J : DoubleNullJetData4)
    (hJ_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J)
    (hJ_0 : J.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJ_sm : JetSmoothOn4 J)
    (hJ_eq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) J (halfTurnJetData4 J))
    {p : Vec4} (hp : p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) (hp0 : p 0 = 0) :
    let hp_pt := halfTurnPolar4 p
    (ricci4 (jetDoubleNullMetric4 J) p 1 2 = -ricci4 (jetDoubleNullMetric4 J) hp_pt 1 2 ∧
     ricci4 (jetDoubleNullMetric4 J) p 1 3 = -ricci4 (jetDoubleNullMetric4 J) hp_pt 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J) p 2 2 = ricci4 (jetDoubleNullMetric4 J) hp_pt 2 2 ∧
     ricci4 (jetDoubleNullMetric4 J) p 2 3 = ricci4 (jetDoubleNullMetric4 J) hp_pt 2 3 ∧
     ricci4 (jetDoubleNullMetric4 J) p 3 3 = ricci4 (jetDoubleNullMetric4 J) hp_pt 3 3) ∧
    (linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 0 1 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 0 1 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 1 2 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 1 2 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 1 3 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 0 2 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 0 2 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 0 3 =
      -linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 2 2 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 2 2 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 2 3 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 2 3 ∧
     linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) p 3 3 =
      linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) hp_pt 3 3) ∧
    (pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 2) p =
      pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 2) hp_pt ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 3) p =
      pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 2 3) hp_pt ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 3 3) p =
      pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w 3 3) hp_pt) := by
  let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
  have hWc_open : IsOpen Wc := isOpen_cylH4 _ _
  have hWc_sub : Wc ⊆ cylH4 0 2 := fun z hz =>
    ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, hz.2⟩
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun w hw => projH4_mem_cylH4.mpr hw
  obtain ⟨hU_open, hH_mem, hg_cd, hg_det, hg_symm⟩ :=
    unitKerrStage_domain_and_smooth b hb c J hJ_m hJ_0
  let U' := {y ∈ Wc ∩ jetDoubleNullDomain4 0 2 J |
    halfTurnPolar4 y ∈ jetDoubleNullDomain4 0 2 J}
  have hU'_open : IsOpen U' :=
    (hWc_open.inter hU_open).inter
      (hU_open.preimage (contDiff_halfTurnPolar4 (r := (1 : WithTop ℕ∞))).continuous)
  have hp_U' : p ∈ U' :=
    ⟨⟨hp, hH_mem p (hWc_sub hp) hp0⟩,
     hH_mem (halfTurnPolar4 p) (halfTurnPolar4_mem_cylH4.mpr (hWc_sub hp))
       (by simp [halfTurnPolar4, hp0])⟩
  have hpb₀ : ∀ y ∈ U',
      jetDoubleNullMetric4 J y =
        pullbackSym2_4 halfTurnPolar4 (jetDoubleNullMetric4 J) y := fun y hy => by
    rw [pullback_halfTurnPolar4_jetDoubleNullMetric4_eq]
    exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hWc_proj hJ_eq y hy.1.1
  have hpb₁ : ∀ y ∈ U',
      linJetMetric4 J δJ y =
        pullbackSym2_4 halfTurnPolar4 (linJetMetric4 J δJ) y := fun y hy => by
    rw [pullback_halfTurnPolar4_linJetMetric4_eq]
    have h1 := linJetMetric4_eq_on_of_jetDataEqOn4 hWc_proj J heq y hy.1.1
    have h2 : linJetMetric4 J (halfTurnJetData4 δJ) y =
        linJetMetric4 (halfTurnJetData4 J) (halfTurnJetData4 δJ) y := by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19⟩ :=
        hJ_eq (projH4 y) (hWc_proj y hy.1.1)
      ext r s
      fin_cases r <;> fin_cases s <;>
        simp only [linJetMetric4, jetBeta2, jetBeta3, jetGamma22, jetGamma23, jetGamma33,
          Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
          e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19]
    exact h1.trans h2
  have h4le : (4 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have h2le : (2 : WithTop ℕ∞) ≤ smoothOrder := WithTop.coe_le_coe.mpr le_top
  have hg_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J z r s) (jetDoubleNullDomain4 0 2 J) :=
    fun r s => ((hg_cd r s).of_le h4le).mono fun _ hw => hw.1
  have hg'_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J z r s) U' :=
    fun r s => ((hg_cd r s).of_le h4le).mono fun _ hw => hw.1.2.1
  have hh_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J δJ z r s) (jetDoubleNullDomain4 0 2 J) :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm hδJ r s).of_le h4le).mono
      fun _ hw => hw.1
  have hh'_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J δJ z r s) U' :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJ_sm hδJ r s).of_le h4le).mono
      fun _ hw => hw.1.2.1
  have hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 halfTurnPolar4 y).det := fun y _ => by
    rw [det_jacobianMat4_halfTurnPolar4]; exact isUnit_one
  have hshift0 : ∀ y : Vec4, ∀ s : ℝ,
      halfTurnPolar4 (y + s • basisVec4 0) = halfTurnPolar4 y + s • basisVec4 0 := by
    intro y s; ext m; fin_cases m <;> simp [halfTurnPolar4, basisVec4_apply]
  have hric_pb : ∀ a d : Fin 4,
      ricci4 (jetDoubleNullMetric4 J) p a d =
        ∑ r : Fin 4, ∑ s : Fin 4,
          ricci4 (jetDoubleNullMetric4 J) (halfTurnPolar4 p) r s *
            jacobianMat4 halfTurnPolar4 p r a * jacobianMat4 halfTurnPolar4 p s d := by
    intro a d
    rw [(ricci4_and_pderiv4_eq_on_open hU'_open hpb₀).1 p hp_U' a d,
        ricci4_pullback_on hU'_open hU_open (fun _ hy => hy.2)
          (contDiff_halfTurnPolar4 (r := (3 : WithTop ℕ∞))).contDiffOn
          (fun r s => ((hg_cd r s).of_le h2le).mono fun _ hw => hw.1)
          hg_symm hp_U' (hJ_unit p hp_U') (isUnit_iff_ne_zero.mpr (hg_det _ hp_U'.2)) a d]
  have hlin_pb := fun a d : Fin 4 =>
    linRicci4_and_pderiv4_zero_pullback_on hU'_open hU_open (fun _ hy => hy.2)
      (contDiff_halfTurnPolar4 (r := (4 : WithTop ℕ∞))).contDiffOn
      hJ_unit hshift0
      (fun y _ _ _ => by simp only [jacobianMat4_halfTurnPolar4])
      hg_cd4 hh_cd4 hg'_cd4 hh'_cd4 hg_symm
      (fun z _ => isSymm_linJetMetric4 J δJ z)
      hg_det (fun y hy => hg_det y hy.1.2) hpb₀ hpb₁ hp_U' a d
  have hcontract : ∀ (R : Fin 4 → Fin 4 → ℝ),
      let S := fun a d : Fin 4 =>
        ∑ r : Fin 4, ∑ s : Fin 4,
          R r s * jacobianMat4 halfTurnPolar4 p r a * jacobianMat4 halfTurnPolar4 p s d
      S 0 1 = R 0 1 ∧ S 1 2 = -R 1 2 ∧ S 1 3 = -R 1 3 ∧ S 0 2 = -R 0 2 ∧ S 0 3 = -R 0 3 ∧
      S 2 2 = R 2 2 ∧ S 2 3 = R 2 3 ∧ S 3 3 = R 3 3 := by
    intro R S
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [S]
       simp only [jacobianMat4_halfTurnPolar4 p, Fin.sum_univ_four, Fin.isValue,
         Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
         Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
       ring)
  have hc_ric := hcontract (fun r s => ricci4 (jetDoubleNullMetric4 J) (halfTurnPolar4 p) r s)
  have hc_lin := hcontract (fun r s =>
    linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) (halfTurnPolar4 p) r s)
  have hc_d0 := hcontract (fun r s =>
    pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J) (linJetMetric4 J δJ) w r s) (halfTurnPolar4 p))
  exact ⟨⟨(hric_pb 1 2).trans hc_ric.2.1, (hric_pb 1 3).trans hc_ric.2.2.1,
          (hric_pb 2 2).trans hc_ric.2.2.2.2.2.1, (hric_pb 2 3).trans hc_ric.2.2.2.2.2.2.1,
          (hric_pb 3 3).trans hc_ric.2.2.2.2.2.2.2⟩,
         ⟨(hlin_pb 0 1).1.trans hc_lin.1, (hlin_pb 1 2).1.trans hc_lin.2.1,
          (hlin_pb 1 3).1.trans hc_lin.2.2.1, (hlin_pb 0 2).1.trans hc_lin.2.2.2.1,
          (hlin_pb 0 3).1.trans hc_lin.2.2.2.2.1, (hlin_pb 2 2).1.trans hc_lin.2.2.2.2.2.1,
          (hlin_pb 2 3).1.trans hc_lin.2.2.2.2.2.2.1, (hlin_pb 3 3).1.trans hc_lin.2.2.2.2.2.2.2⟩,
         ⟨(hlin_pb 2 2).2.trans hc_d0.2.2.2.2.2.1, (hlin_pb 2 3).2.trans hc_d0.2.2.2.2.2.2.1,
          (hlin_pb 3 3).2.trans hc_d0.2.2.2.2.2.2.2⟩⟩

private lemma linStage_deriv1_halfTurn_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ)
    (heq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) δJ (halfTurnJetData4 δJ))
    {p : Vec4} (hp : p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) :
    pderiv4 1 (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) p =
      pderiv4 1 (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (halfTurnPolar4 p) ∧
    pderiv4 1 δJ.g22 p = pderiv4 1 δJ.g22 (halfTurnPolar4 p) ∧
    pderiv4 1 δJ.g23 p = pderiv4 1 δJ.g23 (halfTurnPolar4 p) ∧
    pderiv4 1 δJ.g33 p = pderiv4 1 δJ.g33 (halfTurnPolar4 p) := by
  let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
  have hWc_open : IsOpen Wc := isOpen_cylH4 _ _
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  have hp_ht_cyl : halfTurnPolar4 p ∈ cylH4 0 2 :=
    halfTurnPolar4_mem_cylH4.mpr ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, hp.2⟩
  have hbg_ht := ((unitKerrVacJet_compat b hb).1 c).2
  obtain ⟨h_Ω, h_22, h_23, h_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hδJ
  obtain ⟨hbg_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  have hΩ_ne : ∀ u ∈ cylH4 0 2, (unitKerrVacJet b hb c).Ω₀ u ≠ 0 := fun u _ =>
    ne_of_gt (by
      dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
      exact collarOmega0_pos 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 u))
  have hdiv_diff : DifferentiableAt ℝ (fun u => 2 * δJ.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u)
      (halfTurnPolar4 p) :=
    (((contDiffOn_const.mul h_Ω).div hbg_Ω hΩ_ne).contDiffAt
      (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hd22 : DifferentiableAt ℝ δJ.g22 (halfTurnPolar4 p) :=
    (h_22.contDiffAt (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hd23 : DifferentiableAt ℝ δJ.g23 (halfTurnPolar4 p) :=
    (h_23.contDiffAt (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hd33 : DifferentiableAt ℝ δJ.g33 (halfTurnPolar4 p) :=
    (h_33.contDiffAt (hopen_cyl.mem_nhds hp_ht_cyl)).differentiableAt (by simp [smoothOrder])
  have hev_Ω : (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) =ᶠ[𝓝 p]
      (fun w => 2 * δJ.Ω₀ (halfTurnPolar4 w) / (unitKerrVacJet b hb c).Ω₀ (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw
    rw [(heq w hw).1, (hbg_ht w hw).1]; rfl
  have hev_22 : δJ.g22 =ᶠ[𝓝 p] (fun w => δJ.g22 (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (heq w hw).2.1
  have hev_23 : δJ.g23 =ᶠ[𝓝 p] (fun w => δJ.g23 (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (heq w hw).2.2.1
  have hev_33 : δJ.g33 =ᶠ[𝓝 p] (fun w => δJ.g33 (halfTurnPolar4 w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (heq w hw).2.2.2.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : pderiv4 1 (fun w => 2 * δJ.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) p =
        pderiv4 1 (fun w => (fun u => 2 * δJ.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u) (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_Ω.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hdiv_diff)
  · have h1 : pderiv4 1 δJ.g22 p = pderiv4 1 (fun w => δJ.g22 (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_22.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hd22)
  · have h1 : pderiv4 1 δJ.g23 p = pderiv4 1 (fun w => δJ.g23 (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_23.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hd23)
  · have h1 : pderiv4 1 δJ.g33 p = pderiv4 1 (fun w => δJ.g33 (halfTurnPolar4 w)) p := by
      unfold pderiv4; rw [hev_33.fderiv_eq]
    exact h1.trans (pderiv4_one_comp_halfTurnPolar4 hd33)

/-- `halfTurnPolar4` covariance of all 5 linearized collar stages on `cylH4 (1 / 2) (3 / 2)`. -/
lemma linStages_halfTurn_on (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ : DoubleNullJetData4} (hδJ : JetSmoothOn4 δJ)
    (heq : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) δJ (halfTurnJetData4 δJ)) :
    let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
    JetDataEqOn4 Wc (linStage1Step μ_div b hb c δJ)
      (halfTurnJetData4 (linStage1Step μ_div b hb c δJ)) ∧
    (∀ z ∈ Wc, ∀ i : Fin 3,
      linStage2RHS b hb c δJ (halfTurnPolar4 z) i = linStage2RHS b hb c δJ z i) ∧
    JetDataEqOn4 Wc (linStage2Step b hb c δJ)
      (halfTurnJetData4 (linStage2Step b hb c δJ)) ∧
    JetDataEqOn4 Wc (linStage3Step b hb c δJ)
      (halfTurnJetData4 (linStage3Step b hb c δJ)) ∧
    JetDataEqOn4 Wc (linStage4Step b hb c δJ)
      (halfTurnJetData4 (linStage4Step b hb c δJ)) ∧
    (∀ z ∈ Wc, ∀ i : Fin 3,
      linStage5SymRHS b hb c δJ (halfTurnPolar4 z) i = linStage5SymRHS b hb c δJ z i) := by
  let Wc := cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun w hw => projH4_mem_cylH4.mpr hw
  have hbg_ht := ((unitKerrVacJet_compat b hb).1 c).2
  set J_bg := unitKerrVacJet b hb c with hJbg_def
  obtain ⟨_, h0_f, h1_f, h2_f, h3_f, h4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hbg_st0 : JetDataEqOn4 Wc J_bg.toStage0 (halfTurnJetData4 J_bg.toStage0) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, by simp [DoubleNullJetData4.toStage0, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage0, halfTurnJetData4], rfl⟩
  have hbg_st1 : JetDataEqOn4 Wc J_bg.toStage1 (halfTurnJetData4 J_bg.toStage1) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage1, halfTurnJetData4], rfl⟩
  have hbg_st2 : JetDataEqOn4 Wc J_bg.toStage2 (halfTurnJetData4 J_bg.toStage2) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, rfl,
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage2, halfTurnJetData4], rfl⟩
  have hbg_st3 : JetDataEqOn4 Wc J_bg.toStage3 (halfTurnJetData4 J_bg.toStage3) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4], rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage3, halfTurnJetData4], rfl⟩
  have hbg_st4 : JetDataEqOn4 Wc J_bg.toStage4 (halfTurnJetData4 J_bg.toStage4) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _⟩ := hbg_ht z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, rfl, rfl, rfl, rfl,
      by simp [DoubleNullJetData4.toStage4, halfTurnJetData4],
      by simp [DoubleNullJetData4.toStage4, halfTurnJetData4], rfl⟩
  have hRHS2 : ∀ z ∈ Wc, ∀ i : Fin 3,
      linStage2RHS b hb c δJ (halfTurnPolar4 z) i = linStage2RHS b hb c δJ z i := by
    intro z hz i
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hpp : projH4 p = p := projH4_idem z
    obtain ⟨hR1, hL1, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage1
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl h1_f hbg_st1 hp hp0
    obtain ⟨_, d22, d23, d33⟩ := linStage_deriv1_halfTurn_on b hb c hδJ heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, ek0, ek1, ek2, _⟩ := hbg_ht p hp
    obtain ⟨dΩ, _⟩ := heq p hp
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 ek0 ek1 ek2 dΩ
    unfold linStage2RHS linStage2Mat4
    dsimp only
    simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl, hpp]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tanPairA, tanPairB,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons,
        eΩ, eg22, eg23, eg33, ek0, ek1, ek2, dΩ, d22, d23, d33,
        hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2,
        hL1.2.2.2.2.2.1, hL1.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.2]
       try ring)
  refine ⟨?_, hRHS2, ?_, ?_, ?_, ?_⟩
  · -- Stage 1:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨hR0, hL0, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage0
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl h0_f hbg_st0 hp hp0
    obtain ⟨dΩ1, d22, d23, d33⟩ := linStage_deriv1_halfTurn_on b hb c hδJ heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, _⟩ := hbg_ht p hp
    obtain ⟨dΩ, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, _⟩ := heq z hz
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 eb12 eb13 dΩ dg22 dg23 dg33
    refine ⟨dzΩ, dz22, dz23, dz33, ?_, ?_, rfl, rfl, rfl, rfl,
      by simp [linStage1Step, halfTurnJetData4], by simp [linStage1Step, halfTurnJetData4],
      rfl, rfl, rfl, rfl,
      by simp [linStage1Step, halfTurnJetData4], by simp [linStage1Step, halfTurnJetData4], rfl⟩
    · unfold linStage1Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb12, eb13, dΩ, dg22, dg23, dg33,
          dΩ1, d22, d23, d33, hR0.1, hR0.2.1, hL0.2.1, hL0.2.2.1]
      ring
    · unfold linStage1Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb12, eb13, dΩ, dg22, dg23, dg33,
          dΩ1, d22, d23, d33, hR0.1, hR0.2.1, hL0.2.1, hL0.2.2.1]
      ring
  · -- Stage 2 step:
    intro z hz
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, ?_, ?_, ?_, rfl,
      by simp [linStage2Step, halfTurnJetData4], by simp [linStage2Step, halfTurnJetData4],
      rfl, rfl, rfl, rfl,
      by simp [linStage2Step, halfTurnJetData4], by simp [linStage2Step, halfTurnJetData4], rfl⟩
    · dsimp [linStage2Step, halfTurnJetData4]; rw [hRHS2 z hz 0]
    · dsimp [linStage2Step, halfTurnJetData4]; rw [hRHS2 z hz 1]
    · dsimp [linStage2Step, halfTurnJetData4]; rw [hRHS2 z hz 2]
  · -- Stage 3 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨_, hL2, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage2
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl h2_f hbg_st2 hp hp0
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, ?_,
      by simp [linStage3Step, halfTurnJetData4], by simp [linStage3Step, halfTurnJetData4],
      rfl, rfl, rfl, rfl,
      by simp [linStage3Step, halfTurnJetData4], by simp [linStage3Step, halfTurnJetData4], rfl⟩
    unfold linStage3Step halfTurnJetData4
    dsimp only
    simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl, hL2.1, zero_mul]
  · -- Stage 4 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    obtain ⟨_, hL3, _⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage3
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl h3_f hbg_st3 hp hp0
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, eb22, eb23, _⟩ := hbg_ht p hp
    obtain ⟨_, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, _⟩ := heq z hz
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 eb22 eb23 dg22 dg23 dg33
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk0, dzk1, dzk2, dzw1, ?_, ?_,
      rfl, rfl, rfl, rfl,
      by simp [linStage4Step, halfTurnJetData4], by simp [linStage4Step, halfTurnJetData4], rfl⟩
    · unfold linStage4Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb22, eb23, dg22, dg23, dg33,
          hL3.2.2.2.1, hL3.2.2.2.2.1]
      ring
    · unfold linStage4Step halfTurnJetData4
      dsimp only
      simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl]
      rw [eΩ, eg22, eg23, eg33, eb22, eb23, dg22, dg23, dg33,
          hL3.2.2.2.1, hL3.2.2.2.2.1]
      ring
  · -- Stage 5 RHS:
    intro z hz i
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hpp : projH4 p = p := projH4_idem z
    obtain ⟨_, _, hD4⟩ := linStage_curv_halfTurn_on b hb c hδJ heq J_bg.toStage4
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl h4_f hbg_st4 hp hp0
    obtain ⟨_, d22, d23, d33⟩ := linStage_deriv1_halfTurn_on b hb c hδJ heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, _, _, eh0, eh1, eh2, _⟩ := hbg_ht p hp
    dsimp [halfTurnJetData4] at eΩ eg22 eg23 eg33 eh0 eh1 eh2
    unfold linStage5SymRHS linStage2Mat4
    dsimp only
    simp only [← hJbg_def, projH4_halfTurnPolar4, show projH4 z = p from rfl, hpp]
    fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, tanPairA, tanPairB,
        Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons,
        eΩ, eg22, eg23, eg33, eh0, eh1, eh2, d22, d23, d33,
        hD4.1, hD4.2.1, hD4.2.2]
       try ring)

/-- `halfTurn2` invariance on `stereoDisk2 4` of `kerrF2Sym2Pointwise`, `kerrF2OmegaPointwise`,
and `kerrF5Pointwise` on `halfTurn2`-even smooth inputs. -/
lemma kerrF2_and_kerrF5_halfTurn2_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {H22 H23 H33 ω_in : Pt2 → ℝ}
    (hH22_cd : ContDiff ℝ smoothOrder H22)
    (hH23_cd : ContDiff ℝ smoothOrder H23)
    (hH33_cd : ContDiff ℝ smoothOrder H33)
    (hω_cd : ContDiff ℝ smoothOrder ω_in)
    (hH22_ht : ∀ q : Pt2, H22 (halfTurn2 q) = H22 q)
    (hH23_ht : ∀ q : Pt2, H23 (halfTurn2 q) = H23 q)
    (hH33_ht : ∀ q : Pt2, H33 (halfTurn2 q) = H33 q)
    (hω_ht : ∀ q : Pt2, ω_in (halfTurn2 q) = ω_in q)
    {p : Pt2} (hp : p ∈ stereoDisk2 4) (i : Fin 3) :
    kerrF2Sym2Pointwise b hb c H22 H23 H33 i (halfTurn2 p) =
      kerrF2Sym2Pointwise b hb c H22 H23 H33 i p ∧
    kerrF2OmegaPointwise b hb c ω_in i (halfTurn2 p) =
      kerrF2OmegaPointwise b hb c ω_in i p ∧
    kerrF5Pointwise b hb c H22 H23 H33 i (halfTurn2 p) =
      kerrF5Pointwise b hb c H22 H23 H33 i p := by
  have hsl : slicePt4 (halfTurn2 p) = halfTurnPolar4 (slicePt4 p) := by
    ext m; fin_cases m <;> simp [slicePt4, halfTurn2, halfTurnPolar4]
  have hz : slicePt4 p ∈ cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ) :=
    (slicePt4_mem_cylH4_of_disk4 hp).2
  have hpt : ∀ z : Vec4, (-z 2, -z 3) = halfTurn2 (z 2, z 3) := fun _ => rfl
  have lift_sm : ∀ {f : Pt2 → ℝ}, ContDiff ℝ smoothOrder f →
      ContDiff ℝ smoothOrder (fun q : Pt2 × Pt2 => f q.2) :=
    fun hf => hf.comp contDiff_snd
  -- 1. `kerrF2Sym2Pointwise`:
  have hJq0 : JetSmoothOn4 (qShearSym2InitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_qShearSym2 b (lift_sm hH22_cd) (lift_sm hH23_cd) (lift_sm hH33_cd)
  have heq_q0 : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
      (qShearSym2InitJet b H22 H23 H33)
      (halfTurnJetData4 (qShearSym2InitJet b H22 H23 H33)) := fun z _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [qShearSym2InitJet, halfTurnJetData4, zeroJetData4, halfTurnPolar4,
        kerrExpWeight, hpt, hH22_ht, hH23_ht, hH33_ht]
  have hJq1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hJq0
  have heq_q1 := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJq0 heq_q0).1
  have hF2_sym := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJq1 heq_q1).2.1 (slicePt4 p) hz i
  -- 2. `kerrF2OmegaPointwise`:
  have hJo0 : JetSmoothOn4 (qShearOmegaInitJet b ω_in) :=
    jetFamilySmoothOn4_qShearOmega b (lift_sm hω_cd)
  have heq_o0 : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
      (qShearOmegaInitJet b ω_in)
      (halfTurnJetData4 (qShearOmegaInitJet b ω_in)) := fun z _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [qShearOmegaInitJet, halfTurnJetData4, zeroJetData4, halfTurnPolar4,
        kerrExpWeight, hpt, hω_ht]
  have hJo1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hJo0
  have heq_o1 := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJo0 heq_o0).1
  have hF2_om := (linStages_halfTurn_on (-unitKerrKappa b) b hb c hJo1 heq_o1).2.1 (slicePt4 p) hz i
  -- 3. `kerrF5Pointwise`:
  have hJp0 : JetSmoothOn4 (pSubInitJet b H22 H23 H33) :=
    jetFamilySmoothOn4_pSub b (lift_sm hH22_cd) (lift_sm hH23_cd) (lift_sm hH33_cd)
  have heq_p0 : JetDataEqOn4 (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ))
      (pSubInitJet b H22 H23 H33)
      (halfTurnJetData4 (pSubInitJet b H22 H23 H33)) := fun z _ => by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [pSubInitJet, halfTurnJetData4, zeroJetData4, halfTurnPolar4,
        kerrExpWeight, hpt, hH22_ht, hH23_ht, hH33_ht]
  have hJp1 := jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hJp0
  have heq_p1 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp0 heq_p0).1
  have hJp2 := jetSmoothOn4_linStage2Step b hb c hJp1
  have heq_p2 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp1 heq_p1).2.2.1
  have hJp3 := jetSmoothOn4_linStage3Step b hb c hJp2
  have heq_p3 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp2 heq_p2).2.2.2.1
  have hJp4 := jetSmoothOn4_linStage4Step b hb c hJp3
  have heq_p4 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp3 heq_p3).2.2.2.2.1
  have hF5 := (linStages_halfTurn_on (-2 * unitKerrKappa b) b hb c hJp4 heq_p4).2.2.2.2.2 (slicePt4 p) hz i
  unfold kerrF2Sym2Pointwise kerrF2OmegaPointwise kerrF5Pointwise
  rw [hsl]
  exact ⟨hF2_sym, hF2_om, hF5⟩

/-- Smooth pushforward `unifPushWeightedTracefreeSmooth` and `unifPushTraceSmooth`, and pointwise
extraction of `g_ℋ(b)`-tracefree / full vanishing on `stereoDisk2 4`. -/
lemma unifPush_vanishing_of_disk4_planar (k : ℕ) (b : ℝ) (hb : |b| < 1)
    (F : Sym2KillingL) (F22 F23 F33 : Bool → Pt2 → ℝ)
    (hF_disk : ∀ (c : Bool) (a d : Fin 3), ∀ p ∈ stereoDisk2 4,
      (F a d).chart c p = killingChartOfPlanar c (F22 c) (F23 c) (F33 c) a d p)
    (hF_ht : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      F22 c (halfTurn2 p) = F22 c p ∧
      F23 c (halfTurn2 p) = F23 c p ∧
      F33 c (halfTurn2 p) = F33 c p)
    (hdiv : retractEvenL2CLM 0 (evenRetractCLM 0
      (divDivKillingH 0 (unifPushWeightedTracefreeCLM k b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F)))) = 0)
    (hcurl : retractEvenL2CLM 0 (evenRetractCLM 0
      (curlDivKillingH 0 (unifPushWeightedTracefreeCLM k b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F)))) = 0) :
    (∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      let tr := unitKerrHorInv22 b p * F22 c p + 2 * unitKerrHorInv23 b p * F23 c p +
        unitKerrHorInv33 b p * F33 c p
      F22 c p - (1 / 2 : ℝ) * tr * unitKerrHorG22 b p = 0 ∧
      F23 c p - (1 / 2 : ℝ) * tr * unitKerrHorG23 b p = 0 ∧
      F33 c p - (1 / 2 : ℝ) * tr * unitKerrHorG33 b p = 0) ∧
    (evenRetractCLM (0 + 2) (unifPushTraceCLM b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F)) = 0 →
      ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
        F22 c p = 0 ∧ F23 c p = 0 ∧ F33 c p = 0) := by
  have hpull_inj : ∀ {g₁ g₂ : SmoothSphereFn},
      thetaPullSmooth b g₁ = thetaPullSmooth b g₂ → g₁ = g₂ := by
    intro g₁ g₂ heq
    ext c q
    have h := congrFun (congrArg (fun g => g.chart c) heq) (thetaInv b q)
    simpa [thetaPullSmooth_chart, thetaFwd_thetaInv hb q] using h
  obtain ⟨S_pull, hSpull_def⟩ : ∃ S_pull : Fin 3 → Fin 3 → SmoothSphereFn,
      S_pull = fun a₂ d₂ =>
        ∑ d' : Fin 3, ∑ e' : Fin 3, unifTfOutWeight k b a₂ d₂ d' e' * F d' e' := ⟨_, rfl⟩
  obtain ⟨S, hS_def⟩ : ∃ S : Sym2KillingL,
      S = fun a₂ d₂ =>
        SmoothSphereFn.compStereoMap (thetaInv b) (contDiff_thetaInv hb)
          (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb) (S_pull a₂ d₂) := ⟨_, rfl⟩
  have hpull_S : ∀ a₂ d₂ : Fin 3, thetaPullSmooth b (S a₂ d₂) = S_pull a₂ d₂ := by
    intro a₂ d₂; rw [hS_def]; ext c p
    change (S_pull a₂ d₂).chart c (thetaInv b (thetaFwd b p)) = (S_pull a₂ d₂).chart c p
    rw [thetaInv_thetaFwd hb]
  have hS_H : unifPushWeightedTracefreeCLM k b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F) =
      smoothToSym2KillingH (0 + 2) S := by
    ext a₂ d₂
    apply (thetaPullbackSphereEquiv b hb (0 + 2)).injective
    change thetaPullbackCLM b hb (0 + 2) _ = thetaPullbackCLM b hb (0 + 2) (smoothToSphereH (0 + 2) (S a₂ d₂))
    have hc := congrFun (congrArg DFunLike.coe
      (thetaPullback_proj_unifPushWeightedTracefreeCLM k b hb (0 + 2) a₂ d₂))
      (smoothToSym2KillingH (0 + 2) F)
    dsimp only [ContinuousLinearMap.comp_apply, projKillingMatCLM_apply] at hc
    rw [hc, thetaPullbackCLM_smooth]
    change _ = smoothToSphereH (0 + 2) (thetaPullSmooth b (S a₂ d₂))
    rw [hpull_S a₂ d₂, hSpull_def]
    simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply]
    have hlhs : (∑ d' : Fin 3, ∑ e' : Fin 3,
        mulSmoothCLM (unifTfOutWeight k b a₂ d₂ d' e') (0 + 2) (smoothToSym2KillingH (0 + 2) F d' e')) =
        ∑ d' : Fin 3, ∑ e' : Fin 3,
          smoothToSphereH (0 + 2) (unifTfOutWeight k b a₂ d₂ d' e' * F d' e') := by
      refine Finset.sum_congr rfl fun d' _ => Finset.sum_congr rfl fun e' _ => ?_
      change mulSmoothCLM (unifTfOutWeight k b a₂ d₂ d' e') (0 + 2) (smoothToSphereH (0 + 2) (F d' e')) = _
      exact mulSmoothCLM_smooth _ 2 _
    rw [hlhs]
    change (∑ d' : Fin 3, ∑ e' : Fin 3, smoothToSphereHLM (0 + 2) _) = smoothToSphereHLM (0 + 2) _
    rw [map_sum]
    exact Finset.sum_congr rfl fun d' _ => (map_sum (smoothToSphereHLM (0 + 2)) _ _).symm
  have hSpull_disk : ∀ (c : Bool) (a₂ d₂ : Fin 3), ∀ p ∈ stereoDisk2 4,
      (S_pull a₂ d₂).chart c p =
        let K11 := dThetaFwdInv11 b p
        let K12 := dThetaFwdInv12 b p
        let K22 := dThetaFwdInv22 b p
        let P0 := K11 ^ 2 * F22 c p + 2 * K11 * K12 * F23 c p + K12 ^ 2 * F33 c p
        let P1 := K11 * K12 * F22 c p + (K11 * K22 + K12 ^ 2) * F23 c p + K12 * K22 * F33 c p
        let P2 := K12 ^ 2 * F22 c p + 2 * K12 * K22 * F23 c p + K22 ^ 2 * F33 c p
        (thetaConfFactor b p) ^ k *
          killingChartOfPlanar c
            (fun _ => (1 / 2 : ℝ) * (P0 - P2))
            (fun _ => P1)
            (fun _ => -(1 / 2 : ℝ) * (P0 - P2)) a₂ d₂ (thetaFwd b p) := by
    intro c a₂ d₂ p hp
    rw [hSpull_def]
    simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, hF_disk c _ _ p hp]
    exact sum_unifTfOutWeight_killingChartOfPlanar k b c (F22 c) (F23 c) (F33 c) a₂ d₂ p
  have hS_sym : ∀ a₂ d₂ : Fin 3, S a₂ d₂ = S d₂ a₂ := by
    intro a₂ d₂; apply hpull_inj
    rw [hpull_S, hpull_S]
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
    rw [hSpull_disk c a₂ d₂ p hp, hSpull_disk c d₂ a₂ p hp]
    unfold killingChartOfPlanar; ring
  have hS_tan : ∀ a₂ : Fin 3, ∑ d₂ : Fin 3, SmoothSphereFn.sphereOmega d₂ * S a₂ d₂ = 0 := by
    intro a₂; apply hpull_inj
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
    simp only [thetaPullSmooth_chart, SmoothSphereFn.zero_chart,
      SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart]
    have h1 : ∀ d₂ : Fin 3, (S a₂ d₂).chart c (thetaFwd b p) = (S_pull a₂ d₂).chart c p :=
      fun d₂ => congrFun (congrArg (fun g => g.chart c) (hpull_S a₂ d₂)) p
    simp_rw [h1, hSpull_disk c a₂ _ p hp]
    let q := thetaFwd b p
    have h1q : 1 + normSq2 q ≠ 0 := one_add_normSq2_ne_zero q
    cases c <;>
      (simp only [Fin.sum_univ_three, SmoothSphereFn.sphereOmega, poleSign,
        killingChartOfPlanar, killVecX, killVecY]
       apply eq_of_sub_eq_zero; field_simp [h1q]; unfold normSq2; ring)
  have hS_tr : ∑ a₂ : Fin 3, S a₂ a₂ = 0 := by
    apply hpull_inj
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
    simp only [thetaPullSmooth_chart, SmoothSphereFn.zero_chart, SmoothSphereFn.sum_chart]
    have h1 : ∀ a₂ : Fin 3, (S a₂ a₂).chart c (thetaFwd b p) = (S_pull a₂ a₂).chart c p :=
      fun a₂ => congrFun (congrArg (fun g => g.chart c) (hpull_S a₂ a₂)) p
    simp_rw [h1, hSpull_disk c _ _ p hp]
    let q := thetaFwd b p
    obtain ⟨hXX, hXY, hYY⟩ := sum_killVec_orthog c q
    simp only [Fin.sum_univ_three, killingChartOfPlanar] at hXX hXY hYY ⊢
    linear_combination
      ((thetaConfFactor b p) ^ k * ((1 / 2 : ℝ) *
        ((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
         (dThetaFwdInv12 b p) ^ 2 * F33 c p -
         ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
          (dThetaFwdInv22 b p) ^ 2 * F33 c p)))) * (hXX.trans hYY.symm) +
      (2 * (thetaConfFactor b p) ^ k *
        (dThetaFwdInv11 b p * dThetaFwdInv12 b p * F22 c p +
         (dThetaFwdInv11 b p * dThetaFwdInv22 b p + (dThetaFwdInv12 b p) ^ 2) * F23 c p +
         dThetaFwdInv12 b p * dThetaFwdInv22 b p * F33 c p)) * hXY
  have hS_ht : ∀ a₂ d₂ : Fin 3, SmoothSphereFn.halfTurnLinear (S a₂ d₂) =
      (killHalfTurnSign a₂ * killHalfTurnSign d₂) • S a₂ d₂ := by
    intro a₂ d₂; apply hpull_inj
    have hcomm : thetaPullSmooth b (SmoothSphereFn.halfTurnLinear (S a₂ d₂)) =
        SmoothSphereFn.halfTurnLinear (S_pull a₂ d₂) := by
      rw [← halfTurnLinear_thetaPullSmooth, hpull_S]
    have hsm : thetaPullSmooth b ((killHalfTurnSign a₂ * killHalfTurnSign d₂) • S a₂ d₂) =
        (killHalfTurnSign a₂ * killHalfTurnSign d₂) • S_pull a₂ d₂ := by
      rw [← hpull_S]; ext c p; rfl
    rw [hcomm, hsm]
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c p hp => ?_
    have hp_ht : halfTurn2 p ∈ stereoDisk2 4 := by
      change normSq2 (halfTurn2 p) < 4
      have hn : normSq2 (halfTurn2 p) = normSq2 p := by unfold halfTurn2 normSq2; dsimp; ring
      rw [hn]; exact hp
    simp only [SmoothSphereFn.halfTurnLinear_chart, SmoothSphereFn.smul_chart]
    rw [hSpull_disk c a₂ d₂ (halfTurn2 p) hp_ht, hSpull_disk c a₂ d₂ p hp]
    obtain ⟨hd11, hd12, hd22⟩ := dThetaFwd_halfTurn2 b p
    have hdet : dThetaFwdDet b (halfTurn2 p) = dThetaFwdDet b p := by
      unfold dThetaFwdDet; rw [hd11, hd12, hd22]
    have hk11 : dThetaFwdInv11 b (halfTurn2 p) = dThetaFwdInv11 b p := by
      unfold dThetaFwdInv11; rw [hd22, hdet]
    have hk12 : dThetaFwdInv12 b (halfTurn2 p) = dThetaFwdInv12 b p := by
      unfold dThetaFwdInv12; rw [hd12, hdet]
    have hk22 : dThetaFwdInv22 b (halfTurn2 p) = dThetaFwdInv22 b p := by
      unfold dThetaFwdInv22; rw [hd11, hdet]
    obtain ⟨hf0, hf1, hf2⟩ := hF_ht c p hp
    dsimp only
    rw [thetaConfFactor_halfTurn2, thetaFwd_halfTurn2, hk11, hk12, hk22, hf0, hf1, hf2]
    rw [killingChartOfPlanar_halfTurn2 c _ _ _ a₂ d₂ (thetaFwd b p) rfl rfl rfl]
    ring
  rw [hS_H] at hdiv hcurl
  have hS_zero : ∀ a₂ d₂ : Fin 3, S a₂ d₂ = 0 :=
    eq_zero_of_retractEvenL2_divDiv_curlDiv_eq_zero S hS_sym hS_tan hS_tr hS_ht hdiv hcurl
  have hP_zero : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      let K11 := dThetaFwdInv11 b p
      let K12 := dThetaFwdInv12 b p
      let K22 := dThetaFwdInv22 b p
      (K11 ^ 2 * F22 c p + 2 * K11 * K12 * F23 c p + K12 ^ 2 * F33 c p) -
        (K12 ^ 2 * F22 c p + 2 * K12 * K22 * F23 c p + K22 ^ 2 * F33 c p) = 0 ∧
      K11 * K12 * F22 c p + (K11 * K22 + K12 ^ 2) * F23 c p + K12 * K22 * F33 c p = 0 := by
    intro c p hp
    have hSp0 : ∀ a₂ d₂ : Fin 3, (S_pull a₂ d₂).chart c p = 0 := fun a₂ d₂ => by
      rw [← hpull_S, hS_zero a₂ d₂]; rfl
    have hΦ : (thetaConfFactor b p) ^ k ≠ 0 :=
      pow_ne_zero k (ne_of_gt (thetaConfFactor_pos b p))
    have hkc : ∀ a₂ d₂ : Fin 3,
        killingChartOfPlanar c
          (fun _ => (1 / 2 : ℝ) *
            (((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
              (dThetaFwdInv12 b p) ^ 2 * F33 c p) -
             ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
              (dThetaFwdInv22 b p) ^ 2 * F33 c p)))
          (fun _ => dThetaFwdInv11 b p * dThetaFwdInv12 b p * F22 c p +
            (dThetaFwdInv11 b p * dThetaFwdInv22 b p + (dThetaFwdInv12 b p) ^ 2) * F23 c p +
            dThetaFwdInv12 b p * dThetaFwdInv22 b p * F33 c p)
          (fun _ => -(1 / 2 : ℝ) *
            (((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
              (dThetaFwdInv12 b p) ^ 2 * F33 c p) -
             ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
              (dThetaFwdInv22 b p) ^ 2 * F33 c p))) a₂ d₂ (thetaFwd b p) = 0 := fun a₂ d₂ => by
      have hev := (hSpull_disk c a₂ d₂ p hp).symm.trans (hSp0 a₂ d₂)
      exact (mul_eq_zero.mp hev).resolve_left hΦ
    have hp_inv := planarOfKilling_killingChartOfPlanar c
      (fun _ => (1 / 2 : ℝ) *
        (((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
          (dThetaFwdInv12 b p) ^ 2 * F33 c p) -
         ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
          (dThetaFwdInv22 b p) ^ 2 * F33 c p)))
      (fun _ => dThetaFwdInv11 b p * dThetaFwdInv12 b p * F22 c p +
        (dThetaFwdInv11 b p * dThetaFwdInv22 b p + (dThetaFwdInv12 b p) ^ 2) * F23 c p +
        dThetaFwdInv12 b p * dThetaFwdInv22 b p * F33 c p)
      (fun _ => -(1 / 2 : ℝ) *
        (((dThetaFwdInv11 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv11 b p * dThetaFwdInv12 b p * F23 c p +
          (dThetaFwdInv12 b p) ^ 2 * F33 c p) -
         ((dThetaFwdInv12 b p) ^ 2 * F22 c p + 2 * dThetaFwdInv12 b p * dThetaFwdInv22 b p * F23 c p +
          (dThetaFwdInv22 b p) ^ 2 * F33 c p))) (thetaFwd b p)
    have h01 := hp_inv.1
    have h02 := hp_inv.2.1
    unfold planar22OfKilling at h01
    unfold planar23OfKilling at h02
    simp only [hkc, mul_zero, Finset.sum_const_zero] at h01 h02
    exact ⟨by linarith, by linarith⟩
  have htf_vanish : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      let tr := unitKerrHorInv22 b p * F22 c p + 2 * unitKerrHorInv23 b p * F23 c p +
        unitKerrHorInv33 b p * F33 c p
      F22 c p - (1 / 2 : ℝ) * tr * unitKerrHorG22 b p = 0 ∧
      F23 c p - (1 / 2 : ℝ) * tr * unitKerrHorG23 b p = 0 ∧
      F33 c p - (1 / 2 : ℝ) * tr * unitKerrHorG33 b p = 0 := by
    intro c p hp
    obtain ⟨e_diff, e_off⟩ := hP_zero c p hp
    obtain ⟨hg22, hg23, hg33, hgdet⟩ := unitKerrHorG_eq_conf_dTheta b p
    have hΦ : thetaConfFactor b p ≠ 0 := ne_of_gt (thetaConfFactor_pos b p)
    have h1q : 1 + normSq2 (thetaFwd b p) ≠ 0 := one_add_normSq2_ne_zero (thetaFwd b p)
    have hγq : (4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2 ≠ 0 :=
      div_ne_zero (by norm_num) (pow_ne_zero 2 h1q)
    have hdet : dThetaFwdDet b p ≠ 0 := ne_of_gt (det_dThetaFwd_pos b p)
    have hdet2 : (dThetaFwdDet b p) ^ 2 ≠ 0 := pow_ne_zero 2 hdet
    dsimp only at e_diff e_off hg22 hg23 hg33 hgdet ⊢
    unfold dThetaFwdInv11 dThetaFwdInv12 dThetaFwdInv22 at e_diff e_off
    have m_diff : ((dThetaFwd22 b p) ^ 2 - (dThetaFwd12 b p) ^ 2) * F22 c p +
        2 * (-dThetaFwd22 b p * dThetaFwd12 b p + dThetaFwd12 b p * dThetaFwd11 b p) * F23 c p +
        ((dThetaFwd12 b p) ^ 2 - (dThetaFwd11 b p) ^ 2) * F33 c p = 0 := by
      apply mul_left_cancel₀ (inv_ne_zero hdet2)
      rw [mul_zero]
      have h1 : ((dThetaFwdDet b p) ^ 2)⁻¹ *
          (((dThetaFwd22 b p) ^ 2 - (dThetaFwd12 b p) ^ 2) * F22 c p +
           2 * (-dThetaFwd22 b p * dThetaFwd12 b p + dThetaFwd12 b p * dThetaFwd11 b p) * F23 c p +
           ((dThetaFwd12 b p) ^ 2 - (dThetaFwd11 b p) ^ 2) * F33 c p) =
          ((dThetaFwd22 b p / dThetaFwdDet b p) ^ 2 * F22 c p +
           2 * (dThetaFwd22 b p / dThetaFwdDet b p) * (-dThetaFwd12 b p / dThetaFwdDet b p) * F23 c p +
           (-dThetaFwd12 b p / dThetaFwdDet b p) ^ 2 * F33 c p) -
          ((-dThetaFwd12 b p / dThetaFwdDet b p) ^ 2 * F22 c p +
           2 * (-dThetaFwd12 b p / dThetaFwdDet b p) * (dThetaFwd11 b p / dThetaFwdDet b p) * F23 c p +
           (dThetaFwd11 b p / dThetaFwdDet b p) ^ 2 * F33 c p) := by
        field_simp [hdet]; try ring
      rw [h1, e_diff]
    have m_off : (-dThetaFwd22 b p * dThetaFwd12 b p) * F22 c p +
        (dThetaFwd22 b p * dThetaFwd11 b p + (dThetaFwd12 b p) ^ 2) * F23 c p +
        (-dThetaFwd12 b p * dThetaFwd11 b p) * F33 c p = 0 := by
      apply mul_left_cancel₀ (inv_ne_zero hdet2)
      rw [mul_zero]
      have h1 : ((dThetaFwdDet b p) ^ 2)⁻¹ *
          ((-dThetaFwd22 b p * dThetaFwd12 b p) * F22 c p +
           (dThetaFwd22 b p * dThetaFwd11 b p + (dThetaFwd12 b p) ^ 2) * F23 c p +
           (-dThetaFwd12 b p * dThetaFwd11 b p) * F33 c p) =
          (dThetaFwd22 b p / dThetaFwdDet b p) * (-dThetaFwd12 b p / dThetaFwdDet b p) * F22 c p +
          ((dThetaFwd22 b p / dThetaFwdDet b p) * (dThetaFwd11 b p / dThetaFwdDet b p) +
           (-dThetaFwd12 b p / dThetaFwdDet b p) ^ 2) * F23 c p +
          (-dThetaFwd12 b p / dThetaFwdDet b p) * (dThetaFwd11 b p / dThetaFwdDet b p) * F33 c p := by
        field_simp [hdet]; try ring
      rw [h1, e_off]
    set D11 := dThetaFwd11 b p
    set D12 := dThetaFwd12 b p
    set D22 := dThetaFwd22 b p
    have hdet_eq : dThetaFwdDet b p = D11 * D22 - D12 ^ 2 := rfl
    have htr_eq : unitKerrHorInv22 b p * F22 c p + 2 * unitKerrHorInv23 b p * F23 c p +
        unitKerrHorInv33 b p * F33 c p =
        ((thetaConfFactor b p * ((4 : ℝ) / (1 + normSq2 (thetaFwd b p)) ^ 2)) *
          (dThetaFwdDet b p) ^ 2)⁻¹ *
        ((D12 ^ 2 + D22 ^ 2) * F22 c p - 2 * D12 * (D11 + D22) * F23 c p +
          (D11 ^ 2 + D12 ^ 2) * F33 c p) := by
      unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
      rw [hg22, hg23, hg33, hgdet]
      apply eq_of_sub_eq_zero; field_simp [hΦ, hγq, hdet]; ring
    rw [htr_eq, hg22, hg23, hg33]
    refine ⟨?_, ?_, ?_⟩
    · apply eq_of_sub_eq_zero; field_simp [hΦ, hγq, hdet]
      rw [hdet_eq]
      linear_combination
        ((D11 ^ 2 - D12 ^ 2)) * m_diff + (4 * D11 * D12) * m_off
    · apply eq_of_sub_eq_zero; field_simp [hΦ, hγq, hdet]
      rw [hdet_eq]
      linear_combination
        (D12 * (D11 - D22)) * m_diff + (2 * (D11 * D22 + D12 ^ 2)) * m_off
    · apply eq_of_sub_eq_zero; field_simp [hΦ, hγq, hdet]
      rw [hdet_eq]
      linear_combination
        ((D12 ^ 2 - D22 ^ 2)) * m_diff + (4 * D12 * D22) * m_off
  refine ⟨htf_vanish, fun htr_ret c p hp => ?_⟩
  obtain ⟨Tr_pull, hTrpull_def⟩ : ∃ Tr_pull : SmoothSphereFn,
      Tr_pull = (thetaConfSmooth b) ^ 3 *
        ∑ a : Fin 3, ∑ d : Fin 3, kerrHorTraceCoeffSmooth b a d * F a d := ⟨_, rfl⟩
  obtain ⟨Tr, hTr_def⟩ : ∃ Tr : SmoothSphereFn,
      Tr = SmoothSphereFn.compStereoMap (thetaInv b) (contDiff_thetaInv hb)
        (normSq2_thetaInv_ne_zero hb) (thetaInv_stereoTransition2 hb) Tr_pull := ⟨_, rfl⟩
  have hpull_Tr : thetaPullSmooth b Tr = Tr_pull := by
    rw [hTr_def]; ext c' p'
    change Tr_pull.chart c' (thetaInv b (thetaFwd b p')) = Tr_pull.chart c' p'
    rw [thetaInv_thetaFwd hb]
  have hTr_H : unifPushTraceCLM b hb (0 + 2) (smoothToSym2KillingH (0 + 2) F) = smoothToSphereH (0 + 2) Tr := by
    apply (thetaPullbackSphereEquiv b hb (0 + 2)).injective
    change thetaPullbackCLM b hb (0 + 2) _ = thetaPullbackCLM b hb (0 + 2) (smoothToSphereH (0 + 2) Tr)
    unfold unifPushTraceCLM
    simp only [ContinuousLinearMap.comp_apply]
    have hc := congrFun (congrArg DFunLike.coe
      (thetaPullbackCLM_comp_thetaPushforwardCLM b hb (0 + 2)))
      (mulSmoothCLM ((thetaConfSmooth b) ^ 3) (0 + 2) (kerrHorTraceCLM b (0 + 2) (smoothToSym2KillingH (0 + 2) F)))
    dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hc
    rw [hc, thetaPullbackCLM_smooth]
    change _ = smoothToSphereH (0 + 2) (thetaPullSmooth b Tr)
    rw [hpull_Tr, hTrpull_def]
    unfold kerrHorTraceCLM
    have hsum_sm : (∑ a : Fin 3, ∑ d : Fin 3,
        (mulSmoothCLM (kerrHorTraceCoeffSmooth b a d) (0 + 2)).comp (projKillingMatCLM (0 + 2) a d))
          (smoothToSym2KillingH (0 + 2) F) =
        smoothToSphereH (0 + 2) (∑ a : Fin 3, ∑ d : Fin 3, kerrHorTraceCoeffSmooth b a d * F a d) := by
      simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, projKillingMatCLM_apply]
      have hl : (∑ a : Fin 3, ∑ d : Fin 3,
          mulSmoothCLM (kerrHorTraceCoeffSmooth b a d) (0 + 2) (smoothToSym2KillingH (0 + 2) F a d)) =
          ∑ a : Fin 3, ∑ d : Fin 3,
            smoothToSphereH (0 + 2) (kerrHorTraceCoeffSmooth b a d * F a d) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun d _ => ?_
        change mulSmoothCLM _ (0 + 2) (smoothToSphereH (0 + 2) (F a d)) = _
        exact mulSmoothCLM_smooth _ 2 _
      rw [hl]
      change (∑ a : Fin 3, ∑ d : Fin 3, smoothToSphereHLM (0 + 2) _) = smoothToSphereHLM (0 + 2) _
      rw [map_sum]; exact Finset.sum_congr rfl fun a _ => (map_sum (smoothToSphereHLM (0 + 2)) _ _).symm
    rw [hsum_sm, mulSmoothCLM_smooth]
  have hTrpull_disk : ∀ (c' : Bool), ∀ q ∈ stereoDisk2 4,
      Tr_pull.chart c' q =
        (thetaConfFactor b q) ^ 3 *
          (unitKerrHorInv22 b q * F22 c' q + 2 * unitKerrHorInv23 b q * F23 c' q +
           unitKerrHorInv33 b q * F33 c' q) := by
    intro c' q hq
    rw [hTrpull_def]
    rw [SmoothSphereFn.mul_chart, thetaConfSmooth_pow_chart, SmoothSphereFn.sum_chart]
    simp_rw [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, hF_disk c' _ _ q hq]
    congr 1
    exact kerrHorTrace_killingChartOfPlanar b c' (F22 c') (F23 c') (F33 c') q
  have hTr_ev : SmoothSphereFn.halfTurnLinear Tr = Tr := by
    apply hpull_inj
    have hcomm : thetaPullSmooth b (SmoothSphereFn.halfTurnLinear Tr) =
        SmoothSphereFn.halfTurnLinear Tr_pull := by
      rw [← halfTurnLinear_thetaPullSmooth, hpull_Tr]
    rw [hcomm, hpull_Tr]
    refine SmoothSphereFn.ext_of_eq_on_disk4 fun c' q hq => ?_
    have hq_ht : halfTurn2 q ∈ stereoDisk2 4 := by
      change normSq2 (halfTurn2 q) < 4
      have hn : normSq2 (halfTurn2 q) = normSq2 q := by unfold halfTurn2 normSq2; dsimp; ring
      rw [hn]; exact hq
    rw [SmoothSphereFn.halfTurnLinear_chart, hTrpull_disk c' (halfTurn2 q) hq_ht,
        hTrpull_disk c' q hq]
    obtain ⟨hf0, hf1, hf2⟩ := hF_ht c' q hq
    have hn : normSq2 (halfTurn2 q) = normSq2 q := by unfold halfTurn2 normSq2; dsimp; ring
    have hw : unitKerrW b (halfTurn2 q) = unitKerrW b q := by
      unfold unitKerrW; rw [hn]
    have hinv_ht :
        unitKerrHorInv22 b (halfTurn2 q) = unitKerrHorInv22 b q ∧
        unitKerrHorInv23 b (halfTurn2 q) = unitKerrHorInv23 b q ∧
        unitKerrHorInv33 b (halfTurn2 q) = unitKerrHorInv33 b q := by
      unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33
        unitKerrHorG22 unitKerrHorG23 unitKerrHorG33 unitKerrHorDet
        unitKerrHorA0 unitKerrHorB0
      rw [hn, hw]; dsimp [halfTurn2]
      exact ⟨by ring, by ring, by ring⟩
    rw [thetaConfFactor_halfTurn2, hinv_ht.1, hinv_ht.2.1, hinv_ht.2.2, hf0, hf1, hf2]
  rw [hTr_H] at htr_ret
  have hTr_zero : Tr = 0 := eq_zero_of_evenRetract_smooth hTr_ev htr_ret
  have hTrp_zero : Tr_pull.chart c p = 0 := by
    rw [← hpull_Tr, hTr_zero]; rfl
  rw [hTrpull_disk c p hp] at hTrp_zero
  have hΦ3 : (thetaConfFactor b p) ^ 3 ≠ 0 := pow_ne_zero 3 (ne_of_gt (thetaConfFactor_pos b p))
  have htr0 : unitKerrHorInv22 b p * F22 c p + 2 * unitKerrHorInv23 b p * F23 c p +
      unitKerrHorInv33 b p * F33 c p = 0 :=
    (mul_eq_zero.mp hTrp_zero).resolve_left hΦ3
  obtain ⟨e0, e1, e2⟩ := htf_vanish c p hp
  rw [htr0, mul_zero, zero_mul, sub_zero] at e0 e1 e2
  exact ⟨e0, e1, e2⟩

set_option backward.isDefEq.respectTransparency true in
private lemma subextremalPSubCLM_apply_eq_zero (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (y : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (V : Sym2KillingH (s + 2))
    (hV : kerrF5CLM b hb (s + 2) (unifPullSym2CLM b hb (s + 6)
      (roundSpin2SynthH (s + 6) (y.1.1.1, y.2.1.1))) = V)
    (hy : subextremalPSubCLM b hb s y = 0) :
    retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 ∧
    retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 := by
  let Dom := SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)
  obtain ⟨fst_u1, hfu1⟩ : ∃ fst_u1 : Dom →L[ℝ] SphereH (s + 8),
      fst_u1 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)) := ⟨_, rfl⟩
  obtain ⟨snd_u2, hfu2⟩ : ∃ snd_u2 : Dom →L[ℝ] SphereH (s + 8),
      snd_u2 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)) := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : Dom →L[ℝ] Sym2KillingH (s + 6),
      W0 = (roundSpin2SynthH (s + 6)).comp (fst_u1.prod snd_u2) := ⟨_, rfl⟩
  obtain ⟨H2, hH2⟩ : ∃ H2 : Dom →L[ℝ] Sym2KillingH (s + 6),
      H2 = (unifPullSym2CLM b hb (s + 6)).comp W0 := ⟨_, rfl⟩
  obtain ⟨F5, hF5⟩ : ∃ F5 : Dom →L[ℝ] Sym2KillingH (s + 2),
      F5 = (kerrF5CLM b hb (s + 2)).comp H2 := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ S5 : Dom →L[ℝ] Sym2KillingH (s + 2),
      S5 = (unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp F5 := ⟨_, rfl⟩
  obtain ⟨projL2_s, hproj_s⟩ : ∃ projL2_s : SphereH s →L[ℝ] SphereEvenL2H s,
      projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s) := ⟨_, rfl⟩
  have hP : subextremalPSubCLM b hb s =
      (((1 / 2 : ℝ) • (projL2_s.comp ((divDivKillingH s).comp S5))).prod
       ((-1 / 2 : ℝ) • (projL2_s.comp ((curlDivKillingH s).comp S5)))) := by
    unfold subextremalPSubCLM; dsimp only
    rw [← hfu1, ← hfu2, ← hW0, ← hH2, ← hF5, ← hS5, ← hproj_s]
  rw [hP] at hy
  have hy1 := congrArg Prod.fst hy
  have hy2 := congrArg Prod.snd hy
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, Prod.fst_zero, Prod.snd_zero] at hy1 hy2
  have h1 := (smul_eq_zero.mp hy1).resolve_left (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have h2 := (smul_eq_zero.mp hy2).resolve_left (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hS5_y : S5 y = unifPushWeightedTracefreeCLM 3 b hb (s + 2) V := by
    have eu1 : fst_u1 y = y.1.1.1 := by rw [hfu1]; rfl
    have eu2 : snd_u2 y = y.2.1.1 := by rw [hfu2]; rfl
    have e_pair : (fst_u1.prod snd_u2) y = (y.1.1.1, y.2.1.1) := Prod.ext eu1 eu2
    have eW0 : W0 y = roundSpin2SynthH (s + 6) (y.1.1.1, y.2.1.1) :=
      (congrFun (congrArg DFunLike.coe hW0) y).trans (congrArg (roundSpin2SynthH (s + 6)) e_pair)
    have eH2 : H2 y = unifPullSym2CLM b hb (s + 6) (roundSpin2SynthH (s + 6) (y.1.1.1, y.2.1.1)) :=
      (congrFun (congrArg DFunLike.coe hH2) y).trans (congrArg (unifPullSym2CLM b hb (s + 6)) eW0)
    have eF5 : F5 y = V :=
      ((congrFun (congrArg DFunLike.coe hF5) y).trans (congrArg (kerrF5CLM b hb (s + 2)) eH2)).trans hV
    exact (congrFun (congrArg DFunLike.coe hS5) y).trans
      (congrArg (unifPushWeightedTracefreeCLM 3 b hb (s + 2)) eF5)
  have hp_y : ∀ z : SphereH s, projL2_s z = retractEvenL2CLM s (evenRetractCLM s z) :=
    fun z => congrFun (congrArg DFunLike.coe hproj_s) z
  have g1 : retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 :=
    ((congrArg (fun u => retractEvenL2CLM s (evenRetractCLM s (divDivKillingH s u))) hS5_y.symm).trans
      (hp_y (divDivKillingH s (S5 y))).symm).trans h1
  have g2 : retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 3 b hb (s + 2) V))) = 0 :=
    ((congrArg (fun u => retractEvenL2CLM s (evenRetractCLM s (curlDivKillingH s u))) hS5_y.symm).trans
      (hp_y (curlDivKillingH s (S5 y))).symm).trans h2
  exact ⟨g1, g2⟩

set_option backward.isDefEq.respectTransparency true in
private lemma subextremalQShearCLM_apply_eq_zero (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (y : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (V : Sym2KillingH (s + 2))
    (hV : kerrF2Sym2CLM b hb (s + 2)
        (unifPullSym2CLM b hb (s + 4) (roundSpin2SynthH (s + 4) (y.1.1.1.1, y.1.2.1.1))) +
      kerrF2OmegaCLM b hb (s + 2) ((2 : ℝ) • unifPullScalarCLM b hb (s + 4) y.2.1) = V)
    (hy : subextremalQShearCLM b hb s y = 0) :
    retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 ∧
    retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 ∧
    evenRetractCLM (s + 2) (unifPushTraceCLM b hb (s + 2) V) = 0 := by
  let Dom := (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)
  obtain ⟨fst_u1, hfu1⟩ : ∃ fst_u1 : Dom →L[ℝ] SphereH (s + 6),
      fst_u1 = (SphereEvenSubmodule (s + 6)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
          ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) := ⟨_, rfl⟩
  obtain ⟨snd_u2, hfu2⟩ : ∃ snd_u2 : Dom →L[ℝ] SphereH (s + 6),
      snd_u2 = (SphereEvenSubmodule (s + 6)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
          ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))) := ⟨_, rfl⟩
  obtain ⟨trd_G, htrd⟩ : ∃ trd_G : Dom →L[ℝ] SphereH (s + 4),
      trd_G = (SphereEvenSubmodule (s + 4)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _) := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : Dom →L[ℝ] Sym2KillingH (s + 4),
      W0 = (roundSpin2SynthH (s + 4)).comp (fst_u1.prod snd_u2) := ⟨_, rfl⟩
  obtain ⟨H1, hH1⟩ : ∃ H1 : Dom →L[ℝ] Sym2KillingH (s + 4),
      H1 = (unifPullSym2CLM b hb (s + 4)).comp W0 := ⟨_, rfl⟩
  obtain ⟨om_in, hom⟩ : ∃ om_in : Dom →L[ℝ] SphereH (s + 4),
      om_in = (2 : ℝ) • ((unifPullScalarCLM b hb (s + 4)).comp trd_G) := ⟨_, rfl⟩
  obtain ⟨F2_tot, hF2⟩ : ∃ F2_tot : Dom →L[ℝ] Sym2KillingH (s + 2),
      F2_tot = (kerrF2Sym2CLM b hb (s + 2)).comp H1 + (kerrF2OmegaCLM b hb (s + 2)).comp om_in := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : Dom →L[ℝ] Sym2KillingH (s + 2),
      S2 = (unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp F2_tot := ⟨_, rfl⟩
  obtain ⟨projL2_s, hproj_s⟩ : ∃ projL2_s : SphereH s →L[ℝ] SphereEvenL2H s,
      projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s) := ⟨_, rfl⟩
  have hQ : subextremalQShearCLM b hb s =
      ((((-1 / 2 : ℝ) • (projL2_s.comp ((divDivKillingH s).comp S2))).prod
        ((-1 / 2 : ℝ) • (projL2_s.comp ((curlDivKillingH s).comp S2)))).prod
       ((-1 / 2 : ℝ) • ((evenRetractCLM (s + 2)).comp
         ((unifPushTraceCLM b hb (s + 2)).comp F2_tot)))) := by
    unfold subextremalQShearCLM; dsimp only
    rw [← hfu1, ← hfu2, ← htrd, ← hW0, ← hH1, ← hom, ← hF2, ← hS2, ← hproj_s]
  rw [hQ] at hy
  have hy1 := congrArg (fun z => z.1.1) hy
  have hy2 := congrArg (fun z => z.1.2) hy
  have hy3 := congrArg Prod.snd hy
  simp only [ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    _root_.smul_apply, Prod.fst_zero, Prod.snd_zero] at hy1 hy2 hy3
  have h1 := (smul_eq_zero.mp hy1).resolve_left (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h2 := (smul_eq_zero.mp hy2).resolve_left (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have h3 := (smul_eq_zero.mp hy3).resolve_left (by norm_num : (-1 / 2 : ℝ) ≠ 0)
  have hF2_y : F2_tot y = V := by
    have eu1 : fst_u1 y = y.1.1.1.1 := by rw [hfu1]; rfl
    have eu2 : snd_u2 y = y.1.2.1.1 := by rw [hfu2]; rfl
    have etrd : trd_G y = y.2.1 := by rw [htrd]; rfl
    have e_pair : (fst_u1.prod snd_u2) y = (y.1.1.1.1, y.1.2.1.1) := Prod.ext eu1 eu2
    have eW0 : W0 y = roundSpin2SynthH (s + 4) (y.1.1.1.1, y.1.2.1.1) :=
      (congrFun (congrArg DFunLike.coe hW0) y).trans (congrArg (roundSpin2SynthH (s + 4)) e_pair)
    have eH1 : H1 y = unifPullSym2CLM b hb (s + 4) (roundSpin2SynthH (s + 4) (y.1.1.1.1, y.1.2.1.1)) :=
      (congrFun (congrArg DFunLike.coe hH1) y).trans (congrArg (unifPullSym2CLM b hb (s + 4)) eW0)
    have eom : om_in y = (2 : ℝ) • unifPullScalarCLM b hb (s + 4) y.2.1 :=
      (congrFun (congrArg DFunLike.coe hom) y).trans
        (congrArg (fun u => (2 : ℝ) • unifPullScalarCLM b hb (s + 4) u) etrd)
    have eF2 : F2_tot y = kerrF2Sym2CLM b hb (s + 2) (H1 y) + kerrF2OmegaCLM b hb (s + 2) (om_in y) :=
      congrFun (congrArg DFunLike.coe hF2) y
    exact (eF2.trans (congrArg₂ (· + ·)
      (congrArg (kerrF2Sym2CLM b hb (s + 2)) eH1)
      (congrArg (kerrF2OmegaCLM b hb (s + 2)) eom))).trans hV
  have hS2_y : S2 y = unifPushWeightedTracefreeCLM 2 b hb (s + 2) V :=
    (congrFun (congrArg DFunLike.coe hS2) y).trans
      (congrArg (unifPushWeightedTracefreeCLM 2 b hb (s + 2)) hF2_y)
  have hp_y : ∀ z : SphereH s, projL2_s z = retractEvenL2CLM s (evenRetractCLM s z) :=
    fun z => congrFun (congrArg DFunLike.coe hproj_s) z
  have g1 : retractEvenL2CLM s (evenRetractCLM s
      (divDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 :=
    ((congrArg (fun u => retractEvenL2CLM s (evenRetractCLM s (divDivKillingH s u))) hS2_y.symm).trans
      (hp_y (divDivKillingH s (S2 y))).symm).trans h1
  have g2 : retractEvenL2CLM s (evenRetractCLM s
      (curlDivKillingH s (unifPushWeightedTracefreeCLM 2 b hb (s + 2) V))) = 0 :=
    ((congrArg (fun u => retractEvenL2CLM s (evenRetractCLM s (curlDivKillingH s u))) hS2_y.symm).trans
      (hp_y (curlDivKillingH s (S2 y))).symm).trans h2
  have g3 : evenRetractCLM (s + 2) (unifPushTraceCLM b hb (s + 2) V) = 0 :=
    (congrArg (fun u => evenRetractCLM (s + 2) (unifPushTraceCLM b hb (s + 2) u)) hF2_y.symm).trans h3
  exact ⟨g1, g2, g3⟩

set_option backward.isDefEq.respectTransparency true in
/-- **Complete Smooth Pointwise Horizon Reduction of `ker (subextremalPSubCLM)`**:
Every `x ∈ ker (subextremalPSubCLM b hb s)` arises from smooth `R_π`-even potentials `f₁, f₂`
(`⊥ {1, ω₂}`) whose `g_ℋ(b)`-tracefree horizon tensor `H₂ = unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)`
satisfies the pointwise tracefree `kerrF5Pointwise` equation on `stereoDisk2 4` in both charts
`c ∈ {true, false}`; and vanishing of `H₂`'s planar components on `stereoDisk2 4` implies `x = 0`. -/
theorem ker_subextremalPSubCLM_pointwise (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (hx : subextremalPSubCLM b hb s x = 0) :
    ∃ (f₁ f₂ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      x.1.1.1 = smoothToSphereH (s + 8) f₁ ∧
      x.2.1.1 = smoothToSphereH (s + 8) f₂ ∧
      let H₂ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let H22 := fun c => planar22OfKilling c (fun a d => (H₂ a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (H₂ a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (H₂ a d).chart c)
      (∀ (c : Bool) (p : Pt2),
        H22 c (halfTurn2 p) = H22 c p ∧
        H23 c (halfTurn2 p) = H23 c p ∧
        H33 c (halfTurn2 p) = H33 c p) ∧
      (∀ (c : Bool) (p : Pt2),
        unitKerrHorInv22 b p * H22 c p + 2 * unitKerrHorInv23 b p * H23 c p +
          unitKerrHorInv33 b p * H33 c p = 0) ∧
      (∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
        let F0 := kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p
        let F1 := kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p
        let F2 := kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p
        let tr := unitKerrHorInv22 b p * F0 + 2 * unitKerrHorInv23 b p * F1 +
          unitKerrHorInv33 b p * F2
        F0 - (1 / 2 : ℝ) * tr * unitKerrHorG22 b p = 0 ∧
        F1 - (1 / 2 : ℝ) * tr * unitKerrHorG23 b p = 0 ∧
        F2 - (1 / 2 : ℝ) * tr * unitKerrHorG33 b p = 0) ∧
      ((∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0) → x = 0) := by
  obtain ⟨f₁, f₂, x₀, hf₁, hf₂, ho1, hw1, ho2, hw2, hx1, hx2, hx0_1, hx0_2, hx0⟩ :=
    exists_smooth_of_ker_subextremalPSubCLM b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  let H₂ := unifPullSym2Smooth b W₀
  let H22 := fun c => planar22OfKilling c (fun a d => (H₂ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₂ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₂ a d).chart c)
  obtain ⟨hH_ht, hH_tr, hH_inj⟩ :=
    planar_unifPullSym2Smooth_tracefree_and_inj b hb f₁ f₂ hf₁ hf₂
  obtain ⟨F5, hF5_eq, hF5_ch⟩ := (kerrLiftedCLMs_smooth_eval b hb).2.2 (0 + 2) H₂
  have hH_cd : ∀ c : Bool,
      ContDiff ℝ smoothOrder (H22 c) ∧
      ContDiff ℝ smoothOrder (H23 c) ∧
      ContDiff ℝ smoothOrder (H33 c) := fun c => by
    have hcd := fun a d => (H₂ a d).smooth c
    have hw : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
    refine ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
  have hF5_ht : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 (halfTurn2 p) =
        kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p ∧
      kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 (halfTurn2 p) =
        kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p ∧
      kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 (halfTurn2 p) =
        kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p := fun c p hp =>
    ⟨(kerrF2_and_kerrF5_halfTurn2_on b hb c (ω_in := fun _ => (0 : ℝ))
        (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        contDiff_const (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (fun _ => rfl) hp 0).2.2,
     (kerrF2_and_kerrF5_halfTurn2_on b hb c (ω_in := fun _ => (0 : ℝ))
        (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        contDiff_const (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (fun _ => rfl) hp 1).2.2,
     (kerrF2_and_kerrF5_halfTurn2_on b hb c (ω_in := fun _ => (0 : ℝ))
        (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        contDiff_const (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (fun _ => rfl) hp 2).2.2⟩
  have hF5_V :
      kerrF5CLM b hb (0 + 2) (unifPullSym2CLM b hb (0 + 6)
        (roundSpin2SynthH (0 + 6) (x₀.1.1.1, x₀.2.1.1))) =
      smoothToSym2KillingH (0 + 2) F5 := by
    have e1 : x₀.1.1.1 = smoothToSphereH ((0 + 6) + 2) f₁ := hx0_1
    have e2 : x₀.2.1.1 = smoothToSphereH ((0 + 6) + 2) f₂ := hx0_2
    have e3 : smoothToSym2KillingH (0 + 6) H₂ = smoothToSym2KillingH ((0 + 2) + 4) H₂ := rfl
    rw [e1, e2, roundSpin2SynthH_smooth (0 + 6) f₁ f₂,
        unifPullSym2CLM_smooth b hb (0 + 6) W₀, e3, hF5_eq]
  obtain ⟨hdiv0, hcurl0⟩ :=
    subextremalPSubCLM_apply_eq_zero b hb 0 x₀ (smoothToSym2KillingH (0 + 2) F5) hF5_V hx0
  have hpt := (unifPush_vanishing_of_disk4_planar 3 b hb F5
    (fun c => kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0)
    (fun c => kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1)
    (fun c => kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2)
    hF5_ch hF5_ht hdiv0 hcurl0).1
  refine ⟨f₁, f₂, hf₁, hf₂, ho1, hw1, ho2, hw2, hx1, hx2, hH_ht, hH_tr, hpt, fun hH0 => ?_⟩
  obtain ⟨hu1, hu2⟩ := eq_zero_of_roundSpin2SynthSmooth_eq_zero (r := s + 4)
    x.1 x.2 f₁ f₂ hx1 hx2 (hH_inj hH0)
  exact Prod.ext hu1 hu2

set_option backward.isDefEq.respectTransparency true in
/-- **Complete Smooth Pointwise Horizon Reduction of `ker (subextremalQShearCLM)`**:
Every `x ∈ ker (subextremalQShearCLM b hb s)` arises from smooth `R_π`-even potentials `f₁, f₂, g₀`
(`f₁, f₂ ⊥ {1, ω₂}`) whose `g_ℋ(b)`-tracefree horizon tensor `H₁` and lapse scalar `ω_in` satisfy
`kerrF2Sym2Pointwise + kerrF2OmegaPointwise = 0` on `stereoDisk2 4` in both charts `c ∈ {true, false}`;
and vanishing of `H₁` and `ω_in` on `stereoDisk2 4` implies `x = 0`. -/
theorem ker_subextremalQShearCLM_pointwise (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (hx : subextremalQShearCLM b hb s x = 0) :
    ∃ (f₁ f₂ g₀ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      SmoothSphereFn.halfTurnLinear g₀ = g₀ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      x.1.1.1.1 = smoothToSphereH (s + 6) f₁ ∧
      x.1.2.1.1 = smoothToSphereH (s + 6) f₂ ∧
      x.2.1 = smoothToSphereH (s + 4) g₀ ∧
      let H₁ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
      let H22 := fun c => planar22OfKilling c (fun a d => (H₁ a d).chart c)
      let H23 := fun c => planar23OfKilling c (fun a d => (H₁ a d).chart c)
      let H33 := fun c => planar33OfKilling c (fun a d => (H₁ a d).chart c)
      (∀ (c : Bool) (p : Pt2),
        H22 c (halfTurn2 p) = H22 c p ∧
        H23 c (halfTurn2 p) = H23 c p ∧
        H33 c (halfTurn2 p) = H33 c p ∧
        ω_in.chart c (halfTurn2 p) = ω_in.chart c p) ∧
      (∀ (c : Bool) (p : Pt2),
        unitKerrHorInv22 b p * H22 c p + 2 * unitKerrHorInv23 b p * H23 c p +
          unitKerrHorInv33 b p * H33 c p = 0) ∧
      (∀ (c : Bool) (i : Fin 3), ∀ p ∈ stereoDisk2 4,
        kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) i p +
          kerrF2OmegaPointwise b hb c (ω_in.chart c) i p = 0) ∧
      ((∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
          H22 c p = 0 ∧ H23 c p = 0 ∧ H33 c p = 0 ∧ ω_in.chart c p = 0) → x = 0) := by
  obtain ⟨f₁, f₂, g₀, x₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2,
    hx1, hx2, hxG, hx0_1, hx0_2, hx0_G, hx0⟩ :=
    exists_smooth_of_ker_subextremalQShearCLM b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  let H₁ := unifPullSym2Smooth b W₀
  let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
  let H22 := fun c => planar22OfKilling c (fun a d => (H₁ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₁ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₁ a d).chart c)
  obtain ⟨hH_ht, hH_tr, hH_inj⟩ :=
    planar_unifPullSym2Smooth_tracefree_and_inj b hb f₁ f₂ hf₁ hf₂
  have hω_ev : SmoothSphereFn.halfTurnLinear ω_in = ω_in := by
    dsimp [ω_in]; rw [map_smul, halfTurnLinear_unifPullScalarSmooth b g₀ hg₀]
  have hω_ht : ∀ (c : Bool) (p : Pt2), ω_in.chart c (halfTurn2 p) = ω_in.chart c p := fun c p =>
    congrFun (congrArg (fun g => g.chart c) hω_ev) p
  obtain ⟨F2s, hF2s_eq, hF2s_ch⟩ := ((kerrLiftedCLMs_smooth_eval b hb).1 (0 + 2) H₁).1
  obtain ⟨F2o, hF2o_eq, hF2o_ch⟩ := ((kerrLiftedCLMs_smooth_eval b hb).2.1 (0 + 2) ω_in).1
  let F2 : Sym2KillingL := fun a d => F2s a d + F2o a d
  let F2_fn : Fin 3 → Bool → Pt2 → ℝ := fun i c p =>
    kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) i p +
      kerrF2OmegaPointwise b hb c (ω_in.chart c) i p
  have hF2_ch : ∀ (c : Bool) (a d : Fin 3), ∀ p ∈ stereoDisk2 4,
      (F2 a d).chart c p =
        killingChartOfPlanar c (F2_fn 0 c) (F2_fn 1 c) (F2_fn 2 c) a d p := by
    intro c a d p hp
    change (F2s a d).chart c p + (F2o a d).chart c p = _
    rw [hF2s_ch c a d p hp, hF2o_ch c a d p hp]
    dsimp [F2_fn]
    unfold killingChartOfPlanar; ring
  have hH_cd : ∀ c : Bool,
      ContDiff ℝ smoothOrder (H22 c) ∧
      ContDiff ℝ smoothOrder (H23 c) ∧
      ContDiff ℝ smoothOrder (H33 c) := fun c => by
    have hcd := fun a d => (H₁ a d).smooth c
    have hw : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
    refine ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
  have hF2_ht : ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      F2_fn 0 c (halfTurn2 p) = F2_fn 0 c p ∧
      F2_fn 1 c (halfTurn2 p) = F2_fn 1 c p ∧
      F2_fn 2 c (halfTurn2 p) = F2_fn 2 c p := by
    intro c p hp
    have ht_i := fun i : Fin 3 =>
      kerrF2_and_kerrF5_halfTurn2_on b hb c (hH_cd c).1 (hH_cd c).2.1 (hH_cd c).2.2
        (ω_in.smooth c) (fun q => (hH_ht c q).1) (fun q => (hH_ht c q).2.1)
        (fun q => (hH_ht c q).2.2) (hω_ht c) hp i
    exact ⟨by dsimp [F2_fn]; rw [(ht_i 0).1, (ht_i 0).2.1],
           by dsimp [F2_fn]; rw [(ht_i 1).1, (ht_i 1).2.1],
           by dsimp [F2_fn]; rw [(ht_i 2).1, (ht_i 2).2.1]⟩
  have hF2_V :
      kerrF2Sym2CLM b hb (0 + 2)
        (unifPullSym2CLM b hb (0 + 4) (roundSpin2SynthH (0 + 4) (x₀.1.1.1.1, x₀.1.2.1.1))) +
      kerrF2OmegaCLM b hb (0 + 2) ((2 : ℝ) • unifPullScalarCLM b hb (0 + 4) x₀.2.1) =
      smoothToSym2KillingH (0 + 2) F2 := by
    have e1 : x₀.1.1.1.1 = smoothToSphereH ((0 + 4) + 2) f₁ := hx0_1
    have e2 : x₀.1.2.1.1 = smoothToSphereH ((0 + 4) + 2) f₂ := hx0_2
    have eG : x₀.2.1 = smoothToSphereH (0 + 4) g₀ := hx0_G
    have e3 : smoothToSym2KillingH (0 + 4) H₁ = smoothToSym2KillingH ((0 + 2) + 2) H₁ := rfl
    have e4 : smoothToSphereH (0 + 4) ω_in = smoothToSphereH ((0 + 2) + 2) ω_in := rfl
    rw [e1, e2, eG, roundSpin2SynthH_smooth (0 + 4) f₁ f₂,
        unifPullSym2CLM_smooth b hb (0 + 4) W₀, e3, hF2s_eq,
        unifPullScalarCLM_smooth b hb (0 + 4) g₀, ← smoothToSphereH_smul, e4, hF2o_eq]
    ext a d; simp [F2, smoothToSym2KillingH, smoothToSphereH_add]
  obtain ⟨hdiv0, hcurl0, htr0⟩ :=
    subextremalQShearCLM_apply_eq_zero b hb 0 x₀ (smoothToSym2KillingH (0 + 2) F2) hF2_V hx0
  have hpt := (unifPush_vanishing_of_disk4_planar 2 b hb F2
    (F2_fn 0) (F2_fn 1) (F2_fn 2) hF2_ch hF2_ht hdiv0 hcurl0).2 htr0
  refine ⟨f₁, f₂, g₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2, hx1, hx2, hxG,
    fun c p => ⟨(hH_ht c p).1, (hH_ht c p).2.1, (hH_ht c p).2.2, hω_ht c p⟩,
    hH_tr, fun c i p hp => by
      fin_cases i
      · exact (hpt c p hp).1
      · exact (hpt c p hp).2.1
      · exact (hpt c p hp).2.2,
    fun hzero => ?_⟩
  obtain ⟨hu1, hu2⟩ := eq_zero_of_roundSpin2SynthSmooth_eq_zero (r := s + 2)
    x.1.1 x.1.2 f₁ f₂ hx1 hx2
    (hH_inj fun c p hp => ⟨(hzero c p hp).1, (hzero c p hp).2.1, (hzero c p hp).2.2.1⟩)
  have hg0_zero : g₀ = 0 :=
    eq_zero_of_unifPullScalarSmooth_disk4_eq_zero b hb g₀ fun c p hp => (hzero c p hp).2.2.2
  have hG_zero : x.2 = 0 := by
    apply Subtype.ext
    rw [hxG, hg0_zero, smoothToSphereH_zero, Submodule.coe_zero]
  exact Prod.ext (Prod.ext hu1 hu2) hG_zero

/-! ### 6. Two-Chart Cylindrical Pullback, Azimuthal Fourier Completeness, and Teukolsky–Starobinsky Mode Injectivity -/

/-- General `2 × 2` invertible Jacobian `M = [[m22, m23], [m32, m33]]` with inverse
`N = [[n22, n23], [n32, n33]]`: exact algebraic covariance of `Δ₀`, Stage-1 drift trace,
Stage-1/4 shift-vector inversion, and Stage-2/5 `linStage2MatEntry` contraction. -/
private lemma linStages_alg_pull2D_gen
    {m22 m23 m32 m33 n22 n23 n32 n33 : ℝ}
    (hmn1 : m22 * n22 + m23 * n32 = 1)
    (hmn2 : m22 * n23 + m23 * n33 = 0)
    (hmn3 : m32 * n22 + m33 * n32 = 0)
    (hmn4 : m32 * n23 + m33 * n33 = 1)
    {g0 g1 g2 : ℝ} (hΔ : g0 * g2 - g1 ^ 2 ≠ 0) :
    let ps0 := fun t0 t1 t2 : ℝ => m22 ^ 2 * t0 + 2 * m22 * m32 * t1 + m32 ^ 2 * t2
    let ps1 := fun t0 t1 t2 : ℝ => m22 * m23 * t0 + (m22 * m33 + m23 * m32) * t1 + m32 * m33 * t2
    let ps2 := fun t0 t1 t2 : ℝ => m23 ^ 2 * t0 + 2 * m23 * m33 * t1 + m33 ^ 2 * t2
    let pv2 := fun v2 v3 : ℝ => n22 * v2 + n23 * v3
    let pv3 := fun v2 v3 : ℝ => n32 * v2 + n33 * v3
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
        m22 * (δg0 * b2 + δg1 * b3) + m32 * (δg1 * b2 + δg2 * b3) ∧
      ps1 δg0 δg1 δg2 * pv2 b2 b3 + ps2 δg0 δg1 δg2 * pv3 b2 b3 =
        m23 * (δg0 * b2 + δg1 * b3) + m33 * (δg1 * b2 + δg2 * b3)) ∧
    (∀ q2 q3 : ℝ,
      -(gN2 * (m22 * q2 + m32 * q3) - gN1 * (m23 * q2 + m33 * q3)) / ΔN =
        pv2 (-(g2 * q2 - g1 * q3) / Δ) (-(-g1 * q2 + g0 * q3) / Δ) ∧
      -(-gN1 * (m22 * q2 + m32 * q3) + gN0 * (m23 * q2 + m33 * q3)) / ΔN =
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
  let detM := m22 * m33 - m23 * m32
  have hdet_prod : detM * (n22 * n33 - n23 * n32) = 1 := by
    dsimp [detM]
    calc (m22 * m33 - m23 * m32) * (n22 * n33 - n23 * n32)
        = (m22 * n22 + m23 * n32) * (m32 * n23 + m33 * n33) -
          (m22 * n23 + m23 * n33) * (m32 * n22 + m33 * n32) := by ring
      _ = 1 := by rw [hmn1, hmn2, hmn3, hmn4]; ring
  have hdetM_ne : detM ≠ 0 := left_ne_zero_of_mul_eq_one hdet_prod
  have hm33_eq : m33 = detM * n22 := by
    dsimp [detM]; linear_combination -m33 * hmn1 + m23 * hmn3
  have hm23_eq : m23 = -detM * n23 := by
    dsimp [detM]; linear_combination m33 * hmn2 - m23 * hmn4
  have hm32_eq : m32 = -detM * n32 := by
    dsimp [detM]; linear_combination m22 * hmn3 - m32 * hmn1
  have hm22_eq : m22 = detM * n33 := by
    dsimp [detM]; linear_combination -m22 * hmn4 + m32 * hmn2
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
        (m22 * δg0 + m32 * δg1) * b2 * hmn1 + (m22 * δg0 + m32 * δg1) * b3 * hmn2 +
        (m22 * δg1 + m32 * δg2) * b2 * hmn3 + (m22 * δg1 + m32 * δg2) * b3 * hmn4
    · linear_combination
        (m23 * δg0 + m33 * δg1) * b2 * hmn1 + (m23 * δg0 + m33 * δg1) * b3 * hmn2 +
        (m23 * δg1 + m33 * δg2) * b2 * hmn3 + (m23 * δg1 + m33 * δg2) * b3 * hmn4
  · constructor
    · have hnum : gN2 * (m22 * q2 + m32 * q3) - gN1 * (m23 * q2 + m33 * q3) =
          detM * (m33 * (g2 * q2 - g1 * q3) - m23 * (-g1 * q2 + g0 * q3)) := by
        dsimp [gN1, gN2, ps1, ps2, detM]; ring
      rw [hnum, hm33_eq, hm23_eq, hΔN_eq]
      dsimp [pv2]; field_simp [hdetM_ne, hΔ]; ring
    · have hnum : -gN1 * (m22 * q2 + m32 * q3) + gN0 * (m23 * q2 + m33 * q3) =
          detM * (-m32 * (g2 * q2 - g1 * q3) + m22 * (-g1 * q2 + g0 * q3)) := by
        dsimp [gN0, gN1, ps0, ps1, detM]; ring
      rw [hnum, hm32_eq, hm22_eq, hΔN_eq]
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

private def cylRho (c : Bool) (y : ℝ) : ℝ :=
  Real.sqrt ((1 - poleSign c * y) / (1 + poleSign c * y))

private def cylDrho (c : Bool) (y : ℝ) : ℝ :=
  -poleSign c / ((1 + poleSign c * y) ^ 2 * cylRho c y)

private def cylJac22 (c : Bool) (x : Vec4) : ℝ := cylDrho c (x 2) * Real.cos (x 3)
private def cylJac23 (c : Bool) (x : Vec4) : ℝ := -cylRho c (x 2) * Real.sin (x 3)
private def cylJac32 (c : Bool) (x : Vec4) : ℝ := cylDrho c (x 2) * Real.sin (x 3)
private def cylJac33 (c : Bool) (x : Vec4) : ℝ := cylRho c (x 2) * Real.cos (x 3)

private def cylInvJac22 (c : Bool) (x : Vec4) : ℝ := Real.cos (x 3) / cylDrho c (x 2)
private def cylInvJac23 (c : Bool) (x : Vec4) : ℝ := Real.sin (x 3) / cylDrho c (x 2)
private def cylInvJac32 (c : Bool) (x : Vec4) : ℝ := -Real.sin (x 3) / cylRho c (x 2)
private def cylInvJac33 (c : Bool) (x : Vec4) : ℝ := Real.cos (x 3) / cylRho c (x 2)

private def cylPullSym22 (c : Bool) (t22 t23 t33 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  (cylJac22 c x) ^ 2 * t22 sx + 2 * cylJac22 c x * cylJac32 c x * t23 sx +
    (cylJac32 c x) ^ 2 * t33 sx

private def cylPullSym23 (c : Bool) (t22 t23 t33 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  cylJac22 c x * cylJac23 c x * t22 sx +
    (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * t23 sx +
    cylJac32 c x * cylJac33 c x * t33 sx

private def cylPullSym33 (c : Bool) (t22 t23 t33 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  (cylJac23 c x) ^ 2 * t22 sx + 2 * cylJac23 c x * cylJac33 c x * t23 sx +
    (cylJac33 c x) ^ 2 * t33 sx

private def cylPullVec2 (c : Bool) (v2 v3 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  cylInvJac22 c x * v2 sx + cylInvJac23 c x * v3 sx

private def cylPullVec3 (c : Bool) (v2 v3 : Vec4 → ℝ) (x : Vec4) : ℝ :=
  let sx := cylToStereo4 c x
  cylInvJac32 c x * v2 sx + cylInvJac33 c x * v3 sx

private def cylPullbackJetData4 (c : Bool) (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   x := J.Ω₀ (cylToStereo4 c x)
  g22    := cylPullSym22 c J.g22 J.g23 J.g33
  g23    := cylPullSym23 c J.g22 J.g23 J.g33
  g33    := cylPullSym33 c J.g22 J.g23 J.g33
  b12    := cylPullVec2 c J.b12 J.b13
  b13    := cylPullVec3 c J.b12 J.b13
  k22    := cylPullSym22 c J.k22 J.k23 J.k33
  k23    := cylPullSym23 c J.k22 J.k23 J.k33
  k33    := cylPullSym33 c J.k22 J.k23 J.k33
  w1   x := J.w1 (cylToStereo4 c x)
  b22    := cylPullVec2 c J.b22 J.b23
  b23    := cylPullVec3 c J.b22 J.b23
  h22    := cylPullSym22 c J.h22 J.h23 J.h33
  h23    := cylPullSym23 c J.h22 J.h23 J.h33
  h33    := cylPullSym33 c J.h22 J.h23 J.h33
  w2   x := J.w2 (cylToStereo4 c x)
  b32    := cylPullVec2 c J.b32 J.b33
  b33    := cylPullVec3 c J.b32 J.b33
  tau3 x := J.tau3 (cylToStereo4 c x)

private lemma cylRho_pos_and_drho_ne (c : Bool) {y : ℝ} (hy : |y| < 1) :
    0 < cylRho c y ∧ cylRho c y ≠ 0 ∧ cylDrho c y ≠ 0 ∧ 0 < 1 + poleSign c * y := by
  have hlt := abs_lt.mp hy
  have h1my : 0 < 1 - poleSign c * y := by cases c <;> simp [poleSign] <;> linarith
  have h1py : 0 < 1 + poleSign c * y := by cases c <;> simp [poleSign] <;> linarith
  have hρ : 0 < cylRho c y := Real.sqrt_pos.mpr (div_pos h1my h1py)
  have hε : poleSign c ≠ 0 := by cases c <;> simp [poleSign]
  refine ⟨hρ, ne_of_gt hρ, ?_, h1py⟩
  unfold cylDrho
  exact div_ne_zero (neg_ne_zero.mpr hε) (mul_ne_zero (pow_ne_zero 2 (ne_of_gt h1py)) (ne_of_gt hρ))

private lemma cylJac_inv_identities (c : Bool) {x : Vec4} (hx : |x 2| < 1) :
    cylJac22 c x * cylInvJac22 c x + cylJac23 c x * cylInvJac32 c x = 1 ∧
    cylJac22 c x * cylInvJac23 c x + cylJac23 c x * cylInvJac33 c x = 0 ∧
    cylJac32 c x * cylInvJac22 c x + cylJac33 c x * cylInvJac32 c x = 0 ∧
    cylJac32 c x * cylInvJac23 c x + cylJac33 c x * cylInvJac33 c x = 1 := by
  obtain ⟨_, hρ_ne, hdr_ne, _⟩ := cylRho_pos_and_drho_ne c hx
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  unfold cylJac22 cylJac23 cylJac32 cylJac33 cylInvJac22 cylInvJac23 cylInvJac32 cylInvJac33
  refine ⟨?_, ?_, ?_, ?_⟩
  · field_simp [hρ_ne, hdr_ne]; linear_combination hcs
  · field_simp [hρ_ne, hdr_ne]; ring
  · field_simp [hρ_ne, hdr_ne]; ring
  · field_simp [hρ_ne, hdr_ne]; linear_combination hcs

private lemma projH4_cylToStereo4 (c : Bool) (x : Vec4) :
    projH4 (cylToStereo4 c x) = cylToStereo4 c (projH4 x) := by
  ext i
  fin_cases i <;> simp [cylToStereo4, projH4_zero, projH4_one, projH4_two, projH4_three]

private lemma pullback_cylToStereo4_jetDoubleNullMetric4_eq (c : Bool) (J : DoubleNullJetData4)
    {x : Vec4} (hx : |x 2| < 1) :
    pullbackSym2_4 (cylToStereo4 c) (jetDoubleNullMetric4 J) x =
      jetDoubleNullMetric4 (cylPullbackJetData4 c J) x := by
  let J' := cylPullbackJetData4 c J
  let sx := cylToStereo4 c x
  have hx0 : sx 0 = x 0 := by simp [sx, cylToStereo4]
  have hp : projH4 sx = cylToStereo4 c (projH4 x) := projH4_cylToStereo4 c x
  obtain ⟨hmn1, hmn2, hmn3, hmn4⟩ := cylJac_inv_identities c hx
  have hΩ : jetOmega4 J' x = jetOmega4 J sx := by
    simp [J', sx, jetOmega4, cylPullbackJetData4, hx0, hp]
  have hβ2 : jetBeta2 J' x = cylInvJac22 c x * jetBeta2 J sx + cylInvJac23 c x * jetBeta3 J sx := by
    simp only [J', sx, jetBeta2, jetBeta3, cylPullbackJetData4, cylPullVec2,
      cylInvJac22, cylInvJac23, projH4_two, projH4_three, hx0, hp]
    ring
  have hβ3 : jetBeta3 J' x = cylInvJac32 c x * jetBeta2 J sx + cylInvJac33 c x * jetBeta3 J sx := by
    simp only [J', sx, jetBeta2, jetBeta3, cylPullbackJetData4, cylPullVec3,
      cylInvJac32, cylInvJac33, projH4_two, projH4_three, hx0, hp]
    ring
  have hγ22 : jetGamma22 J' x =
      (cylJac22 c x) ^ 2 * jetGamma22 J sx + 2 * cylJac22 c x * cylJac32 c x * jetGamma23 J sx +
        (cylJac32 c x) ^ 2 * jetGamma33 J sx := by
    simp only [J', sx, jetGamma22, jetGamma23, jetGamma33, cylPullbackJetData4, cylPullSym22,
      cylJac22, cylJac32, projH4_two, projH4_three, hx0, hp]
    ring
  have hγ23 : jetGamma23 J' x =
      cylJac22 c x * cylJac23 c x * jetGamma22 J sx +
        (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * jetGamma23 J sx +
        cylJac32 c x * cylJac33 c x * jetGamma33 J sx := by
    simp only [J', sx, jetGamma22, jetGamma23, jetGamma33, cylPullbackJetData4, cylPullSym23,
      cylJac22, cylJac23, cylJac32, cylJac33, projH4_two, projH4_three, hx0, hp]
    ring
  have hγ33 : jetGamma33 J' x =
      (cylJac23 c x) ^ 2 * jetGamma22 J sx + 2 * cylJac23 c x * cylJac33 c x * jetGamma23 J sx +
        (cylJac33 c x) ^ 2 * jetGamma33 J sx := by
    simp only [J', sx, jetGamma22, jetGamma23, jetGamma33, cylPullbackJetData4, cylPullSym33,
      cylJac23, cylJac33, projH4_two, projH4_three, hx0, hp]
    ring
  have hs2 : -(jetGamma22 J' x * jetBeta2 J' x + jetGamma23 J' x * jetBeta3 J' x) =
      cylJac22 c x * (-(jetGamma22 J sx * jetBeta2 J sx + jetGamma23 J sx * jetBeta3 J sx)) +
      cylJac32 c x * (-(jetGamma23 J sx * jetBeta2 J sx + jetGamma33 J sx * jetBeta3 J sx)) := by
    rw [hγ22, hγ23, hβ2, hβ3]
    linear_combination
      -(cylJac22 c x * jetGamma22 J sx + cylJac32 c x * jetGamma23 J sx) * jetBeta2 J sx * hmn1 -
      (cylJac22 c x * jetGamma22 J sx + cylJac32 c x * jetGamma23 J sx) * jetBeta3 J sx * hmn2 -
      (cylJac22 c x * jetGamma23 J sx + cylJac32 c x * jetGamma33 J sx) * jetBeta2 J sx * hmn3 -
      (cylJac22 c x * jetGamma23 J sx + cylJac32 c x * jetGamma33 J sx) * jetBeta3 J sx * hmn4
  have hs3 : -(jetGamma23 J' x * jetBeta2 J' x + jetGamma33 J' x * jetBeta3 J' x) =
      cylJac23 c x * (-(jetGamma22 J sx * jetBeta2 J sx + jetGamma23 J sx * jetBeta3 J sx)) +
      cylJac33 c x * (-(jetGamma23 J sx * jetBeta2 J sx + jetGamma33 J sx * jetBeta3 J sx)) := by
    rw [hγ23, hγ33, hβ2, hβ3]
    linear_combination
      -(cylJac23 c x * jetGamma22 J sx + cylJac33 c x * jetGamma23 J sx) * jetBeta2 J sx * hmn1 -
      (cylJac23 c x * jetGamma22 J sx + cylJac33 c x * jetGamma23 J sx) * jetBeta3 J sx * hmn2 -
      (cylJac23 c x * jetGamma23 J sx + cylJac33 c x * jetGamma33 J sx) * jetBeta2 J sx * hmn3 -
      (cylJac23 c x * jetGamma23 J sx + cylJac33 c x * jetGamma33 J sx) * jetBeta3 J sx * hmn4
  have hq2 : cylJac22 c x * jetBeta2 J' x + cylJac23 c x * jetBeta3 J' x = jetBeta2 J sx := by
    rw [hβ2, hβ3]; linear_combination jetBeta2 J sx * hmn1 + jetBeta3 J sx * hmn2
  have hq3 : cylJac32 c x * jetBeta2 J' x + cylJac33 c x * jetBeta3 J' x = jetBeta3 J sx := by
    rw [hβ2, hβ3]; linear_combination jetBeta2 J sx * hmn3 + jetBeta3 J sx * hmn4
  have hg11 : jetGamma22 J' x * (jetBeta2 J' x) ^ 2 +
      2 * jetGamma23 J' x * jetBeta2 J' x * jetBeta3 J' x +
      jetGamma33 J' x * (jetBeta3 J' x) ^ 2 =
      jetGamma22 J sx * (jetBeta2 J sx) ^ 2 +
        2 * jetGamma23 J sx * jetBeta2 J sx * jetBeta3 J sx +
        jetGamma33 J sx * (jetBeta3 J sx) ^ 2 := by
    calc jetGamma22 J' x * (jetBeta2 J' x) ^ 2 +
          2 * jetGamma23 J' x * jetBeta2 J' x * jetBeta3 J' x +
          jetGamma33 J' x * (jetBeta3 J' x) ^ 2
        = jetGamma22 J sx * (cylJac22 c x * jetBeta2 J' x + cylJac23 c x * jetBeta3 J' x) ^ 2 +
          2 * jetGamma23 J sx * (cylJac22 c x * jetBeta2 J' x + cylJac23 c x * jetBeta3 J' x) *
            (cylJac32 c x * jetBeta2 J' x + cylJac33 c x * jetBeta3 J' x) +
          jetGamma33 J sx * (cylJac32 c x * jetBeta2 J' x + cylJac33 c x * jetBeta3 J' x) ^ 2 := by
          rw [hγ22, hγ23, hγ33]; ring
      _ = _ := by rw [hq2, hq3]
  have hjac : jacobianMat4 (cylToStereo4 c) x =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylJac22 c x, cylJac23 c x;
         0, 0, cylJac32 c x, cylJac33 c x] := by
    simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
      jacobianMat4_cylToStereo4 c hx
  dsimp only [J', sx] at hΩ hs2 hs3 hg11 hγ22 hγ23 hγ33
  ext a d
  unfold pullbackSym2_4
  rw [hjac]
  fin_cases a <;> fin_cases d <;>
    (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      jetDoubleNullMetric4, doubleNullMetric4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
     try rw [hΩ]
     try linarith [hs2, hs3, hg11, hγ22, hγ23, hγ33])

private lemma pullback_cylToStereo4_linJetMetric4_eq (c : Bool) (J δJ : DoubleNullJetData4)
    {x : Vec4} (hx : |x 2| < 1) :
    pullbackSym2_4 (cylToStereo4 c) (linJetMetric4 J δJ) x =
      linJetMetric4 (cylPullbackJetData4 c J) (cylPullbackJetData4 c δJ) x := by
  have haff : ∀ t : ℝ,
      cylPullbackJetData4 c (addJetData4 J (smulJetData4 t δJ)) =
      addJetData4 (cylPullbackJetData4 c J) (smulJetData4 t (cylPullbackJetData4 c δJ)) := by
    intro t
    cases J; cases δJ
    dsimp only [cylPullbackJetData4, addJetData4, smulJetData4]
    congr 1 <;> (ext w; dsimp [cylPullSym22, cylPullSym23, cylPullSym33,
      cylPullVec2, cylPullVec3]; ring)
  ext a d
  have hlhs : HasDerivAt
      (fun t : ℝ => pullbackSym2_4 (cylToStereo4 c)
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) x a d)
      (pullbackSym2_4 (cylToStereo4 c) (linJetMetric4 J δJ) x a d) 0 := by
    have hfn : (fun t : ℝ => pullbackSym2_4 (cylToStereo4 c)
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) x a d) =
        fun t : ℝ => ∑ μ : Fin 4, ∑ ν : Fin 4,
          jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))
            (cylToStereo4 c x) μ ν *
            (jacobianMat4 (cylToStereo4 c) x μ a * jacobianMat4 (cylToStereo4 c) x ν d) := by
      ext t; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
        Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
    rw [hfn]
    refine (HasDerivAt.fun_sum fun μ _ => HasDerivAt.fun_sum fun ν _ =>
      (hasDerivAt_jetDoubleNullMetric4 J δJ (cylToStereo4 c x) μ ν).mul_const _).congr_deriv ?_
    rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun μ _ =>
      Finset.sum_congr rfl fun ν _ => by unfold jacobianMat4; ring
  have hrhs : HasDerivAt
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (cylPullbackJetData4 c J)
          (smulJetData4 t (cylPullbackJetData4 c δJ))) x a d)
      (linJetMetric4 (cylPullbackJetData4 c J) (cylPullbackJetData4 c δJ) x a d) 0 :=
    hasDerivAt_jetDoubleNullMetric4 _ _ x a d
  have heq : (fun t : ℝ => pullbackSym2_4 (cylToStereo4 c)
        (jetDoubleNullMetric4 (addJetData4 J (smulJetData4 t δJ))) x a d) =
      (fun t : ℝ => jetDoubleNullMetric4
        (addJetData4 (cylPullbackJetData4 c J)
          (smulJetData4 t (cylPullbackJetData4 c δJ))) x a d) := by
    ext t
    rw [pullback_cylToStereo4_jetDoubleNullMetric4_eq c _ hx, haff t]
  rw [heq] at hlhs
  exact hlhs.unique hrhs

/-! #### 6B.1. Cylindrical Chart Slabs, North–South Transition Gluing, and Stage Covariance -/

/-- Open polar cylinder `{x ∈ ℝ⁴ | |x 2| < 1}` avoiding both coordinate poles `z = ±1`. -/
private def cylBand4 : Set Vec4 :=
  {x : Vec4 | |x 2| < 1}

/-- Chart-specific open cylindrical slab `{v ∈ (1/2, 3/2)}` with `z ∈ (-3/5, 1)` (`c = true`)
or `z ∈ (-1, 3/5)` (`c = false`), mapped by `cylToStereo4 c` into `cylH4 (1/2) (3/2) ⊆ cylH4 0 2`
and covering `(-1, 1)` across the two charts. -/
private def cylSlab4 (c : Bool) : Set Vec4 :=
  if c then
    {x : Vec4 | (1 / 2 : ℝ) < x 1 ∧ x 1 < (3 / 2 : ℝ) ∧ -(3 / 5 : ℝ) < x 2 ∧ x 2 < 1}
  else
    {x : Vec4 | (1 / 2 : ℝ) < x 1 ∧ x 1 < (3 / 2 : ℝ) ∧ -1 < x 2 ∧ x 2 < (3 / 5 : ℝ)}

private lemma isOpen_cylBand4 : IsOpen cylBand4 :=
  isOpen_lt (continuous_abs.comp (coordCLM4 2).continuous) continuous_const

private lemma isOpen_cylSlab4 (c : Bool) : IsOpen (cylSlab4 c) := by
  unfold cylSlab4
  split_ifs <;>
    exact (isOpen_lt continuous_const (coordCLM4 1).continuous).inter
      ((isOpen_lt (coordCLM4 1).continuous continuous_const).inter
        ((isOpen_lt continuous_const (coordCLM4 2).continuous).inter
          (isOpen_lt (coordCLM4 2).continuous continuous_const)))

private lemma cylSlab4_sub_band (c : Bool) : cylSlab4 c ⊆ cylBand4 := by
  intro x hx
  unfold cylSlab4 at hx; change |x 2| < 1
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hx
  · rcases hx with ⟨_, _, h3, h4⟩; rw [abs_lt]; exact ⟨by linarith, by linarith⟩
  · rcases hx with ⟨_, _, h3, h4⟩; rw [abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma projH4_mem_cylSlab4 (c : Bool) {x : Vec4} (hx : x ∈ cylSlab4 c) :
    projH4 x ∈ cylSlab4 c := by
  unfold cylSlab4 at hx ⊢
  cases c <;> simp only [↓reduceIte, Bool.false_eq_true] at hx ⊢
  · rcases hx with ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa [projH4_one] using h1, by simpa [projH4_one] using h2,
      by simpa [projH4_two] using h3, by simpa [projH4_two] using h4⟩
  · rcases hx with ⟨h1, h2, h3, h4⟩
    exact ⟨by simpa [projH4_one] using h1, by simpa [projH4_one] using h2,
      by simpa [projH4_two] using h3, by simpa [projH4_two] using h4⟩

private lemma mapsTo_cylToStereo4_cylSlab4 (c : Bool) :
    MapsTo (cylToStereo4 c) (cylSlab4 c) (cylH4 (1 / 2 : ℝ) (3 / 2 : ℝ)) := by
  intro x hx
  have hband : |x 2| < 1 := cylSlab4_sub_band c hx
  obtain ⟨_, _, _, h1py_pos⟩ := cylRho_pos_and_drho_ne c hband
  have hlt := abs_lt.mp hband
  have h1my_pos : 0 < 1 - poleSign c * x 2 := by
    cases c <;> simp [poleSign] <;> linarith
  have hq_nonneg : 0 ≤ (1 - poleSign c * x 2) / (1 + poleSign c * x 2) :=
    le_of_lt (div_pos h1my_pos h1py_pos)
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  have hsq : ((cylToStereo4 c x) 2) ^ 2 + ((cylToStereo4 c x) 3) ^ 2 =
      (1 - poleSign c * x 2) / (1 + poleSign c * x 2) := by
    simp only [cylToStereo4, mkVec4_two, mkVec4_three]
    calc (Real.sqrt ((1 - poleSign c * x 2) / (1 + poleSign c * x 2)) * Real.cos (x 3)) ^ 2 +
          (Real.sqrt ((1 - poleSign c * x 2) / (1 + poleSign c * x 2)) * Real.sin (x 3)) ^ 2
        = (Real.sqrt ((1 - poleSign c * x 2) / (1 + poleSign c * x 2))) ^ 2 *
            (Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2) := by ring
      _ = (1 - poleSign c * x 2) / (1 + poleSign c * x 2) := by
          rw [hcs, mul_one, Real.sq_sqrt hq_nonneg]
  unfold cylSlab4 at hx
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte] at hx
  · rcases hx with ⟨h1, h2, h3, h4⟩
    refine ⟨⟨by simpa [cylToStereo4] using h1, by simpa [cylToStereo4] using h2⟩, ?_⟩
    rw [hsq]; dsimp [poleSign] at h1py_pos ⊢
    rw [div_lt_iff₀ (by linarith : 0 < 1 + -1 * x 2)]; linarith
  · rcases hx with ⟨h1, h2, h3, h4⟩
    refine ⟨⟨by simpa [cylToStereo4] using h1, by simpa [cylToStereo4] using h2⟩, ?_⟩
    rw [hsq]; dsimp [poleSign] at h1py_pos ⊢
    rw [div_lt_iff₀ (by linarith : 0 < 1 + 1 * x 2)]; linarith

private lemma mapsTo_cylToStereo4_cylH4_02 (c : Bool) :
    MapsTo (cylToStereo4 c) (cylSlab4 c) (cylH4 0 2) := fun x hx => by
  have h := mapsTo_cylToStereo4_cylSlab4 c hx
  exact ⟨⟨by linarith [h.1.1], by linarith [h.1.2]⟩, h.2⟩

private lemma contDiffOn_cylRho_and_drho {n : WithTop ℕ∞} (c : Bool) :
    ContDiffOn ℝ n (fun x : Vec4 => cylRho c (x 2)) cylBand4 ∧
    ContDiffOn ℝ n (fun x : Vec4 => cylDrho c (x 2)) cylBand4 ∧
    ContDiffOn ℝ n (cylJac22 c) cylBand4 ∧
    ContDiffOn ℝ n (cylJac23 c) cylBand4 ∧
    ContDiffOn ℝ n (cylJac32 c) cylBand4 ∧
    ContDiffOn ℝ n (cylJac33 c) cylBand4 := by
  have hc2 := contDiffOn_coord4 (n := n) 2 cylBand4
  have hc3 := contDiffOn_coord4 (n := n) 3 cylBand4
  have hnum : ContDiffOn ℝ n (fun x : Vec4 => 1 - poleSign c * x 2) cylBand4 :=
    contDiffOn_const.sub (contDiffOn_const.mul hc2)
  have hden : ContDiffOn ℝ n (fun x : Vec4 => 1 + poleSign c * x 2) cylBand4 :=
    contDiffOn_const.add (contDiffOn_const.mul hc2)
  have hden_ne : ∀ x ∈ cylBand4, 1 + poleSign c * x 2 ≠ 0 :=
    fun x hx => ne_of_gt (cylRho_pos_and_drho_ne c (show |x 2| < 1 from hx)).2.2.2
  have hq : ContDiffOn ℝ n
      (fun x : Vec4 => (1 - poleSign c * x 2) / (1 + poleSign c * x 2)) cylBand4 :=
    hnum.div hden hden_ne
  have hq_ne : ∀ x ∈ cylBand4, (1 - poleSign c * x 2) / (1 + poleSign c * x 2) ≠ 0 := fun x hx => by
    have hband : |x 2| < 1 := hx
    have hlt := abs_lt.mp hband
    have h1 : 0 < 1 - poleSign c * x 2 := by cases c <;> simp [poleSign] <;> linarith
    exact ne_of_gt (div_pos h1 (cylRho_pos_and_drho_ne c hband).2.2.2)
  have hρ : ContDiffOn ℝ n (fun x : Vec4 => cylRho c (x 2)) cylBand4 := hq.sqrt hq_ne
  have hdr : ContDiffOn ℝ n (fun x : Vec4 => cylDrho c (x 2)) cylBand4 :=
    contDiffOn_const.div ((hden.pow 2).mul hρ) fun x hx =>
      mul_ne_zero (pow_ne_zero 2 (hden_ne x hx))
        (cylRho_pos_and_drho_ne c (show |x 2| < 1 from hx)).2.1
  have hcos : ContDiffOn ℝ n (fun x : Vec4 => Real.cos (x 3)) cylBand4 :=
    Real.contDiff_cos.comp_contDiffOn hc3
  have hsin : ContDiffOn ℝ n (fun x : Vec4 => Real.sin (x 3)) cylBand4 :=
    Real.contDiff_sin.comp_contDiffOn hc3
  exact ⟨hρ, hdr, hdr.mul hcos, hρ.neg.mul hsin, hdr.mul hsin, hρ.mul hcos⟩

private lemma contDiffOn_cylToStereo4 {n : WithTop ℕ∞} (c : Bool) :
    ContDiffOn ℝ n (cylToStereo4 c) cylBand4 := by
  have heq : cylToStereo4 c = fun x : Vec4 =>
      x 0 • basisVec4 0 + x 1 • basisVec4 1 +
        (cylRho c (x 2) * Real.cos (x 3)) • basisVec4 2 +
        (cylRho c (x 2) * Real.sin (x 3)) • basisVec4 3 := by
    ext x i; fin_cases i <;> simp [cylToStereo4, cylRho, mkVec4, basisVec4_apply]
  rw [heq]
  have hρ := (contDiffOn_cylRho_and_drho (n := n) c).1
  have hc0 := contDiffOn_coord4 (n := n) 0 cylBand4
  have hc1 := contDiffOn_coord4 (n := n) 1 cylBand4
  have hc3 := contDiffOn_coord4 (n := n) 3 cylBand4
  exact (((hc0.smul contDiffOn_const).add (hc1.smul contDiffOn_const)).add
    ((hρ.mul (Real.contDiff_cos.comp_contDiffOn hc3)).smul contDiffOn_const)).add
    ((hρ.mul (Real.contDiff_sin.comp_contDiffOn hc3)).smul contDiffOn_const)

private lemma cylToStereo4_shift_basis0 (c : Bool) (x : Vec4) (t : ℝ) :
    cylToStereo4 c (x + t • basisVec4 0) = cylToStereo4 c x + t • basisVec4 0 := by
  ext i; fin_cases i <;> simp [cylToStereo4, basisVec4_apply]

private lemma cylToStereo4_shift_basis1 (c : Bool) (x : Vec4) (t : ℝ) :
    cylToStereo4 c (x + t • basisVec4 1) = cylToStereo4 c x + t • basisVec4 1 := by
  ext i; fin_cases i <;> simp [cylToStereo4, basisVec4_apply]

private lemma det_jacobianMat4_cylToStereo4_ne_zero (c : Bool) {x : Vec4} (hx : |x 2| < 1) :
    (jacobianMat4 (cylToStereo4 c) x).det ≠ 0 := by
  obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hx
  have hjac : jacobianMat4 (cylToStereo4 c) x =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylJac22 c x, cylJac23 c x;
         0, 0, cylJac32 c x, cylJac33 c x] := by
    simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
      jacobianMat4_cylToStereo4 c hx
  let J_inv : Matrix (Fin 4) (Fin 4) ℝ :=
    !![1, 0, 0, 0;
       0, 1, 0, 0;
       0, 0, cylInvJac22 c x, cylInvJac23 c x;
       0, 0, cylInvJac32 c x, cylInvJac33 c x]
  have hmul : jacobianMat4 (cylToStereo4 c) x * J_inv = 1 := by
    rw [hjac]
    ext a d
    fin_cases a <;> fin_cases d <;>
      simp [J_inv, Matrix.mul_apply, Fin.sum_univ_four, m1, m2, m3, m4]
  have hdet_mul : (jacobianMat4 (cylToStereo4 c) x).det * J_inv.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact left_ne_zero_of_mul_eq_one hdet_mul

/-- Exact North–South transition identity `stereoTransition4 (cylToStereo4 false x) = cylToStereo4 true x`
for every `x ∈ cylBand4` (`|x 2| < 1`). -/
private lemma stereoTransition4_cylToStereo4_false {x : Vec4} (hx : |x 2| < 1) :
    stereoTransition4 (cylToStereo4 false x) = cylToStereo4 true x := by
  have hlt := abs_lt.mp hx
  have h1my : 0 < 1 - x 2 := by linarith
  have h1py : 0 < 1 + x 2 := by linarith
  have hqS : 0 < (1 + x 2) / (1 - x 2) := div_pos h1py h1my
  have hqN : 0 < (1 - x 2) / (1 + x 2) := div_pos h1my h1py
  set ρS := Real.sqrt ((1 + x 2) / (1 - x 2))
  set ρN := Real.sqrt ((1 - x 2) / (1 + x 2))
  have hρS_pos : 0 < ρS := Real.sqrt_pos.mpr hqS
  have hρN_pos : 0 < ρN := Real.sqrt_pos.mpr hqN
  have hprod : ρS * ρN = 1 := by
    have hsq : (ρS * ρN) ^ 2 = 1 := by
      calc (ρS * ρN) ^ 2 = ρS ^ 2 * ρN ^ 2 := by ring
        _ = ((1 + x 2) / (1 - x 2)) * ((1 - x 2) / (1 + x 2)) := by
            rw [Real.sq_sqrt hqS.le, Real.sq_sqrt hqN.le]
        _ = 1 := by field_simp [h1my.ne', h1py.ne']
    nlinarith [mul_pos hρS_pos hρN_pos]
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  have hρ2 : (ρS * Real.cos (x 3)) ^ 2 + (ρS * Real.sin (x 3)) ^ 2 = ρS ^ 2 := by
    linear_combination (ρS ^ 2) * hcs
  have hρS_ne : ρS ≠ 0 := hρS_pos.ne'
  ext i
  fin_cases i
  · simp [stereoTransition4, cylToStereo4]
  · simp [stereoTransition4, cylToStereo4]
  · simp only [stereoTransition4, cylToStereo4, poleSign, Bool.false_eq_true, ↓reduceIte,
      neg_one_mul, sub_neg_eq_add, one_mul, mkVec4_two, mkVec4_three]
    change (ρS * Real.cos (x 3)) / ((ρS * Real.cos (x 3)) ^ 2 + (ρS * Real.sin (x 3)) ^ 2) =
      ρN * Real.cos (x 3)
    rw [hρ2]; field_simp [hρS_ne]; linear_combination -(Real.cos (x 3)) * hprod
  · simp only [stereoTransition4, cylToStereo4, poleSign, Bool.false_eq_true, ↓reduceIte,
      neg_one_mul, sub_neg_eq_add, one_mul, mkVec4_two, mkVec4_three]
    change (ρS * Real.sin (x 3)) / ((ρS * Real.cos (x 3)) ^ 2 + (ρS * Real.sin (x 3)) ^ 2) =
      ρN * Real.sin (x 3)
    rw [hρ2]; field_simp [hρS_ne]; linear_combination -(Real.sin (x 3)) * hprod

/-- Generic background Stage-1..5 linearized operators parameterized by `J_bg : DoubleNullJetData4`
(definitionally equal to `linStage1Step..linStage5SymRHS` when `J_bg = unitKerrVacJet b hb c`). -/
private def genLinStage1Step (μ_div : ℝ) (J_bg δJ₀ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J₀ := J_bg.toStage0
  let P2_bg := fun z : Vec4 => -(J_bg.g22 z * J_bg.b12 z + J_bg.g23 z * J_bg.b13 z)
  let P3_bg := fun z : Vec4 => -(J_bg.g23 z * J_bg.b12 z + J_bg.g33 z * J_bg.b13 z)
  let Δ₀ := fun z : Vec4 => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2
  let δdrift := fun z : Vec4 =>
    let p := projH4 z
    pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) p -
      (J_bg.g33 p * pderiv4 1 δJ₀.g22 p + J_bg.g22 p * pderiv4 1 δJ₀.g33 p -
        2 * J_bg.g23 p * pderiv4 1 δJ₀.g23 p) / (2 * Δ₀ p)
  let δP2 := fun z : Vec4 =>
    let p := projH4 z
    (δdrift z * P2_bg p -
      4 * (J_bg.Ω₀ p) ^ 2 *
        linRicci4 (jetDoubleNullMetric4 J₀) (linJetMetric4 J₀ δJ₀) p 1 2 -
      8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 (jetDoubleNullMetric4 J₀) p 1 2) / μ_div
  let δP3 := fun z : Vec4 =>
    let p := projH4 z
    (δdrift z * P3_bg p -
      4 * (J_bg.Ω₀ p) ^ 2 *
        linRicci4 (jetDoubleNullMetric4 J₀) (linJetMetric4 J₀ δJ₀) p 1 3 -
      8 * J_bg.Ω₀ p * δJ₀.Ω₀ p * ricci4 (jetDoubleNullMetric4 J₀) p 1 3) / μ_div
  let q2 := fun z : Vec4 =>
    let p := projH4 z
    δP2 z + δJ₀.g22 p * J_bg.b12 p + δJ₀.g23 p * J_bg.b13 p
  let q3 := fun z : Vec4 =>
    let p := projH4 z
    δP3 z + δJ₀.g23 p * J_bg.b12 p + δJ₀.g33 p * J_bg.b13 p
  { Ω₀   := δJ₀.Ω₀
    g22  := δJ₀.g22
    g23  := δJ₀.g23
    g33  := δJ₀.g33
    b12  := fun z => -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    b13  := fun z => -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    k22  := fun _ => 0
    k23  := fun _ => 0
    k33  := fun _ => 0
    w1   := fun _ => 0
    b22  := fun _ => 0
    b23  := fun _ => 0
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

private def genLinStage2RHS (J_bg δJ₁ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J₁ := J_bg.toStage1
  let p := projH4 z
  let k_bg : Fin 3 → ℝ := ![J_bg.k22 p, J_bg.k23 p, J_bg.k33 p]
  (∑ j : Fin 3, linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j p * k_bg j) -
    2 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₁) (linJetMetric4 J₁ δJ₁) p (tanPairA i) (tanPairB i) -
    4 * J_bg.Ω₀ p * δJ₁.Ω₀ p *
      ricci4 (jetDoubleNullMetric4 J₁) p (tanPairA i) (tanPairB i)

private def genLinStage2Step (μ_k : ℝ) (J_bg δJ₁ : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   := δJ₁.Ω₀
  g22  := δJ₁.g22
  g23  := δJ₁.g23
  g33  := δJ₁.g33
  b12  := δJ₁.b12
  b13  := δJ₁.b13
  k22  := fun z => genLinStage2RHS J_bg δJ₁ z 0 / μ_k
  k23  := fun z => genLinStage2RHS J_bg δJ₁ z 1 / μ_k
  k33  := fun z => genLinStage2RHS J_bg δJ₁ z 2 / μ_k
  w1   := fun _ => 0
  b22  := fun _ => 0
  b23  := fun _ => 0
  h22  := fun _ => 0
  h23  := fun _ => 0
  h33  := fun _ => 0
  w2   := fun _ => 0
  b32  := fun _ => 0
  b33  := fun _ => 0
  tau3 := fun _ => 0

private def genLinStage3Step (μ_w : ℝ) (J_bg δJ₂ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J₂ := J_bg.toStage2
  { Ω₀   := δJ₂.Ω₀
    g22  := δJ₂.g22
    g23  := δJ₂.g23
    g33  := δJ₂.g33
    b12  := δJ₂.b12
    b13  := δJ₂.b13
    k22  := δJ₂.k22
    k23  := δJ₂.k23
    k33  := δJ₂.k33
    w1   := fun z =>
      ((1 / 2 : ℝ) *
        linRicci4 (jetDoubleNullMetric4 J₂) (linJetMetric4 J₂ δJ₂) (projH4 z) 0 1 -
        0 * δJ₂.Ω₀ (projH4 z)) / μ_w
    b22  := fun _ => 0
    b23  := fun _ => 0
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

private def genLinStage4Step (J_bg δJ₃ : DoubleNullJetData4) : DoubleNullJetData4 :=
  let J₃ := J_bg.toStage3
  let Δ₀ := fun z : Vec4 => J_bg.g22 z * J_bg.g33 z - (J_bg.g23 z) ^ 2
  let q2 := fun z : Vec4 =>
    let p := projH4 z
    4 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) p 0 2 +
      δJ₃.g22 p * J_bg.b22 p + δJ₃.g23 p * J_bg.b23 p
  let q3 := fun z : Vec4 =>
    let p := projH4 z
    4 * (J_bg.Ω₀ p) ^ 2 *
      linRicci4 (jetDoubleNullMetric4 J₃) (linJetMetric4 J₃ δJ₃) p 0 3 +
      δJ₃.g23 p * J_bg.b22 p + δJ₃.g33 p * J_bg.b23 p
  { Ω₀   := δJ₃.Ω₀
    g22  := δJ₃.g22
    g23  := δJ₃.g23
    g33  := δJ₃.g33
    b12  := δJ₃.b12
    b13  := δJ₃.b13
    k22  := δJ₃.k22
    k23  := δJ₃.k23
    k33  := δJ₃.k33
    w1   := δJ₃.w1
    b22  := fun z => -(J_bg.g33 (projH4 z) * q2 z - J_bg.g23 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    b23  := fun z => -(-J_bg.g23 (projH4 z) * q2 z + J_bg.g22 (projH4 z) * q3 z) / Δ₀ (projH4 z)
    h22  := fun _ => 0
    h23  := fun _ => 0
    h33  := fun _ => 0
    w2   := fun _ => 0
    b32  := fun _ => 0
    b33  := fun _ => 0
    tau3 := fun _ => 0 }

private def genLinStage5SymRHS (J_bg δJ₄ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J₄ := J_bg.toStage4
  let p := projH4 z
  let h_bg : Fin 3 → ℝ := ![J_bg.h22 p, J_bg.h23 p, J_bg.h33 p]
  (∑ j : Fin 3, linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j p * h_bg j) -
    2 * (J_bg.Ω₀ p) ^ 2 *
      pderiv4 0
        (fun w => linRicci4 (jetDoubleNullMetric4 J₄) (linJetMetric4 J₄ δJ₄) w
          (tanPairA i) (tanPairB i)) p

private lemma pderiv4_one_cylPullSym (c : Bool) {t22 t23 t33 : Vec4 → ℝ} {y : Vec4}
    (hy : |y 2| < 1)
    (h22 : DifferentiableAt ℝ t22 (cylToStereo4 c y))
    (h23 : DifferentiableAt ℝ t23 (cylToStereo4 c y))
    (h33 : DifferentiableAt ℝ t33 (cylToStereo4 c y)) :
    pderiv4 1 (cylPullSym22 c t22 t23 t33) y =
      cylPullSym22 c (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y ∧
    pderiv4 1 (cylPullSym23 c t22 t23 t33) y =
      cylPullSym23 c (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y ∧
    pderiv4 1 (cylPullSym33 c t22 t23 t33) y =
      cylPullSym33 c (pderiv4 1 t22) (pderiv4 1 t23) (pderiv4 1 t33) y := by
  have hmem := isOpen_cylBand4.mem_nhds hy
  obtain ⟨_, _, hj22_c, hj23_c, hj32_c, hj33_c⟩ := contDiffOn_cylRho_and_drho (n := (1 : WithTop ℕ∞)) c
  have hd_Φ : DifferentiableAt ℝ (cylToStereo4 c) y :=
    ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt hmem).differentiableAt one_ne_zero
  have hd_j22 : DifferentiableAt ℝ (cylJac22 c) y := (hj22_c.contDiffAt hmem).differentiableAt one_ne_zero
  have hd_j23 : DifferentiableAt ℝ (cylJac23 c) y := (hj23_c.contDiffAt hmem).differentiableAt one_ne_zero
  have hd_j32 : DifferentiableAt ℝ (cylJac32 c) y := (hj32_c.contDiffAt hmem).differentiableAt one_ne_zero
  have hd_j33 : DifferentiableAt ℝ (cylJac33 c) y := (hj33_c.contDiffAt hmem).differentiableAt one_ne_zero
  have hj_shift : ∀ s : ℝ,
      cylJac22 c (y + s • basisVec4 1) = cylJac22 c y ∧
      cylJac23 c (y + s • basisVec4 1) = cylJac23 c y ∧
      cylJac32 c (y + s • basisVec4 1) = cylJac32 c y ∧
      cylJac33 c (y + s • basisVec4 1) = cylJac33 c y := fun s => by
    simp [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho, basisVec4_apply]
  have hl : ∀ {t : Vec4 → ℝ}, DifferentiableAt ℝ t (cylToStereo4 c y) →
      HasDerivAt (fun s : ℝ => t (cylToStereo4 c (y + s • basisVec4 1)))
        (pderiv4 1 t (cylToStereo4 c y)) 0 := fun {t} ht => by
    simp_rw [cylToStereo4_shift_basis1]
    have hfd : HasFDerivAt t (fderiv ℝ t (cylToStereo4 c y))
        (cylToStereo4 c y + (0 : ℝ) • basisVec4 1) := by simpa using ht.hasFDerivAt
    exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (cylToStereo4 c y) 1 0)
  have hl22 := hl h22; have hl23 := hl h23; have hl33 := hl h33
  refine ⟨pderiv4_eq_of_hasDerivAt
      ((((hd_j22.pow 2).fun_mul (h22.comp y hd_Φ)).fun_add
        ((((differentiableAt_const (2 : ℝ)).fun_mul hd_j22).fun_mul hd_j32).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j32.pow 2).fun_mul (h33.comp y hd_Φ))) ?_,
    pderiv4_eq_of_hasDerivAt
      ((((hd_j22.fun_mul hd_j23).fun_mul (h22.comp y hd_Φ)).fun_add
        (((hd_j22.fun_mul hd_j33).fun_add (hd_j23.fun_mul hd_j32)).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j32.fun_mul hd_j33).fun_mul (h33.comp y hd_Φ))) ?_,
    pderiv4_eq_of_hasDerivAt
      ((((hd_j23.pow 2).fun_mul (h22.comp y hd_Φ)).fun_add
        ((((differentiableAt_const (2 : ℝ)).fun_mul hd_j23).fun_mul hd_j33).fun_mul (h23.comp y hd_Φ))).fun_add
        ((hd_j33.pow 2).fun_mul (h33.comp y hd_Φ))) ?_⟩
  · have hfn : (fun s : ℝ => cylPullSym22 c t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (cylJac22 c y) ^ 2 * t22 (cylToStereo4 c (y + s • basisVec4 1))) +
          (fun s : ℝ => (2 * cylJac22 c y * cylJac32 c y) * t23 (cylToStereo4 c (y + s • basisVec4 1)))) +
         (fun s : ℝ => (cylJac32 c y) ^ 2 * t33 (cylToStereo4 c (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, cylPullSym22, (hj_shift s).1, (hj_shift s).2.2.1]
    rw [hfn]; unfold cylPullSym22
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
  · have hfn : (fun s : ℝ => cylPullSym23 c t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (cylJac22 c y * cylJac23 c y) * t22 (cylToStereo4 c (y + s • basisVec4 1))) +
          (fun s : ℝ => (cylJac22 c y * cylJac33 c y + cylJac23 c y * cylJac32 c y) *
            t23 (cylToStereo4 c (y + s • basisVec4 1)))) +
         (fun s : ℝ => (cylJac32 c y * cylJac33 c y) * t33 (cylToStereo4 c (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, cylPullSym23, (hj_shift s).1, (hj_shift s).2.1,
        (hj_shift s).2.2.1, (hj_shift s).2.2.2]
    rw [hfn]; unfold cylPullSym23
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))
  · have hfn : (fun s : ℝ => cylPullSym33 c t22 t23 t33 (y + s • basisVec4 1)) =
        (((fun s : ℝ => (cylJac23 c y) ^ 2 * t22 (cylToStereo4 c (y + s • basisVec4 1))) +
          (fun s : ℝ => (2 * cylJac23 c y * cylJac33 c y) * t23 (cylToStereo4 c (y + s • basisVec4 1)))) +
         (fun s : ℝ => (cylJac33 c y) ^ 2 * t33 (cylToStereo4 c (y + s • basisVec4 1)))) := by
      ext s; simp only [Pi.add_apply, cylPullSym33, (hj_shift s).2.1, (hj_shift s).2.2.2]
    rw [hfn]; unfold cylPullSym33
    exact (((hl22.const_mul _).add (hl23.const_mul _)).add (hl33.const_mul _))

private lemma contDiffOn_pullbackSym2_4_cylToStereo4 {n : WithTop ℕ∞} (c : Bool)
    {M : Sym2Field4} {V U : Set Vec4}
    (hsub : U ⊆ cylBand4) (hmaps : MapsTo (cylToStereo4 c) U V)
    (hM : ∀ α β : Fin 4, ContDiffOn ℝ n (fun z => M z α β) V) (r s : Fin 4) :
    ContDiffOn ℝ n (fun x => pullbackSym2_4 (cylToStereo4 c) M x r s) U := by
  obtain ⟨_, _, j22, j23, j32, j33⟩ := contDiffOn_cylRho_and_drho (n := n) c
  have hΦ := (contDiffOn_cylToStereo4 (n := n) c).mono hsub
  have hJ : ∀ α k : Fin 4, ContDiffOn ℝ n (fun x => jacobianMat4 (cylToStereo4 c) x α k) U := by
    intro α k
    have heq : EqOn (fun x => jacobianMat4 (cylToStereo4 c) x α k)
        (fun x => (!![1, 0, 0, 0;
                      0, 1, 0, 0;
                      0, 0, cylJac22 c x, cylJac23 c x;
                      0, 0, cylJac32 c x, cylJac33 c x] : Matrix (Fin 4) (Fin 4) ℝ) α k) U := by
      intro x hx
      dsimp only
      rw [show jacobianMat4 (cylToStereo4 c) x =
          !![1, 0, 0, 0; 0, 1, 0, 0;
             0, 0, cylJac22 c x, cylJac23 c x;
             0, 0, cylJac32 c x, cylJac33 c x] by
        simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
          jacobianMat4_cylToStereo4 c (hsub hx)]
    refine (ContDiffOn.congr ?_ heq)
    fin_cases α <;> fin_cases k <;>
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
    all_goals
      first
      | exact contDiffOn_const
      | exact j22.mono hsub
      | exact j23.mono hsub
      | exact j32.mono hsub
      | exact j33.mono hsub
  have hfn : (fun x => pullbackSym2_4 (cylToStereo4 c) M x r s) =
      fun x => ∑ α : Fin 4, ∑ β : Fin 4,
        M (cylToStereo4 c x) α β *
          jacobianMat4 (cylToStereo4 c) x α r * jacobianMat4 (cylToStereo4 c) x β s := by
    ext x; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun α _ =>
      Finset.sum_congr rfl fun β _ => by unfold jacobianMat4; ring
  rw [hfn]
  exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
    (((hM α β).comp hΦ hmaps).mul (hJ α r)).mul (hJ β s)

private lemma linStage_curv_cylPullback_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {δJ_S : DoubleNullJetData4} (hS : JetSmoothOn4 δJ_S)
    (J_S : DoubleNullJetData4)
    (hJS_m : ∀ m : ℕ, JetDataContDiffOn4 (m + 4) 0 2 J_S)
    (hJS_0 : J_S.toStage0 = (unitKerrVacJet b hb c).toStage0)
    (hJS_sm : JetSmoothOn4 J_S)
    {J_C δJ_C : DoubleNullJetData4}
    (hJ_eq : JetDataEqOn4 (cylSlab4 c) J_C (cylPullbackJetData4 c J_S))
    (hδ_eq : JetDataEqOn4 (cylSlab4 c) δJ_C (cylPullbackJetData4 c δJ_S))
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let sp := cylToStereo4 c p
    (ricci4 (jetDoubleNullMetric4 J_C) p 1 2 =
      cylJac22 c p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 2 +
        cylJac32 c p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J_C) p 1 3 =
      cylJac23 c p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 2 +
        cylJac33 c p * ricci4 (jetDoubleNullMetric4 J_S) sp 1 3 ∧
     ricci4 (jetDoubleNullMetric4 J_C) p 2 2 =
      cylPullSym22 c (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p ∧
     ricci4 (jetDoubleNullMetric4 J_C) p 2 3 =
      cylPullSym23 c (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p ∧
     ricci4 (jetDoubleNullMetric4 J_C) p 3 3 =
      cylPullSym33 c (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 2)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 2 3)
        (fun w => ricci4 (jetDoubleNullMetric4 J_S) w 3 3) p) ∧
    (linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 0 1 =
      linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 1 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 1 2 =
      cylJac22 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 2 +
        cylJac32 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 1 3 =
      cylJac23 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 2 +
        cylJac33 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 1 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 0 2 =
      cylJac22 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 2 +
        cylJac32 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 0 3 =
      cylJac23 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 2 +
        cylJac33 c p * linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) sp 0 3 ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 2 2 =
      cylPullSym22 c (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 2 3 =
      cylPullSym23 c (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p ∧
     linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) p 3 3 =
      cylPullSym33 c (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 2)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 2 3)
        (fun w => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) w 3 3) p) ∧
    (pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) w 2 2) p =
      cylPullSym22 c
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) w 2 3) p =
      cylPullSym23 c
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p ∧
     pderiv4 0 (fun w => linRicci4 (jetDoubleNullMetric4 J_C) (linJetMetric4 J_C δJ_C) w 3 3) p =
      cylPullSym33 c
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 2) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 2 3) w)
        (fun w => pderiv4 0 (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u 3 3) w) p) := by
  let Wc := cylSlab4 c
  have hWc_open : IsOpen Wc := isOpen_cylSlab4 c
  have hWc_band : Wc ⊆ cylBand4 := cylSlab4_sub_band c
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun _ hw => projH4_mem_cylSlab4 c hw
  have hS_maps : MapsTo (cylToStereo4 c) Wc (cylH4 0 2) := mapsTo_cylToStereo4_cylH4_02 c
  obtain ⟨hUS_open, hHS_mem, hgS_cd, hgS_det, hgS_symm⟩ :=
    unitKerrStage_domain_and_smooth b hb c J_S hJS_m hJS_0
  let U' := {y ∈ Wc | cylToStereo4 c y ∈ jetDoubleNullDomain4 0 2 J_S}
  have hU'_open : IsOpen U' := by
    rw [isOpen_iff_mem_nhds]
    rintro y ⟨hyWc, hyS⟩
    have hc_at : ContinuousAt (cylToStereo4 c) y :=
      ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).continuousOn).continuousAt
        (isOpen_cylBand4.mem_nhds (hWc_band hyWc))
    exact Filter.inter_mem (hWc_open.mem_nhds hyWc)
      (hc_at.preimage_mem_nhds (hUS_open.mem_nhds hyS))
  have hp_U' : p ∈ U' :=
    ⟨hp, hHS_mem (cylToStereo4 c p) (hS_maps hp) (by simp [cylToStereo4, hp0])⟩
  have hpb₀ : ∀ y ∈ U',
      jetDoubleNullMetric4 J_C y =
        pullbackSym2_4 (cylToStereo4 c) (jetDoubleNullMetric4 J_S) y := fun y hy => by
    rw [pullback_cylToStereo4_jetDoubleNullMetric4_eq c J_S (hWc_band hy.1)]
    exact jetDoubleNullMetric4_eq_on_of_jetDataEqOn4 hWc_proj hJ_eq y hy.1
  have hpb₁ : ∀ y ∈ U',
      linJetMetric4 J_C δJ_C y =
        pullbackSym2_4 (cylToStereo4 c) (linJetMetric4 J_S δJ_S) y := fun y hy => by
    rw [pullback_cylToStereo4_linJetMetric4_eq c J_S δJ_S (hWc_band hy.1)]
    have h1 := linJetMetric4_eq_on_of_jetDataEqOn4 hWc_proj J_C hδ_eq y hy.1
    have h2 : linJetMetric4 J_C (cylPullbackJetData4 c δJ_S) y =
        linJetMetric4 (cylPullbackJetData4 c J_S) (cylPullbackJetData4 c δJ_S) y := by
      obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18, e19⟩ :=
        hJ_eq (projH4 y) (hWc_proj y hy.1)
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
  have hhS_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J_S δJ_S z r s) (jetDoubleNullDomain4 0 2 J_S) :=
    fun r s => ((contDiffOn_linJetMetric4_of_jetSmoothOn4 hJS_sm hS r s).of_le h4le).mono
      fun _ hw => hw.1
  have hU'_band : U' ⊆ cylBand4 := fun _ hy => hWc_band hy.1
  have hU'_maps : MapsTo (cylToStereo4 c) U' (jetDoubleNullDomain4 0 2 J_S) := fun _ hy => hy.2
  have hgC_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => jetDoubleNullMetric4 J_C z r s) U' := fun r s =>
    (contDiffOn_pullbackSym2_4_cylToStereo4 c hU'_band hU'_maps hgS_cd4 r s).congr
      fun y hy => congr_fun (congr_fun (hpb₀ y hy) r) s
  have hhC_cd4 : ∀ r s : Fin 4,
      ContDiffOn ℝ 4 (fun z => linJetMetric4 J_C δJ_C z r s) U' := fun r s =>
    (contDiffOn_pullbackSym2_4_cylToStereo4 c hU'_band hU'_maps hhS_cd4 r s).congr
      fun y hy => congr_fun (congr_fun (hpb₁ y hy) r) s
  have hJ_unit : ∀ y ∈ U', IsUnit (jacobianMat4 (cylToStereo4 c) y).det := fun y hy =>
    isUnit_iff_ne_zero.mpr (det_jacobianMat4_cylToStereo4_ne_zero c (hU'_band hy))
  have hgC_det : ∀ y ∈ U', (jetDoubleNullMetric4 J_C y).det ≠ 0 := fun y hy => by
    rw [hpb₀ y hy]
    unfold pullbackSym2_4
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero
      (mul_ne_zero (det_jacobianMat4_cylToStereo4_ne_zero c (hU'_band hy)) (hgS_det _ hy.2))
      (det_jacobianMat4_cylToStereo4_ne_zero c (hU'_band hy))
  have hjac_p : jacobianMat4 (cylToStereo4 c) p =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylJac22 c p, cylJac23 c p;
         0, 0, cylJac32 c p, cylJac33 c p] := by
    simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
      jacobianMat4_cylToStereo4 c (hWc_band hp)
  have hric_pb : ∀ a d : Fin 4,
      ricci4 (jetDoubleNullMetric4 J_C) p a d =
        ∑ r : Fin 4, ∑ s : Fin 4,
          ricci4 (jetDoubleNullMetric4 J_S) (cylToStereo4 c p) r s *
            jacobianMat4 (cylToStereo4 c) p r a * jacobianMat4 (cylToStereo4 c) p s d := by
    intro a d
    rw [(ricci4_and_pderiv4_eq_on_open hU'_open hpb₀).1 p hp_U' a d,
        ricci4_pullback_on hU'_open hUS_open hU'_maps
          ((contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).mono hU'_band)
          (fun r s => ((hgS_cd r s).of_le h2le).mono fun _ hw => hw.1)
          hgS_symm hp_U' (hJ_unit p hp_U') (isUnit_iff_ne_zero.mpr (hgS_det _ hp_U'.2)) a d]
  have hlin_pb := fun a d : Fin 4 =>
    linRicci4_and_pderiv4_zero_pullback_on hU'_open hUS_open hU'_maps
      ((contDiffOn_cylToStereo4 (n := (4 : WithTop ℕ∞)) c).mono hU'_band)
      hJ_unit (cylToStereo4_shift_basis0 c)
      (fun y hy t ht => by
        rw [jacobianMat4_cylToStereo4 c (hU'_band ht),
            jacobianMat4_cylToStereo4 c (hU'_band hy)]
        simp [basisVec4_apply])
      hgS_cd4 hhS_cd4 hgC_cd4 hhC_cd4 hgS_symm
      (fun z _ => isSymm_linJetMetric4 J_S δJ_S z)
      hgS_det hgC_det hpb₀ hpb₁ hp_U' a d
  have hric_sy : ricci4 (jetDoubleNullMetric4 J_S) (cylToStereo4 c p) 3 2 =
      ricci4 (jetDoubleNullMetric4 J_S) (cylToStereo4 c p) 2 3 :=
    ricci4_symm_on hUS_open (fun r s => (hgS_cd4 r s).of_le (by norm_num))
      hgS_symm hgS_det hp_U'.2 3 2
  obtain ⟨hlin_sy0, hlin_sy1⟩ := linRicci4_symm_on hUS_open hgS_cd4 hhS_cd4
    hgS_symm (fun z _ => isSymm_linJetMetric4 J_S δJ_S z) hgS_det
  have hls0 := hlin_sy0 (cylToStereo4 c p) hp_U'.2 3 2
  have hls1 := hlin_sy1 (cylToStereo4 c p) hp_U'.2 0 3 2
  have hcontract : ∀ (R : Fin 4 → Fin 4 → ℝ), R 3 2 = R 2 3 →
      let S := fun a d : Fin 4 =>
        ∑ r : Fin 4, ∑ s : Fin 4,
          R r s * jacobianMat4 (cylToStereo4 c) p r a * jacobianMat4 (cylToStereo4 c) p s d
      S 0 1 = R 0 1 ∧
      S 1 2 = cylJac22 c p * R 1 2 + cylJac32 c p * R 1 3 ∧
      S 1 3 = cylJac23 c p * R 1 2 + cylJac33 c p * R 1 3 ∧
      S 0 2 = cylJac22 c p * R 0 2 + cylJac32 c p * R 0 3 ∧
      S 0 3 = cylJac23 c p * R 0 2 + cylJac33 c p * R 0 3 ∧
      S 2 2 = (cylJac22 c p) ^ 2 * R 2 2 + 2 * cylJac22 c p * cylJac32 c p * R 2 3 +
        (cylJac32 c p) ^ 2 * R 3 3 ∧
      S 2 3 = cylJac22 c p * cylJac23 c p * R 2 2 +
        (cylJac22 c p * cylJac33 c p + cylJac23 c p * cylJac32 c p) * R 2 3 +
        cylJac32 c p * cylJac33 c p * R 3 3 ∧
      S 3 3 = (cylJac23 c p) ^ 2 * R 2 2 + 2 * cylJac23 c p * cylJac33 c p * R 2 3 +
        (cylJac33 c p) ^ 2 * R 3 3 := by
    intro R hR32
    dsimp only
    simp only [hjac_p, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.isValue, hR32]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring⟩
  obtain ⟨_, cR12, cR13, _, _, cR22, cR23, cR33⟩ :=
    hcontract (ricci4 (jetDoubleNullMetric4 J_S) (cylToStereo4 c p)) hric_sy
  obtain ⟨cL01, cL12, cL13, cL02, cL03, cL22, cL23, cL33⟩ :=
    hcontract (linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) (cylToStereo4 c p)) hls0
  obtain ⟨_, _, _, _, _, cD22, cD23, cD33⟩ :=
    hcontract (fun r s => pderiv4 0
      (fun u => linRicci4 (jetDoubleNullMetric4 J_S) (linJetMetric4 J_S δJ_S) u r s)
      (cylToStereo4 c p)) hls1
  exact ⟨⟨(hric_pb 1 2).trans cR12, (hric_pb 1 3).trans cR13,
    (hric_pb 2 2).trans cR22, (hric_pb 2 3).trans cR23, (hric_pb 3 3).trans cR33⟩,
    ⟨(hlin_pb 0 1).1.trans cL01, (hlin_pb 1 2).1.trans cL12, (hlin_pb 1 3).1.trans cL13,
     (hlin_pb 0 2).1.trans cL02, (hlin_pb 0 3).1.trans cL03,
     (hlin_pb 2 2).1.trans cL22, (hlin_pb 2 3).1.trans cL23, (hlin_pb 3 3).1.trans cL33⟩,
    ⟨(hlin_pb 2 2).2.trans cD22, (hlin_pb 2 3).2.trans cD23, (hlin_pb 3 3).2.trans cD33⟩⟩

/-- Agreement of the first 15 fields (`Ω₀..h33`, i.e. `toStage4` plus `h22, h23, h33`)
of `J₁` and `J₂` on `W`. -/
private def JetDataEqOnStage5_4 (W : Set Vec4) (J₁ J₂ : DoubleNullJetData4) : Prop :=
  ∀ w ∈ W,
    J₁.Ω₀ w = J₂.Ω₀ w ∧ J₁.g22 w = J₂.g22 w ∧ J₁.g23 w = J₂.g23 w ∧ J₁.g33 w = J₂.g33 w ∧
    J₁.b12 w = J₂.b12 w ∧ J₁.b13 w = J₂.b13 w ∧
    J₁.k22 w = J₂.k22 w ∧ J₁.k23 w = J₂.k23 w ∧ J₁.k33 w = J₂.k33 w ∧
    J₁.w1 w = J₂.w1 w ∧
    J₁.b22 w = J₂.b22 w ∧ J₁.b23 w = J₂.b23 w ∧
    J₁.h22 w = J₂.h22 w ∧ J₁.h23 w = J₂.h23 w ∧ J₁.h33 w = J₂.h33 w

private lemma linStage_deriv1_cylPullback_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {J_C δJ_C δJ_S : DoubleNullJetData4} (hS : JetSmoothOn4 δJ_S)
    (hJ_eq : JetDataEqOnStage5_4 (cylSlab4 c) J_C (cylPullbackJetData4 c (unitKerrVacJet b hb c)))
    (hδ_eq : JetDataEqOn4 (cylSlab4 c) δJ_C (cylPullbackJetData4 c δJ_S))
    {p : Vec4} (hp : p ∈ cylSlab4 c) :
    pderiv4 1 (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) p =
      pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / (unitKerrVacJet b hb c).Ω₀ w) (cylToStereo4 c p) ∧
    pderiv4 1 δJ_C.g22 p =
      cylPullSym22 c (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
    pderiv4 1 δJ_C.g23 p =
      cylPullSym23 c (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p ∧
    pderiv4 1 δJ_C.g33 p =
      cylPullSym33 c (pderiv4 1 δJ_S.g22) (pderiv4 1 δJ_S.g23) (pderiv4 1 δJ_S.g33) p := by
  let Wc := cylSlab4 c
  have hWc_open : IsOpen Wc := isOpen_cylSlab4 c
  have hopen_cyl : IsOpen (cylH4 0 2) := isOpen_cylH4 0 2
  have hsp_cyl : cylToStereo4 c p ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hp
  obtain ⟨hS_Ω, hS_22, hS_23, hS_33, _⟩ := contDiffOn_cylH4_of_jetSmoothOn4 hS
  obtain ⟨hbgS_Ω, _⟩ := contDiffOn_unitKerrVacJet_fields b hb c
  have hΩS_ne : ∀ u ∈ cylH4 0 2, (unitKerrVacJet b hb c).Ω₀ u ≠ 0 := fun u _ =>
    ne_of_gt (by
      dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
      exact collarOmega0_pos 1 (kerrSurfaceGravity 1 (unitKerrSpin b)) (projH4 u))
  have hdivS_diff : DifferentiableAt ℝ
      (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c p) :=
    (((contDiffOn_const.mul hS_Ω).div hbgS_Ω hΩS_ne).contDiffAt
      (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hev_Ω : (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) =ᶠ[𝓝 p]
      (fun w => 2 * δJ_S.Ω₀ (cylToStereo4 c w) /
        (unitKerrVacJet b hb c).Ω₀ (cylToStereo4 c w)) := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw
    rw [(hδ_eq w hw).1, (hJ_eq w hw).1]; rfl
  have hev_22 : δJ_C.g22 =ᶠ[𝓝 p] cylPullSym22 c δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (hδ_eq w hw).2.1
  have hev_23 : δJ_C.g23 =ᶠ[𝓝 p] cylPullSym23 c δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (hδ_eq w hw).2.2.1
  have hev_33 : δJ_C.g33 =ᶠ[𝓝 p] cylPullSym33 c δJ_S.g22 δJ_S.g23 δJ_S.g33 := by
    filter_upwards [hWc_open.mem_nhds hp] with w hw using (hδ_eq w hw).2.2.2.1
  have hd22 : DifferentiableAt ℝ δJ_S.g22 (cylToStereo4 c p) :=
    (hS_22.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hd23 : DifferentiableAt ℝ δJ_S.g23 (cylToStereo4 c p) :=
    (hS_23.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hd33 : DifferentiableAt ℝ δJ_S.g33 (cylToStereo4 c p) :=
    (hS_33.contDiffAt (hopen_cyl.mem_nhds hsp_cyl)).differentiableAt (by simp [smoothOrder])
  have hps := pderiv4_one_cylPullSym c (cylSlab4_sub_band c hp) hd22 hd23 hd33
  have hd_Φ : DifferentiableAt ℝ (cylToStereo4 c) p :=
    (((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).mono (cylSlab4_sub_band c)).contDiffAt
      (hWc_open.mem_nhds hp)).differentiableAt one_ne_zero
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : pderiv4 1 (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) p =
        pderiv4 1 (fun w => (fun u => 2 * δJ_S.Ω₀ u /
          (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c w)) p := by
      unfold pderiv4; rw [hev_Ω.fderiv_eq]
    rw [h1]
    have hline : HasDerivAt (fun s : ℝ => (fun u => 2 * δJ_S.Ω₀ u /
        (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c (p + s • basisVec4 1)))
        (pderiv4 1 (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c p)) 0 := by
      simp_rw [cylToStereo4_shift_basis1]
      have hfd : HasFDerivAt (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u)
          (fderiv ℝ (fun u => 2 * δJ_S.Ω₀ u / (unitKerrVacJet b hb c).Ω₀ u) (cylToStereo4 c p))
          (cylToStereo4 c p + (0 : ℝ) • basisVec4 1) := by simpa using hdivS_diff.hasFDerivAt
      exact hfd.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 (cylToStereo4 c p) 1 0)
    exact pderiv4_eq_of_hasDerivAt (hdivS_diff.comp p hd_Φ) hline
  · have h1 : pderiv4 1 δJ_C.g22 p = pderiv4 1 (cylPullSym22 c δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_22.fderiv_eq]
    exact h1.trans hps.1
  · have h1 : pderiv4 1 δJ_C.g23 p = pderiv4 1 (cylPullSym23 c δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_23.fderiv_eq]
    exact h1.trans hps.2.1
  · have h1 : pderiv4 1 δJ_C.g33 p = pderiv4 1 (cylPullSym33 c δJ_S.g22 δJ_S.g23 δJ_S.g33) p := by
      unfold pderiv4; rw [hev_33.fderiv_eq]
    exact h1.trans hps.2.2

/-- **Cylindrical Pullback Covariance of All 5 Linearized Collar Stages on `cylSlab4 c`**. -/
private lemma linStages_cylPullback_on (μ_div b : ℝ) (hb : |b| < 1) (c : Bool)
    {J_C δJ_C δJ_S : DoubleNullJetData4}
    (hS : JetSmoothOn4 δJ_S)
    (hbg : JetDataEqOnStage5_4 (cylSlab4 c) J_C (cylPullbackJetData4 c (unitKerrVacJet b hb c)))
    (heq : JetDataEqOn4 (cylSlab4 c) δJ_C (cylPullbackJetData4 c δJ_S)) :
    let Wc := cylSlab4 c
    JetDataEqOn4 Wc
      (genLinStage1Step μ_div J_C δJ_C)
      (cylPullbackJetData4 c (linStage1Step μ_div b hb c δJ_S)) ∧
    (∀ z ∈ Wc,
      genLinStage2RHS J_C δJ_C z 0 =
        cylPullSym22 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z ∧
      genLinStage2RHS J_C δJ_C z 1 =
        cylPullSym23 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z ∧
      genLinStage2RHS J_C δJ_C z 2 =
        cylPullSym33 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z) ∧
    JetDataEqOn4 Wc
      (genLinStage2Step (-unitKerrKappa b) J_C δJ_C)
      (cylPullbackJetData4 c (linStage2Step b hb c δJ_S)) ∧
    JetDataEqOn4 Wc
      (genLinStage3Step (-unitKerrKappa b) J_C δJ_C)
      (cylPullbackJetData4 c (linStage3Step b hb c δJ_S)) ∧
    JetDataEqOn4 Wc
      (genLinStage4Step J_C δJ_C)
      (cylPullbackJetData4 c (linStage4Step b hb c δJ_S)) ∧
    (∀ z ∈ Wc,
      genLinStage5SymRHS J_C δJ_C z 0 =
        cylPullSym22 c (fun w => linStage5SymRHS b hb c δJ_S w 0)
          (fun w => linStage5SymRHS b hb c δJ_S w 1)
          (fun w => linStage5SymRHS b hb c δJ_S w 2) z ∧
      genLinStage5SymRHS J_C δJ_C z 1 =
        cylPullSym23 c (fun w => linStage5SymRHS b hb c δJ_S w 0)
          (fun w => linStage5SymRHS b hb c δJ_S w 1)
          (fun w => linStage5SymRHS b hb c δJ_S w 2) z ∧
      genLinStage5SymRHS J_C δJ_C z 2 =
        cylPullSym33 c (fun w => linStage5SymRHS b hb c δJ_S w 0)
          (fun w => linStage5SymRHS b hb c δJ_S w 1)
          (fun w => linStage5SymRHS b hb c δJ_S w 2) z) := by
  let Wc := cylSlab4 c
  have hWc_proj : ∀ w ∈ Wc, projH4 w ∈ Wc := fun _ hw => projH4_mem_cylSlab4 c hw
  have hS_maps : MapsTo (cylToStereo4 c) Wc (cylH4 0 2) := mapsTo_cylToStereo4_cylH4_02 c
  set JS_bg := unitKerrVacJet b hb c with hJS_def
  obtain ⟨_, hS0_f, hS1_f, hS2_f, hS3_f, hS4_f⟩ := jetFamilySmoothOn4_unitKerrVacJet b hb c
  have hΔS_ne : ∀ w ∈ cylH4 0 2, JS_bg.g22 w * JS_bg.g33 w - (JS_bg.g23 w) ^ 2 ≠ 0 := fun w _ => by
    obtain ⟨e1, e2, e3⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c w
    rw [hJS_def]; dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e1, e2, e3, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have hbg0 : JetDataEqOn4 Wc J_C.toStage0 (cylPullbackJetData4 c JS_bg.toStage0) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4,
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage0, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hbg1 : JetDataEqOn4 Wc J_C.toStage1 (cylPullbackJetData4 c JS_bg.toStage1) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4, e5, e6,
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage1, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hbg2 : JetDataEqOn4 Wc J_C.toStage2 (cylPullbackJetData4 c JS_bg.toStage2) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, rfl,
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage2, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hbg3 : JetDataEqOn4 Wc J_C.toStage3 (cylPullbackJetData4 c JS_bg.toStage3) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10,
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullVec3],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage3, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hbg4 : JetDataEqOn4 Wc J_C.toStage4 (cylPullbackJetData4 c JS_bg.toStage4) := fun z hz => by
    obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, _⟩ := hbg z hz
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12,
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullSym22],
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullSym23],
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullSym33], rfl,
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullVec2],
      by simp [DoubleNullJetData4.toStage4, cylPullbackJetData4, cylPullVec3], rfl⟩
  have hjac_proj : ∀ z : Vec4,
      cylJac22 c (projH4 z) = cylJac22 c z ∧
      cylJac23 c (projH4 z) = cylJac23 c z ∧
      cylJac32 c (projH4 z) = cylJac32 c z ∧
      cylJac33 c (projH4 z) = cylJac33 c z ∧
      cylInvJac22 c (projH4 z) = cylInvJac22 c z ∧
      cylInvJac23 c (projH4 z) = cylInvJac23 c z ∧
      cylInvJac32 c (projH4 z) = cylInvJac32 c z ∧
      cylInvJac33 c (projH4 z) = cylInvJac33 c z := fun z => by
    simp [cylJac22, cylJac23, cylJac32, cylJac33, cylInvJac22, cylInvJac23, cylInvJac32,
      cylInvJac33, cylDrho, cylRho, projH4_two, projH4_three]
  have hzero_vec : ∀ z : Vec4,
      cylPullVec2 c (fun _ => 0) (fun _ => 0) z = 0 ∧
      cylPullVec3 c (fun _ => 0) (fun _ => 0) z = 0 := fun _ => by
    simp [cylPullVec2, cylPullVec3]
  have hzero_sym : ∀ z : Vec4,
      cylPullSym22 c (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 ∧
      cylPullSym23 c (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 ∧
      cylPullSym33 c (fun _ => 0) (fun _ => 0) (fun _ => 0) z = 0 := fun _ => by
    simp [cylPullSym22, cylPullSym23, cylPullSym33]
  have hst2_rhs : ∀ z ∈ Wc,
      genLinStage2RHS J_C δJ_C z 0 =
        cylPullSym22 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z ∧
      genLinStage2RHS J_C δJ_C z 1 =
        cylPullSym23 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z ∧
      genLinStage2RHS J_C δJ_C z 2 =
        cylPullSym33 c (fun w => linStage2RHS b hb c δJ_S w 0)
          (fun w => linStage2RHS b hb c δJ_S w 1)
          (fun w => linStage2RHS b hb c δJ_S w 2) z := by
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c (cylSlab4_sub_band c hp)
    have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 (hΔS_ne (cylToStereo4 c p) (hS_maps hp))
    obtain ⟨hR1, hL1, _⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage1
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage1) rfl hS1_f hbg1 heq hp hp0
    obtain ⟨_, hdg22, hdg23, hdg33⟩ := linStage_deriv1_cylPullback_on b hb c hS hbg heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, ek0, ek1, ek2, _⟩ := hbg p hp
    obtain ⟨dΩ, _⟩ := heq p hp
    obtain ⟨jm22, jm23, jm32, jm33, _⟩ := hjac_proj z
    have hmat := halg.2.2.2 (pderiv4 1 δJ_S.g22 (cylToStereo4 c p))
      (pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) (pderiv4 1 δJ_S.g33 (cylToStereo4 c p))
      (JS_bg.k22 (cylToStereo4 c p)) (JS_bg.k23 (cylToStereo4 c p)) (JS_bg.k33 (cylToStereo4 c p))
    have hpp : projH4 p = p := projH4_idem z
    unfold genLinStage2RHS linStage2RHS linStage2Mat4
    dsimp only [tanPairA, tanPairB]
    simp only [← hJS_def, hpp, projH4_idem, show projH4 z = p from rfl]
    rw [eg22, eg23, eg33, hdg22, hdg23, hdg33, ek0, ek1, ek2, eΩ, dΩ,
        hR1.2.2.1, hR1.2.2.2.1, hR1.2.2.2.2, hL1.2.2.2.2.2.1, hL1.2.2.2.2.2.2.1, hL1.2.2.2.2.2.2.2]
    dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33]
    rw [hmat.1, hmat.2.1, hmat.2.2]
    simp_rw [hsp_eq, ← jm22, ← jm23, ← jm32, ← jm33]
    exact ⟨by ring, by ring, by ring⟩
  refine ⟨?_, hst2_rhs, ?_, ?_, ?_, ?_⟩
  · -- Stage 1:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c (cylSlab4_sub_band c hp)
    have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 (hΔS_ne (cylToStereo4 c p) (hS_maps hp))
    obtain ⟨hR0, hL0, _⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage0
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage0) rfl hS0_f hbg0 heq hp hp0
    obtain ⟨hdΩ, hdg22, hdg23, hdg33⟩ := linStage_deriv1_cylPullback_on b hb c hS hbg heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, _⟩ := hbg p hp
    obtain ⟨dΩ, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, _⟩ := heq z hz
    obtain ⟨_, _, _, _, jn22, jn23, jn32, jn33⟩ := hjac_proj z
    have hP_bg := halg.2.1 (JS_bg.g22 (cylToStereo4 c p)) (JS_bg.g23 (cylToStereo4 c p))
      (JS_bg.g33 (cylToStereo4 c p)) (JS_bg.b12 (cylToStereo4 c p)) (JS_bg.b13 (cylToStereo4 c p))
    have hδg_b := halg.2.1 (δJ_S.g22 (cylToStereo4 c p)) (δJ_S.g23 (cylToStereo4 c p))
      (δJ_S.g33 (cylToStereo4 c p)) (JS_bg.b12 (cylToStereo4 c p)) (JS_bg.b13 (cylToStereo4 c p))
    have htr := halg.1 (pderiv4 1 δJ_S.g22 (cylToStereo4 c p))
      (pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) (pderiv4 1 δJ_S.g33 (cylToStereo4 c p))
    have hq2_eq :
        ((pderiv4 1 (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) p -
          (J_C.g33 p * pderiv4 1 δJ_C.g22 p + J_C.g22 p * pderiv4 1 δJ_C.g33 p -
            2 * J_C.g23 p * pderiv4 1 δJ_C.g23 p) /
          (2 * (J_C.g22 p * J_C.g33 p - (J_C.g23 p) ^ 2))) *
          (-(J_C.g22 p * J_C.b12 p + J_C.g23 p * J_C.b13 p)) -
          4 * (J_C.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 J_C.toStage0) (linJetMetric4 J_C.toStage0 δJ_C) p 1 2 -
          8 * J_C.Ω₀ p * δJ_C.Ω₀ p * ricci4 (jetDoubleNullMetric4 J_C.toStage0) p 1 2) / μ_div +
        δJ_C.g22 p * J_C.b12 p + δJ_C.g23 p * J_C.b13 p =
        cylJac22 c p *
          (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (cylToStereo4 c p) -
            (JS_bg.g33 (cylToStereo4 c p) * pderiv4 1 δJ_S.g22 (cylToStereo4 c p) +
              JS_bg.g22 (cylToStereo4 c p) * pderiv4 1 δJ_S.g33 (cylToStereo4 c p) -
              2 * JS_bg.g23 (cylToStereo4 c p) * pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) /
            (2 * (JS_bg.g22 (cylToStereo4 c p) * JS_bg.g33 (cylToStereo4 c p) -
              (JS_bg.g23 (cylToStereo4 c p)) ^ 2))) *
            (-(JS_bg.g22 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
              JS_bg.g23 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p))) -
            4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (cylToStereo4 c p) 1 2 -
            8 * JS_bg.Ω₀ (cylToStereo4 c p) * δJ_S.Ω₀ (cylToStereo4 c p) *
              ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (cylToStereo4 c p) 1 2) / μ_div +
          δJ_S.g22 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
          δJ_S.g23 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p)) +
        cylJac32 c p *
          (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (cylToStereo4 c p) -
            (JS_bg.g33 (cylToStereo4 c p) * pderiv4 1 δJ_S.g22 (cylToStereo4 c p) +
              JS_bg.g22 (cylToStereo4 c p) * pderiv4 1 δJ_S.g33 (cylToStereo4 c p) -
              2 * JS_bg.g23 (cylToStereo4 c p) * pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) /
            (2 * (JS_bg.g22 (cylToStereo4 c p) * JS_bg.g33 (cylToStereo4 c p) -
              (JS_bg.g23 (cylToStereo4 c p)) ^ 2))) *
            (-(JS_bg.g23 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
              JS_bg.g33 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p))) -
            4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (cylToStereo4 c p) 1 3 -
            8 * JS_bg.Ω₀ (cylToStereo4 c p) * δJ_S.Ω₀ (cylToStereo4 c p) *
              ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (cylToStereo4 c p) 1 3) / μ_div +
          δJ_S.g23 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
          δJ_S.g33 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p)) := by
      rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg22, dg23, eΩ, dΩ,
          hR0.1, hL0.2.1]
      dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33,
        cylPullVec2, cylPullVec3]
      rw [htr, hP_bg.1]
      have hb1 := hδg_b.1; dsimp only at hb1
      linear_combination hb1
    have hq3_eq :
        ((pderiv4 1 (fun w => 2 * δJ_C.Ω₀ w / J_C.Ω₀ w) p -
          (J_C.g33 p * pderiv4 1 δJ_C.g22 p + J_C.g22 p * pderiv4 1 δJ_C.g33 p -
            2 * J_C.g23 p * pderiv4 1 δJ_C.g23 p) /
          (2 * (J_C.g22 p * J_C.g33 p - (J_C.g23 p) ^ 2))) *
          (-(J_C.g23 p * J_C.b12 p + J_C.g33 p * J_C.b13 p)) -
          4 * (J_C.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 J_C.toStage0) (linJetMetric4 J_C.toStage0 δJ_C) p 1 3 -
          8 * J_C.Ω₀ p * δJ_C.Ω₀ p * ricci4 (jetDoubleNullMetric4 J_C.toStage0) p 1 3) / μ_div +
        δJ_C.g23 p * J_C.b12 p + δJ_C.g33 p * J_C.b13 p =
        cylJac23 c p *
          (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (cylToStereo4 c p) -
            (JS_bg.g33 (cylToStereo4 c p) * pderiv4 1 δJ_S.g22 (cylToStereo4 c p) +
              JS_bg.g22 (cylToStereo4 c p) * pderiv4 1 δJ_S.g33 (cylToStereo4 c p) -
              2 * JS_bg.g23 (cylToStereo4 c p) * pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) /
            (2 * (JS_bg.g22 (cylToStereo4 c p) * JS_bg.g33 (cylToStereo4 c p) -
              (JS_bg.g23 (cylToStereo4 c p)) ^ 2))) *
            (-(JS_bg.g22 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
              JS_bg.g23 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p))) -
            4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (cylToStereo4 c p) 1 2 -
            8 * JS_bg.Ω₀ (cylToStereo4 c p) * δJ_S.Ω₀ (cylToStereo4 c p) *
              ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (cylToStereo4 c p) 1 2) / μ_div +
          δJ_S.g22 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
          δJ_S.g23 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p)) +
        cylJac33 c p *
          (((pderiv4 1 (fun w => 2 * δJ_S.Ω₀ w / JS_bg.Ω₀ w) (cylToStereo4 c p) -
            (JS_bg.g33 (cylToStereo4 c p) * pderiv4 1 δJ_S.g22 (cylToStereo4 c p) +
              JS_bg.g22 (cylToStereo4 c p) * pderiv4 1 δJ_S.g33 (cylToStereo4 c p) -
              2 * JS_bg.g23 (cylToStereo4 c p) * pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) /
            (2 * (JS_bg.g22 (cylToStereo4 c p) * JS_bg.g33 (cylToStereo4 c p) -
              (JS_bg.g23 (cylToStereo4 c p)) ^ 2))) *
            (-(JS_bg.g23 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
              JS_bg.g33 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p))) -
            4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 JS_bg.toStage0) (linJetMetric4 JS_bg.toStage0 δJ_S) (cylToStereo4 c p) 1 3 -
            8 * JS_bg.Ω₀ (cylToStereo4 c p) * δJ_S.Ω₀ (cylToStereo4 c p) *
              ricci4 (jetDoubleNullMetric4 JS_bg.toStage0) (cylToStereo4 c p) 1 3) / μ_div +
          δJ_S.g23 (cylToStereo4 c p) * JS_bg.b12 (cylToStereo4 c p) +
          δJ_S.g33 (cylToStereo4 c p) * JS_bg.b13 (cylToStereo4 c p)) := by
      rw [hdΩ, eg22, eg23, eg33, hdg22, hdg23, hdg33, eb12, eb13, dg23, dg33, eΩ, dΩ,
          hR0.2.1, hL0.2.2.1]
      dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33,
        cylPullVec2, cylPullVec3]
      rw [htr, hP_bg.2]
      have hb2 := hδg_b.2; dsimp only at hb2
      linear_combination hb2
    refine ⟨dzΩ, dz22, dz23, dz33, ?_, ?_,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · unfold genLinStage1Step linStage1Step cylPullbackJetData4 cylPullVec2
      dsimp only
      simp only [← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn22, ← jn23, hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).1
    · unfold genLinStage1Step linStage1Step cylPullbackJetData4 cylPullVec3
      dsimp only
      simp only [← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn32, ← jn33, hq2_eq, hq3_eq, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).2
  · -- Stage 2 step:
    intro z hz
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, _⟩ := heq z hz
    obtain ⟨r0, r1, r2⟩ := hst2_rhs z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, ?_, ?_, ?_, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · dsimp [genLinStage2Step, linStage2Step, cylPullbackJetData4]; rw [r0]; dsimp only [cylPullSym22]; ring
    · dsimp [genLinStage2Step, linStage2Step, cylPullbackJetData4]; rw [r1]; dsimp only [cylPullSym23]; ring
    · dsimp [genLinStage2Step, linStage2Step, cylPullbackJetData4]; rw [r2]; dsimp only [cylPullSym33]; ring
  · -- Stage 3 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨_, hL2, _⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage2
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage2) rfl hS2_f hbg2 heq hp hp0
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk22, dzk23, dzk33, _⟩ := heq z hz
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk22, dzk23, dzk33, ?_,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    dsimp [genLinStage3Step, linStage3Step, cylPullbackJetData4]
    simp only [← hJS_def, show projH4 z = p from rfl, hsp_eq, zero_mul]
    rw [hL2.1]
  · -- Stage 4 step:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c (cylSlab4_sub_band c hp)
    have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 (hΔS_ne (cylToStereo4 c p) (hS_maps hp))
    obtain ⟨_, hL3, _⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage3
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage3) rfl hS3_f hbg3 heq hp hp0
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, eb22, eb23, _⟩ := hbg p hp
    obtain ⟨_, dg22, dg23, dg33, _⟩ := heq p hp
    obtain ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk22, dzk23, dzk33, dzw1, _⟩ := heq z hz
    obtain ⟨_, _, _, _, jn22, jn23, jn32, jn33⟩ := hjac_proj z
    have hδg_b2 := halg.2.1 (δJ_S.g22 (cylToStereo4 c p)) (δJ_S.g23 (cylToStereo4 c p))
      (δJ_S.g33 (cylToStereo4 c p)) (JS_bg.b22 (cylToStereo4 c p)) (JS_bg.b23 (cylToStereo4 c p))
    have hq2_4 :
        4 * (J_C.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 J_C.toStage3) (linJetMetric4 J_C.toStage3 δJ_C) p 0 2 +
          δJ_C.g22 p * J_C.b22 p + δJ_C.g23 p * J_C.b23 p =
        cylJac22 c p *
          (4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (cylToStereo4 c p) 0 2 +
            δJ_S.g22 (cylToStereo4 c p) * JS_bg.b22 (cylToStereo4 c p) +
            δJ_S.g23 (cylToStereo4 c p) * JS_bg.b23 (cylToStereo4 c p)) +
        cylJac32 c p *
          (4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (cylToStereo4 c p) 0 3 +
            δJ_S.g23 (cylToStereo4 c p) * JS_bg.b22 (cylToStereo4 c p) +
            δJ_S.g33 (cylToStereo4 c p) * JS_bg.b23 (cylToStereo4 c p)) := by
      rw [eΩ, hL3.2.2.2.1, dg22, dg23, eb22, eb23]
      dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullVec2, cylPullVec3]
      have hb1 := hδg_b2.1; dsimp only at hb1
      linear_combination hb1
    have hq3_4 :
        4 * (J_C.Ω₀ p) ^ 2 * linRicci4 (jetDoubleNullMetric4 J_C.toStage3) (linJetMetric4 J_C.toStage3 δJ_C) p 0 3 +
          δJ_C.g23 p * J_C.b22 p + δJ_C.g33 p * J_C.b23 p =
        cylJac23 c p *
          (4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (cylToStereo4 c p) 0 2 +
            δJ_S.g22 (cylToStereo4 c p) * JS_bg.b22 (cylToStereo4 c p) +
            δJ_S.g23 (cylToStereo4 c p) * JS_bg.b23 (cylToStereo4 c p)) +
        cylJac33 c p *
          (4 * (JS_bg.Ω₀ (cylToStereo4 c p)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 JS_bg.toStage3) (linJetMetric4 JS_bg.toStage3 δJ_S) (cylToStereo4 c p) 0 3 +
            δJ_S.g23 (cylToStereo4 c p) * JS_bg.b22 (cylToStereo4 c p) +
            δJ_S.g33 (cylToStereo4 c p) * JS_bg.b23 (cylToStereo4 c p)) := by
      rw [eΩ, hL3.2.2.2.2.1, dg23, dg33, eb22, eb23]
      dsimp only [cylPullbackJetData4, cylPullSym23, cylPullSym33, cylPullVec2, cylPullVec3]
      have hb2 := hδg_b2.2; dsimp only at hb2
      linear_combination hb2
    refine ⟨dzΩ, dz22, dz23, dz33, dzb12, dzb13, dzk22, dzk23, dzk33, dzw1, ?_, ?_,
      (hzero_sym z).1.symm, (hzero_sym z).2.1.symm, (hzero_sym z).2.2.symm, rfl,
      (hzero_vec z).1.symm, (hzero_vec z).2.symm, rfl⟩
    · unfold genLinStage4Step linStage4Step cylPullbackJetData4 cylPullVec2
      dsimp only
      simp only [← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn22, ← jn23, hq2_4, hq3_4, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).1
    · unfold genLinStage4Step linStage4Step cylPullbackJetData4 cylPullVec3
      dsimp only
      simp only [← hJS_def, show projH4 z = p from rfl]
      rw [hsp_eq, ← jn32, ← jn33, hq2_4, hq3_4, eg22, eg23, eg33]
      exact (halg.2.2.1 _ _).2
  · -- Stage 5 RHS:
    intro z hz
    let p := projH4 z
    have hp : p ∈ Wc := hWc_proj z hz
    have hp0 : p 0 = 0 := projH4_zero z
    have hsp_eq : projH4 (cylToStereo4 c z) = cylToStereo4 c p := projH4_cylToStereo4 c z
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c (cylSlab4_sub_band c hp)
    have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 (hΔS_ne (cylToStereo4 c p) (hS_maps hp))
    obtain ⟨_, _, hD4⟩ := linStage_curv_cylPullback_on b hb c hS JS_bg.toStage4
      (fun m => (unitKerrVacJet_forall_nat_cd b hb c m).toStage4) rfl hS4_f hbg4 heq hp hp0
    obtain ⟨_, hdg22, hdg23, hdg33⟩ := linStage_deriv1_cylPullback_on b hb c hS hbg heq hp
    obtain ⟨eΩ, eg22, eg23, eg33, _, _, _, _, _, _, _, _, eh0, eh1, eh2⟩ := hbg p hp
    obtain ⟨jm22, jm23, jm32, jm33, _⟩ := hjac_proj z
    have hmat := halg.2.2.2 (pderiv4 1 δJ_S.g22 (cylToStereo4 c p))
      (pderiv4 1 δJ_S.g23 (cylToStereo4 c p)) (pderiv4 1 δJ_S.g33 (cylToStereo4 c p))
      (JS_bg.h22 (cylToStereo4 c p)) (JS_bg.h23 (cylToStereo4 c p)) (JS_bg.h33 (cylToStereo4 c p))
    have hpp : projH4 p = p := projH4_idem z
    unfold genLinStage5SymRHS linStage5SymRHS linStage2Mat4
    dsimp only [tanPairA, tanPairB]
    simp only [← hJS_def, hpp, projH4_idem, show projH4 z = p from rfl]
    rw [eg22, eg23, eg33, hdg22, hdg23, hdg33, eh0, eh1, eh2, eΩ, hD4.1, hD4.2.1, hD4.2.2]
    dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33]
    rw [hmat.1, hmat.2.1, hmat.2.2]
    simp_rw [hsp_eq, ← jm22, ← jm23, ← jm32, ← jm33]
    exact ⟨by ring, by ring, by ring⟩

/-! #### 6B.2. Explicit 1D Cylindrical Background Jet, Chart-Independent Pullback, and North–South Gluing -/

/-- Explicit 1D rational Stage-0..5 profiles of the stationary unit-mass subextremal Kerr horizon
collar jet in cylindrical `(z = cos θ)` coordinates at `v = 1` (`E = 1`). -/
private def cylKerrG22_1D (b z : ℝ) : ℝ :=
  4 * (1 + b ^ 2 * z ^ 2) / ((1 + b ^ 2) ^ 2 * (1 - z ^ 2))

private def cylKerrG33_1D (b z : ℝ) : ℝ :=
  4 * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2)

private def cylKerrB12_1D (b z : ℝ) : ℝ :=
  -b ^ 2 * (1 + b ^ 2) ^ 2 * z * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2) ^ 2

private def cylKerrB13_1D (b z : ℝ) : ℝ :=
  -b * ((b ^ 4 - b ^ 2) * z ^ 2 - b ^ 2 - 3) / (2 * (1 + b ^ 2 * z ^ 2))

private def cylKerrK22_1D (b z : ℝ) : ℝ :=
  -8 / ((1 - z ^ 2) * (1 + b ^ 2 * z ^ 2))

private def cylKerrK23_1D (b z : ℝ) : ℝ :=
  -8 * b ^ 3 * z * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2) ^ 2

private def cylKerrK33_1D (b z : ℝ) : ℝ :=
  4 * (1 - z ^ 2) *
    ((b ^ 6 - b ^ 4) * z ^ 4 + (-b ^ 6 - 2 * b ^ 4 - 5 * b ^ 2) * z ^ 2 + (b ^ 4 + b ^ 2 - 2)) /
    (1 + b ^ 2 * z ^ 2) ^ 3

private def cylKerrW1_1D (b z : ℝ) : ℝ :=
  (3 * b ^ 10 * z ^ 6 - 3 * b ^ 10 * z ^ 4 - 6 * b ^ 8 * z ^ 6 + 12 * b ^ 8 * z ^ 4 -
    18 * b ^ 8 * z ^ 2 + 3 * b ^ 6 * z ^ 6 + 9 * b ^ 6 * z ^ 4 - 45 * b ^ 6 * z ^ 2 + b ^ 6 +
    30 * b ^ 4 * z ^ 4 - 48 * b ^ 4 * z ^ 2 - 6 * b ^ 4 + 15 * b ^ 2 * z ^ 2 - 15 * b ^ 2 + 4) /
  (16 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 3)

private def cylKerrB22_1D (b z : ℝ) : ℝ :=
  b ^ 2 * z * (1 + b ^ 2) ^ 2 * (z ^ 2 - 1) *
    (3 * b ^ 10 * z ^ 6 - 3 * b ^ 10 * z ^ 4 - 6 * b ^ 8 * z ^ 6 + 12 * b ^ 8 * z ^ 4 -
      30 * b ^ 8 * z ^ 2 + 3 * b ^ 6 * z ^ 6 + 9 * b ^ 6 * z ^ 4 - 81 * b ^ 6 * z ^ 2 +
      5 * b ^ 6 + 30 * b ^ 4 * z ^ 4 - 84 * b ^ 4 * z ^ 2 + 6 * b ^ 4 +
      3 * b ^ 2 * z ^ 2 - 3 * b ^ 2 + 8) /
  (4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5)

private def cylKerrB23_1D (b z : ℝ) : ℝ :=
  -b *
    (3 * b ^ 14 * z ^ 8 - 3 * b ^ 14 * z ^ 6 - 9 * b ^ 12 * z ^ 8 + 12 * b ^ 12 * z ^ 6 -
      21 * b ^ 12 * z ^ 4 + 9 * b ^ 10 * z ^ 8 - 6 * b ^ 10 * z ^ 6 - 30 * b ^ 10 * z ^ 4 -
      b ^ 10 * z ^ 2 - 3 * b ^ 8 * z ^ 8 + 36 * b ^ 8 * z ^ 6 - 12 * b ^ 8 * z ^ 4 +
      28 * b ^ 8 * z ^ 2 + b ^ 8 - 39 * b ^ 6 * z ^ 6 + 54 * b ^ 6 * z ^ 4 +
      102 * b ^ 6 * z ^ 2 + 3 * b ^ 6 - 87 * b ^ 4 * z ^ 4 + 116 * b ^ 4 * z ^ 2 +
      21 * b ^ 4 - 53 * b ^ 2 * z ^ 2 + 25 * b ^ 2 - 18) /
  (8 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4)

private def cylKerrH22_1D (b z : ℝ) : ℝ :=
  2 *
    (b ^ 10 * z ^ 8 - 5 * b ^ 10 * z ^ 6 + 4 * b ^ 10 * z ^ 4 - b ^ 8 * z ^ 8 - 4 * b ^ 8 * z ^ 2 +
      5 * b ^ 6 * z ^ 6 + 2 * b ^ 6 * z ^ 4 - 21 * b ^ 6 * z ^ 2 + 18 * b ^ 4 * z ^ 4 -
      28 * b ^ 4 * z ^ 2 - 2 * b ^ 4 + 5 * b ^ 2 * z ^ 2 - 7 * b ^ 2 + 1) /
  (unitKerrKappa b * (z ^ 2 - 1) * (1 + b ^ 2 * z ^ 2) ^ 4)

private def cylKerrH23_1D (b z : ℝ) : ℝ :=
  b ^ 3 * z * (z ^ 2 - 1) *
    (2 * b ^ 10 * z ^ 6 + b ^ 10 * z ^ 4 - 4 * b ^ 8 * z ^ 6 + 15 * b ^ 8 * z ^ 4 -
      22 * b ^ 8 * z ^ 2 + 2 * b ^ 6 * z ^ 6 + 11 * b ^ 6 * z ^ 4 - 48 * b ^ 6 * z ^ 2 -
      7 * b ^ 6 + 21 * b ^ 4 * z ^ 4 - 38 * b ^ 4 * z ^ 2 - 13 * b ^ 4 +
      12 * b ^ 2 * z ^ 2 - 5 * b ^ 2 + 9) /
  (unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5)

private def cylKerrH33_1D (b z : ℝ) : ℝ :=
  -(z ^ 2 - 1) *
    (b ^ 16 * z ^ 10 - 2 * b ^ 16 * z ^ 8 + b ^ 16 * z ^ 6 - 3 * b ^ 14 * z ^ 10 +
      5 * b ^ 14 * z ^ 8 - 17 * b ^ 14 * z ^ 6 + 15 * b ^ 14 * z ^ 4 + 3 * b ^ 12 * z ^ 10 -
      3 * b ^ 12 * z ^ 8 - 44 * b ^ 12 * z ^ 6 + 59 * b ^ 12 * z ^ 4 - 5 * b ^ 12 * z ^ 2 -
      b ^ 10 * z ^ 10 + 15 * b ^ 10 * z ^ 8 - 64 * b ^ 10 * z ^ 6 + 116 * b ^ 10 * z ^ 4 -
      15 * b ^ 10 * z ^ 2 - 3 * b ^ 10 - 15 * b ^ 8 * z ^ 8 - 13 * b ^ 8 * z ^ 6 +
      132 * b ^ 8 * z ^ 4 - 5 * b ^ 8 * z ^ 2 - 9 * b ^ 8 - 55 * b ^ 6 * z ^ 6 +
      101 * b ^ 6 * z ^ 4 + 43 * b ^ 6 * z ^ 2 - 9 * b ^ 6 - 39 * b ^ 4 * z ^ 4 +
      62 * b ^ 4 * z ^ 2 + 7 * b ^ 4 - 16 * b ^ 2 * z ^ 2 + 16 * b ^ 2 - 2) /
  (unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 6)

/-- Chart-independent 1D stationary cylindrical background jet `cylUnitKerrVacJet b` on `cylBand4`,
whose 15 Stage-0..5 fields agree with `cylPullbackJetData4 c (unitKerrVacJet b hb c)` on
`cylSlab4 c` for both `c = true` and `c = false`. -/
private def cylUnitKerrVacJet (b : ℝ) : DoubleNullJetData4 where
  Ω₀   := fun w => kerrExpWeight b (1 / 2) w
  g22  := fun w => cylKerrG22_1D b (w 2)
  g23  := fun _ => 0
  g33  := fun w => cylKerrG33_1D b (w 2)
  b12  := fun w => kerrExpWeight b 1 w * cylKerrB12_1D b (w 2)
  b13  := fun w => kerrExpWeight b 1 w * cylKerrB13_1D b (w 2)
  k22  := fun w => kerrExpWeight b 1 w * cylKerrK22_1D b (w 2)
  k23  := fun w => kerrExpWeight b 1 w * cylKerrK23_1D b (w 2)
  k33  := fun w => kerrExpWeight b 1 w * cylKerrK33_1D b (w 2)
  w1   := fun w => kerrExpWeight b 1 w * cylKerrW1_1D b (w 2)
  b22  := fun w => kerrExpWeight b 2 w * cylKerrB22_1D b (w 2)
  b23  := fun w => kerrExpWeight b 2 w * cylKerrB23_1D b (w 2)
  h22  := fun w => kerrExpWeight b 2 w * cylKerrH22_1D b (w 2)
  h23  := fun w => kerrExpWeight b 2 w * cylKerrH23_1D b (w 2)
  h33  := fun w => kerrExpWeight b 2 w * cylKerrH33_1D b (w 2)
  w2   := fun _ => 0
  b32  := fun _ => 0
  b33  := fun _ => 0
  tau3 := fun _ => 0

/-- Stage-0 agreement (`Ω₀, g22, g23, g33`) between `cylUnitKerrVacJet b` and
`cylPullbackJetData4 c (unitKerrVacJet b hb c)` across all of `cylBand4 = {|x 2| < 1}`. -/
private lemma cylPullback_unitKerrVacJet_stage0_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {x : Vec4} (hx : |x 2| < 1) :
    let J_C := cylUnitKerrVacJet b
    let J_P := cylPullbackJetData4 c (unitKerrVacJet b hb c)
    J_C.Ω₀ x = J_P.Ω₀ x ∧ J_C.g22 x = J_P.g22 x ∧
    J_C.g23 x = J_P.g23 x ∧ J_C.g33 x = J_P.g33 x := by
  intro J_C J_P
  have hlt := abs_lt.mp hx
  have h1mz2_pos : 0 < 1 - (x 2) ^ 2 := by nlinarith [hlt.1, hlt.2]
  have h1mz2_ne : 1 - (x 2) ^ 2 ≠ 0 := h1mz2_pos.ne'
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * (x 2) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b * x 2)]
  have h1m_ne : 1 - x 2 ≠ 0 := by linarith [hlt.2]
  have h1p_ne' : 1 + x 2 ≠ 0 := by linarith [hlt.1]
  obtain ⟨_, hρ_ne, hdr_ne, h1py_pos⟩ := cylRho_pos_and_drho_ne c hx
  have h1py_ne : 1 + poleSign c * x 2 ≠ 0 := h1py_pos.ne'
  have h1my_pos : 0 < 1 - poleSign c * x 2 := by cases c <;> simp [poleSign] <;> linarith
  have hq_nonneg : 0 ≤ (1 - poleSign c * x 2) / (1 + poleSign c * x 2) :=
    le_of_lt (div_pos h1my_pos h1py_pos)
  set ρ := cylRho c (x 2)
  set dρ := cylDrho c (x 2)
  have hρ_sq : ρ ^ 2 = (1 - poleSign c * x 2) / (1 + poleSign c * x 2) := Real.sq_sqrt hq_nonneg
  have hdρ_sq : dρ ^ 2 = 1 / ((1 + poleSign c * x 2) ^ 3 * (1 - poleSign c * x 2)) := by
    dsimp [dρ, cylDrho]
    have hε2 : (poleSign c) ^ 2 = 1 := poleSign_sq c
    have h1my_ne : 1 - poleSign c * x 2 ≠ 0 := h1my_pos.ne'
    rw [div_pow, mul_pow, neg_sq, hε2, hρ_sq]
    field_simp [h1py_ne, h1my_ne]
  let sx := cylToStereo4 c x
  let q : Pt2 := (sx 2, sx 3)
  have hcs : Real.cos (x 3) ^ 2 + Real.sin (x 3) ^ 2 = 1 := Real.cos_sq_add_sin_sq (x 3)
  have hsx2 : sx 2 = ρ * Real.cos (x 3) := rfl
  have hsx3 : sx 3 = ρ * Real.sin (x 3) := rfl
  have hnorm_q : normSq2 q = ρ ^ 2 := by
    dsimp [q, normSq2]
    rw [hsx2, hsx3]
    linear_combination (ρ ^ 2) * hcs
  have h1p_q : 1 + normSq2 q = 2 / (1 + poleSign c * x 2) := by
    rw [hnorm_q, hρ_sq]; field_simp [h1py_ne]; ring
  have h1m_q : 1 - normSq2 q = 2 * poleSign c * x 2 / (1 + poleSign c * x 2) := by
    rw [hnorm_q, hρ_sq]; field_simp [h1py_ne]; ring
  have hε2 : (poleSign c) ^ 2 = 1 := poleSign_sq c
  have hW_q : unitKerrW b q = 1 + b ^ 2 * (x 2) ^ 2 := by
    unfold unitKerrW
    rw [h1m_q, h1p_q]
    cases c <;>
      (simp only [poleSign, eq_self, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
         sub_neg_eq_add, ← sub_eq_add_neg]
       field_simp [h1m_ne, h1p_ne']
       try ring)
  have hW_ne : unitKerrW b q ≠ 0 := by rw [hW_q]; exact hSig_ne
  have h1p_ne : 1 + normSq2 q ≠ 0 := one_add_normSq2_ne_zero q
  have hcg_sx := unitKerrSlice_collarG_eq b (le_of_lt hb) c sx
  dsimp only at hcg_sx
  obtain ⟨hg22_s, hg23_s, hg33_s⟩ := hcg_sx
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, unitKerrVacJet,
      doubleNullCubicCollarJet4, collarOmega0, kerrExpWeight]
    rw [kerrSurfaceGravity_unit_eq (le_of_lt hb), projH4_one]
    simp [cylToStereo4]
  · dsimp only [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym22,
      unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [hg22_s, hg23_s, hg33_s]
    have hrad : cylJac22 c x * sx 2 + cylJac32 c x * sx 3 = dρ * ρ := by
      rw [hsx2, hsx3]
      dsimp [cylJac22, cylJac32, dρ]
      linear_combination (dρ * ρ) * hcs
    have hjsq : (cylJac22 c x) ^ 2 + (cylJac32 c x) ^ 2 = dρ ^ 2 := by
      dsimp [cylJac22, cylJac32, dρ]
      linear_combination (dρ ^ 2) * hcs
    have hcomb :
        (cylJac22 c x) ^ 2 * (unitKerrHorA0 b q - unitKerrHorB0 b q * (sx 2) ^ 2) +
        2 * cylJac22 c x * cylJac32 c x * (-unitKerrHorB0 b q * sx 2 * sx 3) +
        (cylJac32 c x) ^ 2 * (unitKerrHorA0 b q - unitKerrHorB0 b q * (sx 3) ^ 2) =
        dρ ^ 2 * unitKerrHorA0 b q - (dρ ^ 2 * ρ ^ 2) * unitKerrHorB0 b q := by
      linear_combination (unitKerrHorA0 b q) * hjsq -
        (unitKerrHorB0 b q * (cylJac22 c x * sx 2 + cylJac32 c x * sx 3 + dρ * ρ)) * hrad
    change cylKerrG22_1D b (x 2) =
      (cylJac22 c x) ^ 2 * unitKerrHorG22 b q +
      2 * cylJac22 c x * cylJac32 c x * unitKerrHorG23 b q +
      (cylJac32 c x) ^ 2 * unitKerrHorG33 b q
    unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33
    change cylKerrG22_1D b (x 2) = _
    rw [hcomb]
    unfold cylKerrG22_1D unitKerrHorA0 unitKerrHorB0
    rw [hW_q, h1p_q, hdρ_sq, hρ_sq, hnorm_q, hρ_sq]
    have h1mz_fac : 1 - (x 2) ^ 2 = (1 - x 2) * (1 + x 2) := by ring
    rw [h1mz_fac]
    cases c <;>
      (simp only [poleSign, eq_self, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
         sub_neg_eq_add, ← sub_eq_add_neg]
       field_simp [hb2_ne, hSig_ne, h1m_ne, h1p_ne']
       try ring)
  · dsimp only [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym23,
      unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [hg22_s, hg23_s, hg33_s]
    have horth : cylJac22 c x * cylJac23 c x + cylJac32 c x * cylJac33 c x = 0 := by
      dsimp [cylJac22, cylJac23, cylJac32, cylJac33]; ring
    have htan : cylJac23 c x * sx 2 + cylJac33 c x * sx 3 = 0 := by
      rw [hsx2, hsx3]; dsimp [cylJac23, cylJac33, ρ]; ring
    change (0 : ℝ) =
      cylJac22 c x * cylJac23 c x * unitKerrHorG22 b q +
      (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * unitKerrHorG23 b q +
      cylJac32 c x * cylJac33 c x * unitKerrHorG33 b q
    unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33
    linear_combination -(unitKerrHorA0 b q) * horth +
      (unitKerrHorB0 b q * (cylJac22 c x * sx 2 + cylJac32 c x * sx 3)) * htan
  · dsimp only [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym33,
      unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [hg22_s, hg23_s, hg33_s]
    have htan : cylJac23 c x * sx 2 + cylJac33 c x * sx 3 = 0 := by
      rw [hsx2, hsx3]; dsimp [cylJac23, cylJac33, ρ]; ring
    have hjsq : (cylJac23 c x) ^ 2 + (cylJac33 c x) ^ 2 = ρ ^ 2 := by
      dsimp [cylJac23, cylJac33, ρ]
      linear_combination (ρ ^ 2) * hcs
    change cylKerrG33_1D b (x 2) =
      (cylJac23 c x) ^ 2 * unitKerrHorG22 b q +
      2 * cylJac23 c x * cylJac33 c x * unitKerrHorG23 b q +
      (cylJac33 c x) ^ 2 * unitKerrHorG33 b q
    unfold unitKerrHorG22 unitKerrHorG23 unitKerrHorG33
    have hcomb :
        (cylJac23 c x) ^ 2 * (unitKerrHorA0 b q - unitKerrHorB0 b q * (sx 2) ^ 2) +
        2 * cylJac23 c x * cylJac33 c x * (-unitKerrHorB0 b q * sx 2 * sx 3) +
        (cylJac33 c x) ^ 2 * (unitKerrHorA0 b q - unitKerrHorB0 b q * (sx 3) ^ 2) =
        ρ ^ 2 * unitKerrHorA0 b q := by
      linear_combination (unitKerrHorA0 b q) * hjsq -
        (unitKerrHorB0 b q * (cylJac23 c x * sx 2 + cylJac33 c x * sx 3)) * htan
    change cylKerrG33_1D b (x 2) = _
    rw [hcomb]
    unfold cylKerrG33_1D unitKerrHorA0
    rw [hW_q, h1p_q, hρ_sq]
    cases c <;>
      (simp only [poleSign, eq_self, Bool.false_eq_true, ↓reduceIte, one_mul, neg_one_mul,
         sub_neg_eq_add, ← sub_eq_add_neg]
       field_simp [hSig_ne, h1m_ne, h1p_ne']
       try ring)

/-- Cylindrical horizon slice embedding `Φ_{0,cyl}(u, v, z, φ) = (v, r_+(b), z, φ + Ω_ℋ(b)(v - 1))`. -/
private def cylPhi0 (b : ℝ) (w : Vec4) : Vec4 :=
  mkVec4 (w 1) (unitKerrRPlus b) (w 2) (w 3 + unitKerrOmH b * (w 1 - 1))

/-- 1D cylindrical ingoing null normal profile at `v = 1` (`E = 1`). -/
private def cylPhi1_1D (b z : ℝ) : Vec4 :=
  mkVec4
    (-b ^ 2 * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2))
    (-2 * (1 + b ^ 2) / (1 + b ^ 2 * z ^ 2))
    0
    (-b * (b ^ 2 * z ^ 2 + b ^ 2 + 2) / (2 * (1 + b ^ 2 * z ^ 2)))

private def cylPhi1 (b : ℝ) (w : Vec4) : Vec4 :=
  kerrExpWeight b 1 w • cylPhi1_1D b (w 2)

private def cylPhiDeg1 (b : ℝ) (w : Vec4) : Vec4 :=
  cylPhi0 b (projH4 w) + (w 0) • cylPhi1 b (projH4 w)

private lemma cylToStereo4_cylPhi0 (b : ℝ) (hb : |b| ≤ 1) (c : Bool) (w : Vec4) :
    cylToStereo4 c (cylPhi0 b w) =
      horizonSlicePhi0 1 (unitKerrSpin b) 1 (cylToStereo4 c w) := by
  have hrP := (kerrOuterHorizonRadius_unit_eq hb).symm
  have hOm := (kerrHorizonAngularVelocity_unit_eq hb).symm
  have harg : w 3 + unitKerrOmH b * (w 1 - 1) =
      w 3 + (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (w 1 - 1)) := by rw [hOm]
  ext i
  fin_cases i
  · simp [cylToStereo4, cylPhi0, horizonSlicePhi0]
  · simp [cylToStereo4, cylPhi0, horizonSlicePhi0, hrP]
  · dsimp only [cylToStereo4, cylPhi0, horizonSlicePhi0]
    simp only [Fin.reduceFinMk, mkVec4_one, mkVec4_two, mkVec4_three, harg, Real.cos_add]
    ring
  · dsimp only [cylToStereo4, cylPhi0, horizonSlicePhi0]
    simp only [Fin.reduceFinMk, mkVec4_one, mkVec4_two, mkVec4_three, harg, Real.sin_add]
    ring

private lemma contDiffOn_cylPhiDeg1 {n : WithTop ℕ∞} (b : ℝ) :
    ContDiffOn ℝ n (cylPhiDeg1 b) cylBand4 := by
  have hden_ne : ∀ x ∈ cylBand4, 1 + b ^ 2 * (x 2) ^ 2 ≠ 0 :=
    fun x _ => by nlinarith [sq_nonneg (b * x 2)]
  have hden2_ne : ∀ x ∈ cylBand4, 2 * (1 + b ^ 2 * (x 2) ^ 2) ≠ 0 :=
    fun x hx => mul_ne_zero two_ne_zero (hden_ne x hx)
  have hc0 := contDiffOn_coord4 (n := n) 0 cylBand4
  have hc1 := contDiffOn_coord4 (n := n) 1 cylBand4
  have hc2 := contDiffOn_coord4 (n := n) 2 cylBand4
  have hc3 := contDiffOn_coord4 (n := n) 3 cylBand4
  have hden : ContDiffOn ℝ n (fun x : Vec4 => 1 + b ^ 2 * (x 2) ^ 2) cylBand4 :=
    contDiffOn_const.add (contDiffOn_const.mul (hc2.pow 2))
  have hE : ContDiffOn ℝ n (kerrExpWeight b 1) cylBand4 :=
    Real.contDiff_exp.comp_contDiffOn
      (contDiffOn_const.mul (hc1.sub contDiffOn_const))
  have hΦ0 : ContDiffOn ℝ n (fun x : Vec4 => cylPhi0 b (projH4 x)) cylBand4 := by
    have hfn : (fun x : Vec4 => cylPhi0 b (projH4 x)) = fun x : Vec4 =>
        (x 1) • basisVec4 0 + (unitKerrRPlus b) • basisVec4 1 + (x 2) • basisVec4 2 +
          (x 3 + unitKerrOmH b * (x 1 - 1)) • basisVec4 3 := by
      ext x i
      fin_cases i <;>
        simp [cylPhi0, projH4_one, projH4_two, projH4_three, mkVec4, basisVec4_apply]
    rw [hfn]
    exact (((hc1.smul contDiffOn_const).add contDiffOn_const).add (hc2.smul contDiffOn_const)).add
      ((hc3.add (contDiffOn_const.mul (hc1.sub contDiffOn_const))).smul contDiffOn_const)
  have hΦ1 : ContDiffOn ℝ n (fun x : Vec4 => cylPhi1 b (projH4 x)) cylBand4 := by
    have hp0 : ContDiffOn ℝ n
        (fun x : Vec4 => -b ^ 2 * (1 - (x 2) ^ 2) / (1 + b ^ 2 * (x 2) ^ 2)) cylBand4 :=
      (contDiffOn_const.mul (contDiffOn_const.sub (hc2.pow 2))).div hden hden_ne
    have hp1 : ContDiffOn ℝ n
        (fun x : Vec4 => -2 * (1 + b ^ 2) / (1 + b ^ 2 * (x 2) ^ 2)) cylBand4 :=
      contDiffOn_const.div hden hden_ne
    have hp3 : ContDiffOn ℝ n
        (fun x : Vec4 => -b * (b ^ 2 * (x 2) ^ 2 + b ^ 2 + 2) /
          (2 * (1 + b ^ 2 * (x 2) ^ 2))) cylBand4 :=
      (contDiffOn_const.mul (((contDiffOn_const.mul (hc2.pow 2)).add contDiffOn_const).add
        contDiffOn_const)).div (contDiffOn_const.mul hden) hden2_ne
    have hfn : (fun x : Vec4 => cylPhi1 b (projH4 x)) = fun x : Vec4 =>
        kerrExpWeight b 1 x •
          (((-b ^ 2 * (1 - (x 2) ^ 2) / (1 + b ^ 2 * (x 2) ^ 2)) • basisVec4 0 +
            (-2 * (1 + b ^ 2) / (1 + b ^ 2 * (x 2) ^ 2)) • basisVec4 1) +
           (-b * (b ^ 2 * (x 2) ^ 2 + b ^ 2 + 2) / (2 * (1 + b ^ 2 * (x 2) ^ 2))) • basisVec4 3) := by
      ext x i
      fin_cases i <;>
        simp [cylPhi1, cylPhi1_1D, kerrExpWeight_projH4, projH4_two, mkVec4, basisVec4_apply]
    rw [hfn]
    exact hE.smul (((hp0.smul contDiffOn_const).add (hp1.smul contDiffOn_const)).add
      (hp3.smul contDiffOn_const))
  exact hΦ0.add (hc0.smul hΦ1)

/-- `D(cylToStereo4 c)(cylPhi0 b p) *ᵥ cylPhi1 b p` coincides with the stereographic ingoing
null normal `nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c p)` for every `p ∈ cylBand4`
with `p 0 = 0`. -/
private lemma fderiv_cylToStereo4_cylPhi1_eq_nullSlicePhi1 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : |p 2| < 1) (hp0 : p 0 = 0) :
    let g_K := kerrIngoingPolarMetric4 c 1 (unitKerrSpin b)
    let Φ₀ := horizonSlicePhi0 1 (unitKerrSpin b) 1
    let κ := kerrSurfaceGravity 1 (unitKerrSpin b)
    fderiv ℝ (cylToStereo4 c) (cylPhi0 b p) (cylPhi1 b p) =
      nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c p) := by
  intro g_K Φ₀ κ
  set q := cylPhi0 b p
  set sp := cylToStereo4 c p
  have hsp0 : sp 0 = 0 := by simp [sp, cylToStereo4, hp0]
  have hsp_proj : projH4 sp = sp := projH4_eq_self hsp0
  have hq_band : |q 2| < 1 := by simpa [q, cylPhi0] using hp
  have hd_q : DifferentiableAt ℝ (cylToStereo4 c) q :=
    ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
      (isOpen_cylBand4.mem_nhds hq_band)).differentiableAt one_ne_zero
  have hΦ0_eq : cylToStereo4 c q = Φ₀ sp := cylToStereo4_cylPhi0 b (le_of_lt hb) c p
  have hpb_q : pullbackSym2_4 (cylToStereo4 c) g_K q =
      kerrIngoingCylMetric4 1 (unitKerrSpin b) q :=
    pullback_cylToStereo4_eq c (kerrIngoingPolarData4 1 (unitKerrSpin b)) hq_band
  have hbilin : ∀ u v : Vec4,
      slicePair4 g_K Φ₀ sp (fderiv ℝ (cylToStereo4 c) q u) (fderiv ℝ (cylToStereo4 c) q v) =
        bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) u v := by
    intro u v
    unfold slicePair4
    rw [hsp_proj, ← hΦ0_eq]
    exact pullbackSym2_4_to_bilinForm4 hd_q hpb_q u v
  have hfderiv_vec : ∀ u : Vec4, ∀ α : Fin 4,
      (fderiv ℝ (cylToStereo4 c) q u) α = ∑ μ : Fin 4, u μ * jacobianMat4 (cylToStereo4 c) q α μ := by
    intro u α
    have hcoord : HasFDerivAt (fun z => (cylToStereo4 c z) α)
        ((coordCLM4 α).comp (fderiv ℝ (cylToStereo4 c) q)) q :=
      (coordCLM4 α).hasFDerivAt.comp q hd_q.hasFDerivAt
    change ((coordCLM4 α).comp (fderiv ℝ (cylToStereo4 c) q)) u = _
    rw [← hcoord.fderiv, fderiv_apply_eq_sum_pderiv4]; rfl
  obtain ⟨hV1_eq, hV2_eq, hV3_eq⟩ := sliceTangentVec4_horizonSlicePhi0 1 (unitKerrSpin b) 1 sp
  dsimp only at hV1_eq hV2_eq hV3_eq
  rw [hsp_proj] at hV1_eq
  set V₁ := sliceTangentVec4 Φ₀ 1 sp
  set V₂ := sliceTangentVec4 Φ₀ 2 sp
  set V₃ := sliceTangentVec4 Φ₀ 3 sp
  have hjac_q : jacobianMat4 (cylToStereo4 c) q =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylDrho c (q 2) * Real.cos (q 3), -cylRho c (q 2) * Real.sin (q 3);
         0, 0, cylDrho c (q 2) * Real.sin (q 3),  cylRho c (q 2) * Real.cos (q 3)] := by
    simpa [cylDrho, cylRho] using jacobianMat4_cylToStereo4 c hq_band
  -- Express `V₁, V₂, V₃` as images under `fderiv ℝ (cylToStereo4 c) q`:
  have hOm : kerrHorizonAngularVelocity 1 (unitKerrSpin b) = unitKerrOmH b :=
    kerrHorizonAngularVelocity_unit_eq (le_of_lt hb)
  have hsp1 : sp 1 = p 1 := by simp [sp, cylToStereo4]
  let ξ_cyl : Vec4 := mkVec4 1 0 0 (unitKerrOmH b)
  have hV1_im : fderiv ℝ (cylToStereo4 c) q ξ_cyl = V₁ := by
    dsimp only [Φ₀] at hΦ0_eq
    rw [hV1_eq, ← hΦ0_eq]
    ext α
    rw [hfderiv_vec ξ_cyl α, hjac_q]
    fin_cases α <;>
      simp [ξ_cyl, horizonKillingPolarVec4, hOm, cylToStereo4, cylRho, Fin.sum_univ_four]
  obtain ⟨_, hρ_ne, hdr_ne, _⟩ := cylRho_pos_and_drho_ne c hq_band
  let u2_cyl : Vec4 :=
    (Real.cos (p 3) / cylDrho c (q 2)) • basisVec4 2 +
      (-Real.sin (p 3) / cylRho c (q 2)) • basisVec4 3
  let u3_cyl : Vec4 :=
    (Real.sin (p 3) / cylDrho c (q 2)) • basisVec4 2 +
      (Real.cos (p 3) / cylRho c (q 2)) • basisVec4 3
  have hV2_im : fderiv ℝ (cylToStereo4 c) q u2_cyl = V₂ := by
    rw [hV2_eq, hsp1]
    ext α
    rw [hfderiv_vec u2_cyl α, hjac_q]
    have hq3 : q 3 = p 3 + kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1) := by
      simp [q, cylPhi0, hOm]
    fin_cases α
    · simp [u2_cyl, basisVec4_apply, Fin.sum_univ_four]
    · simp [u2_cyl, basisVec4_apply, Fin.sum_univ_four]
    · simp only [u2_cyl, Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add, zero_mul, mul_zero, one_mul, mul_one, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, mkVec4_two]
      have hc1 : (Real.cos (p 3) / cylDrho c (q 2)) * (cylDrho c (q 2) * Real.cos (q 3)) =
          Real.cos (p 3) * Real.cos (q 3) := by field_simp [hdr_ne]
      have hc2 : (-Real.sin (p 3) / cylRho c (q 2)) * (-cylRho c (q 2) * Real.sin (q 3)) =
          Real.sin (p 3) * Real.sin (q 3) := by field_simp [hρ_ne]
      rw [hc1, hc2, hq3, Real.cos_add, Real.sin_add]
      linear_combination
        Real.cos (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1)) *
          Real.cos_sq_add_sin_sq (p 3)
    · simp only [u2_cyl, Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add, zero_mul, mul_zero, one_mul, mul_one, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, mkVec4_three]
      have hc1 : (Real.cos (p 3) / cylDrho c (q 2)) * (cylDrho c (q 2) * Real.sin (q 3)) =
          Real.cos (p 3) * Real.sin (q 3) := by field_simp [hdr_ne]
      have hc2 : (-Real.sin (p 3) / cylRho c (q 2)) * (cylRho c (q 2) * Real.cos (q 3)) =
          -(Real.sin (p 3) * Real.cos (q 3)) := by field_simp [hρ_ne]
      rw [hc1, hc2, hq3, Real.cos_add, Real.sin_add]
      linear_combination
        Real.sin (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1)) *
          Real.cos_sq_add_sin_sq (p 3)
  have hV3_im : fderiv ℝ (cylToStereo4 c) q u3_cyl = V₃ := by
    rw [hV3_eq, hsp1]
    ext α
    rw [hfderiv_vec u3_cyl α, hjac_q]
    have hq3 : q 3 = p 3 + kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1) := by
      simp [q, cylPhi0, hOm]
    fin_cases α
    · simp [u3_cyl, basisVec4_apply, Fin.sum_univ_four]
    · simp [u3_cyl, basisVec4_apply, Fin.sum_univ_four]
    · simp only [u3_cyl, Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add, zero_mul, mul_zero, one_mul, mul_one, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, mkVec4_two]
      have hc1 : (Real.sin (p 3) / cylDrho c (q 2)) * (cylDrho c (q 2) * Real.cos (q 3)) =
          Real.sin (p 3) * Real.cos (q 3) := by field_simp [hdr_ne]
      have hc2 : (Real.cos (p 3) / cylRho c (q 2)) * (-cylRho c (q 2) * Real.sin (q 3)) =
          -(Real.cos (p 3) * Real.sin (q 3)) := by field_simp [hρ_ne]
      rw [hc1, hc2, hq3, Real.cos_add, Real.sin_add]
      linear_combination
        -Real.sin (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1)) *
          Real.cos_sq_add_sin_sq (p 3)
    · simp only [u3_cyl, Fin.sum_univ_four, Fin.isValue, Fin.reduceFinMk, PiLp.add_apply,
        PiLp.smul_apply, smul_eq_mul, basisVec4_apply, Fin.reduceEq, ↓reduceIte, add_zero,
        zero_add, zero_mul, mul_zero, one_mul, mul_one, Matrix.of_apply, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
        Matrix.tail_cons, mkVec4_three]
      have hc1 : (Real.sin (p 3) / cylDrho c (q 2)) * (cylDrho c (q 2) * Real.sin (q 3)) =
          Real.sin (p 3) * Real.sin (q 3) := by field_simp [hdr_ne]
      have hc2 : (Real.cos (p 3) / cylRho c (q 2)) * (cylRho c (q 2) * Real.cos (q 3)) =
          Real.cos (p 3) * Real.cos (q 3) := by field_simp [hdr_ne, hρ_ne]
      rw [hc1, hc2, hq3, Real.cos_add, Real.sin_add]
      linear_combination
        Real.cos (kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (p 1 - 1)) *
          Real.cos_sq_add_sin_sq (p 3)
  -- 1D cylindrical pairings of `cylPhi1 b p`:
  have hq1 : q 1 = unitKerrRPlus b := rfl
  have hq2 : q 2 = p 2 := rfl
  have hlt := abs_lt.mp hp
  have h1mz2_ne : 1 - (p 2) ^ 2 ≠ 0 := by nlinarith [hlt.1, hlt.2]
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * (p 2) ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b * p 2)]
  have hSigK_ne : (unitKerrRPlus b) ^ 2 + (unitKerrSpin b) ^ 2 * (p 2) ^ 2 ≠ 0 := by
    unfold unitKerrRPlus unitKerrSpin
    have hpos : 0 < (2 / (1 + b ^ 2)) ^ 2 + (2 * b / (1 + b ^ 2)) ^ 2 * (p 2) ^ 2 := by positivity
    exact hpos.ne'
  have hkap_eq : κ = unitKerrKappa b := kerrSurfaceGravity_unit_eq (le_of_lt hb)
  have hΩ_sq : (collarOmega0 1 κ sp) ^ 2 = kerrExpWeight b 1 p := by
    dsimp [collarOmega0, kerrExpWeight]
    rw [hkap_eq, hsp1, ← Real.exp_nat_mul]
    congr 1; ring
  have hpair_self :
      bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) (cylPhi1 b p) (cylPhi1 b p) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta cylPhi1 cylPhi1_1D
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
  have hpair_V1 :
      bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) (cylPhi1 b p) ξ_cyl =
        -2 * (collarOmega0 1 κ sp) ^ 2 := by
    rw [hΩ_sq]
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta cylPhi1 cylPhi1_1D ξ_cyl
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin unitKerrOmH
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne, hSig_ne]; ring
  have hpair_e2 :
      bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) (cylPhi1 b p) (basisVec4 2) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      cylPhi1 cylPhi1_1D
    simp [Fin.sum_univ_four, basisVec4_apply]
  have hpair_e3 :
      bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) (cylPhi1 b p) (basisVec4 3) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta cylPhi1 cylPhi1_1D
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, PiLp.smul_apply, smul_eq_mul, mkVec4_zero, mkVec4_one, mkVec4_two,
      mkVec4_three, basisVec4_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero,
      zero_add]
    field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
  set W := fderiv ℝ (cylToStereo4 c) q (cylPhi1 b p)
  have hW_self : slicePair4 g_K Φ₀ sp W W = 0 := (hbilin _ _).trans hpair_self
  have hW_V1 : slicePair4 g_K Φ₀ sp W V₁ = -2 * (collarOmega0 1 κ sp) ^ 2 := by
    rw [← hV1_im]; exact (hbilin _ _).trans hpair_V1
  have hW_V2 : slicePair4 g_K Φ₀ sp W V₂ = 0 := by
    rw [← hV2_im]; rw [hbilin]
    dsimp [u2_cyl, bilinForm4]
    have h1 := hpair_e2; have h2 := hpair_e3
    unfold bilinForm4 at h1 h2
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (Real.cos (p 3) / cylDrho c (q 2)) * h1 +
      (-Real.sin (p 3) / cylRho c (q 2)) * h2
  have hW_V3 : slicePair4 g_K Φ₀ sp W V₃ = 0 := by
    rw [← hV3_im]; rw [hbilin]
    dsimp [u3_cyl, bilinForm4]
    have h1 := hpair_e2; have h2 := hpair_e3
    unfold bilinForm4 at h1 h2
    simp only [Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (Real.sin (p 3) / cylDrho c (q 2)) * h1 +
      (Real.cos (p 3) / cylRho c (q 2)) * h2
  -- Deduce `W = nullSlicePhi1` from the 4 pairings on the slice tangent frame `{e_r, V₁, V₂, V₃}`:
  have hΦ0_pos : Φ₀ sp ∈ kerrPositiveRadiusDomain4 := by
    change 0 < (Φ₀ sp) 1
    simp only [Φ₀, horizonSlicePhi0, mkVec4_one, kerrOuterHorizonRadius_unit_eq (le_of_lt hb),
      unitKerrRPlus]
    positivity
  have hsym : (g_K (Φ₀ (projH4 sp))).IsSymm := by
    rw [hsp_proj]
    exact (unitKerrSliceData b hb c).gK_symm (Φ₀ sp) hΦ0_pos
  have hV11 : slicePair4 g_K Φ₀ sp V₁ V₁ = 0 := by
    rw [← hV1_im, hbilin]
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta ξ_cyl
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin unitKerrOmH
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne, hSig_ne]; ring
  have hV1_e2 : bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) ξ_cyl (basisVec4 2) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4 ξ_cyl
    simp [Fin.sum_univ_four, basisVec4_apply]
  have hV1_e3 : bilinForm4 (kerrIngoingCylMetric4 1 (unitKerrSpin b) q) ξ_cyl (basisVec4 3) = 0 := by
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      kerrSigma kerrDelta ξ_cyl
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrRPlus unitKerrSpin unitKerrOmH
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne, hSig_ne]; ring
  have hV12 : slicePair4 g_K Φ₀ sp V₁ V₂ = 0 := by
    rw [← hV1_im, ← hV2_im, hbilin]
    have h1 := hV1_e2; have h2 := hV1_e3
    unfold bilinForm4 at h1 h2 ⊢
    simp only [u2_cyl, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (Real.cos (p 3) / cylDrho c (q 2)) * h1 +
      (-Real.sin (p 3) / cylRho c (q 2)) * h2
  have hV13 : slicePair4 g_K Φ₀ sp V₁ V₃ = 0 := by
    rw [← hV1_im, ← hV3_im, hbilin]
    have h1 := hV1_e2; have h2 := hV1_e3
    unfold bilinForm4 at h1 h2 ⊢
    simp only [u3_cyl, Fin.sum_univ_four, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h1 h2 ⊢
    linear_combination (Real.sin (p 3) / cylDrho c (q 2)) * h1 +
      (Real.cos (p 3) / cylRho c (q 2)) * h2
  have hcg_sp := unitKerrSlice_collarG_eq b (le_of_lt hb) c sp
  dsimp only at hcg_sp
  obtain ⟨h22_eq, h23_eq, h33_eq⟩ := hcg_sp
  have hdet0_ne : slicePair4 g_K Φ₀ sp V₂ V₂ * slicePair4 g_K Φ₀ sp V₃ V₃ -
      (slicePair4 g_K Φ₀ sp V₂ V₃) ^ 2 ≠ 0 := by
    dsimp only [collarG22, collarG23, collarG33, V₂, V₃] at h22_eq h23_eq h33_eq ⊢
    rw [hsp_proj] at h22_eq h23_eq h33_eq
    rw [h22_eq, h23_eq, h33_eq, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have her_im : fderiv ℝ (cylToStereo4 c) q (basisVec4 1) = basisVec4 1 := by
    ext α
    rw [hfderiv_vec (basisVec4 1) α, hjac_q]
    fin_cases α <;> simp [basisVec4_apply, Fin.sum_univ_four]
  have hcr_val : slicePair4 g_K Φ₀ sp (basisVec4 1) V₁ =
      (1 + b ^ 2 * (p 2) ^ 2) / (1 + b ^ 2) := by
    rw [← her_im, ← hV1_im, hbilin]
    unfold bilinForm4 kerrIngoingCylMetric4 cylSym2OfPolarData4 kerrIngoingPolarData4
      ξ_cyl
    dsimp only
    rw [hq1, hq2]
    unfold unitKerrSpin unitKerrOmH
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      basisVec4_apply, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    field_simp [hb2_ne]; ring
  have hcr_ne : slicePair4 g_K Φ₀ sp (basisVec4 1) V₁ ≠ 0 := by
    rw [hcr_val]; exact div_ne_zero hSig_ne hb2_ne
  have hΩ_ne : collarOmega0 1 κ (projH4 sp) ≠ 0 := ne_of_gt (collarOmega0_pos 1 κ (projH4 sp))
  set Φ₁ := nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) sp
  obtain ⟨hΦ₁_self, hΦ₁_V1, hΦ₁_V2, hΦ₁_V3⟩ :=
    nullSlicePhi1_pairings hsym hΩ_ne hV11 hV12 hV13 hdet0_ne hcr_ne
  rw [hsp_proj] at hΦ₁_V1
  set D := W - Φ₁
  let θ := kerrHorizonAngularVelocity 1 (unitKerrSpin b) * (sp 1 - 1)
  let α₂ := (D 2 - D 0 * V₁ 2) * Real.cos θ + (D 3 - D 0 * V₁ 3) * Real.sin θ
  let α₃ := -(D 2 - D 0 * V₁ 2) * Real.sin θ + (D 3 - D 0 * V₁ 3) * Real.cos θ
  have hD_decomp : D = (D 1) • basisVec4 1 + (D 0) • V₁ + α₂ • V₂ + α₃ • V₃ := by
    have hcs := Real.cos_sq_add_sin_sq θ
    have hV1_0 : V₁ 0 = 1 := by rw [hV1_eq]; rfl
    have hV1_1 : V₁ 1 = 0 := by rw [hV1_eq]; rfl
    ext i
    fin_cases i
    · simp [V₂, V₃, hV2_eq, hV3_eq, hV1_0, basisVec4_apply]
    · simp [V₂, V₃, hV2_eq, hV3_eq, hV1_1, basisVec4_apply]
    · simp only [V₂, V₃, hV2_eq, hV3_eq, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add,
        mkVec4_two]
      dsimp only [α₂, α₃, θ] at hcs ⊢; linear_combination -(D 2 - D 0 * V₁ 2) * hcs
    · simp only [V₂, V₃, hV2_eq, hV3_eq, Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_add,
        mkVec4_three]
      dsimp only [α₂, α₃, θ] at hcs ⊢; linear_combination -(D 3 - D 0 * V₁ 3) * hcs
  have hD_V1 : slicePair4 g_K Φ₀ sp D V₁ = 0 := by
    dsimp [D]; rw [slicePair4_sub_left, hW_V1, hΦ₁_V1, sub_self]
  have hD_V2 : slicePair4 g_K Φ₀ sp D V₂ = 0 := by
    dsimp [D]; rw [slicePair4_sub_left, hW_V2, hΦ₁_V2, sub_self]
  have hD_V3 : slicePair4 g_K Φ₀ sp D V₃ = 0 := by
    dsimp [D]; rw [slicePair4_sub_left, hW_V3, hΦ₁_V3, sub_self]
  have hV21 : slicePair4 g_K Φ₀ sp V₂ V₁ = 0 := (slicePair4_symm hsym V₂ V₁).trans hV12
  have hV31 : slicePair4 g_K Φ₀ sp V₃ V₁ = 0 := (slicePair4_symm hsym V₃ V₁).trans hV13
  have hD1_zero : D 1 = 0 := by
    have hexp := hD_V1
    conv_lhs at hexp => rw [hD_decomp]
    rw [slicePair4_add_left, slicePair4_add_left, slicePair4_add_left,
      slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left, slicePair4_smul_left,
      hV11, hV21, hV31, mul_zero, mul_zero, mul_zero, add_zero, add_zero, add_zero] at hexp
    exact (mul_eq_zero.mp hexp).resolve_right hcr_ne
  have hα_zero : α₂ = 0 ∧ α₃ = 0 := by
    have e2 := hD_V2; have e3 := hD_V3
    conv_lhs at e2 => rw [hD_decomp]
    conv_lhs at e3 => rw [hD_decomp]
    rw [hD1_zero, zero_smul, zero_add] at e2 e3
    rw [slicePair4_add_left, slicePair4_add_left, slicePair4_smul_left, slicePair4_smul_left,
      slicePair4_smul_left, hV12, mul_zero, zero_add] at e2
    rw [slicePair4_add_left, slicePair4_add_left, slicePair4_smul_left, slicePair4_smul_left,
      slicePair4_smul_left, hV13, mul_zero, zero_add] at e3
    have hg32 : slicePair4 g_K Φ₀ sp V₃ V₂ = slicePair4 g_K Φ₀ sp V₂ V₃ :=
      slicePair4_symm hsym V₃ V₂
    rw [hg32] at e2
    set a22 := slicePair4 g_K Φ₀ sp V₂ V₂
    set a23 := slicePair4 g_K Φ₀ sp V₂ V₃
    set a33 := slicePair4 g_K Φ₀ sp V₃ V₃
    have h1 : (a22 * a33 - a23 ^ 2) * α₂ = 0 := by linear_combination a33 * e2 - a23 * e3
    have h2 : (a22 * a33 - a23 ^ 2) * α₃ = 0 := by linear_combination a22 * e3 - a23 * e2
    exact ⟨(mul_eq_zero.mp h1).resolve_left hdet0_ne, (mul_eq_zero.mp h2).resolve_left hdet0_ne⟩
  have hD_col : D = (D 0) • V₁ := by
    conv_lhs => rw [hD_decomp]
    rw [hD1_zero, hα_zero.1, hα_zero.2]; simp
  have hW_decomp : W = Φ₁ + (D 0) • V₁ := by
    have hadd : Φ₁ + D = W := add_sub_cancel Φ₁ W
    rw [← hadd, ← hD_col]
  have hD0_zero : D 0 = 0 := by
    have hV1_Φ1 : slicePair4 g_K Φ₀ sp V₁ Φ₁ = -2 * (collarOmega0 1 κ sp) ^ 2 :=
      (slicePair4_symm hsym V₁ Φ₁).trans hΦ₁_V1
    have h0 := hW_self
    rw [hW_decomp, slicePair4_add_left, slicePair4_add_right hsym, slicePair4_add_right hsym,
      slicePair4_smul_left, slicePair4_smul_right hsym, slicePair4_smul_left,
      slicePair4_smul_right hsym, hV1_Φ1, hΦ₁_self, hΦ₁_V1, hV11] at h0
    have hΩ_sp_ne : collarOmega0 1 κ sp ≠ 0 := ne_of_gt (collarOmega0_pos 1 κ sp)
    have hΩ2_ne : (collarOmega0 1 κ sp) ^ 2 ≠ 0 := pow_ne_zero 2 hΩ_sp_ne
    have hlin : (-4 * (collarOmega0 1 κ sp) ^ 2) * (D 0) = 0 := by linarith
    exact (mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by norm_num) hΩ2_ne)
  have hD_zero : D = 0 := by rw [hD_col, hD0_zero, zero_smul]
  exact sub_eq_zero.mp hD_zero

/-- Explicit `z`-derivative of `cylPhi1_1D b z` on `{|z| < 1}`. -/
private def cylPhi1DerivZ_1D (b z : ℝ) : Vec4 :=
  mkVec4
    (2 * b ^ 2 * (1 + b ^ 2) * z / (1 + b ^ 2 * z ^ 2) ^ 2)
    (4 * b ^ 2 * (1 + b ^ 2) * z / (1 + b ^ 2 * z ^ 2) ^ 2)
    0
    (b ^ 3 * (b ^ 2 + 1) * z / (1 + b ^ 2 * z ^ 2) ^ 2)

private lemma hasDerivAt_cylPhi1_1D (b z : ℝ) :
    ∀ μ : Fin 4, HasDerivAt (fun y => cylPhi1_1D b y μ) (cylPhi1DerivZ_1D b z μ) z := by
  have hden : 1 + b ^ 2 * z ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b * z)]
  have hden2 : 2 * (1 + b ^ 2 * z ^ 2) ≠ 0 := mul_ne_zero two_ne_zero hden
  have hd_id : HasDerivAt (fun y : ℝ => y) 1 z := hasDerivAt_id z
  have hd_sq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * z) z := by
    have h := (hd_id.fun_mul hd_id).congr_deriv (by ring : 1 * z + z * 1 = 2 * z)
    simpa only [sq] using h
  have hd_den : HasDerivAt (fun y : ℝ => 1 + b ^ 2 * y ^ 2) (2 * b ^ 2 * z) z :=
    ((hd_sq.const_mul (b ^ 2)).const_add 1).congr_deriv (by ring)
  intro μ
  fin_cases μ
  · dsimp [cylPhi1_1D, cylPhi1DerivZ_1D]
    have hd_num : HasDerivAt (fun y : ℝ => -b ^ 2 * (1 - y ^ 2)) (2 * b ^ 2 * z) z :=
      (((hasDerivAt_const z (1 : ℝ)).fun_sub hd_sq).const_mul (-b ^ 2)).congr_deriv (by ring)
    refine (hd_num.fun_div hd_den hden).congr_deriv ?_
    field_simp [hden]; ring
  · dsimp [cylPhi1_1D, cylPhi1DerivZ_1D]
    refine ((hasDerivAt_const z (-2 * (1 + b ^ 2))).fun_div hd_den hden).congr_deriv ?_
    field_simp [hden]; ring
  · dsimp [cylPhi1_1D, cylPhi1DerivZ_1D]
    exact hasDerivAt_const z 0
  · dsimp [cylPhi1_1D, cylPhi1DerivZ_1D]
    have hd_num : HasDerivAt (fun y : ℝ => -b * (b ^ 2 * y ^ 2 + b ^ 2 + 2))
        (-2 * b ^ 3 * z) z :=
      ((((hd_sq.const_mul (b ^ 2)).add_const (b ^ 2)).add_const 2).const_mul (-b)).congr_deriv
        (by ring)
    refine (hd_num.fun_div (hd_den.const_mul 2) hden2).congr_deriv ?_
    field_simp [hden]; ring

private lemma hasDerivAt_ray4 {f : Vec4 → ℝ} {w : Vec4}
    (hf : DifferentiableAt ℝ f w) (i : Fin 4) :
    HasDerivAt (fun s : ℝ => f (w + s • basisVec4 i)) (pderiv4 i f w) 0 := by
  have hline : HasDerivAt (fun s : ℝ => w + s • basisVec4 i) (basisVec4 i) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (basisVec4 i)).const_add w
    rw [one_smul] at h1
    exact h1
  have h0 : w + (0 : ℝ) • basisVec4 i = w := by simp
  have hf' : HasFDerivAt f (fderiv ℝ f w) (w + (0 : ℝ) • basisVec4 i) := by
    rw [h0]; exact hf.hasFDerivAt
  unfold pderiv4
  exact hf'.comp_hasDerivAt (0 : ℝ) hline

private lemma cylPhiDeg1_apply (b : ℝ) (x : Vec4) (μ : Fin 4) :
    cylPhiDeg1 b x μ =
      (x 1 * (mkVec4 1 0 0 (unitKerrOmH b)) μ +
        (unitKerrRPlus b * (basisVec4 1) μ + x 2 * (basisVec4 2) μ +
          (x 3 - unitKerrOmH b) * (basisVec4 3) μ)) +
      x 0 * (kerrExpWeight b 1 x * cylPhi1_1D b (x 2) μ) := by
  fin_cases μ <;>
    (simp [cylPhiDeg1, cylPhi0, cylPhi1, projH4_one, projH4_two, projH4_three,
      kerrExpWeight_projH4, basisVec4_apply]; try ring)

private lemma differentiableAt_cylPhiDeg1_coord (b : ℝ) (w : Vec4) (μ : Fin 4) :
    DifferentiableAt ℝ (fun x => cylPhiDeg1 b x μ) w := by
  have hc0 := (coordCLM4 0).differentiableAt (x := w)
  have hc1 := (coordCLM4 1).differentiableAt (x := w)
  have hc2 := (coordCLM4 2).differentiableAt (x := w)
  have hc3 := (coordCLM4 3).differentiableAt (x := w)
  have hE : DifferentiableAt ℝ (kerrExpWeight b 1) w :=
    (contDiff_kerrExpWeight b 1).differentiable (by simp [smoothOrder]) w
  have hp1 : DifferentiableAt ℝ (fun x : Vec4 => cylPhi1_1D b (x 2) μ) w :=
    DifferentiableAt.comp (g := fun y => cylPhi1_1D b y μ) w
      (hasDerivAt_cylPhi1_1D b (w 2) μ).differentiableAt hc2
  have hfn : (fun x => cylPhiDeg1 b x μ) = fun x =>
      (x 1 * (mkVec4 1 0 0 (unitKerrOmH b)) μ +
        (unitKerrRPlus b * (basisVec4 1) μ + x 2 * (basisVec4 2) μ +
          (x 3 - unitKerrOmH b) * (basisVec4 3) μ)) +
      x 0 * (kerrExpWeight b 1 x * cylPhi1_1D b (x 2) μ) := by
    ext x; exact cylPhiDeg1_apply b x μ
  rw [hfn]
  exact ((hc1.mul_const _).add (((differentiableAt_const _).add (hc2.mul_const _)).add
    ((hc3.sub_const _).mul_const _))).add (hc0.fun_mul (hE.fun_mul hp1))

/-- Tangential columns (`j ∈ {1, 2, 3}`) of `jacobianMat4 (cylPhiDeg1 b) w`. -/
private lemma pderiv4_tangential_cylPhiDeg1 (b : ℝ) (w : Vec4) (μ : Fin 4) :
    pderiv4 1 (fun x => cylPhiDeg1 b x μ) w =
      (mkVec4 1 0 0 (unitKerrOmH b)) μ +
        (w 0) * unitKerrKappa b * kerrExpWeight b 1 w * cylPhi1_1D b (w 2) μ ∧
    pderiv4 2 (fun x => cylPhiDeg1 b x μ) w =
      (basisVec4 2) μ +
        (w 0) * kerrExpWeight b 1 w * cylPhi1DerivZ_1D b (w 2) μ ∧
    pderiv4 3 (fun x => cylPhiDeg1 b x μ) w = (basisVec4 3) μ := by
  have hd_diff := differentiableAt_cylPhiDeg1_coord b w μ
  set c_base : ℝ := w 1 * (mkVec4 1 0 0 (unitKerrOmH b)) μ +
    (unitKerrRPlus b * (basisVec4 1) μ + w 2 * (basisVec4 2) μ +
      (w 3 - unitKerrOmH b) * (basisVec4 3) μ)
  refine ⟨?_, ?_, ?_⟩
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hE_line : HasDerivAt (fun s : ℝ => kerrExpWeight b 1 (w + s • basisVec4 1))
        (unitKerrKappa b * kerrExpWeight b 1 w) 0 := by
      have h1 := hasDerivAt_ray4
        ((contDiff_kerrExpWeight b 1).differentiable (by simp [smoothOrder]) w) 1
      rw [pderiv4_one_kerrExpWeight, one_mul] at h1
      exact h1
    have hfn : (fun s : ℝ => cylPhiDeg1 b (w + s • basisVec4 1) μ) =
        fun s : ℝ => (c_base + s * (mkVec4 1 0 0 (unitKerrOmH b)) μ) +
          (w 0 * cylPhi1_1D b (w 2) μ) * kerrExpWeight b 1 (w + s • basisVec4 1) := by
      ext s
      rw [cylPhiDeg1_apply]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const ((mkVec4 1 0 0 (unitKerrOmH b)) μ)).const_add
      c_base).add
      (hE_line.const_mul (w 0 * cylPhi1_1D b (w 2) μ))).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hz_line : HasDerivAt (fun s : ℝ => cylPhi1_1D b (w 2 + s) μ)
        (cylPhi1DerivZ_1D b (w 2) μ) 0 := by
      have h1 : HasDerivAt (fun y => cylPhi1_1D b y μ) (cylPhi1DerivZ_1D b (w 2) μ) (w 2 + 0) := by
        rw [add_zero]; exact hasDerivAt_cylPhi1_1D b (w 2) μ
      exact (h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (w 2))).congr_deriv (by ring)
    have hfn : (fun s : ℝ => cylPhiDeg1 b (w + s • basisVec4 2) μ) =
        fun s : ℝ => (c_base + s * (basisVec4 2) μ) +
          (w 0 * kerrExpWeight b 1 w) * cylPhi1_1D b (w 2 + s) μ := by
      ext s
      have hE : kerrExpWeight b 1 (w + s • basisVec4 2) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg1_apply, hE]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact ((((hasDerivAt_id (0 : ℝ)).mul_const ((basisVec4 2) μ)).const_add
      c_base).add
      (hz_line.const_mul (w 0 * kerrExpWeight b 1 w))).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hfn : (fun s : ℝ => cylPhiDeg1 b (w + s • basisVec4 3) μ) =
        fun s : ℝ => (cylPhiDeg1 b w μ) + s * (basisVec4 3) μ := by
      ext s
      have hE : kerrExpWeight b 1 (w + s • basisVec4 3) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg1_apply, cylPhiDeg1_apply, hE]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const ((basisVec4 3) μ)).const_add
      (cylPhiDeg1 b w μ)).congr_deriv (by ring)

/-- Stages 1 and 2 agreement (`b12, b13, k22, k23, k33`) between `cylUnitKerrVacJet b` and
`cylPullbackJetData4 c (unitKerrVacJet b hb c)` across `cylSlab4 c`. -/
private lemma cylPullback_unitKerrVacJet_stage12_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {x : Vec4} (hx : x ∈ cylSlab4 c) :
    let J_C := cylUnitKerrVacJet b
    let J_P := cylPullbackJetData4 c (unitKerrVacJet b hb c)
    J_C.b12 x = J_P.b12 x ∧ J_C.b13 x = J_P.b13 x ∧
    J_C.k22 x = J_P.k22 x ∧ J_C.k23 x = J_P.k23 x ∧ J_C.k33 x = J_P.k33 x := by
  intro J_C J_P
  let p := projH4 x
  have hp_slab : p ∈ cylSlab4 c := projH4_mem_cylSlab4 c hx
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp_slab
  have hx_band : |x 2| < 1 := cylSlab4_sub_band c hx
  have hp0 : p 0 = 0 := projH4_zero x
  have hproj_shift0 : ∀ y : Vec4, ∀ s : ℝ, projH4 (y + s • basisVec4 0) = projH4 y := by
    intro y s; ext i; fin_cases i <;>
      simp [projH4_zero, projH4_one, projH4_two, projH4_three, basisVec4_apply]
  let g_K := kerrIngoingPolarMetric4 c 1 (unitKerrSpin b)
  let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
  let Φ₀ := horizonSlicePhi0 1 (unitKerrSpin b) 1
  let κ := kerrSurfaceGravity 1 (unitKerrSpin b)
  let hS := unitKerrSliceData b hb c
  let h1_S := pullbackSym2_4 (collarPhiDeg1 1 κ g_K Φ₀) g_K
  let Ψ₁ : Vec4 → Vec4 := fun w => collarPhiDeg1 1 κ g_K Φ₀ (cylToStereo4 c w)
  let Ψ₂ : Vec4 → Vec4 := fun w => cylToStereo4 c (cylPhiDeg1 b w)
  -- Open neighborhood `U_w` of `p` on which `Ψ₁, Ψ₂` are `C^3` and map into the positive-radius Kerr domain:
  let U_w : Set Vec4 :=
    {w ∈ cylSlab4 c | 0 < (cylPhiDeg1 b w) 1 ∧ Ψ₁ w ∈ kerrPositiveRadiusDomain4}
  have hΨ₁_cd : ContDiffOn ℝ 3 Ψ₁ (cylSlab4 c) :=
    (contDiffOn_collarBase2 hS 3).1.comp
      ((contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).mono (cylSlab4_sub_band c))
      (fun _ hw => mapsTo_cylToStereo4_cylH4_02 c hw)
  have hΨ₂_cd : ContDiffOn ℝ 3 Ψ₂ (cylSlab4 c) :=
    (contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).comp
      ((contDiffOn_cylPhiDeg1 (n := (3 : WithTop ℕ∞)) b).mono (cylSlab4_sub_band c))
      (fun w hw => by
        change |(cylPhiDeg1 b w) 2| < 1
        have hw_b : |w 2| < 1 := cylSlab4_sub_band c hw
        simpa [cylPhiDeg1, cylPhi0, cylPhi1, cylPhi1_1D, projH4_two] using hw_b)
  have hUw_open : IsOpen U_w := by
    have h1 : IsOpen {w ∈ cylSlab4 c | 0 < (cylPhiDeg1 b w) 1} := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwS, hwpos⟩
      have hcont : ContinuousOn (fun u : Vec4 => (cylPhiDeg1 b u) 1) (cylSlab4 c) :=
        (((coordCLM4 1).contDiff.comp_contDiffOn
          ((contDiffOn_cylPhiDeg1 (n := (1 : WithTop ℕ∞)) b).mono (cylSlab4_sub_band c))).continuousOn)
      exact Filter.inter_mem ((isOpen_cylSlab4 c).mem_nhds hwS)
        ((hcont.continuousAt ((isOpen_cylSlab4 c).mem_nhds hwS)).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hwpos))
    have h2 : IsOpen {w ∈ cylSlab4 c | Ψ₁ w ∈ kerrPositiveRadiusDomain4} :=
      isOpen_inter_preimage_of_continuousOn (isOpen_cylSlab4 c) hS.isOpen_UK hΨ₁_cd.continuousOn
    have hUw_eq : U_w = {w ∈ cylSlab4 c | 0 < (cylPhiDeg1 b w) 1} ∩
        {w ∈ cylSlab4 c | Ψ₁ w ∈ kerrPositiveRadiusDomain4} := by
      ext w; simp only [U_w, mem_inter_iff, Set.mem_ofPred]; tauto
    rw [hUw_eq]; exact h1.inter h2
  have hrP_pos : 0 < unitKerrRPlus b := by unfold unitKerrRPlus; positivity
  have hp_Uw : p ∈ U_w := by
    refine ⟨hp_slab, ?_, ?_⟩
    · dsimp only [cylPhiDeg1, cylPhi0]; rw [hp0, zero_smul, add_zero]; simp only [mkVec4_one]; exact hrP_pos
    · have hsp_02 : cylToStereo4 c p ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hp_slab
      have hsp0 : (cylToStereo4 c p) 0 = 0 := by simp [cylToStereo4, hp0]
      dsimp [Ψ₁]
      rw [show collarPhiDeg1 1 κ g_K Φ₀ (cylToStereo4 c p) = Φ₀ (cylToStereo4 c p) by
        simp [collarPhiDeg1, hsp0, projH4_eq_self hsp0]]
      exact hS.Φ₀_maps hsp_02
  -- Show `Ψ₁ = Ψ₂` and `pderiv4 0 Ψ₁ = pderiv4 0 Ψ₂` along `{w ∈ U_w | w 0 = 0}`:
  have hΨ_on_H : ∀ (α : Fin 4), ∀ w ∈ U_w, w 0 = 0 → Ψ₁ w α = Ψ₂ w α := by
    intro α w _ hw0
    have hsw0 : (cylToStereo4 c w) 0 = 0 := by simp [cylToStereo4, hw0]
    have hpw : projH4 w = w := projH4_eq_self hw0
    have hspw : projH4 (cylToStereo4 c w) = cylToStereo4 c w := projH4_eq_self hsw0
    dsimp [Ψ₁, Ψ₂, collarPhiDeg1, cylPhiDeg1]
    rw [hsw0, hw0, hpw, hspw]
    simp only [zero_smul, zero_mul, add_zero]
    rw [cylToStereo4_cylPhi0 b (le_of_lt hb) c w]
  have hp0_Ψ_on_H : ∀ (α : Fin 4), ∀ w ∈ U_w, w 0 = 0 →
      pderiv4 0 (fun z => Ψ₁ z α) w = pderiv4 0 (fun z => Ψ₂ z α) w := by
    intro α w hw hw0
    have hw_band : |w 2| < 1 := cylSlab4_sub_band c hw.1
    have hpw : projH4 w = w := projH4_eq_self hw0
    have hd1 : DifferentiableAt ℝ (fun z => Ψ₁ z α) w :=
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨ₁_cd).contDiffAt
        ((isOpen_cylSlab4 c).mem_nhds hw.1)).differentiableAt (by norm_num)
    have hd2 : DifferentiableAt ℝ (fun z => Ψ₂ z α) w :=
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨ₂_cd).contDiffAt
        ((isOpen_cylSlab4 c).mem_nhds hw.1)).differentiableAt (by norm_num)
    have hl1 : pderiv4 0 (fun z => Ψ₁ z α) w =
        nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c w) α := by
      refine pderiv4_eq_of_hasDerivAt hd1 ?_
      have hfn : (fun s : ℝ => Ψ₁ (w + s • basisVec4 0) α) =
          fun s : ℝ => Φ₀ (cylToStereo4 c w) α +
            s * nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c w) α := by
        ext s
        have hpr : projH4 (cylToStereo4 c (w + s • basisVec4 0)) = cylToStereo4 c w := by
          rw [projH4_cylToStereo4, hproj_shift0, hpw]
        dsimp only [Ψ₁, collarPhiDeg1]
        rw [hpr, cylToStereo4_shift_basis0]
        simp [cylToStereo4, hw0, basisVec4_apply]
      rw [hfn]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add _).congr_deriv (by ring)
    have hl2 : pderiv4 0 (fun z => Ψ₂ z α) w =
        (fderiv ℝ (cylToStereo4 c) (cylPhi0 b w) (cylPhi1 b w)) α := by
      refine pderiv4_eq_of_hasDerivAt hd2 ?_
      have hq_b : |(cylPhi0 b w) 2| < 1 := by simpa [cylPhi0] using hw_band
      have hd_c : DifferentiableAt ℝ (cylToStereo4 c) (cylPhi0 b w) :=
        ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
          (isOpen_cylBand4.mem_nhds hq_b)).differentiableAt one_ne_zero
      have hray : HasDerivAt (fun s : ℝ => cylPhi0 b w + s • cylPhi1 b w) (cylPhi1 b w) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (cylPhi1 b w)).const_add (cylPhi0 b w)
        rw [one_smul] at h0
        exact h0
      have h0_pt : cylPhi0 b w + (0 : ℝ) • cylPhi1 b w = cylPhi0 b w := by simp
      have hdc' : HasFDerivAt (fun z => (cylToStereo4 c z) α)
          ((coordCLM4 α).comp (fderiv ℝ (cylToStereo4 c) (cylPhi0 b w)))
          (cylPhi0 b w + (0 : ℝ) • cylPhi1 b w) := by
        rw [h0_pt]
        exact (coordCLM4 α).hasFDerivAt.comp (cylPhi0 b w) hd_c.hasFDerivAt
      have hcomp := hdc'.comp_hasDerivAt (0 : ℝ) hray
      have hfn : (fun s : ℝ => Ψ₂ (w + s • basisVec4 0) α) =
          fun s : ℝ => cylToStereo4 c (cylPhi0 b w + s • cylPhi1 b w) α := by
        ext s
        have hpr : projH4 (w + s • basisVec4 0) = w := by rw [hproj_shift0, hpw]
        simp [Ψ₂, cylPhiDeg1, hpr, hw0, basisVec4_apply]
      rw [hfn]
      exact hcomp
    rw [hl1, hl2, fderiv_cylToStereo4_cylPhi1_eq_nullSlicePhi1 b hb c hw_band hw0]
  -- Deduce `pderiv4 0 (pullbackSym2_4 Ψ₁ g_K · a d) p = pderiv4 0 (pullbackSym2_4 Ψ₂ g_K · a d) p`
  -- for all tangential indices `a ≠ 0`, `d ≠ 0`:
  have hpb_tang_eq : ∀ {a d : Fin 4}, a ≠ 0 → d ≠ 0 →
      pderiv4 0 (fun w => pullbackSym2_4 Ψ₁ g_K w a d) p =
        pderiv4 0 (fun w => pullbackSym2_4 Ψ₂ g_K w a d) p := by
    intro a d ha hd
    have hΨ₁_2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun w => Ψ₁ w α) U_w := fun α =>
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨ₁_cd).of_le (by norm_num)).mono fun _ hw => hw.1
    have hΨ₂_2 : ∀ α : Fin 4, ContDiffOn ℝ 2 (fun w => Ψ₂ w α) U_w := fun α =>
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨ₂_cd).of_le (by norm_num)).mono fun _ hw => hw.1
    have hΨ₂_pos : ∀ w ∈ U_w, Ψ₂ w ∈ kerrPositiveRadiusDomain4 := fun w hw => by
      change 0 < (cylToStereo4 c (cylPhiDeg1 b w)) 1
      simpa [cylToStereo4] using hw.2.1
    have hg1_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun w => g_K (Ψ₁ w) μ ν) U_w := fun μ ν =>
      (hS.gK_cd 2 μ ν).comp ((hΨ₁_cd.of_le (by norm_num)).mono fun _ hw => hw.1)
        fun _ hw => hw.2.2
    have hg2_cd : ∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun w => g_K (Ψ₂ w) μ ν) U_w := fun μ ν =>
      (hS.gK_cd 2 μ ν).comp ((hΨ₂_cd.of_le (by norm_num)).mono fun _ hw => hw.1) hΨ₂_pos
    have hpj_eq : ∀ (j : Fin 4), j ≠ 0 → ∀ α : Fin 4,
        pderiv4 j (fun w => Ψ₁ w α) p = pderiv4 j (fun w => Ψ₂ w α) p ∧
        pderiv4 0 (pderiv4 j (fun w => Ψ₁ w α)) p =
          pderiv4 0 (pderiv4 j (fun w => Ψ₂ w α)) p := by
      intro j hj α
      have e1 : pderiv4 j (fun w => Ψ₁ w α) p = pderiv4 j (fun w => Ψ₂ w α) p :=
        pderiv4_eq_on_H_of_eq_on_H hUw_open (hΨ_on_H α) hp_Uw hp0
          (((hΨ₁_2 α).contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt (by norm_num))
          (((hΨ₂_2 α).contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt (by norm_num)) hj
      have e2 : pderiv4 0 (pderiv4 j (fun w => Ψ₁ w α)) p =
          pderiv4 0 (pderiv4 j (fun w => Ψ₂ w α)) p := by
        rw [pderiv4_comm 0 j ((hΨ₁_2 α).contDiffAt (hUw_open.mem_nhds hp_Uw)),
            pderiv4_comm 0 j ((hΨ₂_2 α).contDiffAt (hUw_open.mem_nhds hp_Uw))]
        exact pderiv4_eq_on_H_of_eq_on_H hUw_open (hp0_Ψ_on_H α) hp_Uw hp0
          (((contDiffOn_pderiv4_of_open 1 0 hUw_open (hΨ₁_2 α)).contDiffAt
            (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero)
          (((contDiffOn_pderiv4_of_open 1 0 hUw_open (hΨ₂_2 α)).contDiffAt
            (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero) hj
      exact ⟨e1, e2⟩
    have hg_p_eq : ∀ μ ν : Fin 4,
        g_K (Ψ₁ p) μ ν = g_K (Ψ₂ p) μ ν ∧
        pderiv4 0 (fun w => g_K (Ψ₁ w) μ ν) p = pderiv4 0 (fun w => g_K (Ψ₂ w) μ ν) p := by
      intro μ ν
      have hΨp : Ψ₁ p = Ψ₂ p := by ext α; exact hΨ_on_H α p hp_Uw hp0
      refine ⟨by rw [hΨp], ?_⟩
      have hd_g : DifferentiableAt ℝ (fun y => g_K y μ ν) (Ψ₂ p) :=
        ((hS.gK_cd 2 μ ν).contDiffAt (hS.isOpen_UK.mem_nhds (hΨ₂_pos p hp_Uw))).differentiableAt
          (by norm_num)
      have hd_g1 : DifferentiableAt ℝ (fun y => g_K y μ ν) (Ψ₁ p) := by rwa [hΨp]
      have hd_Ψ₁ : DifferentiableAt ℝ Ψ₁ p :=
        (hΨ₁_cd.contDiffAt ((isOpen_cylSlab4 c).mem_nhds hp_slab)).differentiableAt (by norm_num)
      have hd_Ψ₂ : DifferentiableAt ℝ Ψ₂ p :=
        (hΨ₂_cd.contDiffAt ((isOpen_cylSlab4 c).mem_nhds hp_slab)).differentiableAt (by norm_num)
      rw [pderiv4_comp_vec4 (f := fun y => g_K y μ ν) hd_g1 hd_Ψ₁ 0,
        pderiv4_comp_vec4 (f := fun y => g_K y μ ν) hd_g hd_Ψ₂ 0]
      unfold jacobianMat4
      simp only [hΨp, hp0_Ψ_on_H _ p hp_Uw hp0]
    have hterm_diff : ∀ (Ψ : Vec4 → Vec4),
        (∀ α : Fin 4, ContDiffOn ℝ 2 (fun w => Ψ w α) U_w) →
        (∀ μ ν : Fin 4, ContDiffOn ℝ 2 (fun w => g_K (Ψ w) μ ν) U_w) →
        pderiv4 0 (fun w => pullbackSym2_4 Ψ g_K w a d) p =
          ∑ μ : Fin 4, ∑ ν : Fin 4,
            (pderiv4 0 (fun w => g_K (Ψ w) μ ν) p *
                pderiv4 a (fun w => Ψ w μ) p * pderiv4 d (fun w => Ψ w ν) p +
              g_K (Ψ p) μ ν *
                (pderiv4 0 (pderiv4 a (fun w => Ψ w μ)) p * pderiv4 d (fun w => Ψ w ν) p +
                 pderiv4 a (fun w => Ψ w μ) p * pderiv4 0 (pderiv4 d (fun w => Ψ w ν)) p)) := by
      intro Ψ hΨc hgc
      have hfn : (fun w => pullbackSym2_4 Ψ g_K w a d) =
          fun w => ∑ μ : Fin 4, ∑ ν : Fin 4,
            g_K (Ψ w) μ ν * pderiv4 a (fun z => Ψ z μ) w * pderiv4 d (fun z => Ψ z ν) w := by
        ext w; exact pullbackSym2_4_apply Ψ g_K w a d
      have hd_g : ∀ μ ν : Fin 4, DifferentiableAt ℝ (fun w => g_K (Ψ w) μ ν) p := fun μ ν =>
        ((hgc μ ν).contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt (by norm_num)
      have hd_ja : ∀ μ : Fin 4, DifferentiableAt ℝ (pderiv4 a (fun z => Ψ z μ)) p := fun μ =>
        ((contDiffOn_pderiv4_of_open 1 a hUw_open (hΨc μ)).contDiffAt
          (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero
      have hd_jd : ∀ ν : Fin 4, DifferentiableAt ℝ (pderiv4 d (fun z => Ψ z ν)) p := fun ν =>
        ((contDiffOn_pderiv4_of_open 1 d hUw_open (hΨc ν)).contDiffAt
          (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero
      rw [hfn, pderiv4_sum Finset.univ
        (f := fun μ w => ∑ ν : Fin 4,
          g_K (Ψ w) μ ν * pderiv4 a (fun z => Ψ z μ) w * pderiv4 d (fun z => Ψ z ν) w)
        (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
          ((hd_g μ ν).fun_mul (hd_ja μ)).fun_mul (hd_jd ν)) 0]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [pderiv4_sum Finset.univ
        (f := fun ν w =>
          g_K (Ψ w) μ ν * pderiv4 a (fun z => Ψ z μ) w * pderiv4 d (fun z => Ψ z ν) w)
        (fun ν _ => ((hd_g μ ν).fun_mul (hd_ja μ)).fun_mul (hd_jd ν)) 0]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [pderiv4_mul
        (f₁ := fun w => g_K (Ψ w) μ ν * pderiv4 a (fun z => Ψ z μ) w)
        (f₂ := pderiv4 d (fun z => Ψ z ν))
        ((hd_g μ ν).fun_mul (hd_ja μ)) (hd_jd ν) 0,
        pderiv4_mul
        (f₁ := fun w => g_K (Ψ w) μ ν)
        (f₂ := pderiv4 a (fun z => Ψ z μ))
        (hd_g μ ν) (hd_ja μ) 0]
      ring
    rw [hterm_diff Ψ₁ hΨ₁_2 hg1_cd, hterm_diff Ψ₂ hΨ₂_2 hg2_cd]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [(hg_p_eq μ ν).1, (hg_p_eq μ ν).2,
      (hpj_eq a ha μ).1, (hpj_eq a ha μ).2,
      (hpj_eq d hd ν).1, (hpj_eq d hd ν).2]
  -- Relate `Ψ₁` to `(cylToStereo4 c)^* h1_S` and `Ψ₂` to `(cylPhiDeg1 b)^* g_cyl`:
  have hΨ₁_pb : ∀ a d : Fin 4,
      pderiv4 0 (fun w => pullbackSym2_4 Ψ₁ g_K w a d) p =
        ∑ α : Fin 4, ∑ β : Fin 4,
          jacobianMat4 (cylToStereo4 c) p α a *
            pderiv4 0 (fun y => h1_S y α β) (cylToStereo4 c p) *
            jacobianMat4 (cylToStereo4 c) p β d := by
    intro a d
    have hev : (fun w => pullbackSym2_4 Ψ₁ g_K w a d) =ᶠ[𝓝 p]
        (fun w => pullbackSym2_4 (cylToStereo4 c) h1_S w a d) := by
      filter_upwards [hUw_open.mem_nhds hp_Uw] with w hw
      have hd_c : DifferentiableAt ℝ (cylToStereo4 c) w :=
        ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
          (isOpen_cylBand4.mem_nhds (cylSlab4_sub_band c hw.1))).differentiableAt one_ne_zero
      have hd_col : DifferentiableAt ℝ (collarPhiDeg1 1 κ g_K Φ₀) (cylToStereo4 c w) :=
        (((contDiffOn_collarBase2 hS 1).1).contDiffAt
          ((isOpen_cylH4 0 2).mem_nhds (mapsTo_cylToStereo4_cylH4_02 c hw.1))).differentiableAt
          one_ne_zero
      exact congr_fun (congr_fun (pullbackSym2_4_comp g_K hd_col hd_c) a) d
    rw [pderiv4_eq_of_eventuallyEq hev 0]
    let Ω_S := {y ∈ cylH4 0 2 | collarPhiDeg1 1 κ g_K Φ₀ y ∈ kerrPositiveRadiusDomain4}
    have hΩS_open : IsOpen Ω_S :=
      isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 0 2) hS.isOpen_UK
        (contDiffOn_collarBase2 hS 1).1.continuousOn
    have hsp_ΩS : cylToStereo4 c p ∈ Ω_S :=
      ⟨mapsTo_cylToStereo4_cylH4_02 c hp_slab, hp_Uw.2.2⟩
    have hh1_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => h1_S y α β) Ω_S := fun α β =>
      contDiffOn_pullbackSym2_4_nat 2 hΩS_open
        ((contDiffOn_collarBase2 hS 3).1.mono fun _ hy => hy.1)
        (fun _ hy => hy.2) (fun μ ν => hS.gK_cd 2 μ ν) α β
    have hJT_indep0 : ∀ z ∈ cylBand4, ∀ t : ℝ, z + t • basisVec4 0 ∈ cylBand4 →
        jacobianMat4 (cylToStereo4 c) (z + t • basisVec4 0) = jacobianMat4 (cylToStereo4 c) z := by
      intro z hz t hzt
      have j1 := jacobianMat4_cylToStereo4 c (show |(z + t • basisVec4 0) 2| < 1 from hzt)
      have j2 := jacobianMat4_cylToStereo4 c (show |z 2| < 1 from hz)
      dsimp only at j1 j2
      rw [j1, j2]
      simp [basisVec4_apply]
    -- Direct line derivative of `pullbackSym2_4 (cylToStereo4 c) h1_S` along `p + s • e_0`:
    have hpb_cd1 : ContDiffOn ℝ 1 (fun w => pullbackSym2_4 (cylToStereo4 c) h1_S w a d) U_w := by
      have hfn : (fun w => pullbackSym2_4 (cylToStereo4 c) h1_S w a d) =
          fun w => ∑ α : Fin 4, ∑ β : Fin 4,
            (jacobianMat4 (cylToStereo4 c) w α a * h1_S (cylToStereo4 c w) α β) *
              jacobianMat4 (cylToStereo4 c) w β d := by
        ext w; rw [pullbackSym2_4_apply]; refine Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => by unfold jacobianMat4; ring
      rw [hfn]
      have hJ_cd : ∀ α k : Fin 4,
          ContDiffOn ℝ 1 (fun w => jacobianMat4 (cylToStereo4 c) w α k) U_w := fun α k =>
        (contDiffOn_pderiv4_of_open 1 k isOpen_cylBand4
          ((coordCLM4 α).contDiff.comp_contDiffOn
            (contDiffOn_cylToStereo4 (n := (2 : WithTop ℕ∞)) c))).mono
          fun _ hw => cylSlab4_sub_band c hw.1
      exact ContDiffOn.sum fun α _ => ContDiffOn.sum fun β _ =>
        ((hJ_cd α a).mul (((hh1_cd2 α β).of_le one_le_two).comp
          (((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).mono
            fun _ hw => cylSlab4_sub_band c hw.1))
          fun _ hw => ⟨mapsTo_cylToStereo4_cylH4_02 c hw.1, hw.2.2⟩)).mul (hJ_cd β d)
    refine pderiv4_eq_of_hasDerivAt
      ((hpb_cd1.contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero) ?_
    have hev_band : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), p + s • basisVec4 0 ∈ cylBand4 := by
      have hcont : Continuous (fun s : ℝ => p + s • basisVec4 0) :=
        continuous_const.add (continuous_id.smul continuous_const)
      exact (hcont.tendsto (0 : ℝ)).eventually
        (by simpa using isOpen_cylBand4.mem_nhds (show p ∈ cylBand4 from hp_band))
    have hline_eq : (fun s : ℝ => pullbackSym2_4 (cylToStereo4 c) h1_S (p + s • basisVec4 0) a d)
        =ᶠ[𝓝 (0 : ℝ)]
        fun s : ℝ => ∑ α : Fin 4, ∑ β : Fin 4,
          (jacobianMat4 (cylToStereo4 c) p α a * jacobianMat4 (cylToStereo4 c) p β d) *
            h1_S (cylToStereo4 c p + s • basisVec4 0) α β := by
      filter_upwards [hev_band] with s hs
      unfold pullbackSym2_4
      rw [hJT_indep0 p hp_band s hs, cylToStereo4_shift_basis0 c p s]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
    refine (HasDerivAt.fun_sum fun α _ => HasDerivAt.fun_sum fun β _ => ?_).congr_of_eventuallyEq
      hline_eq
    have hd_h1 : DifferentiableAt ℝ (fun y => h1_S y α β) (cylToStereo4 c p) :=
      ((hh1_cd2 α β).contDiffAt (hΩS_open.mem_nhds hsp_ΩS)).differentiableAt (by norm_num)
    exact ((hasDerivAt_ray4 hd_h1 0).const_mul
      (jacobianMat4 (cylToStereo4 c) p α a * jacobianMat4 (cylToStereo4 c) p β d)).congr_deriv
      (by ring)
  have hΨ₂_pb : ∀ a d : Fin 4,
      pderiv4 0 (fun w => pullbackSym2_4 Ψ₂ g_K w a d) p =
        pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) p := by
    intro a d
    have hev : (fun w => pullbackSym2_4 Ψ₂ g_K w a d) =ᶠ[𝓝 p]
        (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) := by
      filter_upwards [hUw_open.mem_nhds hp_Uw] with w hw
      have hw_b : |w 2| < 1 := cylSlab4_sub_band c hw.1
      have hΦw_band : |(cylPhiDeg1 b w) 2| < 1 := by
        simpa [cylPhiDeg1, cylPhi0, cylPhi1, cylPhi1_1D, projH4_two] using hw_b
      have hd_Φ : DifferentiableAt ℝ (cylPhiDeg1 b) w :=
        ((contDiffOn_cylPhiDeg1 (n := (1 : WithTop ℕ∞)) b).contDiffAt
          (isOpen_cylBand4.mem_nhds hw_b)).differentiableAt one_ne_zero
      have hd_c : DifferentiableAt ℝ (cylToStereo4 c) (cylPhiDeg1 b w) :=
        ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
          (isOpen_cylBand4.mem_nhds hΦw_band)).differentiableAt one_ne_zero
      have hc1 := congr_fun (congr_fun (pullbackSym2_4_comp g_K hd_c hd_Φ) a) d
      have hc2 : pullbackSym2_4 (cylPhiDeg1 b) (pullbackSym2_4 (cylToStereo4 c) g_K) w a d =
          pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d := by
        have hpb_eq : pullbackSym2_4 (cylToStereo4 c) g_K (cylPhiDeg1 b w) =
            g_cyl (cylPhiDeg1 b w) :=
          pullback_cylToStereo4_eq c (kerrIngoingPolarData4 1 (unitKerrSpin b)) hΦw_band
        rw [pullbackSym2_4_apply, pullbackSym2_4_apply]
        refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [congr_fun (congr_fun hpb_eq α) β]
      exact hc1.trans hc2
    exact pderiv4_eq_of_eventuallyEq hev 0
  -- Evaluate the 5 1D derivatives `pderiv4 0 (pullbackSym2_4 (cylPhiDeg1 b) g_cyl · a d) p`:
  have h1D_eval :
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 1 2) p =
        kerrExpWeight b 1 p * (4 * b ^ 2 * p 2 / (1 + b ^ 2 * (p 2) ^ 2)) ∧
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 1 3) p =
        kerrExpWeight b 1 p *
          (-2 * b * ((p 2) ^ 2 - 1) * ((b ^ 4 - b ^ 2) * (p 2) ^ 2 - b ^ 2 - 3) /
            (1 + b ^ 2 * (p 2) ^ 2) ^ 2) ∧
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 2 2) p =
        kerrExpWeight b 1 p * cylKerrK22_1D b (p 2) ∧
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 2 3) p =
        kerrExpWeight b 1 p * cylKerrK23_1D b (p 2) ∧
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 3 3) p =
        kerrExpWeight b 1 p * cylKerrK33_1D b (p 2) := by
    have hUw_cyl : ∀ w ∈ U_w, cylPhiDeg1 b w ∈ kerrIngoingCylDomain4 := fun w hw => by
      have hw_b : |w 2| < 1 := cylSlab4_sub_band c hw.1
      exact ⟨hw.2.1, by simpa [cylPhiDeg1, cylPhi0, cylPhi1, cylPhi1_1D, projH4_two] using hw_b⟩
    have hpb_diff : ∀ a d : Fin 4,
        DifferentiableAt ℝ (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) p := by
      intro a d
      have hcd : ContDiffOn ℝ 1 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) U_w :=
        contDiffOn_pullbackSym2_4_nat 1 hUw_open
          ((contDiffOn_cylPhiDeg1 (n := (2 : WithTop ℕ∞)) b).mono
            fun _ hw => cylSlab4_sub_band c hw.1)
          hUw_cyl
          (fun μ ν => (contDiffOn_kerrIngoingCylMetric4 1 (unitKerrSpin b) μ ν).of_le
            (WithTop.coe_le_coe.mpr le_top))
          a d
      exact (hcd.contDiffAt (hUw_open.mem_nhds hp_Uw)).differentiableAt one_ne_zero
    set z := p 2
    set E := kerrExpWeight b 1 p
    have hlt := abs_lt.mp hp_band
    have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by dsimp [z]; nlinarith [hlt.1, hlt.2]
    have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
    have hSig_ne : 1 + b ^ 2 * z ^ 2 ≠ 0 := by nlinarith [sq_nonneg (b * z)]
    let r_line : ℝ → ℝ := fun s => unitKerrRPlus b + s * (E * cylPhi1_1D b z 1)
    have hr0 : r_line 0 = unitKerrRPlus b := by simp [r_line]
    have hSig_r0 : (r_line 0) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2 ≠ 0 := by
      rw [hr0]; unfold unitKerrRPlus unitKerrSpin
      have hpos : 0 < (2 / (1 + b ^ 2)) ^ 2 + (2 * b / (1 + b ^ 2)) ^ 2 * z ^ 2 := by positivity
      exact hpos.ne'
    have hdr_line : HasDerivAt r_line (E * cylPhi1_1D b z 1) 0 := by
      dsimp [r_line]
      exact (((hasDerivAt_id (0 : ℝ)).mul_const (E * cylPhi1_1D b z 1)).const_add
        (unitKerrRPlus b)).congr_deriv (by ring)
    have hdr_sq : HasDerivAt (fun s => (r_line s) ^ 2)
        (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1)) 0 := by
      have h := hdr_line.fun_mul hdr_line
      rw [hr0] at h
      simpa only [sq] using h.congr_deriv (by ring)
    have hd_Sig : HasDerivAt (fun s => (r_line s) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2)
        (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1)) 0 :=
      hdr_sq.add_const ((unitKerrSpin b) ^ 2 * z ^ 2)
    have hd_Del : HasDerivAt (fun s => kerrDelta 1 (unitKerrSpin b) (r_line s))
        ((2 * unitKerrRPlus b - 2) * (E * cylPhi1_1D b z 1)) 0 := by
      change HasDerivAt (fun s => (r_line s) ^ 2 - 2 * 1 * r_line s + (unitKerrSpin b) ^ 2) _ 0
      exact ((hdr_sq.fun_sub (hdr_line.const_mul (2 * 1))).add_const
        ((unitKerrSpin b) ^ 2)).congr_deriv (by ring)
    have hDel0 : kerrDelta 1 (unitKerrSpin b) (r_line 0) = 0 := by
      rw [hr0]; unfold kerrDelta unitKerrRPlus unitKerrSpin
      field_simp [hb2_ne]; ring
    -- Ray evaluation helper for `(p + s • basisVec4 0)`:
    have hray_pt : ∀ s : ℝ,
        (cylPhiDeg1 b (p + s • basisVec4 0)) 1 = r_line s ∧
        (cylPhiDeg1 b (p + s • basisVec4 0)) 2 = z := by
      intro s
      have hpr : projH4 (p + s • basisVec4 0) = p := by
        rw [hproj_shift0, projH4_eq_self hp0]
      simp [cylPhiDeg1, hpr, hp0, basisVec4_apply, cylPhi0, cylPhi1, cylPhi1_1D, r_line, E, z,
        mul_assoc]
    have hray_jac : ∀ (s : ℝ) (μ : Fin 4),
        pderiv4 1 (fun w => cylPhiDeg1 b w μ) (p + s • basisVec4 0) =
          (mkVec4 1 0 0 (unitKerrOmH b)) μ + s * (unitKerrKappa b * E * cylPhi1_1D b z μ) ∧
        pderiv4 2 (fun w => cylPhiDeg1 b w μ) (p + s • basisVec4 0) =
          (basisVec4 2) μ + s * (E * cylPhi1DerivZ_1D b z μ) ∧
        pderiv4 3 (fun w => cylPhiDeg1 b w μ) (p + s • basisVec4 0) = (basisVec4 3) μ := by
      intro s μ
      have hEs : kerrExpWeight b 1 (p + s • basisVec4 0) = E := by
        simp [E, kerrExpWeight, basisVec4_apply]
      have hzs : (p + s • basisVec4 0) 2 = z := by simp [z, basisVec4_apply]
      have hus : (p + s • basisVec4 0) 0 = s := by simp [hp0, basisVec4_apply]
      obtain ⟨t1, t2, t3⟩ := pderiv4_tangential_cylPhiDeg1 b (p + s • basisVec4 0) μ
      rw [t1, t2, t3, hEs, hzs, hus]
      exact ⟨by ring, by ring, rfl⟩
    have hp1_2 : cylPhi1_1D b z 2 = 0 := rfl
    have hp1z_2 : cylPhi1DerivZ_1D b z 2 = 0 := rfl
    -- Componentwise `HasDerivAt` of `g_cyl (cylPhiDeg1 b (p + s • e_0))`:
    let Sig_s : ℝ → ℝ := fun s => (r_line s) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2
    have hSig0_ne : Sig_s 0 ≠ 0 := hSig_r0
    have hd_g00' : HasDerivAt (fun s => -(1 - 2 * 1 * r_line s / Sig_s s))
        ((2 * (E * cylPhi1_1D b z 1) * Sig_s 0 -
            2 * r_line 0 * (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) /
          (Sig_s 0) ^ 2) 0 := by
      have h1 := (hdr_line.const_mul (2 * (1 : ℝ))).fun_div hd_Sig hSig0_ne
      refine ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub h1).fun_neg.congr_deriv ?_
      change -(0 - (2 * 1 * (E * cylPhi1_1D b z 1) * Sig_s 0 -
        2 * 1 * r_line 0 * (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) / (Sig_s 0) ^ 2) = _
      ring
    have hd_g03 : HasDerivAt
        (fun s => (1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s))
        ((1 - z ^ 2) *
          ((-2 * unitKerrSpin b * (E * cylPhi1_1D b z 1) * Sig_s 0 -
            (-2 * unitKerrSpin b * r_line 0) * (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) /
            (Sig_s 0) ^ 2)) 0 := by
      have h1 := (hdr_line.const_mul (-2 * 1 * unitKerrSpin b)).fun_div hd_Sig hSig0_ne
      refine (h1.const_mul (1 - z ^ 2)).congr_deriv ?_
      ring
    have hd_g22 : HasDerivAt (fun s => Sig_s s / (1 - z ^ 2))
        (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1) / (1 - z ^ 2)) 0 :=
      hd_Sig.div_const (1 - z ^ 2)
    have hd_g33 : HasDerivAt
        (fun s => (1 - z ^ 2) *
          ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
            (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
            Sig_s s))
        ((1 - z ^ 2) *
          (((2 * ((r_line 0) ^ 2 + (unitKerrSpin b) ^ 2) *
                (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1)) -
              (unitKerrSpin b) ^ 2 * ((2 * unitKerrRPlus b - 2) * (E * cylPhi1_1D b z 1)) *
                (1 - z ^ 2)) * Sig_s 0 -
            (((r_line 0) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
              (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line 0) * (1 - z ^ 2)) *
              (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) /
            (Sig_s 0) ^ 2)) 0 := by
      have hd_ra : HasDerivAt (fun s => (r_line s) ^ 2 + (unitKerrSpin b) ^ 2)
          (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1)) 0 :=
        hdr_sq.add_const ((unitKerrSpin b) ^ 2)
      have hd_ra2 : HasDerivAt (fun s => ((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2)
          (2 * ((r_line 0) ^ 2 + (unitKerrSpin b) ^ 2) *
            (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))) 0 := by
        simpa only [sq] using (hd_ra.fun_mul hd_ra).congr_deriv (by ring)
      have hd_num := hd_ra2.fun_sub
        ((hd_Del.const_mul ((unitKerrSpin b) ^ 2)).mul_const (1 - z ^ 2))
      exact ((hd_num.fun_div hd_Sig hSig0_ne).const_mul (1 - z ^ 2)).congr_deriv (by ring)
    have hid : HasDerivAt (fun s : ℝ => s) 1 0 := hasDerivAt_id (0 : ℝ)
    have hlin : ∀ c0 c1 : ℝ, HasDerivAt (fun s : ℝ => c0 + s * c1) (1 * c1) 0 :=
      fun c0 c1 => (hid.mul_const c1).const_add c0
    have hlin0 : ∀ c1 : ℝ, HasDerivAt (fun s : ℝ => s * c1) (1 * c1) 0 :=
      fun c1 => hid.mul_const c1
    have hlin0_sq : ∀ c1 : ℝ, HasDerivAt (fun s : ℝ => (s * c1) ^ 2) 0 0 := fun c1 => by
      simpa only [sq] using ((hlin0 c1).fun_mul (hlin0 c1)).congr_deriv (by ring)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · -- `(1, 2)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 1 2) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 1 2) =
          fun s : ℝ =>
            (-(1 - 2 * 1 * r_line s / Sig_s s)) *
              (1 + s * (unitKerrKappa b * E * cylPhi1_1D b z 0)) *
              (s * (E * cylPhi1DerivZ_1D b z 0)) +
            (1 + s * (unitKerrKappa b * E * cylPhi1_1D b z 0)) *
              (s * (E * cylPhi1DerivZ_1D b z 1)) +
            (s * (unitKerrKappa b * E * cylPhi1_1D b z 1)) *
              (s * (E * cylPhi1DerivZ_1D b z 0)) +
            ((1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s)) *
              ((1 + s * (unitKerrKappa b * E * cylPhi1_1D b z 0)) *
                (s * (E * cylPhi1DerivZ_1D b z 3)) +
               (unitKerrOmH b + s * (unitKerrKappa b * E * cylPhi1_1D b z 3)) *
                (s * (E * cylPhi1DerivZ_1D b z 0))) +
            ((1 - z ^ 2) * (-unitKerrSpin b)) *
              ((s * (unitKerrKappa b * E * cylPhi1_1D b z 1)) *
                (s * (E * cylPhi1DerivZ_1D b z 3)) +
               (unitKerrOmH b + s * (unitKerrKappa b * E * cylPhi1_1D b z 3)) *
                (s * (E * cylPhi1DerivZ_1D b z 1))) +
            ((1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s)) *
              ((unitKerrOmH b + s * (unitKerrKappa b * E * cylPhi1_1D b z 3)) *
                (s * (E * cylPhi1DerivZ_1D b z 3))) := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).1, (hray_jac s _).2.1,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
          Fin.reduceEq, ↓reduceIte, hp1_2, hp1z_2]
        ring
      rw [hfn]
      refine (((((((hd_g00'.fun_mul (hlin 1 _)).fun_mul (hlin0 _)).fun_add
        ((hlin 1 _).fun_mul (hlin0 _))).fun_add
        ((hlin0 _).fun_mul (hlin0 _))).fun_add
        (hd_g03.fun_mul (((hlin 1 _).fun_mul (hlin0 _)).fun_add
          ((hlin _ _).fun_mul (hlin0 _))))).fun_add
        ((((hlin0 _).fun_mul (hlin0 _)).fun_add
          ((hlin _ _).fun_mul (hlin0 _))).const_mul _)).fun_add
        (hd_g33.fun_mul ((hlin _ _).fun_mul (hlin0 _)))).congr_deriv ?_
      rw [hDel0]
      dsimp only [Sig_s]
      rw [hr0]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      unfold cylPhi1DerivZ_1D unitKerrRPlus unitKerrSpin unitKerrOmH
      simp only [mkVec4_zero, mkVec4_one, mkVec4_three]
      field_simp [hb2_ne, hSig_ne]; ring
    · -- `(1, 3)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 1 3) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 1 3) =
          fun s : ℝ =>
            ((1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s)) *
              (1 + s * (unitKerrKappa b * E * cylPhi1_1D b z 0)) +
            ((1 - z ^ 2) * (-unitKerrSpin b)) *
              (s * (unitKerrKappa b * E * cylPhi1_1D b z 1)) +
            ((1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s)) *
              (unitKerrOmH b + s * (unitKerrKappa b * E * cylPhi1_1D b z 3)) := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).1, (hray_jac s _).2.2,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
          Fin.reduceEq, ↓reduceIte, hp1_2]
        ring
      rw [hfn]
      refine (((hd_g03.fun_mul (hlin 1 _)).fun_add
        ((hlin0 _).const_mul _)).fun_add
        (hd_g33.fun_mul (hlin _ _))).congr_deriv ?_
      rw [hDel0]
      dsimp only [Sig_s]
      rw [hr0]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      unfold cylPhi1_1D unitKerrRPlus unitKerrSpin unitKerrOmH unitKerrKappa
      simp only [mkVec4_zero, mkVec4_one, mkVec4_three]
      field_simp [hb2_ne, hSig_ne]; ring
    · -- `(2, 2)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 2 2) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 2 2) =
          fun s : ℝ =>
            (-(1 - 2 * 1 * r_line s / Sig_s s)) * (s * (E * cylPhi1DerivZ_1D b z 0)) ^ 2 +
            2 * (s * (E * cylPhi1DerivZ_1D b z 0)) * (s * (E * cylPhi1DerivZ_1D b z 1)) +
            (Sig_s s / (1 - z ^ 2)) +
            2 * ((1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s)) *
              (s * (E * cylPhi1DerivZ_1D b z 0)) * (s * (E * cylPhi1DerivZ_1D b z 3)) +
            2 * ((1 - z ^ 2) * (-unitKerrSpin b)) *
              (s * (E * cylPhi1DerivZ_1D b z 1)) * (s * (E * cylPhi1DerivZ_1D b z 3)) +
            ((1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s)) * (s * (E * cylPhi1DerivZ_1D b z 3)) ^ 2 := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).2.1,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, basisVec4_apply, Fin.reduceEq, ↓reduceIte, hp1z_2]
        ring
      rw [hfn]
      refine ((((((hd_g00'.fun_mul (hlin0_sq _)).fun_add
        (((hlin0 _).const_mul 2).fun_mul (hlin0 _))).fun_add hd_g22).fun_add
        (((hd_g03.const_mul 2).fun_mul (hlin0 _)).fun_mul (hlin0 _))).fun_add
        (((hlin0 _).const_mul _).fun_mul (hlin0 _))).fun_add
        (hd_g33.fun_mul (hlin0_sq _))).congr_deriv ?_
      simp only [mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0), add_zero, zero_add]
      unfold cylPhi1_1D cylKerrK22_1D unitKerrRPlus
      simp only [mkVec4_one]
      field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
    · -- `(2, 3)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 2 3) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 2 3) =
          fun s : ℝ =>
            ((1 - z ^ 2) * (-2 * 1 * unitKerrSpin b * r_line s / Sig_s s)) *
              (s * (E * cylPhi1DerivZ_1D b z 0)) +
            ((1 - z ^ 2) * (-unitKerrSpin b)) * (s * (E * cylPhi1DerivZ_1D b z 1)) +
            ((1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s)) * (s * (E * cylPhi1DerivZ_1D b z 3)) := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).2.1, (hray_jac s _).2.2,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, basisVec4_apply, Fin.reduceEq, ↓reduceIte, hp1z_2]
        ring
      rw [hfn]
      refine (((hd_g03.fun_mul (hlin0 _)).fun_add
        ((hlin0 _).const_mul _)).fun_add
        (hd_g33.fun_mul (hlin0 _))).congr_deriv ?_
      rw [hDel0]
      dsimp only [Sig_s]
      rw [hr0]
      simp only [mul_zero, zero_mul, add_zero, zero_add]
      unfold cylPhi1DerivZ_1D cylKerrK23_1D unitKerrRPlus unitKerrSpin
      simp only [mkVec4_zero, mkVec4_one, mkVec4_three]
      field_simp [hb2_ne, hSig_ne]; ring
    · -- `(3, 3)`
      refine pderiv4_eq_of_hasDerivAt (hpb_diff 3 3) ?_
      have hfn : (fun s : ℝ => pullbackSym2_4 (cylPhiDeg1 b) g_cyl (p + s • basisVec4 0) 3 3) =
          fun s : ℝ =>
            (1 - z ^ 2) *
              ((((r_line s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
                (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_line s) * (1 - z ^ 2)) /
                Sig_s s) := by
        ext s
        rw [pullbackSym2_4_apply]
        simp only [Fin.sum_univ_four, Fin.isValue, (hray_jac s _).2.2,
          g_cyl, kerrIngoingCylMetric4, cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma,
          (hray_pt s).1, (hray_pt s).2, Sig_s, Matrix.of_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, basisVec4_apply, Fin.reduceEq, ↓reduceIte]
        ring
      rw [hfn]
      refine hd_g33.congr_deriv ?_
      rw [hDel0]
      dsimp only [Sig_s]
      rw [hr0]
      unfold cylPhi1_1D cylKerrK33_1D unitKerrRPlus unitKerrSpin
      simp only [mkVec4_one]
      field_simp [hb2_ne, hSig_ne]; ring
  -- Combine `h1D_eval`, `hpb_tang_eq`, `hΨ₁_pb`, `hΨ₂_pb` with `linStages_alg_pull2D_gen`:
  have hchain : ∀ {a d : Fin 4}, a ≠ 0 → d ≠ 0 →
      pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w a d) p =
        ∑ α : Fin 4, ∑ β : Fin 4,
          jacobianMat4 (cylToStereo4 c) p α a *
            pderiv4 0 (fun y => h1_S y α β) (cylToStereo4 c p) *
            jacobianMat4 (cylToStereo4 c) p β d :=
    fun ha hd => (hΨ₂_pb _ _).symm.trans ((hpb_tang_eq ha hd).symm.trans (hΨ₁_pb _ _))
  have hsp_eq : cylToStereo4 c p = projH4 (cylToStereo4 c x) := (projH4_cylToStereo4 c x).symm
  have hjac_p : jacobianMat4 (cylToStereo4 c) p =
      !![1, 0, 0, 0;
         0, 1, 0, 0;
         0, 0, cylJac22 c x, cylJac23 c x;
         0, 0, cylJac32 c x, cylJac33 c x] := by
    have hj := jacobianMat4_cylToStereo4 c hp_band
    simpa [p, projH4_two, projH4_three, cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho]
      using hj
  have hp_x : kerrExpWeight b 1 p = kerrExpWeight b 1 x ∧ p 2 = x 2 :=
    ⟨kerrExpWeight_projH4 b 1 x, projH4_two x⟩
  obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hx_band
  have hst0 := cylPullback_unitKerrVacJet_stage0_on b hb c hx_band
  dsimp only at hst0
  obtain ⟨_, hg22_0, hg23_0, hg33_0⟩ := hst0
  have hΔS_ne : (unitKerrVacJet b hb c).g22 (cylToStereo4 c x) *
      (unitKerrVacJet b hb c).g33 (cylToStereo4 c x) -
      ((unitKerrVacJet b hb c).g23 (cylToStereo4 c x)) ^ 2 ≠ 0 := by
    have hcg_x := unitKerrSlice_collarG_eq b (le_of_lt hb) c (cylToStereo4 c x)
    dsimp only at hcg_x
    obtain ⟨e22, e23, e33⟩ := hcg_x
    dsimp [unitKerrVacJet, doubleNullCubicCollarJet4]
    rw [e22, e23, e33, unitKerrHor_det_eq]
    exact ne_of_gt (unitKerrHorDet_pos b _)
  have halg := linStages_alg_pull2D_gen m1 m2 m3 m4 hΔS_ne
  dsimp only at halg
  -- Symmetrize `h1_S` `(1, 2)` vs `(2, 1)`:
  set s2_S := pderiv4 0 (fun y => h1_S y 1 2) (cylToStereo4 c p)
  set s3_S := pderiv4 0 (fun y => h1_S y 1 3) (cylToStereo4 c p)
  set k22_S := pderiv4 0 (fun y => h1_S y 2 2) (cylToStereo4 c p)
  set k23_S := pderiv4 0 (fun y => h1_S y 2 3) (cylToStereo4 c p)
  set k32_S := pderiv4 0 (fun y => h1_S y 3 2) (cylToStereo4 c p)
  set k33_S := pderiv4 0 (fun y => h1_S y 3 3) (cylToStereo4 c p)
  have hk23_symm : k32_S = k23_S := by
    dsimp [k32_S, k23_S]
    let Ω_S := {y ∈ cylH4 0 2 | collarPhiDeg1 1 κ g_K Φ₀ y ∈ kerrPositiveRadiusDomain4}
    have hΩS_open : IsOpen Ω_S :=
      isOpen_inter_preimage_of_continuousOn (isOpen_cylH4 0 2) hS.isOpen_UK
        (contDiffOn_collarBase2 hS 1).1.continuousOn
    have hsp_ΩS : cylToStereo4 c p ∈ Ω_S :=
      ⟨mapsTo_cylToStereo4_cylH4_02 c hp_slab, hp_Uw.2.2⟩
    refine pderiv4_eq_of_eventuallyEq ?_ 0
    filter_upwards [hΩS_open.mem_nhds hsp_ΩS] with y hy
    have hsym_y := (hS.gK_symm (collarPhiDeg1 1 κ g_K Φ₀ y) hy.2)
    dsimp only [h1_S]
    rw [pullbackSym2_4_apply, pullbackSym2_4_apply, Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    have heq_g : g_K (collarPhiDeg1 1 κ g_K Φ₀ y) ν μ = g_K (collarPhiDeg1 1 κ g_K Φ₀ y) μ ν :=
      (hsym_y.apply ν μ).symm
    rw [heq_g]
    ring
  have hs12_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 1 2) p =
      cylJac22 c x * s2_S + cylJac32 c x * s3_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, s2_S, s3_S]
    ring
  have hs13_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 1 3) p =
      cylJac23 c x * s2_S + cylJac33 c x * s3_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, s2_S, s3_S]
    ring
  have hk22_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 2 2) p =
      (cylJac22 c x) ^ 2 * k22_S + 2 * cylJac22 c x * cylJac32 c x * k23_S +
        (cylJac32 c x) ^ 2 * k33_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, k22_S, k23_S, k32_S, k33_S, hk23_symm]
    ring
  have hk23_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 2 3) p =
      cylJac22 c x * cylJac23 c x * k22_S +
        (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * k23_S +
        cylJac32 c x * cylJac33 c x * k33_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, k22_S, k23_S, k32_S, k33_S, hk23_symm]
    ring
  have hk33_eq : pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg1 b) g_cyl w 3 3) p =
      (cylJac23 c x) ^ 2 * k22_S + 2 * cylJac23 c x * cylJac33 c x * k23_S +
        (cylJac33 c x) ^ 2 * k33_S := by
    rw [hchain (by decide) (by decide)]
    simp only [hjac_p, Fin.sum_univ_four, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, k22_S, k23_S, k32_S, k33_S, hk23_symm]
    ring
  obtain ⟨e12, e13, e22, e23, e33⟩ := h1D_eval
  have hlt_x := abs_lt.mp hx_band
  have h1mz2_ne : 1 - (x 2) ^ 2 ≠ 0 := by
    have h1m : 1 - x 2 ≠ 0 := by linarith [hlt_x.2]
    have h1p : 1 + x 2 ≠ 0 := by linarith [hlt_x.1]
    have hfac : 1 - (x 2) ^ 2 = (1 - x 2) * (1 + x 2) := by ring
    rw [hfac]; exact mul_ne_zero h1m h1p
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * (x 2) ^ 2 ≠ 0 := by positivity
  have hb_alg := halg.2.2.1 s2_S s3_S
  dsimp only [cylPullbackJetData4, cylPullSym22, cylPullSym23, cylPullSym33] at hg22_0 hg23_0 hg33_0
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- `b12`:
    have hb1 := hb_alg.1
    rw [← hg22_0, ← hg23_0, ← hg33_0, ← hs12_eq, ← hs13_eq, e12, e13, hp_x.1, hp_x.2] at hb1
    dsimp only [unitKerrVacJet, doubleNullCubicCollarJet4] at hb1
    dsimp only [J_P, cylPullbackJetData4, cylPullVec2, unitKerrVacJet, doubleNullCubicCollarJet4,
      collarB12, collarB13, collarDelta0]
    simp only [← hsp_eq, s2_S, s3_S, h1_S, g_K, Φ₀, κ] at hb1 ⊢
    rw [← hb1]
    dsimp [J_C, cylUnitKerrVacJet, cylKerrG22_1D, cylKerrG33_1D, cylKerrB12_1D]
    field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
  · -- `b13`:
    have hb2 := hb_alg.2
    rw [← hg22_0, ← hg23_0, ← hg33_0, ← hs12_eq, ← hs13_eq, e12, e13, hp_x.1, hp_x.2] at hb2
    dsimp only [unitKerrVacJet, doubleNullCubicCollarJet4] at hb2
    dsimp only [J_P, cylPullbackJetData4, cylPullVec3, unitKerrVacJet, doubleNullCubicCollarJet4,
      collarB12, collarB13, collarDelta0]
    simp only [← hsp_eq, s2_S, s3_S, h1_S, g_K, Φ₀, κ] at hb2 ⊢
    rw [← hb2]
    dsimp [J_C, cylUnitKerrVacJet, cylKerrG22_1D, cylKerrG33_1D, cylKerrB13_1D]
    field_simp [hb2_ne, hSig_ne, h1mz2_ne]; ring
  · -- `k22`:
    dsimp [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym22, unitKerrVacJet,
      doubleNullCubicCollarJet4, collarK22, collarK23, collarK33]
    rw [← hsp_eq]
    change kerrExpWeight b 1 x * cylKerrK22_1D b (x 2) =
      (cylJac22 c x) ^ 2 * k22_S + 2 * cylJac22 c x * cylJac32 c x * k23_S +
        (cylJac32 c x) ^ 2 * k33_S
    rw [← hk22_eq, e22, hp_x.1, hp_x.2]
  · -- `k23`:
    dsimp [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym23, unitKerrVacJet,
      doubleNullCubicCollarJet4, collarK22, collarK23, collarK33]
    rw [← hsp_eq]
    change kerrExpWeight b 1 x * cylKerrK23_1D b (x 2) =
      cylJac22 c x * cylJac23 c x * k22_S +
        (cylJac22 c x * cylJac33 c x + cylJac23 c x * cylJac32 c x) * k23_S +
        cylJac32 c x * cylJac33 c x * k33_S
    rw [← hk23_eq, e23, hp_x.1, hp_x.2]
  · -- `k33`:
    dsimp [J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, cylPullSym33, unitKerrVacJet,
      doubleNullCubicCollarJet4, collarK22, collarK23, collarK33]
    rw [← hsp_eq]
    change kerrExpWeight b 1 x * cylKerrK33_1D b (x 2) =
      (cylJac23 c x) ^ 2 * k22_S + 2 * cylJac23 c x * cylJac33 c x * k23_S +
        (cylJac33 c x) ^ 2 * k33_S
    rw [← hk33_eq, e33, hp_x.1, hp_x.2]


/-! ##### 6B.2b. 1D Second-Order Ray Combinators, Degree-2 Cylindrical Collar Map, and Full Stage-0..5 Agreement -/

/-- Lightweight 1D second-order jet predicate at `s = 0` for fast symbolic ray evaluation of
first and second `u`-derivatives without building deep `pderiv4` expression trees. -/
private def HasJet2At (f : ℝ → ℝ) (f₀ f₁ f₂ : ℝ) : Prop :=
  f 0 = f₀ ∧ ∃ f' : ℝ → ℝ, f' 0 = f₁ ∧
    (∀ᶠ s : ℝ in 𝓝 (0 : ℝ), HasDerivAt f (f' s) s) ∧ HasDerivAt f' f₂ 0

private lemma HasJet2At.const (c : ℝ) : HasJet2At (fun _ => c) c 0 0 :=
  ⟨rfl, fun _ => 0, rfl, Filter.Eventually.of_forall fun s => hasDerivAt_const s c,
    hasDerivAt_const 0 0⟩

private lemma HasJet2At.quad (c₀ c₁ c₂ : ℝ) :
    HasJet2At (fun s => c₀ + s * c₁ + (1 / 2 : ℝ) * s ^ 2 * c₂) c₀ c₁ c₂ := by
  refine ⟨by ring, fun s => c₁ + s * c₂, by ring, ?_, ?_⟩
  · refine Filter.Eventually.of_forall fun s => ?_
    have h1 : HasDerivAt (fun t : ℝ => c₀ + t * c₁) (1 * c₁) s :=
      ((hasDerivAt_id s).mul_const c₁).const_add c₀
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2) (2 * s) s := by
      have h0 : HasDerivAt (fun t : ℝ => t * t) (2 * s) s :=
        ((hasDerivAt_id s).fun_mul (hasDerivAt_id s)).congr_deriv (by dsimp only [id]; ring)
      simpa only [sq] using h0
    have h2 : HasDerivAt (fun t : ℝ => (1 / 2 : ℝ) * t ^ 2 * c₂) ((1 / 2 : ℝ) * (2 * s) * c₂) s :=
      (hsq.const_mul (1 / 2 : ℝ)).mul_const c₂
    exact (h1.fun_add h2).congr_deriv (by ring)
  · exact (((hasDerivAt_id (0 : ℝ)).mul_const c₂).const_add c₁).congr_deriv (by ring)

private lemma HasJet2At.lin (c₀ c₁ : ℝ) : HasJet2At (fun s => c₀ + s * c₁) c₀ c₁ 0 := by
  have h := HasJet2At.quad c₀ c₁ 0
  have hfn : (fun s : ℝ => c₀ + s * c₁ + (1 / 2 : ℝ) * s ^ 2 * 0) = fun s => c₀ + s * c₁ := by
    ext s; ring
  rwa [hfn] at h

private lemma HasJet2At.lin0 (c₁ : ℝ) : HasJet2At (fun s => s * c₁) 0 c₁ 0 := by
  have h := HasJet2At.lin 0 c₁
  have hfn : (fun s : ℝ => 0 + s * c₁) = fun s => s * c₁ := by ext s; ring
  rwa [hfn] at h

private lemma HasJet2At.quad0 (c₁ c₂ : ℝ) :
    HasJet2At (fun s => s * c₁ + (1 / 2 : ℝ) * s ^ 2 * c₂) 0 c₁ c₂ := by
  have h := HasJet2At.quad 0 c₁ c₂
  have hfn : (fun s : ℝ => 0 + s * c₁ + (1 / 2 : ℝ) * s ^ 2 * c₂) =
      fun s => s * c₁ + (1 / 2 : ℝ) * s ^ 2 * c₂ := by ext s; ring
  rwa [hfn] at h

private lemma HasJet2At.only_quad (c₀ c₂ : ℝ) :
    HasJet2At (fun s => c₀ + (1 / 2 : ℝ) * s ^ 2 * c₂) c₀ 0 c₂ := by
  have h := HasJet2At.quad c₀ 0 c₂
  have hfn : (fun s : ℝ => c₀ + s * 0 + (1 / 2 : ℝ) * s ^ 2 * c₂) =
      fun s => c₀ + (1 / 2 : ℝ) * s ^ 2 * c₂ := by ext s; ring
  rwa [hfn] at h

private lemma HasJet2At.add {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) (hg : HasJet2At g g₀ g₁ g₂) :
    HasJet2At (fun s => f s + g s) (f₀ + g₀) (f₁ + g₁) (f₂ + g₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  rcases hg with ⟨hg0, g', hg'0, hgev, hg'2⟩
  refine ⟨by simp [hf0, hg0], fun s => f' s + g' s, by simp [hf'0, hg'0], ?_, hf'2.fun_add hg'2⟩
  filter_upwards [hfev, hgev] with s hfs hgs using hfs.fun_add hgs

private lemma HasJet2At.sub {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) (hg : HasJet2At g g₀ g₁ g₂) :
    HasJet2At (fun s => f s - g s) (f₀ - g₀) (f₁ - g₁) (f₂ - g₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  rcases hg with ⟨hg0, g', hg'0, hgev, hg'2⟩
  refine ⟨by simp [hf0, hg0], fun s => f' s - g' s, by simp [hf'0, hg'0], ?_, hf'2.fun_sub hg'2⟩
  filter_upwards [hfev, hgev] with s hfs hgs using hfs.fun_sub hgs

private lemma HasJet2At.neg {f : ℝ → ℝ} {f₀ f₁ f₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) :
    HasJet2At (fun s => -f s) (-f₀) (-f₁) (-f₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  refine ⟨by simp [hf0], fun s => -f' s, by simp [hf'0], ?_, hf'2.fun_neg⟩
  filter_upwards [hfev] with s hfs using hfs.fun_neg

private lemma HasJet2At.const_mul (c : ℝ) {f : ℝ → ℝ} {f₀ f₁ f₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) :
    HasJet2At (fun s => c * f s) (c * f₀) (c * f₁) (c * f₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  refine ⟨by simp [hf0], fun s => c * f' s, by simp [hf'0], ?_, hf'2.const_mul c⟩
  filter_upwards [hfev] with s hfs using hfs.const_mul c

private lemma HasJet2At.mul {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) (hg : HasJet2At g g₀ g₁ g₂) :
    HasJet2At (fun s => f s * g s) (f₀ * g₀) (f₁ * g₀ + f₀ * g₁)
      (f₂ * g₀ + 2 * f₁ * g₁ + f₀ * g₂) := by
  rcases hf with ⟨hf0, f', hf'0, hfev, hf'2⟩
  rcases hg with ⟨hg0, g', hg'0, hgev, hg'2⟩
  have hdf0 : HasDerivAt f f₁ 0 := hf'0 ▸ hfev.self_of_nhds
  have hdg0 : HasDerivAt g g₁ 0 := hg'0 ▸ hgev.self_of_nhds
  refine ⟨by simp [hf0, hg0], fun s => f' s * g s + f s * g' s,
    by simp [hf'0, hg'0, hf0, hg0], ?_, ?_⟩
  · filter_upwards [hfev, hgev] with s hfs hgs using hfs.fun_mul hgs
  · have h1 : HasDerivAt (fun s => f' s * g s) (f₂ * g₀ + f₁ * g₁) 0 := by
      have h := hf'2.fun_mul hdg0; rwa [hg0, hf'0] at h
    have h2 : HasDerivAt (fun s => f s * g' s) (f₁ * g₁ + f₀ * g₂) 0 := by
      have h := hdf0.fun_mul hg'2; rwa [hf0, hg'0] at h
    exact (h1.fun_add h2).congr_deriv (by ring)

private lemma HasJet2At.sq {f : ℝ → ℝ} {f₀ f₁ f₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) :
    HasJet2At (fun s => (f s) ^ 2) (f₀ ^ 2) (2 * f₀ * f₁) (2 * f₀ * f₂ + 2 * f₁ ^ 2) := by
  have h := hf.mul hf
  have hfn : (fun s => f s * f s) = fun s => (f s) ^ 2 := by ext s; ring
  rw [hfn] at h
  rcases h with ⟨h0, f', hf'0, hev, hf'2⟩
  exact ⟨by linear_combination h0, f', by linear_combination hf'0, hev,
    hf'2.congr_deriv (by ring)⟩

private lemma HasJet2At.div {f g : ℝ → ℝ} {f₀ f₁ f₂ g₀ g₁ g₂ : ℝ}
    (hf : HasJet2At f f₀ f₁ f₂) (hg : HasJet2At g g₀ g₁ g₂) (hg₀ : g₀ ≠ 0) :
    HasJet2At (fun s => f s / g s) (f₀ / g₀) ((f₁ * g₀ - f₀ * g₁) / g₀ ^ 2)
      (((f₂ * g₀ - f₀ * g₂) * g₀ - 2 * (f₁ * g₀ - f₀ * g₁) * g₁) / g₀ ^ 3) := by
  rcases hg with ⟨hg0, g', hg'0, hgev, hg'2⟩
  have hdg0 : HasDerivAt g g₁ 0 := hg'0 ▸ hgev.self_of_nhds
  have hg0_ne : g 0 ≠ 0 := by rw [hg0]; exact hg₀
  have hg_ne : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), g s ≠ 0 :=
    (hdg0.continuousAt.tendsto).eventually (isOpen_compl_singleton.mem_nhds hg0_ne)
  have hinv : HasJet2At (fun s => 1 / g s) (1 / g₀) (-g₁ / g₀ ^ 2)
      ((2 * g₁ ^ 2 - g₀ * g₂) / g₀ ^ 3) := by
    refine ⟨by simp [hg0], fun s => -g' s / (g s) ^ 2, by simp [hg'0, hg0], ?_, ?_⟩
    · filter_upwards [hgev, hg_ne] with s hgs hs_ne
      exact ((hasDerivAt_const s (1 : ℝ)).fun_div hgs hs_ne).congr_deriv (by ring)
    · have hd_sq : HasDerivAt (fun s => (g s) ^ 2) (2 * g₀ * g₁) 0 := by
        have h1 : HasDerivAt (fun s => g s * g s) (2 * g₀ * g₁) 0 := by
          have h := hdg0.fun_mul hdg0; rw [hg0] at h
          exact h.congr_deriv (by ring)
        have hsq_fn : (fun s => (g s) ^ 2) = fun s => g s * g s := by ext s; ring
        rw [hsq_fn]; exact h1
      have hdiv := (hg'2.fun_neg).fun_div hd_sq (pow_ne_zero 2 hg0_ne)
      rw [hg0, hg'0] at hdiv
      exact hdiv.congr_deriv (by field_simp [hg₀]; ring)
  have hmul := hf.mul hinv
  have hfn : (fun s => f s * (1 / g s)) = fun s => f s / g s := by ext s; ring
  rw [hfn] at hmul
  rcases hmul with ⟨h0, q', hq'0, hev, hq'2⟩
  refine ⟨?_, q', ?_, hev, hq'2.congr_deriv ?_⟩
  · rw [h0]; ring
  · rw [hq'0]; field_simp [hg₀]; ring
  · field_simp [hg₀]; ring

private lemma HasJet2At.congr_vals {f : ℝ → ℝ} {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hf : HasJet2At f a₀ a₁ a₂) (e₀ : a₀ = b₀) (e₁ : a₁ = b₁) (e₂ : a₂ = b₂) :
    HasJet2At f b₀ b₁ b₂ := by
  subst e₀; subst e₁; subst e₂; exact hf

private lemma eventually_ray_mem_open4 {U : Set Vec4} (hU : IsOpen U) {x : Vec4} (hx : x ∈ U)
    (k : Fin 4) : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • basisVec4 k ∈ U := by
  have hcont : Continuous (fun t : ℝ => x + t • basisVec4 k) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : x + (0 : ℝ) • basisVec4 k = x := by simp
  exact (hcont.tendsto 0).eventually (by rw [h0]; exact hU.mem_nhds hx)

private lemma pderiv4_zero_one_two_of_hasJet2At {F : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {p : Vec4} (hp : p ∈ U)
    {f₀ f₁ f₂ : ℝ} (hj : HasJet2At (fun s => F (p + s • basisVec4 0)) f₀ f₁ f₂) :
    F p = f₀ ∧ pderiv4 0 F p = f₁ ∧ pderiv4 0 (pderiv4 0 F) p = f₂ := by
  rcases hj with ⟨h0, f', hf'0, hev, hf'2⟩
  have hp0_add : p + (0 : ℝ) • basisVec4 0 = p := by simp
  have hv0 : F p = f₀ := by rw [← hp0_add]; exact h0
  have hdF : DifferentiableAt ℝ F p :=
    ((hF.of_le one_le_two).contDiffAt (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hd1_val : pderiv4 0 F p = f₁ :=
    pderiv4_eq_of_hasDerivAt hdF (hf'0 ▸ hev.self_of_nhds)
  have hd_pF : DifferentiableAt ℝ (pderiv4 0 F) p :=
    ((contDiffOn_pderiv4_of_open 1 0 hU hF).contDiffAt
      (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hcont_line : Continuous (fun s : ℝ => p + s • basisVec4 0) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hev_U : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), p + s • basisVec4 0 ∈ U :=
    (hcont_line.tendsto 0).eventually (by rw [hp0_add]; exact hU.mem_nhds hp)
  have hev_eq : (fun s : ℝ => pderiv4 0 F (p + s • basisVec4 0)) =ᶠ[𝓝 (0 : ℝ)] f' := by
    filter_upwards [hev_U, hev] with s hsU hds
    have hdF_s : DifferentiableAt ℝ F (p + s • basisVec4 0) :=
      ((hF.of_le one_le_two).contDiffAt (hU.mem_nhds hsU)).differentiableAt one_ne_zero
    have htr : HasDerivAt (fun u : ℝ => s + u) 1 0 :=
      ((hasDerivAt_id (0 : ℝ)).const_add s)
    have hds' : HasDerivAt (fun t : ℝ => F (p + t • basisVec4 0)) (f' s) (s + 0) := by
      rw [add_zero]; exact hds
    have hcomp := (hds'.comp (0 : ℝ) htr).congr_deriv (mul_one (f' s))
    have hfn : (fun t : ℝ => F (p + t • basisVec4 0)) ∘ (fun u : ℝ => s + u) =
        fun u : ℝ => F ((p + s • basisVec4 0) + u • basisVec4 0) := by
      ext u; dsimp; rw [add_assoc, ← add_smul]
    rw [hfn] at hcomp
    exact pderiv4_eq_of_hasDerivAt hdF_s hcomp
  exact ⟨hv0, hd1_val, pderiv4_eq_of_hasDerivAt hd_pF (hf'2.congr_of_eventuallyEq hev_eq)⟩

private lemma pderiv4_one_of_hasJet2At {F : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {p : Vec4} (hp : p ∈ U)
    {f₀ f₁ f₂ : ℝ} (hj : HasJet2At (fun s => F (p + s • basisVec4 0)) f₀ f₁ f₂) :
    pderiv4 0 F p = f₁ :=
  (pderiv4_zero_one_two_of_hasJet2At hU hF hp hj).2.1

private lemma pderiv4_two_of_hasJet2At {F : Vec4 → ℝ} {U : Set Vec4}
    (hU : IsOpen U) (hF : ContDiffOn ℝ 2 F U) {p : Vec4} (hp : p ∈ U)
    {f₀ f₁ f₂ : ℝ} (hj : HasJet2At (fun s => F (p + s • basisVec4 0)) f₀ f₁ f₂) :
    pderiv4 0 (pderiv4 0 F) p = f₂ :=
  (pderiv4_zero_one_two_of_hasJet2At hU hF hp hj).2.2

private lemma kerrExpWeight_half_sq (b : ℝ) (w : Vec4) :
    (kerrExpWeight b (1 / 2 : ℝ) w) ^ 2 = kerrExpWeight b 1 w := by
  dsimp [kerrExpWeight]; rw [← Real.exp_nat_mul]; congr 1; ring

private lemma kerrExpWeight_one_sq (b : ℝ) (w : Vec4) :
    (kerrExpWeight b 1 w) ^ 2 = kerrExpWeight b 2 w := by
  dsimp [kerrExpWeight]; rw [← Real.exp_nat_mul]; congr 1; ring

/-- Explicit 1D quadratic collar profile `cylPhi2_1D b z` at `v = 1` (`E = 1`) enforcing
the Step-2 double-null gauge conditions on `kerrIngoingCylMetric4 1 (unitKerrSpin b)`. -/
private def cylPhi2_1D (b z : ℝ) : Vec4 :=
  mkVec4
    ((-5 * b ^ 12 * z ^ 8 + 10 * b ^ 12 * z ^ 6 - 5 * b ^ 12 * z ^ 4 +
      10 * b ^ 10 * z ^ 8 - 30 * b ^ 10 * z ^ 6 + 62 * b ^ 10 * z ^ 4 - 42 * b ^ 10 * z ^ 2 -
      5 * b ^ 8 * z ^ 8 - 18 * b ^ 8 * z ^ 6 + 126 * b ^ 8 * z ^ 4 - 98 * b ^ 8 * z ^ 2 -
      5 * b ^ 8 - 58 * b ^ 6 * z ^ 6 + 142 * b ^ 6 * z ^ 4 - 62 * b ^ 6 * z ^ 2 - 22 * b ^ 6 -
      37 * b ^ 4 * z ^ 4 + 58 * b ^ 4 * z ^ 2 - 21 * b ^ 4 - 16 * b ^ 2 * z ^ 2 + 16 * b ^ 2) /
      (-16 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4))
    ((2 * b ^ 12 * z ^ 6 - 2 * b ^ 12 * z ^ 4 - 2 * b ^ 10 * z ^ 6 + 10 * b ^ 10 * z ^ 4 -
      20 * b ^ 10 * z ^ 2 - 2 * b ^ 8 * z ^ 6 + 26 * b ^ 8 * z ^ 4 - 66 * b ^ 8 * z ^ 2 -
      2 * b ^ 8 + 2 * b ^ 6 * z ^ 6 + 38 * b ^ 6 * z ^ 4 - 86 * b ^ 6 * z ^ 2 - 10 * b ^ 6 +
      24 * b ^ 4 * z ^ 4 - 30 * b ^ 4 * z ^ 2 - 18 * b ^ 4 + 10 * b ^ 2 * z ^ 2 - 6 * b ^ 2 + 4) /
      (-4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4))
    (b ^ 2 * (1 + b ^ 2) ^ 2 * z * (1 - z ^ 2) / (1 + b ^ 2 * z ^ 2) ^ 2)
    ((7 * b ^ 13 * z ^ 8 - 2 * b ^ 13 * z ^ 6 - 5 * b ^ 13 * z ^ 4 -
      14 * b ^ 11 * z ^ 8 + 22 * b ^ 11 * z ^ 6 - 30 * b ^ 11 * z ^ 4 - 42 * b ^ 11 * z ^ 2 +
      7 * b ^ 9 * z ^ 8 - 6 * b ^ 9 * z ^ 6 - 38 * b ^ 9 * z ^ 4 - 182 * b ^ 9 * z ^ 2 -
      5 * b ^ 9 + 82 * b ^ 7 * z ^ 6 - 6 * b ^ 7 * z ^ 4 - 306 * b ^ 7 * z ^ 2 - 26 * b ^ 7 +
      175 * b ^ 5 * z ^ 4 - 178 * b ^ 5 * z ^ 2 - 61 * b ^ 5 + 100 * b ^ 3 * z ^ 2 -
      36 * b ^ 3 + 32 * b) /
      (-32 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4))

private def cylPhi2DerivZ_1D (b z : ℝ) : Vec4 :=
  mkVec4
    ((-5 * b ^ 14 * z ^ 7 + 5 * b ^ 14 * z ^ 5 + 5 * b ^ 12 * z ^ 7 - 47 * b ^ 12 * z ^ 5 +
      58 * b ^ 12 * z ^ 3 + 29 * b ^ 10 * z ^ 7 - 171 * b ^ 10 * z ^ 5 + 209 * b ^ 10 * z ^ 3 -
      11 * b ^ 10 * z + 19 * b ^ 8 * z ^ 7 - 169 * b ^ 8 * z ^ 5 + 219 * b ^ 8 * z ^ 3 -
      5 * b ^ 8 * z - 50 * b ^ 6 * z ^ 5 + 55 * b ^ 6 * z ^ 3 + 11 * b ^ 6 * z -
      13 * b ^ 4 * z ^ 3 - 3 * b ^ 4 * z - 8 * b ^ 2 * z) /
      (-4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5))
    ((-4 * b ^ 14 * z ^ 7 + 8 * b ^ 14 * z ^ 5 + 4 * b ^ 12 * z ^ 7 - 28 * b ^ 12 * z ^ 5 +
      112 * b ^ 12 * z ^ 3 + 4 * b ^ 10 * z ^ 7 - 116 * b ^ 10 * z ^ 5 + 436 * b ^ 10 * z ^ 3 -
      24 * b ^ 10 * z - 4 * b ^ 8 * z ^ 7 - 164 * b ^ 8 * z ^ 5 + 620 * b ^ 8 * z ^ 3 -
      52 * b ^ 8 * z - 84 * b ^ 6 * z ^ 5 + 332 * b ^ 6 * z ^ 3 - 28 * b ^ 6 * z +
      36 * b ^ 4 * z ^ 3 - 12 * b ^ 4 * z - 12 * b ^ 2 * z) /
      (-4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5))
    ((b ^ 8 * z ^ 4 - 3 * b ^ 8 * z ^ 2 + 2 * b ^ 6 * z ^ 4 - 9 * b ^ 6 * z ^ 2 + b ^ 6 +
      b ^ 4 * z ^ 4 - 9 * b ^ 4 * z ^ 2 + 2 * b ^ 4 - 3 * b ^ 2 * z ^ 2 + b ^ 2) /
      (1 + b ^ 2 * z ^ 2) ^ 3)
    ((b ^ 15 * z ^ 7 + 5 * b ^ 15 * z ^ 5 + 3 * b ^ 13 * z ^ 7 + 27 * b ^ 13 * z ^ 5 +
      58 * b ^ 13 * z ^ 3 - 25 * b ^ 11 * z ^ 7 + 71 * b ^ 11 * z ^ 5 + 243 * b ^ 11 * z ^ 3 -
      11 * b ^ 11 * z - 27 * b ^ 9 * z ^ 7 - 3 * b ^ 9 * z ^ 5 + 421 * b ^ 9 * z ^ 3 -
      39 * b ^ 9 * z - 52 * b ^ 7 * z ^ 5 + 261 * b ^ 7 * z ^ 3 - 31 * b ^ 7 * z +
      25 * b ^ 5 * z ^ 3 - 17 * b ^ 5 * z - 14 * b ^ 3 * z) /
      (-8 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 5))

private lemma hasDerivAt_poly_even8 (c8 c6 c4 c2 c0 z : ℝ) :
    HasDerivAt (fun y : ℝ => c8 * y ^ 8 + c6 * y ^ 6 + c4 * y ^ 4 + c2 * y ^ 2 + c0)
      (8 * c8 * z ^ 7 + 6 * c6 * z ^ 5 + 4 * c4 * z ^ 3 + 2 * c2 * z) z := by
  have hid := hasDerivAt_id z
  have h8 := (hid.pow 8).const_mul c8
  have h6 := (hid.pow 6).const_mul c6
  have h4 := (hid.pow 4).const_mul c4
  have h2 := (hid.pow 2).const_mul c2
  exact ((((h8.fun_add h6).fun_add h4).fun_add h2).add_const c0).congr_deriv
    (by dsimp only [id]; ring)

private lemma hasDerivAt_cylPhi2_1D (b : ℝ) (hb : |b| < 1) (z : ℝ) :
    ∀ μ : Fin 4, HasDerivAt (fun y => cylPhi2_1D b y μ) (cylPhi2DerivZ_1D b z μ) z := by
  have hkap_pos : 0 < unitKerrKappa b := unitKerrKappa_pos hb
  have hkap_ne : unitKerrKappa b ≠ 0 := hkap_pos.ne'
  have hden : 1 + b ^ 2 * z ^ 2 ≠ 0 := by positivity
  have hd_id := hasDerivAt_id z
  have hd_den : HasDerivAt (fun y : ℝ => 1 + b ^ 2 * y ^ 2) (2 * b ^ 2 * z) z :=
    (((hd_id.pow 2).const_mul (b ^ 2)).const_add 1).congr_deriv (by dsimp only [id]; ring)
  have hd_den2 : HasDerivAt (fun y : ℝ => (1 + b ^ 2 * y ^ 2) ^ 2)
      (4 * b ^ 2 * z * (1 + b ^ 2 * z ^ 2)) z :=
    (hd_den.pow 2).congr_deriv (by ring)
  have hd_den4 : HasDerivAt (fun y : ℝ => (1 + b ^ 2 * y ^ 2) ^ 4)
      (8 * b ^ 2 * z * (1 + b ^ 2 * z ^ 2) ^ 3) z :=
    (hd_den.pow 4).congr_deriv (by ring)
  set S := 1 + b ^ 2 * z ^ 2 with hS_def
  have hS_ne : S ≠ 0 := hden
  intro μ
  fin_cases μ
  · change HasDerivAt (fun y => cylPhi2_1D b y 0) (cylPhi2DerivZ_1D b z 0) z
    dsimp only [cylPhi2_1D, cylPhi2DerivZ_1D, mkVec4_zero]
    have hnum_fn : (fun y : ℝ =>
        -5 * b ^ 12 * y ^ 8 + 10 * b ^ 12 * y ^ 6 - 5 * b ^ 12 * y ^ 4 +
        10 * b ^ 10 * y ^ 8 - 30 * b ^ 10 * y ^ 6 + 62 * b ^ 10 * y ^ 4 - 42 * b ^ 10 * y ^ 2 -
        5 * b ^ 8 * y ^ 8 - 18 * b ^ 8 * y ^ 6 + 126 * b ^ 8 * y ^ 4 - 98 * b ^ 8 * y ^ 2 -
        5 * b ^ 8 - 58 * b ^ 6 * y ^ 6 + 142 * b ^ 6 * y ^ 4 - 62 * b ^ 6 * y ^ 2 - 22 * b ^ 6 -
        37 * b ^ 4 * y ^ 4 + 58 * b ^ 4 * y ^ 2 - 21 * b ^ 4 - 16 * b ^ 2 * y ^ 2 + 16 * b ^ 2) =
        fun y =>
          (-5 * b ^ 12 + 10 * b ^ 10 - 5 * b ^ 8) * y ^ 8 +
          (10 * b ^ 12 - 30 * b ^ 10 - 18 * b ^ 8 - 58 * b ^ 6) * y ^ 6 +
          (-5 * b ^ 12 + 62 * b ^ 10 + 126 * b ^ 8 + 142 * b ^ 6 - 37 * b ^ 4) * y ^ 4 +
          (-42 * b ^ 10 - 98 * b ^ 8 - 62 * b ^ 6 + 58 * b ^ 4 - 16 * b ^ 2) * y ^ 2 +
          (-5 * b ^ 8 - 22 * b ^ 6 - 21 * b ^ 4 + 16 * b ^ 2) := by ext y; ring
    have hd_n := hasDerivAt_poly_even8 (-5 * b ^ 12 + 10 * b ^ 10 - 5 * b ^ 8)
      (10 * b ^ 12 - 30 * b ^ 10 - 18 * b ^ 8 - 58 * b ^ 6)
      (-5 * b ^ 12 + 62 * b ^ 10 + 126 * b ^ 8 + 142 * b ^ 6 - 37 * b ^ 4)
      (-42 * b ^ 10 - 98 * b ^ 8 - 62 * b ^ 6 + 58 * b ^ 4 - 16 * b ^ 2)
      (-5 * b ^ 8 - 22 * b ^ 6 - 21 * b ^ 4 + 16 * b ^ 2) z
    rw [← hnum_fn] at hd_n
    have hd_d := hd_den4.const_mul (-16 * unitKerrKappa b)
    have hden_full : -16 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 hden)
    refine (hd_n.fun_div hd_d hden_full).congr_deriv ?_
    simp only [← hS_def]
    field_simp [hkap_ne, hS_ne]; dsimp only [S]; ring
  · change HasDerivAt (fun y => cylPhi2_1D b y 1) (cylPhi2DerivZ_1D b z 1) z
    dsimp only [cylPhi2_1D, cylPhi2DerivZ_1D, mkVec4_one]
    have hnum_fn : (fun y : ℝ =>
        2 * b ^ 12 * y ^ 6 - 2 * b ^ 12 * y ^ 4 - 2 * b ^ 10 * y ^ 6 + 10 * b ^ 10 * y ^ 4 -
        20 * b ^ 10 * y ^ 2 - 2 * b ^ 8 * y ^ 6 + 26 * b ^ 8 * y ^ 4 - 66 * b ^ 8 * y ^ 2 -
        2 * b ^ 8 + 2 * b ^ 6 * y ^ 6 + 38 * b ^ 6 * y ^ 4 - 86 * b ^ 6 * y ^ 2 - 10 * b ^ 6 +
        24 * b ^ 4 * y ^ 4 - 30 * b ^ 4 * y ^ 2 - 18 * b ^ 4 + 10 * b ^ 2 * y ^ 2 - 6 * b ^ 2 + 4) =
        fun y =>
          0 * y ^ 8 +
          (2 * b ^ 12 - 2 * b ^ 10 - 2 * b ^ 8 + 2 * b ^ 6) * y ^ 6 +
          (-2 * b ^ 12 + 10 * b ^ 10 + 26 * b ^ 8 + 38 * b ^ 6 + 24 * b ^ 4) * y ^ 4 +
          (-20 * b ^ 10 - 66 * b ^ 8 - 86 * b ^ 6 - 30 * b ^ 4 + 10 * b ^ 2) * y ^ 2 +
          (-2 * b ^ 8 - 10 * b ^ 6 - 18 * b ^ 4 - 6 * b ^ 2 + 4) := by ext y; ring
    have hd_n := hasDerivAt_poly_even8 0
      (2 * b ^ 12 - 2 * b ^ 10 - 2 * b ^ 8 + 2 * b ^ 6)
      (-2 * b ^ 12 + 10 * b ^ 10 + 26 * b ^ 8 + 38 * b ^ 6 + 24 * b ^ 4)
      (-20 * b ^ 10 - 66 * b ^ 8 - 86 * b ^ 6 - 30 * b ^ 4 + 10 * b ^ 2)
      (-2 * b ^ 8 - 10 * b ^ 6 - 18 * b ^ 4 - 6 * b ^ 2 + 4) z
    rw [← hnum_fn] at hd_n
    have hd_d := hd_den4.const_mul (-4 * unitKerrKappa b)
    have hden_full : -4 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 hden)
    refine (hd_n.fun_div hd_d hden_full).congr_deriv ?_
    simp only [← hS_def]
    field_simp [hkap_ne, hS_ne]; dsimp only [S]; ring
  · change HasDerivAt (fun y => cylPhi2_1D b y 2) (cylPhi2DerivZ_1D b z 2) z
    dsimp only [cylPhi2_1D, cylPhi2DerivZ_1D, mkVec4_two]
    have hnum_fn : (fun y : ℝ => b ^ 2 * (1 + b ^ 2) ^ 2 * y * (1 - y ^ 2)) =
        fun y => b ^ 2 * (1 + b ^ 2) ^ 2 * y - b ^ 2 * (1 + b ^ 2) ^ 2 * y ^ 3 := by ext y; ring
    have hd_n : HasDerivAt (fun y : ℝ => b ^ 2 * (1 + b ^ 2) ^ 2 * y * (1 - y ^ 2))
        (b ^ 2 * (1 + b ^ 2) ^ 2 * (1 - 3 * z ^ 2)) z := by
      rw [hnum_fn]
      exact (((hd_id.const_mul (b ^ 2 * (1 + b ^ 2) ^ 2)).fun_sub
        ((hd_id.pow 3).const_mul (b ^ 2 * (1 + b ^ 2) ^ 2)))).congr_deriv
        (by dsimp only [id]; ring)
    refine (hd_n.fun_div hd_den2 (pow_ne_zero 2 hden)).congr_deriv ?_
    simp only [← hS_def]
    field_simp [hS_ne]; dsimp only [S]; ring
  · change HasDerivAt (fun y => cylPhi2_1D b y 3) (cylPhi2DerivZ_1D b z 3) z
    dsimp only [cylPhi2_1D, cylPhi2DerivZ_1D, mkVec4_three]
    have hnum_fn : (fun y : ℝ =>
        7 * b ^ 13 * y ^ 8 - 2 * b ^ 13 * y ^ 6 - 5 * b ^ 13 * y ^ 4 -
        14 * b ^ 11 * y ^ 8 + 22 * b ^ 11 * y ^ 6 - 30 * b ^ 11 * y ^ 4 - 42 * b ^ 11 * y ^ 2 +
        7 * b ^ 9 * y ^ 8 - 6 * b ^ 9 * y ^ 6 - 38 * b ^ 9 * y ^ 4 - 182 * b ^ 9 * y ^ 2 -
        5 * b ^ 9 + 82 * b ^ 7 * y ^ 6 - 6 * b ^ 7 * y ^ 4 - 306 * b ^ 7 * y ^ 2 - 26 * b ^ 7 +
        175 * b ^ 5 * y ^ 4 - 178 * b ^ 5 * y ^ 2 - 61 * b ^ 5 + 100 * b ^ 3 * y ^ 2 -
        36 * b ^ 3 + 32 * b) =
        fun y =>
          (7 * b ^ 13 - 14 * b ^ 11 + 7 * b ^ 9) * y ^ 8 +
          (-2 * b ^ 13 + 22 * b ^ 11 - 6 * b ^ 9 + 82 * b ^ 7) * y ^ 6 +
          (-5 * b ^ 13 - 30 * b ^ 11 - 38 * b ^ 9 - 6 * b ^ 7 + 175 * b ^ 5) * y ^ 4 +
          (-42 * b ^ 11 - 182 * b ^ 9 - 306 * b ^ 7 - 178 * b ^ 5 + 100 * b ^ 3) * y ^ 2 +
          (-5 * b ^ 9 - 26 * b ^ 7 - 61 * b ^ 5 - 36 * b ^ 3 + 32 * b) := by ext y; ring
    have hd_n := hasDerivAt_poly_even8 (7 * b ^ 13 - 14 * b ^ 11 + 7 * b ^ 9)
      (-2 * b ^ 13 + 22 * b ^ 11 - 6 * b ^ 9 + 82 * b ^ 7)
      (-5 * b ^ 13 - 30 * b ^ 11 - 38 * b ^ 9 - 6 * b ^ 7 + 175 * b ^ 5)
      (-42 * b ^ 11 - 182 * b ^ 9 - 306 * b ^ 7 - 178 * b ^ 5 + 100 * b ^ 3)
      (-5 * b ^ 9 - 26 * b ^ 7 - 61 * b ^ 5 - 36 * b ^ 3 + 32 * b) z
    rw [← hnum_fn] at hd_n
    have hd_d := hd_den4.const_mul (-32 * unitKerrKappa b)
    have hden_full : -32 * unitKerrKappa b * (1 + b ^ 2 * z ^ 2) ^ 4 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 hden)
    refine (hd_n.fun_div hd_d hden_full).congr_deriv ?_
    simp only [← hS_def]
    field_simp [hkap_ne, hS_ne]; dsimp only [S]; ring

private def cylPhi2 (b : ℝ) (w : Vec4) : Vec4 :=
  kerrExpWeight b 2 w • cylPhi2_1D b (w 2)

private def cylPhiDeg2 (b : ℝ) (w : Vec4) : Vec4 :=
  cylPhiDeg1 b w + ((1 / 2 : ℝ) * (w 0) ^ 2) • cylPhi2 b (projH4 w)

private lemma contDiff_cylPhi2_1D_coord {n : WithTop ℕ∞} (b : ℝ) (hb : |b| < 1) (μ : Fin 4) :
    ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y μ) := by
  have hkap_ne : unitKerrKappa b ≠ 0 := (unitKerrKappa_pos hb).ne'
  have hden_ne : ∀ y : ℝ, 1 + b ^ 2 * y ^ 2 ≠ 0 := fun y => by positivity
  have hd_id : ContDiff ℝ n (fun y : ℝ => y) := contDiff_id
  have hd_den : ContDiff ℝ n (fun y : ℝ => 1 + b ^ 2 * y ^ 2) :=
    contDiff_const.add (contDiff_const.mul (hd_id.pow 2))
  have hpoly8 : ∀ c8 c6 c4 c2 c0 : ℝ,
      ContDiff ℝ n (fun y : ℝ => c8 * y ^ 8 + c6 * y ^ 6 + c4 * y ^ 4 + c2 * y ^ 2 + c0) :=
    fun _ _ _ _ _ =>
      ((((contDiff_const.mul (hd_id.pow 8)).add (contDiff_const.mul (hd_id.pow 6))).add
        (contDiff_const.mul (hd_id.pow 4))).add (contDiff_const.mul (hd_id.pow 2))).add
        contDiff_const
  fin_cases μ
  · change ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y 0)
    dsimp only [cylPhi2_1D, mkVec4_zero]
    have hfn : (fun y : ℝ =>
        (-5 * b ^ 12 * y ^ 8 + 10 * b ^ 12 * y ^ 6 - 5 * b ^ 12 * y ^ 4 +
          10 * b ^ 10 * y ^ 8 - 30 * b ^ 10 * y ^ 6 + 62 * b ^ 10 * y ^ 4 - 42 * b ^ 10 * y ^ 2 -
          5 * b ^ 8 * y ^ 8 - 18 * b ^ 8 * y ^ 6 + 126 * b ^ 8 * y ^ 4 - 98 * b ^ 8 * y ^ 2 -
          5 * b ^ 8 - 58 * b ^ 6 * y ^ 6 + 142 * b ^ 6 * y ^ 4 - 62 * b ^ 6 * y ^ 2 - 22 * b ^ 6 -
          37 * b ^ 4 * y ^ 4 + 58 * b ^ 4 * y ^ 2 - 21 * b ^ 4 - 16 * b ^ 2 * y ^ 2 + 16 * b ^ 2) /
          (-16 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4)) =
        fun y =>
          ((-5 * b ^ 12 + 10 * b ^ 10 - 5 * b ^ 8) * y ^ 8 +
           (10 * b ^ 12 - 30 * b ^ 10 - 18 * b ^ 8 - 58 * b ^ 6) * y ^ 6 +
           (-5 * b ^ 12 + 62 * b ^ 10 + 126 * b ^ 8 + 142 * b ^ 6 - 37 * b ^ 4) * y ^ 4 +
           (-42 * b ^ 10 - 98 * b ^ 8 - 62 * b ^ 6 + 58 * b ^ 4 - 16 * b ^ 2) * y ^ 2 +
           (-5 * b ^ 8 - 22 * b ^ 6 - 21 * b ^ 4 + 16 * b ^ 2)) /
          (-16 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4) := by ext y; ring
    rw [hfn]
    exact (hpoly8 _ _ _ _ _).div (contDiff_const.mul (hd_den.pow 4))
      fun y => mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 (hden_ne y))
  · change ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y 1)
    dsimp only [cylPhi2_1D, mkVec4_one]
    have hfn : (fun y : ℝ =>
        (2 * b ^ 12 * y ^ 6 - 2 * b ^ 12 * y ^ 4 - 2 * b ^ 10 * y ^ 6 + 10 * b ^ 10 * y ^ 4 -
          20 * b ^ 10 * y ^ 2 - 2 * b ^ 8 * y ^ 6 + 26 * b ^ 8 * y ^ 4 - 66 * b ^ 8 * y ^ 2 -
          2 * b ^ 8 + 2 * b ^ 6 * y ^ 6 + 38 * b ^ 6 * y ^ 4 - 86 * b ^ 6 * y ^ 2 - 10 * b ^ 6 +
          24 * b ^ 4 * y ^ 4 - 30 * b ^ 4 * y ^ 2 - 18 * b ^ 4 + 10 * b ^ 2 * y ^ 2 - 6 * b ^ 2 + 4) /
          (-4 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4)) =
        fun y =>
          (0 * y ^ 8 +
           (2 * b ^ 12 - 2 * b ^ 10 - 2 * b ^ 8 + 2 * b ^ 6) * y ^ 6 +
           (-2 * b ^ 12 + 10 * b ^ 10 + 26 * b ^ 8 + 38 * b ^ 6 + 24 * b ^ 4) * y ^ 4 +
           (-20 * b ^ 10 - 66 * b ^ 8 - 86 * b ^ 6 - 30 * b ^ 4 + 10 * b ^ 2) * y ^ 2 +
           (-2 * b ^ 8 - 10 * b ^ 6 - 18 * b ^ 4 - 6 * b ^ 2 + 4)) /
          (-4 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4) := by ext y; ring
    rw [hfn]
    exact (hpoly8 _ _ _ _ _).div (contDiff_const.mul (hd_den.pow 4))
      fun y => mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 (hden_ne y))
  · change ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y 2)
    dsimp only [cylPhi2_1D, mkVec4_two]
    exact ((contDiff_const.mul hd_id).mul (contDiff_const.sub (hd_id.pow 2))).div (hd_den.pow 2)
      fun y => pow_ne_zero 2 (hden_ne y)
  · change ContDiff ℝ n (fun y : ℝ => cylPhi2_1D b y 3)
    dsimp only [cylPhi2_1D, mkVec4_three]
    have hfn : (fun y : ℝ =>
        (7 * b ^ 13 * y ^ 8 - 2 * b ^ 13 * y ^ 6 - 5 * b ^ 13 * y ^ 4 -
          14 * b ^ 11 * y ^ 8 + 22 * b ^ 11 * y ^ 6 - 30 * b ^ 11 * y ^ 4 - 42 * b ^ 11 * y ^ 2 +
          7 * b ^ 9 * y ^ 8 - 6 * b ^ 9 * y ^ 6 - 38 * b ^ 9 * y ^ 4 - 182 * b ^ 9 * y ^ 2 -
          5 * b ^ 9 + 82 * b ^ 7 * y ^ 6 - 6 * b ^ 7 * y ^ 4 - 306 * b ^ 7 * y ^ 2 - 26 * b ^ 7 +
          175 * b ^ 5 * y ^ 4 - 178 * b ^ 5 * y ^ 2 - 61 * b ^ 5 + 100 * b ^ 3 * y ^ 2 -
          36 * b ^ 3 + 32 * b) /
          (-32 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4)) =
        fun y =>
          ((7 * b ^ 13 - 14 * b ^ 11 + 7 * b ^ 9) * y ^ 8 +
           (-2 * b ^ 13 + 22 * b ^ 11 - 6 * b ^ 9 + 82 * b ^ 7) * y ^ 6 +
           (-5 * b ^ 13 - 30 * b ^ 11 - 38 * b ^ 9 - 6 * b ^ 7 + 175 * b ^ 5) * y ^ 4 +
           (-42 * b ^ 11 - 182 * b ^ 9 - 306 * b ^ 7 - 178 * b ^ 5 + 100 * b ^ 3) * y ^ 2 +
           (-5 * b ^ 9 - 26 * b ^ 7 - 61 * b ^ 5 - 36 * b ^ 3 + 32 * b)) /
          (-32 * unitKerrKappa b * (1 + b ^ 2 * y ^ 2) ^ 4) := by ext y; ring
    rw [hfn]
    exact (hpoly8 _ _ _ _ _).div (contDiff_const.mul (hd_den.pow 4))
      fun y => mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 (hden_ne y))

private lemma contDiffOn_cylPhiDeg2 {n : WithTop ℕ∞} (b : ℝ) (hb : |b| < 1) :
    ContDiffOn ℝ n (cylPhiDeg2 b) cylBand4 := by
  have hc0 := contDiffOn_coord4 (n := n) 0 cylBand4
  have hc1 := contDiffOn_coord4 (n := n) 1 cylBand4
  have hc2 := contDiffOn_coord4 (n := n) 2 cylBand4
  have hE2 : ContDiffOn ℝ n (kerrExpWeight b 2) cylBand4 :=
    Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul (hc1.sub contDiffOn_const))
  have hΦ2 : ContDiffOn ℝ n (fun x : Vec4 => cylPhi2 b (projH4 x)) cylBand4 := by
    have hfn : (fun x : Vec4 => cylPhi2 b (projH4 x)) = fun x : Vec4 =>
        kerrExpWeight b 2 x • ∑ μ : Fin 4, (cylPhi2_1D b (x 2) μ) • basisVec4 μ := by
      ext x i; fin_cases i <;>
        simp [cylPhi2, kerrExpWeight_projH4, projH4_two, Fin.sum_univ_four, basisVec4_apply]
    rw [hfn]
    exact hE2.smul (ContDiffOn.sum fun μ _ =>
      ((contDiff_cylPhi2_1D_coord b hb μ).comp_contDiffOn hc2).smul contDiffOn_const)
  exact (contDiffOn_cylPhiDeg1 b).add (((contDiffOn_const.mul (hc0.pow 2))).smul hΦ2)

private lemma cylPhiDeg2_apply (b : ℝ) (x : Vec4) (μ : Fin 4) :
    cylPhiDeg2 b x μ = cylPhiDeg1 b x μ +
      (1 / 2 : ℝ) * (x 0) ^ 2 * (kerrExpWeight b 2 x * cylPhi2_1D b (x 2) μ) := by
  simp [cylPhiDeg2, cylPhi2, kerrExpWeight_projH4, projH4_two, mul_assoc]

private lemma pderiv4_all_cylPhiDeg2 (b : ℝ) (hb : |b| < 1) (w : Vec4) (μ : Fin 4) :
    pderiv4 0 (fun x => cylPhiDeg2 b x μ) w =
      kerrExpWeight b 1 w * cylPhi1_1D b (w 2) μ +
        (w 0) * kerrExpWeight b 2 w * cylPhi2_1D b (w 2) μ ∧
    pderiv4 1 (fun x => cylPhiDeg2 b x μ) w =
      (mkVec4 1 0 0 (unitKerrOmH b)) μ +
        (w 0) * unitKerrKappa b * kerrExpWeight b 1 w * cylPhi1_1D b (w 2) μ +
        (w 0) ^ 2 * unitKerrKappa b * kerrExpWeight b 2 w * cylPhi2_1D b (w 2) μ ∧
    pderiv4 2 (fun x => cylPhiDeg2 b x μ) w =
      (basisVec4 2) μ +
        (w 0) * kerrExpWeight b 1 w * cylPhi1DerivZ_1D b (w 2) μ +
        (1 / 2 : ℝ) * (w 0) ^ 2 * kerrExpWeight b 2 w * cylPhi2DerivZ_1D b (w 2) μ ∧
    pderiv4 3 (fun x => cylPhiDeg2 b x μ) w = (basisVec4 3) μ := by
  have hc0 := (coordCLM4 0).differentiableAt (x := w)
  have hc2 := (coordCLM4 2).differentiableAt (x := w)
  have hE2 : DifferentiableAt ℝ (kerrExpWeight b 2) w :=
    (contDiff_kerrExpWeight b 2).differentiable (by simp [smoothOrder]) w
  have hp2 : DifferentiableAt ℝ (fun x : Vec4 => cylPhi2_1D b (x 2) μ) w :=
    DifferentiableAt.comp (g := fun y => cylPhi2_1D b y μ) w
      (hasDerivAt_cylPhi2_1D b hb (w 2) μ).differentiableAt hc2
  have hd_diff : DifferentiableAt ℝ (fun x => cylPhiDeg2 b x μ) w := by
    have hfn : (fun x => cylPhiDeg2 b x μ) = fun x => cylPhiDeg1 b x μ +
        (1 / 2 : ℝ) * (x 0) ^ 2 * (kerrExpWeight b 2 x * cylPhi2_1D b (x 2) μ) :=
      funext fun x => cylPhiDeg2_apply b x μ
    rw [hfn]
    exact (differentiableAt_cylPhiDeg1_coord b w μ).add
      (((hc0.pow 2).const_mul (1 / 2 : ℝ)).fun_mul (hE2.fun_mul hp2))
  set c_base : ℝ := w 1 * (mkVec4 1 0 0 (unitKerrOmH b)) μ +
    (unitKerrRPlus b * (basisVec4 1) μ + w 2 * (basisVec4 2) μ +
      (w 3 - unitKerrOmH b) * (basisVec4 3) μ)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hfn : (fun s : ℝ => cylPhiDeg2 b (w + s • basisVec4 0) μ) =
        fun s : ℝ => (c_base + (w 0 + s) * (kerrExpWeight b 1 w * cylPhi1_1D b (w 2) μ)) +
          (1 / 2 : ℝ) * (w 0 + s) ^ 2 * (kerrExpWeight b 2 w * cylPhi2_1D b (w 2) μ) := by
      ext s
      have hE1s : kerrExpWeight b 1 (w + s • basisVec4 0) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      have hE2s : kerrExpWeight b 2 (w + s • basisVec4 0) = kerrExpWeight b 2 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hE1s, hE2s]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
    rw [hfn]
    have hlin_s : HasDerivAt (fun s : ℝ => w 0 + s) 1 0 :=
      (hasDerivAt_id (0 : ℝ)).const_add (w 0)
    have hsq_s : HasDerivAt (fun s : ℝ => (w 0 + s) ^ 2) (2 * (w 0)) 0 := by
      have h1 : HasDerivAt (fun s : ℝ => (w 0 + s) * (w 0 + s)) (2 * (w 0)) 0 :=
        (hlin_s.fun_mul hlin_s).congr_deriv (by ring)
      simpa only [sq] using h1
    exact (((hlin_s.mul_const _).const_add c_base).fun_add
      ((hsq_s.const_mul (1 / 2 : ℝ)).mul_const _)).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hE1_line : HasDerivAt (fun s : ℝ => kerrExpWeight b 1 (w + s • basisVec4 1))
        (unitKerrKappa b * kerrExpWeight b 1 w) 0 := by
      have h1 := hasDerivAt_ray4
        ((contDiff_kerrExpWeight b 1).differentiable (by simp [smoothOrder]) w) 1
      rw [pderiv4_one_kerrExpWeight, one_mul] at h1; exact h1
    have hE2_line : HasDerivAt (fun s : ℝ => kerrExpWeight b 2 (w + s • basisVec4 1))
        (2 * unitKerrKappa b * kerrExpWeight b 2 w) 0 := by
      have h2 := hasDerivAt_ray4
        ((contDiff_kerrExpWeight b 2).differentiable (by simp [smoothOrder]) w) 1
      rw [pderiv4_one_kerrExpWeight] at h2; exact h2
    have hfn : (fun s : ℝ => cylPhiDeg2 b (w + s • basisVec4 1) μ) =
        fun s : ℝ => (c_base + s * (mkVec4 1 0 0 (unitKerrOmH b)) μ) +
          (w 0 * cylPhi1_1D b (w 2) μ) * kerrExpWeight b 1 (w + s • basisVec4 1) +
          ((1 / 2 : ℝ) * (w 0) ^ 2 * cylPhi2_1D b (w 2) μ) *
            kerrExpWeight b 2 (w + s • basisVec4 1) := by
      ext s
      rw [cylPhiDeg2_apply, cylPhiDeg1_apply]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact (((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add c_base).fun_add
      (hE1_line.const_mul _)).fun_add (hE2_line.const_mul _)).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hz1 : HasDerivAt (fun s : ℝ => cylPhi1_1D b (w 2 + s) μ)
        (cylPhi1DerivZ_1D b (w 2) μ) 0 := by
      have h1 : HasDerivAt (fun y => cylPhi1_1D b y μ) (cylPhi1DerivZ_1D b (w 2) μ) (w 2 + 0) := by
        rw [add_zero]; exact hasDerivAt_cylPhi1_1D b (w 2) μ
      exact (h1.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (w 2))).congr_deriv (by ring)
    have hz2 : HasDerivAt (fun s : ℝ => cylPhi2_1D b (w 2 + s) μ)
        (cylPhi2DerivZ_1D b (w 2) μ) 0 := by
      have h2 : HasDerivAt (fun y => cylPhi2_1D b y μ) (cylPhi2DerivZ_1D b (w 2) μ) (w 2 + 0) := by
        rw [add_zero]; exact hasDerivAt_cylPhi2_1D b hb (w 2) μ
      exact (h2.comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).const_add (w 2))).congr_deriv (by ring)
    have hfn : (fun s : ℝ => cylPhiDeg2 b (w + s • basisVec4 2) μ) =
        fun s : ℝ => (c_base + s * (basisVec4 2) μ) +
          (w 0 * kerrExpWeight b 1 w) * cylPhi1_1D b (w 2 + s) μ +
          ((1 / 2 : ℝ) * (w 0) ^ 2 * kerrExpWeight b 2 w) * cylPhi2_1D b (w 2 + s) μ := by
      ext s
      have hE1 : kerrExpWeight b 1 (w + s • basisVec4 2) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      have hE2s : kerrExpWeight b 2 (w + s • basisVec4 2) = kerrExpWeight b 2 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hE1, hE2s]
      dsimp only [c_base]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact (((((hasDerivAt_id (0 : ℝ)).mul_const _).const_add c_base).fun_add
      (hz1.const_mul _)).fun_add (hz2.const_mul _)).congr_deriv (by ring)
  · refine pderiv4_eq_of_hasDerivAt hd_diff ?_
    have hfn : (fun s : ℝ => cylPhiDeg2 b (w + s • basisVec4 3) μ) =
        fun s : ℝ => cylPhiDeg2 b w μ + s * (basisVec4 3) μ := by
      ext s
      have hE1 : kerrExpWeight b 1 (w + s • basisVec4 3) = kerrExpWeight b 1 w := by
        simp [kerrExpWeight, basisVec4_apply]
      have hE2s : kerrExpWeight b 2 (w + s • basisVec4 3) = kerrExpWeight b 2 w := by
        simp [kerrExpWeight, basisVec4_apply]
      rw [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhiDeg2_apply, cylPhiDeg1_apply, hE1, hE2s]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_one, mul_zero, add_zero]
      ring
    rw [hfn]
    exact (((hasDerivAt_id (0 : ℝ)).mul_const _).const_add (cylPhiDeg2 b w μ)).congr_deriv
      (by ring)

/-- Reusable 1D second-order jets of the 5 nontrivial cylindrical Kerr metric entries along
`s ↦ cylPhiDeg2 b (p + s • basisVec4 0)` at `{p 0 = 0}`, simplified once to compact rational
forms in `S = 1 + b^2 * z^2`, `p2_1 = cylPhi2_1D b z 1`, and `p2_2 = cylPhi2_1D b z 2`. -/
private lemma hasJet2At_cylPhiDeg2_metric (b z E : ℝ) (hz : |z| < 1) :
    let S := 1 + b ^ 2 * z ^ 2
    let p2_1 := cylPhi2_1D b z 1
    let p2_2 := cylPhi2_1D b z 2
    let r_s : ℝ → ℝ := fun s =>
      unitKerrRPlus b + s * (E * cylPhi1_1D b z 1) + (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * p2_1)
    let z_s : ℝ → ℝ := fun s => z + (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * p2_2)
    let Sig_s : ℝ → ℝ := fun s => (r_s s) ^ 2 + (unitKerrSpin b) ^ 2 * (z_s s) ^ 2
    HasJet2At (fun s => -(1 - 2 * 1 * r_s s / Sig_s s))
      ((1 + b ^ 2 - S) / S)
      (-E * (S - 2) * (1 + b ^ 2) ^ 3 / S ^ 3)
      (E ^ 2 * (1 + b ^ 2) * ((S ^ 4 - 2 * S ^ 3) * (1 + b ^ 2) * p2_1 -
        4 * S ^ 3 * b ^ 2 * z * p2_2 + (16 - 12 * S) * (1 + b ^ 2) ^ 4) / (2 * S ^ 5)) ∧
    HasJet2At (fun s => (1 - (z_s s) ^ 2) * (-2 * 1 * unitKerrSpin b * r_s s / Sig_s s))
      (2 * b * (z ^ 2 - 1) / S)
      (-2 * E * b * (S - 2) * (1 + b ^ 2) ^ 2 * (z ^ 2 - 1) / S ^ 3)
      (E ^ 2 * b * ((S ^ 4 - 2 * S ^ 3) * (1 + b ^ 2) * (z ^ 2 - 1) * p2_1 +
        4 * S ^ 3 * z * (S - b ^ 2 * (z ^ 2 - 1)) * p2_2 +
        (16 - 12 * S) * (1 + b ^ 2) ^ 4 * (z ^ 2 - 1)) / S ^ 5) ∧
    HasJet2At (fun s => (1 - (z_s s) ^ 2) * (-unitKerrSpin b))
      (2 * b * (z ^ 2 - 1) / (1 + b ^ 2))
      0
      (4 * E ^ 2 * b * z * p2_2 / (1 + b ^ 2)) ∧
    HasJet2At (fun s => Sig_s s / (1 - (z_s s) ^ 2))
      (4 * S / ((1 + b ^ 2) ^ 2 * (1 - z ^ 2)))
      (-8 * E / (S * (1 - z ^ 2)))
      (4 * E ^ 2 * (2 * S ^ 3 * z * p2_2 - 2 * S ^ 2 * b ^ 2 * z * (z ^ 2 - 1) * p2_2 -
        S ^ 2 * (1 + b ^ 2) * (z ^ 2 - 1) * p2_1 - 2 * (1 + b ^ 2) ^ 4 * (z ^ 2 - 1)) /
        (S ^ 2 * (1 + b ^ 2) ^ 2 * (1 - z ^ 2) ^ 2)) ∧
    HasJet2At
      (fun s => (1 - (z_s s) ^ 2) *
        ((((r_s s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
          (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_s s) * (1 - (z_s s) ^ 2)) /
          Sig_s s))
      (4 * (1 - z ^ 2) / S)
      (4 * E * (z ^ 2 - 1) *
        (S * (-b ^ 2 * (b ^ 2 - 1) * (z ^ 2 - 1) + 4 * b ^ 2 + 4) - 2 * (1 + b ^ 2) ^ 2) / S ^ 3)
      (2 * E ^ 2 * (-4 * S ^ 4 * z * (1 + b ^ 2) * p2_2 +
        S ^ 2 * (z ^ 2 - 1) * (b ^ 2 * (z ^ 2 - 1) * (S ^ 2 * (b ^ 2 - 1) * p2_1 -
          4 * (1 + b ^ 2) ^ 3) - 16 * (1 + b ^ 2) ^ 3 -
          4 * (1 + b ^ 2) * (S ^ 2 * p2_1 + 2 * (1 + b ^ 2) ^ 3)) +
        8 * S * (1 + b ^ 2) ^ 3 * (z ^ 2 - 1) *
          (-b ^ 2 * (b ^ 2 - 1) * (z ^ 2 - 1) + 4 * b ^ 2 + 4) +
        2 * (1 + b ^ 2) * (z ^ 2 - 1) *
          (2 * S ^ 3 * b ^ 2 * z * p2_2 + S ^ 3 * (1 + b ^ 2) * p2_1 +
            (2 * S - 8) * (1 + b ^ 2) ^ 4)) / (S ^ 5 * (1 + b ^ 2))) := by
  intro S p2_1 p2_2 r_s z_s Sig_s
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * z ^ 2 ≠ 0 := by positivity
  have hlt := abs_lt.mp hz
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]; exact mul_ne_zero (by linarith [hlt.2]) (by linarith [hlt.1])
  have hj_r : HasJet2At r_s (unitKerrRPlus b) (E * cylPhi1_1D b z 1) (E ^ 2 * p2_1) :=
    HasJet2At.quad _ _ _
  have hj_z : HasJet2At z_s z 0 (E ^ 2 * p2_2) := HasJet2At.only_quad _ _
  have hj_1mz2 : HasJet2At (fun s => 1 - (z_s s) ^ 2) (1 - z ^ 2) 0 (-(2 * z * (E ^ 2 * p2_2))) := by
    have h := (HasJet2At.const 1).sub hj_z.sq
    rcases h with ⟨h0, f', hf'0, hev, hf'2⟩
    exact ⟨h0, f', by linarith [hf'0], hev, hf'2.congr_deriv (by ring)⟩
  have hj_Sig : HasJet2At Sig_s
      ((unitKerrRPlus b) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2)
      (2 * unitKerrRPlus b * (E * cylPhi1_1D b z 1))
      (2 * unitKerrRPlus b * (E ^ 2 * p2_1) + 2 * (E * cylPhi1_1D b z 1) ^ 2 +
        2 * (unitKerrSpin b) ^ 2 * z * (E ^ 2 * p2_2)) := by
    have h := hj_r.sq.add (hj_z.sq.const_mul ((unitKerrSpin b) ^ 2))
    rcases h with ⟨h0, f', hf'0, hev, hf'2⟩
    exact ⟨h0, f', by linear_combination hf'0, hev, hf'2.congr_deriv (by ring)⟩
  have hSig0_ne : (unitKerrRPlus b) ^ 2 + (unitKerrSpin b) ^ 2 * z ^ 2 ≠ 0 := by
    unfold unitKerrRPlus unitKerrSpin; positivity
  have hDel0 : (unitKerrRPlus b) ^ 2 - 2 * 1 * unitKerrRPlus b + (unitKerrSpin b) ^ 2 = 0 := by
    unfold unitKerrRPlus unitKerrSpin; field_simp [hb2_ne]; ring
  have hj_Del : HasJet2At (fun s => kerrDelta 1 (unitKerrSpin b) (r_s s))
      0
      ((2 * unitKerrRPlus b - 2) * (E * cylPhi1_1D b z 1))
      ((2 * unitKerrRPlus b - 2) * (E ^ 2 * p2_1) + 2 * (E * cylPhi1_1D b z 1) ^ 2) := by
    have h := (hj_r.sq.sub (hj_r.const_mul (2 * 1))).add (HasJet2At.const ((unitKerrSpin b) ^ 2))
    change HasJet2At (fun s => kerrDelta 1 (unitKerrSpin b) (r_s s)) _ _ _ at h
    rcases h with ⟨h0, f', hf'0, hev, hf'2⟩
    exact ⟨by linear_combination h0 + hDel0, f', by linear_combination hf'0, hev,
      hf'2.congr_deriv (by ring)⟩
  have hj_ra2 := (hj_r.sq.add (HasJet2At.const ((unitKerrSpin b) ^ 2))).sq
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (((HasJet2At.const 1).sub ((hj_r.const_mul (2 * 1)).div hj_Sig hSig0_ne)).neg).congr_vals
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
  · exact (hj_1mz2.mul ((hj_r.const_mul (-2 * 1 * unitKerrSpin b)).div hj_Sig hSig0_ne)).congr_vals
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
  · exact (hj_1mz2.mul (HasJet2At.const (-unitKerrSpin b))).congr_vals
      (by unfold unitKerrSpin; field_simp [hb2_ne]; ring)
      (by unfold unitKerrSpin; ring)
      (by unfold unitKerrSpin; field_simp [hb2_ne]; ring)
  · exact (hj_Sig.div hj_1mz2 h1mz2_ne).congr_vals
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, h1mz2_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, h1mz2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, h1mz2_ne, hSig_ne]; ring)
  · exact (hj_1mz2.mul
      ((hj_ra2.sub ((hj_Del.const_mul ((unitKerrSpin b) ^ 2)).mul hj_1mz2)).div
        hj_Sig hSig0_ne)).congr_vals
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)
      (by dsimp only [cylPhi1_1D, mkVec4_one, S]; unfold unitKerrRPlus unitKerrSpin;
          field_simp [hb2_ne, hSig_ne]; ring)

/-- Common ray-expansion setup for `pullbackSym2_4 (cylPhiDeg2 b) (kerrIngoingCylMetric4 1 (unitKerrSpin b))`
at `p ∈ cylSlab4 c` (`p 0 = 0`). -/
private lemma cylPhiDeg2_pullback_ray_setup (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let z := p 2
    let E := kerrExpWeight b 1 p
    let r_s : ℝ → ℝ := fun s =>
      unitKerrRPlus b + s * (E * cylPhi1_1D b z 1) + (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * cylPhi2_1D b z 1)
    let z_s : ℝ → ℝ := fun s => z + (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * cylPhi2_1D b z 2)
    let Sig_s : ℝ → ℝ := fun s => (r_s s) ^ 2 + (unitKerrSpin b) ^ 2 * (z_s s) ^ 2
    (∃ U_B : Set Vec4, IsOpen U_B ∧ p ∈ U_B ∧
      ∀ a d : Fin 4, ContDiffOn ℝ 2 (fun w => h_B w a d) U_B) ∧
    (∀ μ : Fin 4, HasJet2At
      (fun s => pderiv4 0 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0))
      (E * cylPhi1_1D b z μ) (E ^ 2 * cylPhi2_1D b z μ) 0) ∧
    (∀ μ : Fin 4, HasJet2At
      (fun s => pderiv4 1 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0))
      ((mkVec4 1 0 0 (unitKerrOmH b)) μ)
      (unitKerrKappa b * E * cylPhi1_1D b z μ)
      (2 * unitKerrKappa b * E ^ 2 * cylPhi2_1D b z μ)) ∧
    (∀ μ : Fin 4, HasJet2At
      (fun s => pderiv4 2 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0))
      ((basisVec4 2) μ) (E * cylPhi1DerivZ_1D b z μ) (E ^ 2 * cylPhi2DerivZ_1D b z μ)) ∧
    (∀ μ : Fin 4, HasJet2At
      (fun s => pderiv4 3 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0))
      ((basisVec4 3) μ) 0 0) ∧
    (∀ (a d : Fin 4), (fun s => h_B (p + s • basisVec4 0) a d) = fun s =>
      ((-(1 - 2 * 1 * r_s s / Sig_s s)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0))) +
      (pderiv4 a (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 1) (p + s • basisVec4 0) +
       pderiv4 a (fun w => cylPhiDeg2 b w 1) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0)) +
      (((1 - (z_s s) ^ 2) * (-2 * 1 * unitKerrSpin b * r_s s / Sig_s s)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0) *
           pderiv4 d (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) +
         pderiv4 a (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) *
           pderiv4 d (fun w => cylPhiDeg2 b w 0) (p + s • basisVec4 0))) +
      (((1 - (z_s s) ^ 2) * (-unitKerrSpin b)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 1) (p + s • basisVec4 0) *
           pderiv4 d (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) +
         pderiv4 a (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) *
           pderiv4 d (fun w => cylPhiDeg2 b w 1) (p + s • basisVec4 0))) +
      ((Sig_s s / (1 - (z_s s) ^ 2)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 2) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 2) (p + s • basisVec4 0))) +
      (((1 - (z_s s) ^ 2) *
        ((((r_s s) ^ 2 + (unitKerrSpin b) ^ 2) ^ 2 -
          (unitKerrSpin b) ^ 2 * kerrDelta 1 (unitKerrSpin b) (r_s s) * (1 - (z_s s) ^ 2)) /
          Sig_s s)) *
        (pderiv4 a (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0) *
         pderiv4 d (fun w => cylPhiDeg2 b w 3) (p + s • basisVec4 0)))) := by
  intro g_cyl h_B z E r_s z_s Sig_s
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp
  let U_B : Set Vec4 :=
    {w ∈ cylSlab4 c | 0 < (cylPhiDeg2 b w) 1 ∧ |(cylPhiDeg2 b w) 2| < 1}
  have hΦ2_cd3 : ContDiffOn ℝ 3 (cylPhiDeg2 b) (cylSlab4 c) :=
    (contDiffOn_cylPhiDeg2 (n := (3 : WithTop ℕ∞)) b hb).mono (cylSlab4_sub_band c)
  have hUB_open : IsOpen U_B := by
    have h1 : IsOpen {w ∈ cylSlab4 c | 0 < (cylPhiDeg2 b w) 1} := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwS, hwpos⟩
      have hcont : ContinuousOn (fun u : Vec4 => (cylPhiDeg2 b u) 1) (cylSlab4 c) :=
        (((coordCLM4 1).contDiff.comp_contDiffOn hΦ2_cd3).continuousOn)
      exact Filter.inter_mem ((isOpen_cylSlab4 c).mem_nhds hwS)
        ((hcont.continuousAt ((isOpen_cylSlab4 c).mem_nhds hwS)).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hwpos))
    have h2 : IsOpen {w ∈ cylSlab4 c | |(cylPhiDeg2 b w) 2| < 1} := by
      rw [isOpen_iff_mem_nhds]
      intro w ⟨hwS, hwb⟩
      have hcont : ContinuousOn (fun u : Vec4 => |(cylPhiDeg2 b u) 2|) (cylSlab4 c) :=
        continuous_abs.comp_continuousOn
          (((coordCLM4 2).contDiff.comp_contDiffOn hΦ2_cd3).continuousOn)
      exact Filter.inter_mem ((isOpen_cylSlab4 c).mem_nhds hwS)
        ((hcont.continuousAt ((isOpen_cylSlab4 c).mem_nhds hwS)).preimage_mem_nhds
          (isOpen_Iio.mem_nhds hwb))
    have hUB_eq : U_B = {w ∈ cylSlab4 c | 0 < (cylPhiDeg2 b w) 1} ∩
        {w ∈ cylSlab4 c | |(cylPhiDeg2 b w) 2| < 1} := by
      ext w; simp only [U_B, mem_inter_iff, Set.mem_ofPred]; tauto
    rw [hUB_eq]; exact h1.inter h2
  have hp_UB : p ∈ U_B := by
    refine ⟨hp, ?_, ?_⟩
    · have heq : (cylPhiDeg2 b p) 1 = unitKerrRPlus b := by
        rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hp0]
        simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mkVec4_one]
        ring
      rw [heq]; unfold unitKerrRPlus; positivity
    · have heq : (cylPhiDeg2 b p) 2 = p 2 := by
        rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hp0]
        simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mkVec4_two]
        ring
      rw [heq]; exact hp_band
  have hhB_cd2 : ∀ a d : Fin 4, ContDiffOn ℝ 2 (fun w => h_B w a d) U_B := fun a d =>
    contDiffOn_pullbackSym2_4_nat 2 hUB_open
      (hΦ2_cd3.mono fun _ hw => hw.1)
      (fun _ hw => hw.2)
      (fun μ ν => (contDiffOn_kerrIngoingCylMetric4 1 (unitKerrSpin b) μ ν).of_le
        (WithTop.coe_le_coe.mpr le_top))
      a d
  have hE2_eq : kerrExpWeight b 2 p = E ^ 2 := (kerrExpWeight_one_sq b p).symm
  have hzs : ∀ s : ℝ, (p + s • basisVec4 0) 2 = z := fun s => by simp [z, basisVec4_apply]
  have hus : ∀ s : ℝ, (p + s • basisVec4 0) 0 = s := fun s => by simp [hp0, basisVec4_apply]
  have hE1s : ∀ s : ℝ, kerrExpWeight b 1 (p + s • basisVec4 0) = E := fun s => by
    simp [E, kerrExpWeight, basisVec4_apply]
  have hE2s : ∀ s : ℝ, kerrExpWeight b 2 (p + s • basisVec4 0) = E ^ 2 := fun s => by
    rw [← hE2_eq]; simp [kerrExpWeight, basisVec4_apply]
  have hray_pt : ∀ s : ℝ,
      (cylPhiDeg2 b (p + s • basisVec4 0)) 1 = r_s s ∧
      (cylPhiDeg2 b (p + s • basisVec4 0)) 2 = z_s s := by
    intro s
    constructor
    · rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hE1s s, hE2s s, hzs s, hus s]
      simp only [r_s, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte, mkVec4_one]
      ring
    · rw [cylPhiDeg2_apply, cylPhiDeg1_apply, hE1s s, hE2s s, hzs s, hus s]
      simp only [z_s, cylPhi1_1D, basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        mkVec4_two]
      ring
  have hray_jac : ∀ (s : ℝ) (μ : Fin 4),
      pderiv4 0 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0) =
        E * cylPhi1_1D b z μ + s * (E ^ 2 * cylPhi2_1D b z μ) ∧
      pderiv4 1 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0) =
        (mkVec4 1 0 0 (unitKerrOmH b)) μ + s * (unitKerrKappa b * E * cylPhi1_1D b z μ) +
          (1 / 2 : ℝ) * s ^ 2 * (2 * unitKerrKappa b * E ^ 2 * cylPhi2_1D b z μ) ∧
      pderiv4 2 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0) =
        (basisVec4 2) μ + s * (E * cylPhi1DerivZ_1D b z μ) +
          (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * cylPhi2DerivZ_1D b z μ) ∧
      pderiv4 3 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0) = (basisVec4 3) μ := by
    intro s μ
    obtain ⟨t0, t1, t2, t3⟩ := pderiv4_all_cylPhiDeg2 b hb (p + s • basisVec4 0) μ
    rw [t0, t1, t2, t3, hE1s s, hE2s s, hzs s, hus s]
    exact ⟨by ring, by ring, by ring, rfl⟩
  refine ⟨⟨U_B, hUB_open, hp_UB, hhB_cd2⟩, fun μ => ?_, fun μ => ?_, fun μ => ?_, fun μ => ?_,
    fun a d => ?_⟩
  · have hfn : (fun s => pderiv4 0 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0)) =
        fun s => E * cylPhi1_1D b z μ + s * (E ^ 2 * cylPhi2_1D b z μ) :=
      funext fun s => (hray_jac s μ).1
    rw [hfn]; exact HasJet2At.lin _ _
  · have hfn : (fun s => pderiv4 1 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0)) =
        fun s => (mkVec4 1 0 0 (unitKerrOmH b)) μ + s * (unitKerrKappa b * E * cylPhi1_1D b z μ) +
          (1 / 2 : ℝ) * s ^ 2 * (2 * unitKerrKappa b * E ^ 2 * cylPhi2_1D b z μ) :=
      funext fun s => (hray_jac s μ).2.1
    rw [hfn]; exact HasJet2At.quad _ _ _
  · have hfn : (fun s => pderiv4 2 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0)) =
        fun s => (basisVec4 2) μ + s * (E * cylPhi1DerivZ_1D b z μ) +
          (1 / 2 : ℝ) * s ^ 2 * (E ^ 2 * cylPhi2DerivZ_1D b z μ) :=
      funext fun s => (hray_jac s μ).2.2.1
    rw [hfn]; exact HasJet2At.quad _ _ _
  · have hfn : (fun s => pderiv4 3 (fun w => cylPhiDeg2 b w μ) (p + s • basisVec4 0)) =
        fun _ => (basisVec4 3) μ := funext fun s => (hray_jac s μ).2.2.2
    rw [hfn]; exact HasJet2At.const _
  · ext s; dsimp only [h_B]; rw [pullbackSym2_4_apply]
    simp only [Fin.sum_univ_four, Fin.isValue, g_cyl, kerrIngoingCylMetric4,
      cylSym2OfPolarData4, kerrIngoingPolarData4, kerrSigma, (hray_pt s).1, (hray_pt s).2,
      Sig_s, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    ring

private lemma cylPhiDeg2_pullback_eval_ord1 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let J_C := cylUnitKerrVacJet b
    pderiv4 0 (fun w => h_B w 0 0) p = 0 ∧
    pderiv4 0 (fun w => h_B w 0 1) p = -4 * (J_C.Ω₀ p) ^ 2 * J_C.w1 p ∧
    pderiv4 0 (fun w => h_B w 0 2) p = 0 ∧
    pderiv4 0 (fun w => h_B w 0 3) p = 0 := by
  intro g_cyl h_B J_C
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp
  obtain ⟨⟨U_B, hUB_open, hp_UB, hhB_cd2⟩, hcol0, hcol1, hcol2, hcol3, hfn_pb⟩ :=
    cylPhiDeg2_pullback_ray_setup b hb c hp hp0
  set z := p 2
  set E := kerrExpWeight b 1 p
  have hΩ_sq : (J_C.Ω₀ p) ^ 2 = E := kerrExpWeight_half_sq b p
  have hw1_eq : J_C.w1 p = E * cylKerrW1_1D b z := rfl
  obtain ⟨hj_g00, hj_g03, hj_g13, hj_g22, hj_g33⟩ := hasJet2At_cylPhiDeg2_metric b z E hp_band
  set S := 1 + b ^ 2 * z ^ 2 with hS_def
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hS_ne : S ≠ 0 := by dsimp [S]; positivity
  have h1mb2_ne : 1 - b ^ 2 ≠ 0 := by have hblt := abs_lt.mp hb; nlinarith [hblt.1, hblt.2]
  have hlt := abs_lt.mp hp_band
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]; exact mul_ne_zero (by dsimp [z]; linarith [hlt.2]) (by dsimp [z]; linarith [hlt.1])
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hj_tot :=
      (((((hj_g00.mul ((hcol0 0).mul (hcol0 0))).add
        (((hcol0 0).mul (hcol0 1)).add ((hcol0 1).mul (hcol0 0)))).add
        (hj_g03.mul (((hcol0 0).mul (hcol0 3)).add ((hcol0 3).mul (hcol0 0))))).add
        (hj_g13.mul (((hcol0 1).mul (hcol0 3)).add ((hcol0 3).mul (hcol0 1))))).add
        (hj_g22.mul ((hcol0 2).mul (hcol0 2)))).add
        (hj_g33.mul ((hcol0 3).mul (hcol0 3)))
    rw [← hfn_pb 0 0] at hj_tot
    rw [pderiv4_one_of_hasJet2At hUB_open (hhB_cd2 0 0) hp_UB hj_tot]
    dsimp only [cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol0 0).mul (hcol1 0))).add
        (((hcol0 0).mul (hcol1 1)).add ((hcol0 1).mul (hcol1 0)))).add
        (hj_g03.mul (((hcol0 0).mul (hcol1 3)).add ((hcol0 3).mul (hcol1 0))))).add
        (hj_g13.mul (((hcol0 1).mul (hcol1 3)).add ((hcol0 3).mul (hcol1 1))))).add
        (hj_g22.mul ((hcol0 2).mul (hcol1 2)))).add
        (hj_g33.mul ((hcol0 3).mul (hcol1 3)))
    rw [← hfn_pb 0 1] at hj_tot
    rw [pderiv4_one_of_hasJet2At hUB_open (hhB_cd2 0 1) hp_UB hj_tot, hΩ_sq, hw1_eq]
    dsimp only [cylKerrW1_1D, cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrOmH unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol0 0).mul (hcol2 0))).add
        (((hcol0 0).mul (hcol2 1)).add ((hcol0 1).mul (hcol2 0)))).add
        (hj_g03.mul (((hcol0 0).mul (hcol2 3)).add ((hcol0 3).mul (hcol2 0))))).add
        (hj_g13.mul (((hcol0 1).mul (hcol2 3)).add ((hcol0 3).mul (hcol2 1))))).add
        (hj_g22.mul ((hcol0 2).mul (hcol2 2)))).add
        (hj_g33.mul ((hcol0 3).mul (hcol2 3)))
    rw [← hfn_pb 0 2] at hj_tot
    rw [pderiv4_one_of_hasJet2At hUB_open (hhB_cd2 0 2) hp_UB hj_tot]
    dsimp only [cylPhi1_1D, cylPhi1DerivZ_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol0 0).mul (hcol3 0))).add
        (((hcol0 0).mul (hcol3 1)).add ((hcol0 1).mul (hcol3 0)))).add
        (hj_g03.mul (((hcol0 0).mul (hcol3 3)).add ((hcol0 3).mul (hcol3 0))))).add
        (hj_g13.mul (((hcol0 1).mul (hcol3 3)).add ((hcol0 3).mul (hcol3 1))))).add
        (hj_g22.mul ((hcol0 2).mul (hcol3 2)))).add
        (hj_g33.mul ((hcol0 3).mul (hcol3 3)))
    rw [← hfn_pb 0 3] at hj_tot
    rw [pderiv4_one_of_hasJet2At hUB_open (hhB_cd2 0 3) hp_UB hj_tot]
    dsimp only [cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring

private lemma cylPhiDeg2_pullback_eval_ord2a (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let J_C := cylUnitKerrVacJet b
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) p =
      2 * (J_C.g22 p * (J_C.b12 p) ^ 2 + J_C.g33 p * (J_C.b13 p) ^ 2) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 2)) p =
      -(J_C.g22 p * J_C.b22 p + 2 * (J_C.k22 p * J_C.b12 p + J_C.k23 p * J_C.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 3)) p =
      -(J_C.g33 p * J_C.b23 p + 2 * (J_C.k23 p * J_C.b12 p + J_C.k33 p * J_C.b13 p)) := by
  intro g_cyl h_B J_C
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp
  obtain ⟨⟨U_B, hUB_open, hp_UB, hhB_cd2⟩, hcol0, hcol1, hcol2, hcol3, hfn_pb⟩ :=
    cylPhiDeg2_pullback_ray_setup b hb c hp hp0
  set z := p 2
  set E := kerrExpWeight b 1 p
  have hE2_eq : kerrExpWeight b 2 p = E ^ 2 := (kerrExpWeight_one_sq b p).symm
  have hg22_eq : J_C.g22 p = cylKerrG22_1D b z := rfl
  have hg33_eq : J_C.g33 p = cylKerrG33_1D b z := rfl
  have hb12_eq : J_C.b12 p = E * cylKerrB12_1D b z := rfl
  have hb13_eq : J_C.b13 p = E * cylKerrB13_1D b z := rfl
  have hk22_eq : J_C.k22 p = E * cylKerrK22_1D b z := rfl
  have hk23_eq : J_C.k23 p = E * cylKerrK23_1D b z := rfl
  have hk33_eq : J_C.k33 p = E * cylKerrK33_1D b z := rfl
  have hb22_eq : J_C.b22 p = E ^ 2 * cylKerrB22_1D b z := by
    change kerrExpWeight b 2 p * cylKerrB22_1D b z = _; rw [hE2_eq]
  have hb23_eq : J_C.b23 p = E ^ 2 * cylKerrB23_1D b z := by
    change kerrExpWeight b 2 p * cylKerrB23_1D b z = _; rw [hE2_eq]
  obtain ⟨hj_g00, hj_g03, hj_g13, hj_g22, hj_g33⟩ := hasJet2At_cylPhiDeg2_metric b z E hp_band
  set S := 1 + b ^ 2 * z ^ 2 with hS_def
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hS_ne : S ≠ 0 := by dsimp [S]; positivity
  have h1mb2_ne : 1 - b ^ 2 ≠ 0 := by have hblt := abs_lt.mp hb; nlinarith [hblt.1, hblt.2]
  have hlt := abs_lt.mp hp_band
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]; exact mul_ne_zero (by dsimp [z]; linarith [hlt.2]) (by dsimp [z]; linarith [hlt.1])
  have hzm1_ne : z ^ 2 - 1 ≠ 0 := fun h => h1mz2_ne (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hj_tot :=
      (((((hj_g00.mul ((hcol1 0).mul (hcol1 0))).add
        (((hcol1 0).mul (hcol1 1)).add ((hcol1 1).mul (hcol1 0)))).add
        (hj_g03.mul (((hcol1 0).mul (hcol1 3)).add ((hcol1 3).mul (hcol1 0))))).add
        (hj_g13.mul (((hcol1 1).mul (hcol1 3)).add ((hcol1 3).mul (hcol1 1))))).add
        (hj_g22.mul ((hcol1 2).mul (hcol1 2)))).add
        (hj_g33.mul ((hcol1 3).mul (hcol1 3)))
    rw [← hfn_pb 1 1] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 1 1) hp_UB hj_tot,
      hg22_eq, hg33_eq, hb12_eq, hb13_eq]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrG22_1D, cylKerrG33_1D, cylKerrB12_1D, cylKerrB13_1D, cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrOmH unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol1 0).mul (hcol2 0))).add
        (((hcol1 0).mul (hcol2 1)).add ((hcol1 1).mul (hcol2 0)))).add
        (hj_g03.mul (((hcol1 0).mul (hcol2 3)).add ((hcol1 3).mul (hcol2 0))))).add
        (hj_g13.mul (((hcol1 1).mul (hcol2 3)).add ((hcol1 3).mul (hcol2 1))))).add
        (hj_g22.mul ((hcol1 2).mul (hcol2 2)))).add
        (hj_g33.mul ((hcol1 3).mul (hcol2 3)))
    rw [← hfn_pb 1 2] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 1 2) hp_UB hj_tot,
      hg22_eq, hb22_eq, hk22_eq, hk23_eq, hb12_eq, hb13_eq]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrG22_1D, cylKerrB22_1D, cylKerrK22_1D, cylKerrK23_1D, cylKerrB12_1D,
      cylKerrB13_1D, cylPhi1_1D, cylPhi1DerivZ_1D, cylPhi2_1D, cylPhi2DerivZ_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrOmH unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hzm1_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol1 0).mul (hcol3 0))).add
        (((hcol1 0).mul (hcol3 1)).add ((hcol1 1).mul (hcol3 0)))).add
        (hj_g03.mul (((hcol1 0).mul (hcol3 3)).add ((hcol1 3).mul (hcol3 0))))).add
        (hj_g13.mul (((hcol1 1).mul (hcol3 3)).add ((hcol1 3).mul (hcol3 1))))).add
        (hj_g22.mul ((hcol1 2).mul (hcol3 2)))).add
        (hj_g33.mul ((hcol1 3).mul (hcol3 3)))
    rw [← hfn_pb 1 3] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 1 3) hp_UB hj_tot,
      hg33_eq, hb23_eq, hk23_eq, hk33_eq, hb12_eq, hb13_eq]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, basisVec4_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrG33_1D, cylKerrB23_1D, cylKerrK23_1D, cylKerrK33_1D, cylKerrB12_1D,
      cylKerrB13_1D, cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrOmH unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hS_ne]; dsimp only [S]; ring

private lemma cylPhiDeg2_pullback_eval_ord2b (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let J_C := cylUnitKerrVacJet b
    pderiv4 0 (pderiv4 0 (fun w => h_B w 2 2)) p = J_C.h22 p ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 2 3)) p = J_C.h23 p ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 3 3)) p = J_C.h33 p := by
  intro g_cyl h_B J_C
  have hp_band : |p 2| < 1 := cylSlab4_sub_band c hp
  obtain ⟨⟨U_B, hUB_open, hp_UB, hhB_cd2⟩, hcol0, hcol1, hcol2, hcol3, hfn_pb⟩ :=
    cylPhiDeg2_pullback_ray_setup b hb c hp hp0
  set z := p 2
  set E := kerrExpWeight b 1 p
  have hE2_eq : kerrExpWeight b 2 p = E ^ 2 := (kerrExpWeight_one_sq b p).symm
  have hh22_eq : J_C.h22 p = E ^ 2 * cylKerrH22_1D b z := by
    change kerrExpWeight b 2 p * cylKerrH22_1D b z = _; rw [hE2_eq]
  have hh23_eq : J_C.h23 p = E ^ 2 * cylKerrH23_1D b z := by
    change kerrExpWeight b 2 p * cylKerrH23_1D b z = _; rw [hE2_eq]
  have hh33_eq : J_C.h33 p = E ^ 2 * cylKerrH33_1D b z := by
    change kerrExpWeight b 2 p * cylKerrH33_1D b z = _; rw [hE2_eq]
  obtain ⟨hj_g00, hj_g03, hj_g13, hj_g22, hj_g33⟩ := hasJet2At_cylPhiDeg2_metric b z E hp_band
  set S := 1 + b ^ 2 * z ^ 2 with hS_def
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hS_ne : S ≠ 0 := by dsimp [S]; positivity
  have h1mb2_ne : 1 - b ^ 2 ≠ 0 := by have hblt := abs_lt.mp hb; nlinarith [hblt.1, hblt.2]
  have hlt := abs_lt.mp hp_band
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := by
    have hfac : 1 - z ^ 2 = (1 - z) * (1 + z) := by ring
    rw [hfac]; exact mul_ne_zero (by dsimp [z]; linarith [hlt.2]) (by dsimp [z]; linarith [hlt.1])
  have hzm1_ne : z ^ 2 - 1 ≠ 0 := fun h => h1mz2_ne (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · have hj_tot :=
      (((((hj_g00.mul ((hcol2 0).mul (hcol2 0))).add
        (((hcol2 0).mul (hcol2 1)).add ((hcol2 1).mul (hcol2 0)))).add
        (hj_g03.mul (((hcol2 0).mul (hcol2 3)).add ((hcol2 3).mul (hcol2 0))))).add
        (hj_g13.mul (((hcol2 1).mul (hcol2 3)).add ((hcol2 3).mul (hcol2 1))))).add
        (hj_g22.mul ((hcol2 2).mul (hcol2 2)))).add
        (hj_g33.mul ((hcol2 3).mul (hcol2 3)))
    rw [← hfn_pb 2 2] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 2 2) hp_UB hj_tot, hh22_eq]
    simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrH22_1D, cylPhi1_1D, cylPhi1DerivZ_1D, cylPhi2_1D, cylPhi2DerivZ_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hzm1_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol2 0).mul (hcol3 0))).add
        (((hcol2 0).mul (hcol3 1)).add ((hcol2 1).mul (hcol3 0)))).add
        (hj_g03.mul (((hcol2 0).mul (hcol3 3)).add ((hcol2 3).mul (hcol3 0))))).add
        (hj_g13.mul (((hcol2 1).mul (hcol3 3)).add ((hcol2 3).mul (hcol3 1))))).add
        (hj_g22.mul ((hcol2 2).mul (hcol3 2)))).add
        (hj_g33.mul ((hcol2 3).mul (hcol3 3)))
    rw [← hfn_pb 2 3] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 2 3) hp_UB hj_tot, hh23_eq]
    simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrH23_1D, cylPhi1_1D, cylPhi1DerivZ_1D, cylPhi2_1D, cylPhi2DerivZ_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hzm1_ne, hS_ne]; dsimp only [S]; ring
  · have hj_tot :=
      (((((hj_g00.mul ((hcol3 0).mul (hcol3 0))).add
        (((hcol3 0).mul (hcol3 1)).add ((hcol3 1).mul (hcol3 0)))).add
        (hj_g03.mul (((hcol3 0).mul (hcol3 3)).add ((hcol3 3).mul (hcol3 0))))).add
        (hj_g13.mul (((hcol3 1).mul (hcol3 3)).add ((hcol3 3).mul (hcol3 1))))).add
        (hj_g22.mul ((hcol3 2).mul (hcol3 2)))).add
        (hj_g33.mul ((hcol3 3).mul (hcol3 3)))
    rw [← hfn_pb 3 3] at hj_tot
    rw [pderiv4_two_of_hasJet2At hUB_open (hhB_cd2 3 3) hp_UB hj_tot, hh33_eq]
    simp only [basisVec4_apply, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      mul_zero, zero_mul, add_zero, zero_add]
    dsimp only [cylKerrH33_1D, cylPhi1_1D, cylPhi2_1D]
    simp only [mkVec4_zero, mkVec4_one, mkVec4_two, mkVec4_three, ← hS_def]
    unfold unitKerrKappa
    field_simp [hb2_ne, h1mb2_ne, h1mz2_ne, hzm1_ne, hS_ne]; dsimp only [S]; ring

/-- Complete 1D evaluation of the 10 first and second `u`-derivatives at `{u = 0}` of
`pullbackSym2_4 (cylPhiDeg2 b) (kerrIngoingCylMetric4 1 (unitKerrSpin b))`. -/
private lemma cylPhiDeg2_pullback_eval (b : ℝ) (hb : |b| < 1) (c : Bool)
    {p : Vec4} (hp : p ∈ cylSlab4 c) (hp0 : p 0 = 0) :
    let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
    let h_B := pullbackSym2_4 (cylPhiDeg2 b) g_cyl
    let J_C := cylUnitKerrVacJet b
    pderiv4 0 (fun w => h_B w 0 0) p = 0 ∧
    pderiv4 0 (fun w => h_B w 0 1) p = -4 * (J_C.Ω₀ p) ^ 2 * J_C.w1 p ∧
    pderiv4 0 (fun w => h_B w 0 2) p = 0 ∧
    pderiv4 0 (fun w => h_B w 0 3) p = 0 ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) p =
      2 * (J_C.g22 p * (J_C.b12 p) ^ 2 + J_C.g33 p * (J_C.b13 p) ^ 2) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 2)) p =
      -(J_C.g22 p * J_C.b22 p + 2 * (J_C.k22 p * J_C.b12 p + J_C.k23 p * J_C.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 1 3)) p =
      -(J_C.g33 p * J_C.b23 p + 2 * (J_C.k23 p * J_C.b12 p + J_C.k33 p * J_C.b13 p)) ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 2 2)) p = J_C.h22 p ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 2 3)) p = J_C.h23 p ∧
    pderiv4 0 (pderiv4 0 (fun w => h_B w 3 3)) p = J_C.h33 p := by
  obtain ⟨e00, e01, e02, e03⟩ := cylPhiDeg2_pullback_eval_ord1 b hb c hp hp0
  obtain ⟨e11, e12, e13⟩ := cylPhiDeg2_pullback_eval_ord2a b hb c hp hp0
  obtain ⟨e22, e23, e33⟩ := cylPhiDeg2_pullback_eval_ord2b b hb c hp hp0
  exact ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩

/-- General second-order cylindrical collar comparison for `doubleNullCubicCollarJet4` with
arbitrary smooth `w1_init`:
1. `pderiv4 1 J.w1 (cylToStereo4 c q) = unitKerrKappa b * (cylUnitKerrVacJet b).w1 q` for every
   `q ∈ cylSlab4 c` with `q 0 = 0`;
2. wherever `(cylPullbackJetData4 c J).w1 = (cylUnitKerrVacJet b).w1` on `{q ∈ cylSlab4 c | q 0 = 0}`,
   all five Stage-4..5 fields `(b22, b23, h22, h23, h33)` of `cylPullbackJetData4 c J` coincide with
   those of `cylUnitKerrVacJet b` on `{q ∈ cylSlab4 c | q 0 = 0}`. -/
private lemma cylPullback_cubicCollar_w1_ode_and_stage45 (b : ℝ) (hb : |b| < 1) (c : Bool)
    {w1_init : Vec4 → ℝ}
    (hw1 : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞) w1_init (cylH4 0 2)) :
    let hS := unitKerrSliceData b hb c
    let J := doubleNullCubicCollarJet4 (r := 0) hS hw1 (fun _ => 0)
    let J_P := cylPullbackJetData4 c J
    let J_C := cylUnitKerrVacJet b
    (∀ q ∈ cylSlab4 c, q 0 = 0 →
      pderiv4 1 J.w1 (cylToStereo4 c q) = unitKerrKappa b * J_C.w1 q) ∧
    ((∀ q ∈ cylSlab4 c, q 0 = 0 → J_P.w1 q = J_C.w1 q) →
      ∀ q ∈ cylSlab4 c, q 0 = 0 →
        J_C.b22 q = J_P.b22 q ∧ J_C.b23 q = J_P.b23 q ∧
        J_C.h22 q = J_P.h22 q ∧ J_C.h23 q = J_P.h23 q ∧ J_C.h33 q = J_P.h33 q) := by
  intro hS J J_P J_C
  let g_K := kerrIngoingPolarMetric4 c 1 (unitKerrSpin b)
  let g_cyl := kerrIngoingCylMetric4 1 (unitKerrSpin b)
  let Φ₀ := horizonSlicePhi0 1 (unitKerrSpin b) 1
  let κ := kerrSurfaceGravity 1 (unitKerrSpin b)
  have hκ_eq : κ = unitKerrKappa b := kerrSurfaceGravity_unit_eq (le_of_lt hb)
  let hw2 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
  let Φ_col := doubleNullCubicCollarPhi4 (r := 0) hS hw1 (fun _ => 0)
  obtain ⟨hΦ_cd4, hJ_cd4, hJ_proj⟩ := contDiffOn_doubleNullCubicCollar4 hS hw1 hw2
  have hJ_cd2 : JetDataContDiffOn4 2 0 2 J := hJ_cd4.of_le (by omega)
  have hopen_cyl := isOpen_cylH4 0 2
  have hopen_slab := isOpen_cylSlab4 c
  have hT_cd3 : ContDiffOn ℝ 3 (cylToStereo4 c) (cylSlab4 c) :=
    (contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).mono (cylSlab4_sub_band c)
  have hΦ2_cd3 : ContDiffOn ℝ 3 (cylPhiDeg2 b) (cylSlab4 c) :=
    (contDiffOn_cylPhiDeg2 (n := (3 : WithTop ℕ∞)) b hb).mono (cylSlab4_sub_band c)
  have hJT_indep0 : ∀ z ∈ cylSlab4 c, ∀ t : ℝ, z + t • basisVec4 0 ∈ cylSlab4 c →
      jacobianMat4 (cylToStereo4 c) (z + t • basisVec4 0) = jacobianMat4 (cylToStereo4 c) z := by
    intro z hz t hzt
    rw [jacobianMat4_cylToStereo4 c (cylSlab4_sub_band c hzt),
      jacobianMat4_cylToStereo4 c (cylSlab4_sub_band c hz)]
    simp [basisVec4_apply]
  -- Stage-0..2 agreement between `J_C` and `J_P` across `cylSlab4 c` (`J.toStage2` is `w1_init`-independent):
  have hst02 : ∀ x ∈ cylSlab4 c,
      J_C.Ω₀ x = J_P.Ω₀ x ∧ J_C.g22 x = J_P.g22 x ∧ J_C.g23 x = J_P.g23 x ∧
      J_C.g33 x = J_P.g33 x ∧ J_C.b12 x = J_P.b12 x ∧ J_C.b13 x = J_P.b13 x ∧
      J_C.k22 x = J_P.k22 x ∧ J_C.k23 x = J_P.k23 x ∧ J_C.k33 x = J_P.k33 x := by
    intro x hx
    obtain ⟨e1, e2, e3, e4⟩ := cylPullback_unitKerrVacJet_stage0_on b hb c (cylSlab4_sub_band c hx)
    obtain ⟨e5, e6, e7, e8, e9⟩ := cylPullback_unitKerrVacJet_stage12_on b hb c hx
    exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩
  -- Open neighborhood `S ⊆ cylSlab4 c` around `{q ∈ cylSlab4 c | q 0 = 0}`:
  let Ψ_B : Vec4 → Vec4 := cylToStereo4 c ∘ cylPhiDeg2 b
  let Ψ_A : Vec4 → Vec4 := Φ_col ∘ cylToStereo4 c
  let S_band : Set Vec4 := {w ∈ cylSlab4 c | |(cylPhiDeg2 b w) 2| < 1}
  have hSband_open : IsOpen S_band := by
    rw [isOpen_iff_mem_nhds]
    intro w ⟨hwS, hwb⟩
    have hcont : ContinuousOn (fun u : Vec4 => |(cylPhiDeg2 b u) 2|) (cylSlab4 c) :=
      continuous_abs.comp_continuousOn (((coordCLM4 2).contDiff.comp_contDiffOn hΦ2_cd3).continuousOn)
    exact Filter.inter_mem (hopen_slab.mem_nhds hwS)
      ((hcont.continuousAt (hopen_slab.mem_nhds hwS)).preimage_mem_nhds (isOpen_Iio.mem_nhds hwb))
  have hΨB_cd_band : ContDiffOn ℝ 3 Ψ_B S_band :=
    (contDiffOn_cylToStereo4 (n := (3 : WithTop ℕ∞)) c).comp
      (hΦ2_cd3.mono fun _ hw => hw.1) (fun _ hw => hw.2)
  have hΨA_cd_slab : ContDiffOn ℝ 3 Ψ_A (cylSlab4 c) :=
    (hΦ_cd4.of_le (by norm_num)).comp hT_cd3 (mapsTo_cylToStereo4_cylH4_02 c)
  let S_B : Set Vec4 := {w ∈ S_band | Ψ_B w ∈ kerrPositiveRadiusDomain4}
  have hSB_open : IsOpen S_B :=
    isOpen_inter_preimage_of_continuousOn hSband_open hS.isOpen_UK hΨB_cd_band.continuousOn
  let S_A : Set Vec4 := {w ∈ cylSlab4 c | Ψ_A w ∈ kerrPositiveRadiusDomain4}
  have hSA_open : IsOpen S_A :=
    isOpen_inter_preimage_of_continuousOn hopen_slab hS.isOpen_UK hΨA_cd_slab.continuousOn
  let S : Set Vec4 := S_B ∩ S_A
  have hS_open : IsOpen S := hSB_open.inter hSA_open
  have hΨB_cd3 : ContDiffOn ℝ 3 Ψ_B S := hΨB_cd_band.mono fun _ hw => hw.1.1
  have hΨA_cd3 : ContDiffOn ℝ 3 Ψ_A S := hΨA_cd_slab.mono fun _ hw => hw.2.1
  have hΨB_maps : MapsTo Ψ_B S kerrPositiveRadiusDomain4 := fun _ hw => hw.1.2
  have hΨA_maps : MapsTo Ψ_A S kerrPositiveRadiusDomain4 := fun _ hw => hw.2.2
  have hΦ2_on_H : ∀ q : Vec4, q 0 = 0 → cylPhiDeg2 b q = cylPhi0 b q := by
    intro q hq0; ext μ
    fin_cases μ
    · simp [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhi0, hq0, basisVec4_apply]
    · simp [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhi0, hq0, basisVec4_apply]
    · simp [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhi0, hq0, basisVec4_apply]
    · simp [cylPhiDeg2_apply, cylPhiDeg1_apply, cylPhi0, hq0, basisVec4_apply]; ring
  have hH_in_S : ∀ q ∈ cylSlab4 c, q 0 = 0 → q ∈ S := by
    intro q hq hq0
    have hsq : cylToStereo4 c q ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : (cylToStereo4 c q) 0 = 0 := by simp [cylToStereo4, hq0]
    have hΦA_q : Ψ_A q = Φ₀ (cylToStereo4 c q) :=
      (doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0).1
    have hΦB_q : Ψ_B q = Φ₀ (cylToStereo4 c q) := by
      dsimp [Ψ_B]; rw [hΦ2_on_H q hq0, cylToStereo4_cylPhi0 b (le_of_lt hb) c q]
    have hpos : Φ₀ (cylToStereo4 c q) ∈ kerrPositiveRadiusDomain4 := hS.Φ₀_maps hsq
    refine ⟨⟨⟨hq, ?_⟩, by rw [hΦB_q]; exact hpos⟩, ⟨hq, by rw [hΦA_q]; exact hpos⟩⟩
    rw [hΦ2_on_H q hq0]
    have hqb : |q 2| < 1 := cylSlab4_sub_band c hq
    simpa [cylPhi0] using hqb
  -- 0th and 1st order `u`-agreement of `Ψ_B` and `Ψ_A` along `{q ∈ S | q 0 = 0}`:
  have h0_on_H : ∀ q ∈ S, q 0 = 0 → Ψ_B q = Ψ_A q := by
    intro q hq hq0
    have hsq : cylToStereo4 c q ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq.2.1
    have hsq0 : (cylToStereo4 c q) 0 = 0 := by simp [cylToStereo4, hq0]
    dsimp [Ψ_B, Ψ_A]
    rw [hΦ2_on_H q hq0, cylToStereo4_cylPhi0 b (le_of_lt hb) c q,
      ← (doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0).1]
  have h1_on_H : ∀ q ∈ S, q 0 = 0 → ∀ α : Fin 4,
      pderiv4 0 (fun w => Ψ_B w α) q = pderiv4 0 (fun w => Ψ_A w α) q := by
    intro q hq hq0 α
    have hq_slab : q ∈ cylSlab4 c := hq.2.1
    have hq_band : |q 2| < 1 := cylSlab4_sub_band c hq_slab
    have hsq : cylToStereo4 c q ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq_slab
    have hsq0 : (cylToStereo4 c q) 0 = 0 := by simp [cylToStereo4, hq0]
    have hdA : DifferentiableAt ℝ (fun y => Φ_col y α) (cylToStereo4 c q) :=
      (((coordCLM4 α).contDiff.comp_contDiffOn (hΦ_cd4.of_le (by norm_num))).contDiffAt
        (hopen_cyl.mem_nhds hsq)).differentiableAt one_ne_zero
    have hdT : DifferentiableAt ℝ (cylToStereo4 c) q :=
      ((hT_cd3.of_le (by norm_num)).contDiffAt (hopen_slab.mem_nhds hq_slab)).differentiableAt
        one_ne_zero
    have hpA : pderiv4 0 (fun w => Ψ_A w α) q =
        nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ) (cylToStereo4 c q) α := by
      dsimp [Ψ_A]
      rw [pderiv4_comp_shift (cylToStereo4_shift_basis0 c q) hdA hdT]
      exact (doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0).2.1 α
    have hdB : DifferentiableAt ℝ (fun w => Ψ_B w α) q :=
      (((coordCLM4 α).contDiff.comp_contDiffOn hΨB_cd3).contDiffAt
        (hS_open.mem_nhds hq)).differentiableAt (by norm_num)
    have hpB : pderiv4 0 (fun w => Ψ_B w α) q =
        (fderiv ℝ (cylToStereo4 c) (cylPhi0 b q) (cylPhi1 b q)) α := by
      refine pderiv4_eq_of_hasDerivAt hdB ?_
      have hq0_band : |(cylPhi0 b q) 2| < 1 := by simpa [cylPhi0] using hq_band
      have hd_c : DifferentiableAt ℝ (cylToStereo4 c) (cylPhi0 b q) :=
        ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
          (isOpen_cylBand4.mem_nhds hq0_band)).differentiableAt one_ne_zero
      have hray1 : HasDerivAt (fun s : ℝ => cylPhi0 b q + s • cylPhi1 b q) (cylPhi1 b q) 0 := by
        have h0 := ((hasDerivAt_id (0 : ℝ)).smul_const (cylPhi1 b q)).const_add (cylPhi0 b q)
        rw [one_smul] at h0; exact h0
      have hsq0_d : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2) 0 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s * s) 0 0 :=
          ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).congr_deriv (by dsimp only [id]; ring)
        have h2 : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by simpa only [sq] using h1
        exact (h2.const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
      have hray2 : HasDerivAt (fun s : ℝ => ((1 / 2 : ℝ) * s ^ 2) • cylPhi2 b q) 0 0 := by
        have h0 := hsq0_d.smul_const (cylPhi2 b q)
        rw [zero_smul] at h0; exact h0
      have hray : HasDerivAt
          (fun s : ℝ => (cylPhi0 b q + s • cylPhi1 b q) + ((1 / 2 : ℝ) * s ^ 2) • cylPhi2 b q)
          (cylPhi1 b q) 0 := (hray1.add hray2).congr_deriv (add_zero _)
      have h0_pt : (cylPhi0 b q + (0 : ℝ) • cylPhi1 b q) +
          ((1 / 2 : ℝ) * (0 : ℝ) ^ 2) • cylPhi2 b q = cylPhi0 b q := by simp
      have hdc' : HasFDerivAt (fun z => (cylToStereo4 c z) α)
          ((coordCLM4 α).comp (fderiv ℝ (cylToStereo4 c) (cylPhi0 b q)))
          ((cylPhi0 b q + (0 : ℝ) • cylPhi1 b q) + ((1 / 2 : ℝ) * (0 : ℝ) ^ 2) • cylPhi2 b q) := by
        rw [h0_pt]; exact (coordCLM4 α).hasFDerivAt.comp (cylPhi0 b q) hd_c.hasFDerivAt
      have hcomp := hdc'.comp_hasDerivAt (0 : ℝ) hray
      have hfn : (fun s : ℝ => Ψ_B (q + s • basisVec4 0) α) =
          fun s : ℝ => cylToStereo4 c ((cylPhi0 b q + s • cylPhi1 b q) +
            ((1 / 2 : ℝ) * s ^ 2) • cylPhi2 b q) α := by
        ext s
        have hpr : projH4 (q + s • basisVec4 0) = q := by
          ext i; fin_cases i <;>
            simp [projH4_zero, projH4_one, projH4_two, projH4_three, hq0, basisVec4_apply]
        dsimp [Ψ_B, cylPhiDeg2, cylPhiDeg1]
        rw [hpr]; simp [hq0, basisVec4_apply]
      rw [hfn]; exact hcomp
    rw [hpB, hpA, fderiv_cylToStereo4_cylPhi1_eq_nullSlicePhi1 b hb c hq_band hq0]
  -- Relate `h_B := pullbackSym2_4 Ψ_B g_K` to `pullbackSym2_4 (cylPhiDeg2 b) g_cyl`, and
  -- `h_A := pullbackSym2_4 Ψ_A g_K` to `M_P := jetDoubleNullMetric4 J_P`:
  let h_B : Sym2Field4 := pullbackSym2_4 Ψ_B g_K
  let h_A : Sym2Field4 := pullbackSym2_4 Ψ_A g_K
  let M_P : Sym2Field4 := jetDoubleNullMetric4 J_P
  have hMP_cd2 : ∀ i j : Fin 4, ContDiffOn ℝ 2 (fun w => M_P w i j) (cylSlab4 c) := by
    intro i j
    have hpb_cd : ContDiffOn ℝ 2
        (fun w => pullbackSym2_4 (cylToStereo4 c) (jetDoubleNullMetric4 J) w i j) (cylSlab4 c) :=
      contDiffOn_pullbackSym2_4_nat 2 hopen_slab hT_cd3 (mapsTo_cylToStereo4_cylH4_02 c)
        (fun μ ν => contDiffOn_jetDoubleNullMetric4 hJ_cd2 μ ν) i j
    exact hpb_cd.congr fun w hw => by
      rw [pullback_cylToStereo4_jetDoubleNullMetric4_eq c J (cylSlab4_sub_band c hw)]
  have hB_eval : ∀ q ∈ cylSlab4 c, q 0 = 0 →
      pderiv4 0 (fun w => h_B w 0 0) q = 0 ∧
      pderiv4 0 (fun w => h_B w 0 1) q = -4 * (J_C.Ω₀ q) ^ 2 * J_C.w1 q ∧
      pderiv4 0 (fun w => h_B w 0 2) q = 0 ∧
      pderiv4 0 (fun w => h_B w 0 3) q = 0 ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) q =
        2 * (J_C.g22 q * (J_C.b12 q) ^ 2 + J_C.g33 q * (J_C.b13 q) ^ 2) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 1 2)) q =
        -(J_C.g22 q * J_C.b22 q + 2 * (J_C.k22 q * J_C.b12 q + J_C.k23 q * J_C.b13 q)) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 1 3)) q =
        -(J_C.g33 q * J_C.b23 q + 2 * (J_C.k23 q * J_C.b12 q + J_C.k33 q * J_C.b13 q)) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 2 2)) q = J_C.h22 q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 2 3)) q = J_C.h23 q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_B w 3 3)) q = J_C.h33 q := by
    intro q hq hq0
    have hq_S : q ∈ S := hH_in_S q hq hq0
    have hev : ∀ i j : Fin 4,
        (fun w => h_B w i j) =ᶠ[𝓝 q] (fun w => pullbackSym2_4 (cylPhiDeg2 b) g_cyl w i j) ∧
        pderiv4 0 (fun w => h_B w i j) =ᶠ[𝓝 q]
          pderiv4 0 (fun w => pullbackSym2_4 (cylPhiDeg2 b) g_cyl w i j) := by
      intro i j
      have h0 : ∀ w ∈ S, h_B w i j = pullbackSym2_4 (cylPhiDeg2 b) g_cyl w i j := by
        intro w hw
        have hd_c : DifferentiableAt ℝ (cylToStereo4 c) (cylPhiDeg2 b w) :=
          ((contDiffOn_cylToStereo4 (n := (1 : WithTop ℕ∞)) c).contDiffAt
            (isOpen_cylBand4.mem_nhds hw.1.1.2)).differentiableAt one_ne_zero
        have hd_p2 : DifferentiableAt ℝ (cylPhiDeg2 b) w :=
          ((hΦ2_cd3.of_le (by norm_num)).contDiffAt (hopen_slab.mem_nhds hw.2.1)).differentiableAt
            one_ne_zero
        have hcomp := pullbackSym2_4_comp g_K hd_c hd_p2
        have hgk : pullbackSym2_4 (cylToStereo4 c) g_K (cylPhiDeg2 b w) = g_cyl (cylPhiDeg2 b w) :=
          pullback_cylToStereo4_eq c (kerrIngoingPolarData4 1 (unitKerrSpin b)) hw.1.1.2
        have h1 : pullbackSym2_4 (cylPhiDeg2 b) (pullbackSym2_4 (cylToStereo4 c) g_K) w =
            pullbackSym2_4 (cylPhiDeg2 b) g_cyl w := by
          unfold pullbackSym2_4 at hgk ⊢; rw [hgk]
        exact congr_fun (congr_fun (hcomp.trans h1) i) j
      refine ⟨Filter.eventually_of_mem (hS_open.mem_nhds hq_S) h0, ?_⟩
      filter_upwards [hS_open.mem_nhds hq_S] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hS_open.mem_nhds hu) h0) 0
    obtain ⟨e00, e01, e02, e03, e11, e12, e13, e22, e23, e33⟩ :=
      cylPhiDeg2_pullback_eval b hb c hq hq0
    exact ⟨(pderiv4_eq_of_eventuallyEq (hev 0 0).1 0).trans e00,
      (pderiv4_eq_of_eventuallyEq (hev 0 1).1 0).trans e01,
      (pderiv4_eq_of_eventuallyEq (hev 0 2).1 0).trans e02,
      (pderiv4_eq_of_eventuallyEq (hev 0 3).1 0).trans e03,
      (pderiv4_eq_of_eventuallyEq (hev 1 1).2 0).trans e11,
      (pderiv4_eq_of_eventuallyEq (hev 1 2).2 0).trans e12,
      (pderiv4_eq_of_eventuallyEq (hev 1 3).2 0).trans e13,
      (pderiv4_eq_of_eventuallyEq (hev 2 2).2 0).trans e22,
      (pderiv4_eq_of_eventuallyEq (hev 2 3).2 0).trans e23,
      (pderiv4_eq_of_eventuallyEq (hev 3 3).2 0).trans e33⟩
  have hA_vs_MP : ∀ q ∈ cylSlab4 c, q 0 = 0 → ∀ i j : Fin 4,
      pderiv4 0 (fun w => h_A w i j) q = pderiv4 0 (fun w => M_P w i j) q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) q =
        pderiv4 0 (pderiv4 0 (fun w => M_P w i j)) q := by
    intro q hq hq0 i j
    have hq_S : q ∈ S := hH_in_S q hq hq0
    have hsq : cylToStereo4 c q ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : (cylToStereo4 c q) 0 = 0 := by simp [cylToStereo4, hq0]
    let Ω₂ := {y ∈ cylH4 0 2 | Φ_col y ∈ kerrPositiveRadiusDomain4}
    have hΩ₂_open : IsOpen Ω₂ :=
      isOpen_inter_preimage_of_continuousOn hopen_cyl hS.isOpen_UK hΦ_cd4.continuousOn
    have hsq_Ω₂ : cylToStereo4 c q ∈ Ω₂ := ⟨hsq, hq_S.2.2⟩
    let H₁ := pullbackSym2_4 Φ_col g_K
    let H₂ := jetDoubleNullMetric4 J
    have hH₁_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₁ y α β) Ω₂ := fun α β =>
      contDiffOn_pullbackSym2_4_nat 2 hΩ₂_open
        ((hΦ_cd4.of_le (by norm_num)).mono fun _ hy => hy.1)
        (fun _ hy => hy.2) (fun a d => hS.gK_cd 2 a d) α β
    have hH₂_cd2 : ∀ α β : Fin 4, ContDiffOn ℝ 2 (fun y => H₂ y α β) Ω₂ := fun α β =>
      (contDiffOn_jetDoubleNullMetric4 hJ_cd2 α β).mono fun _ hy => hy.1
    have hosc := (doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0).2.2.2.2
    obtain ⟨_, hpb1, hpb2⟩ := pderiv4_zero_pullback_indep0 hopen_slab hΩ₂_open hT_cd3
      (cylToStereo4_shift_basis0 c) hJT_indep0 hH₁_cd2 hH₂_cd2 hq hsq_Ω₂
      hosc.1 hosc.2.1 hosc.2.2.1
    have h0A : ∀ w ∈ S, h_A w i j = pullbackSym2_4 (cylToStereo4 c) H₁ w i j := by
      intro w hw
      have hd_Φ : DifferentiableAt ℝ Φ_col (cylToStereo4 c w) :=
        ((hΦ_cd4.of_le (by norm_num)).contDiffAt
          (hopen_cyl.mem_nhds (mapsTo_cylToStereo4_cylH4_02 c hw.2.1))).differentiableAt one_ne_zero
      have hd_T : DifferentiableAt ℝ (cylToStereo4 c) w :=
        ((hT_cd3.of_le (by norm_num)).contDiffAt (hopen_slab.mem_nhds hw.2.1)).differentiableAt
          one_ne_zero
      exact congr_fun (congr_fun (pullbackSym2_4_comp g_K hd_Φ hd_T) i) j
    have h0M : ∀ w ∈ cylSlab4 c, pullbackSym2_4 (cylToStereo4 c) H₂ w i j = M_P w i j :=
      fun w hw => congr_fun (congr_fun
        (pullback_cylToStereo4_jetDoubleNullMetric4_eq c J (cylSlab4_sub_band c hw)) i) j
    have hevA1 : (fun w => h_A w i j) =ᶠ[𝓝 q]
        (fun w => pullbackSym2_4 (cylToStereo4 c) H₁ w i j) :=
      Filter.eventually_of_mem (hS_open.mem_nhds hq_S) h0A
    have hevA2 : pderiv4 0 (fun w => h_A w i j) =ᶠ[𝓝 q]
        pderiv4 0 (fun w => pullbackSym2_4 (cylToStereo4 c) H₁ w i j) := by
      filter_upwards [hS_open.mem_nhds hq_S] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hS_open.mem_nhds hu) h0A) 0
    have hevM1 : (fun w => pullbackSym2_4 (cylToStereo4 c) H₂ w i j) =ᶠ[𝓝 q]
        (fun w => M_P w i j) :=
      Filter.eventually_of_mem (hopen_slab.mem_nhds hq) h0M
    have hevM2 : pderiv4 0 (fun w => pullbackSym2_4 (cylToStereo4 c) H₂ w i j) =ᶠ[𝓝 q]
        pderiv4 0 (fun w => M_P w i j) := by
      filter_upwards [hopen_slab.mem_nhds hq] with u hu
      exact pderiv4_eq_of_eventuallyEq (Filter.eventually_of_mem (hopen_slab.mem_nhds hu) h0M) 0
    exact ⟨(pderiv4_eq_of_eventuallyEq hevA1 0).trans
        ((hpb1 i j).trans (pderiv4_eq_of_eventuallyEq hevM1 0)),
      (pderiv4_eq_of_eventuallyEq hevA2 0).trans
        ((hpb2 i j).trans (pderiv4_eq_of_eventuallyEq hevM2 0))⟩
  -- Evaluate the 10 `u`-derivatives of `M_P` (and hence `h_A`) at `{q ∈ cylSlab4 c | q 0 = 0}`:
  have hA_eval : ∀ q ∈ cylSlab4 c, q 0 = 0 →
      pderiv4 0 (fun w => h_A w 0 0) q = 0 ∧
      pderiv4 0 (fun w => h_A w 0 1) q = -4 * (J_C.Ω₀ q) ^ 2 * J_P.w1 q ∧
      pderiv4 0 (fun w => h_A w 0 2) q = 0 ∧
      pderiv4 0 (fun w => h_A w 0 3) q = 0 ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) q =
        2 * (J_C.g22 q * (J_C.b12 q) ^ 2 + J_C.g33 q * (J_C.b13 q) ^ 2) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 1 2)) q =
        -(J_C.g22 q * J_P.b22 q + 2 * (J_C.k22 q * J_C.b12 q + J_C.k23 q * J_C.b13 q)) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 1 3)) q =
        -(J_C.g33 q * J_P.b23 q + 2 * (J_C.k23 q * J_C.b12 q + J_C.k33 q * J_C.b13 q)) ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 2 2)) q = J_P.h22 q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 2 3)) q = J_P.h23 q ∧
      pderiv4 0 (pderiv4 0 (fun w => h_A w 3 3)) q = J_P.h33 q := by
    intro q hq hq0
    obtain ⟨eΩ, eg22, eg23, eg33, eb12, eb13, ek22, ek23, ek33⟩ := hst02 q hq
    have hg23_zero : J_P.g23 q = 0 := by rw [← eg23]; rfl
    have hpr_s : ∀ s : ℝ, projH4 (q + s • basisVec4 0) = q := by
      intro s; ext i; fin_cases i <;>
        simp [projH4_zero, projH4_one, projH4_two, projH4_three, hq0, basisVec4_apply]
    have hu_s : ∀ s : ℝ, (q + s • basisVec4 0) 0 = s := by
      intro s; simp [hq0, basisVec4_apply]
    have hb32_q : J_P.b32 q = 0 := by simp [J_P, J, cylPullbackJetData4, cylPullVec2, doubleNullCubicCollarJet4]
    have hb33_q : J_P.b33 q = 0 := by simp [J_P, J, cylPullbackJetData4, cylPullVec3, doubleNullCubicCollarJet4]
    have htau3_q : J_P.tau3 q = 0 := by simp [J_P, J, cylPullbackJetData4, doubleNullCubicCollarJet4]
    have hj_b2 : HasJet2At (fun s => jetBeta2 J_P (q + s • basisVec4 0))
        0 (J_P.b12 q) (J_P.b22 q) := by
      have hfn : (fun s => jetBeta2 J_P (q + s • basisVec4 0)) =
          fun s => s * J_P.b12 q + (1 / 2 : ℝ) * s ^ 2 * J_P.b22 q := by
        ext s; simp [jetBeta2, hpr_s, hu_s, hb32_q]
      rw [hfn]; exact HasJet2At.quad0 _ _
    have hj_b3 : HasJet2At (fun s => jetBeta3 J_P (q + s • basisVec4 0))
        0 (J_P.b13 q) (J_P.b23 q) := by
      have hfn : (fun s => jetBeta3 J_P (q + s • basisVec4 0)) =
          fun s => s * J_P.b13 q + (1 / 2 : ℝ) * s ^ 2 * J_P.b23 q := by
        ext s; simp [jetBeta3, hpr_s, hu_s, hb33_q]
      rw [hfn]; exact HasJet2At.quad0 _ _
    have hj_g22 : HasJet2At (fun s => jetGamma22 J_P (q + s • basisVec4 0))
        (J_P.g22 q) (J_P.k22 q) (J_P.h22 q) := by
      have hfn : (fun s => jetGamma22 J_P (q + s • basisVec4 0)) =
          fun s => J_P.g22 q + s * J_P.k22 q + (1 / 2 : ℝ) * s ^ 2 * J_P.h22 q := by
        ext s; simp [jetGamma22, hpr_s, hu_s, htau3_q]
      rw [hfn]; exact HasJet2At.quad _ _ _
    have hj_g23 : HasJet2At (fun s => jetGamma23 J_P (q + s • basisVec4 0))
        (J_P.g23 q) (J_P.k23 q) (J_P.h23 q) := by
      have hfn : (fun s => jetGamma23 J_P (q + s • basisVec4 0)) =
          fun s => J_P.g23 q + s * J_P.k23 q + (1 / 2 : ℝ) * s ^ 2 * J_P.h23 q := by
        ext s; simp [jetGamma23, hpr_s, hu_s, htau3_q]
      rw [hfn]; exact HasJet2At.quad _ _ _
    have hj_g33 : HasJet2At (fun s => jetGamma33 J_P (q + s • basisVec4 0))
        (J_P.g33 q) (J_P.k33 q) (J_P.h33 q) := by
      have hfn : (fun s => jetGamma33 J_P (q + s • basisVec4 0)) =
          fun s => J_P.g33 q + s * J_P.k33 q + (1 / 2 : ℝ) * s ^ 2 * J_P.h33 q := by
        ext s; simp [jetGamma33, hpr_s, hu_s, htau3_q]
      rw [hfn]; exact HasJet2At.quad _ _ _
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [(hA_vs_MP q hq hq0 0 0).1]
      have hj0 : HasJet2At (fun s : ℝ => M_P (q + s • basisVec4 0) 0 0) 0 0 0 := HasJet2At.const 0
      exact pderiv4_one_of_hasJet2At hopen_slab (hMP_cd2 0 0) hq hj0
    · rw [(hA_vs_MP q hq hq0 0 1).1]
      have hd01 : DifferentiableAt ℝ (fun w => M_P w 0 1) q :=
        ((hMP_cd2 0 1).contDiffAt (hopen_slab.mem_nhds hq)).differentiableAt (by norm_num)
      refine pderiv4_eq_of_hasDerivAt hd01 ?_
      have hfn : (fun s : ℝ => M_P (q + s • basisVec4 0) 0 1) =
          fun s : ℝ => -2 * (J_P.Ω₀ q) ^ 2 *
            Real.exp (2 * (s * J_P.w1 q + (1 / 2 : ℝ) * s ^ 2 * J_P.w2 q)) := by
        ext s
        dsimp [M_P, jetDoubleNullMetric4, doubleNullMetric4, jetOmega4]
        rw [hpr_s]
        simp only [hq0, basisVec4_apply, Fin.isValue, ↓reduceIte, zero_add, mul_one, mul_pow,
          ← Real.exp_nat_mul]
        ring_nf
      rw [hfn]
      have hexp : HasDerivAt
          (fun s : ℝ => Real.exp (2 * (s * J_P.w1 q + (1 / 2 : ℝ) * s ^ 2 * J_P.w2 q)))
          (2 * J_P.w1 q) 0 := by
        have h1 : HasDerivAt (fun s : ℝ => s * J_P.w1 q) (1 * J_P.w1 q) 0 :=
          (hasDerivAt_id (0 : ℝ)).mul_const (J_P.w1 q)
        have hsq : HasDerivAt (fun s : ℝ => s ^ 2) 0 0 := by
          have h0 : HasDerivAt (fun s : ℝ => s * s) 0 0 :=
            ((hasDerivAt_id (0 : ℝ)).fun_mul (hasDerivAt_id (0 : ℝ))).congr_deriv
              (by dsimp only [id]; ring)
          simpa only [sq] using h0
        have h2 : HasDerivAt (fun s : ℝ => (1 / 2 : ℝ) * s ^ 2 * J_P.w2 q) 0 0 :=
          ((hsq.const_mul (1 / 2 : ℝ)).mul_const (J_P.w2 q)).congr_deriv (by ring)
        exact (((h1.fun_add h2).const_mul 2).exp).congr_deriv (by simp)
      exact (hexp.const_mul (-2 * (J_P.Ω₀ q) ^ 2)).congr_deriv (by rw [← eΩ]; ring)
    · rw [(hA_vs_MP q hq hq0 0 2).1]
      have hj0 : HasJet2At (fun s => M_P (q + s • basisVec4 0) 0 2) 0 0 0 := HasJet2At.const 0
      exact pderiv4_one_of_hasJet2At hopen_slab (hMP_cd2 0 2) hq hj0
    · rw [(hA_vs_MP q hq hq0 0 3).1]
      have hj0 : HasJet2At (fun s => M_P (q + s • basisVec4 0) 0 3) 0 0 0 := HasJet2At.const 0
      exact pderiv4_one_of_hasJet2At hopen_slab (hMP_cd2 0 3) hq hj0
    · rw [(hA_vs_MP q hq hq0 1 1).2]
      have hj11 := ((hj_g22.mul hj_b2.sq).add
        (((hj_g23.const_mul 2).mul hj_b2).mul hj_b3)).add (hj_g33.mul hj_b3.sq)
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 1 1) _ _ _ at hj11
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 1 1) hq hj11,
        hg23_zero, ← eg22, ← eg33, ← eb12, ← eb13]; ring
    · rw [(hA_vs_MP q hq hq0 1 2).2]
      have hj12 := ((hj_g22.mul hj_b2).add (hj_g23.mul hj_b3)).neg
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 1 2) _ _ _ at hj12
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 1 2) hq hj12,
        hg23_zero, ← eg22, ← ek22, ← ek23, ← eb12, ← eb13]; ring
    · rw [(hA_vs_MP q hq hq0 1 3).2]
      have hj13 := ((hj_g23.mul hj_b2).add (hj_g33.mul hj_b3)).neg
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 1 3) _ _ _ at hj13
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 1 3) hq hj13,
        hg23_zero, ← eg33, ← ek23, ← ek33, ← eb12, ← eb13]; ring
    · rw [(hA_vs_MP q hq hq0 2 2).2]
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 2 2) _ _ _ at hj_g22
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 2 2) hq hj_g22]
    · rw [(hA_vs_MP q hq hq0 2 3).2]
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 2 3) _ _ _ at hj_g23
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 2 3) hq hj_g23]
    · rw [(hA_vs_MP q hq hq0 3 3).2]
      change HasJet2At (fun s => M_P (q + s • basisVec4 0) 3 3) _ _ _ at hj_g33
      rw [pderiv4_two_of_hasJet2At hopen_slab (hMP_cd2 3 3) hq hj_g33]
  -- Explicit formula for `Δ₂ q := ∂_0^2 Ψ_B q - ∂_0^2 Ψ_A q` at every `q ∈ cylSlab4 c` (`q 0 = 0`):
  let Δ₂ : Vec4 → Vec4 := fun w =>
    WithLp.toLp 2 fun α =>
      pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
        pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w
  have hΔ₂_cd1 : ∀ α : Fin 4, ContDiffOn ℝ 1 (fun w => Δ₂ w α) S := fun α => by
    have hB3 : ContDiffOn ℝ 3 (fun w => Ψ_B w α) S :=
      (coordCLM4 α).contDiff.comp_contDiffOn hΨB_cd3
    have hA3 : ContDiffOn ℝ 3 (fun w => Ψ_A w α) S :=
      (coordCLM4 α).contDiff.comp_contDiffOn hΨA_cd3
    exact (contDiffOn_pderiv4_of_open 1 0 hS_open
      (contDiffOn_pderiv4_of_open 2 0 hS_open hB3)).sub
      (contDiffOn_pderiv4_of_open 1 0 hS_open
        (contDiffOn_pderiv4_of_open 2 0 hS_open hA3))
  let Φ₁_vec : Vec4 → Vec4 := nullSlicePhi1 g_K Φ₀ (collarOmega0 1 κ)
  have hVA_at_H : ∀ q ∈ cylSlab4 c, q 0 = 0 →
      let sq := cylToStereo4 c q
      Ψ_A q = Φ₀ sq ∧
      (∀ α : Fin 4, pderiv4 0 (fun w => Ψ_A w α) q = Φ₁_vec sq α) ∧
      (∀ α : Fin 4, pderiv4 1 (fun w => Ψ_A w α) q = sliceTangentVec4 Φ₀ 1 sq α) ∧
      (∀ α : Fin 4, pderiv4 2 (fun w => Ψ_A w α) q =
        cylJac22 c q * sliceTangentVec4 Φ₀ 2 sq α +
          cylJac32 c q * sliceTangentVec4 Φ₀ 3 sq α) ∧
      (∀ α : Fin 4, pderiv4 3 (fun w => Ψ_A w α) q =
        cylJac23 c q * sliceTangentVec4 Φ₀ 2 sq α +
          cylJac33 c q * sliceTangentVec4 Φ₀ 3 sq α) := by
    intro q hq hq0 sq
    have hq_band : |q 2| < 1 := cylSlab4_sub_band c hq
    have hsq : sq ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : sq 0 = 0 := by simp [sq, cylToStereo4, hq0]
    have hosc := doubleNullCubicCollar_osculation_at hS hw1 hw2 hsq hsq0
    have hdΦ : ∀ α : Fin 4, DifferentiableAt ℝ (fun y => Φ_col y α) sq := fun α =>
      (((coordCLM4 α).contDiff.comp_contDiffOn (hΦ_cd4.of_le (by norm_num))).contDiffAt
        (hopen_cyl.mem_nhds hsq)).differentiableAt one_ne_zero
    have hdT : DifferentiableAt ℝ (cylToStereo4 c) q :=
      ((hT_cd3.of_le (by norm_num)).contDiffAt (hopen_slab.mem_nhds hq)).differentiableAt
        one_ne_zero
    have hjac : jacobianMat4 (cylToStereo4 c) q =
        !![1, 0, 0, 0;
           0, 1, 0, 0;
           0, 0, cylJac22 c q, cylJac23 c q;
           0, 0, cylJac32 c q, cylJac33 c q] := by
      simpa [cylJac22, cylJac23, cylJac32, cylJac33, cylDrho, cylRho] using
        jacobianMat4_cylToStereo4 c hq_band
    refine ⟨hosc.1, fun α => ?_, fun α => ?_, fun α => ?_, fun α => ?_⟩
    · dsimp [Ψ_A]
      rw [pderiv4_comp_shift (cylToStereo4_shift_basis0 c q) (hdΦ α) hdT]
      exact hosc.2.1 α
    · dsimp [Ψ_A]
      rw [pderiv4_comp_shift (cylToStereo4_shift_basis1 c q) (hdΦ α) hdT]
      exact hosc.2.2.1 1 (by decide) α
    · dsimp [Ψ_A]
      rw [pderiv4_comp_vec4 (hdΦ α) hdT 2, hjac, Fin.sum_univ_four]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, zero_add]
      rw [hosc.2.2.1 2 (by decide) α, hosc.2.2.1 3 (by decide) α]; ring
    · dsimp [Ψ_A]
      rw [pderiv4_comp_vec4 (hdΦ α) hdT 3, hjac, Fin.sum_univ_four]
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        mul_zero, add_zero, zero_add]
      rw [hosc.2.2.1 2 (by decide) α, hosc.2.2.1 3 (by decide) α]; ring
  have hΔ₂_on_H : ∀ q ∈ cylSlab4 c, q 0 = 0 →
      Δ₂ q = (2 * (J_C.w1 q - J_P.w1 q)) • Φ₁_vec (cylToStereo4 c q) := by
    intro q hq hq0
    have hq_S : q ∈ S := hH_in_S q hq hq0
    have hq_band : |q 2| < 1 := cylSlab4_sub_band c hq
    let sq := cylToStereo4 c q
    have hsq : sq ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : sq 0 = 0 := by simp [sq, cylToStereo4, hq0]
    have hpsq : projH4 sq = sq := projH4_eq_self hsq0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS.isOpen_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      h0_on_H h1_on_H hq_S hq0
    dsimp only at hdiff
    obtain ⟨b00, b01, b02, b03, _⟩ := hB_eval q hq hq0
    obtain ⟨a00, a01, a02, a03, _⟩ := hA_eval q hq hq0
    obtain ⟨hΨA_q, hVA0, hVA1, hVA2, hVA3⟩ := hVA_at_H q hq hq0
    have hsym_sq : (g_K (Φ₀ (projH4 sq))).IsSymm := by
      rw [hpsq]; exact hS.gK_symm _ (hS.Φ₀_maps hsq)
    -- 4 pairings of `Δ₂ q` at `sq`:
    have hp0 : slicePair4 g_K Φ₀ sq (Δ₂ q) (Φ₁_vec sq) = 0 := by
      have h00 := hdiff.2.2.2.1
      change pderiv4 0 (fun w => h_B w 0 0) q - pderiv4 0 (fun w => h_A w 0 0) q = _ at h00
      rw [b00, a00, sub_self, hΨA_q] at h00
      have hv0 : (WithLp.toLp 2 fun α => pderiv4 0 (fun w => Ψ_A w α) q) = Φ₁_vec sq := by
        ext α; exact hVA0 α
      rw [hv0] at h00
      unfold slicePair4; rw [hpsq]
      linarith
    have hp1 : slicePair4 g_K Φ₀ sq (Δ₂ q) (sliceTangentVec4 Φ₀ 1 sq) =
        -4 * (collarOmega0 1 κ (projH4 sq)) ^ 2 * (J_C.w1 q - J_P.w1 q) := by
      have h01 := hdiff.2.2.2.2.1 1 (by decide)
      change pderiv4 0 (fun w => h_B w 0 1) q - pderiv4 0 (fun w => h_A w 0 1) q = _ at h01
      have hΩ_eq : J_C.Ω₀ q = collarOmega0 1 κ (projH4 sq) := by
        rw [(hst02 q hq).1]; rfl
      rw [b01, a01, hΩ_eq, hΨA_q] at h01
      have hv1 : (WithLp.toLp 2 fun α => pderiv4 1 (fun w => Ψ_A w α) q) =
          sliceTangentVec4 Φ₀ 1 sq := by ext α; exact hVA1 α
      rw [hv1] at h01
      unfold slicePair4
      dsimp only [g_K, Φ₀, Δ₂, sq] at h01 ⊢
      rw [hpsq] at h01 ⊢
      linarith
    let VA2 : Vec4 := WithLp.toLp 2 fun α => pderiv4 2 (fun w => Ψ_A w α) q
    let VA3 : Vec4 := WithLp.toLp 2 fun α => pderiv4 3 (fun w => Ψ_A w α) q
    have hp_VA2 : slicePair4 g_K Φ₀ sq (Δ₂ q) VA2 = 0 := by
      have h02 := hdiff.2.2.2.2.1 2 (by decide)
      change pderiv4 0 (fun w => h_B w 0 2) q - pderiv4 0 (fun w => h_A w 0 2) q = _ at h02
      rw [b02, a02, sub_self, hΨA_q] at h02
      unfold slicePair4; rw [hpsq]; exact h02.symm
    have hp_VA3 : slicePair4 g_K Φ₀ sq (Δ₂ q) VA3 = 0 := by
      have h03 := hdiff.2.2.2.2.1 3 (by decide)
      change pderiv4 0 (fun w => h_B w 0 3) q - pderiv4 0 (fun w => h_A w 0 3) q = _ at h03
      rw [b03, a03, sub_self, hΨA_q] at h03
      unfold slicePair4; rw [hpsq]; exact h03.symm
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hq_band
    have hV2_inv : sliceTangentVec4 Φ₀ 2 sq =
        cylInvJac22 c q • VA2 + cylInvJac32 c q • VA3 := by
      ext α
      simp only [VA2, VA3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        hVA2 α, hVA3 α]
      linear_combination -(sliceTangentVec4 Φ₀ 2 sq α) * m1 - (sliceTangentVec4 Φ₀ 3 sq α) * m3
    have hV3_inv : sliceTangentVec4 Φ₀ 3 sq =
        cylInvJac23 c q • VA2 + cylInvJac33 c q • VA3 := by
      ext α
      simp only [VA2, VA3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        hVA2 α, hVA3 α]
      linear_combination -(sliceTangentVec4 Φ₀ 2 sq α) * m2 - (sliceTangentVec4 Φ₀ 3 sq α) * m4
    have hp2 : slicePair4 g_K Φ₀ sq (Δ₂ q) (sliceTangentVec4 Φ₀ 2 sq) = 0 := by
      rw [hV2_inv, slicePair4_add_right hsym_sq, slicePair4_smul_right hsym_sq,
        slicePair4_smul_right hsym_sq, hp_VA2, hp_VA3]; ring
    have hp3 : slicePair4 g_K Φ₀ sq (Δ₂ q) (sliceTangentVec4 Φ₀ 3 sq) = 0 := by
      rw [hV3_inv, slicePair4_add_right hsym_sq, slicePair4_smul_right hsym_sq,
        slicePair4_smul_right hsym_sq, hp_VA2, hp_VA3]; ring
    obtain ⟨hΦ00, hΦ01, hΦ02, hΦ03⟩ :=
      nullSlicePhi1_pairings hsym_sq (collarOmega0_pos 1 κ _).ne'
        (hS.null_11 sq hsq) (hS.null_12 sq hsq) (hS.null_13 sq hsq)
        (hS.det0_pos sq hsq).ne' (hS.cr_pos sq hsq).ne'
    let Z : Vec4 := Δ₂ q - (2 * (J_C.w1 q - J_P.w1 q)) • Φ₁_vec sq
    have hZ : Z = 0 := eq_zero_of_slicePair4_zero hsym_sq
      (by rw [hpsq]; exact hS.gK_det _ (hS.Φ₀_maps hsq))
      (collarOmega0_pos 1 κ _).ne'
      (hS.null_11 sq hsq) (hS.null_12 sq hsq) (hS.null_13 sq hsq)
      (hS.det0_pos sq hsq).ne' (hS.cr_pos sq hsq).ne'
      (by dsimp [Z]; rw [slicePair4_sub_left, slicePair4_smul_left, hp0, hΦ00]; ring)
      (by dsimp [Z]; rw [slicePair4_sub_left, slicePair4_smul_left, hp1, hΦ01]; ring)
      (by dsimp [Z]; rw [slicePair4_sub_left, slicePair4_smul_left, hp2, hΦ02]; ring)
      (by dsimp [Z]; rw [slicePair4_sub_left, slicePair4_smul_left, hp3, hΦ03]; ring)
    exact sub_eq_zero.mp hZ
  -- Now prove both parts of the conjunction:
  constructor
  · -- Part 1: `pderiv4 1 J.w1 (cylToStereo4 c q) = unitKerrKappa b * J_C.w1 q`
    intro q hq hq0
    have hq_S : q ∈ S := hH_in_S q hq hq0
    let sq := cylToStereo4 c q
    have hsq : sq ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hq
    have hsq0 : sq 0 = 0 := by simp [sq, cylToStereo4, hq0]
    have hpsq : projH4 sq = sq := projH4_eq_self hsq0
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS.isOpen_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      h0_on_H h1_on_H hq_S hq0
    dsimp only at hdiff
    have h11_id := hdiff.2.2.2.2.2 1 1 (by decide) (by decide)
    have h11_zero : pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) q -
        pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) q = 0 := by
      rw [(hB_eval q hq hq0).2.2.2.2.1, (hA_eval q hq hq0).2.2.2.2.1, sub_self]
    change pderiv4 0 (pderiv4 0 (fun w => h_B w 1 1)) q -
      pderiv4 0 (pderiv4 0 (fun w => h_A w 1 1)) q = _ at h11_id
    rw [h11_zero] at h11_id
    obtain ⟨hΨA_q, _, hVA1, _, _⟩ := hVA_at_H q hq hq0
    -- Global `C^1` vector field `W_glob` on `cylH4 0 2` agreeing with `Δ₂ (q + t • e_1)` along `sq + t • e_1`:
    let c₀ : ℝ := cylKerrW1_1D b (q 2)
    let W_glob : Vec4 → Vec4 := fun u =>
      (2 * (Real.exp (unitKerrKappa b * (u 1 - 1)) * c₀ - J.w1 u)) • Φ₁_vec u
    have hΦ1_cd1 : ContDiffOn ℝ 1 Φ₁_vec (cylH4 0 2) :=
      contDiffOn_nullSlicePhi1 1 (hS.gK_cd 1) hS.Φ₀_proj (hS.Φ₀_cd 2) hS.Φ₀_maps
        (contDiff_collarOmega0 1 κ).contDiffOn (fun u _ => (collarOmega0_pos 1 κ u).ne')
        (fun u hu => (hS.det0_pos u hu).ne') (fun u hu => (hS.cr_pos u hu).ne')
    have hW_cd1 : ContDiffOn ℝ 1 W_glob (cylH4 0 2) := by
      have hexp_cd : ContDiffOn ℝ 1 (fun u : Vec4 => Real.exp (unitKerrKappa b * (u 1 - 1)) * c₀)
          (cylH4 0 2) :=
        (Real.contDiff_exp.comp_contDiffOn
          (contDiffOn_const.mul ((contDiffOn_coord4 1 _).sub contDiffOn_const))).mul
          contDiffOn_const
      have hsc_cd : ContDiffOn ℝ 1
          (fun u : Vec4 => 2 * (Real.exp (unitKerrKappa b * (u 1 - 1)) * c₀ - J.w1 u))
          (cylH4 0 2) :=
        contDiffOn_const.mul (hexp_cd.sub (hJ_cd4.hw1.of_le (by norm_num)))
      exact hsc_cd.smul hΦ1_cd1
    have hW_sq : W_glob sq = Δ₂ q := by
      rw [hΔ₂_on_H q hq hq0]
      dsimp [W_glob, c₀, J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, kerrExpWeight, sq,
        cylToStereo4]
      rw [one_mul]
    have hp1_W : ∀ α : Fin 4,
        pderiv4 1 (fun u => W_glob u α) sq = pderiv4 1 (fun w => Δ₂ w α) q := by
      intro α
      have hdW : DifferentiableAt ℝ (fun u => W_glob u α) sq :=
        (((coordCLM4 α).contDiff.comp_contDiffOn hW_cd1).contDiffAt
          (hopen_cyl.mem_nhds hsq)).differentiableAt one_ne_zero
      have hdΔ : DifferentiableAt ℝ (fun w => Δ₂ w α) q :=
        ((hΔ₂_cd1 α).contDiffAt (hS_open.mem_nhds hq_S)).differentiableAt one_ne_zero
      have hline : (fun t : ℝ => W_glob (sq + t • basisVec4 1) α) =ᶠ[𝓝 (0 : ℝ)]
          fun t : ℝ => Δ₂ (q + t • basisVec4 1) α := by
        filter_upwards [eventually_ray_mem_open4 hopen_slab hq 1] with t ht
        have ht0 : (q + t • basisVec4 1) 0 = 0 := by simp [hq0, basisVec4_apply]
        rw [hΔ₂_on_H _ ht ht0, ← cylToStereo4_shift_basis1 c q t]
        dsimp [W_glob, c₀, J_C, J_P, cylUnitKerrVacJet, cylPullbackJetData4, kerrExpWeight, sq]
        simp [cylToStereo4, basisVec4_apply]
      exact pderiv4_eq_of_hasDerivAt hdW ((hasDerivAt_ray4 hdΔ 1).congr_of_eventuallyEq hline)
    have hcov := covAccel1_pairing_identity4 (κ := κ) hS.isOpen_UK
      (fun α β => hS.gK_cd 1 α β) hS.gK_symm hS.gK_det hS.Φ₀_proj
      (hS.Φ₀_cd 2) hS.Φ₀_maps hW_cd1 hsq hsq0 (hS.covAccel sq hsq hsq0)
    dsimp only at hcov
    let f_W : Vec4 → ℝ := fun u => slicePair4 g_K Φ₀ u (W_glob u) (sliceTangentVec4 Φ₀ 1 u)
    have hsum_zero :
        (∑ μ : Fin 4, ∑ α : Fin 4, ∑ β : Fin 4,
          pderiv4 μ (fun z => g_K z α β) (Φ₀ sq) * W_glob sq μ *
            sliceTangentVec4 Φ₀ 1 sq α * sliceTangentVec4 Φ₀ 1 sq β) +
        2 * (∑ α : Fin 4, ∑ β : Fin 4,
          g_K (Φ₀ sq) α β * pderiv4 1 (fun u => W_glob u α) sq *
            sliceTangentVec4 Φ₀ 1 sq β) = 0 := by
      have hsym_q : (g_K (Φ₀ sq)).IsSymm := hS.gK_symm _ (hS.Φ₀_maps hsq)
      have hsw : (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ sq) α β *
              (pderiv4 1 (fun w => Δ₂ w α) q * sliceTangentVec4 Φ₀ 1 sq β +
               sliceTangentVec4 Φ₀ 1 sq α * pderiv4 1 (fun w => Δ₂ w β) q)) =
          2 * (∑ α : Fin 4, ∑ β : Fin 4,
            g_K (Φ₀ sq) α β * pderiv4 1 (fun w => Δ₂ w α) q *
              sliceTangentVec4 Φ₀ 1 sq β) := by
        have h2 : (∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ sq) α β * (sliceTangentVec4 Φ₀ 1 sq α * pderiv4 1 (fun w => Δ₂ w β) q)) =
            ∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ sq) α β * pderiv4 1 (fun w => Δ₂ w α) q * sliceTangentVec4 Φ₀ 1 sq β := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
          rw [hsym_q.apply β α]; ring
        calc _ = (∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ sq) α β * (pderiv4 1 (fun w => Δ₂ w α) q * sliceTangentVec4 Φ₀ 1 sq β)) +
            (∑ α : Fin 4, ∑ β : Fin 4,
              g_K (Φ₀ sq) α β * (sliceTangentVec4 Φ₀ 1 sq α * pderiv4 1 (fun w => Δ₂ w β) q)) := by
              simp only [mul_add, Finset.sum_add_distrib]
          _ = _ := by rw [h2]; simp only [two_mul, mul_assoc]
      simp only [hW_sq, hp1_W]
      rw [← hsw]
      rw [hΨA_q] at h11_id
      refine Eq.symm ?_
      convert h11_id using 2
      · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun α _ =>
          Finset.sum_congr rfl fun β _ => ?_
        rw [hVA1 α, hVA1 β]
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hVA1 α, hVA1 β]
    rw [hcov] at hsum_zero
    have hf_ode_sq : pderiv4 1 f_W sq = κ * f_W sq := by linarith
    -- Differentiate `t ↦ Real.exp (-κ * (sq 1 + t - 1)) * f_W (sq + t • e_1)` at `t = 0` in two ways:
    have hf_cd1 : ContDiffOn ℝ 1 f_W (cylH4 0 2) := by
      have hV1_cd1 : ContDiffOn ℝ 1 (sliceTangentVec4 Φ₀ 1) (cylH4 0 2) :=
        contDiffOn_sliceTangentVec4 (hS.Φ₀_cd 2) 1
      have hΦ₀p_cd1 : ContDiffOn ℝ 1 (fun u => Φ₀ (projH4 u)) (cylH4 0 2) :=
        (hS.Φ₀_cd 1).comp contDiff_projH4.contDiffOn fun _ hu => projH4_mem_cylH4.mpr hu
      have hΦ₀p_maps : MapsTo (fun u => Φ₀ (projH4 u)) (cylH4 0 2) kerrPositiveRadiusDomain4 :=
        fun u hu => by
          change horizonSlicePhi0 1 (unitKerrSpin b) 1 (projH4 u) ∈ kerrPositiveRadiusDomain4
          rw [hS.Φ₀_proj]; exact hS.Φ₀_maps hu
      exact contDiffOn_slicePair4 (hS.gK_cd 1) hΦ₀p_cd1 hΦ₀p_maps hW_cd1 hV1_cd1
    have hdf_sq : DifferentiableAt ℝ f_W sq :=
      (hf_cd1.contDiffAt (hopen_cyl.mem_nhds hsq)).differentiableAt one_ne_zero
    have hdw1_sq : DifferentiableAt ℝ J.w1 sq :=
      ((hJ_cd4.hw1.of_le (by norm_num)).contDiffAt (hopen_cyl.mem_nhds hsq)).differentiableAt
        one_ne_zero
    have hlhs : HasDerivAt
        (fun t : ℝ => Real.exp (-κ * (sq 1 + t - 1)) * f_W (sq + t • basisVec4 1)) 0 0 := by
      have he1 : HasDerivAt (fun t : ℝ => Real.exp (-κ * (sq 1 + t - 1)))
          ((-κ) * Real.exp (-κ * (sq 1 - 1))) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => -κ * (sq 1 + t - 1)) (-κ) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).const_add (sq 1)).sub_const 1).const_mul (-κ)).congr_deriv
            (by ring)
        have hex0 : Real.exp (-κ * (sq 1 + 0 - 1)) = Real.exp (-κ * (sq 1 - 1)) := by rw [add_zero]
        exact hlin.exp.congr_deriv (by rw [hex0]; ring)
      have hdf0 := hasDerivAt_ray4 hdf_sq 1
      have hpt0 : sq + (0 : ℝ) • basisVec4 1 = sq := by simp
      have hex0' : Real.exp (-κ * (sq 1 + 0 - 1)) = Real.exp (-κ * (sq 1 - 1)) := by rw [add_zero]
      exact (he1.fun_mul hdf0).congr_deriv (by rw [hpt0, hex0', hf_ode_sq]; ring)
    have hev_prod : (fun t : ℝ => Real.exp (-κ * (sq 1 + t - 1)) * f_W (sq + t • basisVec4 1))
        =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => -4 * (Real.exp (unitKerrKappa b * (sq 1 + t - 1)) * c₀ -
          J.w1 (sq + t • basisVec4 1)) := by
      filter_upwards [eventually_ray_mem_open4 hopen_cyl hsq 1] with t ht
      have hsym_t : (g_K (Φ₀ (projH4 (sq + t • basisVec4 1)))).IsSymm :=
        hS.gK_symm _ (by
          change horizonSlicePhi0 1 (unitKerrSpin b) 1 (projH4 (sq + t • basisVec4 1)) ∈ _
          rw [hS.Φ₀_proj]; exact hS.Φ₀_maps ht)
      obtain ⟨_, hΦ01_t, _, _⟩ :=
        nullSlicePhi1_pairings hsym_t (collarOmega0_pos 1 κ _).ne'
          (hS.null_11 _ ht) (hS.null_12 _ ht) (hS.null_13 _ ht)
          (hS.det0_pos _ ht).ne' (hS.cr_pos _ ht).ne'
      dsimp only [f_W, W_glob]
      rw [slicePair4_smul_left, hΦ01_t]
      have hΩ_t : (collarOmega0 1 κ (projH4 (sq + t • basisVec4 1))) ^ 2 =
          Real.exp (κ * (sq 1 + t - 1)) := by
        dsimp [collarOmega0]
        rw [← Real.exp_nat_mul]; congr 1
        simp only [projH4_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply,
          Fin.isValue, ↓reduceIte, mul_one]; ring
      rw [hΩ_t]
      have hsqt1 : (sq + t • basisVec4 1) 1 = sq 1 + t := by
        simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, basisVec4_apply]
      rw [hsqt1]
      have hexp_cancel : Real.exp (-κ * (sq 1 + t - 1)) * Real.exp (κ * (sq 1 + t - 1)) = 1 := by
        rw [← Real.exp_add]; simp
      linear_combination -4 * (Real.exp (unitKerrKappa b * (sq 1 + t - 1)) * c₀ -
        J.w1 (sq + t • basisVec4 1)) * hexp_cancel
    have hrhs : HasDerivAt
        (fun t : ℝ => -4 * (Real.exp (unitKerrKappa b * (sq 1 + t - 1)) * c₀ -
          J.w1 (sq + t • basisVec4 1)))
        (-4 * (unitKerrKappa b * Real.exp (unitKerrKappa b * (sq 1 - 1)) * c₀ -
          pderiv4 1 J.w1 sq)) 0 := by
      have he2 : HasDerivAt (fun t : ℝ => Real.exp (unitKerrKappa b * (sq 1 + t - 1)) * c₀)
          (unitKerrKappa b * Real.exp (unitKerrKappa b * (sq 1 - 1)) * c₀) 0 := by
        have hlin : HasDerivAt (fun t : ℝ => unitKerrKappa b * (sq 1 + t - 1))
            (unitKerrKappa b) 0 :=
          ((((hasDerivAt_id (0 : ℝ)).const_add (sq 1)).sub_const 1).const_mul
            (unitKerrKappa b)).congr_deriv (by ring)
        have hex0 : Real.exp (unitKerrKappa b * (sq 1 + 0 - 1)) =
            Real.exp (unitKerrKappa b * (sq 1 - 1)) := by rw [add_zero]
        exact (hlin.exp.mul_const c₀).congr_deriv (by rw [hex0]; ring)
      exact ((he2.fun_sub (hasDerivAt_ray4 hdw1_sq 1)).const_mul (-4)).congr_deriv (by ring)
    have hzero_eq : 0 = -4 * (unitKerrKappa b * Real.exp (unitKerrKappa b * (sq 1 - 1)) * c₀ -
        pderiv4 1 J.w1 sq) :=
      hlhs.unique (hrhs.congr_of_eventuallyEq hev_prod)
    have hsq1 : sq 1 = q 1 := by simp [sq, cylToStereo4]
    rw [hsq1] at hzero_eq
    dsimp [J_C, cylUnitKerrVacJet, kerrExpWeight, c₀]
    have hex1 : Real.exp (1 * unitKerrKappa b * (q 1 - 1)) =
        Real.exp (unitKerrKappa b * (q 1 - 1)) := by rw [one_mul]
    rw [hex1]
    linarith
  · -- Part 2: When `J_P.w1 = J_C.w1` on `{q ∈ cylSlab4 c | q 0 = 0}`, `Δ₂ = 0` on `H`,
    -- giving `b22, b23, h22, h23, h33`:
    intro hw1_eq q hq hq0
    have hq_S : q ∈ S := hH_in_S q hq hq0
    have hΔ_zero : ∀ y ∈ cylSlab4 c, y 0 = 0 → Δ₂ y = 0 := by
      intro y hy hy0
      rw [hΔ₂_on_H y hy hy0, hw1_eq y hy hy0, sub_self, mul_zero, zero_smul]
    have hpΔ_zero : ∀ k : Fin 4, k ≠ 0 → ∀ α : Fin 4,
        pderiv4 k (fun w => Δ₂ w α) q = 0 := by
      intro k hk α
      have h0k : (0 : Fin 4) ≠ k := Ne.symm hk
      have hd_Δ : DifferentiableAt ℝ (fun w => Δ₂ w α) q :=
        ((hΔ₂_cd1 α).contDiffAt (hS_open.mem_nhds hq_S)).differentiableAt one_ne_zero
      have hline : (fun t : ℝ => Δ₂ (q + t • basisVec4 k) α) =ᶠ[𝓝 (0 : ℝ)] fun _ => 0 := by
        filter_upwards [eventually_ray_mem_open4 hopen_slab hq k] with t ht
        have ht0 : (q + t • basisVec4 k) 0 = 0 := by simp [hq0, basisVec4_apply, h0k]
        simp [hΔ_zero _ ht ht0]
      exact pderiv4_eq_of_hasDerivAt hd_Δ
        ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hline)
    have hdiff := pullback_jet2_diff_of_jet1_eq_on_H hS_open hS.isOpen_UK
      (fun α β => hS.gK_cd 2 α β) hS.gK_symm hΨB_cd3 hΨA_cd3 hΨB_maps hΨA_maps
      h0_on_H h1_on_H hq_S hq0
    dsimp only at hdiff
    have hp2_eq : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 →
        pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) q =
          pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) q := by
      intro i j hi hj
      have h2 := hdiff.2.2.2.2.2 i j hi hj
      change pderiv4 0 (pderiv4 0 (fun w => h_B w i j)) q -
        pderiv4 0 (pderiv4 0 (fun w => h_A w i j)) q = _ at h2
      have hΔq : ∀ μ : Fin 4,
          pderiv4 0 (pderiv4 0 (fun u => Ψ_B u μ)) q -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u μ)) q = 0 := fun μ => by
        change Δ₂ q μ = 0; simp [hΔ_zero q hq hq0]
      have hpΔ_i : ∀ α : Fin 4,
          pderiv4 i (fun w => pderiv4 0 (pderiv4 0 (fun u => Ψ_B u α)) w -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u α)) w) q = 0 := hpΔ_zero i hi
      have hpΔ_j : ∀ β : Fin 4,
          pderiv4 j (fun w => pderiv4 0 (pderiv4 0 (fun u => Ψ_B u β)) w -
            pderiv4 0 (pderiv4 0 (fun u => Ψ_A u β)) w) q = 0 := hpΔ_zero j hj
      simp only [hΔq, hpΔ_i, hpΔ_j, mul_zero, zero_mul, add_zero, Finset.sum_const_zero] at h2
      exact sub_eq_zero.mp h2
    obtain ⟨_, _, _, _, _, b12, b13, b22, b23, b33⟩ := hB_eval q hq hq0
    obtain ⟨_, _, _, _, _, a12, a13, a22, a23, a33⟩ := hA_eval q hq hq0
    have e12 : -(J_C.g22 q * J_C.b22 q + 2 * (J_C.k22 q * J_C.b12 q + J_C.k23 q * J_C.b13 q)) =
        -(J_C.g22 q * J_P.b22 q + 2 * (J_C.k22 q * J_C.b12 q + J_C.k23 q * J_C.b13 q)) :=
      b12.symm.trans ((hp2_eq 1 2 (by decide) (by decide)).trans a12)
    have e13 : -(J_C.g33 q * J_C.b23 q + 2 * (J_C.k23 q * J_C.b12 q + J_C.k33 q * J_C.b13 q)) =
        -(J_C.g33 q * J_P.b23 q + 2 * (J_C.k23 q * J_C.b12 q + J_C.k33 q * J_C.b13 q)) :=
      b13.symm.trans ((hp2_eq 1 3 (by decide) (by decide)).trans a13)
    have hq_band : |q 2| < 1 := cylSlab4_sub_band c hq
    have hlt := abs_lt.mp hq_band
    have h1mz2_pos : 0 < 1 - (q 2) ^ 2 := by
      have hfac : 1 - (q 2) ^ 2 = (1 - q 2) * (1 + q 2) := by ring
      rw [hfac]; exact mul_pos (by linarith [hlt.2]) (by linarith [hlt.1])
    have hg22_ne : J_C.g22 q ≠ 0 := by
      dsimp [J_C, cylUnitKerrVacJet, cylKerrG22_1D]
      exact ne_of_gt (div_pos (by positivity) (mul_pos (by positivity) h1mz2_pos))
    have hg33_ne : J_C.g33 q ≠ 0 := by
      dsimp [J_C, cylUnitKerrVacJet, cylKerrG33_1D]
      exact ne_of_gt (div_pos (mul_pos (by norm_num) h1mz2_pos) (by positivity))
    have hb22_eq : J_C.b22 q = J_P.b22 q := by
      have hmul : J_C.g22 q * (J_C.b22 q - J_P.b22 q) = 0 := by linear_combination -e12
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hg22_ne)
    have hb23_eq : J_C.b23 q = J_P.b23 q := by
      have hmul : J_C.g33 q * (J_C.b23 q - J_P.b23 q) = 0 := by linear_combination -e13
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hg33_ne)
    exact ⟨hb22_eq, hb23_eq,
      b22.symm.trans ((hp2_eq 2 2 (by decide) (by decide)).trans a22),
      b23.symm.trans ((hp2_eq 2 3 (by decide) (by decide)).trans a23),
      b33.symm.trans ((hp2_eq 3 3 (by decide) (by decide)).trans a33)⟩

/-- Full Stage-3..5 agreement (`w1, b22, b23, h22, h23, h33`) of `cylUnitKerrVacJet b` and
`cylPullbackJetData4 c (unitKerrVacJet b hb c)` across `cylSlab4 c`. -/
private lemma cylPullback_unitKerrVacJet_stage345_on (b : ℝ) (hb : |b| < 1) (c : Bool)
    {x : Vec4} (hx : x ∈ cylSlab4 c) :
    let J_C := cylUnitKerrVacJet b
    let J_P := cylPullbackJetData4 c (unitKerrVacJet b hb c)
    J_C.w1 x = J_P.w1 x ∧
    J_C.b22 x = J_P.b22 x ∧ J_C.b23 x = J_P.b23 x ∧
    J_C.h22 x = J_P.h22 x ∧ J_C.h23 x = J_P.h23 x ∧ J_C.h33 x = J_P.h33 x := by
  intro J_C J_P
  let hS := unitKerrSliceData b hb c
  have hkap_ne : unitKerrKappa b ≠ 0 := (unitKerrKappa_pos hb).ne'
  -- Step 1: Identify `unitKerrStatW1Init b hb c (cylToStereo4 c q_init) = cylKerrW1_1D b (q_init 2)`
  -- at `q_init ∈ cylSlab4 c` (`q_init 0 = 0`, `q_init 1 = 1`) by applying Part 1 to `w1_init = 0`:
  have hw1_init_eval : ∀ q_init ∈ cylSlab4 c, q_init 0 = 0 → q_init 1 = 1 →
      unitKerrStatW1Init b hb c (cylToStereo4 c q_init) = cylKerrW1_1D b (q_init 2) := by
    intro q_init hqi hqi0 hqi1
    let sqi := cylToStereo4 c q_init
    have hsqi : sqi ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hqi
    have hsqi0 : sqi 0 = 0 := by simp [sqi, cylToStereo4, hqi0]
    have hsqi1 : sqi 1 = 1 := by simp [sqi, cylToStereo4, hqi1]
    have hinit_eq : collarInitSlice4 1 sqi = sqi := collarInitSlice4_eq_self hsqi0 hsqi1
    let J₀ := unitKerrZeroWJet b hb c
    have hode₀ := (cylPullback_cubicCollar_w1_ode_and_stage45 b hb c
      (w1_init := fun _ => 0) contDiffOn_const).1 q_init hqi hqi0
    change pderiv4 1 J₀.w1 sqi = unitKerrKappa b * J_C.w1 q_init at hode₀
    have hJC_qi : J_C.w1 q_init = cylKerrW1_1D b (q_init 2) := by
      simp [J_C, cylUnitKerrVacJet, kerrExpWeight, hqi1]
    rw [hJC_qi] at hode₀
    -- Relate `ricci4 (jetDoubleNullMetric4 J₀.toStage2) sqi 0 1` to `2 * pderiv4 1 J₀.w1 sqi`:
    let hzero14 : ContDiffOn ℝ (((3 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
    let hzero7 : ContDiffOn ℝ (((3 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
        (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
    have hJ₀_eq3 : doubleNullCubicCollarJet4 (r := 3) hS hzero14 (fun _ => 0) = J₀ := by
      unfold J₀ unitKerrZeroWJet doubleNullCubicCollarJet4 collarW2 collarQ3; rfl
    have hric_full : ricci4 (jetDoubleNullMetric4 J₀) sqi 0 1 = 0 := by
      rw [← hJ₀_eq3]
      exact doubleNullCubicCollarJet4_ricci_zero_on_H hS hzero14 hzero7 hsqi hsqi0 0 1
    have hJ₀_cd2 : JetDataContDiffOn4 2 0 2 J₀ :=
      ((contDiffOn_doubleNullCubicCollar4 (r := 0) hS
        (w1_init := fun _ => 0) contDiffOn_const
        (w2_init := fun _ => 0) contDiffOn_const).2.1).of_le (by omega)
    have hΩ₀_pos : ∀ w ∈ cylH4 0 2, 0 < J₀.Ω₀ w := fun _ _ => collarOmega0_pos _ _ _
    have hg22_pos : ∀ w ∈ cylH4 0 2, 0 < J₀.g22 w := fun w hw =>
      hS.g22_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
    have hdet0_pos : ∀ w ∈ cylH4 0 2, 0 < J₀.g22 w * J₀.g33 w - (J₀.g23 w) ^ 2 :=
      fun w hw => hS.det0_pos (projH4 w) (projH4_mem_cylH4.mpr hw)
    have hsub3 := ricci4_jet_sub_toStage3 hJ₀_cd2 hΩ₀_pos hg22_pos hdet0_pos hsqi hsqi0 0 1
    simp only [Fin.isValue, Fin.reduceEq, and_false, or_self, ↓reduceIte] at hsub3
    have hsub2 := (ricci4_jet_toStage3_sub_toStage2 hJ₀_cd2 hΩ₀_pos hg22_pos hdet0_pos hsqi hsqi0).2
    have hric_st2 : ricci4 (jetDoubleNullMetric4 J₀.toStage2) sqi 0 1 =
        2 * (unitKerrKappa b * cylKerrW1_1D b (q_init 2)) := by
      linarith [hric_full, hsub3, hsub2, hode₀]
    dsimp [unitKerrStatW1Init]
    change ricci4 (jetDoubleNullMetric4 J₀.toStage2) (collarInitSlice4 1 sqi) 0 1 /
        (2 * unitKerrKappa b) = _
    rw [hinit_eq, hric_st2]
    field_simp [hkap_ne]
  -- Step 2: Integrate `pderiv4 1 J_S.w1` from `v = 1` to `q 1` for `J_S = unitKerrVacJet b hb c`:
  let hw1_S : ContDiffOn ℝ (((0 + 11 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (unitKerrStatW1Init b hb c) (cylH4 0 2) :=
    (contDiffOn_unitKerrStatW1Init b hb c).of_le (WithTop.coe_le_coe.mpr le_top)
  let hw2_0 : ContDiffOn ℝ (((0 + 4 : ℕ) : ℕ∞) : WithTop ℕ∞)
      (fun _ : Vec4 => (0 : ℝ)) (cylH4 0 2) := contDiffOn_const
  obtain ⟨hode_S, hst45_S⟩ := cylPullback_cubicCollar_w1_ode_and_stage45 b hb c hw1_S
  have hw1_on_H : ∀ q ∈ cylSlab4 c, q 0 = 0 → J_P.w1 q = J_C.w1 q := by
    intro q hq hq0
    let q_init : Vec4 := mkVec4 0 1 (q 2) (q 3)
    have hqi_slab : q_init ∈ cylSlab4 c := by
      cases c <;> simp only [cylSlab4, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred, q_init,
        mkVec4_one, mkVec4_two] at hq ⊢
      · exact ⟨by norm_num, by norm_num, hq.2.2.1, hq.2.2.2⟩
      · exact ⟨by norm_num, by norm_num, hq.2.2.1, hq.2.2.2⟩
    let Δv : ℝ := q 1 - 1
    let q_ray : ℝ → Vec4 := fun t => mkVec4 0 (1 + t * Δv) (q 2) (q 3)
    have hqray_slab : ∀ t ∈ Icc (0 : ℝ) 1, q_ray t ∈ cylSlab4 c := by
      intro t ⟨ht0, ht1⟩
      cases c <;> simp only [cylSlab4, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred, q_ray,
        mkVec4_one, mkVec4_two] at hq ⊢
      · refine ⟨by nlinarith [hq.1], by nlinarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩
      · refine ⟨by nlinarith [hq.1], by nlinarith [hq.2.1], hq.2.2.1, hq.2.2.2⟩
    let sqi := cylToStereo4 c q_init
    have hsq_ray : ∀ t : ℝ, cylToStereo4 c (q_ray t) = sqi + (t * Δv) • basisVec4 1 := by
      intro t; ext i; fin_cases i <;>
        simp [cylToStereo4, q_ray, q_init, sqi, basisVec4_apply]
    let g_ray : ℝ → ℝ := fun t =>
      (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray t)) -
        Real.exp (unitKerrKappa b * (t * Δv)) * cylKerrW1_1D b (q 2)
    have hw1_cd1 : ContDiffOn ℝ 1 (unitKerrVacJet b hb c).w1 (cylH4 0 2) :=
      ((contDiffOn_unitKerrVacJet_fields b hb c).2.2.2.2.2.2.2.2.2.1).of_le
        (WithTop.coe_le_coe.mpr le_top)
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt g_ray 0 t := by
      intro t ht
      have hqt_slab : q_ray t ∈ cylSlab4 c := hqray_slab t ht
      have hqt0 : (q_ray t) 0 = 0 := by simp [q_ray]
      have hsqt_cyl : cylToStereo4 c (q_ray t) ∈ cylH4 0 2 :=
        mapsTo_cylToStereo4_cylH4_02 c hqt_slab
      have hdw : DifferentiableAt ℝ (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray t)) :=
        (hw1_cd1.contDiffAt ((isOpen_cylH4 0 2).mem_nhds hsqt_cyl)).differentiableAt one_ne_zero
      have hlin_t : HasDerivAt (fun s : ℝ => cylToStereo4 c (q_ray s)) (Δv • basisVec4 1) t := by
        have hfn : (fun s : ℝ => cylToStereo4 c (q_ray s)) =
            fun s : ℝ => sqi + (s * Δv) • basisVec4 1 := funext hsq_ray
        rw [hfn]
        have h0 := (((hasDerivAt_id t).mul_const Δv).smul_const (basisVec4 1)).const_add sqi
        rwa [one_mul] at h0
      have hd1 : HasDerivAt (fun s : ℝ => (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray s)))
          (Δv * pderiv4 1 (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray t))) t := by
        have hc := hdw.hasFDerivAt.comp_hasDerivAt t hlin_t
        exact hc.congr_deriv (by simp [pderiv4, map_smul, smul_eq_mul])
      have hd2 : HasDerivAt
          (fun s : ℝ => Real.exp (unitKerrKappa b * (s * Δv)) * cylKerrW1_1D b (q 2))
          (Δv * (unitKerrKappa b * Real.exp (unitKerrKappa b * (t * Δv)) * cylKerrW1_1D b (q 2)))
          t := by
        have h1 : HasDerivAt (fun s : ℝ => unitKerrKappa b * (s * Δv)) (unitKerrKappa b * (1 * Δv)) t :=
          ((hasDerivAt_id t).mul_const Δv).const_mul (unitKerrKappa b)
        exact (h1.exp.mul_const (cylKerrW1_1D b (q 2))).congr_deriv (by ring)
      have hode_t := hode_S (q_ray t) hqt_slab hqt0
      change pderiv4 1 (unitKerrVacJet b hb c).w1 (cylToStereo4 c (q_ray t)) =
        unitKerrKappa b * J_C.w1 (q_ray t) at hode_t
      have hJC_t : J_C.w1 (q_ray t) =
          Real.exp (unitKerrKappa b * (t * Δv)) * cylKerrW1_1D b (q 2) := by
        dsimp [J_C, cylUnitKerrVacJet, kerrExpWeight, q_ray]
        congr 2; ring
      rw [hJC_t] at hode_t
      exact (hd1.fun_sub hd2).congr_deriv (by rw [hode_t]; ring)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hg_deriv t ht).hasDerivWithinAt)
      (C := 0) (fun _ _ => by simp)
      (convex_Icc (0 : ℝ) 1) (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hg0 : g_ray 0 = 0 := by
      have hq0_eq : q_ray 0 = q_init := by
        ext i; fin_cases i <;> simp [q_ray, q_init]
      have hsqi_cyl : sqi ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hqi_slab
      have hsqi0 : sqi 0 = 0 := by simp [sqi, cylToStereo4, q_init]
      have hsqi1 : sqi 1 = 1 := by simp [sqi, cylToStereo4, q_init]
      have hv0 := ((doubleNullCubicCollarJet4_at_v0 hS hw1_S hw2_0).1 sqi hsqi_cyl hsqi0 hsqi1).1
      have hinit_val := hw1_init_eval q_init hqi_slab (by simp [q_init]) (by simp [q_init])
      dsimp [g_ray]
      rw [hq0_eq]
      change (doubleNullCubicCollarJet4 (r := 0) hS hw1_S (fun _ => 0)).w1 sqi - _ = 0
      rw [hv0, show sqi = cylToStereo4 c q_init from rfl, hinit_val]
      simp [q_init]
    have hg1 : g_ray 1 = 0 := by
      rw [hg0, sub_zero, zero_mul, norm_le_zero_iff] at hmvt; exact hmvt
    have hq1_eq : q_ray 1 = q := by
      ext i; fin_cases i <;> simp [q_ray, Δv, hq0]
    dsimp [g_ray] at hg1
    rw [hq1_eq] at hg1
    dsimp [J_P, J_C, cylPullbackJetData4, cylUnitKerrVacJet, kerrExpWeight, Δv] at hg1 ⊢
    have hex_eq : Real.exp (unitKerrKappa b * (1 * (q 1 - 1))) =
        Real.exp (1 * unitKerrKappa b * (q 1 - 1)) :=
      congr_arg Real.exp (by ring)
    rw [hex_eq] at hg1
    linarith
  -- Step 3: Deduce all 6 Stage-3..5 fields at arbitrary `x ∈ cylSlab4 c` via `q := projH4 x`:
  let q := projH4 x
  have hq : q ∈ cylSlab4 c := projH4_mem_cylSlab4 c hx
  have hq0 : q 0 = 0 := projH4_zero x
  obtain ⟨eb22, eb23, eh22, eh23, eh33⟩ := hst45_S hw1_on_H q hq hq0
  have ew1 : J_C.w1 q = J_P.w1 q := (hw1_on_H q hq hq0).symm
  have hJ_S_proj : JetDataProjInvOn4 (cylH4 0 2) (unitKerrVacJet b hb c) :=
    (unitKerrVacJet_compat b hb).1 c |>.1
  have hsx_cyl : cylToStereo4 c x ∈ cylH4 0 2 := mapsTo_cylToStereo4_cylH4_02 c hx
  have hsq_eq : projH4 (cylToStereo4 c x) = cylToStereo4 c q := projH4_cylToStereo4 c x
  obtain ⟨_, _, _, _, _, _, _, _, _, pw1, pb22, pb23, ph22, ph23, ph33, _⟩ :=
    hJ_S_proj (cylToStereo4 c x) hsx_cyl
  have hJP_proj :
      J_P.w1 x = J_P.w1 q ∧ J_P.b22 x = J_P.b22 q ∧ J_P.b23 x = J_P.b23 q ∧
      J_P.h22 x = J_P.h22 q ∧ J_P.h23 x = J_P.h23 q ∧ J_P.h33 x = J_P.h33 q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [J_P, cylPullbackJetData4]; rw [← pw1, hsq_eq]
    · dsimp [J_P, cylPullbackJetData4, cylPullVec2, cylInvJac22, cylInvJac23, cylDrho, cylRho]
      rw [← pb22, ← pb23, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
    · dsimp [J_P, cylPullbackJetData4, cylPullVec3, cylInvJac32, cylInvJac33, cylDrho, cylRho]
      rw [← pb22, ← pb23, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
    · dsimp [J_P, cylPullbackJetData4, cylPullSym22, cylJac22, cylJac32, cylDrho, cylRho]
      rw [← ph22, ← ph23, ← ph33, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
    · dsimp [J_P, cylPullbackJetData4, cylPullSym23, cylJac22, cylJac23, cylJac32, cylJac33,
        cylDrho, cylRho]
      rw [← ph22, ← ph23, ← ph33, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
    · dsimp [J_P, cylPullbackJetData4, cylPullSym33, cylJac23, cylJac33, cylDrho, cylRho]
      rw [← ph22, ← ph23, ← ph33, hsq_eq]; dsimp only [q]; simp [projH4_two, projH4_three]
  have hJC_proj :
      J_C.w1 x = J_C.w1 q ∧ J_C.b22 x = J_C.b22 q ∧ J_C.b23 x = J_C.b23 q ∧
      J_C.h22 x = J_C.h22 q ∧ J_C.h23 x = J_C.h23 q ∧ J_C.h33 x = J_C.h33 q := by
    dsimp [J_C, cylUnitKerrVacJet, q]
    simp [kerrExpWeight_projH4, projH4_two]
  exact ⟨hJC_proj.1.trans (ew1.trans hJP_proj.1.symm),
    hJC_proj.2.1.trans (eb22.trans hJP_proj.2.1.symm),
    hJC_proj.2.2.1.trans (eb23.trans hJP_proj.2.2.1.symm),
    hJC_proj.2.2.2.1.trans (eh22.trans hJP_proj.2.2.2.1.symm),
    hJC_proj.2.2.2.2.1.trans (eh23.trans hJP_proj.2.2.2.2.1.symm),
    hJC_proj.2.2.2.2.2.trans (eh33.trans hJP_proj.2.2.2.2.2.symm)⟩

/-- Complete chart-independent Stage-0..5 background jet identity on `cylSlab4 c`:
`cylUnitKerrVacJet b` agrees in all 15 Stage-0..5 fields with
`cylPullbackJetData4 c (unitKerrVacJet b hb c)` for both `c = true` and `c = false`. -/
private theorem cylPullback_unitKerrVacJet_eq_on (b : ℝ) (hb : |b| < 1) (c : Bool) :
    JetDataEqOnStage5_4 (cylSlab4 c)
      (cylUnitKerrVacJet b) (cylPullbackJetData4 c (unitKerrVacJet b hb c)) := by
  intro x hx
  obtain ⟨e1, e2, e3, e4⟩ := cylPullback_unitKerrVacJet_stage0_on b hb c (cylSlab4_sub_band c hx)
  obtain ⟨e5, e6, e7, e8, e9⟩ := cylPullback_unitKerrVacJet_stage12_on b hb c hx
  obtain ⟨e10, e11, e12, e13, e14, e15⟩ := cylPullback_unitKerrVacJet_stage345_on b hb c hx
  exact ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15⟩

/-! #### 6B.2c. Global Chart-Independent Cylindrical PDE Reduction on `(-1, 1) × ℝ` -/

private def cylPullH22 (H : Sym2KillingL) (c : Bool) (w : Vec4) : ℝ :=
  cylPullSym22 c
    (fun q => planar22OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar23OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar33OfKilling c (fun a d => (H a d).chart c) (q 2, q 3)) w

private def cylPullH23 (H : Sym2KillingL) (c : Bool) (w : Vec4) : ℝ :=
  cylPullSym23 c
    (fun q => planar22OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar23OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar33OfKilling c (fun a d => (H a d).chart c) (q 2, q 3)) w

private def cylPullH33 (H : Sym2KillingL) (c : Bool) (w : Vec4) : ℝ :=
  cylPullSym33 c
    (fun q => planar22OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar23OfKilling c (fun a d => (H a d).chart c) (q 2, q 3))
    (fun q => planar33OfKilling c (fun a d => (H a d).chart c) (q 2, q 3)) w

private def cylPullOmega (ω_in : SmoothSphereFn) (c : Bool) (w : Vec4) : ℝ :=
  ω_in.chart c ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)

/-- Exact chain-rule relation between the South (`c = false`) and North (`c = true`) cylindrical
Jacobians via `(stereoJac2D11, stereoJac2D12)` across `cylBand4 = {|x 2| < 1}`. -/
private lemma cylJac_false_eq_stereoJac_true {x : Vec4} (hx : |x 2| < 1) :
    let p : Pt2 := ((cylToStereo4 true x) 2, (cylToStereo4 true x) 3)
    let p' : Pt2 := ((cylToStereo4 false x) 2, (cylToStereo4 false x) 3)
    normSq2 p ≠ 0 ∧
    stereoTransition2 p = p' ∧
    cylJac22 false x = stereoJac2D11 p * cylJac22 true x + stereoJac2D12 p * cylJac32 true x ∧
    cylJac32 false x = stereoJac2D12 p * cylJac22 true x - stereoJac2D11 p * cylJac32 true x ∧
    cylJac23 false x = stereoJac2D11 p * cylJac23 true x + stereoJac2D12 p * cylJac33 true x ∧
    cylJac33 false x = stereoJac2D12 p * cylJac23 true x - stereoJac2D11 p * cylJac33 true x := by
  intro p p'
  have hlt := abs_lt.mp hx
  have h1my : 0 < 1 - x 2 := by linarith
  have h1py : 0 < 1 + x 2 := by linarith
  have hqS : 0 < (1 + x 2) / (1 - x 2) := div_pos h1py h1my
  have hqN : 0 < (1 - x 2) / (1 + x 2) := div_pos h1my h1py
  set ρS := cylRho false (x 2) with hρS_def
  set ρN := cylRho true (x 2) with hρN_def
  have hρS_pos : 0 < ρS := (cylRho_pos_and_drho_ne false hx).1
  have hρN_pos : 0 < ρN := (cylRho_pos_and_drho_ne true hx).1
  have hρS_sq : ρS ^ 2 = (1 + x 2) / (1 - x 2) := by
    simp only [hρS_def, cylRho, poleSign, Bool.false_eq_true, ↓reduceIte, neg_one_mul,
      sub_neg_eq_add]
    have heq : 1 + -(x 2) = 1 - x 2 := by ring
    rw [heq]; exact Real.sq_sqrt hqS.le
  have hρN_sq : ρN ^ 2 = (1 - x 2) / (1 + x 2) := by
    simp only [hρN_def, cylRho, poleSign, ↓reduceIte, one_mul]
    exact Real.sq_sqrt hqN.le
  have hprod : ρS * ρN = 1 := by
    have hsq : (ρS * ρN) ^ 2 = 1 := by
      calc (ρS * ρN) ^ 2 = ρS ^ 2 * ρN ^ 2 := by ring
        _ = ((1 + x 2) / (1 - x 2)) * ((1 - x 2) / (1 + x 2)) := by rw [hρS_sq, hρN_sq]
        _ = 1 := by field_simp [h1my.ne', h1py.ne']
    nlinarith [mul_pos hρS_pos hρN_pos]
  have hcs := Real.cos_sq_add_sin_sq (x 3)
  have hp_eq : p = (ρN * Real.cos (x 3), ρN * Real.sin (x 3)) := rfl
  have hp'_eq : p' = (ρS * Real.cos (x 3), ρS * Real.sin (x 3)) := rfl
  have hnorm_p : normSq2 p = ρN ^ 2 := by
    rw [hp_eq]; unfold normSq2; dsimp only
    linear_combination (ρN ^ 2) * hcs
  have hnorm_ne : normSq2 p ≠ 0 := by
    rw [hnorm_p]; exact pow_ne_zero 2 hρN_pos.ne'
  have htr : stereoTransition2 p = p' := by
    unfold stereoTransition2
    rw [hnorm_p, hp_eq, hp'_eq]
    ext
    · dsimp only
      field_simp [hρN_pos.ne']
      linear_combination -(Real.cos (x 3)) * hprod
    · dsimp only
      field_simp [hρN_pos.ne']
      linear_combination -(Real.sin (x 3)) * hprod
  have hdr_rel : cylDrho false (x 2) = -ρS ^ 2 * cylDrho true (x 2) := by
    have hrel : (1 - x 2) * ρS ^ 2 = 1 + x 2 := by
      rw [hρS_sq]; field_simp [h1my.ne']
    have hden_eq : (1 - x 2) ^ 2 * ρS = (1 - x 2) * (1 + x 2) * ρN := by
      calc (1 - x 2) ^ 2 * ρS
          = (1 - x 2) * ((1 - x 2) * ρS ^ 2) * ρN := by
              linear_combination -((1 - x 2) ^ 2 * ρS) * hprod
        _ = (1 - x 2) * (1 + x 2) * ρN := by rw [hrel]
    unfold cylDrho
    rw [← hρS_def, ← hρN_def]
    simp only [poleSign, Bool.false_eq_true, ↓reduceIte, neg_neg, one_mul, neg_one_mul]
    have h1m : 1 + -x 2 = 1 - x 2 := by ring
    rw [h1m, hden_eq, hρS_sq]
    field_simp [h1my.ne', h1py.ne', hρN_pos.ne']
  have hρ_rel : ρS = ρS ^ 2 * ρN := by
    linear_combination -ρS * hprod
  have hp2 : ρS ^ 2 * ρN ^ 2 = 1 := by
    calc ρS ^ 2 * ρN ^ 2 = (ρS * ρN) ^ 2 := by ring
      _ = 1 := by rw [hprod]; norm_num
  have hj11 : stereoJac2D11 p = ρS ^ 2 * (Real.sin (x 3) ^ 2 - Real.cos (x 3) ^ 2) := by
    unfold stereoJac2D11
    rw [hnorm_p, hp_eq]; dsimp only
    field_simp [hρN_pos.ne']
    linear_combination -(Real.sin (x 3) ^ 2 - Real.cos (x 3) ^ 2) * hp2
  have hj12 : stereoJac2D12 p = -2 * ρS ^ 2 * Real.cos (x 3) * Real.sin (x 3) := by
    unfold stereoJac2D12
    rw [hnorm_p, hp_eq]; dsimp only
    field_simp [hρN_pos.ne']
    linear_combination (Real.cos (x 3) * Real.sin (x 3)) * hp2
  refine ⟨hnorm_ne, htr, ?_, ?_, ?_, ?_⟩
  · unfold cylJac22 cylJac32
    rw [hdr_rel, hj11, hj12]
    linear_combination (ρS ^ 2 * cylDrho true (x 2) * Real.cos (x 3)) * hcs
  · unfold cylJac22 cylJac32
    rw [hdr_rel, hj11, hj12]
    linear_combination (ρS ^ 2 * cylDrho true (x 2) * Real.sin (x 3)) * hcs
  · unfold cylJac23 cylJac33
    change -ρS * Real.sin (x 3) =
      stereoJac2D11 p * (-ρN * Real.sin (x 3)) + stereoJac2D12 p * (ρN * Real.cos (x 3))
    rw [hρ_rel, hj11, hj12]
    linear_combination (ρS ^ 2 * ρN * Real.sin (x 3)) * hcs
  · unfold cylJac23 cylJac33
    change ρS * Real.cos (x 3) =
      stereoJac2D12 p * (-ρN * Real.sin (x 3)) - stereoJac2D11 p * (ρN * Real.cos (x 3))
    rw [hρ_rel, hj11, hj12]
    linear_combination (-ρS ^ 2 * ρN * Real.cos (x 3)) * hcs

/-- Chart-independence of `(cylPullH22, cylPullH23, cylPullH33)` and `cylPullOmega` across
`cylBand4 = {|x 2| < 1}`: South (`c = false`) and North (`c = true`) cylindrical pullbacks
agree identically on the overlap cylinder. -/
private lemma cylPullH_and_omega_false_eq_true (H : Sym2KillingL) (ω_in : SmoothSphereFn)
    {x : Vec4} (hx : |x 2| < 1) :
    cylPullH22 H false x = cylPullH22 H true x ∧
    cylPullH23 H false x = cylPullH23 H true x ∧
    cylPullH33 H false x = cylPullH33 H true x ∧
    cylPullOmega ω_in false x = cylPullOmega ω_in true x := by
  obtain ⟨hp_ne, htr, hj22, hj32, hj23, hj33⟩ := cylJac_false_eq_stereoJac_true hx
  let p : Pt2 := ((cylToStereo4 true x) 2, (cylToStereo4 true x) 3)
  obtain ⟨ht22, ht23, ht33⟩ := planarOfKilling_stereoTransition2 H hp_ne
  have hω : cylPullOmega ω_in false x = cylPullOmega ω_in true x := by
    unfold cylPullOmega
    rw [← htr]
    exact ω_in.transition p hp_ne
  refine ⟨?_, ?_, ?_, hω⟩
  · unfold cylPullH22 cylPullSym22
    dsimp only
    rw [← htr, hj22, hj32, ← ht22, ← ht23, ← ht33]
    ring
  · unfold cylPullH23 cylPullSym23
    dsimp only
    rw [← htr, hj22, hj32, hj23, hj33, ← ht22, ← ht23, ← ht33]
    ring
  · unfold cylPullH33 cylPullSym33
    dsimp only
    rw [← htr, hj23, hj33, ← ht22, ← ht23, ← ht33]
    ring

private lemma cylPullH_eq_true_on_band (H : Sym2KillingL) (ω_in : SmoothSphereFn)
    (c : Bool) {x : Vec4} (hx : |x 2| < 1) :
    cylPullH22 H c x = cylPullH22 H true x ∧
    cylPullH23 H c x = cylPullH23 H true x ∧
    cylPullH33 H c x = cylPullH33 H true x ∧
    cylPullOmega ω_in c x = cylPullOmega ω_in true x := by
  cases c
  · exact cylPullH_and_omega_false_eq_true H ω_in hx
  · exact ⟨rfl, rfl, rfl, rfl⟩

private lemma cylPullH_and_omega_depend_23 (H : Sym2KillingL) (ω_in : SmoothSphereFn)
    (c : Bool) {x y : Vec4} (h2 : x 2 = y 2) (h3 : x 3 = y 3) :
    cylPullH22 H c x = cylPullH22 H c y ∧
    cylPullH23 H c x = cylPullH23 H c y ∧
    cylPullH33 H c x = cylPullH33 H c y ∧
    cylPullOmega ω_in c x = cylPullOmega ω_in c y := by
  have hs2 : (cylToStereo4 c x) 2 = (cylToStereo4 c y) 2 := by simp [cylToStereo4, h2, h3]
  have hs3 : (cylToStereo4 c x) 3 = (cylToStereo4 c y) 3 := by simp [cylToStereo4, h2, h3]
  have hj22 : cylJac22 c x = cylJac22 c y := by simp [cylJac22, h2, h3]
  have hj23 : cylJac23 c x = cylJac23 c y := by simp [cylJac23, h2, h3]
  have hj32 : cylJac32 c x = cylJac32 c y := by simp [cylJac32, h2, h3]
  have hj33 : cylJac33 c x = cylJac33 c y := by simp [cylJac33, h2, h3]
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cylPullH22 cylPullSym22; dsimp only; rw [hs2, hs3, hj22, hj32]
  · unfold cylPullH23 cylPullSym23; dsimp only; rw [hs2, hs3, hj22, hj23, hj32, hj33]
  · unfold cylPullH33 cylPullSym33; dsimp only; rw [hs2, hs3, hj23, hj33]
  · unfold cylPullOmega; rw [hs2, hs3]

private lemma contDiffOn_cylPullH_and_omega {n : WithTop ℕ∞}
    (hn : n ≤ smoothOrder) (H : Sym2KillingL) (ω_in : SmoothSphereFn) (c : Bool) :
    ContDiffOn ℝ n (cylPullH22 H c) cylBand4 ∧
    ContDiffOn ℝ n (cylPullH23 H c) cylBand4 ∧
    ContDiffOn ℝ n (cylPullH33 H c) cylBand4 ∧
    ContDiffOn ℝ n (cylPullOmega ω_in c) cylBand4 := by
  have hH_cd :
      ContDiff ℝ smoothOrder (planar22OfKilling c (fun a d => (H a d).chart c)) ∧
      ContDiff ℝ smoothOrder (planar23OfKilling c (fun a d => (H a d).chart c)) ∧
      ContDiff ℝ smoothOrder (planar33OfKilling c (fun a d => (H a d).chart c)) := by
    have hcd := fun a d => (H a d).smooth c
    have hw : ContDiff ℝ smoothOrder (fun p : Pt2 => 16 / (1 + normSq2 p) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun p => pow_ne_zero 4 (one_add_normSq2_ne_zero p)
    refine ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
      hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
  obtain ⟨_, _, hj22, hj23, hj32, hj33⟩ := contDiffOn_cylRho_and_drho (n := n) c
  have hT := contDiffOn_cylToStereo4 (n := n) c
  have hpt : ContDiffOn ℝ n (fun w : Vec4 => ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)) cylBand4 :=
    ((coordCLM4 2).contDiff.comp_contDiffOn hT).prodMk ((coordCLM4 3).contDiff.comp_contDiffOn hT)
  have hp22 := (hH_cd.1.of_le hn).comp_contDiffOn hpt
  have hp23 := (hH_cd.2.1.of_le hn).comp_contDiffOn hpt
  have hp33 := (hH_cd.2.2.of_le hn).comp_contDiffOn hpt
  have hpω := ((ω_in.smooth c).of_le hn).comp_contDiffOn hpt
  exact ⟨(((hj22.pow 2).mul hp22).add (((contDiffOn_const.mul hj22).mul hj32).mul hp23)).add
      ((hj32.pow 2).mul hp33),
    (((hj22.mul hj23).mul hp22).add (((hj22.mul hj33).add (hj23.mul hj32)).mul hp23)).add
      ((hj32.mul hj33).mul hp33),
    (((hj23.pow 2).mul hp22).add (((contDiffOn_const.mul hj23).mul hj33).mul hp23)).add
      ((hj33.pow 2).mul hp33),
    hpω⟩

private lemma cylPullH_and_omega_add_pi (H : Sym2KillingL) (ω_in : SmoothSphereFn) (c : Bool)
    (hH_ht : ∀ p : Pt2,
      planar22OfKilling c (fun a d => (H a d).chart c) (halfTurn2 p) =
        planar22OfKilling c (fun a d => (H a d).chart c) p ∧
      planar23OfKilling c (fun a d => (H a d).chart c) (halfTurn2 p) =
        planar23OfKilling c (fun a d => (H a d).chart c) p ∧
      planar33OfKilling c (fun a d => (H a d).chart c) (halfTurn2 p) =
        planar33OfKilling c (fun a d => (H a d).chart c) p)
    (hω_ht : ∀ p : Pt2, ω_in.chart c (halfTurn2 p) = ω_in.chart c p)
    (w : Vec4) :
    let w' := w + Real.pi • basisVec4 3
    cylPullH22 H c w' = cylPullH22 H c w ∧
    cylPullH23 H c w' = cylPullH23 H c w ∧
    cylPullH33 H c w' = cylPullH33 H c w ∧
    cylPullOmega ω_in c w' = cylPullOmega ω_in c w := by
  intro w'
  have hw2 : w' 2 = w 2 := by simp [w', basisVec4_apply]
  have hw3 : w' 3 = w 3 + Real.pi := by simp [w', basisVec4_apply]
  have hpt : ((cylToStereo4 c w') 2, (cylToStereo4 c w') 3) =
      halfTurn2 ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3) := by
    ext <;> simp [cylToStereo4, halfTurn2, hw2, hw3, Real.cos_add_pi, Real.sin_add_pi]
  have hj22 : cylJac22 c w' = -cylJac22 c w := by
    simp [cylJac22, hw2, hw3, Real.cos_add_pi]
  have hj23 : cylJac23 c w' = -cylJac23 c w := by
    simp [cylJac23, hw2, hw3, Real.sin_add_pi]
  have hj32 : cylJac32 c w' = -cylJac32 c w := by
    simp [cylJac32, hw2, hw3, Real.sin_add_pi]
  have hj33 : cylJac33 c w' = -cylJac33 c w := by
    simp [cylJac33, hw2, hw3, Real.cos_add_pi]
  let p := ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)
  obtain ⟨e22, e23, e33⟩ := hH_ht p
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold cylPullH22 cylPullSym22; dsimp only
    rw [hpt, hj22, hj32, e22, e23, e33]; ring
  · unfold cylPullH23 cylPullSym23; dsimp only
    rw [hpt, hj22, hj23, hj32, hj33, e22, e23, e33]; ring
  · unfold cylPullH33 cylPullSym33; dsimp only
    rw [hpt, hj23, hj33, e22, e23, e33]; ring
  · unfold cylPullOmega; rw [hpt, hω_ht p]

private lemma cylPullH_tracefree_on_band (b : ℝ) (hb : |b| < 1) (H : Sym2KillingL) (c : Bool)
    (hH_tr : ∀ p : Pt2,
      unitKerrHorInv22 b p * planar22OfKilling c (fun a d => (H a d).chart c) p +
        2 * unitKerrHorInv23 b p * planar23OfKilling c (fun a d => (H a d).chart c) p +
        unitKerrHorInv33 b p * planar33OfKilling c (fun a d => (H a d).chart c) p = 0)
    {w : Vec4} (hw : |w 2| < 1) :
    cylKerrG33_1D b (w 2) * cylPullH22 H c w +
      cylKerrG22_1D b (w 2) * cylPullH33 H c w = 0 := by
  let q := mkVec4 0 1 (w 2) (w 3)
  have hq_band : |q 2| < 1 := by simpa [q] using hw
  have hdep := cylPullH_and_omega_depend_23 H (thetaConfInvSmooth b) c
    (x := w) (y := q) (by simp [q]) (by simp [q])
  rw [hdep.1, hdep.2.2.1]
  obtain ⟨_, eg22, eg23, eg33⟩ := cylPullback_unitKerrVacJet_stage0_on b hb c hq_band
  let p : Pt2 := ((cylToStereo4 c q) 2, (cylToStereo4 c q) 3)
  have hsq : cylToStereo4 c q = slicePt4 p := by
    ext i; fin_cases i <;> simp [cylToStereo4, slicePt4, p, q]
  obtain ⟨ug22, ug23, ug33⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (slicePt4 p)
  have hJS_g22 : (unitKerrVacJet b hb c).g22 (cylToStereo4 c q) = unitKerrHorG22 b p := by
    rw [hsq]; exact ug22
  have hJS_g23 : (unitKerrVacJet b hb c).g23 (cylToStereo4 c q) = unitKerrHorG23 b p := by
    rw [hsq]; exact ug23
  have hJS_g33 : (unitKerrVacJet b hb c).g33 (cylToStereo4 c q) = unitKerrHorG33 b p := by
    rw [hsq]; exact ug33
  have hΔS : unitKerrHorG22 b p * unitKerrHorG33 b p - (unitKerrHorG23 b p) ^ 2 =
      unitKerrHorDet b p := unitKerrHor_det_eq b p
  have hΔS_ne : unitKerrHorG22 b p * unitKerrHorG33 b p - (unitKerrHorG23 b p) ^ 2 ≠ 0 := by
    rw [hΔS]; exact ne_of_gt (unitKerrHorDet_pos b p)
  obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hq_band
  generalize ht0 : planar22OfKilling c (fun a d => (H a d).chart c) p = t0
  generalize ht1 : planar23OfKilling c (fun a d => (H a d).chart c) p = t1
  generalize ht2 : planar33OfKilling c (fun a d => (H a d).chart c) p = t2
  have htr_id := (linStages_alg_pull2D_gen m1 m2 m3 m4 hΔS_ne).1 t0 t1 t2
  have hq2 : q 2 = w 2 := by simp [q]
  have hgN0 : (cylJac22 c q) ^ 2 * unitKerrHorG22 b p +
      2 * cylJac22 c q * cylJac32 c q * unitKerrHorG23 b p +
      (cylJac32 c q) ^ 2 * unitKerrHorG33 b p = cylKerrG22_1D b (w 2) := by
    have h := eg22.symm
    change cylPullSym22 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
      (unitKerrVacJet b hb c).g33 q = cylKerrG22_1D b (q 2) at h
    unfold cylPullSym22 at h; dsimp only at h
    rwa [hJS_g22, hJS_g23, hJS_g33, hq2] at h
  have hgN1 : cylJac22 c q * cylJac23 c q * unitKerrHorG22 b p +
      (cylJac22 c q * cylJac33 c q + cylJac23 c q * cylJac32 c q) * unitKerrHorG23 b p +
      cylJac32 c q * cylJac33 c q * unitKerrHorG33 b p = 0 := by
    have h := eg23.symm
    change cylPullSym23 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
      (unitKerrVacJet b hb c).g33 q = 0 at h
    unfold cylPullSym23 at h; dsimp only at h
    rwa [hJS_g22, hJS_g23, hJS_g33] at h
  have hgN2 : (cylJac23 c q) ^ 2 * unitKerrHorG22 b p +
      2 * cylJac23 c q * cylJac33 c q * unitKerrHorG23 b p +
      (cylJac33 c q) ^ 2 * unitKerrHorG33 b p = cylKerrG33_1D b (w 2) := by
    have h := eg33.symm
    change cylPullSym33 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
      (unitKerrVacJet b hb c).g33 q = cylKerrG33_1D b (q 2) at h
    unfold cylPullSym33 at h; dsimp only at h
    rwa [hJS_g22, hJS_g23, hJS_g33, hq2] at h
  dsimp only at htr_id
  rw [hgN0, hgN1, hgN2] at htr_id
  have hlt := abs_lt.mp hw
  have h1mz2 : 0 < 1 - (w 2) ^ 2 := by
    have hfac : 1 - (w 2) ^ 2 = (1 - w 2) * (1 + w 2) := by ring
    rw [hfac]; exact mul_pos (by linarith) (by linarith)
  have hg22_pos : 0 < cylKerrG22_1D b (w 2) := by unfold cylKerrG22_1D; positivity
  have hg33_pos : 0 < cylKerrG33_1D b (w 2) := by unfold cylKerrG33_1D; positivity
  have hΔN_ne : 2 * (cylKerrG22_1D b (w 2) * cylKerrG33_1D b (w 2) - 0 ^ 2) ≠ 0 := by
    have h0 : cylKerrG22_1D b (w 2) * cylKerrG33_1D b (w 2) - 0 ^ 2 =
        cylKerrG22_1D b (w 2) * cylKerrG33_1D b (w 2) := by ring
    rw [h0]
    exact mul_ne_zero two_ne_zero (mul_ne_zero hg22_pos.ne' hg33_pos.ne')
  have hrhs_zero :
      (unitKerrHorG33 b p * t0 + unitKerrHorG22 b p * t2 - 2 * unitKerrHorG23 b p * t1) /
      (2 * (unitKerrHorG22 b p * unitKerrHorG33 b p - (unitKerrHorG23 b p) ^ 2)) = 0 := by
    have h0 := hH_tr p
    rw [ht0, ht1, ht2] at h0
    unfold unitKerrHorInv22 unitKerrHorInv23 unitKerrHorInv33 at h0
    rw [hΔS]
    have hdet_ne : unitKerrHorDet b p ≠ 0 := ne_of_gt (unitKerrHorDet_pos b p)
    have hrew :
        (unitKerrHorG33 b p * t0 + unitKerrHorG22 b p * t2 - 2 * unitKerrHorG23 b p * t1) /
        (2 * unitKerrHorDet b p) =
        (1 / 2 : ℝ) *
          (unitKerrHorG33 b p / unitKerrHorDet b p * t0 +
            2 * (-unitKerrHorG23 b p / unitKerrHorDet b p) * t1 +
            unitKerrHorG22 b p / unitKerrHorDet b p * t2) := by
      field_simp [hdet_ne]; ring
    rw [hrew, h0, mul_zero]
  rw [hrhs_zero, div_eq_zero_iff] at htr_id
  have hnum := htr_id.resolve_right hΔN_ne
  unfold cylPullH22 cylPullH33 cylPullSym22 cylPullSym33
  dsimp only
  change cylKerrG33_1D b (w 2) *
      ((cylJac22 c q) ^ 2 * planar22OfKilling c (fun a d => (H a d).chart c) p +
        2 * cylJac22 c q * cylJac32 c q * planar23OfKilling c (fun a d => (H a d).chart c) p +
        (cylJac32 c q) ^ 2 * planar33OfKilling c (fun a d => (H a d).chart c) p) +
    cylKerrG22_1D b (w 2) *
      ((cylJac23 c q) ^ 2 * planar22OfKilling c (fun a d => (H a d).chart c) p +
        2 * cylJac23 c q * cylJac33 c q * planar23OfKilling c (fun a d => (H a d).chart c) p +
        (cylJac33 c q) ^ 2 * planar33OfKilling c (fun a d => (H a d).chart c) p) = 0
  rw [ht0, ht1, ht2]
  linear_combination hnum

/-- Cylindrical vanishing on `(-1, 1) × ℝ` forces global vanishing on `Pt2` (and in particular
on `stereoDisk2 4`) in both stereographic charts `c ∈ {true, false}`. -/
private lemma disk4_zero_of_cylPullH_zero (H : Sym2KillingL)
    (h22 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, cylPullH22 H true (mkVec4 0 1 z φ) = 0)
    (h23 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, cylPullH23 H true (mkVec4 0 1 z φ) = 0)
    (h33 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, cylPullH33 H true (mkVec4 0 1 z φ) = 0) :
    ∀ (c : Bool), ∀ p ∈ stereoDisk2 4,
      planar22OfKilling c (fun a d => (H a d).chart c) p = 0 ∧
      planar23OfKilling c (fun a d => (H a d).chart c) p = 0 ∧
      planar33OfKilling c (fun a d => (H a d).chart c) p = 0 := by
  intro c
  let F22 := planar22OfKilling c (fun a d => (H a d).chart c)
  let F23 := planar23OfKilling c (fun a d => (H a d).chart c)
  let F33 := planar33OfKilling c (fun a d => (H a d).chart c)
  have hne_zero_pt : ∀ p : Pt2, normSq2 p ≠ 0 → F22 p = 0 ∧ F23 p = 0 ∧ F33 p = 0 := by
    intro p hp_ne
    have hu_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp_ne)
    set u := normSq2 p with hu_def
    set r := Real.sqrt u with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [hr_def, Real.sq_sqrt hu_pos.le, hu_def, normSq2]
    have hxr_le : |p.1 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, hr_def]
      refine Real.abs_le_sqrt ?_
      rw [hu_def, normSq2]; nlinarith [sq_nonneg p.2]
    have hxr_bounds := abs_le.mp hxr_le
    let θ := Real.arccos (p.1 / r)
    let φ := if 0 ≤ p.2 then θ else -θ
    have hcos_φ : Real.cos φ = p.1 / r := by
      dsimp [φ]; split_ifs <;> simp [θ, Real.cos_arccos hxr_bounds.1 hxr_bounds.2]
    have hsin_θ : Real.sin θ = |p.2| / r := by
      dsimp [θ]
      rw [Real.sin_arccos]
      have h1 : 1 - (p.1 / r) ^ 2 = (p.2 / r) ^ 2 := by
        field_simp [hr_ne]; linarith [hr_sq]
      rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
    have hsin_φ : Real.sin φ = p.2 / r := by
      dsimp [φ]
      split_ifs with hy
      · rw [hsin_θ, abs_of_nonneg hy]
      · push Not at hy
        rw [Real.sin_neg, hsin_θ, abs_of_neg hy]; ring
    let z := poleSign c * (1 - u) / (1 + u)
    have h1pu_pos : 0 < 1 + u := by linarith
    have hz_abs : |z| < 1 := by
      dsimp [z]
      have hε : |poleSign c| = 1 := by cases c <;> simp [poleSign]
      rw [abs_div, abs_mul, hε, one_mul, abs_of_pos h1pu_pos, div_lt_one h1pu_pos, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hz_mem : z ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hz_abs
    have hρ_eq : cylRho c z = r := by
      unfold cylRho
      have hε2 : poleSign c ^ 2 = 1 := by cases c <;> simp [poleSign]
      have hquot : (1 - poleSign c * z) / (1 + poleSign c * z) = u := by
        dsimp [z]
        field_simp [h1pu_pos.ne']
        rw [hε2]; ring
      rw [hquot]
    let w := mkVec4 0 1 z φ
    have hw_band : |w 2| < 1 := by simpa [w] using hz_abs
    have hsx_pt : ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3) = p := by
      ext
      · change cylRho c z * Real.cos φ = p.1
        rw [hρ_eq, hcos_φ]; field_simp [hr_ne]
      · change cylRho c z * Real.sin φ = p.2
        rw [hρ_eq, hsin_φ]; field_simp [hr_ne]
    obtain ⟨ec22, ec23, ec33, _⟩ := cylPullH_eq_true_on_band H (thetaConfInvSmooth 0) c hw_band
    have z22 : cylPullH22 H c w = 0 := ec22.trans (h22 z hz_mem φ)
    have z23 : cylPullH23 H c w = 0 := ec23.trans (h23 z hz_mem φ)
    have z33 : cylPullH33 H c w = 0 := ec33.trans (h33 z hz_mem φ)
    unfold cylPullH22 cylPullSym22 at z22
    unfold cylPullH23 cylPullSym23 at z23
    unfold cylPullH33 cylPullSym33 at z33
    dsimp only at z22 z23 z33
    rw [hsx_pt] at z22 z23 z33
    change (cylJac22 c w) ^ 2 * F22 p + 2 * cylJac22 c w * cylJac32 c w * F23 p +
      (cylJac32 c w) ^ 2 * F33 p = 0 at z22
    change cylJac22 c w * cylJac23 c w * F22 p +
      (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * F23 p +
      cylJac32 c w * cylJac33 c w * F33 p = 0 at z23
    change (cylJac23 c w) ^ 2 * F22 p + 2 * cylJac23 c w * cylJac33 c w * F23 p +
      (cylJac33 c w) ^ 2 * F33 p = 0 at z33
    generalize hv22 : F22 p = v22 at z22 z23 z33 ⊢
    generalize hv23 : F23 p = v23 at z22 z23 z33 ⊢
    generalize hv33 : F33 p = v33 at z22 z23 z33 ⊢
    obtain ⟨m1, m2, m3, m4⟩ := cylJac_inv_identities c hw_band
    refine ⟨?_, ?_, ?_⟩
    · calc v22 = (cylJac22 c w * cylInvJac22 c w + cylJac23 c w * cylInvJac32 c w) ^ 2 * v22 +
            2 * (cylJac22 c w * cylInvJac22 c w + cylJac23 c w * cylInvJac32 c w) *
              (cylJac32 c w * cylInvJac22 c w + cylJac33 c w * cylInvJac32 c w) * v23 +
            (cylJac32 c w * cylInvJac22 c w + cylJac33 c w * cylInvJac32 c w) ^ 2 * v33 := by
              rw [m1, m3]; ring
        _ = (cylInvJac22 c w) ^ 2 * ((cylJac22 c w) ^ 2 * v22 +
              2 * cylJac22 c w * cylJac32 c w * v23 + (cylJac32 c w) ^ 2 * v33) +
            2 * cylInvJac22 c w * cylInvJac32 c w * (cylJac22 c w * cylJac23 c w * v22 +
              (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * v23 +
              cylJac32 c w * cylJac33 c w * v33) +
            (cylInvJac32 c w) ^ 2 * ((cylJac23 c w) ^ 2 * v22 +
              2 * cylJac23 c w * cylJac33 c w * v23 + (cylJac33 c w) ^ 2 * v33) := by ring
        _ = 0 := by rw [z22, z23, z33]; ring
    · calc v23 = ((cylJac22 c w * cylInvJac22 c w + cylJac23 c w * cylInvJac32 c w) *
              (cylJac32 c w * cylInvJac23 c w + cylJac33 c w * cylInvJac33 c w) +
            (cylJac22 c w * cylInvJac23 c w + cylJac23 c w * cylInvJac33 c w) *
              (cylJac32 c w * cylInvJac22 c w + cylJac33 c w * cylInvJac32 c w)) * v23 +
            (cylJac22 c w * cylInvJac22 c w + cylJac23 c w * cylInvJac32 c w) *
              (cylJac22 c w * cylInvJac23 c w + cylJac23 c w * cylInvJac33 c w) * v22 +
            (cylJac32 c w * cylInvJac22 c w + cylJac33 c w * cylInvJac32 c w) *
              (cylJac32 c w * cylInvJac23 c w + cylJac33 c w * cylInvJac33 c w) * v33 := by
              rw [m1, m2, m3, m4]; ring
        _ = cylInvJac22 c w * cylInvJac23 c w * ((cylJac22 c w) ^ 2 * v22 +
              2 * cylJac22 c w * cylJac32 c w * v23 + (cylJac32 c w) ^ 2 * v33) +
            (cylInvJac22 c w * cylInvJac33 c w + cylInvJac23 c w * cylInvJac32 c w) *
              (cylJac22 c w * cylJac23 c w * v22 +
                (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * v23 +
                cylJac32 c w * cylJac33 c w * v33) +
            cylInvJac32 c w * cylInvJac33 c w * ((cylJac23 c w) ^ 2 * v22 +
              2 * cylJac23 c w * cylJac33 c w * v23 + (cylJac33 c w) ^ 2 * v33) := by ring
        _ = 0 := by rw [z22, z23, z33]; ring
    · calc v33 = (cylJac22 c w * cylInvJac23 c w + cylJac23 c w * cylInvJac33 c w) ^ 2 * v22 +
            2 * (cylJac22 c w * cylInvJac23 c w + cylJac23 c w * cylInvJac33 c w) *
              (cylJac32 c w * cylInvJac23 c w + cylJac33 c w * cylInvJac33 c w) * v23 +
            (cylJac32 c w * cylInvJac23 c w + cylJac33 c w * cylInvJac33 c w) ^ 2 * v33 := by
              rw [m2, m4]; ring
        _ = (cylInvJac23 c w) ^ 2 * ((cylJac22 c w) ^ 2 * v22 +
              2 * cylJac22 c w * cylJac32 c w * v23 + (cylJac32 c w) ^ 2 * v33) +
            2 * cylInvJac23 c w * cylInvJac33 c w * (cylJac22 c w * cylJac23 c w * v22 +
              (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * v23 +
              cylJac32 c w * cylJac33 c w * v33) +
            (cylInvJac33 c w) ^ 2 * ((cylJac23 c w) ^ 2 * v22 +
              2 * cylJac23 c w * cylJac33 c w * v23 + (cylJac33 c w) ^ 2 * v33) := by ring
        _ = 0 := by rw [z22, z23, z33]; ring
  intro p _
  by_cases hp : normSq2 p = 0
  · have hp_eq : p = (0, 0) := by
      rcases p with ⟨x, y⟩; unfold normSq2 at hp
      ext <;> dsimp <;> nlinarith [sq_nonneg x, sq_nonneg y]
    subst hp_eq
    have hcd : ContDiff ℝ smoothOrder F22 ∧ ContDiff ℝ smoothOrder F23 ∧
        ContDiff ℝ smoothOrder F33 := by
      have hcdH := fun a d => (H a d).smooth c
      have hw : ContDiff ℝ smoothOrder (fun q : Pt2 => 16 / (1 + normSq2 q) ^ 4) :=
        contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
          fun q => pow_ne_zero 4 (one_add_normSq2_ne_zero q)
      exact ⟨hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcdH a d)),
        hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
            ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcdH a d)),
        hw.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcdH a d))⟩
    let seq : ℕ → Pt2 := fun n => (1 / ((n : ℝ) + 1), 0)
    have hseq_ne : ∀ n : ℕ, normSq2 (seq n) ≠ 0 := fun n => by
      dsimp [seq, normSq2]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      positivity
    have htend : Tendsto seq atTop (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      Tendsto.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
    have hz_seq : ∀ n : ℕ, F22 (seq n) = 0 ∧ F23 (seq n) = 0 ∧ F33 (seq n) = 0 :=
      fun n => hne_zero_pt (seq n) (hseq_ne n)
    have h0_22 : F22 ∘ seq = fun _ : ℕ => (0 : ℝ) := funext fun n => (hz_seq n).1
    have h0_23 : F23 ∘ seq = fun _ : ℕ => (0 : ℝ) := funext fun n => (hz_seq n).2.1
    have h0_33 : F33 ∘ seq = fun _ : ℕ => (0 : ℝ) := funext fun n => (hz_seq n).2.2
    refine ⟨?_, ?_, ?_⟩
    · exact tendsto_nhds_unique (hcd.1.continuous.continuousAt.tendsto.comp htend)
        (h0_22.symm ▸ (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))
    · exact tendsto_nhds_unique (hcd.2.1.continuous.continuousAt.tendsto.comp htend)
        (h0_23.symm ▸ (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))
    · exact tendsto_nhds_unique (hcd.2.2.continuous.continuousAt.tendsto.comp htend)
        (h0_33.symm ▸ (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))
  · exact hne_zero_pt p hp

private lemma disk4_zero_of_cylPullOmega_zero (ω_in : SmoothSphereFn)
    (hω : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, cylPullOmega ω_in true (mkVec4 0 1 z φ) = 0) :
    ∀ (c : Bool), ∀ p ∈ stereoDisk2 4, ω_in.chart c p = 0 := by
  intro c
  have hne_zero_pt : ∀ p : Pt2, normSq2 p ≠ 0 → ω_in.chart c p = 0 := by
    intro p hp_ne
    have hu_pos : 0 < normSq2 p := lt_of_le_of_ne (normSq2_nonneg p) (Ne.symm hp_ne)
    set u := normSq2 p with hu_def
    set r := Real.sqrt u with hr_def
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hu_pos
    have hr_ne : r ≠ 0 := hr_pos.ne'
    have hr_sq : r ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
      rw [hr_def, Real.sq_sqrt hu_pos.le, hu_def, normSq2]
    have hxr_le : |p.1 / r| ≤ 1 := by
      rw [abs_div, abs_of_pos hr_pos, div_le_one hr_pos, hr_def]
      refine Real.abs_le_sqrt ?_
      rw [hu_def, normSq2]; nlinarith [sq_nonneg p.2]
    have hxr_bounds := abs_le.mp hxr_le
    let θ := Real.arccos (p.1 / r)
    let φ := if 0 ≤ p.2 then θ else -θ
    have hcos_φ : Real.cos φ = p.1 / r := by
      dsimp [φ]; split_ifs <;> simp [θ, Real.cos_arccos hxr_bounds.1 hxr_bounds.2]
    have hsin_θ : Real.sin θ = |p.2| / r := by
      dsimp [θ]; rw [Real.sin_arccos]
      have h1 : 1 - (p.1 / r) ^ 2 = (p.2 / r) ^ 2 := by field_simp [hr_ne]; linarith [hr_sq]
      rw [h1, Real.sqrt_sq_eq_abs, abs_div, abs_of_pos hr_pos]
    have hsin_φ : Real.sin φ = p.2 / r := by
      dsimp [φ]; split_ifs with hy
      · rw [hsin_θ, abs_of_nonneg hy]
      · push Not at hy; rw [Real.sin_neg, hsin_θ, abs_of_neg hy]; ring
    let z := poleSign c * (1 - u) / (1 + u)
    have h1pu_pos : 0 < 1 + u := by linarith
    have hz_abs : |z| < 1 := by
      dsimp [z]
      have hε : |poleSign c| = 1 := by cases c <;> simp [poleSign]
      rw [abs_div, abs_mul, hε, one_mul, abs_of_pos h1pu_pos, div_lt_one h1pu_pos, abs_lt]
      exact ⟨by linarith, by linarith⟩
    have hρ_eq : cylRho c z = r := by
      unfold cylRho
      have hε2 : poleSign c ^ 2 = 1 := by cases c <;> simp [poleSign]
      have hquot : (1 - poleSign c * z) / (1 + poleSign c * z) = u := by
        dsimp [z]; field_simp [h1pu_pos.ne']; rw [hε2]; ring
      rw [hquot]
    let w := mkVec4 0 1 z φ
    have hw_band : |w 2| < 1 := by simpa [w] using hz_abs
    have hsx_pt : ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3) = p := by
      ext
      · change cylRho c z * Real.cos φ = p.1; rw [hρ_eq, hcos_φ]; field_simp [hr_ne]
      · change cylRho c z * Real.sin φ = p.2; rw [hρ_eq, hsin_φ]; field_simp [hr_ne]
    have hpt_ne : normSq2 ((cylToStereo4 true w) 2, (cylToStereo4 true w) 3) ≠ 0 :=
      (cylJac_false_eq_stereoJac_true hw_band).1
    have htr_pt := (cylJac_false_eq_stereoJac_true hw_band).2.1
    have ecω : cylPullOmega ω_in c w = cylPullOmega ω_in true w := by
      cases c
      · unfold cylPullOmega; rw [← htr_pt]; exact ω_in.transition _ hpt_ne
      · rfl
    have zω : cylPullOmega ω_in c w = 0 := ecω.trans (hω z (abs_lt.mp hz_abs) φ)
    unfold cylPullOmega at zω
    rwa [hsx_pt] at zω
  intro p _
  by_cases hp : normSq2 p = 0
  · have hp_eq : p = (0, 0) := by
      rcases p with ⟨x, y⟩; unfold normSq2 at hp
      ext <;> dsimp <;> nlinarith [sq_nonneg x, sq_nonneg y]
    subst hp_eq
    let seq : ℕ → Pt2 := fun n => (1 / ((n : ℝ) + 1), 0)
    have hseq_ne : ∀ n : ℕ, normSq2 (seq n) ≠ 0 := fun n => by
      dsimp [seq, normSq2]
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      positivity
    have htend : Tendsto seq atTop (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      Tendsto.prodMk_nhds tendsto_one_div_add_atTop_nhds_zero_nat tendsto_const_nhds
    have h0_ω : (ω_in.chart c) ∘ seq = fun _ : ℕ => (0 : ℝ) :=
      funext fun n => hne_zero_pt (seq n) (hseq_ne n)
    exact tendsto_nhds_unique (((ω_in.smooth c).continuous.continuousAt).tendsto.comp htend)
      (h0_ω.symm ▸ (tendsto_const_nhds (f := atTop) (x := (0 : ℝ))))
  · exact hne_zero_pt p hp

/-- Purely algebraic helper avoiding unfolding large jet expressions inside `ring`/`field_simp`. -/
private lemma cylPullSym_tracefree_alg
    {j22 j23 j32 j33 g0 g1 g2 ng0 ng2 f0 f1 f2 tr r0 r1 r2 : ℝ}
    (hg0 : j22 ^ 2 * g0 + 2 * j22 * j32 * g1 + j32 ^ 2 * g2 = ng0)
    (hg1 : j22 * j23 * g0 + (j22 * j33 + j23 * j32) * g1 + j32 * j33 * g2 = 0)
    (hg2 : j23 ^ 2 * g0 + 2 * j23 * j33 * g1 + j33 ^ 2 * g2 = ng2)
    (hng0 : ng0 ≠ 0) (hng2 : ng2 ≠ 0)
    (hf0 : f0 - (1 / 2 : ℝ) * tr * g0 = 0)
    (hf1 : f1 - (1 / 2 : ℝ) * tr * g1 = 0)
    (hf2 : f2 - (1 / 2 : ℝ) * tr * g2 = 0)
    (hr0 : r0 = j22 ^ 2 * f0 + 2 * j22 * j32 * f1 + j32 ^ 2 * f2)
    (hr1 : r1 = j22 * j23 * f0 + (j22 * j33 + j23 * j32) * f1 + j32 * j33 * f2)
    (hr2 : r2 = j23 ^ 2 * f0 + 2 * j23 * j33 * f1 + j33 ^ 2 * f2) :
    ng0⁻¹ * r0 - ng2⁻¹ * r2 = 0 ∧ r1 = 0 := by
  have e0 : f0 = (1 / 2 : ℝ) * tr * g0 := sub_eq_zero.mp hf0
  have e1 : f1 = (1 / 2 : ℝ) * tr * g1 := sub_eq_zero.mp hf1
  have e2 : f2 = (1 / 2 : ℝ) * tr * g2 := sub_eq_zero.mp hf2
  have s0 : r0 = (1 / 2 : ℝ) * tr * ng0 := by
    rw [hr0, e0, e1, e2, ← hg0]; ring
  have s1 : r1 = 0 := by
    rw [hr1, e0, e1, e2]; linear_combination ((1 / 2 : ℝ) * tr) * hg1
  have s2 : r2 = (1 / 2 : ℝ) * tr * ng2 := by
    rw [hr2, e0, e1, e2, ← hg2]; ring
  refine ⟨?_, s1⟩
  rw [s0, s2]; field_simp [hng0, hng2]; ring

/-- Cylindrical initial Stage-0 perturbations and Stage-2/Stage-5 RHS extractors on `cylUnitKerrVacJet b`. -/
private def cylPSubInitJet (b : ℝ) (Hc22 Hc23 Hc33 : Vec4 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    g22 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * Hc22 z
    g23 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * Hc23 z
    g33 := fun z => unitKerrKappa b * kerrExpWeight b (-2) z * Hc33 z }

private def cylQShearSym2InitJet (b : ℝ) (Hc22 Hc23 Hc33 : Vec4 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    g22 := fun z => kerrExpWeight b (-1) z * Hc22 z
    g23 := fun z => kerrExpWeight b (-1) z * Hc23 z
    g33 := fun z => kerrExpWeight b (-1) z * Hc33 z }

private def cylQShearOmegaInitJet (b : ℝ) (ωc : Vec4 → ℝ) : DoubleNullJetData4 :=
  { zeroJetData4 with
    Ω₀ := fun z => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) z * ωc z }

private def cylF5RHS (b : ℝ) (δJ₀ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J_C := cylUnitKerrVacJet b
  genLinStage5SymRHS J_C
    (genLinStage4Step J_C
      (genLinStage3Step (-unitKerrKappa b) J_C
        (genLinStage2Step (-unitKerrKappa b) J_C
          (genLinStage1Step (-2 * unitKerrKappa b) J_C δJ₀)))) z i

private def cylF2RHS (b : ℝ) (δJ₀ : DoubleNullJetData4) (z : Vec4) (i : Fin 3) : ℝ :=
  let J_C := cylUnitKerrVacJet b
  genLinStage2RHS J_C (genLinStage1Step (-unitKerrKappa b) J_C δJ₀) z i

/-- **Global Chart-Independent Cylindrical PDE Reduction of `ker (subextremalPSubCLM)`**:
Every `x ∈ ker (subextremalPSubCLM b hb s)` lifts to smooth `halfTurn2`-even potentials `f₁, f₂`
(`⊥ {1, ω₂}`) whose global cylindrical horizon shear `(Hc22, Hc23, Hc33)` is `π`-periodic in `φ`,
`cylKerrG`-tracefree, and satisfies the tracefree cylindrical Stage-5 equation across all
`(z, φ) ∈ (-1, 1) × ℝ`; and vanishing of `(Hc22, Hc23)` on `(-1, 1) × ℝ` implies `x = 0`. -/
private theorem ker_subextremalPSubCLM_cylindrical (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (hx : subextremalPSubCLM b hb s x = 0) :
    ∃ (f₁ f₂ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      let H₂ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let Hc22 := cylPullH22 H₂ true
      let Hc23 := cylPullH23 H₂ true
      let Hc33 := cylPullH33 H₂ true
      let δJ₀ := cylPSubInitJet b Hc22 Hc23 Hc33
      (∀ w : Vec4,
        Hc22 (w + Real.pi • basisVec4 3) = Hc22 w ∧
        Hc23 (w + Real.pi • basisVec4 3) = Hc23 w ∧
        Hc33 (w + Real.pi • basisVec4 3) = Hc33 w) ∧
      (∀ w : Vec4, |w 2| < 1 →
        cylKerrG33_1D b (w 2) * Hc22 w + cylKerrG22_1D b (w 2) * Hc33 w = 0) ∧
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        let w := mkVec4 0 1 z φ
        (cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ₀ w 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ₀ w 2 = 0 ∧
        cylF5RHS b δJ₀ w 1 = 0) ∧
      ((∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
          Hc22 (mkVec4 0 1 z φ) = 0 ∧ Hc23 (mkVec4 0 1 z φ) = 0) → x = 0) := by
  obtain ⟨f₁, f₂, hf₁, hf₂, ho1, hw1, ho2, hw2, _, _, hH_ht, hH_tr, hpt, hinj⟩ :=
    ker_subextremalPSubCLM_pointwise b hb s x hx
  let H₂ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
  let H22 := fun c => planar22OfKilling c (fun a d => (H₂ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₂ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₂ a d).chart c)
  let Hc22 := cylPullH22 H₂ true
  let Hc23 := cylPullH23 H₂ true
  let Hc33 := cylPullH33 H₂ true
  let δJ₀ := cylPSubInitJet b Hc22 Hc23 Hc33
  refine ⟨f₁, f₂, hf₁, hf₂, ho1, hw1, ho2, hw2, ?_, ?_, ?_, ?_⟩
  · intro w
    obtain ⟨e1, e2, e3, _⟩ := cylPullH_and_omega_add_pi H₂ (thetaConfInvSmooth b) true
      (hH_ht true)
      (fun p => by
        change (thetaConfFactor b (halfTurn2 p))⁻¹ = (thetaConfFactor b p)⁻¹
        have hn : normSq2 (halfTurn2 p) = normSq2 p := by unfold halfTurn2 normSq2; dsimp; ring
        have htf : normSq2 (thetaFwd b (halfTurn2 p)) = normSq2 (thetaFwd b p) := by
          rw [thetaFwd_halfTurn2]; unfold halfTurn2 normSq2; dsimp; ring
        have hW : unitKerrW b (halfTurn2 p) = unitKerrW b p := by
          unfold unitKerrW; rw [hn]
        unfold thetaConfFactor; rw [hn, htf, hW]) w
    exact ⟨e1, e2, e3⟩
  · intro w hw; exact cylPullH_tracefree_on_band b hb H₂ true (hH_tr true) hw
  · intro z hz φ
    let c : Bool := decide (0 < z)
    let w := mkVec4 0 1 z φ
    have hw_slab : w ∈ cylSlab4 c := by
      unfold cylSlab4
      by_cases hpos : 0 < z
      · simp only [c, hpos, decide_true, ↓reduceIte, Set.mem_ofPred, w, mkVec4_one, mkVec4_two]
        exact ⟨by norm_num, by norm_num, by linarith, hz.2⟩
      · simp only [c, hpos, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred,
          w, mkVec4_one, mkVec4_two]
        exact ⟨by norm_num, by norm_num, hz.1, by linarith⟩
    have hw_band : |w 2| < 1 := cylSlab4_sub_band c hw_slab
    have hbg := cylPullback_unitKerrVacJet_eq_on b hb c
    have hH_cd_c :
        ContDiff ℝ smoothOrder (H22 c) ∧
        ContDiff ℝ smoothOrder (H23 c) ∧
        ContDiff ℝ smoothOrder (H33 c) := by
      have hcd := fun a d => (H₂ a d).smooth c
      have hwt : ContDiff ℝ smoothOrder (fun q : Pt2 => 16 / (1 + normSq2 q) ^ 4) :=
        contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
          fun q => pow_ne_zero 4 (one_add_normSq2_ne_zero q)
      exact ⟨hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
        hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
            ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
        hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
    let δJS₀ := pSubInitJet b (H22 c) (H23 c) (H33 c)
    have hS0 : JetSmoothOn4 δJS₀ :=
      jetFamilySmoothOn4_pSub b
        (F22 := fun _ => H22 c) (F23 := fun _ => H23 c) (F33 := fun _ => H33 c)
        (hH_cd_c.1.comp contDiff_snd) (hH_cd_c.2.1.comp contDiff_snd)
        (hH_cd_c.2.2.comp contDiff_snd)
    have heq0 : JetDataEqOn4 (cylSlab4 c) δJ₀ (cylPullbackJetData4 c δJS₀) := by
      intro u hu
      have hub : |u 2| < 1 := cylSlab4_sub_band c hu
      obtain ⟨ec22, ec23, ec33, _⟩ := cylPullH_eq_true_on_band H₂ (thetaConfInvSmooth b) c hub
      have hk_eq : kerrExpWeight b (-2) (cylToStereo4 c u) = kerrExpWeight b (-2) u := by
        simp [kerrExpWeight, cylToStereo4]
      have hz0 : cylPullVec2 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec2]
      have hz1 : cylPullVec3 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec3]
      have hs0 : cylPullSym22 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym22]
      have hs1 : cylPullSym23 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym23]
      have hs2 : cylPullSym33 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym33]
      refine ⟨rfl, ?_, ?_, ?_, hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl,
        hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl, hz0.symm, hz1.symm, rfl⟩
      · change unitKerrKappa b * kerrExpWeight b (-2) u * cylPullH22 H₂ true u =
          cylPullSym22 c δJS₀.g22 δJS₀.g23 δJS₀.g33 u
        rw [← ec22]
        unfold cylPullH22 cylPullSym22; dsimp only [δJS₀, pSubInitJet, H22, H23, H33]
        rw [hk_eq]; ring
      · change unitKerrKappa b * kerrExpWeight b (-2) u * cylPullH23 H₂ true u =
          cylPullSym23 c δJS₀.g22 δJS₀.g23 δJS₀.g33 u
        rw [← ec23]
        unfold cylPullH23 cylPullSym23; dsimp only [δJS₀, pSubInitJet, H22, H23, H33]
        rw [hk_eq]; ring
      · change unitKerrKappa b * kerrExpWeight b (-2) u * cylPullH33 H₂ true u =
          cylPullSym33 c δJS₀.g22 δJS₀.g23 δJS₀.g33 u
        rw [← ec33]
        unfold cylPullH33 cylPullSym33; dsimp only [δJS₀, pSubInitJet, H22, H23, H33]
        rw [hk_eq]; ring
    have heq1 := (linStages_cylPullback_on (-2 * unitKerrKappa b) b hb c hS0 hbg heq0).1
    have hS1 := jetSmoothOn4_linStage1Step (-2 * unitKerrKappa b) b hb c hS0
    have heq2 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hS1 hbg heq1).2.2.1
    have hS2 := jetSmoothOn4_linStage2Step b hb c hS1
    have heq3 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hS2 hbg heq2).2.2.2.1
    have hS3 := jetSmoothOn4_linStage3Step b hb c hS2
    have heq4 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hS3 hbg heq3).2.2.2.2.1
    have hS4 := jetSmoothOn4_linStage4Step b hb c hS3
    obtain ⟨r5_0, r5_1, r5_2⟩ :=
      (linStages_cylPullback_on (-unitKerrKappa b) b hb c hS4 hbg heq4).2.2.2.2.2 w hw_slab
    let p : Pt2 := ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)
    have hsw : cylToStereo4 c w = slicePt4 p := by
      ext i; fin_cases i <;> simp [cylToStereo4, slicePt4, p, w]
    have hp_disk : p ∈ stereoDisk2 4 := (mapsTo_cylToStereo4_cylSlab4 c hw_slab).2
    obtain ⟨hF0, hF1, hF2⟩ := hpt c p hp_disk
    obtain ⟨_, eg22, eg23, eg33⟩ := cylPullback_unitKerrVacJet_stage0_on b hb c hw_band
    obtain ⟨ug22, ug23, ug33⟩ := unitKerrSlice_collarG_eq b (le_of_lt hb) c (slicePt4 p)
    have hJS_g22 : (unitKerrVacJet b hb c).g22 (cylToStereo4 c w) = unitKerrHorG22 b p := by
      rw [hsw]; exact ug22
    have hJS_g23 : (unitKerrVacJet b hb c).g23 (cylToStereo4 c w) = unitKerrHorG23 b p := by
      rw [hsw]; exact ug23
    have hJS_g33 : (unitKerrVacJet b hb c).g33 (cylToStereo4 c w) = unitKerrHorG33 b p := by
      rw [hsw]; exact ug33
    have hw2_eq : w 2 = z := by simp [w]
    have hgN0 : (cylJac22 c w) ^ 2 * unitKerrHorG22 b p +
        2 * cylJac22 c w * cylJac32 c w * unitKerrHorG23 b p +
        (cylJac32 c w) ^ 2 * unitKerrHorG33 b p = cylKerrG22_1D b z := by
      have h := eg22.symm
      change cylPullSym22 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 w = cylKerrG22_1D b (w 2) at h
      unfold cylPullSym22 at h; dsimp only at h
      rwa [hJS_g22, hJS_g23, hJS_g33, hw2_eq] at h
    have hgN1 : cylJac22 c w * cylJac23 c w * unitKerrHorG22 b p +
        (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * unitKerrHorG23 b p +
        cylJac32 c w * cylJac33 c w * unitKerrHorG33 b p = 0 := by
      have h := eg23.symm
      change cylPullSym23 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 w = 0 at h
      unfold cylPullSym23 at h; dsimp only at h
      rwa [hJS_g22, hJS_g23, hJS_g33] at h
    have hgN2 : (cylJac23 c w) ^ 2 * unitKerrHorG22 b p +
        2 * cylJac23 c w * cylJac33 c w * unitKerrHorG23 b p +
        (cylJac33 c w) ^ 2 * unitKerrHorG33 b p = cylKerrG33_1D b z := by
      have h := eg33.symm
      change cylPullSym33 c (unitKerrVacJet b hb c).g22 (unitKerrVacJet b hb c).g23
        (unitKerrVacJet b hb c).g33 w = cylKerrG33_1D b (w 2) at h
      unfold cylPullSym33 at h; dsimp only at h
      rwa [hJS_g22, hJS_g23, hJS_g33, hw2_eq] at h
    have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hg22_ne : cylKerrG22_1D b z ≠ 0 := ne_of_gt (by unfold cylKerrG22_1D; positivity)
    have hg33_ne : cylKerrG33_1D b z ≠ 0 := ne_of_gt (by unfold cylKerrG33_1D; positivity)
    have hr0 : cylF5RHS b δJ₀ w 0 =
        (cylJac22 c w) ^ 2 * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          2 * cylJac22 c w * cylJac32 c w * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          (cylJac32 c w) ^ 2 * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p := by
      unfold cylF5RHS; rw [r5_0]; unfold cylPullSym22; dsimp only; rw [hsw]; rfl
    have hr1 : cylF5RHS b δJ₀ w 1 =
        cylJac22 c w * cylJac23 c w * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
            kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          cylJac32 c w * cylJac33 c w * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p := by
      unfold cylF5RHS; rw [r5_1]; unfold cylPullSym23; dsimp only; rw [hsw]; rfl
    have hr2 : cylF5RHS b δJ₀ w 2 =
        (cylJac23 c w) ^ 2 * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          2 * cylJac23 c w * cylJac33 c w * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          (cylJac33 c w) ^ 2 * kerrF5Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p := by
      unfold cylF5RHS; rw [r5_2]; unfold cylPullSym33; dsimp only; rw [hsw]; rfl
    exact cylPullSym_tracefree_alg hgN0 hgN1 hgN2 hg22_ne hg33_ne hF0 hF1 hF2 hr0 hr1 hr2
  · intro hzero
    refine hinj (disk4_zero_of_cylPullH_zero H₂
      (fun z hz φ => (hzero z hz φ).1)
      (fun z hz φ => (hzero z hz φ).2)
      (fun z hz φ => ?_))
    have hw_band : |(mkVec4 0 1 z φ) 2| < 1 := by
      simpa [mkVec4_two, abs_lt] using hz
    have htr_z := cylPullH_tracefree_on_band b hb H₂ true (hH_tr true) hw_band
    simp only [mkVec4_two] at htr_z
    rw [(hzero z hz φ).1, mul_zero, zero_add] at htr_z
    have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hg22_ne : cylKerrG22_1D b z ≠ 0 := ne_of_gt (by unfold cylKerrG22_1D; positivity)
    exact (mul_eq_zero.mp htr_z).resolve_left hg22_ne

/-- **Global Chart-Independent Cylindrical PDE Reduction of `ker (subextremalQShearCLM)`**:
Every `x ∈ ker (subextremalQShearCLM b hb s)` lifts to smooth `halfTurn2`-even potentials
`f₁, f₂, g₀` (`f₁, f₂ ⊥ {1, ω₂}`) whose global cylindrical horizon data `(Hc22, Hc23, Hc33, ωc)`
is `π`-periodic in `φ`, `cylKerrG`-tracefree, and satisfies `cylF2Sym2 + cylF2Omega = 0` across all
`(z, φ) ∈ (-1, 1) × ℝ`; and vanishing of `(Hc22, Hc23, ωc)` on `(-1, 1) × ℝ` implies `x = 0`. -/
private theorem ker_subextremalQShearCLM_cylindrical (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (hx : subextremalQShearCLM b hb s x = 0) :
    ∃ (f₁ f₂ g₀ : SmoothSphereFn),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      SmoothSphereFn.halfTurnLinear g₀ = g₀ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      let H₁ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
      let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
      let Hc22 := cylPullH22 H₁ true
      let Hc23 := cylPullH23 H₁ true
      let Hc33 := cylPullH33 H₁ true
      let ωc := cylPullOmega ω_in true
      (∀ w : Vec4,
        Hc22 (w + Real.pi • basisVec4 3) = Hc22 w ∧
        Hc23 (w + Real.pi • basisVec4 3) = Hc23 w ∧
        Hc33 (w + Real.pi • basisVec4 3) = Hc33 w ∧
        ωc (w + Real.pi • basisVec4 3) = ωc w) ∧
      (∀ w : Vec4, |w 2| < 1 →
        cylKerrG33_1D b (w 2) * Hc22 w + cylKerrG22_1D b (w 2) * Hc33 w = 0) ∧
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
        let w := mkVec4 0 1 z φ
        cylF2RHS b (cylQShearSym2InitJet b Hc22 Hc23 Hc33) w i +
          cylF2RHS b (cylQShearOmegaInitJet b ωc) w i = 0) ∧
      ((∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
          Hc22 (mkVec4 0 1 z φ) = 0 ∧ Hc23 (mkVec4 0 1 z φ) = 0 ∧
            ωc (mkVec4 0 1 z φ) = 0) → x = 0) := by
  obtain ⟨f₁, f₂, g₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2, _, _, _, hH_ht, hH_tr, hpt, hinj⟩ :=
    ker_subextremalQShearCLM_pointwise b hb s x hx
  let H₁ := unifPullSym2Smooth b (roundSpin2SynthSmooth f₁ f₂)
  let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
  let H22 := fun c => planar22OfKilling c (fun a d => (H₁ a d).chart c)
  let H23 := fun c => planar23OfKilling c (fun a d => (H₁ a d).chart c)
  let H33 := fun c => planar33OfKilling c (fun a d => (H₁ a d).chart c)
  let Hc22 := cylPullH22 H₁ true
  let Hc23 := cylPullH23 H₁ true
  let Hc33 := cylPullH33 H₁ true
  let ωc := cylPullOmega ω_in true
  refine ⟨f₁, f₂, g₀, hf₁, hf₂, hg₀, ho1, hw1, ho2, hw2, ?_, ?_, ?_, ?_⟩
  · intro w
    exact cylPullH_and_omega_add_pi H₁ ω_in true
      (fun p => ⟨(hH_ht true p).1, (hH_ht true p).2.1, (hH_ht true p).2.2.1⟩)
      (fun p => (hH_ht true p).2.2.2) w
  · intro w hw; exact cylPullH_tracefree_on_band b hb H₁ true (hH_tr true) hw
  · intro z hz φ i
    let c : Bool := decide (0 < z)
    let w := mkVec4 0 1 z φ
    have hw_slab : w ∈ cylSlab4 c := by
      unfold cylSlab4
      by_cases hpos : 0 < z
      · simp only [c, hpos, decide_true, ↓reduceIte, Set.mem_ofPred, w, mkVec4_one, mkVec4_two]
        exact ⟨by norm_num, by norm_num, by linarith, hz.2⟩
      · simp only [c, hpos, decide_false, Bool.false_eq_true, ↓reduceIte, Set.mem_ofPred,
          w, mkVec4_one, mkVec4_two]
        exact ⟨by norm_num, by norm_num, hz.1, by linarith⟩
    have hbg := cylPullback_unitKerrVacJet_eq_on b hb c
    have hH_cd_c :
        ContDiff ℝ smoothOrder (H22 c) ∧
        ContDiff ℝ smoothOrder (H23 c) ∧
        ContDiff ℝ smoothOrder (H33 c) := by
      have hcd := fun a d => (H₁ a d).smooth c
      have hwt : ContDiff ℝ smoothOrder (fun q : Pt2 => 16 / (1 + normSq2 q) ^ 4) :=
        contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
          fun q => pow_ne_zero 4 (one_add_normSq2_ne_zero q)
      exact ⟨hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d)),
        hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
            ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d)),
        hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
          ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))⟩
    let δJS_s := qShearSym2InitJet b (H22 c) (H23 c) (H33 c)
    let δJS_o := qShearOmegaInitJet b (ω_in.chart c)
    have hSs0 : JetSmoothOn4 δJS_s :=
      jetFamilySmoothOn4_qShearSym2 b
        (F22 := fun _ => H22 c) (F23 := fun _ => H23 c) (F33 := fun _ => H33 c)
        (hH_cd_c.1.comp contDiff_snd) (hH_cd_c.2.1.comp contDiff_snd)
        (hH_cd_c.2.2.comp contDiff_snd)
    have hSo0 : JetSmoothOn4 δJS_o :=
      jetFamilySmoothOn4_qShearOmega b (Fω := fun _ => ω_in.chart c)
        ((ω_in.smooth c).comp contDiff_snd)
    have heq_s0 : JetDataEqOn4 (cylSlab4 c)
        (cylQShearSym2InitJet b Hc22 Hc23 Hc33) (cylPullbackJetData4 c δJS_s) := by
      intro u hu
      have hub : |u 2| < 1 := cylSlab4_sub_band c hu
      obtain ⟨ec22, ec23, ec33, _⟩ := cylPullH_eq_true_on_band H₁ ω_in c hub
      have hk_eq : kerrExpWeight b (-1) (cylToStereo4 c u) = kerrExpWeight b (-1) u := by
        simp [kerrExpWeight, cylToStereo4]
      have hz0 : cylPullVec2 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec2]
      have hz1 : cylPullVec3 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec3]
      have hs0 : cylPullSym22 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym22]
      have hs1 : cylPullSym23 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym23]
      have hs2 : cylPullSym33 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym33]
      refine ⟨rfl, ?_, ?_, ?_, hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl,
        hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl, hz0.symm, hz1.symm, rfl⟩
      · change kerrExpWeight b (-1) u * cylPullH22 H₁ true u =
          cylPullSym22 c δJS_s.g22 δJS_s.g23 δJS_s.g33 u
        rw [← ec22]
        unfold cylPullH22 cylPullSym22; dsimp only [δJS_s, qShearSym2InitJet, H22, H23, H33]
        rw [hk_eq]; ring
      · change kerrExpWeight b (-1) u * cylPullH23 H₁ true u =
          cylPullSym23 c δJS_s.g22 δJS_s.g23 δJS_s.g33 u
        rw [← ec23]
        unfold cylPullH23 cylPullSym23; dsimp only [δJS_s, qShearSym2InitJet, H22, H23, H33]
        rw [hk_eq]; ring
      · change kerrExpWeight b (-1) u * cylPullH33 H₁ true u =
          cylPullSym33 c δJS_s.g22 δJS_s.g23 δJS_s.g33 u
        rw [← ec33]
        unfold cylPullH33 cylPullSym33; dsimp only [δJS_s, qShearSym2InitJet, H22, H23, H33]
        rw [hk_eq]; ring
    have heq_o0 : JetDataEqOn4 (cylSlab4 c)
        (cylQShearOmegaInitJet b ωc) (cylPullbackJetData4 c δJS_o) := by
      intro u hu
      have hub : |u 2| < 1 := cylSlab4_sub_band c hu
      obtain ⟨_, _, _, ecω⟩ := cylPullH_eq_true_on_band H₁ ω_in c hub
      have hk_eq : kerrExpWeight b (-1 / 2) (cylToStereo4 c u) = kerrExpWeight b (-1 / 2) u := by
        simp [kerrExpWeight, cylToStereo4]
      have hz0 : cylPullVec2 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec2]
      have hz1 : cylPullVec3 c (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullVec3]
      have hs0 : cylPullSym22 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym22]
      have hs1 : cylPullSym23 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym23]
      have hs2 : cylPullSym33 c (fun _ => 0) (fun _ => 0) (fun _ => 0) u = 0 := by simp [cylPullSym33]
      refine ⟨?_, hs0.symm, hs1.symm, hs2.symm, hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm,
        rfl, hz0.symm, hz1.symm, hs0.symm, hs1.symm, hs2.symm, rfl, hz0.symm, hz1.symm, rfl⟩
      change (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) u * cylPullOmega ω_in true u =
        δJS_o.Ω₀ (cylToStereo4 c u)
      rw [← ecω]
      unfold cylPullOmega; dsimp only [δJS_o, qShearOmegaInitJet]
      rw [hk_eq]
    have heq_s1 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hSs0 hbg heq_s0).1
    have hSs1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hSs0
    obtain ⟨rs0, rs1, rs2⟩ :=
      (linStages_cylPullback_on (-unitKerrKappa b) b hb c hSs1 hbg heq_s1).2.1 w hw_slab
    have heq_o1 := (linStages_cylPullback_on (-unitKerrKappa b) b hb c hSo0 hbg heq_o0).1
    have hSo1 := jetSmoothOn4_linStage1Step (-unitKerrKappa b) b hb c hSo0
    obtain ⟨ro0, ro1, ro2⟩ :=
      (linStages_cylPullback_on (-unitKerrKappa b) b hb c hSo1 hbg heq_o1).2.1 w hw_slab
    let p : Pt2 := ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)
    have hsw : cylToStereo4 c w = slicePt4 p := by
      ext j; fin_cases j <;> simp [cylToStereo4, slicePt4, p, w]
    have hp_disk : p ∈ stereoDisk2 4 := (mapsTo_cylToStereo4_cylSlab4 c hw_slab).2
    have hpt0 := hpt c 0 p hp_disk
    have hpt1 := hpt c 1 p hp_disk
    have hpt2 := hpt c 2 p hp_disk
    generalize hs0_g : kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p = fs0 at hpt0 ⊢
    generalize hs1_g : kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p = fs1 at hpt1 ⊢
    generalize hs2_g : kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p = fs2 at hpt2 ⊢
    generalize ho0_g : kerrF2OmegaPointwise b hb c (ω_in.chart c) 0 p = fo0 at hpt0 ⊢
    generalize ho1_g : kerrF2OmegaPointwise b hb c (ω_in.chart c) 1 p = fo1 at hpt1 ⊢
    generalize ho2_g : kerrF2OmegaPointwise b hb c (ω_in.chart c) 2 p = fo2 at hpt2 ⊢
    fin_cases i
    · unfold cylF2RHS; dsimp only [Fin.zero_eta, Fin.isValue]
      rw [rs0, ro0]; unfold cylPullSym22; dsimp only; rw [hsw]
      change ((cylJac22 c w) ^ 2 * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          2 * cylJac22 c w * cylJac32 c w * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          (cylJac32 c w) ^ 2 * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p) +
        ((cylJac22 c w) ^ 2 * kerrF2OmegaPointwise b hb c (ω_in.chart c) 0 p +
          2 * cylJac22 c w * cylJac32 c w * kerrF2OmegaPointwise b hb c (ω_in.chart c) 1 p +
          (cylJac32 c w) ^ 2 * kerrF2OmegaPointwise b hb c (ω_in.chart c) 2 p) = 0
      rw [hs0_g, hs1_g, hs2_g, ho0_g, ho1_g, ho2_g]
      linear_combination
        ((cylJac22 c w) ^ 2) * hpt0 +
        (2 * cylJac22 c w * cylJac32 c w) * hpt1 +
        ((cylJac32 c w) ^ 2) * hpt2
    · unfold cylF2RHS; dsimp only [Fin.mk_one, Fin.isValue]
      rw [rs1, ro1]; unfold cylPullSym23; dsimp only; rw [hsw]
      change (cylJac22 c w * cylJac23 c w * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
            kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          cylJac32 c w * cylJac33 c w * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p) +
        (cylJac22 c w * cylJac23 c w * kerrF2OmegaPointwise b hb c (ω_in.chart c) 0 p +
          (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
            kerrF2OmegaPointwise b hb c (ω_in.chart c) 1 p +
          cylJac32 c w * cylJac33 c w * kerrF2OmegaPointwise b hb c (ω_in.chart c) 2 p) = 0
      rw [hs0_g, hs1_g, hs2_g, ho0_g, ho1_g, ho2_g]
      linear_combination
        (cylJac22 c w * cylJac23 c w) * hpt0 +
        (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) * hpt1 +
        (cylJac32 c w * cylJac33 c w) * hpt2
    · unfold cylF2RHS; dsimp only [Fin.reduceFinMk, Fin.isValue]
      rw [rs2, ro2]; unfold cylPullSym33; dsimp only; rw [hsw]
      change ((cylJac23 c w) ^ 2 * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 0 p +
          2 * cylJac23 c w * cylJac33 c w * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 1 p +
          (cylJac33 c w) ^ 2 * kerrF2Sym2Pointwise b hb c (H22 c) (H23 c) (H33 c) 2 p) +
        ((cylJac23 c w) ^ 2 * kerrF2OmegaPointwise b hb c (ω_in.chart c) 0 p +
          2 * cylJac23 c w * cylJac33 c w * kerrF2OmegaPointwise b hb c (ω_in.chart c) 1 p +
          (cylJac33 c w) ^ 2 * kerrF2OmegaPointwise b hb c (ω_in.chart c) 2 p) = 0
      rw [hs0_g, hs1_g, hs2_g, ho0_g, ho1_g, ho2_g]
      linear_combination
        ((cylJac23 c w) ^ 2) * hpt0 +
        (2 * cylJac23 c w * cylJac33 c w) * hpt1 +
        ((cylJac33 c w) ^ 2) * hpt2
  · intro hzero
    have hH_disk := disk4_zero_of_cylPullH_zero H₁
      (fun z hz φ => (hzero z hz φ).1)
      (fun z hz φ => (hzero z hz φ).2.1)
      (fun z hz φ => by
        have hw_band : |(mkVec4 0 1 z φ) 2| < 1 := by
          simpa [mkVec4_two, abs_lt] using hz
        have htr_z := cylPullH_tracefree_on_band b hb H₁ true (hH_tr true) hw_band
        simp only [mkVec4_two] at htr_z
        rw [(hzero z hz φ).1, mul_zero, zero_add] at htr_z
        have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
        have hg22_ne : cylKerrG22_1D b z ≠ 0 := ne_of_gt (by unfold cylKerrG22_1D; positivity)
        exact (mul_eq_zero.mp htr_z).resolve_left hg22_ne)
    have hω_disk := disk4_zero_of_cylPullOmega_zero ω_in fun z hz φ => (hzero z hz φ).2.2
    exact hinj fun c p hp =>
      ⟨(hH_disk c p hp).1, (hH_disk c p hp).2.1, (hH_disk c p hp).2.2, hω_disk c p hp⟩


/-! ##### 6B.2c-2. Azimuthal Fourier Modes and Stage-by-Stage `shiftPhi4` / `avgPhi` Commutation -/

private def azimCoeff (m : ℤ) (f : ℝ → ℝ) : ℂ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)

private lemma azimCoeff_odd_eq_zero_of_add_pi {m : ℤ} (hm : Odd m) {f : ℝ → ℝ}
    (hcont : Continuous f) (hpi : ∀ φ : ℝ, f (φ + Real.pi) = f φ) :
    azimCoeff m f = 0 := by
  unfold azimCoeff
  have hint : ∀ a b : ℝ,
      IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ))
        volume a b := fun a b =>
    ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul
      (Complex.continuous_ofReal.comp hcont)).intervalIntegrable a b
  have hsplit : (∫ φ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)) =
      (∫ φ in (0 : ℝ)..Real.pi,
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)) +
      (∫ φ in Real.pi..(2 * Real.pi),
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)) :=
    (intervalIntegral.integral_add_adjacent_intervals (hint 0 Real.pi)
      (hint Real.pi (2 * Real.pi))).symm
  rw [hsplit]
  have h2pi : (2 : ℝ) * Real.pi = Real.pi + Real.pi := by ring
  have h0pi : (0 : ℝ) + Real.pi = Real.pi := by ring
  have hshift : (∫ φ in Real.pi..(2 * Real.pi),
      Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)) =
      ∫ φ in (0 : ℝ)..Real.pi,
        Complex.exp (-Complex.I * (m : ℂ) * ((φ + Real.pi : ℝ) : ℂ)) *
          (f (φ + Real.pi) : ℂ) := by
    have hc := intervalIntegral.integral_comp_add_right
      (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ))
      Real.pi (a := 0) (b := Real.pi)
    rw [h0pi, ← h2pi] at hc
    exact hc.symm
  rw [hshift]
  rcases hm with ⟨k, rfl⟩
  have hexp_odd : ∀ φ : ℝ,
      Complex.exp (-Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * ((φ + Real.pi : ℝ) : ℂ)) =
        -Complex.exp (-Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * (φ : ℂ)) := by
    intro φ
    have h1 : -Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * ((φ + Real.pi : ℝ) : ℂ) =
        -Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * (φ : ℂ) +
          (((-k : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) -
          (Real.pi : ℂ) * Complex.I := by push_cast; ring
    rw [h1, sub_eq_add_neg, Complex.exp_add, Complex.exp_add,
      Complex.exp_int_mul_two_pi_mul_I (-k), mul_one,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one, mul_neg_one]
  have hneg : (∫ φ in (0 : ℝ)..Real.pi,
      Complex.exp (-Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * ((φ + Real.pi : ℝ) : ℂ)) *
        (f (φ + Real.pi) : ℂ)) =
      -(∫ φ in (0 : ℝ)..Real.pi,
        Complex.exp (-Complex.I * (((2 * k + 1 : ℤ) : ℂ)) * (φ : ℂ)) * (f φ : ℂ)) := by
    simp_rw [hexp_odd, hpi, neg_mul]
    exact intervalIntegral.integral_neg
  rw [hneg, add_neg_cancel]

private lemma eq_zero_of_forall_azimCoeff_eq_zero {f : ℝ → ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f (2 * Real.pi))
    (hzero : ∀ m : ℤ, azimCoeff m f = 0) :
    ∀ φ : ℝ, f φ = 0 := by
  have hT : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
  let fc : ℝ → ℂ := fun φ => (f φ : ℂ)
  have hfc_cont : Continuous fc := Complex.continuous_ofReal.comp hcont
  have hfc_per : Function.Periodic fc (2 * Real.pi) := fun x => by
    dsimp [fc]; rw [hper x]
  let F_fn : AddCircle (2 * Real.pi) → ℂ := hfc_per.lift
  have hF_cont : Continuous F_fn := continuous_coinduced_dom.mpr hfc_cont
  let F : C(AddCircle (2 * Real.pi), ℂ) := ⟨F_fn, hF_cont⟩
  have hcoeff : ∀ m : ℤ, fourierCoeff (⇑F) m = 0 := by
    intro m
    rw [fourierCoeff_eq_intervalIntegral (⇑F) m 0, zero_add]
    have hint_eq : (∫ x in (0 : ℝ)..(2 * Real.pi),
        (fourier (T := 2 * Real.pi) (-m)) (x : AddCircle (2 * Real.pi)) • F (x : AddCircle (2 * Real.pi))) =
        azimCoeff m f := by
      unfold azimCoeff
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [fourier_coe_apply, smul_eq_mul]
      change Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((-m : ℤ) : ℂ) * (φ : ℂ) /
          ((2 * Real.pi : ℝ) : ℂ)) * (f φ : ℂ) =
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (f φ : ℂ)
      congr 1; congr 1
      push_cast; field_simp [Real.pi_ne_zero]
    rw [hint_eq, hzero m, smul_zero]
  let FL2 := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ℂ F
  have hsum := hasSum_fourier_series_L2 FL2
  have hcoe_ae : (FL2 : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] ⇑F :=
    ContinuousMap.coeFn_toAEEqFun AddCircle.haarAddCircle F
  have hcoeff_L2 : ∀ m : ℤ, fourierCoeff (FL2 : AddCircle (2 * Real.pi) → ℂ) m = 0 := by
    intro m; rw [fourierCoeff_congr_ae hcoe_ae]; exact hcoeff m
  have hterm : (fun i : ℤ => fourierCoeff (↑↑FL2) i • fourierLp (T := 2 * Real.pi) 2 i) =
      fun _ => 0 := by
    ext i; simp [hcoeff_L2 i]
  rw [hterm] at hsum
  have hFL2_zero : FL2 = 0 := hsum.unique hasSum_zero
  have hae_zero : (⇑F : AddCircle (2 * Real.pi) → ℂ) =ᵐ[AddCircle.haarAddCircle] 0 := by
    refine hcoe_ae.symm.trans ?_
    rw [hFL2_zero]
    exact Lp.coeFn_zero ℂ 2 AddCircle.haarAddCircle
  have hF_zero : (⇑F : AddCircle (2 * Real.pi) → ℂ) = 0 :=
    (hF_cont.ae_eq_iff_eq (μ := AddCircle.haarAddCircle) continuous_zero).mp hae_zero
  intro φ
  have hval := congrFun hF_zero (φ : AddCircle (2 * Real.pi))
  change (f φ : ℂ) = 0 at hval
  exact Complex.ofReal_eq_zero.mp hval

private lemma eq_zero_of_forall_even_azimCoeff_eq_zero {f : ℝ → ℝ}
    (hcont : Continuous f) (hpi : ∀ φ : ℝ, f (φ + Real.pi) = f φ)
    (heven : ∀ k : ℤ, azimCoeff (2 * k) f = 0) :
    ∀ φ : ℝ, f φ = 0 := by
  have hper : Function.Periodic f (2 * Real.pi) := fun φ => by
    have h1 : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
    rw [h1, hpi, hpi]
  refine eq_zero_of_forall_azimCoeff_eq_zero hcont hper fun m => ?_
  rcases Int.even_or_odd m with ⟨k, rfl⟩ | hodd
  · rw [← two_mul]; exact heven k
  · exact azimCoeff_odd_eq_zero_of_add_pi hodd hcont hpi

private lemma avgPhi_cos_sin_eq_azimCoeff (m : ℤ) {f : ℝ → ℝ}
    (hcont : Continuous f) (hper : Function.Periodic f (2 * Real.pi)) (φ : ℝ) :
    (∫ τ in (0 : ℝ)..(2 * Real.pi), Real.cos ((m : ℝ) * τ) * f (φ - τ)) =
      (azimCoeff m f * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))).re ∧
    (∫ τ in (0 : ℝ)..(2 * Real.pi), Real.sin ((m : ℝ) * τ) * f (φ - τ)) =
      (azimCoeff m f * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ))).im := by
  let g : ℝ → ℂ := fun ψ =>
    Complex.exp (Complex.I * (m : ℂ) * ((φ : ℂ) - (ψ : ℂ))) * (f ψ : ℂ)
  have hg_cont : Continuous g :=
    (Complex.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub Complex.continuous_ofReal))).mul
      (Complex.continuous_ofReal.comp hcont)
  have hg_per : Function.Periodic g (2 * Real.pi) := fun ψ => by
    dsimp [g]
    rw [hper ψ]
    congr 1
    have h1 : Complex.I * (m : ℂ) * ((φ : ℂ) - ((ψ + 2 * Real.pi : ℝ) : ℂ)) =
        Complex.I * (m : ℂ) * ((φ : ℂ) - (ψ : ℂ)) +
          (((-m : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by
      push_cast; ring
    rw [h1, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I (-m), mul_one]
  -- Change variable `τ ↦ φ - τ` on `[0, 2π]`:
  have hcomp_sub :
      (∫ τ in (0 : ℝ)..(2 * Real.pi), g (φ - τ)) =
        ∫ ψ in (φ - 2 * Real.pi)..φ, g ψ := by
    have hc := intervalIntegral.integral_comp_sub_left g φ (a := 0) (b := 2 * Real.pi)
    rwa [sub_zero] at hc
  have hper_int :
      (∫ ψ in (φ - 2 * Real.pi)..φ, g ψ) = ∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ := by
    have h1 := hg_per.intervalIntegral_add_eq (φ - 2 * Real.pi) 0
    have ha : φ - 2 * Real.pi + 2 * Real.pi = φ := by ring
    have hb : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
    rwa [ha, hb] at h1
  have hg_int_eq : (∫ ψ in (0 : ℝ)..(2 * Real.pi), g ψ) =
      azimCoeff m f * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
    unfold azimCoeff
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr fun ψ _ => ?_
    dsimp [g]
    have hexp : Complex.exp (Complex.I * (m : ℂ) * ((φ : ℂ) - (ψ : ℂ))) =
        Complex.exp (-Complex.I * (m : ℂ) * (ψ : ℂ)) *
          Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [hexp]; ring
  have hconv : (∫ τ in (0 : ℝ)..(2 * Real.pi), g (φ - τ)) =
      azimCoeff m f * Complex.exp (Complex.I * (m : ℂ) * (φ : ℂ)) :=
    (hcomp_sub.trans hper_int).trans hg_int_eq
  have hgt_cont : Continuous (fun τ : ℝ => g (φ - τ)) :=
    hg_cont.comp (continuous_const.sub continuous_id)
  have hgt_int : IntervalIntegrable (fun τ : ℝ => g (φ - τ)) volume 0 (2 * Real.pi) :=
    hgt_cont.intervalIntegrable 0 (2 * Real.pi)
  have hre_int : (∫ τ in (0 : ℝ)..(2 * Real.pi), g (φ - τ)).re =
      ∫ τ in (0 : ℝ)..(2 * Real.pi), (g (φ - τ)).re :=
    (Complex.reCLM.intervalIntegral_comp_comm hgt_int).symm
  have him_int : (∫ τ in (0 : ℝ)..(2 * Real.pi), g (φ - τ)).im =
      ∫ τ in (0 : ℝ)..(2 * Real.pi), (g (φ - τ)).im :=
    (Complex.imCLM.intervalIntegral_comp_comm hgt_int).symm
  have hgt_eval : ∀ τ : ℝ,
      (g (φ - τ)).re = Real.cos ((m : ℝ) * τ) * f (φ - τ) ∧
      (g (φ - τ)).im = Real.sin ((m : ℝ) * τ) * f (φ - τ) := by
    intro τ
    dsimp [g]
    let θ : ℝ := (m : ℝ) * τ
    have hsub : Complex.I * (m : ℂ) * ((φ : ℂ) - ((φ - τ : ℝ) : ℂ)) =
        (θ : ℂ) * Complex.I := by dsimp [θ]; push_cast; ring
    rw [hsub]
    constructor
    · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Complex.exp_ofReal_mul_I_re]
    · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Complex.exp_ofReal_mul_I_im]
  refine ⟨?_, ?_⟩
  · rw [← hconv, hre_int]
    exact intervalIntegral.integral_congr fun τ _ => (hgt_eval τ).1.symm
  · rw [← hconv, him_int]
    exact intervalIntegral.integral_congr fun τ _ => (hgt_eval τ).2.symm


/-! #### Azimuthal Translation `shiftPhi4` and Unconditional Linearized-Stage Equivariance -/

private def shiftPhi4 (τ : ℝ) (w : Vec4) : Vec4 :=
  w - τ • basisVec4 3

@[simp] private lemma shiftPhi4_zero_coord (τ : ℝ) (w : Vec4) : (shiftPhi4 τ w) 0 = w 0 := by
  simp [shiftPhi4, basisVec4_apply]

@[simp] private lemma shiftPhi4_one_coord (τ : ℝ) (w : Vec4) : (shiftPhi4 τ w) 1 = w 1 := by
  simp [shiftPhi4, basisVec4_apply]

@[simp] private lemma shiftPhi4_two_coord (τ : ℝ) (w : Vec4) : (shiftPhi4 τ w) 2 = w 2 := by
  simp [shiftPhi4, basisVec4_apply]

@[simp] private lemma shiftPhi4_three_coord (τ : ℝ) (w : Vec4) : (shiftPhi4 τ w) 3 = w 3 - τ := by
  simp [shiftPhi4, basisVec4_apply]

private lemma projH4_shiftPhi4 (τ : ℝ) (w : Vec4) :
    projH4 (shiftPhi4 τ w) = shiftPhi4 τ (projH4 w) := by
  ext i; fin_cases i <;> simp [projH4, projH4CLM, shiftPhi4, basisVec4_apply]

private lemma kerrExpWeight_shiftPhi4 (b α τ : ℝ) (w : Vec4) :
    kerrExpWeight b α (shiftPhi4 τ w) = kerrExpWeight b α w := by
  simp [kerrExpWeight]

private lemma pderiv4_shiftPhi4 (τ : ℝ) (μ : Fin 4) (f : Vec4 → ℝ) (x : Vec4) :
    pderiv4 μ (fun w => f (shiftPhi4 τ w)) x = pderiv4 μ f (shiftPhi4 τ x) := by
  unfold pderiv4 shiftPhi4
  have hfn : (fun w : Vec4 => f (w - τ • basisVec4 3)) =
      fun w : Vec4 => f (w + (-(τ • basisVec4 3))) := by
    ext w; simp [sub_eq_add_neg]
  rw [hfn, fderiv_comp_add_right, sub_eq_add_neg]

private def shiftPhiJet4 (τ : ℝ) (J : DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   := fun w => J.Ω₀ (shiftPhi4 τ w)
  g22  := fun w => J.g22 (shiftPhi4 τ w)
  g23  := fun w => J.g23 (shiftPhi4 τ w)
  g33  := fun w => J.g33 (shiftPhi4 τ w)
  b12  := fun w => J.b12 (shiftPhi4 τ w)
  b13  := fun w => J.b13 (shiftPhi4 τ w)
  k22  := fun w => J.k22 (shiftPhi4 τ w)
  k23  := fun w => J.k23 (shiftPhi4 τ w)
  k33  := fun w => J.k33 (shiftPhi4 τ w)
  w1   := fun w => J.w1 (shiftPhi4 τ w)
  b22  := fun w => J.b22 (shiftPhi4 τ w)
  b23  := fun w => J.b23 (shiftPhi4 τ w)
  h22  := fun w => J.h22 (shiftPhi4 τ w)
  h23  := fun w => J.h23 (shiftPhi4 τ w)
  h33  := fun w => J.h33 (shiftPhi4 τ w)
  w2   := fun w => J.w2 (shiftPhi4 τ w)
  b32  := fun w => J.b32 (shiftPhi4 τ w)
  b33  := fun w => J.b33 (shiftPhi4 τ w)
  tau3 := fun w => J.tau3 (shiftPhi4 τ w)

private lemma shiftPhiJet4_toStages (τ : ℝ) (J : DoubleNullJetData4) :
    (shiftPhiJet4 τ J).toStage0 = shiftPhiJet4 τ J.toStage0 ∧
    (shiftPhiJet4 τ J).toStage1 = shiftPhiJet4 τ J.toStage1 ∧
    (shiftPhiJet4 τ J).toStage2 = shiftPhiJet4 τ J.toStage2 ∧
    (shiftPhiJet4 τ J).toStage3 = shiftPhiJet4 τ J.toStage3 ∧
    (shiftPhiJet4 τ J).toStage4 = shiftPhiJet4 τ J.toStage4 :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

private lemma jetDoubleNullMetric4_shiftPhi4 (τ : ℝ) (J : DoubleNullJetData4) (w : Vec4) :
    jetDoubleNullMetric4 (shiftPhiJet4 τ J) w = jetDoubleNullMetric4 J (shiftPhi4 τ w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jetDoubleNullMetric4, doubleNullMetric4, jetOmega4, jetBeta2, jetBeta3,
      jetGamma22, jetGamma23, jetGamma33, shiftPhiJet4, projH4_shiftPhi4]

private lemma linJetMetric4_shiftPhi4 (τ : ℝ) (J₀ δJ : DoubleNullJetData4) (w : Vec4) :
    linJetMetric4 (shiftPhiJet4 τ J₀) (shiftPhiJet4 τ δJ) w =
      linJetMetric4 J₀ δJ (shiftPhi4 τ w) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [linJetMetric4, jetBeta2, jetBeta3,
      jetGamma22, jetGamma23, jetGamma33, shiftPhiJet4, projH4_shiftPhi4]

private lemma ricci4_and_linRicci4_shiftPhi4 (τ : ℝ) (g₀ g₁ : Sym2Field4) :
    let sg₀ : Sym2Field4 := fun w => g₀ (shiftPhi4 τ w)
    let sg₁ : Sym2Field4 := fun w => g₁ (shiftPhi4 τ w)
    (∀ w : Vec4, ∀ μ ν : Fin 4, ricci4 sg₀ w μ ν = ricci4 g₀ (shiftPhi4 τ w) μ ν) ∧
    (∀ w : Vec4, ∀ μ ν : Fin 4, linRicci4 sg₀ sg₁ w μ ν = linRicci4 g₀ g₁ (shiftPhi4 τ w) μ ν) ∧
    (∀ w : Vec4, ∀ α μ ν : Fin 4,
      pderiv4 α (fun u => linRicci4 sg₀ sg₁ u μ ν) w =
        pderiv4 α (fun u => linRicci4 g₀ g₁ u μ ν) (shiftPhi4 τ w)) := by
  intro sg₀ sg₁
  have hB : ∀ (g : Sym2Field4) (w : Vec4) (ρ μ ν : Fin 4),
      christoffelB4 (fun u => g (shiftPhi4 τ u)) w ρ μ ν =
        christoffelB4 g (shiftPhi4 τ w) ρ μ ν := by
    intro g w ρ μ ν
    unfold christoffelB4
    rw [pderiv4_shiftPhi4 τ μ (fun y => g y ν ρ) w,
        pderiv4_shiftPhi4 τ ν (fun y => g y μ ρ) w,
        pderiv4_shiftPhi4 τ ρ (fun y => g y μ ν) w]
  have hGam : ∀ (w : Vec4) (σ μ ν : Fin 4),
      christoffel4 sg₀ w σ μ ν = christoffel4 g₀ (shiftPhi4 τ w) σ μ ν := by
    intro w σ μ ν
    rw [christoffel4_eq_sum_christoffelB4, christoffel4_eq_sum_christoffelB4]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hB g₀ w ρ μ ν]
  have hRiem : ∀ (w : Vec4) (σ ρ μ ν : Fin 4),
      riemann4 sg₀ w σ ρ μ ν = riemann4 g₀ (shiftPhi4 τ w) σ ρ μ ν := by
    intro w σ ρ μ ν
    unfold riemann4
    have h1 : (fun z => christoffel4 sg₀ z σ ν ρ) =
        fun z => christoffel4 g₀ (shiftPhi4 τ z) σ ν ρ := funext fun z => hGam z σ ν ρ
    have h2 : (fun z => christoffel4 sg₀ z σ μ ρ) =
        fun z => christoffel4 g₀ (shiftPhi4 τ z) σ μ ρ := funext fun z => hGam z σ μ ρ
    rw [h1, h2,
        pderiv4_shiftPhi4 τ μ (fun y => christoffel4 g₀ y σ ν ρ) w,
        pderiv4_shiftPhi4 τ ν (fun y => christoffel4 g₀ y σ μ ρ) w]
    simp_rw [hGam]
  have hRic : ∀ (w : Vec4) (μ ν : Fin 4),
      ricci4 sg₀ w μ ν = ricci4 g₀ (shiftPhi4 τ w) μ ν := by
    intro w μ ν; unfold ricci4; exact Finset.sum_congr rfl fun σ _ => hRiem w σ μ σ ν
  have hlinInv : ∀ (w : Vec4) (σ ρ : Fin 4),
      linInv4 sg₀ sg₁ w σ ρ = linInv4 g₀ g₁ (shiftPhi4 τ w) σ ρ := fun _ _ _ => rfl
  have hlinGam : ∀ (w : Vec4) (σ μ ν : Fin 4),
      linChristoffel4 sg₀ sg₁ w σ μ ν = linChristoffel4 g₀ g₁ (shiftPhi4 τ w) σ μ ν := by
    intro w σ μ ν
    unfold linChristoffel4
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hB g₁ w ρ μ ν, hB g₀ w ρ μ ν, hlinInv w σ ρ]
  have hlinRiem : ∀ (w : Vec4) (σ ρ μ ν : Fin 4),
      linRiemann4 sg₀ sg₁ w σ ρ μ ν = linRiemann4 g₀ g₁ (shiftPhi4 τ w) σ ρ μ ν := by
    intro w σ ρ μ ν
    unfold linRiemann4
    have h1 : (fun z => linChristoffel4 sg₀ sg₁ z σ ν ρ) =
        fun z => linChristoffel4 g₀ g₁ (shiftPhi4 τ z) σ ν ρ := funext fun z => hlinGam z σ ν ρ
    have h2 : (fun z => linChristoffel4 sg₀ sg₁ z σ μ ρ) =
        fun z => linChristoffel4 g₀ g₁ (shiftPhi4 τ z) σ μ ρ := funext fun z => hlinGam z σ μ ρ
    rw [h1, h2,
        pderiv4_shiftPhi4 τ μ (fun y => linChristoffel4 g₀ g₁ y σ ν ρ) w,
        pderiv4_shiftPhi4 τ ν (fun y => linChristoffel4 g₀ g₁ y σ μ ρ) w]
    simp_rw [hlinGam, hGam]
  have hlinRic : ∀ (w : Vec4) (μ ν : Fin 4),
      linRicci4 sg₀ sg₁ w μ ν = linRicci4 g₀ g₁ (shiftPhi4 τ w) μ ν := by
    intro w μ ν; unfold linRicci4; exact Finset.sum_congr rfl fun σ _ => hlinRiem w σ μ σ ν
  refine ⟨hRic, hlinRic, fun w α μ ν => ?_⟩
  have hfn : (fun u => linRicci4 sg₀ sg₁ u μ ν) =
      fun u => linRicci4 g₀ g₁ (shiftPhi4 τ u) μ ν := funext fun u => hlinRic u μ ν
  rw [hfn, pderiv4_shiftPhi4 τ α (fun y => linRicci4 g₀ g₁ y μ ν) w]

/-! #### Azimuthal Averaging `avgPhi` and Parametric Differentiation Under the Integral Sign -/

private def avgPhi (η : ℝ → ℝ) (F : ℝ → Vec4 → ℝ) (w : Vec4) : ℝ :=
  ∫ τ in (0 : ℝ)..(2 * Real.pi), η τ * F τ w

private abbrev ParamSmoothOnCyl (U : Set Vec4) (F : ℝ → Vec4 → ℝ) : Prop :=
  ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => F q.1.1 q.2) (Set.univ ×ˢ U)

private lemma ParamSmoothOnCyl.mono {U V : Set Vec4} (hsub : U ⊆ V) {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl V F) : ParamSmoothOnCyl U F :=
  ContDiffOn.mono hF fun _ hq => ⟨trivial, hsub hq.2⟩

private lemma paramSmooth_const_tau {U : Set Vec4} {f : Vec4 → ℝ}
    (hf : ContDiffOn ℝ smoothOrder f U) : ParamSmoothOnCyl U (fun _ => f) :=
  hf.comp contDiff_snd.contDiffOn fun _ hq => hq.2

private lemma ParamSmoothOnCyl.const_val (U : Set Vec4) (c : ℝ) :
    ParamSmoothOnCyl U (fun _ _ => c) :=
  contDiffOn_const

private lemma ParamSmoothOnCyl.add {U : Set Vec4} {F G : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G) :
    ParamSmoothOnCyl U (fun τ w => F τ w + G τ w) :=
  ContDiffOn.add hF hG

private lemma ParamSmoothOnCyl.sub {U : Set Vec4} {F G : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G) :
    ParamSmoothOnCyl U (fun τ w => F τ w - G τ w) :=
  ContDiffOn.sub hF hG

private lemma ParamSmoothOnCyl.neg {U : Set Vec4} {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) :
    ParamSmoothOnCyl U (fun τ w => -F τ w) :=
  ContDiffOn.neg hF

private lemma ParamSmoothOnCyl.mul {U : Set Vec4} {F G : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G) :
    ParamSmoothOnCyl U (fun τ w => F τ w * G τ w) :=
  ContDiffOn.mul hF hG

private lemma ParamSmoothOnCyl.div_const {U : Set Vec4} {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (c : ℝ) :
    ParamSmoothOnCyl U (fun τ w => F τ w / c) :=
  ContDiffOn.div_const hF c

private lemma ParamSmoothOnCyl.div_bg {U : Set Vec4} {F : ℝ → Vec4 → ℝ} {g : Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (hg : ContDiffOn ℝ smoothOrder g U)
    (hne : ∀ w ∈ U, g w ≠ 0) :
    ParamSmoothOnCyl U (fun τ w => F τ w / g w) :=
  ContDiffOn.div hF (paramSmooth_const_tau hg) fun _ hq => hne _ hq.2

private lemma ParamSmoothOnCyl.comp_projH4 {U V : Set Vec4} (hmaps : MapsTo projH4 U V)
    {F : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl V F) :
    ParamSmoothOnCyl U (fun τ w => F τ (projH4 w)) := by
  have hp_cd : ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => (q.1, projH4 q.2)) :=
    contDiff_fst.prodMk (projH4CLM.contDiff.comp contDiff_snd)
  exact hF.comp hp_cd.contDiffOn fun _ (hq : _ ∈ Set.univ ×ˢ U) => ⟨trivial, hmaps hq.2⟩

private lemma paramSmooth_pderiv4 {U : Set Vec4} (hU : IsOpen U) (μ : Fin 4)
    {F : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl U F) :
    ParamSmoothOnCyl U (fun τ => pderiv4 μ (F τ)) :=
  contDiffOn_uncurry_pderiv4 μ (isOpen_univ.prod hU) hF

private lemma paramSmooth_integrable {U : Set Vec4} {η : ℝ → ℝ} (hη : Continuous η)
    {F : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl U F) {x : Vec4} (hx : x ∈ U) :
    IntervalIntegrable (fun τ => η τ * F τ x) volume 0 (2 * Real.pi) := by
  have hemb : Continuous (fun τ : ℝ => (((τ, (0 : ℝ)) : Pt2), x)) :=
    (continuous_id.prodMk continuous_const).prodMk continuous_const
  have hcont_F : Continuous (fun τ : ℝ => F τ x) :=
    hF.continuousOn.comp_continuous hemb fun _ => ⟨trivial, hx⟩
  exact (hη.mul hcont_F).intervalIntegrable 0 (2 * Real.pi)

private lemma avgPhi_add {U : Set Vec4} {η : ℝ → ℝ} (hη : Continuous η)
    {F G : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G)
    {x : Vec4} (hx : x ∈ U) :
    avgPhi η (fun τ w => F τ w + G τ w) x = avgPhi η F x + avgPhi η G x := by
  unfold avgPhi
  simp_rw [mul_add]
  exact intervalIntegral.integral_add (paramSmooth_integrable hη hF hx) (paramSmooth_integrable hη hG hx)

private lemma avgPhi_sub {U : Set Vec4} {η : ℝ → ℝ} (hη : Continuous η)
    {F G : ℝ → Vec4 → ℝ} (hF : ParamSmoothOnCyl U F) (hG : ParamSmoothOnCyl U G)
    {x : Vec4} (hx : x ∈ U) :
    avgPhi η (fun τ w => F τ w - G τ w) x = avgPhi η F x - avgPhi η G x := by
  unfold avgPhi
  simp_rw [mul_sub]
  exact intervalIntegral.integral_sub (paramSmooth_integrable hη hF hx) (paramSmooth_integrable hη hG hx)

private lemma avgPhi_neg {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (x : Vec4) :
    avgPhi η (fun τ w => -F τ w) x = -avgPhi η F x := by
  unfold avgPhi
  simp_rw [mul_neg]
  exact intervalIntegral.integral_neg

private lemma avgPhi_const_mul {η : ℝ → ℝ} (c : ℝ) (F : ℝ → Vec4 → ℝ) (x : Vec4) :
    avgPhi η (fun τ w => c * F τ w) x = c * avgPhi η F x := by
  unfold avgPhi
  have hfn : (fun τ : ℝ => η τ * (c * F τ x)) = fun τ => c * (η τ * F τ x) := by
    ext τ; ring
  rw [hfn, intervalIntegral.integral_const_mul]

private lemma avgPhi_mul_const {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (c : ℝ) (x : Vec4) :
    avgPhi η (fun τ w => F τ w * c) x = avgPhi η F x * c := by
  unfold avgPhi
  have hfn : (fun τ : ℝ => η τ * (F τ x * c)) = fun τ => (η τ * F τ x) * c := by
    ext τ; ring
  rw [hfn, intervalIntegral.integral_mul_const]

private lemma avgPhi_div_const {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (c : ℝ) (x : Vec4) :
    avgPhi η (fun τ w => F τ w / c) x = avgPhi η F x / c := by
  simp_rw [div_eq_mul_inv, avgPhi_mul_const]

private lemma avgPhi_finset_sum {ι : Type*} (s : Finset ι) {U : Set Vec4}
    {η : ℝ → ℝ} (hη : Continuous η) {F : ι → ℝ → Vec4 → ℝ}
    (hF : ∀ i ∈ s, ParamSmoothOnCyl U (F i)) {x : Vec4} (hx : x ∈ U) :
    avgPhi η (fun τ w => ∑ i ∈ s, F i τ w) x = ∑ i ∈ s, avgPhi η (F i) x := by
  unfold avgPhi
  simp_rw [Finset.mul_sum]
  exact intervalIntegral.integral_finsetSum fun i hi => paramSmooth_integrable hη (hF i hi) hx

private lemma pderiv4_avgPhi_eqOn {U : Set Vec4} (hU : IsOpen U)
    {η : ℝ → ℝ} (hη : Continuous η) {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) (μ : Fin 4) {x : Vec4} (hx : x ∈ U) :
    pderiv4 μ (avgPhi η F) x = avgPhi η (fun τ => pderiv4 μ (F τ)) x := by
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  set s : Set Vec4 := Metric.closedBall x ε
  have hs_nhds : s ∈ 𝓝 x := Metric.closedBall_mem_nhds x hε_pos
  have hs_conv : Convex ℝ s := convex_closedBall x ε
  have hs_comp : IsCompact s := isCompact_closedBall x ε
  let f_p : Pt2 × Vec4 → ℝ := fun q => F q.1.1 q.2
  have hF' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f_p (Set.univ ×ˢ U) := hF
  have hW_open : IsOpen ((Set.univ : Set Pt2) ×ˢ U) := isOpen_univ.prod hU
  have htop : smoothOrder = ((⊤ : ℕ∞) : WithTop ℕ∞) := rfl
  have hdf_cont : ContinuousOn (fderiv ℝ f_p) (Set.univ ×ˢ U) := by
    intro q hq
    have hca : ContDiffAt ℝ (⊤ : ℕ∞) f_p q := by
      have hf' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f_p (Set.univ ×ˢ U) := hF
      exact hf'.contDiffAt (hW_open.mem_nhds hq)
    exact (hca.fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt.continuousWithinAt
  let ptTau : ℝ → Pt2 := fun τ => (τ, (0 : ℝ))
  have hptTau_cont : Continuous ptTau := continuous_id.prodMk continuous_const
  let I_box : Set ℝ := Set.Icc 0 (2 * Real.pi)
  have hI_comp : IsCompact I_box := isCompact_Icc
  let K : Set (Pt2 × Vec4) := (ptTau '' I_box) ×ˢ s
  have hK_comp : IsCompact K := (hI_comp.image hptTau_cont).prod hs_comp
  have hK_sub : K ⊆ Set.univ ×ˢ U := fun _ hq => ⟨trivial, hball_sub hq.2⟩
  obtain ⟨M_f, hM_f⟩ := hK_comp.exists_bound_of_continuousOn (hdf_cont.mono hK_sub)
  obtain ⟨M_η, hM_η⟩ := hI_comp.exists_bound_of_continuousOn hη.continuousOn
  let inP : Vec4 →L[ℝ] Pt2 × Vec4 := (0 : Vec4 →L[ℝ] Pt2).prod (ContinuousLinearMap.id ℝ Vec4)
  have hinP_norm : ‖inP‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    simp [inP, Prod.norm_def]
  let G : Vec4 → ℝ → ℝ := fun w τ => η τ * F τ w
  let G' : ℝ → Vec4 →L[ℝ] ℝ := fun τ => η τ • (fderiv ℝ f_p (ptTau τ, x)).comp inP
  have huIoc_sub : Set.uIoc (0 : ℝ) (2 * Real.pi) ⊆ I_box := by
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    exact Set.Ioc_subset_Icc_self
  have h_hasFDeriv : ∀ τ : ℝ, ∀ y ∈ s,
      HasFDerivAt (fun w => G w τ) (η τ • (fderiv ℝ f_p (ptTau τ, y)).comp inP) y := by
    intro τ y hy
    have hmem_y : (ptTau τ, y) ∈ (Set.univ : Set Pt2) ×ˢ U := ⟨trivial, hball_sub hy⟩
    have hd : DifferentiableAt ℝ f_p (ptTau τ, y) :=
      (hF'.contDiffAt (hW_open.mem_nhds hmem_y)).differentiableAt (by simp)
    have hemb_y : HasFDerivAt (fun w : Vec4 => (ptTau τ, w)) inP y :=
      (hasFDerivAt_const (ptTau τ) y).prodMk (hasFDerivAt_id y)
    exact (hd.hasFDerivAt.comp y hemb_y).const_smul (η τ)
  let B : ℝ := max 0 M_η * max 0 M_f
  have hB_nonneg : 0 ≤ B := mul_nonneg (le_max_left 0 M_η) (le_max_left 0 M_f)
  have h_lip : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      LipschitzOnWith (Real.nnabs B) (fun w => G w τ) s := by
    refine Filter.Eventually.of_forall fun τ hτ => ?_
    have hτ_I : τ ∈ I_box := huIoc_sub hτ
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (h_hasFDeriv τ y hy).differentiableAt) (fun y hy => ?_) hs_conv
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg hB_nonneg,
      (h_hasFDeriv τ y hy).fderiv]
    have h1 : ‖η τ‖ ≤ max 0 M_η := (hM_η τ hτ_I).trans (le_max_right 0 M_η)
    have h2 : ‖fderiv ℝ f_p (ptTau τ, y)‖ ≤ max 0 M_f :=
      (hM_f (ptTau τ, y) ⟨⟨τ, hτ_I, rfl⟩, hy⟩).trans (le_max_right 0 M_f)
    calc ‖η τ • (fderiv ℝ f_p (ptTau τ, y)).comp inP‖
        = ‖η τ‖ * ‖(fderiv ℝ f_p (ptTau τ, y)).comp inP‖ := norm_smul _ _
      _ ≤ ‖η τ‖ * (‖fderiv ℝ f_p (ptTau τ, y)‖ * ‖inP‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖η τ‖ * (‖fderiv ℝ f_p (ptTau τ, y)‖ * 1) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hinP_norm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖η τ‖ * ‖fderiv ℝ f_p (ptTau τ, y)‖ := by ring
      _ ≤ max 0 M_η * max 0 M_f :=
          mul_le_mul h1 h2 (norm_nonneg _) (le_max_left 0 M_η)
  have hG_meas : ∀ᶠ y : Vec4 in 𝓝 x,
      AEStronglyMeasurable (G y) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    filter_upwards [hU.mem_nhds hx] with y hy
    exact (paramSmooth_integrable hη hF hy).aestronglyMeasurable
  have hG'_cont : Continuous G' := by
    have hdf_x : Continuous (fun τ : ℝ => fderiv ℝ f_p (ptTau τ, x)) :=
      hdf_cont.comp_continuous (hptTau_cont.prodMk continuous_const) fun _ => ⟨trivial, hx⟩
    have hcomp_clm : Continuous (fun L : (Pt2 × Vec4) →L[ℝ] ℝ => L.comp inP) :=
      (ContinuousLinearMap.compL ℝ Vec4 (Pt2 × Vec4) ℝ).flip inP |>.continuous
    exact hη.smul (hcomp_clm.comp hdf_x)
  have hmain := intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := 0) (b := 2 * Real.pi) (bound := fun _ => B)
    hs_nhds hG_meas (paramSmooth_integrable hη hF hx)
    hG'_cont.aestronglyMeasurable h_lip intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ _ => h_hasFDeriv τ x (Metric.mem_closedBall_self hε_pos.le))
  change (fderiv ℝ (fun w => ∫ τ in (0 : ℝ)..(2 * Real.pi), G w τ) x) (basisVec4 μ) = _
  rw [hmain.2.fderiv]
  let ev_μ : (Vec4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (basisVec4 μ)
  have hcomm := ev_μ.intervalIntegral_comp_comm hmain.1
  change ev_μ (∫ τ in (0 : ℝ)..(2 * Real.pi), G' τ) = _
  rw [← hcomm]
  refine intervalIntegral.integral_congr fun τ _ => ?_
  have hx_mem : x ∈ s := Metric.mem_closedBall_self hε_pos.le
  have hfx := (h_hasFDeriv τ x hx_mem).fderiv
  have hd_F : DifferentiableAt ℝ (F τ) x := by
    have hmem_x : (ptTau τ, x) ∈ (Set.univ : Set Pt2) ×ˢ U := ⟨trivial, hx⟩
    have hd : DifferentiableAt ℝ f_p (ptTau τ, x) :=
      (hF'.contDiffAt (hW_open.mem_nhds hmem_x)).differentiableAt (by simp)
    exact hd.comp x ((differentiableAt_const (ptTau τ)).prodMk differentiableAt_id)
  change (G' τ) (basisVec4 μ) = η τ * pderiv4 μ (F τ) x
  dsimp only [G']
  rw [← hfx]
  exact pderiv4_const_mul hd_F (η τ) μ


private lemma avgPhi_zero (η : ℝ → ℝ) (x : Vec4) :
    avgPhi η (fun _ _ => (0 : ℝ)) x = 0 := by
  simp [avgPhi]

private lemma linRicci4_eqOn_of_eqOn {W : Set Vec4} (hW : IsOpen W)
    (g₀ : Sym2Field4) {g₁ g₂ : Sym2Field4} (heq : ∀ w ∈ W, g₁ w = g₂ w) :
    (∀ w ∈ W, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₂ w μ ν) ∧
    (∀ w ∈ W, ∀ α μ ν : Fin 4,
      pderiv4 α (fun u => linRicci4 g₀ g₁ u μ ν) w =
        pderiv4 α (fun u => linRicci4 g₀ g₂ u μ ν) w) := by
  have hB : ∀ w ∈ W, ∀ ρ μ ν : Fin 4, christoffelB4 g₁ w ρ μ ν = christoffelB4 g₂ w ρ μ ν := by
    intro w hw ρ μ ν
    have hev : ∀ a d : Fin 4, (fun u => g₁ u a d) =ᶠ[𝓝 w] (fun u => g₂ u a d) := fun a d => by
      filter_upwards [hW.mem_nhds hw] with u hu using congrFun (congrFun (heq u hu) a) d
    unfold christoffelB4
    rw [pderiv4_eq_of_eventuallyEq (hev ν ρ) μ,
        pderiv4_eq_of_eventuallyEq (hev μ ρ) ν,
        pderiv4_eq_of_eventuallyEq (hev μ ν) ρ]
  have hlinInv : ∀ w ∈ W, ∀ σ ρ : Fin 4, linInv4 g₀ g₁ w σ ρ = linInv4 g₀ g₂ w σ ρ := by
    intro w hw σ ρ; unfold linInv4; rw [heq w hw]
  have hlinGam : ∀ w ∈ W, ∀ σ μ ν : Fin 4,
      linChristoffel4 g₀ g₁ w σ μ ν = linChristoffel4 g₀ g₂ w σ μ ν := by
    intro w hw σ μ ν
    unfold linChristoffel4
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [hB w hw ρ μ ν, hlinInv w hw σ ρ]
  have hlinRiem : ∀ w ∈ W, ∀ σ ρ μ ν : Fin 4,
      linRiemann4 g₀ g₁ w σ ρ μ ν = linRiemann4 g₀ g₂ w σ ρ μ ν := by
    intro w hw σ ρ μ ν
    have hev1 : (fun z => linChristoffel4 g₀ g₁ z σ ν ρ) =ᶠ[𝓝 w]
        (fun z => linChristoffel4 g₀ g₂ z σ ν ρ) := by
      filter_upwards [hW.mem_nhds hw] with u hu using hlinGam u hu σ ν ρ
    have hev2 : (fun z => linChristoffel4 g₀ g₁ z σ μ ρ) =ᶠ[𝓝 w]
        (fun z => linChristoffel4 g₀ g₂ z σ μ ρ) := by
      filter_upwards [hW.mem_nhds hw] with u hu using hlinGam u hu σ μ ρ
    unfold linRiemann4
    rw [pderiv4_eq_of_eventuallyEq hev1 μ, pderiv4_eq_of_eventuallyEq hev2 ν]
    congr 1; refine Finset.sum_congr rfl fun lam _ => ?_
    rw [hlinGam w hw σ μ lam, hlinGam w hw lam ν ρ, hlinGam w hw σ ν lam, hlinGam w hw lam μ ρ]
  have hlinRic : ∀ w ∈ W, ∀ μ ν : Fin 4, linRicci4 g₀ g₁ w μ ν = linRicci4 g₀ g₂ w μ ν := by
    intro w hw μ ν; unfold linRicci4; exact Finset.sum_congr rfl fun σ _ => hlinRiem w hw σ μ σ ν
  refine ⟨hlinRic, fun w hw α μ ν => ?_⟩
  have hev : (fun u => linRicci4 g₀ g₁ u μ ν) =ᶠ[𝓝 w] (fun u => linRicci4 g₀ g₂ u μ ν) := by
    filter_upwards [hW.mem_nhds hw] with u hu using hlinRic u hu μ ν
  exact pderiv4_eq_of_eventuallyEq hev α

private lemma contDiffOn_inv_entry4_smooth {W : Set Vec4}
    {g₀ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun w => g₀ w a d) W)
    (hdet₀ : ∀ w ∈ W, (g₀ w).det ≠ 0) (i j : Fin 4) :
    ContDiffOn ℝ smoothOrder (fun w => (g₀ w)⁻¹ i j) W := by
  have heq : (fun w : Vec4 => (g₀ w)⁻¹ i j) =
      fun w => ((g₀ w).det)⁻¹ * ((g₀ w).updateRow j (Pi.single i 1)).det := by
    ext w; simp [Matrix.inv_def, Matrix.adjugate_apply]
  rw [heq]
  have hdet_cd : ∀ M : Vec4 → Matrix (Fin 4) (Fin 4) ℝ,
      (∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun w => M w a d) W) →
      ContDiffOn ℝ smoothOrder (fun w => (M w).det) W := by
    intro M hM
    have hdet_eq : (fun w => (M w).det) =
        fun w => ∑ σ : Equiv.Perm (Fin 4),
          (Equiv.Perm.sign σ : ℝ) * (M w (σ 0) 0 * M w (σ 1) 1 * M w (σ 2) 2 * M w (σ 3) 3) := by
      ext w; rw [Matrix.det_apply']
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp [Fin.prod_univ_four]
    rw [hdet_eq]
    exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul
      ((((hM (σ 0) 0).mul (hM (σ 1) 1)).mul (hM (σ 2) 2)).mul (hM (σ 3) 3))
  have hupd : ∀ a d : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => (g₀ w).updateRow j (Pi.single i 1) a d) W := by
    intro a d
    by_cases haj : a = j
    · subst haj; simp only [Matrix.updateRow_self]; exact contDiffOn_const
    · simp only [Matrix.updateRow_ne haj]; exact hg₀ a d
  exact ((hdet_cd g₀ hg₀).inv hdet₀).mul (hdet_cd _ hupd)

private lemma linRicci4_avgPhi_eqOn {W : Set Vec4} (hW : IsOpen W)
    {η : ℝ → ℝ} (hη : Continuous η)
    {g₀ : Sym2Field4}
    (hg₀ : ∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun w => g₀ w a d) W)
    (hdet₀ : ∀ w ∈ W, (g₀ w).det ≠ 0)
    {G : ℝ → Sym2Field4}
    (hG : ∀ a d : Fin 4, ParamSmoothOnCyl W (fun τ w => G τ w a d)) :
    let G_avg : Sym2Field4 := fun w a d => avgPhi η (fun τ u => G τ u a d) w
    (∀ μ ν : Fin 4, ParamSmoothOnCyl W (fun τ w => linRicci4 g₀ (G τ) w μ ν)) ∧
    (∀ α μ ν : Fin 4,
      ParamSmoothOnCyl W (fun τ w => pderiv4 α (fun u => linRicci4 g₀ (G τ) u μ ν) w)) ∧
    (∀ w ∈ W, ∀ μ ν : Fin 4,
      linRicci4 g₀ G_avg w μ ν = avgPhi η (fun τ u => linRicci4 g₀ (G τ) u μ ν) w) ∧
    (∀ w ∈ W, ∀ α μ ν : Fin 4,
      pderiv4 α (fun u => linRicci4 g₀ G_avg u μ ν) w =
        avgPhi η (fun τ u => pderiv4 α (fun y => linRicci4 g₀ (G τ) y μ ν) u) w) := by
  intro G_avg
  have hprod_open : IsOpen ((Set.univ : Set Pt2) ×ˢ W) := isOpen_univ.prod hW
  obtain ⟨hRic_sm, hpRic_sm⟩ := contDiffOn_uncurry_linRicci4
    (W := (Set.univ : Set Pt2) ×ˢ W) hprod_open
    (g₀ := g₀) (g₁ := fun p : Pt2 => G p.1)
    (fun a d => (hg₀ a d).comp contDiff_snd.contDiffOn fun _ hq => hq.2)
    (fun _ hq => hdet₀ _ hq.2) hG
  have hinv₀ : ∀ i j : Fin 4, ContDiffOn ℝ smoothOrder (fun w => (g₀ w)⁻¹ i j) W :=
    contDiffOn_inv_entry4_smooth hg₀ hdet₀
  have hB₀_cd : ∀ ρ μ ν : Fin 4, ContDiffOn ℝ smoothOrder (fun w => christoffelB4 g₀ w ρ μ ν) W := by
    intro ρ μ ν
    have hp : ∀ α a d : Fin 4, ContDiffOn ℝ smoothOrder (pderiv4 α (fun u => g₀ u a d)) W := by
      intro α a d
      have h1 := paramSmooth_pderiv4 hW α (paramSmooth_const_tau (hg₀ a d))
      exact h1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ (hw : _ ∈ W) => (⟨trivial, hw⟩ : (((0 : ℝ), (0 : ℝ)), _) ∈ Set.univ ×ˢ W)
    exact ((hp μ ν ρ).add (hp ν μ ρ)).sub (hp ρ μ ν)
  have hGam₀_cd : ∀ σ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => christoffel4 g₀ w σ μ ν) W := fun σ μ ν =>
    contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv₀ σ ρ).mul (hB₀_cd ρ μ ν))
  have hB₁_sm : ∀ ρ μ ν : Fin 4,
      ParamSmoothOnCyl W (fun τ w => christoffelB4 (G τ) w ρ μ ν) := fun ρ μ ν =>
    ((paramSmooth_pderiv4 hW μ (hG ν ρ)).add (paramSmooth_pderiv4 hW ν (hG μ ρ))).sub (paramSmooth_pderiv4 hW ρ (hG μ ν))
  have hB₁_eq : ∀ w ∈ W, ∀ ρ μ ν : Fin 4,
      christoffelB4 G_avg w ρ μ ν = avgPhi η (fun τ u => christoffelB4 (G τ) u ρ μ ν) w := by
    intro w hw ρ μ ν
    unfold christoffelB4
    change pderiv4 μ (avgPhi η (fun τ u => G τ u ν ρ)) w +
        pderiv4 ν (avgPhi η (fun τ u => G τ u μ ρ)) w -
        pderiv4 ρ (avgPhi η (fun τ u => G τ u μ ν)) w = _
    rw [pderiv4_avgPhi_eqOn hW hη (hG ν ρ) μ hw,
        pderiv4_avgPhi_eqOn hW hη (hG μ ρ) ν hw,
        pderiv4_avgPhi_eqOn hW hη (hG μ ν) ρ hw,
        ← avgPhi_add hη (paramSmooth_pderiv4 hW μ (hG ν ρ)) (paramSmooth_pderiv4 hW ν (hG μ ρ)) hw,
        ← avgPhi_sub hη ((paramSmooth_pderiv4 hW μ (hG ν ρ)).add (paramSmooth_pderiv4 hW ν (hG μ ρ)))
          (paramSmooth_pderiv4 hW ρ (hG μ ν)) hw]
  have hlinInv_sm : ∀ σ ρ : Fin 4,
      ParamSmoothOnCyl W (fun τ w => linInv4 g₀ (G τ) w σ ρ) := by
    intro σ ρ
    have hexp : (fun τ w => linInv4 g₀ (G τ) w σ ρ) =
        fun τ w => -∑ k : Fin 4,
          (∑ i : Fin 4, (g₀ w)⁻¹ σ i * G τ w i k) * (g₀ w)⁻¹ k ρ := by
      ext τ w; simp [linInv4, Matrix.mul_apply]
    rw [hexp]
    exact ContDiffOn.neg (ContDiffOn.sum fun k _ =>
      ContDiffOn.mul
        (ContDiffOn.sum fun i _ =>
          ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ i)) (hG i k))
        (paramSmooth_const_tau (hinv₀ k ρ)))
  have hlinInv_eq : ∀ w ∈ W, ∀ σ ρ : Fin 4,
      linInv4 g₀ G_avg w σ ρ = avgPhi η (fun τ u => linInv4 g₀ (G τ) u σ ρ) w := by
    intro w hw σ ρ
    have hexp1 : linInv4 g₀ G_avg w σ ρ =
        -∑ k : Fin 4, (∑ i : Fin 4, (g₀ w)⁻¹ σ i * G_avg w i k) * (g₀ w)⁻¹ k ρ := by
      simp [linInv4, Matrix.mul_apply]
    have hexp2 : (fun τ u => linInv4 g₀ (G τ) u σ ρ) =
        fun τ u => -∑ k : Fin 4,
          (∑ i : Fin 4, (g₀ u)⁻¹ σ i * G τ u i k) * (g₀ u)⁻¹ k ρ := by
      ext τ u; simp [linInv4, Matrix.mul_apply]
    rw [hexp1, hexp2, avgPhi_neg, avgPhi_finset_sum Finset.univ hη
      (fun k _ => ContDiffOn.mul
        (ContDiffOn.sum fun i _ =>
          ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ i)) (hG i k))
        (paramSmooth_const_tau (hinv₀ k ρ))) hw]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    have hinner_sm : ∀ i : Fin 4, ParamSmoothOnCyl W (fun τ u => (g₀ u)⁻¹ σ i * G τ u i k) :=
      fun i => ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ i)) (hG i k)
    have hmul_w : avgPhi η (fun τ u => (∑ i : Fin 4, (g₀ u)⁻¹ σ i * G τ u i k) * (g₀ u)⁻¹ k ρ) w =
        avgPhi η (fun τ u => (∑ i : Fin 4, (g₀ u)⁻¹ σ i * G τ u i k) * (g₀ w)⁻¹ k ρ) w := rfl
    rw [hmul_w, avgPhi_mul_const, avgPhi_finset_sum Finset.univ hη (fun i _ => hinner_sm i) hw]
    congr 1; refine Finset.sum_congr rfl fun i _ => ?_
    have hc_w : avgPhi η (fun τ u => (g₀ u)⁻¹ σ i * G τ u i k) w =
        avgPhi η (fun τ u => (g₀ w)⁻¹ σ i * G τ u i k) w := rfl
    rw [hc_w, avgPhi_const_mul]
  have hlinGam_sm : ∀ σ μ ν : Fin 4,
      ParamSmoothOnCyl W (fun τ w => linChristoffel4 g₀ (G τ) w σ μ ν) := fun σ μ ν =>
    ContDiffOn.mul contDiffOn_const (ContDiffOn.sum fun ρ _ =>
      ContDiffOn.add
        (ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ ρ)) (hB₁_sm ρ μ ν))
        (ContDiffOn.mul (hlinInv_sm σ ρ) (paramSmooth_const_tau (hB₀_cd ρ μ ν))))
  have hlinGam_eq : ∀ w ∈ W, ∀ σ μ ν : Fin 4,
      linChristoffel4 g₀ G_avg w σ μ ν =
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ μ ν) w := by
    intro w hw σ μ ν
    unfold linChristoffel4
    rw [avgPhi_const_mul, avgPhi_finset_sum Finset.univ hη
      (fun ρ _ => ContDiffOn.add
        (ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ ρ)) (hB₁_sm ρ μ ν))
        (ContDiffOn.mul (hlinInv_sm σ ρ) (paramSmooth_const_tau (hB₀_cd ρ μ ν)))) hw]
    congr 1; refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [avgPhi_add hη
        (ContDiffOn.mul (paramSmooth_const_tau (hinv₀ σ ρ)) (hB₁_sm ρ μ ν))
        (ContDiffOn.mul (hlinInv_sm σ ρ) (paramSmooth_const_tau (hB₀_cd ρ μ ν))) hw,
      hB₁_eq w hw ρ μ ν, hlinInv_eq w hw σ ρ]
    have h1 : avgPhi η (fun τ u => (g₀ u)⁻¹ σ ρ * christoffelB4 (G τ) u ρ μ ν) w =
        avgPhi η (fun τ u => (g₀ w)⁻¹ σ ρ * christoffelB4 (G τ) u ρ μ ν) w := rfl
    have h2 : avgPhi η (fun τ u => linInv4 g₀ (G τ) u σ ρ * christoffelB4 g₀ u ρ μ ν) w =
        avgPhi η (fun τ u => linInv4 g₀ (G τ) u σ ρ * christoffelB4 g₀ w ρ μ ν) w := rfl
    rw [h1, h2, avgPhi_const_mul, avgPhi_mul_const]
  have hlinRiem_sm : ∀ σ ρ μ ν : Fin 4,
      ParamSmoothOnCyl W (fun τ w => linRiemann4 g₀ (G τ) w σ ρ μ ν) := fun σ ρ μ ν => by
    unfold linRiemann4
    exact ContDiffOn.add
      (ContDiffOn.sub (paramSmooth_pderiv4 hW μ (hlinGam_sm σ ν ρ)) (paramSmooth_pderiv4 hW ν (hlinGam_sm σ μ ρ)))
      (ContDiffOn.sum fun lam _ =>
        ContDiffOn.sub
          (ContDiffOn.sub
            (ContDiffOn.add
              (ContDiffOn.mul (hlinGam_sm σ μ lam) (paramSmooth_const_tau (hGam₀_cd lam ν ρ)))
              (ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ μ lam)) (hlinGam_sm lam ν ρ)))
            (ContDiffOn.mul (hlinGam_sm σ ν lam) (paramSmooth_const_tau (hGam₀_cd lam μ ρ))))
          (ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ ν lam)) (hlinGam_sm lam μ ρ)))
  have hlinRiem_eq : ∀ w ∈ W, ∀ σ ρ μ ν : Fin 4,
      linRiemann4 g₀ G_avg w σ ρ μ ν =
        avgPhi η (fun τ u => linRiemann4 g₀ (G τ) u σ ρ μ ν) w := by
    intro w hw σ ρ μ ν
    have hev1 : (fun z => linChristoffel4 g₀ G_avg z σ ν ρ) =ᶠ[𝓝 w]
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ ν ρ) := by
      filter_upwards [hW.mem_nhds hw] with u hu using hlinGam_eq u hu σ ν ρ
    have hev2 : (fun z => linChristoffel4 g₀ G_avg z σ μ ρ) =ᶠ[𝓝 w]
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ μ ρ) := by
      filter_upwards [hW.mem_nhds hw] with u hu using hlinGam_eq u hu σ μ ρ
    unfold linRiemann4
    rw [pderiv4_eq_of_eventuallyEq hev1 μ, pderiv4_avgPhi_eqOn hW hη (hlinGam_sm σ ν ρ) μ hw,
        pderiv4_eq_of_eventuallyEq hev2 ν, pderiv4_avgPhi_eqOn hW hη (hlinGam_sm σ μ ρ) ν hw]
    have hsum_sm : ∀ lam : Fin 4, ParamSmoothOnCyl W (fun τ u =>
        linChristoffel4 g₀ (G τ) u σ μ lam * christoffel4 g₀ u lam ν ρ +
          christoffel4 g₀ u σ μ lam * linChristoffel4 g₀ (G τ) u lam ν ρ -
        linChristoffel4 g₀ (G τ) u σ ν lam * christoffel4 g₀ u lam μ ρ -
        christoffel4 g₀ u σ ν lam * linChristoffel4 g₀ (G τ) u lam μ ρ) := fun lam =>
      ContDiffOn.sub
        (ContDiffOn.sub
          (ContDiffOn.add
            (ContDiffOn.mul (hlinGam_sm σ μ lam) (paramSmooth_const_tau (hGam₀_cd lam ν ρ)))
            (ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ μ lam)) (hlinGam_sm lam ν ρ)))
          (ContDiffOn.mul (hlinGam_sm σ ν lam) (paramSmooth_const_tau (hGam₀_cd lam μ ρ))))
        (ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ ν lam)) (hlinGam_sm lam μ ρ))
    rw [avgPhi_add hη
        (ContDiffOn.sub (paramSmooth_pderiv4 hW μ (hlinGam_sm σ ν ρ)) (paramSmooth_pderiv4 hW ν (hlinGam_sm σ μ ρ)))
        (ContDiffOn.sum fun lam _ => hsum_sm lam) hw,
      avgPhi_sub hη (paramSmooth_pderiv4 hW μ (hlinGam_sm σ ν ρ)) (paramSmooth_pderiv4 hW ν (hlinGam_sm σ μ ρ)) hw,
      avgPhi_finset_sum Finset.univ hη (fun lam _ => hsum_sm lam) hw]
    congr 1
    refine Finset.sum_congr rfl fun lam _ => ?_
    have s1 := ContDiffOn.mul (hlinGam_sm σ μ lam) (paramSmooth_const_tau (hGam₀_cd lam ν ρ))
    have s2 := ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ μ lam)) (hlinGam_sm lam ν ρ)
    have s3 := ContDiffOn.mul (hlinGam_sm σ ν lam) (paramSmooth_const_tau (hGam₀_cd lam μ ρ))
    have s4 := ContDiffOn.mul (paramSmooth_const_tau (hGam₀_cd σ ν lam)) (hlinGam_sm lam μ ρ)
    rw [avgPhi_sub hη (ContDiffOn.sub (ContDiffOn.add s1 s2) s3) s4 hw,
        avgPhi_sub hη (ContDiffOn.add s1 s2) s3 hw,
        avgPhi_add hη s1 s2 hw,
        hlinGam_eq w hw σ μ lam, hlinGam_eq w hw lam ν ρ,
        hlinGam_eq w hw σ ν lam, hlinGam_eq w hw lam μ ρ]
    have e1 : avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ μ lam * christoffel4 g₀ u lam ν ρ) w =
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ μ lam * christoffel4 g₀ w lam ν ρ) w := rfl
    have e2 : avgPhi η (fun τ u => christoffel4 g₀ u σ μ lam * linChristoffel4 g₀ (G τ) u lam ν ρ) w =
        avgPhi η (fun τ u => christoffel4 g₀ w σ μ lam * linChristoffel4 g₀ (G τ) u lam ν ρ) w := rfl
    have e3 : avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ ν lam * christoffel4 g₀ u lam μ ρ) w =
        avgPhi η (fun τ u => linChristoffel4 g₀ (G τ) u σ ν lam * christoffel4 g₀ w lam μ ρ) w := rfl
    have e4 : avgPhi η (fun τ u => christoffel4 g₀ u σ ν lam * linChristoffel4 g₀ (G τ) u lam μ ρ) w =
        avgPhi η (fun τ u => christoffel4 g₀ w σ ν lam * linChristoffel4 g₀ (G τ) u lam μ ρ) w := rfl
    rw [e1, e2, e3, e4, avgPhi_mul_const, avgPhi_const_mul, avgPhi_mul_const, avgPhi_const_mul]
  have hlinRic_eq : ∀ w ∈ W, ∀ μ ν : Fin 4,
      linRicci4 g₀ G_avg w μ ν = avgPhi η (fun τ u => linRicci4 g₀ (G τ) u μ ν) w := by
    intro w hw μ ν
    unfold linRicci4
    rw [avgPhi_finset_sum Finset.univ hη (fun σ _ => hlinRiem_sm σ μ σ ν) hw]
    exact Finset.sum_congr rfl fun σ _ => hlinRiem_eq w hw σ μ σ ν
  refine ⟨hRic_sm, hpRic_sm, hlinRic_eq, fun w hw α μ ν => ?_⟩
  have hev : (fun u => linRicci4 g₀ G_avg u μ ν) =ᶠ[𝓝 w]
      avgPhi η (fun τ u => linRicci4 g₀ (G τ) u μ ν) := by
    filter_upwards [hW.mem_nhds hw] with u hu using hlinRic_eq u hu μ ν
  rw [pderiv4_eq_of_eventuallyEq hev α, pderiv4_avgPhi_eqOn hW hη (hRic_sm μ ν) α hw]


private lemma fderiv_eq_sum_pderiv4 (f : Vec4 → ℝ) (x : Vec4) :
    fderiv ℝ f x = ∑ μ : Fin 4, pderiv4 μ f x • coordCLM4 μ := by
  ext v
  have hv : v = ∑ μ : Fin 4, v μ • basisVec4 μ := by
    ext i; simp [Finset.sum_apply, basisVec4_apply]
  conv_lhs => rw [hv]
  rw [map_sum, _root_.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, _root_.smul_apply, coordCLM4_apply, smul_eq_mul, smul_eq_mul, mul_comm]
  rfl

private lemma differentiableAt_avgPhi_of_open {U : Set Vec4} (hU : IsOpen U)
    {η : ℝ → ℝ} (hη : Continuous η) {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) {x : Vec4} (hx : x ∈ U) :
    DifferentiableAt ℝ (avgPhi η F) x := by
  obtain ⟨ε, hε_pos, hball_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  set s : Set Vec4 := Metric.closedBall x ε
  have hs_nhds : s ∈ 𝓝 x := Metric.closedBall_mem_nhds x hε_pos
  have hs_conv : Convex ℝ s := convex_closedBall x ε
  have hs_comp : IsCompact s := isCompact_closedBall x ε
  let f_p : Pt2 × Vec4 → ℝ := fun q => F q.1.1 q.2
  have hF' : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f_p (Set.univ ×ˢ U) := hF
  have hW_open : IsOpen ((Set.univ : Set Pt2) ×ˢ U) := isOpen_univ.prod hU
  have hdf_cont : ContinuousOn (fderiv ℝ f_p) (Set.univ ×ˢ U) := fun q hq =>
    ((hF'.contDiffAt (hW_open.mem_nhds hq)).fderiv_right (m := (0 : ℕ∞)) (by simp)).continuousAt.continuousWithinAt
  let ptTau : ℝ → Pt2 := fun τ => (τ, (0 : ℝ))
  have hptTau_cont : Continuous ptTau := continuous_id.prodMk continuous_const
  let I_box : Set ℝ := Set.Icc 0 (2 * Real.pi)
  let K : Set (Pt2 × Vec4) := (ptTau '' I_box) ×ˢ s
  obtain ⟨M_f, hM_f⟩ := ((isCompact_Icc.image hptTau_cont).prod hs_comp).exists_bound_of_continuousOn
    (hdf_cont.mono fun _ hq => ⟨trivial, hball_sub hq.2⟩)
  obtain ⟨M_η, hM_η⟩ := isCompact_Icc.exists_bound_of_continuousOn hη.continuousOn
  let inP : Vec4 →L[ℝ] Pt2 × Vec4 := (0 : Vec4 →L[ℝ] Pt2).prod (ContinuousLinearMap.id ℝ Vec4)
  have hinP_norm : ‖inP‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simp [inP, Prod.norm_def]
  let G : Vec4 → ℝ → ℝ := fun w τ => η τ * F τ w
  let G' : ℝ → Vec4 →L[ℝ] ℝ := fun τ => η τ • (fderiv ℝ f_p (ptTau τ, x)).comp inP
  have huIoc_sub : Set.uIoc (0 : ℝ) (2 * Real.pi) ⊆ I_box := by
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]; exact Set.Ioc_subset_Icc_self
  have h_hasFDeriv : ∀ τ : ℝ, ∀ y ∈ s,
      HasFDerivAt (fun w => G w τ) (η τ • (fderiv ℝ f_p (ptTau τ, y)).comp inP) y := by
    intro τ y hy
    have hmem_y : (ptTau τ, y) ∈ (Set.univ : Set Pt2) ×ˢ U := ⟨trivial, hball_sub hy⟩
    have hd : DifferentiableAt ℝ f_p (ptTau τ, y) :=
      (hF'.contDiffAt (hW_open.mem_nhds hmem_y)).differentiableAt (by simp)
    exact (hd.hasFDerivAt.comp y ((hasFDerivAt_const (ptTau τ) y).prodMk (hasFDerivAt_id y))).const_smul (η τ)
  let B : ℝ := max 0 M_η * max 0 M_f
  have hB_nonneg : 0 ≤ B := mul_nonneg (le_max_left 0 M_η) (le_max_left 0 M_f)
  have h_lip : ∀ᵐ τ : ℝ ∂volume, τ ∈ Set.uIoc (0 : ℝ) (2 * Real.pi) →
      LipschitzOnWith (Real.nnabs B) (fun w => G w τ) s := by
    refine Filter.Eventually.of_forall fun τ hτ => ?_
    have hτ_I : τ ∈ I_box := huIoc_sub hτ
    refine Convex.lipschitzOnWith_of_nnnorm_fderiv_le
      (fun y hy => (h_hasFDeriv τ y hy).differentiableAt) (fun y hy => ?_) hs_conv
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_nnabs, abs_of_nonneg hB_nonneg,
      (h_hasFDeriv τ y hy).fderiv]
    calc ‖η τ • (fderiv ℝ f_p (ptTau τ, y)).comp inP‖
        = ‖η τ‖ * ‖(fderiv ℝ f_p (ptTau τ, y)).comp inP‖ := norm_smul _ _
      _ ≤ ‖η τ‖ * (‖fderiv ℝ f_p (ptTau τ, y)‖ * ‖inP‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)
      _ ≤ ‖η τ‖ * (‖fderiv ℝ f_p (ptTau τ, y)‖ * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hinP_norm (norm_nonneg _)) (norm_nonneg _)
      _ = ‖η τ‖ * ‖fderiv ℝ f_p (ptTau τ, y)‖ := by ring
      _ ≤ max 0 M_η * max 0 M_f :=
          mul_le_mul ((hM_η τ hτ_I).trans (le_max_right 0 M_η))
            ((hM_f (ptTau τ, y) ⟨⟨τ, hτ_I, rfl⟩, hy⟩).trans (le_max_right 0 M_f))
            (norm_nonneg _) (le_max_left 0 M_η)
  have hG_meas : ∀ᶠ y : Vec4 in 𝓝 x,
      AEStronglyMeasurable (G y) (volume.restrict (Set.uIoc 0 (2 * Real.pi))) := by
    rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
    filter_upwards [hU.mem_nhds hx] with y hy using (paramSmooth_integrable hη hF hy).aestronglyMeasurable
  have hG'_cont : Continuous G' :=
    hη.smul (((ContinuousLinearMap.compL ℝ Vec4 (Pt2 × Vec4) ℝ).flip inP |>.continuous).comp
      (hdf_cont.comp_continuous (hptTau_cont.prodMk continuous_const) fun _ => ⟨trivial, hx⟩))
  exact (intervalIntegral.hasFDerivAt_integral_of_dominated_loc_of_lip
    (μ := volume) (a := 0) (b := 2 * Real.pi) (bound := fun _ => B)
    hs_nhds hG_meas (paramSmooth_integrable hη hF hx)
    hG'_cont.aestronglyMeasurable h_lip intervalIntegrable_const
    (Filter.Eventually.of_forall fun τ _ => h_hasFDeriv τ x (Metric.mem_closedBall_self hε_pos.le))).2.differentiableAt

private lemma contDiffOn_avgPhi {U : Set Vec4} (hU : IsOpen U)
    {η : ℝ → ℝ} (hη : Continuous η) {F : ℝ → Vec4 → ℝ}
    (hF : ParamSmoothOnCyl U F) :
    ContDiffOn ℝ smoothOrder (avgPhi η F) U := by
  have hnat : ∀ (n : ℕ) {G : ℝ → Vec4 → ℝ}, ParamSmoothOnCyl U G →
      ContDiffOn ℝ (n : WithTop ℕ∞) (avgPhi η G) U := by
    intro n
    induction n with
    | zero =>
      intro G hG
      rw [Nat.cast_zero, contDiffOn_zero]
      exact fun x hx => (differentiableAt_avgPhi_of_open hU hη hG hx).continuousAt.continuousWithinAt
    | succ n ih =>
      intro G hG
      rw [Nat.cast_succ]
      refine contDiffOn_succ_of_fderivWithin
        (fun x hx => (differentiableAt_avgPhi_of_open hU hη hG hx).differentiableWithinAt)
        (fun h => absurd h WithTop.coe_ne_top) ?_
      have heq : Set.EqOn (fderivWithin ℝ (avgPhi η G) U)
          (fun x => ∑ μ : Fin 4, avgPhi η (fun τ => pderiv4 μ (G τ)) x • coordCLM4 μ) U := by
        intro x hx
        rw [fderivWithin_of_isOpen hU hx, fderiv_eq_sum_pderiv4 (avgPhi η G) x]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [pderiv4_avgPhi_eqOn hU hη hG μ hx]
      refine (ContDiffOn.sum fun μ _ => ?_).congr heq
      exact (ih (paramSmooth_pderiv4 hU μ hG)).smul contDiffOn_const
  exact contDiffOn_smooth_of_forall_nat fun n => by simpa using hnat n hF


/-! #### 19-Field Jet Averaging `avgPhiJet4` and Basis Expansion of `linJetMetric4` -/

private def avgPhiJet4 (η : ℝ → ℝ) (δJ : ℝ → DoubleNullJetData4) : DoubleNullJetData4 where
  Ω₀   := avgPhi η fun τ => (δJ τ).Ω₀
  g22  := avgPhi η fun τ => (δJ τ).g22
  g23  := avgPhi η fun τ => (δJ τ).g23
  g33  := avgPhi η fun τ => (δJ τ).g33
  b12  := avgPhi η fun τ => (δJ τ).b12
  b13  := avgPhi η fun τ => (δJ τ).b13
  k22  := avgPhi η fun τ => (δJ τ).k22
  k23  := avgPhi η fun τ => (δJ τ).k23
  k33  := avgPhi η fun τ => (δJ τ).k33
  w1   := avgPhi η fun τ => (δJ τ).w1
  b22  := avgPhi η fun τ => (δJ τ).b22
  b23  := avgPhi η fun τ => (δJ τ).b23
  h22  := avgPhi η fun τ => (δJ τ).h22
  h23  := avgPhi η fun τ => (δJ τ).h23
  h33  := avgPhi η fun τ => (δJ τ).h33
  w2   := avgPhi η fun τ => (δJ τ).w2
  b32  := avgPhi η fun τ => (δJ τ).b32
  b33  := avgPhi η fun τ => (δJ τ).b33
  tau3 := avgPhi η fun τ => (δJ τ).tau3

private def jetFieldAt (k : Fin 19) (J : DoubleNullJetData4) : Vec4 → ℝ :=
  match k with
  | ⟨0, _⟩  => J.Ω₀
  | ⟨1, _⟩  => J.g22
  | ⟨2, _⟩  => J.g23
  | ⟨3, _⟩  => J.g33
  | ⟨4, _⟩  => J.b12
  | ⟨5, _⟩  => J.b13
  | ⟨6, _⟩  => J.k22
  | ⟨7, _⟩  => J.k23
  | ⟨8, _⟩  => J.k33
  | ⟨9, _⟩  => J.w1
  | ⟨10, _⟩ => J.b22
  | ⟨11, _⟩ => J.b23
  | ⟨12, _⟩ => J.h22
  | ⟨13, _⟩ => J.h23
  | ⟨14, _⟩ => J.h33
  | ⟨15, _⟩ => J.w2
  | ⟨16, _⟩ => J.b32
  | ⟨17, _⟩ => J.b33
  | ⟨18, _⟩ => J.tau3
  | ⟨_ + 19, h⟩ => absurd h (by omega)

private def constJetOfVec (v : Fin 19 → ℝ) : DoubleNullJetData4 where
  Ω₀   := fun _ => v 0
  g22  := fun _ => v 1
  g23  := fun _ => v 2
  g33  := fun _ => v 3
  b12  := fun _ => v 4
  b13  := fun _ => v 5
  k22  := fun _ => v 6
  k23  := fun _ => v 7
  k33  := fun _ => v 8
  w1   := fun _ => v 9
  b22  := fun _ => v 10
  b23  := fun _ => v 11
  h22  := fun _ => v 12
  h23  := fun _ => v 13
  h33  := fun _ => v 14
  w2   := fun _ => v 15
  b32  := fun _ => v 16
  b33  := fun _ => v 17
  tau3 := fun _ => v 18

private lemma jetFieldAt_avgPhiJet4 (η : ℝ → ℝ) (δJ : ℝ → DoubleNullJetData4) (k : Fin 19) :
    jetFieldAt k (avgPhiJet4 η δJ) = avgPhi η (fun τ => jetFieldAt k (δJ τ)) :=
  match k with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl
  | ⟨2, _⟩ => rfl
  | ⟨3, _⟩ => rfl
  | ⟨4, _⟩ => rfl
  | ⟨5, _⟩ => rfl
  | ⟨6, _⟩ => rfl
  | ⟨7, _⟩ => rfl
  | ⟨8, _⟩ => rfl
  | ⟨9, _⟩ => rfl
  | ⟨10, _⟩ => rfl
  | ⟨11, _⟩ => rfl
  | ⟨12, _⟩ => rfl
  | ⟨13, _⟩ => rfl
  | ⟨14, _⟩ => rfl
  | ⟨15, _⟩ => rfl
  | ⟨16, _⟩ => rfl
  | ⟨17, _⟩ => rfl
  | ⟨18, _⟩ => rfl
  | ⟨_ + 19, h⟩ => absurd h (by omega)

private lemma constJetOfVec_zero : constJetOfVec 0 = zeroJetData4 := rfl

private lemma constJetOfVec_add (u v : Fin 19 → ℝ) :
    constJetOfVec (u + v) = addJetData4 (constJetOfVec u) (constJetOfVec v) := rfl

private lemma constJetOfVec_smul (c : ℝ) (v : Fin 19 → ℝ) :
    constJetOfVec (c • v) = smulJetData4 c (constJetOfVec v) := rfl

private lemma linJetMetric4_basis_sum (J₀ δJ : DoubleNullJetData4) (z : Vec4) (a d : Fin 4) :
    linJetMetric4 J₀ δJ z a d =
      ∑ k : Fin 19,
        jetFieldAt k δJ (projH4 z) *
          linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) z a d := by
  let v : Fin 19 → ℝ := fun k => jetFieldAt k δJ (projH4 z)
  have hfreeze : linJetMetric4 J₀ δJ z = linJetMetric4 J₀ (constJetOfVec v) z := by
    dsimp only [linJetMetric4, constJetOfVec, v, jetFieldAt, jetBeta2, jetBeta3]
  rw [congrFun (congrFun hfreeze a) d]
  let L : (Fin 19 → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun u => linJetMetric4 J₀ (constJetOfVec u) z a d
      map_add' := fun u₁ u₂ => by
        rw [constJetOfVec_add, linJetMetric4_add]; rfl
      map_smul' := fun c u => by
        rw [constJetOfVec_smul, linJetMetric4_smul]; simp }
  have hv : v = ∑ k : Fin 19, v k • Pi.single k (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  change L v = ∑ k : Fin 19, v k * L (Pi.single k 1)
  conv_lhs => rw [hv]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, smul_eq_mul]

private abbrev JetSmoothOnCyl (U : Set Vec4) (J : DoubleNullJetData4) : Prop :=
  ∀ k : Fin 19, ContDiffOn ℝ smoothOrder (jetFieldAt k J) U

private abbrev JetParamSmoothOnCyl (U : Set Vec4) (δJ : ℝ → DoubleNullJetData4) : Prop :=
  ∀ k : Fin 19, ParamSmoothOnCyl U (fun τ => jetFieldAt k (δJ τ))

private lemma contDiffOn_jetDoubleNullMetric4_cyl {U : Set Vec4}
    (hmaps : MapsTo projH4 U U) {J : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J)
    (a d : Fin 4) :
    ContDiffOn ℝ smoothOrder (fun w => jetDoubleNullMetric4 J w a d) U := by
  have hp : ∀ k : Fin 19, ContDiffOn ℝ smoothOrder (fun w => jetFieldAt k J (projH4 w)) U :=
    fun k => (hJ k).comp contDiff_projH4.contDiffOn hmaps
  have hu : ContDiffOn ℝ smoothOrder (fun w : Vec4 => w 0) U := (coordCLM4 0).contDiff.contDiffOn
  have hΩ : ContDiffOn ℝ smoothOrder (jetOmega4 J) U :=
    (hp 0).mul (((hu.mul (hp 9)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 15))).exp)
  have hβ2 : ContDiffOn ℝ smoothOrder (jetBeta2 J) U :=
    ((hu.mul (hp 4)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 10))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp 16))
  have hβ3 : ContDiffOn ℝ smoothOrder (jetBeta3 J) U :=
    ((hu.mul (hp 5)).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 11))).add
      ((contDiffOn_const.mul (hu.pow 3)).mul (hp 17))
  have hγ22 : ContDiffOn ℝ smoothOrder (jetGamma22 J) U :=
    (((hp 1).add (hu.mul (hp 6))).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 12))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp 18)).mul (hp 1))
  have hγ23 : ContDiffOn ℝ smoothOrder (jetGamma23 J) U :=
    (((hp 2).add (hu.mul (hp 7))).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 13))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp 18)).mul (hp 2))
  have hγ33 : ContDiffOn ℝ smoothOrder (jetGamma33 J) U :=
    (((hp 3).add (hu.mul (hp 8))).add ((contDiffOn_const.mul (hu.pow 2)).mul (hp 14))).add
      (((contDiffOn_const.mul (hu.pow 3)).mul (hp 18)).mul (hp 3))
  exact contDiffOn_doubleNullMetric4 hΩ hβ2 hβ3 hγ22 hγ23 hγ33 a d

private lemma contDiffOn_linJetMetric4_cyl {U : Set Vec4}
    (hmaps : MapsTo projH4 U U)
    {J₀ δJ : DoubleNullJetData4} (hJ₀ : JetSmoothOnCyl U J₀) (hδJ : JetSmoothOnCyl U δJ)
    (a d : Fin 4) :
    ContDiffOn ℝ smoothOrder (fun w => linJetMetric4 J₀ δJ w a d) U := by
  have hp0 : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f U →
      ContDiffOn ℝ smoothOrder (fun w => f (projH4 w)) U :=
    fun hf => hf.comp contDiff_projH4.contDiffOn hmaps
  have hu : ContDiffOn ℝ smoothOrder (fun w : Vec4 => w 0) U := (coordCLM4 0).contDiff.contDiffOn
  have hc_h : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (1 / 2 : ℝ)) U := contDiffOn_const
  have hc_6 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (1 / 6 : ℝ)) U := contDiffOn_const
  have hc_t : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (1 / 12 : ℝ)) U := contDiffOn_const
  have hc_m4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (-4 : ℝ)) U := contDiffOn_const
  have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) U := contDiffOn_const
  have hew : ContDiffOn ℝ smoothOrder
      (fun w : Vec4 => Real.exp (w 0 * J₀.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * J₀.w2 (projH4 w))) U :=
    ((hu.mul (hp0 (hJ₀ 9))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hJ₀ 15)))).exp
  have hΩ : ContDiffOn ℝ smoothOrder
      (fun w : Vec4 => J₀.Ω₀ (projH4 w) *
        Real.exp (w 0 * J₀.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * J₀.w2 (projH4 w))) U :=
    (hp0 (hJ₀ 0)).mul hew
  have hdΩ : ContDiffOn ℝ smoothOrder
      (fun w : Vec4 => δJ.Ω₀ (projH4 w) *
        Real.exp (w 0 * J₀.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * J₀.w2 (projH4 w)) +
        (J₀.Ω₀ (projH4 w) *
          Real.exp (w 0 * J₀.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * J₀.w2 (projH4 w))) *
          (w 0 * δJ.w1 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * δJ.w2 (projH4 w))) U :=
    ((hp0 (hδJ 0)).mul hew).add
      (hΩ.mul ((hu.mul (hp0 (hδJ 9))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 15)))))
  have hdom := (hc_m4.mul hΩ).mul hdΩ
  have hb2 : ContDiffOn ℝ smoothOrder (jetBeta2 J₀) U :=
    ((hu.mul (hp0 (hJ₀ 4))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hJ₀ 10)))).add
      ((hc_6.mul (hu.pow 3)).mul (hp0 (hJ₀ 16)))
  have hb3 : ContDiffOn ℝ smoothOrder (jetBeta3 J₀) U :=
    ((hu.mul (hp0 (hJ₀ 5))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hJ₀ 11)))).add
      ((hc_6.mul (hu.pow 3)).mul (hp0 (hJ₀ 17)))
  have hdb2 : ContDiffOn ℝ smoothOrder (jetBeta2 δJ) U :=
    ((hu.mul (hp0 (hδJ 4))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 10)))).add
      ((hc_6.mul (hu.pow 3)).mul (hp0 (hδJ 16)))
  have hdb3 : ContDiffOn ℝ smoothOrder (jetBeta3 δJ) U :=
    ((hu.mul (hp0 (hδJ 5))).add ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 11)))).add
      ((hc_6.mul (hu.pow 3)).mul (hp0 (hδJ 17)))
  have hg22 : ContDiffOn ℝ smoothOrder (jetGamma22 J₀) U := contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ₀ 2 2
  have hg23 : ContDiffOn ℝ smoothOrder (jetGamma23 J₀) U := contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ₀ 2 3
  have hg33 : ContDiffOn ℝ smoothOrder (jetGamma33 J₀) U := contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ₀ 3 3
  have hdg22 : ContDiffOn ℝ smoothOrder (fun w : Vec4 =>
      δJ.g22 (projH4 w) + w 0 * δJ.k22 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * δJ.h22 (projH4 w) +
      (1 / 12 : ℝ) * (w 0) ^ 3 * (δJ.tau3 (projH4 w) * J₀.g22 (projH4 w) + J₀.tau3 (projH4 w) * δJ.g22 (projH4 w))) U :=
    (((hp0 (hδJ 1)).add (hu.mul (hp0 (hδJ 6)))).add
      ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 12)))).add
      ((hc_t.mul (hu.pow 3)).mul (((hp0 (hδJ 18)).mul (hp0 (hJ₀ 1))).add ((hp0 (hJ₀ 18)).mul (hp0 (hδJ 1)))))
  have hdg23 : ContDiffOn ℝ smoothOrder (fun w : Vec4 =>
      δJ.g23 (projH4 w) + w 0 * δJ.k23 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * δJ.h23 (projH4 w) +
      (1 / 12 : ℝ) * (w 0) ^ 3 * (δJ.tau3 (projH4 w) * J₀.g23 (projH4 w) + J₀.tau3 (projH4 w) * δJ.g23 (projH4 w))) U :=
    (((hp0 (hδJ 2)).add (hu.mul (hp0 (hδJ 7)))).add
      ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 13)))).add
      ((hc_t.mul (hu.pow 3)).mul (((hp0 (hδJ 18)).mul (hp0 (hJ₀ 2))).add ((hp0 (hJ₀ 18)).mul (hp0 (hδJ 2)))))
  have hdg33 : ContDiffOn ℝ smoothOrder (fun w : Vec4 =>
      δJ.g33 (projH4 w) + w 0 * δJ.k33 (projH4 w) + (1 / 2 : ℝ) * (w 0) ^ 2 * δJ.h33 (projH4 w) +
      (1 / 12 : ℝ) * (w 0) ^ 3 * (δJ.tau3 (projH4 w) * J₀.g33 (projH4 w) + J₀.tau3 (projH4 w) * δJ.g33 (projH4 w))) U :=
    (((hp0 (hδJ 3)).add (hu.mul (hp0 (hδJ 8)))).add
      ((hc_h.mul (hu.pow 2)).mul (hp0 (hδJ 14)))).add
      ((hc_t.mul (hu.pow 3)).mul (((hp0 (hδJ 18)).mul (hp0 (hJ₀ 3))).add ((hp0 (hJ₀ 18)).mul (hp0 (hδJ 3)))))
  have hds2 := ((((hdg22.mul hb2).add (hg22.mul hdb2)).add (hdg23.mul hb3)).add (hg23.mul hdb3)).neg
  have hds3 := ((((hdg23.mul hb2).add (hg23.mul hdb2)).add (hdg33.mul hb3)).add (hg33.mul hdb3)).neg
  have hdg11 := ((((((hdg22.mul (hb2.pow 2)).add (((hc2.mul hg22).mul hb2).mul hdb2)).add
    (((hc2.mul hdg23).mul hb2).mul hb3)).add
    (((hc2.mul hg23).mul hdb2).mul hb3)).add
    (((hc2.mul hg23).mul hb2).mul hdb3)).add
    (hdg33.mul (hb3.pow 2))).add (((hc2.mul hg33).mul hb3).mul hdb3)
  fin_cases a <;> fin_cases d <;>
    simp only [linJetMetric4, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  all_goals
    first
    | exact contDiffOn_const
    | exact hdom
    | exact hdg11
    | exact hds2
    | exact hds3
    | exact hdg22
    | exact hdg23
    | exact hdg33

private lemma jetSmoothOnCyl_constJetOfVec (U : Set Vec4) (v : Fin 19 → ℝ) :
    JetSmoothOnCyl U (constJetOfVec v) := fun k =>
  match k with
  | ⟨0, _⟩ => contDiffOn_const
  | ⟨1, _⟩ => contDiffOn_const
  | ⟨2, _⟩ => contDiffOn_const
  | ⟨3, _⟩ => contDiffOn_const
  | ⟨4, _⟩ => contDiffOn_const
  | ⟨5, _⟩ => contDiffOn_const
  | ⟨6, _⟩ => contDiffOn_const
  | ⟨7, _⟩ => contDiffOn_const
  | ⟨8, _⟩ => contDiffOn_const
  | ⟨9, _⟩ => contDiffOn_const
  | ⟨10, _⟩ => contDiffOn_const
  | ⟨11, _⟩ => contDiffOn_const
  | ⟨12, _⟩ => contDiffOn_const
  | ⟨13, _⟩ => contDiffOn_const
  | ⟨14, _⟩ => contDiffOn_const
  | ⟨15, _⟩ => contDiffOn_const
  | ⟨16, _⟩ => contDiffOn_const
  | ⟨17, _⟩ => contDiffOn_const
  | ⟨18, _⟩ => contDiffOn_const
  | ⟨_ + 19, h⟩ => absurd h (by omega)

private lemma linJetMetric4_avgPhi_eqOn {U : Set Vec4}
    (hmaps : MapsTo projH4 U U) {η : ℝ → ℝ} (hη : Continuous η)
    {J₀ : DoubleNullJetData4} (hJ₀ : JetSmoothOnCyl U J₀)
    {δJ : ℝ → DoubleNullJetData4} (hδJ : JetParamSmoothOnCyl U δJ) :
    (∀ a d : Fin 4, ParamSmoothOnCyl U (fun τ w => linJetMetric4 J₀ (δJ τ) w a d)) ∧
    (∀ w ∈ U, ∀ a d : Fin 4,
      linJetMetric4 J₀ (avgPhiJet4 η δJ) w a d =
        avgPhi η (fun τ u => linJetMetric4 J₀ (δJ τ) u a d) w) := by
  have hterm_sm : ∀ (a d : Fin 4) (k : Fin 19),
      ParamSmoothOnCyl U (fun τ w =>
        jetFieldAt k (δJ τ) (projH4 w) *
          linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) w a d) :=
    fun a d k => ContDiffOn.mul (ParamSmoothOnCyl.comp_projH4 hmaps (hδJ k))
      (paramSmooth_const_tau
        (contDiffOn_linJetMetric4_cyl hmaps hJ₀ (jetSmoothOnCyl_constJetOfVec U _) a d))
  refine ⟨fun a d => ?_, fun w hw a d => ?_⟩
  · have hfn : (fun q : Pt2 × Vec4 => linJetMetric4 J₀ (δJ q.1.1) q.2 a d) =
        fun q : Pt2 × Vec4 => ∑ k : Fin 19,
          jetFieldAt k (δJ q.1.1) (projH4 q.2) *
            linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) q.2 a d := by
      ext q; exact linJetMetric4_basis_sum J₀ (δJ q.1.1) q.2 a d
    change ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linJetMetric4 J₀ (δJ q.1.1) q.2 a d) _
    rw [hfn]
    exact ContDiffOn.sum fun k _ => hterm_sm a d k
  · rw [linJetMetric4_basis_sum J₀ (avgPhiJet4 η δJ) w a d]
    have hfn : (fun τ u => linJetMetric4 J₀ (δJ τ) u a d) =
        fun τ u => ∑ k : Fin 19,
          jetFieldAt k (δJ τ) (projH4 u) *
            linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) u a d := by
      ext τ u; exact linJetMetric4_basis_sum J₀ (δJ τ) u a d
    rw [hfn, avgPhi_finset_sum Finset.univ hη (fun k _ => hterm_sm a d k) hw]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [jetFieldAt_avgPhiJet4]
    have hhelper : ∀ (f : ℝ → Vec4 → ℝ) (c : Vec4 → ℝ),
        avgPhi η f (projH4 w) * c w = avgPhi η (fun τ u => f τ (projH4 u) * c u) w := by
      intro f c
      have hc : avgPhi η (fun τ u => f τ (projH4 u) * c u) w =
          avgPhi η (fun τ u => f τ (projH4 u) * c w) w := rfl
      rw [hc, avgPhi_mul_const]; rfl
    exact hhelper (fun τ => jetFieldAt k (δJ τ))
      (fun u => linJetMetric4 J₀ (constJetOfVec (Pi.single k 1)) u a d)

/-! #### Open Cylindrical Lorentzian Domain `cylDom4` and Stage-by-Stage `shiftPhi4` / `avgPhi` Commutation -/

private def cylDom4 (U : Set Vec4) (J : DoubleNullJetData4) : Set Vec4 :=
  {w ∈ U | 0 < jetGamma22 J w ∧ 0 < jetGamma22 J w * jetGamma33 J w - (jetGamma23 J w) ^ 2}

private lemma cylDom4_props {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {J : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J)
    (hΩ : ∀ w ∈ U, 0 < J.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J.g22 w * J.g33 w - (J.g23 w) ^ 2) :
    let W := cylDom4 U J
    W ⊆ U ∧
    IsOpen W ∧
    MapsTo projH4 U W ∧
    (∀ a d : Fin 4, ContDiffOn ℝ smoothOrder (fun w => jetDoubleNullMetric4 J w a d) W) ∧
    (∀ w ∈ W, (jetDoubleNullMetric4 J w).det ≠ 0) ∧
    (∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => ricci4 (jetDoubleNullMetric4 J) (projH4 w) μ ν) U) := by
  intro W
  have hsub : W ⊆ U := fun _ hw => hw.1
  have hc22 : ContinuousOn (jetGamma22 J) U :=
    (contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ 2 2).continuousOn
  have hc23 : ContinuousOn (jetGamma23 J) U :=
    (contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ 2 3).continuousOn
  have hc33 : ContinuousOn (jetGamma33 J) U :=
    (contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ 3 3).continuousOn
  have hW_open : IsOpen W := by
    have h1 : IsOpen {w ∈ U | 0 < jetGamma22 J w} :=
      hc22.isOpen_inter_preimage hU isOpen_Ioi
    have h2 : IsOpen {w ∈ U | 0 < jetGamma22 J w * jetGamma33 J w - (jetGamma23 J w) ^ 2} :=
      ((hc22.mul hc33).sub (hc23.pow 2)).isOpen_inter_preimage hU isOpen_Ioi
    have heq : W = {w ∈ U | 0 < jetGamma22 J w} ∩
        {w ∈ U | 0 < jetGamma22 J w * jetGamma33 J w - (jetGamma23 J w) ^ 2} := by
      ext w; simp only [W, cylDom4, Set.mem_inter_iff, Set.mem_ofPred]; tauto
    rw [heq]; exact h1.inter h2
  have hmaps_W : MapsTo projH4 U W := by
    intro w hw
    have hp : projH4 w ∈ U := hmaps hw
    have hp0 : (projH4 w) 0 = 0 := projH4_zero w
    have hpp : projH4 (projH4 w) = projH4 w := projH4_eq_self hp0
    refine ⟨hp, ?_, ?_⟩ <;>
      simp [jetGamma22, jetGamma23, jetGamma33, hp0, hpp, hg22 _ hp, hdet0 _ hp]
  have hM_cd : ∀ a d : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => jetDoubleNullMetric4 J w a d) W :=
    fun a d => (contDiffOn_jetDoubleNullMetric4_cyl hmaps hJ a d).mono hsub
  have hdet_ne : ∀ w ∈ W, (jetDoubleNullMetric4 J w).det ≠ 0 := by
    intro w hw
    have hΩ_pos : 0 < jetOmega4 J w :=
      mul_pos (hΩ (projH4 w) (hmaps hw.1)) (Real.exp_pos _)
    have hinv := inv_doubleNullMetric4
      (Ω := jetOmega4 J) (β2 := jetBeta2 J) (β3 := jetBeta3 J)
      (γ22 := jetGamma22 J) (γ23 := jetGamma23 J) (γ33 := jetGamma33 J)
      (z := w) (ne_of_gt hΩ_pos) (ne_of_gt hw.2.2)
    change (jetDoubleNullMetric4 J w)⁻¹ = _ at hinv
    intro hdet
    have h0 : (jetDoubleNullMetric4 J w)⁻¹ = 0 :=
      Matrix.nonsing_inv_apply_not_isUnit _ (fun hu => (isUnit_iff_ne_zero.mp hu) hdet)
    rw [h0] at hinv
    have h01 := congr_fun (congr_fun hinv 0) 1
    simp only [Matrix.zero_apply, doubleNullInvMat4, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue] at h01
    have hpos : 0 < 1 / (2 * jetOmega4 J w ^ 2) := by positivity
    linarith
  have hRic_cd : ∀ μ ν : Fin 4,
      ContDiffOn ℝ smoothOrder (fun w => ricci4 (jetDoubleNullMetric4 J) (projH4 w) μ ν) U := by
    have hinv_cd : ∀ i j : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => (jetDoubleNullMetric4 J w)⁻¹ i j) W :=
      contDiffOn_inv_entry4_smooth hM_cd hdet_ne
    have hp_W : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f W → ∀ α : Fin 4,
        ContDiffOn ℝ smoothOrder (pderiv4 α f) W := by
      intro f hf α
      have h1 := paramSmooth_pderiv4 hW_open α (paramSmooth_const_tau hf)
      exact h1.comp (contDiff_const.prodMk contDiff_id).contDiffOn
        fun _ (hw : _ ∈ W) => (⟨trivial, hw⟩ : (((0 : ℝ), (0 : ℝ)), _) ∈ Set.univ ×ˢ W)
    have hB_cd : ∀ ρ μ ν : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => christoffelB4 (jetDoubleNullMetric4 J) w ρ μ ν) W :=
      fun ρ μ ν =>
        (((hp_W (hM_cd ν ρ) μ).add (hp_W (hM_cd μ ρ) ν)).sub (hp_W (hM_cd μ ν) ρ))
    have hGam_cd : ∀ σ μ ν : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => christoffel4 (jetDoubleNullMetric4 J) w σ μ ν) W :=
      fun σ μ ν =>
        contDiffOn_const.mul (ContDiffOn.sum fun ρ _ => (hinv_cd σ ρ).mul (hB_cd ρ μ ν))
    have hRiem_cd : ∀ σ ρ μ ν : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => riemann4 (jetDoubleNullMetric4 J) w σ ρ μ ν) W :=
      fun σ ρ μ ν =>
        ((hp_W (hGam_cd σ ν ρ) μ).sub (hp_W (hGam_cd σ μ ρ) ν)).add
          (ContDiffOn.sum fun lam _ =>
            (((hGam_cd σ μ lam).mul (hGam_cd lam ν ρ)).sub
              ((hGam_cd σ ν lam).mul (hGam_cd lam μ ρ))))
    intro μ ν
    have hRic_W : ContDiffOn ℝ smoothOrder (fun w => ricci4 (jetDoubleNullMetric4 J) w μ ν) W :=
      ContDiffOn.sum fun σ _ => hRiem_cd σ μ σ ν
    exact hRic_W.comp contDiff_projH4.contDiffOn hmaps_W
  exact ⟨hsub, hW_open, hmaps_W, hM_cd, hdet_ne, hRic_cd⟩

private lemma jetSmoothOnCyl_toStages {U : Set Vec4} {J : DoubleNullJetData4}
    (hJ : JetSmoothOnCyl U J) :
    JetSmoothOnCyl U J.toStage0 ∧
    JetSmoothOnCyl U J.toStage1 ∧
    JetSmoothOnCyl U J.toStage2 ∧
    JetSmoothOnCyl U J.toStage3 ∧
    JetSmoothOnCyl U J.toStage4 := by
  have st : ∀ J' : DoubleNullJetData4,
      ContDiffOn ℝ smoothOrder J'.Ω₀ U →
      ContDiffOn ℝ smoothOrder J'.g22 U →
      ContDiffOn ℝ smoothOrder J'.g23 U →
      ContDiffOn ℝ smoothOrder J'.g33 U →
      ContDiffOn ℝ smoothOrder J'.b12 U →
      ContDiffOn ℝ smoothOrder J'.b13 U →
      ContDiffOn ℝ smoothOrder J'.k22 U →
      ContDiffOn ℝ smoothOrder J'.k23 U →
      ContDiffOn ℝ smoothOrder J'.k33 U →
      ContDiffOn ℝ smoothOrder J'.w1 U →
      ContDiffOn ℝ smoothOrder J'.b22 U →
      ContDiffOn ℝ smoothOrder J'.b23 U →
      ContDiffOn ℝ smoothOrder J'.h22 U →
      ContDiffOn ℝ smoothOrder J'.h23 U →
      ContDiffOn ℝ smoothOrder J'.h33 U →
      ContDiffOn ℝ smoothOrder J'.w2 U →
      ContDiffOn ℝ smoothOrder J'.b32 U →
      ContDiffOn ℝ smoothOrder J'.b33 U →
      ContDiffOn ℝ smoothOrder J'.tau3 U →
      JetSmoothOnCyl U J' :=
    fun _ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 c16 c17 c18 k =>
      match k with
      | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3 | ⟨4, _⟩ => c4
      | ⟨5, _⟩ => c5 | ⟨6, _⟩ => c6 | ⟨7, _⟩ => c7 | ⟨8, _⟩ => c8 | ⟨9, _⟩ => c9
      | ⟨10, _⟩ => c10 | ⟨11, _⟩ => c11 | ⟨12, _⟩ => c12 | ⟨13, _⟩ => c13 | ⟨14, _⟩ => c14
      | ⟨15, _⟩ => c15 | ⟨16, _⟩ => c16 | ⟨17, _⟩ => c17 | ⟨18, _⟩ => c18
      | ⟨_ + 19, h⟩ => absurd h (by omega)
  have h0 := hJ 0; have h1 := hJ 1; have h2 := hJ 2; have h3 := hJ 3
  have h4 := hJ 4; have h5 := hJ 5; have h6 := hJ 6; have h7 := hJ 7
  have h8 := hJ 8; have h9 := hJ 9; have h10 := hJ 10; have h11 := hJ 11
  exact ⟨st J.toStage0 h0 h1 h2 h3 contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const,
    st J.toStage1 h0 h1 h2 h3 h4 h5 contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const,
    st J.toStage2 h0 h1 h2 h3 h4 h5 h6 h7 h8 contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const,
    st J.toStage3 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const,
    st J.toStage4 h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 contDiffOn_const contDiffOn_const
      contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const contDiffOn_const⟩


private lemma linStage2MatEntry_linear (g22 g23 g33 dg22 dg23 dg33 : ℝ) (i j : Fin 3) :
    linStage2MatEntry g22 g23 g33 dg22 dg23 dg33 i j =
      dg22 * linStage2MatEntry g22 g23 g33 1 0 0 i j +
      dg23 * linStage2MatEntry g22 g23 g33 0 1 0 i j +
      dg33 * linStage2MatEntry g22 g23 g33 0 0 1 i j := by
  fin_cases i <;> fin_cases j <;> simp only [linStage2MatEntry] <;> ring

private lemma linStage2Mat4_shiftPhi4 (τ : ℝ) {g22 g23 g33 : Vec4 → ℝ}
    (hg22 : ∀ w, g22 (shiftPhi4 τ w) = g22 w)
    (hg23 : ∀ w, g23 (shiftPhi4 τ w) = g23 w)
    (hg33 : ∀ w, g33 (shiftPhi4 τ w) = g33 w)
    (δg22 δg23 δg33 : Vec4 → ℝ) (i j : Fin 3) (z : Vec4) :
    linStage2Mat4 g22 g23 g33
      (fun w => δg22 (shiftPhi4 τ w))
      (fun w => δg23 (shiftPhi4 τ w))
      (fun w => δg33 (shiftPhi4 τ w)) i j z =
      linStage2Mat4 g22 g23 g33 δg22 δg23 δg33 i j (shiftPhi4 τ z) := by
  unfold linStage2Mat4
  dsimp only
  rw [projH4_shiftPhi4, hg22 (projH4 z), hg23 (projH4 z), hg33 (projH4 z),
      pderiv4_shiftPhi4 τ 1 δg22 (projH4 z),
      pderiv4_shiftPhi4 τ 1 δg23 (projH4 z),
      pderiv4_shiftPhi4 τ 1 δg33 (projH4 z)]

private lemma linStage2Mat4_eqOn_of_eqOn {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    (g22 g23 g33 : Vec4 → ℝ) {a22 a23 a33 b22 b23 b33 : Vec4 → ℝ}
    (h22 : Set.EqOn a22 b22 U) (h23 : Set.EqOn a23 b23 U) (h33 : Set.EqOn a33 b33 U)
    (i j : Fin 3) {z : Vec4} (hz : z ∈ U) :
    linStage2Mat4 g22 g23 g33 a22 a23 a33 i j z =
      linStage2Mat4 g22 g23 g33 b22 b23 b33 i j z := by
  have hp : projH4 z ∈ U := hmaps hz
  have e22 : a22 =ᶠ[𝓝 (projH4 z)] b22 := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) h22
  have e23 : a23 =ᶠ[𝓝 (projH4 z)] b23 := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) h23
  have e33 : a33 =ᶠ[𝓝 (projH4 z)] b33 := Filter.eventuallyEq_of_mem (hU.mem_nhds hp) h33
  unfold linStage2Mat4; dsimp only
  rw [pderiv4_eq_of_eventuallyEq e22 1, pderiv4_eq_of_eventuallyEq e23 1,
      pderiv4_eq_of_eventuallyEq e33 1]

private lemma linStage2Mat4_avgPhi_eqOn {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {η : ℝ → ℝ} (hη : Continuous η)
    {g22 g23 g33 : Vec4 → ℝ}
    (hg22 : ContDiffOn ℝ smoothOrder g22 U)
    (hg23 : ContDiffOn ℝ smoothOrder g23 U)
    (hg33 : ContDiffOn ℝ smoothOrder g33 U)
    (hΔ : ∀ w ∈ U, g22 w * g33 w - (g23 w) ^ 2 ≠ 0)
    {G22 G23 G33 : ℝ → Vec4 → ℝ}
    (hG22 : ParamSmoothOnCyl U G22)
    (hG23 : ParamSmoothOnCyl U G23)
    (hG33 : ParamSmoothOnCyl U G33)
    (i j : Fin 3) :
    ParamSmoothOnCyl U (fun τ w => linStage2Mat4 g22 g23 g33 (G22 τ) (G23 τ) (G33 τ) i j w) ∧
    ∀ w ∈ U,
      linStage2Mat4 g22 g23 g33 (avgPhi η G22) (avgPhi η G23) (avgPhi η G33) i j w =
        avgPhi η (fun τ u => linStage2Mat4 g22 g23 g33 (G22 τ) (G23 τ) (G33 τ) i j u) w := by
  have hentry_cd : ∀ c1 c2 c3 : ℝ,
      ContDiffOn ℝ smoothOrder
        (fun w => linStage2MatEntry (g22 (projH4 w)) (g23 (projH4 w)) (g33 (projH4 w)) c1 c2 c3 i j) U := by
    intro c1 c2 c3
    have p22 := hg22.comp contDiff_projH4.contDiffOn hmaps
    have p23 := hg23.comp contDiff_projH4.contDiffOn hmaps
    have p33 := hg33.comp contDiff_projH4.contDiffOn hmaps
    have hc4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (4 : ℝ)) U := contDiffOn_const
    have hc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (2 : ℝ)) U := contDiffOn_const
    have hcm2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (-2 : ℝ)) U := contDiffOn_const
    have hcm4 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (-4 : ℝ)) U := contDiffOn_const
    have hcc1 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => c1) U := contDiffOn_const
    have hcc2 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => c2) U := contDiffOn_const
    have hcc3 : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => c3) U := contDiffOn_const
    have pden : ContDiffOn ℝ smoothOrder
        (fun w => 4 * (g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2)) U :=
      hc4.mul ((p22.mul p33).sub (p23.pow 2))
    have hden_ne : ∀ w ∈ U, 4 * (g22 (projH4 w) * g33 (projH4 w) - (g23 (projH4 w)) ^ 2) ≠ 0 :=
      fun w hw => mul_ne_zero (by norm_num) (hΔ _ (hmaps hw))
    fin_cases i <;> fin_cases j <;> dsimp only [linStage2MatEntry, Fin.isValue]
    · exact ((((p22.mul hcc3).add ((hc2.mul p23).mul hcc2)).sub
        ((hc2.mul p33).mul hcc1)).neg).div pden hden_ne
    · exact (((((hcm4.mul p22).mul hcc2).add
        ((hc2.mul p23).mul hcc1))).neg).div pden hden_ne
    · exact ((p22.mul hcc1).neg).div pden hden_ne
    · exact ((((hc2.mul p23).mul hcc3).sub
        (p33.mul hcc2)).neg).div pden hden_ne
    · exact (((p22.neg.mul hcc3).sub (p33.mul hcc1)).neg).div pden hden_ne
    · exact (((p22.neg.mul hcc2).add
        ((hc2.mul p23).mul hcc1)).neg).div pden hden_ne
    · exact ((p33.mul hcc3).neg).div pden hden_ne
    · exact ((((hc2.mul p23).mul hcc3).sub
        ((hc4.mul p33).mul hcc2)).neg).div pden hden_ne
    · exact (((((hcm2.mul p22).mul hcc3).add
        ((hc2.mul p23).mul hcc2)).add
        (p33.mul hcc1)).neg).div pden hden_ne
  let e1 := fun w => linStage2MatEntry (g22 (projH4 w)) (g23 (projH4 w)) (g33 (projH4 w)) 1 0 0 i j
  let e2 := fun w => linStage2MatEntry (g22 (projH4 w)) (g23 (projH4 w)) (g33 (projH4 w)) 0 1 0 i j
  let e3 := fun w => linStage2MatEntry (g22 (projH4 w)) (g23 (projH4 w)) (g33 (projH4 w)) 0 0 1 i j
  have s1 : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (G22 τ) (projH4 w) * e1 w) :=
    ContDiffOn.mul (ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 hG22))
      (paramSmooth_const_tau (hentry_cd 1 0 0))
  have s2 : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (G23 τ) (projH4 w) * e2 w) :=
    ContDiffOn.mul (ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 hG23))
      (paramSmooth_const_tau (hentry_cd 0 1 0))
  have s3 : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (G33 τ) (projH4 w) * e3 w) :=
    ContDiffOn.mul (ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 hG33))
      (paramSmooth_const_tau (hentry_cd 0 0 1))
  have hdecomp : ∀ (a22 a23 a33 : Vec4 → ℝ) (w : Vec4),
      linStage2Mat4 g22 g23 g33 a22 a23 a33 i j w =
        pderiv4 1 a22 (projH4 w) * e1 w +
        pderiv4 1 a23 (projH4 w) * e2 w +
        pderiv4 1 a33 (projH4 w) * e3 w := fun a22 a23 a33 w =>
    linStage2MatEntry_linear _ _ _ _ _ _ i j
  refine ⟨?_, fun w hw => ?_⟩
  · have hfn : (fun q : Pt2 × Vec4 => linStage2Mat4 g22 g23 g33 (G22 q.1.1) (G23 q.1.1) (G33 q.1.1) i j q.2) =
        fun q : Pt2 × Vec4 =>
          pderiv4 1 (G22 q.1.1) (projH4 q.2) * e1 q.2 +
          pderiv4 1 (G23 q.1.1) (projH4 q.2) * e2 q.2 +
          pderiv4 1 (G33 q.1.1) (projH4 q.2) * e3 q.2 := by
      ext q; exact hdecomp _ _ _ q.2
    change ContDiffOn ℝ smoothOrder (fun q : Pt2 × Vec4 => linStage2Mat4 g22 g23 g33 (G22 q.1.1) (G23 q.1.1) (G33 q.1.1) i j q.2) _
    rw [hfn]
    exact (s1.add s2).add s3
  · have hp : projH4 w ∈ U := hmaps hw
    rw [hdecomp]
    have hfn : (fun τ u => linStage2Mat4 g22 g23 g33 (G22 τ) (G23 τ) (G33 τ) i j u) =
        fun τ u =>
          pderiv4 1 (G22 τ) (projH4 u) * e1 u +
          pderiv4 1 (G23 τ) (projH4 u) * e2 u +
          pderiv4 1 (G33 τ) (projH4 u) * e3 u := by
      ext τ u; exact hdecomp _ _ _ u
    rw [hfn, avgPhi_add hη (s1.add s2) s3 hw, avgPhi_add hη s1 s2 hw,
        pderiv4_avgPhi_eqOn hU hη hG22 1 hp,
        pderiv4_avgPhi_eqOn hU hη hG23 1 hp,
        pderiv4_avgPhi_eqOn hU hη hG33 1 hp]
    have hmul : ∀ (f : ℝ → Vec4 → ℝ) (c : Vec4 → ℝ),
        avgPhi η f (projH4 w) * c w = avgPhi η (fun τ u => f τ (projH4 u) * c u) w := by
      intro f c
      have hc : avgPhi η (fun τ u => f τ (projH4 u) * c u) w =
          avgPhi η (fun τ u => f τ (projH4 u) * c w) w := rfl
      rw [hc, avgPhi_mul_const]; rfl
    rw [hmul (fun τ => pderiv4 1 (G22 τ)) e1,
        hmul (fun τ => pderiv4 1 (G23 τ)) e2,
        hmul (fun τ => pderiv4 1 (G33 τ)) e3]

/-! #### Exact `genLinStage1Step..5` Commutation with `shiftPhi4` and `avgPhiJet4` -/


private lemma doubleNullJetData4_ext {J₁ J₂ : DoubleNullJetData4}
    (h0 : J₁.Ω₀ = J₂.Ω₀) (h1 : J₁.g22 = J₂.g22) (h2 : J₁.g23 = J₂.g23) (h3 : J₁.g33 = J₂.g33)
    (h4 : J₁.b12 = J₂.b12) (h5 : J₁.b13 = J₂.b13)
    (h6 : J₁.k22 = J₂.k22) (h7 : J₁.k23 = J₂.k23) (h8 : J₁.k33 = J₂.k33)
    (h9 : J₁.w1 = J₂.w1) (h10 : J₁.b22 = J₂.b22) (h11 : J₁.b23 = J₂.b23)
    (h12 : J₁.h22 = J₂.h22) (h13 : J₁.h23 = J₂.h23) (h14 : J₁.h33 = J₂.h33)
    (h15 : J₁.w2 = J₂.w2) (h16 : J₁.b32 = J₂.b32) (h17 : J₁.b33 = J₂.b33)
    (h18 : J₁.tau3 = J₂.tau3) : J₁ = J₂ := by
  cases J₁; cases J₂; simp_all

private lemma genLinStages_shiftPhi4 (τ : ℝ) {J_bg : DoubleNullJetData4}
    (hJ : shiftPhiJet4 τ J_bg = J_bg) :
    (∀ (μ_div : ℝ) (δJ₀ : DoubleNullJetData4),
      genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀) =
        shiftPhiJet4 τ (genLinStage1Step μ_div J_bg δJ₀)) ∧
    (∀ (δJ₁ : DoubleNullJetData4) (z : Vec4) (i : Fin 3),
      genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z i =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) i) ∧
    (∀ (μ_k : ℝ) (δJ₁ : DoubleNullJetData4),
      genLinStage2Step μ_k J_bg (shiftPhiJet4 τ δJ₁) =
        shiftPhiJet4 τ (genLinStage2Step μ_k J_bg δJ₁)) ∧
    (∀ (μ_w : ℝ) (δJ₂ : DoubleNullJetData4),
      genLinStage3Step μ_w J_bg (shiftPhiJet4 τ δJ₂) =
        shiftPhiJet4 τ (genLinStage3Step μ_w J_bg δJ₂)) ∧
    (∀ (δJ₃ : DoubleNullJetData4),
      genLinStage4Step J_bg (shiftPhiJet4 τ δJ₃) =
        shiftPhiJet4 τ (genLinStage4Step J_bg δJ₃)) ∧
    (∀ (δJ₄ : DoubleNullJetData4) (z : Vec4) (i : Fin 3),
      genLinStage5SymRHS J_bg (shiftPhiJet4 τ δJ₄) z i =
        genLinStage5SymRHS J_bg δJ₄ (shiftPhi4 τ z) i) := by
  have fΩ : ∀ w, J_bg.Ω₀ (shiftPhi4 τ w) = J_bg.Ω₀ w := fun w => congrFun (congrArg DoubleNullJetData4.Ω₀ hJ) w
  have fg22 : ∀ w, J_bg.g22 (shiftPhi4 τ w) = J_bg.g22 w := fun w => congrFun (congrArg DoubleNullJetData4.g22 hJ) w
  have fg23 : ∀ w, J_bg.g23 (shiftPhi4 τ w) = J_bg.g23 w := fun w => congrFun (congrArg DoubleNullJetData4.g23 hJ) w
  have fg33 : ∀ w, J_bg.g33 (shiftPhi4 τ w) = J_bg.g33 w := fun w => congrFun (congrArg DoubleNullJetData4.g33 hJ) w
  have fb12 : ∀ w, J_bg.b12 (shiftPhi4 τ w) = J_bg.b12 w := fun w => congrFun (congrArg DoubleNullJetData4.b12 hJ) w
  have fb13 : ∀ w, J_bg.b13 (shiftPhi4 τ w) = J_bg.b13 w := fun w => congrFun (congrArg DoubleNullJetData4.b13 hJ) w
  have fk22 : ∀ w, J_bg.k22 (shiftPhi4 τ w) = J_bg.k22 w := fun w => congrFun (congrArg DoubleNullJetData4.k22 hJ) w
  have fk23 : ∀ w, J_bg.k23 (shiftPhi4 τ w) = J_bg.k23 w := fun w => congrFun (congrArg DoubleNullJetData4.k23 hJ) w
  have fk33 : ∀ w, J_bg.k33 (shiftPhi4 τ w) = J_bg.k33 w := fun w => congrFun (congrArg DoubleNullJetData4.k33 hJ) w
  have fb22 : ∀ w, J_bg.b22 (shiftPhi4 τ w) = J_bg.b22 w := fun w => congrFun (congrArg DoubleNullJetData4.b22 hJ) w
  have fb23 : ∀ w, J_bg.b23 (shiftPhi4 τ w) = J_bg.b23 w := fun w => congrFun (congrArg DoubleNullJetData4.b23 hJ) w
  have fh22 : ∀ w, J_bg.h22 (shiftPhi4 τ w) = J_bg.h22 w := fun w => congrFun (congrArg DoubleNullJetData4.h22 hJ) w
  have fh23 : ∀ w, J_bg.h23 (shiftPhi4 τ w) = J_bg.h23 w := fun w => congrFun (congrArg DoubleNullJetData4.h23 hJ) w
  have fh33 : ∀ w, J_bg.h33 (shiftPhi4 τ w) = J_bg.h33 w := fun w => congrFun (congrArg DoubleNullJetData4.h33 hJ) w
  have hst : ∀ J' : DoubleNullJetData4, shiftPhiJet4 τ J' = J' →
      ∀ δJ : DoubleNullJetData4,
        (∀ w μ ν, ricci4 (jetDoubleNullMetric4 J') (shiftPhi4 τ w) μ ν =
          ricci4 (jetDoubleNullMetric4 J') w μ ν) ∧
        (∀ w μ ν, linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (shiftPhiJet4 τ δJ)) w μ ν =
          linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ) (shiftPhi4 τ w) μ ν) ∧
        (∀ w α μ ν,
          pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (shiftPhiJet4 τ δJ)) u μ ν) w =
            pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ) u μ ν) (shiftPhi4 τ w)) := by
    intro J' hJ' δJ
    have hg0 : (fun w => jetDoubleNullMetric4 J' (shiftPhi4 τ w)) = jetDoubleNullMetric4 J' := by
      ext w a d; rw [← jetDoubleNullMetric4_shiftPhi4, hJ']
    have hg1 : linJetMetric4 J' (shiftPhiJet4 τ δJ) = fun w => linJetMetric4 J' δJ (shiftPhi4 τ w) := by
      ext w a d; rw [← linJetMetric4_shiftPhi4, hJ']
    obtain ⟨hric, hlin, hplin⟩ := ricci4_and_linRicci4_shiftPhi4 τ (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ)
    rw [hg0] at hric hlin hplin
    rw [← hg1] at hlin hplin
    exact ⟨fun w μ ν => (hric w μ ν).symm, hlin, hplin⟩
  obtain ⟨e0, e1, e2, e3, e4⟩ := shiftPhiJet4_toStages τ J_bg
  have hs0 : shiftPhiJet4 τ J_bg.toStage0 = J_bg.toStage0 := e0.symm.trans (congrArg DoubleNullJetData4.toStage0 hJ)
  have hs1 : shiftPhiJet4 τ J_bg.toStage1 = J_bg.toStage1 := e1.symm.trans (congrArg DoubleNullJetData4.toStage1 hJ)
  have hs2 : shiftPhiJet4 τ J_bg.toStage2 = J_bg.toStage2 := e2.symm.trans (congrArg DoubleNullJetData4.toStage2 hJ)
  have hs3 : shiftPhiJet4 τ J_bg.toStage3 = J_bg.toStage3 := e3.symm.trans (congrArg DoubleNullJetData4.toStage3 hJ)
  have hs4 : shiftPhiJet4 τ J_bg.toStage4 = J_bg.toStage4 := e4.symm.trans (congrArg DoubleNullJetData4.toStage4 hJ)
  have sΩ : ∀ (δJ : DoubleNullJetData4), (shiftPhiJet4 τ δJ).Ω₀ = fun w => δJ.Ω₀ (shiftPhi4 τ w) := fun _ => rfl
  have sg22 : ∀ (δJ : DoubleNullJetData4), (shiftPhiJet4 τ δJ).g22 = fun w => δJ.g22 (shiftPhi4 τ w) := fun _ => rfl
  have sg23 : ∀ (δJ : DoubleNullJetData4), (shiftPhiJet4 τ δJ).g23 = fun w => δJ.g23 (shiftPhi4 τ w) := fun _ => rfl
  have sg33 : ∀ (δJ : DoubleNullJetData4), (shiftPhiJet4 τ δJ).g33 = fun w => δJ.g33 (shiftPhi4 τ w) := fun _ => rfl
  have h1 : ∀ (μ_div : ℝ) (δJ₀ : DoubleNullJetData4),
      genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀) =
        shiftPhiJet4 τ (genLinStage1Step μ_div J_bg δJ₀) := by
    intro μ_div δJ₀
    obtain ⟨hric0, hlin0, _⟩ := hst J_bg.toStage0 hs0 δJ₀
    have hquo : ∀ p : Vec4,
        pderiv4 1 (fun w => 2 * (shiftPhiJet4 τ δJ₀).Ω₀ w / J_bg.Ω₀ w) p =
          pderiv4 1 (fun w => 2 * δJ₀.Ω₀ w / J_bg.Ω₀ w) (shiftPhi4 τ p) := by
      intro p
      have hfn : (fun w => 2 * (shiftPhiJet4 τ δJ₀).Ω₀ w / J_bg.Ω₀ w) =
          fun w => (fun u => 2 * δJ₀.Ω₀ u / J_bg.Ω₀ u) (shiftPhi4 τ w) := by
        ext w; dsimp only [shiftPhiJet4]; rw [fΩ w]
      rw [hfn, pderiv4_shiftPhi4 τ 1 (fun u => 2 * δJ₀.Ω₀ u / J_bg.Ω₀ u) p]
    refine doubleNullJetData4_ext rfl rfl rfl rfl ?_ ?_
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · ext z
      change (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀)).b12 z =
        (genLinStage1Step μ_div J_bg δJ₀).b12 (shiftPhi4 τ z)
      dsimp only [genLinStage1Step]
      rw [projH4_shiftPhi4, hquo (projH4 z),
          hlin0 (projH4 z) 1 2, hlin0 (projH4 z) 1 3,
          sΩ δJ₀, sg22 δJ₀, sg23 δJ₀, sg33 δJ₀,
          pderiv4_shiftPhi4 τ 1 δJ₀.g22 (projH4 z),
          pderiv4_shiftPhi4 τ 1 δJ₀.g23 (projH4 z),
          pderiv4_shiftPhi4 τ 1 δJ₀.g33 (projH4 z),
          hric0 (projH4 z) 1 2, hric0 (projH4 z) 1 3,
          fΩ (projH4 z), fg22 (projH4 z), fg23 (projH4 z), fg33 (projH4 z),
          fb12 (projH4 z), fb13 (projH4 z)]
    · ext z
      change (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀)).b13 z =
        (genLinStage1Step μ_div J_bg δJ₀).b13 (shiftPhi4 τ z)
      dsimp only [genLinStage1Step]
      rw [projH4_shiftPhi4, hquo (projH4 z),
          hlin0 (projH4 z) 1 2, hlin0 (projH4 z) 1 3,
          sΩ δJ₀, sg22 δJ₀, sg23 δJ₀, sg33 δJ₀,
          pderiv4_shiftPhi4 τ 1 δJ₀.g22 (projH4 z),
          pderiv4_shiftPhi4 τ 1 δJ₀.g23 (projH4 z),
          pderiv4_shiftPhi4 τ 1 δJ₀.g33 (projH4 z),
          hric0 (projH4 z) 1 2, hric0 (projH4 z) 1 3,
          fΩ (projH4 z), fg22 (projH4 z), fg23 (projH4 z), fg33 (projH4 z),
          fb12 (projH4 z), fb13 (projH4 z)]
  have h2rhs : ∀ (δJ₁ : DoubleNullJetData4) (z : Vec4) (i : Fin 3),
      genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z i =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) i := by
    intro δJ₁ z i
    obtain ⟨hric1, hlin1, _⟩ := hst J_bg.toStage1 hs1 δJ₁
    unfold genLinStage2RHS; dsimp only
    rw [projH4_shiftPhi4, fΩ (projH4 z),
        hlin1 (projH4 z) (tanPairA i) (tanPairB i),
        hric1 (projH4 z) (tanPairA i) (tanPairB i),
        sΩ δJ₁, sg22 δJ₁, sg23 δJ₁, sg33 δJ₁]
    congr 2
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [linStage2Mat4_shiftPhi4 τ fg22 fg23 fg33 δJ₁.g22 δJ₁.g23 δJ₁.g33 i j (projH4 z)]
    fin_cases j <;> simp [fk22 (projH4 z), fk23 (projH4 z), fk33 (projH4 z)]
  have h2 : ∀ (μ_k : ℝ) (δJ₁ : DoubleNullJetData4),
      genLinStage2Step μ_k J_bg (shiftPhiJet4 τ δJ₁) =
        shiftPhiJet4 τ (genLinStage2Step μ_k J_bg δJ₁) := by
    intro μ_k δJ₁
    refine doubleNullJetData4_ext rfl rfl rfl rfl rfl rfl ?_ ?_ ?_
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    · ext z
      change genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z 0 / μ_k =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) 0 / μ_k
      rw [h2rhs]
    · ext z
      change genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z 1 / μ_k =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) 1 / μ_k
      rw [h2rhs]
    · ext z
      change genLinStage2RHS J_bg (shiftPhiJet4 τ δJ₁) z 2 / μ_k =
        genLinStage2RHS J_bg δJ₁ (shiftPhi4 τ z) 2 / μ_k
      rw [h2rhs]
  have h3 : ∀ (μ_w : ℝ) (δJ₂ : DoubleNullJetData4),
      genLinStage3Step μ_w J_bg (shiftPhiJet4 τ δJ₂) =
        shiftPhiJet4 τ (genLinStage3Step μ_w J_bg δJ₂) := by
    intro μ_w δJ₂
    obtain ⟨_, hlin2, _⟩ := hst J_bg.toStage2 hs2 δJ₂
    refine doubleNullJetData4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
    ext z
    change (genLinStage3Step μ_w J_bg (shiftPhiJet4 τ δJ₂)).w1 z =
      (genLinStage3Step μ_w J_bg δJ₂).w1 (shiftPhi4 τ z)
    dsimp only [genLinStage3Step]
    rw [projH4_shiftPhi4, hlin2 (projH4 z) 0 1, sΩ δJ₂]
  have h4 : ∀ (δJ₃ : DoubleNullJetData4),
      genLinStage4Step J_bg (shiftPhiJet4 τ δJ₃) =
        shiftPhiJet4 τ (genLinStage4Step J_bg δJ₃) := by
    intro δJ₃
    obtain ⟨_, hlin3, _⟩ := hst J_bg.toStage3 hs3 δJ₃
    refine doubleNullJetData4_ext rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ?_ ?_
      rfl rfl rfl rfl rfl rfl rfl
    · ext z
      change (genLinStage4Step J_bg (shiftPhiJet4 τ δJ₃)).b22 z =
        (genLinStage4Step J_bg δJ₃).b22 (shiftPhi4 τ z)
      dsimp only [genLinStage4Step]
      rw [projH4_shiftPhi4, hlin3 (projH4 z) 0 2, hlin3 (projH4 z) 0 3,
          sg22 δJ₃, sg23 δJ₃, sg33 δJ₃,
          fΩ (projH4 z), fg22 (projH4 z), fg23 (projH4 z), fg33 (projH4 z),
          fb22 (projH4 z), fb23 (projH4 z)]
    · ext z
      change (genLinStage4Step J_bg (shiftPhiJet4 τ δJ₃)).b23 z =
        (genLinStage4Step J_bg δJ₃).b23 (shiftPhi4 τ z)
      dsimp only [genLinStage4Step]
      rw [projH4_shiftPhi4, hlin3 (projH4 z) 0 2, hlin3 (projH4 z) 0 3,
          sg22 δJ₃, sg23 δJ₃, sg33 δJ₃,
          fΩ (projH4 z), fg22 (projH4 z), fg23 (projH4 z), fg33 (projH4 z),
          fb22 (projH4 z), fb23 (projH4 z)]
  have h5rhs : ∀ (δJ₄ : DoubleNullJetData4) (z : Vec4) (i : Fin 3),
      genLinStage5SymRHS J_bg (shiftPhiJet4 τ δJ₄) z i =
        genLinStage5SymRHS J_bg δJ₄ (shiftPhi4 τ z) i := by
    intro δJ₄ z i
    obtain ⟨_, _, hplin4⟩ := hst J_bg.toStage4 hs4 δJ₄
    unfold genLinStage5SymRHS; dsimp only
    rw [projH4_shiftPhi4, fΩ (projH4 z),
        hplin4 (projH4 z) 0 (tanPairA i) (tanPairB i),
        sg22 δJ₄, sg23 δJ₄, sg33 δJ₄]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [linStage2Mat4_shiftPhi4 τ fg22 fg23 fg33 δJ₄.g22 δJ₄.g23 δJ₄.g33 i j (projH4 z)]
    fin_cases j <;> simp [fh22 (projH4 z), fh23 (projH4 z), fh33 (projH4 z)]
  exact ⟨h1, h2rhs, h2, h3, h4, h5rhs⟩

private abbrev JetFieldEqOn (U : Set Vec4) (J₁ J₂ : DoubleNullJetData4) : Prop :=
  ∀ w ∈ U, ∀ k : Fin 19, jetFieldAt k J₁ w = jetFieldAt k J₂ w

private lemma genLinStages_eqOn_of_eqOn {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {J_bg : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J_bg)
    (hΩ : ∀ w ∈ U, 0 < J_bg.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J_bg.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2) :
    (∀ (μ_div : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage1Step μ_div J_bg δJ_a) (genLinStage1Step μ_div J_bg δJ_b)) ∧
    (∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      ∀ w ∈ U, ∀ i : Fin 3, genLinStage2RHS J_bg δJ_a w i = genLinStage2RHS J_bg δJ_b w i) ∧
    (∀ (μ_k : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage2Step μ_k J_bg δJ_a) (genLinStage2Step μ_k J_bg δJ_b)) ∧
    (∀ (μ_w : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage3Step μ_w J_bg δJ_a) (genLinStage3Step μ_w J_bg δJ_b)) ∧
    (∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage4Step J_bg δJ_a) (genLinStage4Step J_bg δJ_b)) ∧
    (∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      ∀ w ∈ U, ∀ i : Fin 3, genLinStage5SymRHS J_bg δJ_a w i = genLinStage5SymRHS J_bg δJ_b w i) := by
  obtain ⟨hJ0, hJ1, hJ2, hJ3, hJ4⟩ := jetSmoothOnCyl_toStages hJ
  have hst : ∀ (J' : DoubleNullJetData4), JetSmoothOnCyl U J' →
      J'.Ω₀ = J_bg.Ω₀ → J'.g22 = J_bg.g22 → J'.g23 = J_bg.g23 → J'.g33 = J_bg.g33 →
      ∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
        (∀ w ∈ U, ∀ μ ν,
          linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ_a) (projH4 w) μ ν =
            linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ_b) (projH4 w) μ ν) ∧
        (∀ w ∈ U, ∀ α μ ν,
          pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ_a) u μ ν) (projH4 w) =
            pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' δJ_b) u μ ν) (projH4 w)) := by
    intro J' hJ' eΩ e22 e23 e33 δJ_a δJ_b heq
    obtain ⟨hsub_W, hW_open, hmaps_W, _, _, _⟩ := cylDom4_props hU hmaps hJ'
      (fun w hw => eΩ ▸ hΩ w hw) (fun w hw => e22 ▸ hg22 w hw)
      (fun w hw => by rw [e22, e23, e33]; exact hdet0 w hw)
    have hmet_eq : ∀ u ∈ cylDom4 U J', linJetMetric4 J' δJ_a u = linJetMetric4 J' δJ_b u := by
      intro u hu
      ext a d
      rw [linJetMetric4_basis_sum, linJetMetric4_basis_sum]
      exact Finset.sum_congr rfl fun k _ => by rw [heq (projH4 u) (hmaps (hsub_W hu)) k]
    obtain ⟨hlin, hplin⟩ := linRicci4_eqOn_of_eqOn hW_open (jetDoubleNullMetric4 J') hmet_eq
    exact ⟨fun w hw μ ν => hlin (projH4 w) (hmaps_W hw) μ ν,
      fun w hw α μ ν => hplin (projH4 w) (hmaps_W hw) α μ ν⟩
  have mk_eqOn : ∀ {Ja Jb : DoubleNullJetData4} {w : Vec4},
      Ja.Ω₀ w = Jb.Ω₀ w → Ja.g22 w = Jb.g22 w → Ja.g23 w = Jb.g23 w → Ja.g33 w = Jb.g33 w →
      Ja.b12 w = Jb.b12 w → Ja.b13 w = Jb.b13 w →
      Ja.k22 w = Jb.k22 w → Ja.k23 w = Jb.k23 w → Ja.k33 w = Jb.k33 w →
      Ja.w1 w = Jb.w1 w → Ja.b22 w = Jb.b22 w → Ja.b23 w = Jb.b23 w →
      Ja.h22 w = Jb.h22 w → Ja.h23 w = Jb.h23 w → Ja.h33 w = Jb.h33 w →
      Ja.w2 w = Jb.w2 w → Ja.b32 w = Jb.b32 w → Ja.b33 w = Jb.b33 w → Ja.tau3 w = Jb.tau3 w →
      ∀ k : Fin 19, jetFieldAt k Ja w = jetFieldAt k Jb w :=
    fun e0 e1 e2 e3 e4 e5 e6 e7 e8 e9 e10 e11 e12 e13 e14 e15 e16 e17 e18 k =>
      match k with
      | ⟨0, _⟩ => e0 | ⟨1, _⟩ => e1 | ⟨2, _⟩ => e2 | ⟨3, _⟩ => e3 | ⟨4, _⟩ => e4
      | ⟨5, _⟩ => e5 | ⟨6, _⟩ => e6 | ⟨7, _⟩ => e7 | ⟨8, _⟩ => e8 | ⟨9, _⟩ => e9
      | ⟨10, _⟩ => e10 | ⟨11, _⟩ => e11 | ⟨12, _⟩ => e12 | ⟨13, _⟩ => e13 | ⟨14, _⟩ => e14
      | ⟨15, _⟩ => e15 | ⟨16, _⟩ => e16 | ⟨17, _⟩ => e17 | ⟨18, _⟩ => e18
      | ⟨_ + 19, h⟩ => absurd h (by omega)
  have h1 : ∀ (μ_div : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage1Step μ_div J_bg δJ_a) (genLinStage1Step μ_div J_bg δJ_b) := by
    intro μ_div δJ_a δJ_b heq w hw
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨hlin0, _⟩ := hst J_bg.toStage0 hJ0 rfl rfl rfl rfl heq
    have ev_quo : (fun u => 2 * δJ_a.Ω₀ u / J_bg.Ω₀ u) =ᶠ[𝓝 (projH4 w)]
        (fun u => 2 * δJ_b.Ω₀ u / J_bg.Ω₀ u) := by
      filter_upwards [hU.mem_nhds hp] with u hu
      change 2 * jetFieldAt 0 δJ_a u / J_bg.Ω₀ u = 2 * jetFieldAt 0 δJ_b u / J_bg.Ω₀ u
      rw [heq u hu 0]
    have ev1 : δJ_a.g22 =ᶠ[𝓝 (projH4 w)] δJ_b.g22 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun u hu => heq u hu 1
    have ev2 : δJ_a.g23 =ᶠ[𝓝 (projH4 w)] δJ_b.g23 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun u hu => heq u hu 2
    have ev3 : δJ_a.g33 =ᶠ[𝓝 (projH4 w)] δJ_b.g33 :=
      Filter.eventuallyEq_of_mem (hU.mem_nhds hp) fun u hu => heq u hu 3
    have hb12_eq : (genLinStage1Step μ_div J_bg δJ_a).b12 w =
        (genLinStage1Step μ_div J_bg δJ_b).b12 w := by
      dsimp only [genLinStage1Step]
      rw [pderiv4_eq_of_eventuallyEq ev_quo 1,
          pderiv4_eq_of_eventuallyEq ev1 1,
          pderiv4_eq_of_eventuallyEq ev2 1,
          pderiv4_eq_of_eventuallyEq ev3 1,
          hlin0 w hw 1 2, hlin0 w hw 1 3,
          show δJ_a.Ω₀ (projH4 w) = δJ_b.Ω₀ (projH4 w) from heq _ hp 0,
          show δJ_a.g22 (projH4 w) = δJ_b.g22 (projH4 w) from heq _ hp 1,
          show δJ_a.g23 (projH4 w) = δJ_b.g23 (projH4 w) from heq _ hp 2,
          show δJ_a.g33 (projH4 w) = δJ_b.g33 (projH4 w) from heq _ hp 3]
    have hb13_eq : (genLinStage1Step μ_div J_bg δJ_a).b13 w =
        (genLinStage1Step μ_div J_bg δJ_b).b13 w := by
      dsimp only [genLinStage1Step]
      rw [pderiv4_eq_of_eventuallyEq ev_quo 1,
          pderiv4_eq_of_eventuallyEq ev1 1,
          pderiv4_eq_of_eventuallyEq ev2 1,
          pderiv4_eq_of_eventuallyEq ev3 1,
          hlin0 w hw 1 2, hlin0 w hw 1 3,
          show δJ_a.Ω₀ (projH4 w) = δJ_b.Ω₀ (projH4 w) from heq _ hp 0,
          show δJ_a.g22 (projH4 w) = δJ_b.g22 (projH4 w) from heq _ hp 1,
          show δJ_a.g23 (projH4 w) = δJ_b.g23 (projH4 w) from heq _ hp 2,
          show δJ_a.g33 (projH4 w) = δJ_b.g33 (projH4 w) from heq _ hp 3]
    exact mk_eqOn (heq w hw 0) (heq w hw 1) (heq w hw 2) (heq w hw 3)
      hb12_eq hb13_eq rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h2rhs : ∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      ∀ w ∈ U, ∀ i : Fin 3, genLinStage2RHS J_bg δJ_a w i = genLinStage2RHS J_bg δJ_b w i := by
    intro δJ_a δJ_b heq w hw i
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨hlin1, _⟩ := hst J_bg.toStage1 hJ1 rfl rfl rfl rfl heq
    have eq22 : Set.EqOn δJ_a.g22 δJ_b.g22 U := fun u hu => heq u hu 1
    have eq23 : Set.EqOn δJ_a.g23 δJ_b.g23 U := fun u hu => heq u hu 2
    have eq33 : Set.EqOn δJ_a.g33 δJ_b.g33 U := fun u hu => heq u hu 3
    unfold genLinStage2RHS; dsimp only
    rw [hlin1 w hw (tanPairA i) (tanPairB i),
        show δJ_a.Ω₀ (projH4 w) = δJ_b.Ω₀ (projH4 w) from heq _ hp 0]
    congr 2; refine Finset.sum_congr rfl fun j _ => ?_
    rw [linStage2Mat4_eqOn_of_eqOn hU hmaps J_bg.g22 J_bg.g23 J_bg.g33 eq22 eq23 eq33 i j hp]
  have h2 : ∀ (μ_k : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage2Step μ_k J_bg δJ_a) (genLinStage2Step μ_k J_bg δJ_b) := by
    intro μ_k δJ_a δJ_b heq w hw
    exact mk_eqOn (heq w hw 0) (heq w hw 1) (heq w hw 2) (heq w hw 3)
      (heq w hw 4) (heq w hw 5)
      (by dsimp [genLinStage2Step]; rw [h2rhs heq w hw 0])
      (by dsimp [genLinStage2Step]; rw [h2rhs heq w hw 1])
      (by dsimp [genLinStage2Step]; rw [h2rhs heq w hw 2])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h3 : ∀ (μ_w : ℝ) {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage3Step μ_w J_bg δJ_a) (genLinStage3Step μ_w J_bg δJ_b) := by
    intro μ_w δJ_a δJ_b heq w hw
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨hlin2, _⟩ := hst J_bg.toStage2 hJ2 rfl rfl rfl rfl heq
    exact mk_eqOn (heq w hw 0) (heq w hw 1) (heq w hw 2) (heq w hw 3)
      (heq w hw 4) (heq w hw 5) (heq w hw 6) (heq w hw 7) (heq w hw 8)
      (by dsimp [genLinStage3Step]; rw [hlin2 w hw 0 1, show δJ_a.Ω₀ (projH4 w) = δJ_b.Ω₀ (projH4 w) from heq _ hp 0])
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have h4 : ∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      JetFieldEqOn U (genLinStage4Step J_bg δJ_a) (genLinStage4Step J_bg δJ_b) := by
    intro δJ_a δJ_b heq w hw
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨hlin3, _⟩ := hst J_bg.toStage3 hJ3 rfl rfl rfl rfl heq
    exact mk_eqOn (heq w hw 0) (heq w hw 1) (heq w hw 2) (heq w hw 3)
      (heq w hw 4) (heq w hw 5) (heq w hw 6) (heq w hw 7) (heq w hw 8) (heq w hw 9)
      (by dsimp [genLinStage4Step]; rw [hlin3 w hw 0 2, hlin3 w hw 0 3,
            show δJ_a.g22 (projH4 w) = δJ_b.g22 (projH4 w) from heq _ hp 1,
            show δJ_a.g23 (projH4 w) = δJ_b.g23 (projH4 w) from heq _ hp 2,
            show δJ_a.g33 (projH4 w) = δJ_b.g33 (projH4 w) from heq _ hp 3])
      (by dsimp [genLinStage4Step]; rw [hlin3 w hw 0 2, hlin3 w hw 0 3,
            show δJ_a.g22 (projH4 w) = δJ_b.g22 (projH4 w) from heq _ hp 1,
            show δJ_a.g23 (projH4 w) = δJ_b.g23 (projH4 w) from heq _ hp 2,
            show δJ_a.g33 (projH4 w) = δJ_b.g33 (projH4 w) from heq _ hp 3])
      rfl rfl rfl rfl rfl rfl rfl
  have h5rhs : ∀ {δJ_a δJ_b : DoubleNullJetData4}, JetFieldEqOn U δJ_a δJ_b →
      ∀ w ∈ U, ∀ i : Fin 3, genLinStage5SymRHS J_bg δJ_a w i = genLinStage5SymRHS J_bg δJ_b w i := by
    intro δJ_a δJ_b heq w hw i
    have hp : projH4 w ∈ U := hmaps hw
    obtain ⟨_, hplin4⟩ := hst J_bg.toStage4 hJ4 rfl rfl rfl rfl heq
    have eq22 : Set.EqOn δJ_a.g22 δJ_b.g22 U := fun u hu => heq u hu 1
    have eq23 : Set.EqOn δJ_a.g23 δJ_b.g23 U := fun u hu => heq u hu 2
    have eq33 : Set.EqOn δJ_a.g33 δJ_b.g33 U := fun u hu => heq u hu 3
    unfold genLinStage5SymRHS; dsimp only
    rw [hplin4 w hw 0 (tanPairA i) (tanPairB i)]
    congr 1; refine Finset.sum_congr rfl fun j _ => ?_
    rw [linStage2Mat4_eqOn_of_eqOn hU hmaps J_bg.g22 J_bg.g23 J_bg.g33 eq22 eq23 eq33 i j hp]
  exact ⟨h1, h2rhs, h2, h3, h4, h5rhs⟩

private lemma avgPhi_comp_projH4 (η : ℝ → ℝ) (F : ℝ → Vec4 → ℝ) (w : Vec4) :
    avgPhi η F (projH4 w) = avgPhi η (fun τ u => F τ (projH4 u)) w := rfl

private lemma avgPhi_bg_mul {η : ℝ → ℝ} (c : Vec4 → ℝ) (F : ℝ → Vec4 → ℝ) (w : Vec4) :
    c w * avgPhi η F w = avgPhi η (fun τ u => c u * F τ u) w :=
  (avgPhi_const_mul (c w) F w).symm

private lemma avgPhi_mul_bg {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (c : Vec4 → ℝ) (w : Vec4) :
    avgPhi η F w * c w = avgPhi η (fun τ u => F τ u * c u) w :=
  (avgPhi_mul_const F (c w) w).symm

private lemma avgPhi_div_bg {η : ℝ → ℝ} (F : ℝ → Vec4 → ℝ) (c : Vec4 → ℝ) (w : Vec4) :
    avgPhi η F w / c w = avgPhi η (fun τ u => F τ u / c u) w :=
  (avgPhi_div_const F (c w) w).symm

private lemma mk_jetParamSmoothOnCyl {U : Set Vec4} (δJ : ℝ → DoubleNullJetData4)
    (c0 : ParamSmoothOnCyl U fun τ => (δJ τ).Ω₀)
    (c1 : ParamSmoothOnCyl U fun τ => (δJ τ).g22)
    (c2 : ParamSmoothOnCyl U fun τ => (δJ τ).g23)
    (c3 : ParamSmoothOnCyl U fun τ => (δJ τ).g33)
    (c4 : ParamSmoothOnCyl U fun τ => (δJ τ).b12)
    (c5 : ParamSmoothOnCyl U fun τ => (δJ τ).b13)
    (c6 : ParamSmoothOnCyl U fun τ => (δJ τ).k22)
    (c7 : ParamSmoothOnCyl U fun τ => (δJ τ).k23)
    (c8 : ParamSmoothOnCyl U fun τ => (δJ τ).k33)
    (c9 : ParamSmoothOnCyl U fun τ => (δJ τ).w1)
    (c10 : ParamSmoothOnCyl U fun τ => (δJ τ).b22)
    (c11 : ParamSmoothOnCyl U fun τ => (δJ τ).b23)
    (c12 : ParamSmoothOnCyl U fun τ => (δJ τ).h22)
    (c13 : ParamSmoothOnCyl U fun τ => (δJ τ).h23)
    (c14 : ParamSmoothOnCyl U fun τ => (δJ τ).h33)
    (c15 : ParamSmoothOnCyl U fun τ => (δJ τ).w2)
    (c16 : ParamSmoothOnCyl U fun τ => (δJ τ).b32)
    (c17 : ParamSmoothOnCyl U fun τ => (δJ τ).b33)
    (c18 : ParamSmoothOnCyl U fun τ => (δJ τ).tau3) :
    JetParamSmoothOnCyl U δJ := fun k =>
  match k with
  | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3 | ⟨4, _⟩ => c4
  | ⟨5, _⟩ => c5 | ⟨6, _⟩ => c6 | ⟨7, _⟩ => c7 | ⟨8, _⟩ => c8 | ⟨9, _⟩ => c9
  | ⟨10, _⟩ => c10 | ⟨11, _⟩ => c11 | ⟨12, _⟩ => c12 | ⟨13, _⟩ => c13 | ⟨14, _⟩ => c14
  | ⟨15, _⟩ => c15 | ⟨16, _⟩ => c16 | ⟨17, _⟩ => c17 | ⟨18, _⟩ => c18
  | ⟨_ + 19, h⟩ => absurd h (by omega)

private lemma mk_jetFieldEqOn {U : Set Vec4} {Ja Jb : DoubleNullJetData4}
    (h : ∀ w ∈ U,
      Ja.Ω₀ w = Jb.Ω₀ w ∧ Ja.g22 w = Jb.g22 w ∧ Ja.g23 w = Jb.g23 w ∧ Ja.g33 w = Jb.g33 w ∧
      Ja.b12 w = Jb.b12 w ∧ Ja.b13 w = Jb.b13 w ∧
      Ja.k22 w = Jb.k22 w ∧ Ja.k23 w = Jb.k23 w ∧ Ja.k33 w = Jb.k33 w ∧
      Ja.w1 w = Jb.w1 w ∧ Ja.b22 w = Jb.b22 w ∧ Ja.b23 w = Jb.b23 w ∧
      Ja.h22 w = Jb.h22 w ∧ Ja.h23 w = Jb.h23 w ∧ Ja.h33 w = Jb.h33 w ∧
      Ja.w2 w = Jb.w2 w ∧ Ja.b32 w = Jb.b32 w ∧ Ja.b33 w = Jb.b33 w ∧ Ja.tau3 w = Jb.tau3 w) :
    JetFieldEqOn U Ja Jb := fun w hw k => by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12, e13, e14, e15, e16, e17, e18⟩ := h w hw
  exact match k with
  | ⟨0, _⟩ => e0 | ⟨1, _⟩ => e1 | ⟨2, _⟩ => e2 | ⟨3, _⟩ => e3 | ⟨4, _⟩ => e4
  | ⟨5, _⟩ => e5 | ⟨6, _⟩ => e6 | ⟨7, _⟩ => e7 | ⟨8, _⟩ => e8 | ⟨9, _⟩ => e9
  | ⟨10, _⟩ => e10 | ⟨11, _⟩ => e11 | ⟨12, _⟩ => e12 | ⟨13, _⟩ => e13 | ⟨14, _⟩ => e14
  | ⟨15, _⟩ => e15 | ⟨16, _⟩ => e16 | ⟨17, _⟩ => e17 | ⟨18, _⟩ => e18
  | ⟨_ + 19, hh⟩ => absurd hh (by omega)

private lemma genLinStages_avgPhi_eqOn {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {η : ℝ → ℝ} (hη : Continuous η)
    {J_bg : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J_bg)
    (hΩ : ∀ w ∈ U, 0 < J_bg.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J_bg.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2) :
    (∀ (μ_div : ℝ) {δJ₀ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₀ →
      JetParamSmoothOnCyl U (fun τ => genLinStage1Step μ_div J_bg (δJ₀ τ)) ∧
      JetFieldEqOn U (genLinStage1Step μ_div J_bg (avgPhiJet4 η δJ₀))
        (avgPhiJet4 η fun τ => genLinStage1Step μ_div J_bg (δJ₀ τ))) ∧
    (∀ {δJ₁ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₁ →
      (∀ i : Fin 3, ParamSmoothOnCyl U fun τ w => genLinStage2RHS J_bg (δJ₁ τ) w i) ∧
      (∀ w ∈ U, ∀ i : Fin 3,
        genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w i =
          avgPhi η (fun τ u => genLinStage2RHS J_bg (δJ₁ τ) u i) w)) ∧
    (∀ (μ_k : ℝ) {δJ₁ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₁ →
      JetParamSmoothOnCyl U (fun τ => genLinStage2Step μ_k J_bg (δJ₁ τ)) ∧
      JetFieldEqOn U (genLinStage2Step μ_k J_bg (avgPhiJet4 η δJ₁))
        (avgPhiJet4 η fun τ => genLinStage2Step μ_k J_bg (δJ₁ τ))) ∧
    (∀ (μ_w : ℝ) {δJ₂ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₂ →
      JetParamSmoothOnCyl U (fun τ => genLinStage3Step μ_w J_bg (δJ₂ τ)) ∧
      JetFieldEqOn U (genLinStage3Step μ_w J_bg (avgPhiJet4 η δJ₂))
        (avgPhiJet4 η fun τ => genLinStage3Step μ_w J_bg (δJ₂ τ))) ∧
    (∀ {δJ₃ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₃ →
      JetParamSmoothOnCyl U (fun τ => genLinStage4Step J_bg (δJ₃ τ)) ∧
      JetFieldEqOn U (genLinStage4Step J_bg (avgPhiJet4 η δJ₃))
        (avgPhiJet4 η fun τ => genLinStage4Step J_bg (δJ₃ τ))) ∧
    (∀ {δJ₄ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₄ →
      (∀ i : Fin 3, ParamSmoothOnCyl U fun τ w => genLinStage5SymRHS J_bg (δJ₄ τ) w i) ∧
      (∀ w ∈ U, ∀ i : Fin 3,
        genLinStage5SymRHS J_bg (avgPhiJet4 η δJ₄) w i =
          avgPhi η (fun τ u => genLinStage5SymRHS J_bg (δJ₄ τ) u i) w)) := by
  obtain ⟨hJ0, hJ1, hJ2, hJ3, hJ4⟩ := jetSmoothOnCyl_toStages hJ
  have b0 : ContDiffOn ℝ smoothOrder J_bg.Ω₀ U := hJ 0
  have b1 : ContDiffOn ℝ smoothOrder J_bg.g22 U := hJ 1
  have b2 : ContDiffOn ℝ smoothOrder J_bg.g23 U := hJ 2
  have b3 : ContDiffOn ℝ smoothOrder J_bg.g33 U := hJ 3
  have b4 : ContDiffOn ℝ smoothOrder J_bg.b12 U := hJ 4
  have b5 : ContDiffOn ℝ smoothOrder J_bg.b13 U := hJ 5
  have b6 : ContDiffOn ℝ smoothOrder J_bg.k22 U := hJ 6
  have b7 : ContDiffOn ℝ smoothOrder J_bg.k23 U := hJ 7
  have b8 : ContDiffOn ℝ smoothOrder J_bg.k33 U := hJ 8
  have b10 : ContDiffOn ℝ smoothOrder J_bg.b22 U := hJ 10
  have b11 : ContDiffOn ℝ smoothOrder J_bg.b23 U := hJ 11
  have b12 : ContDiffOn ℝ smoothOrder J_bg.h22 U := hJ 12
  have b13 : ContDiffOn ℝ smoothOrder J_bg.h23 U := hJ 13
  have b14 : ContDiffOn ℝ smoothOrder J_bg.h33 U := hJ 14
  have hp_bg : ∀ {f : Vec4 → ℝ}, ContDiffOn ℝ smoothOrder f U →
      ContDiffOn ℝ smoothOrder (fun w => f (projH4 w)) U :=
    fun hf => hf.comp contDiff_projH4.contDiffOn hmaps
  have hΔ_cd : ContDiffOn ℝ smoothOrder
      (fun w => J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2) U :=
    ((hp_bg b1).mul (hp_bg b3)).sub ((hp_bg b2).pow 2)
  have hΔ_ne : ∀ w ∈ U, J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2 ≠ 0 :=
    fun w hw => ne_of_gt (hdet0 _ (hmaps hw))
  have h2Δ_cd : ContDiffOn ℝ smoothOrder
      (fun w => 2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2)) U :=
    contDiffOn_const.mul hΔ_cd
  have h2Δ_ne : ∀ w ∈ U,
      2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2) ≠ 0 :=
    fun w hw => mul_ne_zero two_ne_zero (hΔ_ne w hw)
  have hst : ∀ (J' : DoubleNullJetData4), JetSmoothOnCyl U J' →
      J'.Ω₀ = J_bg.Ω₀ → J'.g22 = J_bg.g22 → J'.g23 = J_bg.g23 → J'.g33 = J_bg.g33 →
      (∀ μ ν : Fin 4,
        ContDiffOn ℝ smoothOrder (fun w => ricci4 (jetDoubleNullMetric4 J') (projH4 w) μ ν) U) ∧
      ∀ {δJ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ →
        (∀ μ ν : Fin 4,
          ParamSmoothOnCyl U (fun τ w =>
            linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (δJ τ)) (projH4 w) μ ν)) ∧
        (∀ α μ ν : Fin 4,
          ParamSmoothOnCyl U (fun τ w =>
            pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (δJ τ)) u μ ν) (projH4 w))) ∧
        (∀ w ∈ U, ∀ μ ν : Fin 4,
          linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (avgPhiJet4 η δJ)) (projH4 w) μ ν =
            avgPhi η (fun τ u =>
              linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (δJ τ)) (projH4 u) μ ν) w) ∧
        (∀ w ∈ U, ∀ α μ ν : Fin 4,
          pderiv4 α (fun u => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (avgPhiJet4 η δJ)) u μ ν) (projH4 w) =
            avgPhi η (fun τ u =>
              pderiv4 α (fun y => linRicci4 (jetDoubleNullMetric4 J') (linJetMetric4 J' (δJ τ)) y μ ν) (projH4 u)) w) := by
    intro J' hJ' eΩ e22 e23 e33
    obtain ⟨hsub_W, hW_open, hmaps_W, hM_cd, hdet_ne, hRic_cd⟩ := cylDom4_props hU hmaps hJ'
      (fun w hw => eΩ ▸ hΩ w hw) (fun w hw => e22 ▸ hg22 w hw)
      (fun w hw => by rw [e22, e23, e33]; exact hdet0 w hw)
    refine ⟨hRic_cd, fun {δJ} hδJ => ?_⟩
    have hmaps_WW : MapsTo projH4 (cylDom4 U J') (cylDom4 U J') :=
      fun _ hw => hmaps_W (hsub_W hw)
    have hJ'_W : JetSmoothOnCyl (cylDom4 U J') J' := fun k => (hJ' k).mono hsub_W
    have hδJ_W : JetParamSmoothOnCyl (cylDom4 U J') δJ := fun k => (hδJ k).mono hsub_W
    obtain ⟨hmet_sm, hmet_eq⟩ := linJetMetric4_avgPhi_eqOn hmaps_WW hη hJ'_W hδJ_W
    obtain ⟨hR_sm, hpR_sm, hR_eq, hpR_eq⟩ := linRicci4_avgPhi_eqOn hW_open hη hM_cd hdet_ne hmet_sm
    obtain ⟨hcongr_R, hcongr_pR⟩ := linRicci4_eqOn_of_eqOn hW_open (jetDoubleNullMetric4 J')
      (g₁ := linJetMetric4 J' (avgPhiJet4 η δJ))
      (g₂ := fun w a d => avgPhi η (fun τ u => linJetMetric4 J' (δJ τ) u a d) w)
      (fun w hw => by ext a d; exact hmet_eq w hw a d)
    exact ⟨fun μ ν => ParamSmoothOnCyl.comp_projH4 hmaps_W (hR_sm μ ν),
      fun α μ ν => ParamSmoothOnCyl.comp_projH4 hmaps_W (hpR_sm α μ ν),
      fun w hw μ ν =>
        (hcongr_R (projH4 w) (hmaps_W hw) μ ν).trans (hR_eq (projH4 w) (hmaps_W hw) μ ν),
      fun w hw α μ ν =>
        (hcongr_pR (projH4 w) (hmaps_W hw) α μ ν).trans (hpR_eq (projH4 w) (hmaps_W hw) α μ ν)⟩
  have hzero_sm : ParamSmoothOnCyl U (fun _ _ => (0 : ℝ)) := ParamSmoothOnCyl.const_val U 0
  have hz_avg : ∀ w : Vec4, (0 : ℝ) = avgPhi η (fun _ _ => (0 : ℝ)) w :=
    fun w => (avgPhi_zero η w).symm
  -- Stage 1:
  have h1 : ∀ (μ_div : ℝ) {δJ₀ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₀ →
      JetParamSmoothOnCyl U (fun τ => genLinStage1Step μ_div J_bg (δJ₀ τ)) ∧
      JetFieldEqOn U (genLinStage1Step μ_div J_bg (avgPhiJet4 η δJ₀))
        (avgPhiJet4 η fun τ => genLinStage1Step μ_div J_bg (δJ₀ τ)) := by
    intro μ_div δJ₀ hδ0
    have d0 : ParamSmoothOnCyl U (fun τ => (δJ₀ τ).Ω₀) := hδ0 0
    have d1 : ParamSmoothOnCyl U (fun τ => (δJ₀ τ).g22) := hδ0 1
    have d2 : ParamSmoothOnCyl U (fun τ => (δJ₀ τ).g23) := hδ0 2
    have d3 : ParamSmoothOnCyl U (fun τ => (δJ₀ τ).g33) := hδ0 3
    obtain ⟨hRic0_cd, hst0⟩ := hst J_bg.toStage0 hJ0 rfl rfl rfl rfl
    obtain ⟨hlin0_sm, _, hlin0_eq, _⟩ := hst0 hδ0
    have hquo_sm : ParamSmoothOnCyl U (fun τ w => 2 * (δJ₀ τ).Ω₀ w / J_bg.Ω₀ w) :=
      ((ParamSmoothOnCyl.const_val U 2).mul d0).div_bg b0 fun w hw => (hΩ w hw).ne'
    have hdquo_sm : ParamSmoothOnCyl U
        (fun τ w => pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 hquo_sm)
    have hdg22_sm : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (δJ₀ τ).g22 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 d1)
    have hdg23_sm : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (δJ₀ τ).g23 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 d2)
    have hdg33_sm : ParamSmoothOnCyl U (fun τ w => pderiv4 1 (δJ₀ τ).g33 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps (paramSmooth_pderiv4 hU 1 d3)
    have htr_num_sm : ParamSmoothOnCyl U (fun τ w =>
        J_bg.g33 (projH4 w) * pderiv4 1 (δJ₀ τ).g22 (projH4 w) +
          J_bg.g22 (projH4 w) * pderiv4 1 (δJ₀ τ).g33 (projH4 w) -
          2 * J_bg.g23 (projH4 w) * pderiv4 1 (δJ₀ τ).g23 (projH4 w)) :=
      (((paramSmooth_const_tau (hp_bg b3)).mul hdg22_sm).add
        ((paramSmooth_const_tau (hp_bg b1)).mul hdg33_sm)).sub
        (((ParamSmoothOnCyl.const_val U 2).mul (paramSmooth_const_tau (hp_bg b2))).mul hdg23_sm)
    have htr_sm : ParamSmoothOnCyl U (fun τ w =>
        (J_bg.g33 (projH4 w) * pderiv4 1 (δJ₀ τ).g22 (projH4 w) +
          J_bg.g22 (projH4 w) * pderiv4 1 (δJ₀ τ).g33 (projH4 w) -
          2 * J_bg.g23 (projH4 w) * pderiv4 1 (δJ₀ τ).g23 (projH4 w)) /
        (2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2))) :=
      htr_num_sm.div_bg h2Δ_cd h2Δ_ne
    have hdrift_sm := hdquo_sm.sub htr_sm
    have hP2bg_cd : ContDiffOn ℝ smoothOrder
        (fun w => -(J_bg.g22 (projH4 w) * J_bg.b12 (projH4 w) +
          J_bg.g23 (projH4 w) * J_bg.b13 (projH4 w))) U :=
      (((hp_bg b1).mul (hp_bg b4)).add ((hp_bg b2).mul (hp_bg b5))).neg
    have hP3bg_cd : ContDiffOn ℝ smoothOrder
        (fun w => -(J_bg.g23 (projH4 w) * J_bg.b12 (projH4 w) +
          J_bg.g33 (projH4 w) * J_bg.b13 (projH4 w))) U :=
      (((hp_bg b2).mul (hp_bg b4)).add ((hp_bg b3).mul (hp_bg b5))).neg
    have hpΩ : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).Ω₀ (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d0
    have hp22 : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g22 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d1
    have hp23 : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g23 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d2
    have hp33 : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g33 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d3
    have h4Ω2_cd : ContDiffOn ℝ smoothOrder (fun w => 4 * (J_bg.Ω₀ (projH4 w)) ^ 2) U :=
      contDiffOn_const.mul ((hp_bg b0).pow 2)
    have h8ΩR12_cd : ContDiffOn ℝ smoothOrder
        (fun w => 8 * J_bg.Ω₀ (projH4 w) * ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) U :=
      (contDiffOn_const.mul (hp_bg b0)).mul (hRic0_cd 1 2)
    have h8ΩR13_cd : ContDiffOn ℝ smoothOrder
        (fun w => 8 * J_bg.Ω₀ (projH4 w) * ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) U :=
      (contDiffOn_const.mul (hp_bg b0)).mul (hRic0_cd 1 3)
    have sP2a := hdrift_sm.mul (paramSmooth_const_tau hP2bg_cd)
    have sP2b := (paramSmooth_const_tau h4Ω2_cd).mul (hlin0_sm 1 2)
    have sP2c : ParamSmoothOnCyl U (fun τ w =>
        8 * J_bg.Ω₀ (projH4 w) * (δJ₀ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) := by
      have hfn : (fun τ w => 8 * J_bg.Ω₀ (projH4 w) * (δJ₀ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) =
          fun τ w => (8 * J_bg.Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) * (δJ₀ τ).Ω₀ (projH4 w) := by
        ext τ w; ring
      rw [hfn]; exact (paramSmooth_const_tau h8ΩR12_cd).mul hpΩ
    have sP2 := ((sP2a.sub sP2b).sub sP2c).div_const μ_div
    have sP3a := hdrift_sm.mul (paramSmooth_const_tau hP3bg_cd)
    have sP3b := (paramSmooth_const_tau h4Ω2_cd).mul (hlin0_sm 1 3)
    have sP3c : ParamSmoothOnCyl U (fun τ w =>
        8 * J_bg.Ω₀ (projH4 w) * (δJ₀ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) := by
      have hfn : (fun τ w => 8 * J_bg.Ω₀ (projH4 w) * (δJ₀ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) =
          fun τ w => (8 * J_bg.Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) * (δJ₀ τ).Ω₀ (projH4 w) := by
        ext τ w; ring
      rw [hfn]; exact (paramSmooth_const_tau h8ΩR13_cd).mul hpΩ
    have sP3 := ((sP3a.sub sP3b).sub sP3c).div_const μ_div
    have sq2_b : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g22 (projH4 w) * J_bg.b12 (projH4 w)) :=
      hp22.mul (paramSmooth_const_tau (hp_bg b4))
    have sq2_c : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g23 (projH4 w) * J_bg.b13 (projH4 w)) :=
      hp23.mul (paramSmooth_const_tau (hp_bg b5))
    have sq2 := (sP2.add sq2_b).add sq2_c
    have sq3_b : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g23 (projH4 w) * J_bg.b12 (projH4 w)) :=
      hp23.mul (paramSmooth_const_tau (hp_bg b4))
    have sq3_c : ParamSmoothOnCyl U (fun τ w => (δJ₀ τ).g33 (projH4 w) * J_bg.b13 (projH4 w)) :=
      hp33.mul (paramSmooth_const_tau (hp_bg b5))
    have sq3 := (sP3.add sq3_b).add sq3_c
    have sb12 := ((((paramSmooth_const_tau (hp_bg b3)).mul sq2).sub
      ((paramSmooth_const_tau (hp_bg b2)).mul sq3)).neg).div_bg hΔ_cd hΔ_ne
    have sb13 := (((((paramSmooth_const_tau (hp_bg b2).neg)).mul sq2).add
      ((paramSmooth_const_tau (hp_bg b1)).mul sq3)).neg).div_bg hΔ_cd hΔ_ne
    refine ⟨mk_jetParamSmoothOnCyl _ d0 d1 d2 d3 sb12 sb13
      hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm
      hzero_sm hzero_sm hzero_sm hzero_sm,
      mk_jetFieldEqOn fun w hw => ?_⟩
    have hp : projH4 w ∈ U := hmaps hw
    have hdquo_eq : pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) =
        avgPhi η (fun τ u => pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 u)) w := by
      have hfn : (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) =
          avgPhi η (fun τ y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) := by
        ext u; change 2 * avgPhi η (fun τ => (δJ₀ τ).Ω₀) u / J_bg.Ω₀ u = _
        rw [← avgPhi_const_mul 2, avgPhi_div_bg]
      rw [hfn, pderiv4_avgPhi_eqOn hU hη hquo_sm 1 hp]; rfl
    have hdrift_eq :
        pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) -
          (J_bg.g33 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g22 (projH4 w) +
            J_bg.g22 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g33 (projH4 w) -
            2 * J_bg.g23 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g23 (projH4 w)) /
          (2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2)) =
        avgPhi η (fun τ u =>
          pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 u) -
            (J_bg.g33 (projH4 u) * pderiv4 1 (δJ₀ τ).g22 (projH4 u) +
              J_bg.g22 (projH4 u) * pderiv4 1 (δJ₀ τ).g33 (projH4 u) -
              2 * J_bg.g23 (projH4 u) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) /
            (2 * (J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2))) w := by
      change pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) -
        (J_bg.g33 (projH4 w) * pderiv4 1 (avgPhi η fun τ => (δJ₀ τ).g22) (projH4 w) +
          J_bg.g22 (projH4 w) * pderiv4 1 (avgPhi η fun τ => (δJ₀ τ).g33) (projH4 w) -
          2 * J_bg.g23 (projH4 w) * pderiv4 1 (avgPhi η fun τ => (δJ₀ τ).g23) (projH4 w)) / _ = _
      rw [hdquo_eq,
          pderiv4_avgPhi_eqOn hU hη d1 1 hp,
          pderiv4_avgPhi_eqOn hU hη d3 1 hp,
          pderiv4_avgPhi_eqOn hU hη d2 1 hp,
          avgPhi_comp_projH4, avgPhi_comp_projH4, avgPhi_comp_projH4,
          avgPhi_bg_mul (fun u => J_bg.g33 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g22 (projH4 u)),
          avgPhi_bg_mul (fun u => 2 * J_bg.g23 (projH4 u))]
      have heq_mul : avgPhi η (fun τ u => (2 * J_bg.g23 (projH4 u)) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) w =
          avgPhi η (fun τ u => 2 * J_bg.g23 (projH4 u) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) w := rfl
      rw [heq_mul,
          ← avgPhi_add hη ((paramSmooth_const_tau (hp_bg b3)).mul hdg22_sm)
            ((paramSmooth_const_tau (hp_bg b1)).mul hdg33_sm) hw,
          ← avgPhi_sub hη (((paramSmooth_const_tau (hp_bg b3)).mul hdg22_sm).add
            ((paramSmooth_const_tau (hp_bg b1)).mul hdg33_sm))
            (((ParamSmoothOnCyl.const_val U 2).mul (paramSmooth_const_tau (hp_bg b2))).mul hdg23_sm) hw,
          avgPhi_div_bg _ (fun u => 2 * (J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)),
          ← avgPhi_sub hη hdquo_sm htr_sm hw]
    have h8_12 :
        8 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₀).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2 =
        avgPhi η (fun τ u =>
          8 * J_bg.Ω₀ (projH4 u) * (δJ₀ τ).Ω₀ (projH4 u) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 2) w := by
      change 8 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ => (δJ₀ τ).Ω₀) (projH4 w) * _ = _
      rw [avgPhi_comp_projH4]
      have hmul : 8 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ u => (δJ₀ τ).Ω₀ (projH4 u)) w *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2 =
          (8 * J_bg.Ω₀ (projH4 w) * ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) *
            avgPhi η (fun τ u => (δJ₀ τ).Ω₀ (projH4 u)) w := by ring
      rw [hmul, avgPhi_bg_mul (fun u => 8 * J_bg.Ω₀ (projH4 u) *
        ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 2)]
      congr 1; ext τ u; ring
    have h8_13 :
        8 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₀).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3 =
        avgPhi η (fun τ u =>
          8 * J_bg.Ω₀ (projH4 u) * (δJ₀ τ).Ω₀ (projH4 u) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 3) w := by
      change 8 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ => (δJ₀ τ).Ω₀) (projH4 w) * _ = _
      rw [avgPhi_comp_projH4]
      have hmul : 8 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ u => (δJ₀ τ).Ω₀ (projH4 u)) w *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3 =
          (8 * J_bg.Ω₀ (projH4 w) * ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) *
            avgPhi η (fun τ u => (δJ₀ τ).Ω₀ (projH4 u)) w := by ring
      rw [hmul, avgPhi_bg_mul (fun u => 8 * J_bg.Ω₀ (projH4 u) *
        ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 3)]
      congr 1; ext τ u; ring
    have hq2_eq :
        ((pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) -
          (J_bg.g33 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g22 (projH4 w) +
            J_bg.g22 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g33 (projH4 w) -
            2 * J_bg.g23 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g23 (projH4 w)) /
          (2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2))) *
          (-(J_bg.g22 (projH4 w) * J_bg.b12 (projH4 w) + J_bg.g23 (projH4 w) * J_bg.b13 (projH4 w))) -
          4 * (J_bg.Ω₀ (projH4 w)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 J_bg.toStage0) (linJetMetric4 J_bg.toStage0 (avgPhiJet4 η δJ₀)) (projH4 w) 1 2 -
          8 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₀).Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 2) / μ_div +
        (avgPhiJet4 η δJ₀).g22 (projH4 w) * J_bg.b12 (projH4 w) +
        (avgPhiJet4 η δJ₀).g23 (projH4 w) * J_bg.b13 (projH4 w) =
        avgPhi η (fun τ u =>
          ((pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 u) -
            (J_bg.g33 (projH4 u) * pderiv4 1 (δJ₀ τ).g22 (projH4 u) +
              J_bg.g22 (projH4 u) * pderiv4 1 (δJ₀ τ).g33 (projH4 u) -
              2 * J_bg.g23 (projH4 u) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) /
            (2 * (J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2))) *
            (-(J_bg.g22 (projH4 u) * J_bg.b12 (projH4 u) + J_bg.g23 (projH4 u) * J_bg.b13 (projH4 u))) -
            4 * (J_bg.Ω₀ (projH4 u)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 J_bg.toStage0) (linJetMetric4 J_bg.toStage0 (δJ₀ τ)) (projH4 u) 1 2 -
            8 * J_bg.Ω₀ (projH4 u) * (δJ₀ τ).Ω₀ (projH4 u) *
              ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 2) / μ_div +
          (δJ₀ τ).g22 (projH4 u) * J_bg.b12 (projH4 u) +
          (δJ₀ τ).g23 (projH4 u) * J_bg.b13 (projH4 u)) w := by
      have eg22 : (avgPhiJet4 η δJ₀).g22 (projH4 w) = avgPhi η (fun τ u => (δJ₀ τ).g22 (projH4 u)) w := rfl
      have eg23 : (avgPhiJet4 η δJ₀).g23 (projH4 w) = avgPhi η (fun τ u => (δJ₀ τ).g23 (projH4 u)) w := rfl
      rw [hdrift_eq, hlin0_eq w hw 1 2, h8_12, eg22, eg23,
          avgPhi_mul_bg _ (fun u => -(J_bg.g22 (projH4 u) * J_bg.b12 (projH4 u) + J_bg.g23 (projH4 u) * J_bg.b13 (projH4 u))),
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          ← avgPhi_sub hη sP2a sP2b hw,
          ← avgPhi_sub hη (sP2a.sub sP2b) sP2c hw,
          ← avgPhi_div_const _ μ_div w,
          avgPhi_mul_bg _ (fun u => J_bg.b12 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b13 (projH4 u)),
          ← avgPhi_add hη sP2 sq2_b hw,
          ← avgPhi_add hη (sP2.add sq2_b) sq2_c hw]
    have hq3_eq :
        ((pderiv4 1 (fun u => 2 * (avgPhiJet4 η δJ₀).Ω₀ u / J_bg.Ω₀ u) (projH4 w) -
          (J_bg.g33 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g22 (projH4 w) +
            J_bg.g22 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g33 (projH4 w) -
            2 * J_bg.g23 (projH4 w) * pderiv4 1 (avgPhiJet4 η δJ₀).g23 (projH4 w)) /
          (2 * (J_bg.g22 (projH4 w) * J_bg.g33 (projH4 w) - (J_bg.g23 (projH4 w)) ^ 2))) *
          (-(J_bg.g23 (projH4 w) * J_bg.b12 (projH4 w) + J_bg.g33 (projH4 w) * J_bg.b13 (projH4 w))) -
          4 * (J_bg.Ω₀ (projH4 w)) ^ 2 *
            linRicci4 (jetDoubleNullMetric4 J_bg.toStage0) (linJetMetric4 J_bg.toStage0 (avgPhiJet4 η δJ₀)) (projH4 w) 1 3 -
          8 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₀).Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 w) 1 3) / μ_div +
        (avgPhiJet4 η δJ₀).g23 (projH4 w) * J_bg.b12 (projH4 w) +
        (avgPhiJet4 η δJ₀).g33 (projH4 w) * J_bg.b13 (projH4 w) =
        avgPhi η (fun τ u =>
          ((pderiv4 1 (fun y => 2 * (δJ₀ τ).Ω₀ y / J_bg.Ω₀ y) (projH4 u) -
            (J_bg.g33 (projH4 u) * pderiv4 1 (δJ₀ τ).g22 (projH4 u) +
              J_bg.g22 (projH4 u) * pderiv4 1 (δJ₀ τ).g33 (projH4 u) -
              2 * J_bg.g23 (projH4 u) * pderiv4 1 (δJ₀ τ).g23 (projH4 u)) /
            (2 * (J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2))) *
            (-(J_bg.g23 (projH4 u) * J_bg.b12 (projH4 u) + J_bg.g33 (projH4 u) * J_bg.b13 (projH4 u))) -
            4 * (J_bg.Ω₀ (projH4 u)) ^ 2 *
              linRicci4 (jetDoubleNullMetric4 J_bg.toStage0) (linJetMetric4 J_bg.toStage0 (δJ₀ τ)) (projH4 u) 1 3 -
            8 * J_bg.Ω₀ (projH4 u) * (δJ₀ τ).Ω₀ (projH4 u) *
              ricci4 (jetDoubleNullMetric4 J_bg.toStage0) (projH4 u) 1 3) / μ_div +
          (δJ₀ τ).g23 (projH4 u) * J_bg.b12 (projH4 u) +
          (δJ₀ τ).g33 (projH4 u) * J_bg.b13 (projH4 u)) w := by
      have eg23 : (avgPhiJet4 η δJ₀).g23 (projH4 w) = avgPhi η (fun τ u => (δJ₀ τ).g23 (projH4 u)) w := rfl
      have eg33 : (avgPhiJet4 η δJ₀).g33 (projH4 w) = avgPhi η (fun τ u => (δJ₀ τ).g33 (projH4 u)) w := rfl
      rw [hdrift_eq, hlin0_eq w hw 1 3, h8_13, eg23, eg33,
          avgPhi_mul_bg _ (fun u => -(J_bg.g23 (projH4 u) * J_bg.b12 (projH4 u) + J_bg.g33 (projH4 u) * J_bg.b13 (projH4 u))),
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          ← avgPhi_sub hη sP3a sP3b hw,
          ← avgPhi_sub hη (sP3a.sub sP3b) sP3c hw,
          ← avgPhi_div_const _ μ_div w,
          avgPhi_mul_bg _ (fun u => J_bg.b12 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b13 (projH4 u)),
          ← avgPhi_add hη sP3 sq3_b hw,
          ← avgPhi_add hη (sP3.add sq3_b) sq3_c hw]
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_,
      hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w,
      hz_avg w, hz_avg w, hz_avg w, hz_avg w⟩
    · change (genLinStage1Step μ_div J_bg (avgPhiJet4 η δJ₀)).b12 w =
        avgPhi η (fun τ => (genLinStage1Step μ_div J_bg (δJ₀ τ)).b12) w
      dsimp only [genLinStage1Step]
      rw [hq2_eq, hq3_eq,
          avgPhi_bg_mul (fun u => J_bg.g33 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g23 (projH4 u)),
          ← avgPhi_sub hη ((paramSmooth_const_tau (hp_bg b3)).mul sq2)
            ((paramSmooth_const_tau (hp_bg b2)).mul sq3) hw,
          ← avgPhi_neg,
          avgPhi_div_bg _ (fun u => J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)]
    · change (genLinStage1Step μ_div J_bg (avgPhiJet4 η δJ₀)).b13 w =
        avgPhi η (fun τ => (genLinStage1Step μ_div J_bg (δJ₀ τ)).b13) w
      dsimp only [genLinStage1Step]
      rw [hq2_eq, hq3_eq,
          avgPhi_bg_mul (fun u => -J_bg.g23 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g22 (projH4 u)),
          ← avgPhi_add hη ((paramSmooth_const_tau (hp_bg b2).neg).mul sq2)
            ((paramSmooth_const_tau (hp_bg b1)).mul sq3) hw,
          ← avgPhi_neg,
          avgPhi_div_bg _ (fun u => J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)]
  -- Stage 2 RHS:
  have h2rhs : ∀ {δJ₁ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₁ →
      (∀ i : Fin 3, ParamSmoothOnCyl U fun τ w => genLinStage2RHS J_bg (δJ₁ τ) w i) ∧
      (∀ w ∈ U, ∀ i : Fin 3,
        genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w i =
          avgPhi η (fun τ u => genLinStage2RHS J_bg (δJ₁ τ) u i) w) := by
    intro δJ₁ hδ1
    have d0 : ParamSmoothOnCyl U (fun τ => (δJ₁ τ).Ω₀) := hδ1 0
    have d1 : ParamSmoothOnCyl U (fun τ => (δJ₁ τ).g22) := hδ1 1
    have d2 : ParamSmoothOnCyl U (fun τ => (δJ₁ τ).g23) := hδ1 2
    have d3 : ParamSmoothOnCyl U (fun τ => (δJ₁ τ).g33) := hδ1 3
    obtain ⟨hRic1_cd, hst1⟩ := hst J_bg.toStage1 hJ1 rfl rfl rfl rfl
    obtain ⟨hlin1_sm, _, hlin1_eq, _⟩ := hst1 hδ1
    have hΔ_direct : ∀ w ∈ U, J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2 ≠ 0 :=
      fun w hw => ne_of_gt (hdet0 w hw)
    have hmat := fun i j : Fin 3 =>
      linStage2Mat4_avgPhi_eqOn hU hmaps hη b1 b2 b3 hΔ_direct d1 d2 d3 i j
    have hk_cd : ∀ j : Fin 3,
        ContDiffOn ℝ smoothOrder (fun w => ![J_bg.k22 (projH4 w), J_bg.k23 (projH4 w), J_bg.k33 (projH4 w)] j) U := by
      intro j; fin_cases j
      · exact hp_bg b6
      · exact hp_bg b7
      · exact hp_bg b8
    have hterm_sm : ∀ i j : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₁ τ).g22 (δJ₁ τ).g23 (δJ₁ τ).g33 i j (projH4 w) *
          ![J_bg.k22 (projH4 w), J_bg.k23 (projH4 w), J_bg.k33 (projH4 w)] j) :=
      fun i j => (ParamSmoothOnCyl.comp_projH4 hmaps (hmat i j).1).mul (paramSmooth_const_tau (hk_cd j))
    have hsum_sm : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        ∑ j : Fin 3,
          linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₁ τ).g22 (δJ₁ τ).g23 (δJ₁ τ).g33 i j (projH4 w) *
            ![J_bg.k22 (projH4 w), J_bg.k23 (projH4 w), J_bg.k33 (projH4 w)] j) :=
      fun i => ContDiffOn.sum fun j _ => hterm_sm i j
    have h2Ω2_cd : ContDiffOn ℝ smoothOrder (fun w => 2 * (J_bg.Ω₀ (projH4 w)) ^ 2) U :=
      contDiffOn_const.mul ((hp_bg b0).pow 2)
    have hs2b : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        2 * (J_bg.Ω₀ (projH4 w)) ^ 2 *
          linRicci4 (jetDoubleNullMetric4 J_bg.toStage1) (linJetMetric4 J_bg.toStage1 (δJ₁ τ))
            (projH4 w) (tanPairA i) (tanPairB i)) :=
      fun i => (paramSmooth_const_tau h2Ω2_cd).mul (hlin1_sm (tanPairA i) (tanPairB i))
    have hs2c : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        4 * J_bg.Ω₀ (projH4 w) * (δJ₁ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i)) := by
      intro i
      have hfn : (fun τ w => 4 * J_bg.Ω₀ (projH4 w) * (δJ₁ τ).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i)) =
          fun τ w => (4 * J_bg.Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i)) *
            (δJ₁ τ).Ω₀ (projH4 w) := by ext τ w; ring
      rw [hfn]
      exact (paramSmooth_const_tau
        ((contDiffOn_const.mul (hp_bg b0)).mul (hRic1_cd (tanPairA i) (tanPairB i)))).mul
        (ParamSmoothOnCyl.comp_projH4 hmaps d0)
    refine ⟨fun i => ((hsum_sm i).sub (hs2b i)).sub (hs2c i), fun w hw i => ?_⟩
    have hp : projH4 w ∈ U := hmaps hw
    have hsum_eq :
        (∑ j : Fin 3,
          linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (avgPhiJet4 η δJ₁).g22 (avgPhiJet4 η δJ₁).g23
            (avgPhiJet4 η δJ₁).g33 i j (projH4 w) *
            ![J_bg.k22 (projH4 w), J_bg.k23 (projH4 w), J_bg.k33 (projH4 w)] j) =
        avgPhi η (fun τ u =>
          ∑ j : Fin 3,
            linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₁ τ).g22 (δJ₁ τ).g23 (δJ₁ τ).g33 i j (projH4 u) *
              ![J_bg.k22 (projH4 u), J_bg.k23 (projH4 u), J_bg.k33 (projH4 u)] j) w := by
      rw [avgPhi_finset_sum Finset.univ hη (fun j _ => hterm_sm i j) hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      change linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33
          (avgPhi η fun τ => (δJ₁ τ).g22) (avgPhi η fun τ => (δJ₁ τ).g23) (avgPhi η fun τ => (δJ₁ τ).g33)
          i j (projH4 w) * _ = _
      rw [(hmat i j).2 (projH4 w) hp, avgPhi_comp_projH4,
          avgPhi_mul_bg _ (fun u => ![J_bg.k22 (projH4 u), J_bg.k23 (projH4 u), J_bg.k33 (projH4 u)] j)]
    have h4_eq :
        4 * J_bg.Ω₀ (projH4 w) * (avgPhiJet4 η δJ₁).Ω₀ (projH4 w) *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i) =
        avgPhi η (fun τ u =>
          4 * J_bg.Ω₀ (projH4 u) * (δJ₁ τ).Ω₀ (projH4 u) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 u) (tanPairA i) (tanPairB i)) w := by
      change 4 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ => (δJ₁ τ).Ω₀) (projH4 w) * _ = _
      rw [avgPhi_comp_projH4]
      have hmul : 4 * J_bg.Ω₀ (projH4 w) * avgPhi η (fun τ u => (δJ₁ τ).Ω₀ (projH4 u)) w *
          ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i) =
          (4 * J_bg.Ω₀ (projH4 w) *
            ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 w) (tanPairA i) (tanPairB i)) *
            avgPhi η (fun τ u => (δJ₁ τ).Ω₀ (projH4 u)) w := by ring
      rw [hmul, avgPhi_bg_mul (fun u => 4 * J_bg.Ω₀ (projH4 u) *
        ricci4 (jetDoubleNullMetric4 J_bg.toStage1) (projH4 u) (tanPairA i) (tanPairB i))]
      congr 1; ext τ u; ring
    unfold genLinStage2RHS; dsimp only
    rw [hsum_eq, hlin1_eq w hw (tanPairA i) (tanPairB i), h4_eq,
        avgPhi_bg_mul (fun u => 2 * (J_bg.Ω₀ (projH4 u)) ^ 2),
        ← avgPhi_sub hη (hsum_sm i) (hs2b i) hw,
        ← avgPhi_sub hη ((hsum_sm i).sub (hs2b i)) (hs2c i) hw]
  -- Stage 2 Step:
  have h2 : ∀ (μ_k : ℝ) {δJ₁ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₁ →
      JetParamSmoothOnCyl U (fun τ => genLinStage2Step μ_k J_bg (δJ₁ τ)) ∧
      JetFieldEqOn U (genLinStage2Step μ_k J_bg (avgPhiJet4 η δJ₁))
        (avgPhiJet4 η fun τ => genLinStage2Step μ_k J_bg (δJ₁ τ)) := by
    intro μ_k δJ₁ hδ1
    obtain ⟨hr_sm, hr_eq⟩ := h2rhs hδ1
    refine ⟨mk_jetParamSmoothOnCyl _ (hδ1 0) (hδ1 1) (hδ1 2) (hδ1 3) (hδ1 4) (hδ1 5)
      ((hr_sm 0).div_const μ_k) ((hr_sm 1).div_const μ_k) ((hr_sm 2).div_const μ_k)
      hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm,
      mk_jetFieldEqOn fun w hw => ⟨rfl, rfl, rfl, rfl, rfl, rfl,
        by change genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w 0 / μ_k =
             avgPhi η (fun τ z => genLinStage2RHS J_bg (δJ₁ τ) z 0 / μ_k) w
           rw [hr_eq w hw 0, avgPhi_div_const],
        by change genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w 1 / μ_k =
             avgPhi η (fun τ z => genLinStage2RHS J_bg (δJ₁ τ) z 1 / μ_k) w
           rw [hr_eq w hw 1, avgPhi_div_const],
        by change genLinStage2RHS J_bg (avgPhiJet4 η δJ₁) w 2 / μ_k =
             avgPhi η (fun τ z => genLinStage2RHS J_bg (δJ₁ τ) z 2 / μ_k) w
           rw [hr_eq w hw 2, avgPhi_div_const],
        hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w,
        hz_avg w, hz_avg w, hz_avg w, hz_avg w⟩⟩
  -- Stage 3 Step:
  have h3 : ∀ (μ_w : ℝ) {δJ₂ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₂ →
      JetParamSmoothOnCyl U (fun τ => genLinStage3Step μ_w J_bg (δJ₂ τ)) ∧
      JetFieldEqOn U (genLinStage3Step μ_w J_bg (avgPhiJet4 η δJ₂))
        (avgPhiJet4 η fun τ => genLinStage3Step μ_w J_bg (δJ₂ τ)) := by
    intro μ_w δJ₂ hδ2
    have d0 : ParamSmoothOnCyl U (fun τ => (δJ₂ τ).Ω₀) := hδ2 0
    obtain ⟨_, hst2⟩ := hst J_bg.toStage2 hJ2 rfl rfl rfl rfl
    obtain ⟨hlin2_sm, _, hlin2_eq, _⟩ := hst2 hδ2
    have hw1_sm : ParamSmoothOnCyl U (fun τ z =>
        ((1 / 2 : ℝ) *
          linRicci4 (jetDoubleNullMetric4 J_bg.toStage2) (linJetMetric4 J_bg.toStage2 (δJ₂ τ)) (projH4 z) 0 1 -
          0 * (δJ₂ τ).Ω₀ (projH4 z)) / μ_w) :=
      ((((ParamSmoothOnCyl.const_val U (1 / 2)).mul (hlin2_sm 0 1)).sub
        ((ParamSmoothOnCyl.const_val U 0).mul (ParamSmoothOnCyl.comp_projH4 hmaps d0)))).div_const μ_w
    refine ⟨mk_jetParamSmoothOnCyl _ (hδ2 0) (hδ2 1) (hδ2 2) (hδ2 3) (hδ2 4) (hδ2 5)
      (hδ2 6) (hδ2 7) (hδ2 8) hw1_sm
      hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm,
      mk_jetFieldEqOn fun w hw => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_,
        hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w⟩⟩
    change (genLinStage3Step μ_w J_bg (avgPhiJet4 η δJ₂)).w1 w =
      avgPhi η (fun τ => (genLinStage3Step μ_w J_bg (δJ₂ τ)).w1) w
    dsimp only [genLinStage3Step]
    simp only [zero_mul, sub_zero]
    rw [hlin2_eq w hw 0 1, ← avgPhi_const_mul (1 / 2 : ℝ), ← avgPhi_div_const _ μ_w]
  -- Stage 4 Step:
  have h4 : ∀ {δJ₃ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₃ →
      JetParamSmoothOnCyl U (fun τ => genLinStage4Step J_bg (δJ₃ τ)) ∧
      JetFieldEqOn U (genLinStage4Step J_bg (avgPhiJet4 η δJ₃))
        (avgPhiJet4 η fun τ => genLinStage4Step J_bg (δJ₃ τ)) := by
    intro δJ₃ hδ3
    have d1 : ParamSmoothOnCyl U (fun τ => (δJ₃ τ).g22) := hδ3 1
    have d2 : ParamSmoothOnCyl U (fun τ => (δJ₃ τ).g23) := hδ3 2
    have d3 : ParamSmoothOnCyl U (fun τ => (δJ₃ τ).g33) := hδ3 3
    obtain ⟨_, hst3⟩ := hst J_bg.toStage3 hJ3 rfl rfl rfl rfl
    obtain ⟨hlin3_sm, _, hlin3_eq, _⟩ := hst3 hδ3
    have h4Ω2_cd : ContDiffOn ℝ smoothOrder (fun w => 4 * (J_bg.Ω₀ (projH4 w)) ^ 2) U :=
      contDiffOn_const.mul ((hp_bg b0).pow 2)
    have hp22 : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g22 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d1
    have hp23 : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g23 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d2
    have hp33 : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g33 (projH4 w)) :=
      ParamSmoothOnCyl.comp_projH4 hmaps d3
    have sq2a := (paramSmooth_const_tau h4Ω2_cd).mul (hlin3_sm 0 2)
    have sq2b : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g22 (projH4 w) * J_bg.b22 (projH4 w)) :=
      hp22.mul (paramSmooth_const_tau (hp_bg b10))
    have sq2c : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g23 (projH4 w) * J_bg.b23 (projH4 w)) :=
      hp23.mul (paramSmooth_const_tau (hp_bg b11))
    have sq2 := (sq2a.add sq2b).add sq2c
    have sq3a := (paramSmooth_const_tau h4Ω2_cd).mul (hlin3_sm 0 3)
    have sq3b : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g23 (projH4 w) * J_bg.b22 (projH4 w)) :=
      hp23.mul (paramSmooth_const_tau (hp_bg b10))
    have sq3c : ParamSmoothOnCyl U (fun τ w => (δJ₃ τ).g33 (projH4 w) * J_bg.b23 (projH4 w)) :=
      hp33.mul (paramSmooth_const_tau (hp_bg b11))
    have sq3 := (sq3a.add sq3b).add sq3c
    have sb22 := ((((paramSmooth_const_tau (hp_bg b3)).mul sq2).sub
      ((paramSmooth_const_tau (hp_bg b2)).mul sq3)).neg).div_bg hΔ_cd hΔ_ne
    have sb23 := (((((paramSmooth_const_tau (hp_bg b2).neg)).mul sq2).add
      ((paramSmooth_const_tau (hp_bg b1)).mul sq3)).neg).div_bg hΔ_cd hΔ_ne
    refine ⟨mk_jetParamSmoothOnCyl _ (hδ3 0) d1 d2 d3 (hδ3 4) (hδ3 5)
      (hδ3 6) (hδ3 7) (hδ3 8) (hδ3 9) sb22 sb23
      hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm hzero_sm,
      mk_jetFieldEqOn fun w hw => ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_,
        hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w, hz_avg w⟩⟩
    · have eg22 : (avgPhiJet4 η δJ₃).g22 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g22 (projH4 u)) w := rfl
      have eg23 : (avgPhiJet4 η δJ₃).g23 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g23 (projH4 u)) w := rfl
      have eg33 : (avgPhiJet4 η δJ₃).g33 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g33 (projH4 u)) w := rfl
      change (genLinStage4Step J_bg (avgPhiJet4 η δJ₃)).b22 w =
        avgPhi η (fun τ => (genLinStage4Step J_bg (δJ₃ τ)).b22) w
      dsimp only [genLinStage4Step]
      rw [hlin3_eq w hw 0 2, hlin3_eq w hw 0 3, eg22, eg23, eg33,
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          avgPhi_mul_bg _ (fun u => J_bg.b22 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b23 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b22 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b23 (projH4 u)),
          ← avgPhi_add hη sq2a sq2b hw, ← avgPhi_add hη (sq2a.add sq2b) sq2c hw,
          ← avgPhi_add hη sq3a sq3b hw, ← avgPhi_add hη (sq3a.add sq3b) sq3c hw,
          avgPhi_bg_mul (fun u => J_bg.g33 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g23 (projH4 u)),
          ← avgPhi_sub hη ((paramSmooth_const_tau (hp_bg b3)).mul sq2)
            ((paramSmooth_const_tau (hp_bg b2)).mul sq3) hw,
          ← avgPhi_neg,
          avgPhi_div_bg _ (fun u => J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)]
    · have eg22 : (avgPhiJet4 η δJ₃).g22 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g22 (projH4 u)) w := rfl
      have eg23 : (avgPhiJet4 η δJ₃).g23 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g23 (projH4 u)) w := rfl
      have eg33 : (avgPhiJet4 η δJ₃).g33 (projH4 w) = avgPhi η (fun τ u => (δJ₃ τ).g33 (projH4 u)) w := rfl
      change (genLinStage4Step J_bg (avgPhiJet4 η δJ₃)).b23 w =
        avgPhi η (fun τ => (genLinStage4Step J_bg (δJ₃ τ)).b23) w
      dsimp only [genLinStage4Step]
      rw [hlin3_eq w hw 0 2, hlin3_eq w hw 0 3, eg22, eg23, eg33,
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          avgPhi_bg_mul (fun u => 4 * (J_bg.Ω₀ (projH4 u)) ^ 2),
          avgPhi_mul_bg _ (fun u => J_bg.b22 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b23 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b22 (projH4 u)),
          avgPhi_mul_bg _ (fun u => J_bg.b23 (projH4 u)),
          ← avgPhi_add hη sq2a sq2b hw, ← avgPhi_add hη (sq2a.add sq2b) sq2c hw,
          ← avgPhi_add hη sq3a sq3b hw, ← avgPhi_add hη (sq3a.add sq3b) sq3c hw,
          avgPhi_bg_mul (fun u => -J_bg.g23 (projH4 u)),
          avgPhi_bg_mul (fun u => J_bg.g22 (projH4 u)),
          ← avgPhi_add hη ((paramSmooth_const_tau (hp_bg b2).neg).mul sq2)
            ((paramSmooth_const_tau (hp_bg b1)).mul sq3) hw,
          ← avgPhi_neg,
          avgPhi_div_bg _ (fun u => J_bg.g22 (projH4 u) * J_bg.g33 (projH4 u) - (J_bg.g23 (projH4 u)) ^ 2)]
  -- Stage 5 RHS:
  have h5rhs : ∀ {δJ₄ : ℝ → DoubleNullJetData4}, JetParamSmoothOnCyl U δJ₄ →
      (∀ i : Fin 3, ParamSmoothOnCyl U fun τ w => genLinStage5SymRHS J_bg (δJ₄ τ) w i) ∧
      (∀ w ∈ U, ∀ i : Fin 3,
        genLinStage5SymRHS J_bg (avgPhiJet4 η δJ₄) w i =
          avgPhi η (fun τ u => genLinStage5SymRHS J_bg (δJ₄ τ) u i) w) := by
    intro δJ₄ hδ4
    have d1 : ParamSmoothOnCyl U (fun τ => (δJ₄ τ).g22) := hδ4 1
    have d2 : ParamSmoothOnCyl U (fun τ => (δJ₄ τ).g23) := hδ4 2
    have d3 : ParamSmoothOnCyl U (fun τ => (δJ₄ τ).g33) := hδ4 3
    obtain ⟨_, hst4⟩ := hst J_bg.toStage4 hJ4 rfl rfl rfl rfl
    obtain ⟨_, hplin4_sm, _, hplin4_eq⟩ := hst4 hδ4
    have hΔ_direct : ∀ w ∈ U, J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2 ≠ 0 :=
      fun w hw => ne_of_gt (hdet0 w hw)
    have hmat := fun i j : Fin 3 =>
      linStage2Mat4_avgPhi_eqOn hU hmaps hη b1 b2 b3 hΔ_direct d1 d2 d3 i j
    have hh_cd : ∀ j : Fin 3,
        ContDiffOn ℝ smoothOrder (fun w => ![J_bg.h22 (projH4 w), J_bg.h23 (projH4 w), J_bg.h33 (projH4 w)] j) U := by
      intro j; fin_cases j
      · exact hp_bg b12
      · exact hp_bg b13
      · exact hp_bg b14
    have hterm_sm : ∀ i j : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₄ τ).g22 (δJ₄ τ).g23 (δJ₄ τ).g33 i j (projH4 w) *
          ![J_bg.h22 (projH4 w), J_bg.h23 (projH4 w), J_bg.h33 (projH4 w)] j) :=
      fun i j => (ParamSmoothOnCyl.comp_projH4 hmaps (hmat i j).1).mul (paramSmooth_const_tau (hh_cd j))
    have hsum_sm : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        ∑ j : Fin 3,
          linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₄ τ).g22 (δJ₄ τ).g23 (δJ₄ τ).g33 i j (projH4 w) *
            ![J_bg.h22 (projH4 w), J_bg.h23 (projH4 w), J_bg.h33 (projH4 w)] j) :=
      fun i => ContDiffOn.sum fun j _ => hterm_sm i j
    have h2Ω2_cd : ContDiffOn ℝ smoothOrder (fun w => 2 * (J_bg.Ω₀ (projH4 w)) ^ 2) U :=
      contDiffOn_const.mul ((hp_bg b0).pow 2)
    have hs5b : ∀ i : Fin 3, ParamSmoothOnCyl U (fun τ w =>
        2 * (J_bg.Ω₀ (projH4 w)) ^ 2 *
          pderiv4 0
            (fun u => linRicci4 (jetDoubleNullMetric4 J_bg.toStage4) (linJetMetric4 J_bg.toStage4 (δJ₄ τ))
              u (tanPairA i) (tanPairB i)) (projH4 w)) :=
      fun i => (paramSmooth_const_tau h2Ω2_cd).mul (hplin4_sm 0 (tanPairA i) (tanPairB i))
    refine ⟨fun i => (hsum_sm i).sub (hs5b i), fun w hw i => ?_⟩
    have hp : projH4 w ∈ U := hmaps hw
    have hsum_eq :
        (∑ j : Fin 3,
          linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (avgPhiJet4 η δJ₄).g22 (avgPhiJet4 η δJ₄).g23
            (avgPhiJet4 η δJ₄).g33 i j (projH4 w) *
            ![J_bg.h22 (projH4 w), J_bg.h23 (projH4 w), J_bg.h33 (projH4 w)] j) =
        avgPhi η (fun τ u =>
          ∑ j : Fin 3,
            linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33 (δJ₄ τ).g22 (δJ₄ τ).g23 (δJ₄ τ).g33 i j (projH4 u) *
              ![J_bg.h22 (projH4 u), J_bg.h23 (projH4 u), J_bg.h33 (projH4 u)] j) w := by
      rw [avgPhi_finset_sum Finset.univ hη (fun j _ => hterm_sm i j) hw]
      refine Finset.sum_congr rfl fun j _ => ?_
      change linStage2Mat4 J_bg.g22 J_bg.g23 J_bg.g33
          (avgPhi η fun τ => (δJ₄ τ).g22) (avgPhi η fun τ => (δJ₄ τ).g23) (avgPhi η fun τ => (δJ₄ τ).g33)
          i j (projH4 w) * _ = _
      rw [(hmat i j).2 (projH4 w) hp, avgPhi_comp_projH4,
          avgPhi_mul_bg _ (fun u => ![J_bg.h22 (projH4 u), J_bg.h23 (projH4 u), J_bg.h33 (projH4 u)] j)]
    unfold genLinStage5SymRHS; dsimp only
    rw [hsum_eq, hplin4_eq w hw 0 (tanPairA i) (tanPairB i),
        avgPhi_bg_mul (fun u => 2 * (J_bg.Ω₀ (projH4 u)) ^ 2),
        ← avgPhi_sub hη (hsum_sm i) (hs5b i) hw]
  exact ⟨h1, h2rhs, h2, h3, h4, h5rhs⟩

private lemma JetFieldEqOn.trans {U : Set Vec4} {J₁ J₂ J₃ : DoubleNullJetData4}
    (h12 : JetFieldEqOn U J₁ J₂) (h23 : JetFieldEqOn U J₂ J₃) :
    JetFieldEqOn U J₁ J₃ :=
  fun w hw k => (h12 w hw k).trans (h23 w hw k)

private lemma genLinStage5_avgPhi_shiftPhi4 {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {η : ℝ → ℝ} (hη : Continuous η)
    {J_bg : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J_bg)
    (hJ_shift : ∀ τ : ℝ, shiftPhiJet4 τ J_bg = J_bg)
    (hΩ : ∀ w ∈ U, 0 < J_bg.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J_bg.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2)
    (μ_div μ_k μ_w : ℝ) {δJ₀ δJ_avg : DoubleNullJetData4}
    (hδ0 : JetParamSmoothOnCyl U fun τ => shiftPhiJet4 τ δJ₀)
    (havg_eq : JetFieldEqOn U δJ_avg (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJ₀)) :
    (∀ i : Fin 3,
      ParamSmoothOnCyl U fun τ u =>
        genLinStage5SymRHS J_bg
          (genLinStage4Step J_bg
            (genLinStage3Step μ_w J_bg
              (genLinStage2Step μ_k J_bg
                (genLinStage1Step μ_div J_bg δJ₀)))) (shiftPhi4 τ u) i) ∧
    (∀ w ∈ U, ∀ i : Fin 3,
      genLinStage5SymRHS J_bg
        (genLinStage4Step J_bg
          (genLinStage3Step μ_w J_bg
            (genLinStage2Step μ_k J_bg
              (genLinStage1Step μ_div J_bg δJ_avg)))) w i =
        avgPhi η (fun τ u =>
          genLinStage5SymRHS J_bg
            (genLinStage4Step J_bg
              (genLinStage3Step μ_w J_bg
                (genLinStage2Step μ_k J_bg
                  (genLinStage1Step μ_div J_bg δJ₀)))) (shiftPhi4 τ u) i) w) := by
  obtain ⟨ec1, _, ec2, ec3, ec4, ec5⟩ := genLinStages_eqOn_of_eqOn hU hmaps hJ hΩ hg22 hdet0
  obtain ⟨av1, _, av2, av3, av4, av5⟩ := genLinStages_avgPhi_eqOn hU hmaps hη hJ hΩ hg22 hdet0
  obtain ⟨sm1, eq1⟩ := av1 μ_div hδ0
  have e1 := (ec1 μ_div havg_eq).trans eq1
  obtain ⟨sm2, eq2⟩ := av2 μ_k sm1
  have e2 := (ec2 μ_k e1).trans eq2
  obtain ⟨sm3, eq3⟩ := av3 μ_w sm2
  have e3 := (ec3 μ_w e2).trans eq3
  obtain ⟨sm4, eq4⟩ := av4 sm3
  have e4 := (ec4 e3).trans eq4
  obtain ⟨sm5, eq5⟩ := av5 sm4
  have hshift_eval : ∀ (τ : ℝ) (u : Vec4) (i : Fin 3),
      genLinStage5SymRHS J_bg
        (genLinStage4Step J_bg
          (genLinStage3Step μ_w J_bg
            (genLinStage2Step μ_k J_bg
              (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀))))) u i =
      genLinStage5SymRHS J_bg
        (genLinStage4Step J_bg
          (genLinStage3Step μ_w J_bg
            (genLinStage2Step μ_k J_bg
              (genLinStage1Step μ_div J_bg δJ₀)))) (shiftPhi4 τ u) i := by
    intro τ u i
    obtain ⟨s1, _, s2, s3, s4, s5⟩ := genLinStages_shiftPhi4 τ (hJ_shift τ)
    rw [s1 μ_div δJ₀, s2 μ_k _, s3 μ_w _, s4 _, s5 _ u i]
  have hfn : ∀ i : Fin 3,
      (fun τ u =>
        genLinStage5SymRHS J_bg
          (genLinStage4Step J_bg
            (genLinStage3Step μ_w J_bg
              (genLinStage2Step μ_k J_bg
                (genLinStage1Step μ_div J_bg δJ₀)))) (shiftPhi4 τ u) i) =
      (fun τ u =>
        genLinStage5SymRHS J_bg
          (genLinStage4Step J_bg
            (genLinStage3Step μ_w J_bg
              (genLinStage2Step μ_k J_bg
                (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀))))) u i) := by
    intro i; ext τ u; exact (hshift_eval τ u i).symm
  refine ⟨fun i => by rw [hfn i]; exact sm5 i, fun w hw i => ?_⟩
  rw [ec5 e4 w hw i, eq5 w hw i, hfn i]

private lemma genLinStage2_avgPhi_shiftPhi4 {U : Set Vec4} (hU : IsOpen U) (hmaps : MapsTo projH4 U U)
    {η : ℝ → ℝ} (hη : Continuous η)
    {J_bg : DoubleNullJetData4} (hJ : JetSmoothOnCyl U J_bg)
    (hJ_shift : ∀ τ : ℝ, shiftPhiJet4 τ J_bg = J_bg)
    (hΩ : ∀ w ∈ U, 0 < J_bg.Ω₀ w)
    (hg22 : ∀ w ∈ U, 0 < J_bg.g22 w)
    (hdet0 : ∀ w ∈ U, 0 < J_bg.g22 w * J_bg.g33 w - (J_bg.g23 w) ^ 2)
    (μ_div : ℝ) {δJ₀ δJ_avg : DoubleNullJetData4}
    (hδ0 : JetParamSmoothOnCyl U fun τ => shiftPhiJet4 τ δJ₀)
    (havg_eq : JetFieldEqOn U δJ_avg (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJ₀)) :
    (∀ i : Fin 3,
      ParamSmoothOnCyl U fun τ u =>
        genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ₀) (shiftPhi4 τ u) i) ∧
    (∀ w ∈ U, ∀ i : Fin 3,
      genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ_avg) w i =
        avgPhi η (fun τ u =>
          genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ₀) (shiftPhi4 τ u) i) w) := by
  obtain ⟨ec1, ec2, _, _, _, _⟩ := genLinStages_eqOn_of_eqOn hU hmaps hJ hΩ hg22 hdet0
  obtain ⟨av1, av2, _, _, _, _⟩ := genLinStages_avgPhi_eqOn hU hmaps hη hJ hΩ hg22 hdet0
  obtain ⟨sm1, eq1⟩ := av1 μ_div hδ0
  have e1 := (ec1 μ_div havg_eq).trans eq1
  obtain ⟨sm2, eq2⟩ := av2 sm1
  have hshift_eval : ∀ (τ : ℝ) (u : Vec4) (i : Fin 3),
      genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀)) u i =
        genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ₀) (shiftPhi4 τ u) i := by
    intro τ u i
    obtain ⟨s1, s2, _, _, _, _⟩ := genLinStages_shiftPhi4 τ (hJ_shift τ)
    rw [s1 μ_div δJ₀, s2 _ u i]
  have hfn : ∀ i : Fin 3,
      (fun τ u => genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg δJ₀) (shiftPhi4 τ u) i) =
      (fun τ u => genLinStage2RHS J_bg (genLinStage1Step μ_div J_bg (shiftPhiJet4 τ δJ₀)) u i) := by
    intro i; ext τ u; exact (hshift_eval τ u i).symm
  refine ⟨fun i => by rw [hfn i]; exact sm2 i, fun w hw i => ?_⟩
  rw [ec2 e1 w hw i, eq2 w hw i, hfn i]

private def azimModeRe (m : ℤ) (c : ℝ → ℂ) (w : Vec4) : ℝ :=
  (c (w 2) * Complex.exp (Complex.I * (m : ℂ) * (w 3 : ℂ))).re

private def azimModeIm (m : ℤ) (c : ℝ → ℂ) (w : Vec4) : ℝ :=
  (c (w 2) * Complex.exp (Complex.I * (m : ℂ) * (w 3 : ℂ))).im


private lemma mapsTo_projH4_cylBand4 : MapsTo projH4 cylBand4 cylBand4 := by
  intro w hw
  change |(projH4 w) 2| < 1
  rw [projH4_two]
  exact hw

private lemma shiftPhiJet4_cylUnitKerrVacJet (b τ : ℝ) :
    shiftPhiJet4 τ (cylUnitKerrVacJet b) = cylUnitKerrVacJet b := by
  refine doubleNullJetData4_ext ?_ ?_ rfl ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ rfl rfl rfl rfl <;>
    (ext w; dsimp [cylUnitKerrVacJet, shiftPhiJet4]; simp [kerrExpWeight_shiftPhi4])

private lemma cylUnitKerrVacJet_pos_on_band (b : ℝ) :
    (∀ w ∈ cylBand4, 0 < (cylUnitKerrVacJet b).Ω₀ w) ∧
    (∀ w ∈ cylBand4, 0 < (cylUnitKerrVacJet b).g22 w) ∧
    (∀ w ∈ cylBand4,
      0 < (cylUnitKerrVacJet b).g22 w * (cylUnitKerrVacJet b).g33 w -
        ((cylUnitKerrVacJet b).g23 w) ^ 2) := by
  have h1mz2 : ∀ w ∈ cylBand4, 0 < 1 - (w 2) ^ 2 := by
    intro w hw
    have hlt := abs_lt.mp (show |w 2| < 1 from hw)
    nlinarith [hlt.1, hlt.2]
  refine ⟨fun w _ => by dsimp [cylUnitKerrVacJet, kerrExpWeight]; exact Real.exp_pos _,
    fun w hw => ?_, fun w hw => ?_⟩
  · dsimp [cylUnitKerrVacJet, cylKerrG22_1D]
    have h1 := h1mz2 w hw
    positivity
  · dsimp [cylUnitKerrVacJet, cylKerrG22_1D, cylKerrG33_1D]
    have h1 := h1mz2 w hw
    have hg22 : 0 < 4 * (1 + b ^ 2 * (w 2) ^ 2) / ((1 + b ^ 2) ^ 2 * (1 - (w 2) ^ 2)) := by
      positivity
    have hg33 : 0 < 4 * (1 - (w 2) ^ 2) / (1 + b ^ 2 * (w 2) ^ 2) := by
      positivity
    nlinarith

private lemma jetSmoothOnCyl_cylUnitKerrVacJet (b : ℝ) (hb : |b| < 1) :
    JetSmoothOnCyl cylBand4 (cylUnitKerrVacJet b) := by
  have hkap_ne : unitKerrKappa b ≠ 0 := (unitKerrKappa_pos hb).ne'
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have h1mz2_ne : ∀ w ∈ cylBand4, 1 - (w 2) ^ 2 ≠ 0 := by
    intro w hw
    have hlt := abs_lt.mp (show |w 2| < 1 from hw)
    nlinarith [hlt.1, hlt.2]
  have hz2m1_ne : ∀ w ∈ cylBand4, (w 2) ^ 2 - 1 ≠ 0 := by
    intro w hw
    have h := h1mz2_ne w hw
    intro h0; apply h; linarith
  have hSig_ne : ∀ w ∈ cylBand4, 1 + b ^ 2 * (w 2) ^ 2 ≠ 0 := fun w _ => by positivity
  have hc1 := contDiffOn_coord4 (n := smoothOrder) 1 cylBand4
  have hc2 := contDiffOn_coord4 (n := smoothOrder) 2 cylBand4
  have hE : ∀ α : ℝ, ContDiffOn ℝ smoothOrder (kerrExpWeight b α) cylBand4 := fun α => by
    unfold kerrExpWeight
    exact Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_const).mul (hc1.sub contDiffOn_const))
  have h1mz2 : ContDiffOn ℝ smoothOrder (fun w : Vec4 => 1 - (w 2) ^ 2) cylBand4 :=
    contDiffOn_const.sub (hc2.pow 2)
  have hz2m1 : ContDiffOn ℝ smoothOrder (fun w : Vec4 => (w 2) ^ 2 - 1) cylBand4 :=
    (hc2.pow 2).sub contDiffOn_const
  have hSig : ContDiffOn ℝ smoothOrder (fun w : Vec4 => 1 + b ^ 2 * (w 2) ^ 2) cylBand4 :=
    contDiffOn_const.add (contDiffOn_const.mul (hc2.pow 2))
  have c0 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).Ω₀ cylBand4 := hE (1 / 2)
  have c1 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).g22 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrG22_1D]
    exact (contDiffOn_const.mul hSig).div (contDiffOn_const.mul h1mz2) fun w hw =>
      mul_ne_zero (pow_ne_zero 2 hb2_ne) (h1mz2_ne w hw)
  have c2 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).g23 cylBand4 := contDiffOn_const
  have c3 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).g33 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrG33_1D]
    exact (contDiffOn_const.mul h1mz2).div hSig hSig_ne
  have c4 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).b12 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrB12_1D]
    exact (hE 1).mul ((((contDiffOn_const.mul hc2).mul h1mz2)).div (hSig.pow 2) fun w hw =>
      pow_ne_zero 2 (hSig_ne w hw))
  have c5 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).b13 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrB13_1D]
    exact (hE 1).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          -b * ((b ^ 4 - b ^ 2) * z ^ 2 - b ^ 2 - 3)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul hSig) fun w hw => mul_ne_zero two_ne_zero (hSig_ne w hw))
  have c6 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).k22 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrK22_1D]
    exact (hE 1).mul (contDiffOn_const.div (h1mz2.mul hSig) fun w hw =>
      mul_ne_zero (h1mz2_ne w hw) (hSig_ne w hw))
  have c7 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).k23 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrK23_1D]
    exact (hE 1).mul (((contDiffOn_const.mul hc2).mul h1mz2).div (hSig.pow 2) fun w hw =>
      pow_ne_zero 2 (hSig_ne w hw))
  have c8 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).k33 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrK33_1D]
    exact (hE 1).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          4 * (1 - z ^ 2) *
            ((b ^ 6 - b ^ 4) * z ^ 4 + (-b ^ 6 - 2 * b ^ 4 - 5 * b ^ 2) * z ^ 2 +
              (b ^ 4 + b ^ 2 - 2))).comp_contDiffOn hc2).div
        (hSig.pow 3) fun w hw => pow_ne_zero 3 (hSig_ne w hw))
  have c9 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).w1 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrW1_1D]
    exact (hE 1).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          3 * b ^ 10 * z ^ 6 - 3 * b ^ 10 * z ^ 4 - 6 * b ^ 8 * z ^ 6 + 12 * b ^ 8 * z ^ 4 -
            18 * b ^ 8 * z ^ 2 + 3 * b ^ 6 * z ^ 6 + 9 * b ^ 6 * z ^ 4 - 45 * b ^ 6 * z ^ 2 +
            b ^ 6 + 30 * b ^ 4 * z ^ 4 - 48 * b ^ 4 * z ^ 2 - 6 * b ^ 4 + 15 * b ^ 2 * z ^ 2 -
            15 * b ^ 2 + 4).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 3)) fun w hw =>
          mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 3 (hSig_ne w hw)))
  have c10 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).b22 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrB22_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          b ^ 2 * z * (1 + b ^ 2) ^ 2 * (z ^ 2 - 1) *
            (3 * b ^ 10 * z ^ 6 - 3 * b ^ 10 * z ^ 4 - 6 * b ^ 8 * z ^ 6 + 12 * b ^ 8 * z ^ 4 -
              30 * b ^ 8 * z ^ 2 + 3 * b ^ 6 * z ^ 6 + 9 * b ^ 6 * z ^ 4 - 81 * b ^ 6 * z ^ 2 +
              5 * b ^ 6 + 30 * b ^ 4 * z ^ 4 - 84 * b ^ 4 * z ^ 2 + 6 * b ^ 4 +
              3 * b ^ 2 * z ^ 2 - 3 * b ^ 2 + 8)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 5)) fun w hw =>
          mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 5 (hSig_ne w hw)))
  have c11 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).b23 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrB23_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          -b *
            (3 * b ^ 14 * z ^ 8 - 3 * b ^ 14 * z ^ 6 - 9 * b ^ 12 * z ^ 8 + 12 * b ^ 12 * z ^ 6 -
              21 * b ^ 12 * z ^ 4 + 9 * b ^ 10 * z ^ 8 - 6 * b ^ 10 * z ^ 6 - 30 * b ^ 10 * z ^ 4 -
              b ^ 10 * z ^ 2 - 3 * b ^ 8 * z ^ 8 + 36 * b ^ 8 * z ^ 6 - 12 * b ^ 8 * z ^ 4 +
              28 * b ^ 8 * z ^ 2 + b ^ 8 - 39 * b ^ 6 * z ^ 6 + 54 * b ^ 6 * z ^ 4 +
              102 * b ^ 6 * z ^ 2 + 3 * b ^ 6 - 87 * b ^ 4 * z ^ 4 + 116 * b ^ 4 * z ^ 2 +
              21 * b ^ 4 - 53 * b ^ 2 * z ^ 2 + 25 * b ^ 2 - 18)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 4)) fun w hw =>
          mul_ne_zero (mul_ne_zero (by norm_num) hkap_ne) (pow_ne_zero 4 (hSig_ne w hw)))
  have c12 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).h22 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrH22_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          2 *
            (b ^ 10 * z ^ 8 - 5 * b ^ 10 * z ^ 6 + 4 * b ^ 10 * z ^ 4 - b ^ 8 * z ^ 8 -
              4 * b ^ 8 * z ^ 2 + 5 * b ^ 6 * z ^ 6 + 2 * b ^ 6 * z ^ 4 - 21 * b ^ 6 * z ^ 2 +
              18 * b ^ 4 * z ^ 4 - 28 * b ^ 4 * z ^ 2 - 2 * b ^ 4 + 5 * b ^ 2 * z ^ 2 -
              7 * b ^ 2 + 1)).comp_contDiffOn hc2).div
        ((contDiffOn_const.mul hz2m1).mul (hSig.pow 4)) fun w hw =>
          mul_ne_zero (mul_ne_zero hkap_ne (hz2m1_ne w hw)) (pow_ne_zero 4 (hSig_ne w hw)))
  have c13 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).h23 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrH23_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          b ^ 3 * z * (z ^ 2 - 1) *
            (2 * b ^ 10 * z ^ 6 + b ^ 10 * z ^ 4 - 4 * b ^ 8 * z ^ 6 + 15 * b ^ 8 * z ^ 4 -
              22 * b ^ 8 * z ^ 2 + 2 * b ^ 6 * z ^ 6 + 11 * b ^ 6 * z ^ 4 - 48 * b ^ 6 * z ^ 2 -
              7 * b ^ 6 + 21 * b ^ 4 * z ^ 4 - 38 * b ^ 4 * z ^ 2 - 13 * b ^ 4 +
              12 * b ^ 2 * z ^ 2 - 5 * b ^ 2 + 9)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 5)) fun w hw =>
          mul_ne_zero hkap_ne (pow_ne_zero 5 (hSig_ne w hw)))
  have c14 : ContDiffOn ℝ smoothOrder (cylUnitKerrVacJet b).h33 cylBand4 := by
    dsimp [cylUnitKerrVacJet, cylKerrH33_1D]
    exact (hE 2).mul
      (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          -(z ^ 2 - 1) *
            (b ^ 16 * z ^ 10 - 2 * b ^ 16 * z ^ 8 + b ^ 16 * z ^ 6 - 3 * b ^ 14 * z ^ 10 +
              5 * b ^ 14 * z ^ 8 - 17 * b ^ 14 * z ^ 6 + 15 * b ^ 14 * z ^ 4 +
              3 * b ^ 12 * z ^ 10 - 3 * b ^ 12 * z ^ 8 - 44 * b ^ 12 * z ^ 6 +
              59 * b ^ 12 * z ^ 4 - 5 * b ^ 12 * z ^ 2 - b ^ 10 * z ^ 10 +
              15 * b ^ 10 * z ^ 8 - 64 * b ^ 10 * z ^ 6 + 116 * b ^ 10 * z ^ 4 -
              15 * b ^ 10 * z ^ 2 - 3 * b ^ 10 - 15 * b ^ 8 * z ^ 8 - 13 * b ^ 8 * z ^ 6 +
              132 * b ^ 8 * z ^ 4 - 5 * b ^ 8 * z ^ 2 - 9 * b ^ 8 - 55 * b ^ 6 * z ^ 6 +
              101 * b ^ 6 * z ^ 4 + 43 * b ^ 6 * z ^ 2 - 9 * b ^ 6 - 39 * b ^ 4 * z ^ 4 +
              62 * b ^ 4 * z ^ 2 + 7 * b ^ 4 - 16 * b ^ 2 * z ^ 2 + 16 * b ^ 2 -
              2)).comp_contDiffOn hc2).div
        (contDiffOn_const.mul (hSig.pow 6)) fun w hw =>
          mul_ne_zero hkap_ne (pow_ne_zero 6 (hSig_ne w hw)))
  have cz : ContDiffOn ℝ smoothOrder (fun _ : Vec4 => (0 : ℝ)) cylBand4 := contDiffOn_const
  intro k
  exact match k with
  | ⟨0, _⟩ => c0 | ⟨1, _⟩ => c1 | ⟨2, _⟩ => c2 | ⟨3, _⟩ => c3 | ⟨4, _⟩ => c4
  | ⟨5, _⟩ => c5 | ⟨6, _⟩ => c6 | ⟨7, _⟩ => c7 | ⟨8, _⟩ => c8 | ⟨9, _⟩ => c9
  | ⟨10, _⟩ => c10 | ⟨11, _⟩ => c11 | ⟨12, _⟩ => c12 | ⟨13, _⟩ => c13 | ⟨14, _⟩ => c14
  | ⟨15, _⟩ => cz | ⟨16, _⟩ => cz | ⟨17, _⟩ => cz | ⟨18, _⟩ => cz
  | ⟨_ + 19, h⟩ => absurd h (by omega)

private def cylMode1D (m : ℤ) (F : Vec4 → ℝ) (z : ℝ) : ℂ :=
  azimCoeff m (fun φ => F (mkVec4 0 1 z φ))

private lemma cylMode1D_props {F : Vec4 → ℝ}
    (hcd : ContDiffOn ℝ smoothOrder F cylBand4)
    (hdep : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → F x = F y)
    (hpi : ∀ w : Vec4, F (w + Real.pi • basisVec4 3) = F w) :
    ParamSmoothOnCyl cylBand4 (fun τ w => F (shiftPhi4 τ w)) ∧
    (∀ (m : ℤ),
      (∀ w ∈ cylBand4,
        avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun τ u => F (shiftPhi4 τ u)) w =
          azimModeRe m (cylMode1D m F) w ∧
        avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun τ u => F (shiftPhi4 τ u)) w =
          azimModeIm m (cylMode1D m F) w) ∧
      ContDiffOn ℝ smoothOrder (azimModeRe m (cylMode1D m F)) cylBand4 ∧
      ContDiffOn ℝ smoothOrder (azimModeIm m (cylMode1D m F)) cylBand4 ∧
      ContDiffOn ℝ smoothOrder (fun z => (cylMode1D m F z).re) (Set.Ioo (-1 : ℝ) 1) ∧
      ContDiffOn ℝ smoothOrder (fun z => (cylMode1D m F z).im) (Set.Ioo (-1 : ℝ) 1)) ∧
    ((∀ k : ℤ, ∀ z ∈ Set.Ioo (-1 : ℝ) 1, cylMode1D (2 * k) F z = 0) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ, F (mkVec4 0 1 z φ) = 0) := by
  have hps : ParamSmoothOnCyl cylBand4 (fun τ w => F (shiftPhi4 τ w)) := by
    have hsh : ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => shiftPhi4 q.1.1 q.2) :=
      contDiff_snd.sub ((contDiff_fst.comp contDiff_fst).smul contDiff_const)
    exact hcd.comp hsh.contDiffOn fun q hq => by
      change |(shiftPhi4 q.1.1 q.2) 2| < 1
      rw [shiftPhi4_two_coord]
      exact hq.2
  have hfz_cont : ∀ {z : ℝ}, |z| < 1 → Continuous (fun φ : ℝ => F (mkVec4 0 1 z φ)) := by
    intro z hz
    have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hfn : (fun φ : ℝ => F (mkVec4 0 1 z φ)) =
        fun φ : ℝ => F (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
      ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
    rw [hfn]
    exact hcd.continuousOn.comp_continuous hlin fun φ => by
      change |(mkVec4 0 1 z 0 + φ • basisVec4 3) 2| < 1
      simpa [mkVec4, basisVec4_apply] using hz
  have hfz_pi : ∀ (z φ : ℝ), F (mkVec4 0 1 z (φ + Real.pi)) = F (mkVec4 0 1 z φ) := by
    intro z φ
    have heq : mkVec4 0 1 z (φ + Real.pi) = mkVec4 0 1 z φ + Real.pi • basisVec4 3 := by
      ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
    rw [heq, hpi]
  refine ⟨hps, fun m => ?_, fun hzero z hz φ => ?_⟩
  · have hηc : Continuous (fun τ : ℝ => Real.cos ((m : ℝ) * τ)) := by fun_prop
    have hηs : Continuous (fun τ : ℝ => Real.sin ((m : ℝ) * τ)) := by fun_prop
    have heval : ∀ w ∈ cylBand4,
        avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun τ u => F (shiftPhi4 τ u)) w =
          azimModeRe m (cylMode1D m F) w ∧
        avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun τ u => F (shiftPhi4 τ u)) w =
          azimModeIm m (cylMode1D m F) w := by
      intro w hw
      have hw2 : |w 2| < 1 := hw
      have hper : Function.Periodic (fun φ : ℝ => F (mkVec4 0 1 (w 2) φ)) (2 * Real.pi) := by
        intro φ; dsimp only
        have h2 : φ + 2 * Real.pi = (φ + Real.pi) + Real.pi := by ring
        rw [h2, hfz_pi, hfz_pi]
      obtain ⟨hc, hs⟩ := avgPhi_cos_sin_eq_azimCoeff m (hfz_cont hw2) hper (w 3)
      have hsh_eq : ∀ τ : ℝ, F (shiftPhi4 τ w) = F (mkVec4 0 1 (w 2) (w 3 - τ)) := fun τ =>
        hdep _ _ (by simp) (by simp)
      refine ⟨?_, ?_⟩
      · unfold avgPhi azimModeRe cylMode1D
        simp_rw [hsh_eq]; exact hc
      · unfold avgPhi azimModeIm cylMode1D
        simp_rw [hsh_eq]; exact hs
    have hcd_re : ContDiffOn ℝ smoothOrder (azimModeRe m (cylMode1D m F)) cylBand4 :=
      (contDiffOn_avgPhi isOpen_cylBand4 hηc hps).congr fun w hw => (heval w hw).1.symm
    have hcd_im : ContDiffOn ℝ smoothOrder (azimModeIm m (cylMode1D m F)) cylBand4 :=
      (contDiffOn_avgPhi isOpen_cylBand4 hηs hps).congr fun w hw => (heval w hw).2.symm
    let embZ : ℝ → Vec4 := fun z => mkVec4 0 1 0 0 + z • basisVec4 2
    have hembZ_cd : ContDiff ℝ smoothOrder embZ :=
      contDiff_const.add (contDiff_id.smul contDiff_const)
    have hembZ_maps : MapsTo embZ (Set.Ioo (-1 : ℝ) 1) cylBand4 := by
      intro z hz
      change |(embZ z) 2| < 1
      have h2 : (embZ z) 2 = z := by simp [embZ, mkVec4, basisVec4_apply]
      rw [h2, abs_lt]; exact hz
    have hre_1d : ContDiffOn ℝ smoothOrder (fun z => (cylMode1D m F z).re) (Set.Ioo (-1 : ℝ) 1) := by
      refine (hcd_re.comp hembZ_cd.contDiffOn hembZ_maps).congr fun z _ => ?_
      change (cylMode1D m F z).re = azimModeRe m (cylMode1D m F) (embZ z)
      unfold azimModeRe
      have h2 : (embZ z) 2 = z := by simp [embZ, mkVec4, basisVec4_apply]
      have h3 : (embZ z) 3 = 0 := by simp [embZ, mkVec4, basisVec4_apply]
      rw [h2, h3]; simp
    have him_1d : ContDiffOn ℝ smoothOrder (fun z => (cylMode1D m F z).im) (Set.Ioo (-1 : ℝ) 1) := by
      refine (hcd_im.comp hembZ_cd.contDiffOn hembZ_maps).congr fun z _ => ?_
      change (cylMode1D m F z).im = azimModeIm m (cylMode1D m F) (embZ z)
      unfold azimModeIm
      have h2 : (embZ z) 2 = z := by simp [embZ, mkVec4, basisVec4_apply]
      have h3 : (embZ z) 3 = 0 := by simp [embZ, mkVec4, basisVec4_apply]
      rw [h2, h3]; simp
    exact ⟨heval, hcd_re, hcd_im, hre_1d, him_1d⟩
  · have hz_abs : |z| < 1 := abs_lt.mpr hz
    exact eq_zero_of_forall_even_azimCoeff_eq_zero (hfz_cont hz_abs) (hfz_pi z)
      (fun k => hzero k z hz) φ

private lemma cylPSub_azimMode_zero_of_cyl (b : ℝ) (hb : |b| < 1)
    {Hc22 Hc23 Hc33 : Vec4 → ℝ}
    (hcd22 : ContDiffOn ℝ smoothOrder Hc22 cylBand4)
    (hcd23 : ContDiffOn ℝ smoothOrder Hc23 cylBand4)
    (hcd33 : ContDiffOn ℝ smoothOrder Hc33 cylBand4)
    (hdep22 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc22 x = Hc22 y)
    (hdep23 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc23 x = Hc23 y)
    (hdep33 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc33 x = Hc33 y)
    (hpi : ∀ w : Vec4,
      Hc22 (w + Real.pi • basisVec4 3) = Hc22 w ∧
      Hc23 (w + Real.pi • basisVec4 3) = Hc23 w ∧
      Hc33 (w + Real.pi • basisVec4 3) = Hc33 w)
    (htr : ∀ w : Vec4, |w 2| < 1 →
      cylKerrG33_1D b (w 2) * Hc22 w + cylKerrG22_1D b (w 2) * Hc33 w = 0)
    (hf5 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      let w := mkVec4 0 1 z φ
      (cylKerrG22_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b Hc22 Hc23 Hc33) w 0 -
        (cylKerrG33_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b Hc22 Hc23 Hc33) w 2 = 0 ∧
      cylF5RHS b (cylPSubInitJet b Hc22 Hc23 Hc33) w 1 = 0)
    (k : ℤ) :
    let m : ℤ := 2 * k
    let c22 := cylMode1D m Hc22
    let c23 := cylMode1D m Hc23
    let c33 := cylMode1D m Hc33
    let δJ_re := cylPSubInitJet b (azimModeRe m c22) (azimModeRe m c23) (azimModeRe m c33)
    let δJ_im := cylPSubInitJet b (azimModeIm m c22) (azimModeIm m c23) (azimModeIm m c33)
    ContDiffOn ℝ smoothOrder (fun z => (c22 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c22 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c23 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c23 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c33 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c33 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (cylKerrG33_1D b z : ℂ) * c22 z + (cylKerrG22_1D b z : ℂ) * c33 z = 0) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
      let w := mkVec4 0 1 z φ
      ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_re w 0 -
        (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_re w 2 = 0 ∧
       cylF5RHS b δJ_re w 1 = 0) ∧
      ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_im w 0 -
        (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_im w 2 = 0 ∧
       cylF5RHS b δJ_im w 1 = 0)) := by
  intro m c22 c23 c33 δJ_re δJ_im
  obtain ⟨ps22, hm22, _⟩ := cylMode1D_props hcd22 hdep22 fun w => (hpi w).1
  obtain ⟨ps23, hm23, _⟩ := cylMode1D_props hcd23 hdep23 fun w => (hpi w).2.1
  obtain ⟨ps33, hm33, _⟩ := cylMode1D_props hcd33 hdep33 fun w => (hpi w).2.2
  obtain ⟨ev22, _, _, re22, im22⟩ := hm22 m
  obtain ⟨ev23, _, _, re23, im23⟩ := hm23 m
  obtain ⟨ev33, _, _, re33, im33⟩ := hm33 m
  obtain ⟨hΩ, hg22_pos, hdet0⟩ := cylUnitKerrVacJet_pos_on_band b
  have hJ_bg := jetSmoothOnCyl_cylUnitKerrVacJet b hb
  let δJ₀ := cylPSubInitJet b Hc22 Hc23 Hc33
  have hwt_cd : ContDiffOn ℝ smoothOrder (fun u : Vec4 => unitKerrKappa b * kerrExpWeight b (-2) u) cylBand4 := by
    unfold kerrExpWeight
    exact contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_const).mul
        ((contDiffOn_coord4 (n := smoothOrder) 1 cylBand4).sub contDiffOn_const)))
  have hδ0_ps : JetParamSmoothOnCyl cylBand4 (fun τ => shiftPhiJet4 τ δJ₀) := by
    have hmul : ∀ {F : Vec4 → ℝ}, ParamSmoothOnCyl cylBand4 (fun τ w => F (shiftPhi4 τ w)) →
        ParamSmoothOnCyl cylBand4
          (fun τ w => unitKerrKappa b * kerrExpWeight b (-2) (shiftPhi4 τ w) * F (shiftPhi4 τ w)) := by
      intro F hF
      have hfn : (fun τ w => unitKerrKappa b * kerrExpWeight b (-2) (shiftPhi4 τ w) * F (shiftPhi4 τ w)) =
          fun τ w => (unitKerrKappa b * kerrExpWeight b (-2) w) * F (shiftPhi4 τ w) := by
        ext τ w; rw [kerrExpWeight_shiftPhi4]
      rw [hfn]
      exact (paramSmooth_const_tau hwt_cd).mul hF
    have hz : ParamSmoothOnCyl cylBand4 (fun _ _ => (0 : ℝ)) := ParamSmoothOnCyl.const_val _ 0
    exact mk_jetParamSmoothOnCyl _ hz (hmul ps22) (hmul ps23) (hmul ps33)
      hz hz hz hz hz hz hz hz hz hz hz hz hz hz hz
  have htr_mode : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (cylKerrG33_1D b z : ℂ) * c22 z + (cylKerrG22_1D b z : ℂ) * c33 z = 0 := by
    intro z hz
    have hz_abs : |z| < 1 := abs_lt.mpr hz
    have h22_cont : Continuous (fun φ : ℝ => Hc22 (mkVec4 0 1 z φ)) := by
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => Hc22 (mkVec4 0 1 z φ)) =
          fun φ : ℝ => Hc22 (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      rw [hfn]; exact hcd22.continuousOn.comp_continuous hlin fun _ => by
        change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1; simpa [mkVec4, basisVec4_apply] using hz_abs
    have h33_cont : Continuous (fun φ : ℝ => Hc33 (mkVec4 0 1 z φ)) := by
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => Hc33 (mkVec4 0 1 z φ)) =
          fun φ : ℝ => Hc33 (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      rw [hfn]; exact hcd33.continuousOn.comp_continuous hlin fun _ => by
        change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1; simpa [mkVec4, basisVec4_apply] using hz_abs
    have hi22 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc22 (mkVec4 0 1 z φ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp h22_cont)).intervalIntegrable _ _
    have hi33 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc33 (mkVec4 0 1 z φ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp h33_cont)).intervalIntegrable _ _
    dsimp only [c22, c33, cylMode1D, azimCoeff]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi22.const_mul _) (hi33.const_mul _)]
    have hzero : ∀ φ : ℝ,
        (cylKerrG33_1D b z : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc22 (mkVec4 0 1 z φ) : ℂ)) +
          (cylKerrG22_1D b z : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc33 (mkVec4 0 1 z φ) : ℂ)) = 0 := by
      intro φ
      have ht := htr (mkVec4 0 1 z φ) (by simpa [mkVec4_two] using hz_abs)
      simp only [mkVec4_two] at ht
      have htc : (cylKerrG33_1D b z : ℂ) * (Hc22 (mkVec4 0 1 z φ) : ℂ) +
          (cylKerrG22_1D b z : ℂ) * (Hc33 (mkVec4 0 1 z φ) : ℂ) = 0 := by
        exact_mod_cast ht
      calc _ = Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
              ((cylKerrG33_1D b z : ℂ) * (Hc22 (mkVec4 0 1 z φ) : ℂ) +
                (cylKerrG22_1D b z : ℂ) * (Hc33 (mkVec4 0 1 z φ) : ℂ)) := by ring
        _ = 0 := by rw [htc, mul_zero]
    simp_rw [hzero]; simp
  have hrun : ∀ (η : ℝ → ℝ) (hη : Continuous η) (δJ_m : DoubleNullJetData4),
      JetFieldEqOn cylBand4 δJ_m (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJ₀) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        let w := mkVec4 0 1 z φ
        (cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_m w 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_m w 2 = 0 ∧
        cylF5RHS b δJ_m w 1 = 0 := by
    intro η hη δJ_m havg z hz φ
    let w := mkVec4 0 1 z φ
    have hw : w ∈ cylBand4 := by
      change |w 2| < 1; simpa [w, mkVec4_two, abs_lt] using hz
    obtain ⟨hsm5, heq5⟩ := genLinStage5_avgPhi_shiftPhi4 isOpen_cylBand4 mapsTo_projH4_cylBand4
      hη hJ_bg (shiftPhiJet4_cylUnitKerrVacJet b) hΩ hg22_pos hdet0
      (-2 * unitKerrKappa b) (-unitKerrKappa b) (-unitKerrKappa b) hδ0_ps havg
    have hev : ∀ i : Fin 3, cylF5RHS b δJ_m w i =
        avgPhi η (fun τ u => cylF5RHS b δJ₀ (shiftPhi4 τ u) i) w := fun i => heq5 w hw i
    have hsh_w : ∀ τ : ℝ, shiftPhi4 τ w = mkVec4 0 1 z (φ - τ) := fun τ => by
      ext j; fin_cases j <;> simp [w, shiftPhi4, mkVec4, basisVec4_apply]
    refine ⟨?_, ?_⟩
    · rw [hev 0, hev 2, ← avgPhi_const_mul, ← avgPhi_const_mul]
      unfold cylF5RHS
      rw [← avgPhi_sub hη ((ParamSmoothOnCyl.const_val _ _).mul (hsm5 0))
              ((ParamSmoothOnCyl.const_val _ _).mul (hsm5 2)) hw]
      unfold avgPhi
      have hz0 : ∀ τ : ℝ,
          η τ * ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ₀ (shiftPhi4 τ w) 0 -
            (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ₀ (shiftPhi4 τ w) 2) = 0 := fun τ => by
        rw [hsh_w τ, (hf5 z hz (φ - τ)).1, mul_zero]
      unfold cylF5RHS at hz0
      simp_rw [hz0]; simp
    · rw [hev 1]
      unfold avgPhi
      have hz1 : ∀ τ : ℝ, η τ * cylF5RHS b δJ₀ (shiftPhi4 τ w) 1 = 0 := fun τ => by
        rw [hsh_w τ, (hf5 z hz (φ - τ)).2, mul_zero]
      simp_rw [hz1]; simp
  have havg_re : JetFieldEqOn cylBand4 δJ_re
      (avgPhiJet4 (fun τ => Real.cos ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJ₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨hz0, ?_, ?_, ?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    · dsimp [δJ_re, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev22 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJ_re, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev23 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJ_re, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev33 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  have havg_im : JetFieldEqOn cylBand4 δJ_im
      (avgPhiJet4 (fun τ => Real.sin ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJ₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨hz0, ?_, ?_, ?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    · dsimp [δJ_im, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev22 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJ_im, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev23 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJ_im, avgPhiJet4, shiftPhiJet4, δJ₀, cylPSubInitJet]
      rw [← (ev33 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  exact ⟨re22, im22, re23, im23, re33, im33, htr_mode, fun z hz φ =>
    ⟨hrun _ (by fun_prop) δJ_re havg_re z hz φ,
     hrun _ (by fun_prop) δJ_im havg_im z hz φ⟩⟩

private lemma cylQShear_azimMode_zero_of_cyl (b : ℝ) (hb : |b| < 1)
    {Hc22 Hc23 Hc33 ωc : Vec4 → ℝ}
    (hcd22 : ContDiffOn ℝ smoothOrder Hc22 cylBand4)
    (hcd23 : ContDiffOn ℝ smoothOrder Hc23 cylBand4)
    (hcd33 : ContDiffOn ℝ smoothOrder Hc33 cylBand4)
    (hcdω : ContDiffOn ℝ smoothOrder ωc cylBand4)
    (hdep22 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc22 x = Hc22 y)
    (hdep23 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc23 x = Hc23 y)
    (hdep33 : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → Hc33 x = Hc33 y)
    (hdepω : ∀ x y : Vec4, x 2 = y 2 → x 3 = y 3 → ωc x = ωc y)
    (hpi : ∀ w : Vec4,
      Hc22 (w + Real.pi • basisVec4 3) = Hc22 w ∧
      Hc23 (w + Real.pi • basisVec4 3) = Hc23 w ∧
      Hc33 (w + Real.pi • basisVec4 3) = Hc33 w ∧
      ωc (w + Real.pi • basisVec4 3) = ωc w)
    (htr : ∀ w : Vec4, |w 2| < 1 →
      cylKerrG33_1D b (w 2) * Hc22 w + cylKerrG22_1D b (w 2) * Hc33 w = 0)
    (hf2 : ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
      let w := mkVec4 0 1 z φ
      cylF2RHS b (cylQShearSym2InitJet b Hc22 Hc23 Hc33) w i +
        cylF2RHS b (cylQShearOmegaInitJet b ωc) w i = 0)
    (k : ℤ) :
    let m : ℤ := 2 * k
    let c22 := cylMode1D m Hc22
    let c23 := cylMode1D m Hc23
    let c33 := cylMode1D m Hc33
    let cω := cylMode1D m ωc
    let δJs_re := cylQShearSym2InitJet b (azimModeRe m c22) (azimModeRe m c23) (azimModeRe m c33)
    let δJo_re := cylQShearOmegaInitJet b (azimModeRe m cω)
    let δJs_im := cylQShearSym2InitJet b (azimModeIm m c22) (azimModeIm m c23) (azimModeIm m c33)
    let δJo_im := cylQShearOmegaInitJet b (azimModeIm m cω)
    ContDiffOn ℝ smoothOrder (fun z => (c22 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c22 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c23 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c23 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c33 z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (c33 z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (cω z).re) (Set.Ioo (-1 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder (fun z => (cω z).im) (Set.Ioo (-1 : ℝ) 1) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (cylKerrG33_1D b z : ℂ) * c22 z + (cylKerrG22_1D b z : ℂ) * c33 z = 0) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
      let w := mkVec4 0 1 z φ
      cylF2RHS b δJs_re w i + cylF2RHS b δJo_re w i = 0 ∧
      cylF2RHS b δJs_im w i + cylF2RHS b δJo_im w i = 0) := by
  intro m c22 c23 c33 cω δJs_re δJo_re δJs_im δJo_im
  obtain ⟨ps22, hm22, _⟩ := cylMode1D_props hcd22 hdep22 fun w => (hpi w).1
  obtain ⟨ps23, hm23, _⟩ := cylMode1D_props hcd23 hdep23 fun w => (hpi w).2.1
  obtain ⟨ps33, hm33, _⟩ := cylMode1D_props hcd33 hdep33 fun w => (hpi w).2.2.1
  obtain ⟨psω, hmω, _⟩ := cylMode1D_props hcdω hdepω fun w => (hpi w).2.2.2
  obtain ⟨ev22, _, _, re22, im22⟩ := hm22 m
  obtain ⟨ev23, _, _, re23, im23⟩ := hm23 m
  obtain ⟨ev33, _, _, re33, im33⟩ := hm33 m
  obtain ⟨evω, _, _, reω, imω⟩ := hmω m
  obtain ⟨hΩ, hg22_pos, hdet0⟩ := cylUnitKerrVacJet_pos_on_band b
  have hJ_bg := jetSmoothOnCyl_cylUnitKerrVacJet b hb
  let δJs₀ := cylQShearSym2InitJet b Hc22 Hc23 Hc33
  let δJo₀ := cylQShearOmegaInitJet b ωc
  have hE1_cd : ContDiffOn ℝ smoothOrder (kerrExpWeight b (-1)) cylBand4 := by
    unfold kerrExpWeight
    exact Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_const).mul
        ((contDiffOn_coord4 (n := smoothOrder) 1 cylBand4).sub contDiffOn_const))
  have hEhalf_cd : ContDiffOn ℝ smoothOrder
      (fun u : Vec4 => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) u) cylBand4 := by
    unfold kerrExpWeight
    exact contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn
      ((contDiffOn_const.mul contDiffOn_const).mul
        ((contDiffOn_coord4 (n := smoothOrder) 1 cylBand4).sub contDiffOn_const)))
  have hz : ParamSmoothOnCyl cylBand4 (fun _ _ => (0 : ℝ)) := ParamSmoothOnCyl.const_val _ 0
  have hδs_ps : JetParamSmoothOnCyl cylBand4 (fun τ => shiftPhiJet4 τ δJs₀) := by
    have hmul : ∀ {F : Vec4 → ℝ}, ParamSmoothOnCyl cylBand4 (fun τ w => F (shiftPhi4 τ w)) →
        ParamSmoothOnCyl cylBand4
          (fun τ w => kerrExpWeight b (-1) (shiftPhi4 τ w) * F (shiftPhi4 τ w)) := by
      intro F hF
      have hfn : (fun τ w => kerrExpWeight b (-1) (shiftPhi4 τ w) * F (shiftPhi4 τ w)) =
          fun τ w => kerrExpWeight b (-1) w * F (shiftPhi4 τ w) := by
        ext τ w; rw [kerrExpWeight_shiftPhi4]
      rw [hfn]; exact (paramSmooth_const_tau hE1_cd).mul hF
    exact mk_jetParamSmoothOnCyl _ hz (hmul ps22) (hmul ps23) (hmul ps33)
      hz hz hz hz hz hz hz hz hz hz hz hz hz hz hz
  have hδo_ps : JetParamSmoothOnCyl cylBand4 (fun τ => shiftPhiJet4 τ δJo₀) := by
    have hmul : ParamSmoothOnCyl cylBand4
        (fun τ w => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) (shiftPhi4 τ w) * ωc (shiftPhi4 τ w)) := by
      have hfn : (fun τ w => (1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) (shiftPhi4 τ w) * ωc (shiftPhi4 τ w)) =
          fun τ w => ((1 / 2 : ℝ) * kerrExpWeight b (-1 / 2) w) * ωc (shiftPhi4 τ w) := by
        ext τ w; rw [kerrExpWeight_shiftPhi4]
      rw [hfn]; exact (paramSmooth_const_tau hEhalf_cd).mul psω
    exact mk_jetParamSmoothOnCyl _ hmul hz hz hz
      hz hz hz hz hz hz hz hz hz hz hz hz hz hz hz
  have htr_mode : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      (cylKerrG33_1D b z : ℂ) * c22 z + (cylKerrG22_1D b z : ℂ) * c33 z = 0 := by
    intro z hz
    have hz_abs : |z| < 1 := abs_lt.mpr hz
    have h22_cont : Continuous (fun φ : ℝ => Hc22 (mkVec4 0 1 z φ)) := by
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => Hc22 (mkVec4 0 1 z φ)) =
          fun φ : ℝ => Hc22 (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      rw [hfn]; exact hcd22.continuousOn.comp_continuous hlin fun _ => by
        change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1; simpa [mkVec4, basisVec4_apply] using hz_abs
    have h33_cont : Continuous (fun φ : ℝ => Hc33 (mkVec4 0 1 z φ)) := by
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => Hc33 (mkVec4 0 1 z φ)) =
          fun φ : ℝ => Hc33 (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      rw [hfn]; exact hcd33.continuousOn.comp_continuous hlin fun _ => by
        change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1; simpa [mkVec4, basisVec4_apply] using hz_abs
    have hi22 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc22 (mkVec4 0 1 z φ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp h22_cont)).intervalIntegrable _ _
    have hi33 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc33 (mkVec4 0 1 z φ) : ℂ))
        volume 0 (2 * Real.pi) :=
      ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp h33_cont)).intervalIntegrable _ _
    dsimp only [c22, c33, cylMode1D, azimCoeff]
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi22.const_mul _) (hi33.const_mul _)]
    have hzero : ∀ φ : ℝ,
        (cylKerrG33_1D b z : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc22 (mkVec4 0 1 z φ) : ℂ)) +
          (cylKerrG22_1D b z : ℂ) *
            (Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (Hc33 (mkVec4 0 1 z φ) : ℂ)) = 0 := by
      intro φ
      have ht := htr (mkVec4 0 1 z φ) (by simpa [mkVec4_two] using hz_abs)
      simp only [mkVec4_two] at ht
      have htc : (cylKerrG33_1D b z : ℂ) * (Hc22 (mkVec4 0 1 z φ) : ℂ) +
          (cylKerrG22_1D b z : ℂ) * (Hc33 (mkVec4 0 1 z φ) : ℂ) = 0 := by exact_mod_cast ht
      calc _ = Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
              ((cylKerrG33_1D b z : ℂ) * (Hc22 (mkVec4 0 1 z φ) : ℂ) +
                (cylKerrG22_1D b z : ℂ) * (Hc33 (mkVec4 0 1 z φ) : ℂ)) := by ring
        _ = 0 := by rw [htc, mul_zero]
    simp_rw [hzero]; simp
  have hrun : ∀ (η : ℝ → ℝ) (hη : Continuous η) (δJs_m δJo_m : DoubleNullJetData4),
      JetFieldEqOn cylBand4 δJs_m (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJs₀) →
      JetFieldEqOn cylBand4 δJo_m (avgPhiJet4 η fun τ => shiftPhiJet4 τ δJo₀) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
        let w := mkVec4 0 1 z φ
        cylF2RHS b δJs_m w i + cylF2RHS b δJo_m w i = 0 := by
    intro η hη δJs_m δJo_m havgs havgo z hz φ i
    let w := mkVec4 0 1 z φ
    have hw : w ∈ cylBand4 := by
      change |w 2| < 1; simpa [w, mkVec4_two, abs_lt] using hz
    obtain ⟨hsms, heqs⟩ := genLinStage2_avgPhi_shiftPhi4 isOpen_cylBand4 mapsTo_projH4_cylBand4
      hη hJ_bg (shiftPhiJet4_cylUnitKerrVacJet b) hΩ hg22_pos hdet0
      (-unitKerrKappa b) hδs_ps havgs
    obtain ⟨hsmo, heqo⟩ := genLinStage2_avgPhi_shiftPhi4 isOpen_cylBand4 mapsTo_projH4_cylBand4
      hη hJ_bg (shiftPhiJet4_cylUnitKerrVacJet b) hΩ hg22_pos hdet0
      (-unitKerrKappa b) hδo_ps havgo
    change genLinStage2RHS _ _ w i + genLinStage2RHS _ _ w i = 0
    rw [heqs w hw i, heqo w hw i, ← avgPhi_add hη (hsms i) (hsmo i) hw]
    unfold avgPhi
    have hsh_w : ∀ τ : ℝ, shiftPhi4 τ w = mkVec4 0 1 z (φ - τ) := fun τ => by
      ext j; fin_cases j <;> simp [w, shiftPhi4, mkVec4, basisVec4_apply]
    have hz_sum : ∀ τ : ℝ,
        η τ * (cylF2RHS b δJs₀ (shiftPhi4 τ w) i + cylF2RHS b δJo₀ (shiftPhi4 τ w) i) = 0 := fun τ => by
      rw [hsh_w τ, hf2 z hz (φ - τ) i, mul_zero]
    unfold cylF2RHS at hz_sum
    simp_rw [hz_sum]; simp
  have havgs_re : JetFieldEqOn cylBand4 δJs_re
      (avgPhiJet4 (fun τ => Real.cos ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJs₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨hz0, ?_, ?_, ?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    · dsimp [δJs_re, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev22 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJs_re, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev23 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJs_re, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev33 w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  have havgo_re : JetFieldEqOn cylBand4 δJo_re
      (avgPhiJet4 (fun τ => Real.cos ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJo₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.cos ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    dsimp [δJo_re, avgPhiJet4, shiftPhiJet4, δJo₀, cylQShearOmegaInitJet]
    rw [← (evω w hw).1]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  have havgs_im : JetFieldEqOn cylBand4 δJs_im
      (avgPhiJet4 (fun τ => Real.sin ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJs₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨hz0, ?_, ?_, ?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    · dsimp [δJs_im, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev22 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJs_im, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev23 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
    · dsimp [δJs_im, avgPhiJet4, shiftPhiJet4, δJs₀, cylQShearSym2InitJet]
      rw [← (ev33 w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  have havgo_im : JetFieldEqOn cylBand4 δJo_im
      (avgPhiJet4 (fun τ => Real.sin ((m : ℝ) * τ)) fun τ => shiftPhiJet4 τ δJo₀) := by
    apply mk_jetFieldEqOn; intro w hw
    have hz0 : (0 : ℝ) = avgPhi (fun τ => Real.sin ((m : ℝ) * τ)) (fun _ _ => (0 : ℝ)) w :=
      (avgPhi_zero _ w).symm
    refine ⟨?_, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0, hz0,
      hz0, hz0, hz0, hz0⟩
    dsimp [δJo_im, avgPhiJet4, shiftPhiJet4, δJo₀, cylQShearOmegaInitJet]
    rw [← (evω w hw).2]; unfold avgPhi; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ => by beta_reduce; rw [kerrExpWeight_shiftPhi4]; ring
  exact ⟨re22, im22, re23, im23, re33, im33, reω, imω, htr_mode, fun z hz φ i =>
    ⟨hrun _ (by fun_prop) δJs_re δJo_re havgs_re havgo_re z hz φ i,
     hrun _ (by fun_prop) δJs_im δJo_im havgs_im havgo_im z hz φ i⟩⟩


/-! ##### 6B.2c-3. Exact North/South Uniformized Helicity Formulas and Smooth Pole Factorization on `[-1, 1]` -/

private def cylKerrSdet (b : ℝ) : ℝ :=
  4 / (1 + b ^ 2)

private lemma cylKerrG22_mul_G33 (b : ℝ) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) :
    cylKerrG22_1D b z * cylKerrG33_1D b z = (cylKerrSdet b) ^ 2 := by
  have hb2 : 1 + b ^ 2 ≠ 0 := by positivity
  have h1mz2 : 1 - z ^ 2 ≠ 0 := by nlinarith [hz.1, hz.2]
  have hSig : 1 + b ^ 2 * z ^ 2 ≠ 0 := by positivity
  unfold cylKerrG22_1D cylKerrG33_1D cylKerrSdet
  field_simp [hb2, h1mz2, hSig]

private def cylThetaExp (b : ℝ) (c : Bool) (z : ℝ) : ℝ :=
  Real.exp (thetaSpinCoeff b * poleSign c * z)

private def cylHelicityPrefactor (b : ℝ) (c : Bool) (z : ℝ) : ℝ :=
  (cylThetaExp b c z) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2 /
    (8 * (1 + poleSign c * z) ^ 2 *
      ((1 + poleSign c * z) + (cylThetaExp b c z) ^ 2 * (1 - poleSign c * z)) ^ 2)

private def cylOmegaPrefactor (b : ℝ) (c : Bool) (z : ℝ) : ℝ :=
  -((cylThetaExp b c z) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2 /
    ((1 + poleSign c * z) + (cylThetaExp b c z) ^ 2 * (1 - poleSign c * z)) ^ 4)

private lemma cylHelicity_and_omega_eval (b : ℝ)
    (W₀ : Sym2KillingL) (g₀ : SmoothSphereFn)
    (hW_ch : ∀ (c : Bool) (d e : Fin 3) (q : Pt2),
      let W22 := fun q' => (1 / 2 : ℝ) *
        (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
         planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
      let W23 := planar23OfKilling c (fun a m => (W₀ a m).chart c)
      (W₀ d e).chart c q =
        killingChartOfPlanar c W22 W23 (fun q' => -W22 q') d e q)
    (c : Bool) {z : ℝ} (hz : z ∈ Set.Ioo (-1 : ℝ) 1) (φ : ℝ) :
    let H := unifPullSym2Smooth b W₀
    let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
    let w := mkVec4 0 1 z φ
    let W22 : Pt2 → ℝ := fun q' => (1 / 2 : ℝ) *
      (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
       planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
    let W23 : Pt2 → ℝ := planar23OfKilling c (fun a m => (W₀ a m).chart c)
    let r_c : ℝ := cylThetaExp b c z * cylRho c z
    let p_c : Pt2 := (r_c * Real.cos φ, r_c * Real.sin φ)
    let uH : ℝ := (cylKerrG22_1D b z)⁻¹ * cylPullH22 H true w
    let vH : ℝ := (cylKerrSdet b)⁻¹ * cylPullH23 H true w
    cylPullOmega ω_in true w = cylOmegaPrefactor b c z * g₀.chart c p_c ∧
    (((uH : ℂ) - Complex.I * (vH : ℂ)) / 2 =
      (cylHelicityPrefactor b c z : ℂ) *
        Complex.exp (-2 * (poleSign c : ℂ) * Complex.I * (φ : ℂ)) *
        ((W22 p_c : ℂ) + (poleSign c : ℂ) * Complex.I * (W23 p_c : ℂ))) ∧
    (((uH : ℂ) + Complex.I * (vH : ℂ)) / 2 =
      (cylHelicityPrefactor b c z : ℂ) *
        Complex.exp (2 * (poleSign c : ℂ) * Complex.I * (φ : ℂ)) *
        ((W22 p_c : ℂ) - (poleSign c : ℂ) * Complex.I * (W23 p_c : ℂ))) := by
  intro H ω_in w W22 W23 r_c p_c uH vH
  have hz_abs : |z| < 1 := abs_lt.mpr hz
  have hw_band : |w 2| < 1 := by simpa [w, mkVec4_two] using hz_abs
  obtain ⟨ec22, ec23, _, ecω⟩ := cylPullH_eq_true_on_band H ω_in c hw_band
  let p : Pt2 := ((cylToStereo4 c w) 2, (cylToStereo4 c w) 3)
  set ε := poleSign c with hε_def
  set ρ := cylRho c z with hρ_def
  set E := cylThetaExp b c z with hE_def
  have hε2 : ε ^ 2 = 1 := by cases c <;> simp [hε_def, poleSign]
  have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
  have h1mz2_ne : 1 - z ^ 2 ≠ 0 := h1mz2.ne'
  have hb2_ne : 1 + b ^ 2 ≠ 0 := by positivity
  have hSig_ne : 1 + b ^ 2 * z ^ 2 ≠ 0 := by positivity
  have h1pez_pos : 0 < 1 + ε * z := by cases c <;> simp [hε_def, poleSign] <;> linarith [hz.1, hz.2]
  have h1mez_pos : 0 < 1 - ε * z := by cases c <;> simp [hε_def, poleSign] <;> linarith [hz.1, hz.2]
  have h1pez_ne : 1 + ε * z ≠ 0 := h1pez_pos.ne'
  have h1mez_ne : 1 - ε * z ≠ 0 := h1mez_pos.ne'
  have hE_pos : 0 < E := by unfold E cylThetaExp; exact Real.exp_pos _
  have hE_ne : E ≠ 0 := hE_pos.ne'
  have hden_pos : 0 < (1 + ε * z) + E ^ 2 * (1 - ε * z) := by positivity
  have hden_ne : (1 + ε * z) + E ^ 2 * (1 - ε * z) ≠ 0 := hden_pos.ne'
  have hρ_pos : 0 < ρ := Real.sqrt_pos.mpr (div_pos h1mez_pos h1pez_pos)
  have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
  have hρ_sq : ρ ^ 2 = (1 - ε * z) / (1 + ε * z) :=
    Real.sq_sqrt (div_pos h1mez_pos h1pez_pos).le
  have hp_eq : p = (ρ * Real.cos φ, ρ * Real.sin φ) := rfl
  have hcs := Real.cos_sq_add_sin_sq φ
  have hnorm_p : normSq2 p = ρ ^ 2 := by
    rw [hp_eq]; unfold normSq2; dsimp only; linear_combination (ρ ^ 2) * hcs
  have h1p_ne : 1 + normSq2 p ≠ 0 := one_add_normSq2_ne_zero p
  have hquot_p : (1 - normSq2 p) / (1 + normSq2 p) = ε * z := by
    rw [hnorm_p, hρ_sq]; field_simp [h1pez_ne]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1] <;> ring
  have hexp_p : thetaExpFactor b (normSq2 p) = E := by
    unfold thetaExpFactor E cylThetaExp
    congr 1
    have h1 : thetaSpinCoeff b * (1 - normSq2 p) / (1 + normSq2 p) =
        thetaSpinCoeff b * ((1 - normSq2 p) / (1 + normSq2 p)) := mul_div_assoc _ _ _
    rw [h1, hquot_p]; ring
  have htf_eq : thetaFwd b p = p_c := by
    unfold thetaFwd; rw [hexp_p, hp_eq]; ext <;> (dsimp [p_c, r_c]; ring)
  have hnorm_tf : normSq2 p_c = E ^ 2 * ρ ^ 2 := by
    dsimp [p_c, r_c, normSq2]; linear_combination (E ^ 2 * ρ ^ 2) * hcs
  have hW_p : unitKerrW b p = 1 + b ^ 2 * z ^ 2 := by
    unfold unitKerrW; rw [hquot_p]
    have hez : (ε * z) ^ 2 = z ^ 2 := by linear_combination (z ^ 2) * hε2
    rw [hez]
  have hconf_p : thetaConfFactor b p =
      ((1 + ε * z) + E ^ 2 * (1 - ε * z)) ^ 2 / ((1 + b ^ 2 * z ^ 2) * E ^ 2) := by
    unfold thetaConfFactor
    rw [htf_eq, hnorm_tf, hW_p, hexp_p, hnorm_p, hρ_sq]
    field_simp [h1pez_ne, hSig_ne, hE_ne]
    ring
  have hω_eval : cylPullOmega ω_in true w = cylOmegaPrefactor b c z * g₀.chart c p_c := by
    rw [← ecω]
    unfold cylPullOmega cylOmegaPrefactor
    change ((2 : ℝ) • unifPullScalarSmooth b g₀).chart c p = _
    unfold unifPullScalarSmooth
    simp only [SmoothSphereFn.smul_chart, SmoothSphereFn.mul_chart, thetaPullSmooth_chart]
    change 2 * ((-1 / 2 : ℝ) * (((thetaConfFactor b p)⁻¹ * (thetaConfFactor b p)⁻¹) *
      g₀.chart c (thetaFwd b p))) = _
    rw [htf_eq, hconf_p, ← hε_def, ← hE_def]
    field_simp [hden_ne, hSig_ne, hE_ne]
  -- Planar representation of `H = unifPullSym2Smooth b W₀` at `p`:
  have hH_chart : ∀ (d e : Fin 3),
      (H d e).chart c p =
        let J11 := dThetaFwd11 b p
        let J12 := dThetaFwd12 b p
        let J22 := dThetaFwd22 b p
        killingChartOfPlanar c
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 ^ 2 * W22 p_c + 2 * J11 * J12 * W23 p_c - J12 ^ 2 * W22 p_c))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J11 * J12 * W22 p_c + (J11 * J22 + J12 ^ 2) * W23 p_c - J12 * J22 * W22 p_c))
          (fun _ => (thetaConfFactor b p)⁻¹ *
            (J12 ^ 2 * W22 p_c + 2 * J12 * J22 * W23 p_c - J22 ^ 2 * W22 p_c))
          d e p := by
    intro d e
    have hinv_c : (thetaConfInvSmooth b).chart c p = (thetaConfFactor b p)⁻¹ := rfl
    have hpull_c : ∀ i j : Fin 3, (thetaPullMatSmooth b i j).chart c p = thetaPullMatChart b i j c p :=
      fun _ _ => rfl
    have hW_at : ∀ a m : Fin 3, (W₀ a m).chart c (thetaFwd b p) =
        killingChartOfPlanar c W22 W23 (fun q' => -W22 q') a m (thetaFwd b p) :=
      fun a m => hW_ch c a m (thetaFwd b p)
    have hsum_eq :
        (H d e).chart c p =
          (thetaConfFactor b p)⁻¹ *
            ∑ a : Fin 3, ∑ m : Fin 3,
              thetaPullMatChart b d a c p * thetaPullMatChart b e m c p *
                killingChartOfPlanar c W22 W23 (fun q' => -W22 q') a m (thetaFwd b p) := by
      dsimp [H]; unfold unifPullSym2Smooth
      simp only [SmoothSphereFn.sum_chart, SmoothSphereFn.mul_chart, thetaPullSmooth_chart,
        hinv_c, hpull_c, hW_at]
      simp only [Fin.sum_univ_three]; ring
    rw [hsum_eq, sum_thetaPullMat_killingChartOfPlanar, htf_eq]
    unfold killingChartOfPlanar; dsimp only; ring
  obtain ⟨hH22, hH23, hH33⟩ :
      planar22OfKilling c (fun a d => (H a d).chart c) p =
        (thetaConfFactor b p)⁻¹ *
          ((dThetaFwd11 b p) ^ 2 * W22 p_c + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 p_c -
           (dThetaFwd12 b p) ^ 2 * W22 p_c) ∧
      planar23OfKilling c (fun a d => (H a d).chart c) p =
        (thetaConfFactor b p)⁻¹ *
          (dThetaFwd11 b p * dThetaFwd12 b p * W22 p_c +
           (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 p_c -
           dThetaFwd12 b p * dThetaFwd22 b p * W22 p_c) ∧
      planar33OfKilling c (fun a d => (H a d).chart c) p =
        (thetaConfFactor b p)⁻¹ *
          ((dThetaFwd12 b p) ^ 2 * W22 p_c + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 p_c -
           (dThetaFwd22 b p) ^ 2 * W22 p_c) := by
    have hp := planarOfKilling_killingChartOfPlanar c
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd11 b p) ^ 2 * W22 p_c + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 p_c -
         (dThetaFwd12 b p) ^ 2 * W22 p_c))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        (dThetaFwd11 b p * dThetaFwd12 b p * W22 p_c +
         (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 p_c -
         dThetaFwd12 b p * dThetaFwd22 b p * W22 p_c))
      (fun _ => (thetaConfFactor b p)⁻¹ *
        ((dThetaFwd12 b p) ^ 2 * W22 p_c + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 p_c -
         (dThetaFwd22 b p) ^ 2 * W22 p_c)) p
    unfold planar22OfKilling planar23OfKilling planar33OfKilling at hp ⊢
    simp_rw [hH_chart _ _]
    exact hp
  -- Composite Jacobian `(D Θ_b(p)) · (D cylToStereo4_c(w))`:
  have hdr_eq : cylDrho c z = -ε * ρ / (1 - z ^ 2) := by
    unfold cylDrho
    rw [← hε_def, ← hρ_def]
    apply eq_of_sub_eq_zero
    field_simp [h1pez_ne, hρ_ne, h1mz2_ne]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1] <;> ring
  let α_z : ℝ := -ε * (1 + b ^ 2 * z ^ 2) / ((1 + b ^ 2) * (1 - z ^ 2))
  have hM11 : dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w =
      α_z * (E * ρ) * Real.cos φ := by
    unfold dThetaFwd11 dThetaFwd12 dThetaFwdCoeff cylJac22 cylJac32
    simp only [w, mkVec4_two, mkVec4_three]
    rw [hexp_p, hnorm_p, hdr_eq, hp_eq]
    dsimp only [α_z]
    have h1pr2 : 1 + ρ ^ 2 ≠ 0 := by positivity
    field_simp [hb2_ne, h1mz2_ne, h1pr2]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1]
    · linear_combination (4 * Real.cos φ * b ^ 2 * (1 - z ^ 2)) * hcs
    · linear_combination (-4 * Real.cos φ * b ^ 2 * (1 - z ^ 2)) * hcs
  have hM21 : dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w =
      α_z * (E * ρ) * Real.sin φ := by
    unfold dThetaFwd12 dThetaFwd22 dThetaFwdCoeff cylJac22 cylJac32
    simp only [w, mkVec4_two, mkVec4_three]
    rw [hexp_p, hnorm_p, hdr_eq, hp_eq]
    dsimp only [α_z]
    have h1pr2 : 1 + ρ ^ 2 ≠ 0 := by positivity
    field_simp [hb2_ne, h1mz2_ne, h1pr2]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1]
    · linear_combination (4 * Real.sin φ * b ^ 2 * (1 - z ^ 2)) * hcs
    · linear_combination (-4 * Real.sin φ * b ^ 2 * (1 - z ^ 2)) * hcs
  have hM12 : dThetaFwd11 b p * cylJac23 c w + dThetaFwd12 b p * cylJac33 c w =
      -(E * ρ) * Real.sin φ := by
    unfold dThetaFwd11 dThetaFwd12 cylJac23 cylJac33
    simp only [w, mkVec4_two, mkVec4_three]
    rw [hexp_p, ← hρ_def, hp_eq]; dsimp only; ring
  have hM22 : dThetaFwd12 b p * cylJac23 c w + dThetaFwd22 b p * cylJac33 c w =
      (E * ρ) * Real.cos φ := by
    unfold dThetaFwd12 dThetaFwd22 cylJac23 cylJac33
    simp only [w, mkVec4_two, mkVec4_three]
    rw [hexp_p, ← hρ_def, hp_eq]; dsimp only; ring
  have huH_eq : uH = 2 * cylHelicityPrefactor b c z *
      ((Real.cos φ ^ 2 - Real.sin φ ^ 2) * W22 p_c + 2 * Real.cos φ * Real.sin φ * W23 p_c) := by
    dsimp only [uH]
    rw [← ec22]
    unfold cylPullH22 cylPullSym22
    change (cylKerrG22_1D b z)⁻¹ *
      ((cylJac22 c w) ^ 2 * planar22OfKilling c (fun a d => (H a d).chart c) p +
        2 * cylJac22 c w * cylJac32 c w * planar23OfKilling c (fun a d => (H a d).chart c) p +
        (cylJac32 c w) ^ 2 * planar33OfKilling c (fun a d => (H a d).chart c) p) = _
    rw [hH22, hH23, hH33]
    have hfac :
        (cylJac22 c w) ^ 2 *
          ((thetaConfFactor b p)⁻¹ *
            ((dThetaFwd11 b p) ^ 2 * W22 p_c + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 p_c -
             (dThetaFwd12 b p) ^ 2 * W22 p_c)) +
        2 * cylJac22 c w * cylJac32 c w *
          ((thetaConfFactor b p)⁻¹ *
            (dThetaFwd11 b p * dThetaFwd12 b p * W22 p_c +
             (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 p_c -
             dThetaFwd12 b p * dThetaFwd22 b p * W22 p_c)) +
        (cylJac32 c w) ^ 2 *
          ((thetaConfFactor b p)⁻¹ *
            ((dThetaFwd12 b p) ^ 2 * W22 p_c + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 p_c -
             (dThetaFwd22 b p) ^ 2 * W22 p_c)) =
        (thetaConfFactor b p)⁻¹ *
          (((dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w) ^ 2 -
            (dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w) ^ 2) * W22 p_c +
           2 * (dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w) *
             (dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w) * W23 p_c) := by ring
    rw [hfac, hM11, hM21, hconf_p]
    unfold cylKerrG22_1D cylHelicityPrefactor
    dsimp only [α_z]
    rw [← hε_def, ← hE_def]
    have h1m_fac : 1 - z ^ 2 = (1 + ε * z) * (1 - ε * z) := by linear_combination (z ^ 2) * hε2
    field_simp [hSig_ne, hb2_ne, h1mz2_ne, hden_ne, h1pez_ne, hE_ne]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rw [h1m_fac, hε2]
    ring
  have hvH_eq : vH = 2 * ε * cylHelicityPrefactor b c z *
      (2 * Real.cos φ * Real.sin φ * W22 p_c - (Real.cos φ ^ 2 - Real.sin φ ^ 2) * W23 p_c) := by
    dsimp only [vH]
    rw [← ec23]
    unfold cylPullH23 cylPullSym23
    change (cylKerrSdet b)⁻¹ *
      (cylJac22 c w * cylJac23 c w * planar22OfKilling c (fun a d => (H a d).chart c) p +
        (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
          planar23OfKilling c (fun a d => (H a d).chart c) p +
        cylJac32 c w * cylJac33 c w * planar33OfKilling c (fun a d => (H a d).chart c) p) = _
    rw [hH22, hH23, hH33]
    have hfac :
        cylJac22 c w * cylJac23 c w *
          ((thetaConfFactor b p)⁻¹ *
            ((dThetaFwd11 b p) ^ 2 * W22 p_c + 2 * dThetaFwd11 b p * dThetaFwd12 b p * W23 p_c -
             (dThetaFwd12 b p) ^ 2 * W22 p_c)) +
        (cylJac22 c w * cylJac33 c w + cylJac23 c w * cylJac32 c w) *
          ((thetaConfFactor b p)⁻¹ *
            (dThetaFwd11 b p * dThetaFwd12 b p * W22 p_c +
             (dThetaFwd11 b p * dThetaFwd22 b p + (dThetaFwd12 b p) ^ 2) * W23 p_c -
             dThetaFwd12 b p * dThetaFwd22 b p * W22 p_c)) +
        cylJac32 c w * cylJac33 c w *
          ((thetaConfFactor b p)⁻¹ *
            ((dThetaFwd12 b p) ^ 2 * W22 p_c + 2 * dThetaFwd12 b p * dThetaFwd22 b p * W23 p_c -
             (dThetaFwd22 b p) ^ 2 * W22 p_c)) =
        (thetaConfFactor b p)⁻¹ *
          (((dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w) *
              (dThetaFwd11 b p * cylJac23 c w + dThetaFwd12 b p * cylJac33 c w) -
            (dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w) *
              (dThetaFwd12 b p * cylJac23 c w + dThetaFwd22 b p * cylJac33 c w)) * W22 p_c +
           ((dThetaFwd11 b p * cylJac22 c w + dThetaFwd12 b p * cylJac32 c w) *
              (dThetaFwd12 b p * cylJac23 c w + dThetaFwd22 b p * cylJac33 c w) +
            (dThetaFwd12 b p * cylJac22 c w + dThetaFwd22 b p * cylJac32 c w) *
              (dThetaFwd11 b p * cylJac23 c w + dThetaFwd12 b p * cylJac33 c w)) * W23 p_c) := by
      ring
    rw [hfac, hM11, hM21, hM12, hM22, hconf_p]
    unfold cylKerrSdet cylHelicityPrefactor
    dsimp only [α_z]
    rw [← hε_def, ← hE_def]
    have h1m_fac : 1 - z ^ 2 = (1 + ε * z) * (1 - ε * z) := by linear_combination (z ^ 2) * hε2
    field_simp [hSig_ne, hb2_ne, h1mz2_ne, hden_ne, h1pez_ne, hE_ne]
    rw [hρ_sq]
    field_simp [h1pez_ne]
    rw [h1m_fac]
    ring
  have hexp_pm : ∀ s : ℝ, s ^ 2 = 1 →
      Complex.exp ((2 * (s : ℂ)) * Complex.I * (φ : ℂ)) =
        ((Real.cos φ ^ 2 - Real.sin φ ^ 2 : ℝ) : ℂ) +
          (s : ℂ) * Complex.I * ((2 * Real.cos φ * Real.sin φ : ℝ) : ℂ) := by
    intro s hs2
    have h1 : (2 * (s : ℂ)) * Complex.I * (φ : ℂ) = (((2 * s * φ : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1]
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_mul, sub_zero, add_zero]
      rcases sq_eq_one_iff.mp hs2 with rfl | rfl
      · rw [mul_one, Real.cos_two_mul]; linear_combination Real.cos_sq_add_sin_sq φ
      · have hneg : 2 * (-1 : ℝ) * φ = -(2 * φ) := by ring
        rw [hneg, Real.cos_neg, Real.cos_two_mul]; linear_combination Real.cos_sq_add_sin_sq φ
    · rw [Complex.exp_ofReal_mul_I_im]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, one_mul, zero_mul, add_zero]
      rcases sq_eq_one_iff.mp hs2 with rfl | rfl
      · rw [mul_one, Real.sin_two_mul]; ring
      · have hneg : 2 * (-1 : ℝ) * φ = -(2 * φ) := by ring
        rw [hneg, Real.sin_neg, Real.sin_two_mul]; ring
  have hexp_neg : Complex.exp (-2 * (ε : ℂ) * Complex.I * (φ : ℂ)) =
      ((Real.cos φ ^ 2 - Real.sin φ ^ 2 : ℝ) : ℂ) -
        (ε : ℂ) * Complex.I * ((2 * Real.cos φ * Real.sin φ : ℝ) : ℂ) := by
    have he := hexp_pm (-ε) (by rw [neg_sq]; exact hε2)
    have hlhs : (2 * ((-ε : ℝ) : ℂ)) * Complex.I * (φ : ℂ) =
        -2 * (ε : ℂ) * Complex.I * (φ : ℂ) := by push_cast; ring
    rw [← hlhs, he]; push_cast; ring
  have hexp_pos : Complex.exp (2 * (ε : ℂ) * Complex.I * (φ : ℂ)) =
      ((Real.cos φ ^ 2 - Real.sin φ ^ 2 : ℝ) : ℂ) +
        (ε : ℂ) * Complex.I * ((2 * Real.cos φ * Real.sin φ : ℝ) : ℂ) :=
    hexp_pm ε hε2
  refine ⟨hω_eval, ?_, ?_⟩
  · rw [huH_eq, hvH_eq, hexp_neg]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1] <;>
      (apply Complex.ext <;> simp <;> ring)
  · rw [huH_eq, hvH_eq, hexp_pos]
    rcases sq_eq_one_iff.mp hε2 with hε1 | hε1 <;> rw [hε1] <;>
      (apply Complex.ext <;> simp <;> ring)


private lemma contDiff_int01_mul {η g : ℝ → ℝ}
    (hη : Continuous η) (hg : ContDiff ℝ smoothOrder g) :
    ContDiff ℝ smoothOrder (fun r : ℝ => ∫ t in (0 : ℝ)..1, η t * g (t * r)) := by
  have h2pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  let c : ℝ := (2 * Real.pi)⁻¹
  have hc_ne : c ≠ 0 := inv_ne_zero h2pi_ne
  let η' : ℝ → ℝ := fun τ => η (τ * c)
  have hη'_cont : Continuous η' := hη.comp (continuous_id.mul continuous_const)
  let F : ℝ → Vec4 → ℝ := fun τ w => g ((τ * c) * w 0)
  have hF_ps : ParamSmoothOnCyl Set.univ F := by
    have harg : ContDiff ℝ smoothOrder (fun q : Pt2 × Vec4 => (q.1.1 * c) * q.2 0) :=
      ((contDiff_fst.comp contDiff_fst).mul contDiff_const).mul
        ((coordCLM4 0).contDiff.comp contDiff_snd)
    exact (hg.comp harg).contDiffOn
  have havg_cd : ContDiff ℝ smoothOrder (avgPhi η' F) :=
    contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hη'_cont hF_ps)
  let emb : ℝ → Vec4 := fun r => r • basisVec4 0
  have hemb_cd : ContDiff ℝ smoothOrder emb := contDiff_id.smul contDiff_const
  have hfn : (fun r : ℝ => ∫ t in (0 : ℝ)..1, η t * g (t * r)) =
      fun r : ℝ => c * avgPhi η' F (emb r) := by
    ext r
    have hc_int := intervalIntegral.integral_comp_mul_right
      (fun t : ℝ => η t * g (t * r)) (a := 0) (b := 2 * Real.pi) hc_ne
    have ha : (0 : ℝ) * c = 0 := zero_mul c
    have hb : (2 * Real.pi) * c = 1 := mul_inv_cancel₀ h2pi_ne
    rw [ha, hb, smul_eq_mul] at hc_int
    have hmul : ∀ I : ℝ, I = c * (c⁻¹ * I) := fun I => by field_simp [hc_ne]
    rw [hmul (∫ t in (0 : ℝ)..1, η t * g (t * r)), ← hc_int]
    congr 1
    unfold avgPhi
    refine intervalIntegral.integral_congr fun τ _ => ?_
    simp [η', F, emb, basisVec4_apply]
  rw [hfn]
  exact contDiff_const.mul (havg_cd.comp hemb_cd)

private def polarFourier (n : ℤ) (A B : Pt2 → ℝ) (r : ℝ) : ℂ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
      ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
        Complex.I * (B (r * Real.cos φ, r * Real.sin φ) : ℂ))

private lemma polarFourier_cd_and_deriv (n : ℤ) {A B : Pt2 → ℝ}
    (hA : ContDiff ℝ smoothOrder A) (hB : ContDiff ℝ smoothOrder B) :
    ContDiff ℝ smoothOrder (fun r => (polarFourier n A B r).re) ∧
    ContDiff ℝ smoothOrder (fun r => (polarFourier n A B r).im) ∧
    ∀ r : ℝ,
      HasDerivAt (polarFourier n A B)
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
            (((Real.cos φ * pderivX A (r * Real.cos φ, r * Real.sin φ) +
                Real.sin φ * pderivY A (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ) +
              Complex.I *
                ((Real.cos φ * pderivX B (r * Real.cos φ, r * Real.sin φ) +
                  Real.sin φ * pderivY B (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ))) r := by
  let FA : ℝ → Vec4 → ℝ := fun φ w => A (w 0 * Real.cos φ, w 0 * Real.sin φ)
  let FB : ℝ → Vec4 → ℝ := fun φ w => B (w 0 * Real.cos φ, w 0 * Real.sin φ)
  have hps : ∀ {G : Pt2 → ℝ}, ContDiff ℝ smoothOrder G →
      ParamSmoothOnCyl Set.univ (fun φ w => G (w 0 * Real.cos φ, w 0 * Real.sin φ)) := by
    intro G hG
    have hpt : ContDiff ℝ smoothOrder
        (fun q : Pt2 × Vec4 => (q.2 0 * Real.cos q.1.1, q.2 0 * Real.sin q.1.1)) :=
      (((coordCLM4 0).contDiff.comp contDiff_snd).mul
        (Real.contDiff_cos.comp (contDiff_fst.comp contDiff_fst))).prodMk
        (((coordCLM4 0).contDiff.comp contDiff_snd).mul
          (Real.contDiff_sin.comp (contDiff_fst.comp contDiff_fst)))
    exact (hG.comp hpt).contDiffOn
  have hFA_ps := hps hA
  have hFB_ps := hps hB
  let ηc : ℝ → ℝ := fun φ => Real.cos ((n : ℝ) * φ)
  let ηs : ℝ → ℝ := fun φ => Real.sin ((n : ℝ) * φ)
  have hηc : Continuous ηc := by fun_prop
  have hηs : Continuous ηs := by fun_prop
  let emb : ℝ → Vec4 := fun r => r • basisVec4 0
  have hemb_cd : ContDiff ℝ smoothOrder emb := contDiff_id.smul contDiff_const
  have hemb0 : ∀ r : ℝ, (emb r) 0 = r := fun r => by simp [emb, basisVec4_apply]
  have hpderiv_pt : ∀ {G : Pt2 → ℝ}, ContDiff ℝ smoothOrder G → ∀ (φ r : ℝ),
      pderiv4 0 (fun w : Vec4 => G (w 0 * Real.cos φ, w 0 * Real.sin φ)) (emb r) =
        Real.cos φ * pderivX G (r * Real.cos φ, r * Real.sin φ) +
          Real.sin φ * pderivY G (r * Real.cos φ, r * Real.sin φ) := by
    intro G hG φ r
    have hdG : DifferentiableAt ℝ G (r * Real.cos φ, r * Real.sin φ) :=
      (hG.differentiable (by simp [smoothOrder])).differentiableAt
    let L : Vec4 →L[ℝ] Pt2 :=
      ((Real.cos φ) • coordCLM4 0).prod ((Real.sin φ) • coordCLM4 0)
    have hL : HasFDerivAt (fun w : Vec4 => (w 0 * Real.cos φ, w 0 * Real.sin φ)) L (emb r) := by
      have h1 : HasFDerivAt (fun w : Vec4 => w 0 * Real.cos φ) ((Real.cos φ) • coordCLM4 0) (emb r) := by
        have h0 := (coordCLM4 0).hasFDerivAt (x := emb r)
        simpa [mul_comm] using h0.const_mul (Real.cos φ)
      have h2 : HasFDerivAt (fun w : Vec4 => w 0 * Real.sin φ) ((Real.sin φ) • coordCLM4 0) (emb r) := by
        have h0 := (coordCLM4 0).hasFDerivAt (x := emb r)
        simpa [mul_comm] using h0.const_mul (Real.sin φ)
      exact h1.prodMk h2
    have hpt_eq : ((emb r) 0 * Real.cos φ, (emb r) 0 * Real.sin φ) =
        (r * Real.cos φ, r * Real.sin φ) := by rw [hemb0]
    have hdG' : DifferentiableAt ℝ G ((emb r) 0 * Real.cos φ, (emb r) 0 * Real.sin φ) := by
      rwa [hpt_eq]
    have hcomp : HasFDerivAt (fun w : Vec4 => G (w 0 * Real.cos φ, w 0 * Real.sin φ))
        ((fderiv ℝ G ((emb r) 0 * Real.cos φ, (emb r) 0 * Real.sin φ)).comp L) (emb r) :=
      hdG'.hasFDerivAt.comp (emb r) hL
    unfold pderiv4
    rw [hcomp.fderiv]
    change fderiv ℝ G ((emb r) 0 * Real.cos φ, (emb r) 0 * Real.sin φ) (L (basisVec4 0)) = _
    rw [hpt_eq, fderiv_pt2_apply]
    have hLb : L (basisVec4 0) = (Real.cos φ, Real.sin φ) := by
      ext <;> simp [L, coordCLM4_apply, basisVec4_apply]
    rw [hLb]
  have hint_exp : ∀ (r : ℝ) (fA fB : ℝ → ℝ),
      Continuous fA → Continuous fB →
      IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((fA φ : ℂ) + Complex.I * (fB φ : ℂ)))
        volume 0 (2 * Real.pi) := fun _ _ _ hcA hcB =>
    ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
      ((Complex.continuous_ofReal.comp hcA).add
        (continuous_const.mul (Complex.continuous_ofReal.comp hcB)))).intervalIntegrable _ _
  have hexp_re_im : ∀ (φ a b : ℝ),
      (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ))).re =
        ηc φ * a + ηs φ * b ∧
      (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) * ((a : ℂ) + Complex.I * (b : ℂ))).im =
        ηc φ * b - ηs φ * a := by
    intro φ a b
    have h1 : -Complex.I * (n : ℂ) * (φ : ℂ) = (((-(n : ℝ) * φ : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [h1]
    have hc : Real.cos (-(n : ℝ) * φ) = ηc φ := by
      have hn : -(n : ℝ) * φ = -((n : ℝ) * φ) := by ring
      rw [hn, Real.cos_neg]
    have hs : Real.sin (-(n : ℝ) * φ) = -ηs φ := by
      have hn : -(n : ℝ) * φ = -((n : ℝ) * φ) := by ring
      rw [hn, Real.sin_neg]
    constructor
    · rw [Complex.mul_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs]
      simp
    · rw [Complex.mul_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs]
      simp; ring
  have hre_eq : ∀ r : ℝ,
      (polarFourier n A B r).re = avgPhi ηc FA (emb r) + avgPhi ηs FB (emb r) := by
    intro r
    unfold polarFourier
    have hcA : Continuous (fun φ : ℝ => A (r * Real.cos φ, r * Real.sin φ)) :=
      hA.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin))
    have hcB : Continuous (fun φ : ℝ => B (r * Real.cos φ, r * Real.sin φ)) :=
      hB.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin))
    have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hint_exp r _ _ hcA hcB)
    dsimp [Complex.reCLM_apply] at hcomm
    rw [← hcomm]
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
            Complex.I * (B (r * Real.cos φ, r * Real.sin φ) : ℂ))).re) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (ηc φ * FA φ (emb r) + ηs φ * FB φ (emb r)) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp [FA, FB]; rw [hemb0]; exact (hexp_re_im φ _ _).1
    rw [h1]
    exact intervalIntegral.integral_add
      (paramSmooth_integrable hηc hFA_ps trivial)
      (paramSmooth_integrable hηs hFB_ps trivial)
  have him_eq : ∀ r : ℝ,
      (polarFourier n A B r).im = avgPhi ηc FB (emb r) - avgPhi ηs FA (emb r) := by
    intro r
    unfold polarFourier
    have hcA : Continuous (fun φ : ℝ => A (r * Real.cos φ, r * Real.sin φ)) :=
      hA.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin))
    have hcB : Continuous (fun φ : ℝ => B (r * Real.cos φ, r * Real.sin φ)) :=
      hB.continuous.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin))
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hint_exp r _ _ hcA hcB)
    dsimp [Complex.imCLM_apply] at hcomm
    rw [← hcomm]
    have h1 : (∫ φ in (0 : ℝ)..(2 * Real.pi),
        (Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
            Complex.I * (B (r * Real.cos φ, r * Real.sin φ) : ℂ))).im) =
        ∫ φ in (0 : ℝ)..(2 * Real.pi),
          (ηc φ * FB φ (emb r) - ηs φ * FA φ (emb r)) := by
      refine intervalIntegral.integral_congr fun φ _ => ?_
      dsimp [FA, FB]; rw [hemb0]; exact (hexp_re_im φ _ _).2
    rw [h1]
    exact intervalIntegral.integral_sub
      (paramSmooth_integrable hηc hFB_ps trivial)
      (paramSmooth_integrable hηs hFA_ps trivial)
  have hcA_avg := (contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hηc hFA_ps)).comp hemb_cd
  have hsB_avg := (contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hηs hFB_ps)).comp hemb_cd
  have hcB_avg := (contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hηc hFB_ps)).comp hemb_cd
  have hsA_avg := (contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hηs hFA_ps)).comp hemb_cd
  have hre_cd : ContDiff ℝ smoothOrder (fun r => (polarFourier n A B r).re) := by
    rw [show (fun r => (polarFourier n A B r).re) = _ from funext hre_eq]
    exact hcA_avg.add hsB_avg
  have him_cd : ContDiff ℝ smoothOrder (fun r => (polarFourier n A B r).im) := by
    rw [show (fun r => (polarFourier n A B r).im) = _ from funext him_eq]
    exact hcB_avg.sub hsA_avg
  refine ⟨hre_cd, him_cd, fun r => ?_⟩
  have havg_hd : ∀ (η : ℝ → ℝ) (hη : Continuous η) (F : ℝ → Vec4 → ℝ) (hF : ParamSmoothOnCyl Set.univ F),
      HasDerivAt (fun x : ℝ => avgPhi η F (emb x))
        (avgPhi η (fun φ => pderiv4 0 (F φ)) (emb r)) r := by
    intro η hη F hF
    have hcd_F : ContDiff ℝ smoothOrder (avgPhi η F) :=
      contDiffOn_univ.mp (contDiffOn_avgPhi isOpen_univ hη hF)
    have hd_F : DifferentiableAt ℝ (avgPhi η F) (emb r) :=
      (hcd_F.differentiable (by simp [smoothOrder])).differentiableAt
    have hemb_hd : HasDerivAt emb (basisVec4 0) r := by
      simpa [one_smul] using (hasDerivAt_id r).smul_const (basisVec4 0)
    have hc := hd_F.hasFDerivAt.comp_hasDerivAt r hemb_hd
    rwa [show fderiv ℝ (avgPhi η F) (emb r) (basisVec4 0) = pderiv4 0 (avgPhi η F) (emb r) from rfl,
         pderiv4_avgPhi_eqOn isOpen_univ hη hF 0 (Set.mem_univ _)] at hc
  have hd_re : HasDerivAt (fun x : ℝ => (polarFourier n A B x).re)
      (avgPhi ηc (fun φ => pderiv4 0 (FA φ)) (emb r) +
        avgPhi ηs (fun φ => pderiv4 0 (FB φ)) (emb r)) r := by
    rw [show (fun x => (polarFourier n A B x).re) = _ from funext hre_eq]
    exact (havg_hd ηc hηc FA hFA_ps).add (havg_hd ηs hηs FB hFB_ps)
  have hd_im : HasDerivAt (fun x : ℝ => (polarFourier n A B x).im)
      (avgPhi ηc (fun φ => pderiv4 0 (FB φ)) (emb r) -
        avgPhi ηs (fun φ => pderiv4 0 (FA φ)) (emb r)) r := by
    rw [show (fun x => (polarFourier n A B x).im) = _ from funext him_eq]
    exact (havg_hd ηc hηc FB hFB_ps).sub (havg_hd ηs hηs FA hFA_ps)
  have hfn_c : polarFourier n A B =
      fun x : ℝ => ((polarFourier n A B x).re : ℂ) + ((polarFourier n A B x).im : ℂ) * Complex.I :=
    funext fun x => (Complex.re_add_im _).symm
  have hd_c : HasDerivAt
      (fun x : ℝ => ((polarFourier n A B x).re : ℂ) + ((polarFourier n A B x).im : ℂ) * Complex.I)
      (((avgPhi ηc (fun φ => pderiv4 0 (FA φ)) (emb r) +
          avgPhi ηs (fun φ => pderiv4 0 (FB φ)) (emb r) : ℝ) : ℂ) +
        ((avgPhi ηc (fun φ => pderiv4 0 (FB φ)) (emb r) -
          avgPhi ηs (fun φ => pderiv4 0 (FA φ)) (emb r) : ℝ) : ℂ) * Complex.I) r :=
    (hd_re.ofReal_comp).add ((hd_im.ofReal_comp).mul_const Complex.I)
  rw [← hfn_c] at hd_c
  refine hd_c.congr_deriv ?_
  have hc_dA : Continuous (fun φ : ℝ =>
      Real.cos φ * pderivX A (r * Real.cos φ, r * Real.sin φ) +
        Real.sin φ * pderivY A (r * Real.cos φ, r * Real.sin φ)) :=
    (Real.continuous_cos.mul ((contDiff_smooth_pderivX hA).continuous.comp
      ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)))).add
    (Real.continuous_sin.mul ((contDiff_smooth_pderivY hA).continuous.comp
      ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin))))
  have hc_dB : Continuous (fun φ : ℝ =>
      Real.cos φ * pderivX B (r * Real.cos φ, r * Real.sin φ) +
        Real.sin φ * pderivY B (r * Real.cos φ, r * Real.sin φ)) :=
    (Real.continuous_cos.mul ((contDiff_smooth_pderivX hB).continuous.comp
      ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)))).add
    (Real.continuous_sin.mul ((contDiff_smooth_pderivY hB).continuous.comp
      ((continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin))))
  have hint_rhs := hint_exp r _ _ hc_dA hc_dB
  have hcomm_re := Complex.reCLM.intervalIntegral_comp_comm hint_rhs
  have hcomm_im := Complex.imCLM.intervalIntegral_comp_comm hint_rhs
  dsimp [Complex.reCLM_apply] at hcomm_re
  dsimp [Complex.imCLM_apply] at hcomm_im
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, sub_zero, add_zero]
    unfold avgPhi
    rw [← hcomm_re,
        ← intervalIntegral.integral_add
          (paramSmooth_integrable hηc (paramSmooth_pderiv4 isOpen_univ 0 hFA_ps) trivial)
          (paramSmooth_integrable hηs (paramSmooth_pderiv4 isOpen_univ 0 hFB_ps) trivial)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [(hexp_re_im φ _ _).1, hpderiv_pt hA φ r, hpderiv_pt hB φ r]
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, zero_mul, add_zero, zero_add]
    unfold avgPhi
    rw [← hcomm_im,
        ← intervalIntegral.integral_sub
          (paramSmooth_integrable hηc (paramSmooth_pderiv4 isOpen_univ 0 hFB_ps) trivial)
          (paramSmooth_integrable hηs (paramSmooth_pderiv4 isOpen_univ 0 hFA_ps) trivial)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    rw [(hexp_re_im φ _ _).2, hpderiv_pt hA φ r, hpderiv_pt hB φ r]

private lemma polarFourier_succ (m : ℕ) {A B : Pt2 → ℝ}
    (hA : ContDiff ℝ smoothOrder A) (hB : ContDiff ℝ smoothOrder B) (r : ℝ) :
    let A' : Pt2 → ℝ := fun p => pderivX A p + pderivY B p
    let B' : Pt2 → ℝ := fun p => pderivX B p - pderivY A p
    polarFourier ((m + 1 : ℕ) : ℤ) A B r =
      (r : ℂ) * ∫ t in (0 : ℝ)..1,
        (t : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r) := by
  intro A' B'
  let n : ℤ := ((m + 1 : ℕ) : ℤ)
  have hA' : ContDiff ℝ smoothOrder A' :=
    (contDiff_smooth_pderivX hA).add (contDiff_smooth_pderivY hB)
  have hB' : ContDiff ℝ smoothOrder B' :=
    (contDiff_smooth_pderivX hB).sub (contDiff_smooth_pderivY hA)
  obtain ⟨hre_cd, him_cd, hderiv⟩ := polarFourier_cd_and_deriv n hA hB
  obtain ⟨hre'_cd, him'_cd, _⟩ := polarFourier_cd_and_deriv (m : ℤ) hA' hB'
  -- Step 1: `r * Φ_n'(s) + n * Φ_n(s) = s * Φ_m(A', B')(s)` for all `s : ℝ`:
  have hode : ∀ s : ℝ,
      HasDerivAt (fun x : ℝ => (x : ℂ) ^ (m + 1) * polarFourier n A B x)
        ((s : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' s) s := by
    intro s
    -- Periodic FTC in `φ` on `[0, 2π]`:
    let hφ : ℝ → ℂ := fun φ =>
      Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
        ((A (s * Real.cos φ, s * Real.sin φ) : ℂ) +
          Complex.I * (B (s * Real.cos φ, s * Real.sin φ) : ℂ))
    let hφ' : ℝ → ℂ := fun φ =>
      (-Complex.I * (n : ℂ)) * hφ φ +
        (s : ℂ) * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          (((-Real.sin φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
              Real.cos φ * pderivY A (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) +
            Complex.I *
              ((-Real.sin φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
                Real.cos φ * pderivY B (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ))
    have hhφ_deriv : ∀ φ : ℝ, HasDerivAt hφ (hφ' φ) φ := by
      intro φ
      have hex : HasDerivAt (fun ψ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (ψ : ℂ)))
          ((-Complex.I * (n : ℂ)) * Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))) φ := by
        have hlin : HasDerivAt (fun ψ : ℝ => -Complex.I * (n : ℂ) * (ψ : ℂ))
            (-Complex.I * (n : ℂ)) φ := by
          simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (-Complex.I * (n : ℂ))
        simpa [mul_comm] using hlin.cexp
      have hpt_hd : HasDerivAt (fun ψ : ℝ => (s * Real.cos ψ, s * Real.sin ψ))
          (-s * Real.sin φ, s * Real.cos φ) φ := by
        have h1 : HasDerivAt (fun ψ : ℝ => s * Real.cos ψ) (-s * Real.sin φ) φ := by
          simpa [mul_neg, neg_mul] using (Real.hasDerivAt_cos φ).const_mul s
        have h2 : HasDerivAt (fun ψ : ℝ => s * Real.sin ψ) (s * Real.cos φ) φ :=
          (Real.hasDerivAt_sin φ).const_mul s
        exact h1.prodMk h2
      have hG_hd : ∀ {G : Pt2 → ℝ}, ContDiff ℝ smoothOrder G →
          HasDerivAt (fun ψ : ℝ => (G (s * Real.cos ψ, s * Real.sin ψ) : ℂ))
            (((-Real.sin φ * pderivX G (s * Real.cos φ, s * Real.sin φ) +
                Real.cos φ * pderivY G (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) * (s : ℂ)) φ := by
        intro G hG
        have hdG : DifferentiableAt ℝ G (s * Real.cos φ, s * Real.sin φ) :=
          (hG.differentiable (by simp [smoothOrder])).differentiableAt
        have hc := (hdG.hasFDerivAt.comp_hasDerivAt φ hpt_hd).ofReal_comp
        refine hc.congr_deriv ?_
        rw [fderiv_pt2_apply]; dsimp only; push_cast; ring
      have hAB : HasDerivAt
          (fun ψ : ℝ => (A (s * Real.cos ψ, s * Real.sin ψ) : ℂ) +
            Complex.I * (B (s * Real.cos ψ, s * Real.sin ψ) : ℂ))
          (((-Real.sin φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
              Real.cos φ * pderivY A (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) * (s : ℂ) +
            Complex.I *
              (((-Real.sin φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
                  Real.cos φ * pderivY B (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) * (s : ℂ))) φ :=
        (hG_hd hA).add ((hG_hd hB).const_mul Complex.I)
      refine (hex.mul hAB).congr_deriv ?_
      dsimp only [hφ, hφ']; ring
    have hhφ'_cont : Continuous hφ' := by
      have hc_pt : Continuous (fun φ : ℝ => (s * Real.cos φ, s * Real.sin φ)) :=
        (continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)
      have hc_exp : Continuous (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))) :=
        Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
      have hc_hφ : Continuous hφ :=
        hc_exp.mul ((Complex.continuous_ofReal.comp (hA.continuous.comp hc_pt)).add
          (continuous_const.mul (Complex.continuous_ofReal.comp (hB.continuous.comp hc_pt))))
      have hc_dA : Continuous (fun φ : ℝ =>
          -Real.sin φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
            Real.cos φ * pderivY A (s * Real.cos φ, s * Real.sin φ)) :=
        (Real.continuous_sin.neg.mul ((contDiff_smooth_pderivX hA).continuous.comp hc_pt)).add
          (Real.continuous_cos.mul ((contDiff_smooth_pderivY hA).continuous.comp hc_pt))
      have hc_dB : Continuous (fun φ : ℝ =>
          -Real.sin φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
            Real.cos φ * pderivY B (s * Real.cos φ, s * Real.sin φ)) :=
        (Real.continuous_sin.neg.mul ((contDiff_smooth_pderivX hB).continuous.comp hc_pt)).add
          (Real.continuous_cos.mul ((contDiff_smooth_pderivY hB).continuous.comp hc_pt))
      exact (continuous_const.mul hc_hφ).add ((continuous_const.mul hc_exp).mul
        ((Complex.continuous_ofReal.comp hc_dA).add
          (continuous_const.mul (Complex.continuous_ofReal.comp hc_dB))))
    have hftc_phi : ∫ φ in (0 : ℝ)..(2 * Real.pi), hφ' φ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hhφ_deriv φ)
            (hhφ'_cont.intervalIntegrable _ _)]
      dsimp [hφ]
      have hex2pi : Complex.exp (-Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
        have h1 : -Complex.I * (n : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
            (((-n : ℤ) : ℂ)) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
        rw [h1, Complex.exp_int_mul_two_pi_mul_I (-n)]
      rw [hex2pi, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
      simp
    have hpow_hd : HasDerivAt (fun x : ℝ => (x : ℂ) ^ (m + 1))
        (((m + 1 : ℕ) : ℂ) * (s : ℂ) ^ m) s := by
      have hreal : HasDerivAt (fun x : ℝ => x ^ (m + 1)) (((m + 1 : ℕ) : ℝ) * s ^ m) s := by
        simpa using hasDerivAt_pow (m + 1) s
      have hc := hreal.ofReal_comp
      have hfn : (fun x : ℝ => ((x ^ (m + 1) : ℝ) : ℂ)) = fun x : ℝ => (x : ℂ) ^ (m + 1) := by
        ext x; exact Complex.ofReal_pow x (m + 1)
      rw [hfn] at hc
      exact hc.congr_deriv (by push_cast; rfl)
    refine (hpow_hd.mul (hderiv s)).congr_deriv ?_
    have hn_eq : (((m + 1 : ℕ) : ℂ)) = (n : ℂ) := by dsimp [n]; norm_cast
    rw [hn_eq]
    -- Combine `(n * s^m) * Φ_n(s) + s^(m+1) * Φ_n'(s) - I * s^m * ∫ hφ' = s^(m+1) * Φ_m(A', B')(s)`:
    have hzero_term : Complex.I * (s : ℂ) ^ m * (∫ φ in (0 : ℝ)..(2 * Real.pi), hφ' φ) = 0 := by
      rw [hftc_phi, mul_zero]
    rw [← sub_zero ((n : ℂ) * (s : ℂ) ^ m * polarFourier n A B s + _), ← hzero_term]
    unfold polarFourier
    have hc_pt : Continuous (fun φ : ℝ => (s * Real.cos φ, s * Real.sin φ)) :=
      (continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)
    have hc_exp : Continuous (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ))) :=
      Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
    have hi1 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((A (s * Real.cos φ, s * Real.sin φ) : ℂ) +
            Complex.I * (B (s * Real.cos φ, s * Real.sin φ) : ℂ)))
        volume 0 (2 * Real.pi) :=
      (hc_exp.mul ((Complex.continuous_ofReal.comp (hA.continuous.comp hc_pt)).add
        (continuous_const.mul (Complex.continuous_ofReal.comp (hB.continuous.comp hc_pt))))).intervalIntegrable _ _
    have hi2 : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          (((Real.cos φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
              Real.sin φ * pderivY A (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ) +
            Complex.I *
              ((Real.cos φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
                Real.sin φ * pderivY B (s * Real.cos φ, s * Real.sin φ) : ℝ) : ℂ)))
        volume 0 (2 * Real.pi) := by
      have h1 : Continuous (fun φ : ℝ =>
          Real.cos φ * pderivX A (s * Real.cos φ, s * Real.sin φ) +
            Real.sin φ * pderivY A (s * Real.cos φ, s * Real.sin φ)) :=
        (Real.continuous_cos.mul ((contDiff_smooth_pderivX hA).continuous.comp hc_pt)).add
          (Real.continuous_sin.mul ((contDiff_smooth_pderivY hA).continuous.comp hc_pt))
      have h2 : Continuous (fun φ : ℝ =>
          Real.cos φ * pderivX B (s * Real.cos φ, s * Real.sin φ) +
            Real.sin φ * pderivY B (s * Real.cos φ, s * Real.sin φ)) :=
        (Real.continuous_cos.mul ((contDiff_smooth_pderivX hB).continuous.comp hc_pt)).add
          (Real.continuous_sin.mul ((contDiff_smooth_pderivY hB).continuous.comp hc_pt))
      exact (hc_exp.mul ((Complex.continuous_ofReal.comp h1).add
        (continuous_const.mul (Complex.continuous_ofReal.comp h2)))).intervalIntegrable _ _
    have hi3 : IntervalIntegrable hφ' volume 0 (2 * Real.pi) := hhφ'_cont.intervalIntegrable _ _
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hi1.const_mul _) (hi2.const_mul _),
        ← intervalIntegral.integral_sub ((hi1.const_mul _).add (hi2.const_mul _)) (hi3.const_mul _)]
    refine intervalIntegral.integral_congr fun φ _ => ?_
    dsimp only [hφ', hφ, A', B']
    have hexp_shift : Complex.exp (-Complex.I * ((m : ℤ) : ℂ) * (φ : ℂ)) =
        Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) *
          ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) := by
      have he : ((Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)) =
          Complex.exp ((φ : ℂ) * Complex.I) := by
        rw [Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]; ring
      rw [he, ← Complex.exp_add]
      congr 1; dsimp [n]; push_cast; ring
    rw [hexp_shift, pow_succ' (s : ℂ) m]
    generalize Complex.exp (-Complex.I * (n : ℂ) * (φ : ℂ)) = E_φ
    generalize (s : ℂ) ^ m = S_m
    apply Complex.ext <;> simp <;> ring
  -- Step 2: Integrate `t ↦ (t * r)^(m + 1) * Φ_n(t * r)` on `[0, 1]` and cancel `(r : ℂ)^(m + 1)`:
  by_cases hr : r = 0
  · subst hr
    simp only [Complex.ofReal_zero, zero_mul]
    unfold polarFourier
    simp only [zero_mul]
    have hn_ne : -Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) ≠ 0 := by
      refine mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) ?_
      exact_mod_cast Nat.succ_ne_zero m
    let c0 : ℂ := (A (0, 0) : ℂ) + Complex.I * (B (0, 0) : ℂ)
    have hfn : (fun φ : ℝ =>
        Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (φ : ℂ)) *
          ((A (0, 0) : ℂ) + Complex.I * (B (0, 0) : ℂ))) =
        fun φ : ℝ => c0 * Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (φ : ℂ)) := by
      ext φ; dsimp [c0]; ring
    rw [hfn, intervalIntegral.integral_const_mul]
    have hprim : ∀ φ : ℝ,
        HasDerivAt (fun ψ : ℝ =>
          Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (ψ : ℂ)) /
            (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ)))
          (Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (φ : ℂ))) φ := fun φ => by
      have h0 : HasDerivAt (fun ψ : ℝ => (ψ : ℂ)) 1 φ := by
        simpa using (hasDerivAt_id φ).ofReal_comp
      have h1 := (h0.const_mul (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ))).cexp.div_const
        (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ))
      refine h1.congr_deriv ?_
      field_simp [hn_ne]
    have hint_e : IntervalIntegrable
        (fun φ : ℝ => Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * (φ : ℂ)))
        volume 0 (2 * Real.pi) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ _ => hprim φ) hint_e]
    have hex : Complex.exp (-Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have h1 : -Complex.I * (((m + 1 : ℕ) : ℤ) : ℂ) * ((2 * Real.pi : ℝ) : ℂ) =
          ((-(((m + 1 : ℕ) : ℤ)) : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by push_cast; ring
      rw [h1, Complex.exp_int_mul_two_pi_mul_I]
    rw [hex]; simp
  · have hΦ'_cont : Continuous (polarFourier (m : ℤ) A' B') := by
      have hfn : polarFourier (m : ℤ) A' B' =
          fun x : ℝ => ((polarFourier (m : ℤ) A' B' x).re : ℂ) +
            ((polarFourier (m : ℤ) A' B' x).im : ℂ) * Complex.I :=
        funext fun x => (Complex.re_add_im _).symm
      rw [hfn]
      exact (Complex.continuous_ofReal.comp hre'_cd.continuous).add
        ((Complex.continuous_ofReal.comp him'_cd.continuous).mul continuous_const)
    let g_t : ℝ → ℂ := fun t => ((t * r : ℝ) : ℂ) ^ (m + 1) * polarFourier n A B (t * r)
    let g_t' : ℝ → ℂ := fun t =>
      (r : ℂ) * (((t * r : ℝ) : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r))
    have hgt_hd : ∀ t : ℝ, HasDerivAt g_t (g_t' t) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s * r) r t := by
        simpa [one_mul] using (hasDerivAt_id t).mul_const r
      have hc := HasDerivAt.scomp t (hode (t * r)) hlin
      exact hc.congr_deriv (by dsimp [g_t'])
    have hgt'_cont : Continuous g_t' :=
      continuous_const.mul
        (((Complex.continuous_ofReal.comp (continuous_id.mul continuous_const)).pow (m + 1)).mul
          (hΦ'_cont.comp (continuous_id.mul continuous_const)))
    have hftc_t := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ => hgt_hd t) (hgt'_cont.intervalIntegrable 0 1)
    dsimp [g_t] at hftc_t
    simp only [one_mul, zero_mul, Complex.ofReal_zero, zero_pow (Nat.succ_ne_zero m),
      zero_mul, sub_zero] at hftc_t
    have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have hr_pow_ne : (r : ℂ) ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hr_ne
    apply mul_left_cancel₀ hr_pow_ne
    rw [← hftc_t]
    dsimp [g_t']
    have hpull : (∫ t in (0 : ℝ)..1,
        (r : ℂ) * (((t * r : ℝ) : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r))) =
        (r : ℂ) ^ (m + 1) * ((r : ℂ) * ∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r)) := by
      have hfn : (fun t : ℝ =>
          (r : ℂ) * (((t * r : ℝ) : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r))) =
          fun t : ℝ => ((r : ℂ) ^ (m + 1) * (r : ℂ)) *
            ((t : ℂ) ^ (m + 1) * polarFourier (m : ℤ) A' B' (t * r)) := by
        ext t; push_cast; ring
      rw [hfn, intervalIntegral.integral_const_mul, mul_assoc]
    exact hpull

private lemma polarFourier_nat_factor (m : ℕ) :
    ∀ {A B : Pt2 → ℝ},
      ContDiff ℝ smoothOrder A → ContDiff ℝ smoothOrder B →
      ∃ ψ : ℝ → ℂ,
        ContDiff ℝ smoothOrder (fun r => (ψ r).re) ∧
        ContDiff ℝ smoothOrder (fun r => (ψ r).im) ∧
        ∀ r : ℝ, polarFourier (m : ℤ) A B r = (r : ℂ) ^ m * ψ r := by
  induction m with
  | zero =>
      intro A B hA hB
      obtain ⟨hre, him, _⟩ := polarFourier_cd_and_deriv 0 hA hB
      exact ⟨polarFourier 0 A B, hre, him, fun r => by rw [Nat.cast_zero, pow_zero, one_mul]⟩
  | succ m ih =>
      intro A B hA hB
      let A' : Pt2 → ℝ := fun p => pderivX A p + pderivY B p
      let B' : Pt2 → ℝ := fun p => pderivX B p - pderivY A p
      have hA' : ContDiff ℝ smoothOrder A' :=
        (contDiff_smooth_pderivX hA).add (contDiff_smooth_pderivY hB)
      have hB' : ContDiff ℝ smoothOrder B' :=
        (contDiff_smooth_pderivX hB).sub (contDiff_smooth_pderivY hA)
      obtain ⟨ψ₀, hre₀, him₀, hfac₀⟩ := ih hA' hB'
      let ψ : ℝ → ℂ := fun r => ∫ t in (0 : ℝ)..1, ((t ^ (2 * m + 1) : ℝ) : ℂ) * ψ₀ (t * r)
      have hη : Continuous (fun t : ℝ => t ^ (2 * m + 1)) := by fun_prop
      have hψ_cont : Continuous ψ₀ := by
        have hfn : ψ₀ = fun x : ℝ => ((ψ₀ x).re : ℂ) + ((ψ₀ x).im : ℂ) * Complex.I :=
          funext fun x => (Complex.re_add_im _).symm
        rw [hfn]
        exact (Complex.continuous_ofReal.comp hre₀.continuous).add
          ((Complex.continuous_ofReal.comp him₀.continuous).mul continuous_const)
      have hint : ∀ r : ℝ,
          IntervalIntegrable (fun t : ℝ => ((t ^ (2 * m + 1) : ℝ) : ℂ) * ψ₀ (t * r)) volume 0 1 :=
        fun r => ((Complex.continuous_ofReal.comp hη).mul
          (hψ_cont.comp (continuous_id.mul continuous_const))).intervalIntegrable 0 1
      have hre_eq : (fun r => (ψ r).re) =
          fun r => ∫ t in (0 : ℝ)..1, t ^ (2 * m + 1) * (ψ₀ (t * r)).re := by
        ext r; dsimp [ψ]
        have hcomm := Complex.reCLM.intervalIntegral_comp_comm (hint r)
        dsimp [Complex.reCLM_apply] at hcomm
        rw [← hcomm]
        exact intervalIntegral.integral_congr fun t _ => by
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      have him_eq : (fun r => (ψ r).im) =
          fun r => ∫ t in (0 : ℝ)..1, t ^ (2 * m + 1) * (ψ₀ (t * r)).im := by
        ext r; dsimp [ψ]
        have hcomm := Complex.imCLM.intervalIntegral_comp_comm (hint r)
        dsimp [Complex.imCLM_apply] at hcomm
        rw [← hcomm]
        exact intervalIntegral.integral_congr fun t _ => by
          rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
      refine ⟨ψ, hre_eq ▸ contDiff_int01_mul hη hre₀,
        him_eq ▸ contDiff_int01_mul hη him₀, fun r => ?_⟩
      have hm1 : (↑(m + 1) : ℤ) = ((m + 1 : ℕ) : ℤ) := rfl
      rw [polarFourier_succ m hA hB r]
      dsimp only [A', B'] at hfac₀
      dsimp only [ψ]
      simp_rw [hfac₀]
      have hpull : (∫ t in (0 : ℝ)..1,
          (t : ℂ) ^ (m + 1) * (((t * r : ℝ) : ℂ) ^ m * ψ₀ (t * r))) =
          (r : ℂ) ^ m * ∫ t in (0 : ℝ)..1, ((t ^ (2 * m + 1) : ℝ) : ℂ) * ψ₀ (t * r) := by
        have hfn : (fun t : ℝ => (t : ℂ) ^ (m + 1) * (((t * r : ℝ) : ℂ) ^ m * ψ₀ (t * r))) =
            fun t : ℝ => (r : ℂ) ^ m * (((t ^ (2 * m + 1) : ℝ) : ℂ) * ψ₀ (t * r)) := by
          ext t
          have ht : ((t ^ (2 * m + 1) : ℝ) : ℂ) = (t : ℂ) ^ (2 * m + 1) :=
            Complex.ofReal_pow t (2 * m + 1)
          have htr : ((t * r : ℝ) : ℂ) ^ m = (t : ℂ) ^ m * (r : ℂ) ^ m := by
            rw [Complex.ofReal_mul, mul_pow]
          rw [ht, htr]
          have h2m1 : 2 * m + 1 = (m + 1) + m := by omega
          rw [h2m1, pow_add]
          ring
        rw [hfn, intervalIntegral.integral_const_mul]
      rw [hpull]; ring

private lemma polarEvenFourier_factor (d : ℤ) {A B : Pt2 → ℝ}
    (hA : ContDiff ℝ smoothOrder A) (hB : ContDiff ℝ smoothOrder B)
    (hA_ht : ∀ p : Pt2, A (halfTurn2 p) = A p)
    (hB_ht : ∀ p : Pt2, B (halfTurn2 p) = B p) :
    ∃ ψ : ℝ → ℂ,
      ContDiff ℝ smoothOrder (fun r => (ψ r).re) ∧
      ContDiff ℝ smoothOrder (fun r => (ψ r).im) ∧
      (∀ r : ℝ, ψ (-r) = ψ r) ∧
      ∀ r : ℝ, polarFourier (2 * d) A B r = (r : ℂ) ^ (2 * d.natAbs) * ψ r := by
  have heven_Φ : ∀ (n : ℤ) (r : ℝ), polarFourier n A B (-r) = polarFourier n A B r := by
    intro n r
    unfold polarFourier
    refine intervalIntegral.integral_congr fun φ _ => ?_
    have hpt : (-r * Real.cos φ, -r * Real.sin φ) = halfTurn2 (r * Real.cos φ, r * Real.sin φ) := by
      ext <;> (dsimp [halfTurn2]; ring)
    rw [hpt, hA_ht, hB_ht]
  have hraw : ∃ ψ₀ : ℝ → ℂ,
      ContDiff ℝ smoothOrder (fun r => (ψ₀ r).re) ∧
      ContDiff ℝ smoothOrder (fun r => (ψ₀ r).im) ∧
      ∀ r : ℝ, polarFourier (2 * d) A B r = (r : ℂ) ^ (2 * d.natAbs) * ψ₀ r := by
    by_cases hd : 0 ≤ d
    · have hd_eq : 2 * d = ((2 * d.natAbs : ℕ) : ℤ) := by omega
      rw [hd_eq]
      exact polarFourier_nat_factor (2 * d.natAbs) hA hB
    · push Not at hd
      have hd_eq : 2 * d = -(((2 * d.natAbs : ℕ) : ℤ)) := by omega
      obtain ⟨ψ₁, hre₁, him₁, hfac₁⟩ :=
        polarFourier_nat_factor (2 * d.natAbs) hA hB.neg
      have hconj : ∀ r : ℝ,
          polarFourier (2 * d) A B r = starRingEnd ℂ (polarFourier ((2 * d.natAbs : ℕ) : ℤ) A (fun p => -B p) r) := by
        intro r
        rw [hd_eq]
        unfold polarFourier
        have hc_pt : Continuous (fun φ : ℝ => (r * Real.cos φ, r * Real.sin φ)) :=
          (continuous_const.mul Real.continuous_cos).prodMk (continuous_const.mul Real.continuous_sin)
        have hint : IntervalIntegrable
            (fun φ : ℝ => Complex.exp (-Complex.I * (((2 * d.natAbs : ℕ) : ℤ) : ℂ) * (φ : ℂ)) *
              ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
                Complex.I * ((-B (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ)))
            volume 0 (2 * Real.pi) :=
          ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
            ((Complex.continuous_ofReal.comp (hA.continuous.comp hc_pt)).add
              (continuous_const.mul
                (Complex.continuous_ofReal.comp (hB.neg.continuous.comp hc_pt))))).intervalIntegrable _ _
        have hcomm := Complex.conjCLE.toContinuousLinearMap.intervalIntegral_comp_comm hint
        change (∫ φ in (0 : ℝ)..(2 * Real.pi),
            starRingEnd ℂ (Complex.exp (-Complex.I * (((2 * d.natAbs : ℕ) : ℤ) : ℂ) * (φ : ℂ)) *
              ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
                Complex.I * ((-B (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ)))) =
          starRingEnd ℂ (∫ φ in (0 : ℝ)..(2 * Real.pi),
            Complex.exp (-Complex.I * (((2 * d.natAbs : ℕ) : ℤ) : ℂ) * (φ : ℂ)) *
              ((A (r * Real.cos φ, r * Real.sin φ) : ℂ) +
                Complex.I * ((-B (r * Real.cos φ, r * Real.sin φ) : ℝ) : ℂ))) at hcomm
        rw [← hcomm]
        refine intervalIntegral.integral_congr fun φ _ => ?_
        rw [map_mul, ← Complex.exp_conj]
        congr 1
        · congr 1
          simp only [map_mul, map_neg, Complex.conj_I, map_intCast, map_natCast,
            Complex.conj_ofReal, neg_neg]; push_cast; ring
        · apply Complex.ext <;> simp
      refine ⟨fun r => starRingEnd ℂ (ψ₁ r), ?_, ?_, fun r => ?_⟩
      · simpa using hre₁
      · simpa using him₁.neg
      · rw [hconj r, hfac₁ r, map_mul, map_pow, Complex.conj_ofReal]
  obtain ⟨ψ₀, hre₀, him₀, hfac₀⟩ := hraw
  let ψ : ℝ → ℂ := fun r => ((1 / 2 : ℝ) : ℂ) * (ψ₀ r + ψ₀ (-r))
  have hneg_cd : ContDiff ℝ smoothOrder (fun r : ℝ => -r) := contDiff_id.neg
  have hre_cd : ContDiff ℝ smoothOrder (fun r => (ψ r).re) := by
    have hfn : (fun r => (ψ r).re) = fun r => (1 / 2 : ℝ) * ((ψ₀ r).re + (ψ₀ (-r)).re) := by
      ext r; dsimp [ψ]; simp [Complex.mul_re]
    rw [hfn]; exact contDiff_const.mul (hre₀.add (hre₀.comp hneg_cd))
  have him_cd : ContDiff ℝ smoothOrder (fun r => (ψ r).im) := by
    have hfn : (fun r => (ψ r).im) = fun r => (1 / 2 : ℝ) * ((ψ₀ r).im + (ψ₀ (-r)).im) := by
      ext r; dsimp [ψ]; simp [Complex.mul_im]
    rw [hfn]; exact contDiff_const.mul (him₀.add (him₀.comp hneg_cd))
  refine ⟨ψ, hre_cd, him_cd, fun r => by dsimp [ψ]; rw [neg_neg, add_comm], fun r => ?_⟩
  have h1 := hfac₀ r
  have h2 := hfac₀ (-r)
  rw [heven_Φ (2 * d) r] at h2
  have hpow_even : ((-r : ℝ) : ℂ) ^ (2 * d.natAbs) = (r : ℂ) ^ (2 * d.natAbs) := by
    rw [pow_mul, pow_mul]; push_cast; rw [neg_sq]
  rw [hpow_even] at h2
  dsimp [ψ]
  push_cast
  linear_combination ((1 / 2 : ℂ)) * h1 + ((1 / 2 : ℂ)) * h2

private lemma hasDerivWithinAt_Icc_of_hasDerivAt_Ioo {a b : ℝ}
    {g g' : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc a b))
    (hg' : ContinuousOn g' (Set.Icc a b))
    (hd : ∀ x ∈ Set.Ioo a b, HasDerivAt g (g' x) x) :
    ∀ x ∈ Set.Icc a b, HasDerivWithinAt g (g' x) (Set.Icc a b) x := by
  have hftc : ∀ z ∈ Set.Icc a b, g z = g a + ∫ t in a..z, g' t := by
    intro z hz
    have hc : ContinuousOn g (Set.uIcc a z) := by
      rw [Set.uIcc_of_le hz.1]; exact hg.mono (Set.Icc_subset_Icc_right hz.2)
    have hdz : ∀ t ∈ Set.Ioo (min a z) (max a z), HasDerivWithinAt g (g' t) (Set.Ioi t) t := by
      rw [min_eq_left hz.1, max_eq_right hz.1]
      exact fun t ht => (hd t ⟨ht.1, lt_of_lt_of_le ht.2 hz.2⟩).hasDerivWithinAt
    have hi : IntervalIntegrable g' MeasureTheory.volume a z :=
      (hg'.mono (by rw [Set.uIcc_of_le hz.1]; exact Set.Icc_subset_Icc_right hz.2)).intervalIntegrable
    linarith [intervalIntegral.integral_eq_sub_of_hasDeriv_right hc hdz hi]
  intro x hx
  rw [hasDerivWithinAt_iff_tendsto]
  refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε => ?_
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨δ, hδ, hosc⟩ := Metric.continuousWithinAt_iff.mp (hg' x hx) (ε / 2) hε2
  refine ⟨δ, hδ, fun y hy hxy => ?_⟩
  by_cases hyx : y = x
  · subst hyx; simp [hε]
  · have hsub : g y - g x - (y - x) • g' x = ∫ t in x..y, (g' t - g' x) := by
      have hi1 : IntervalIntegrable g' MeasureTheory.volume a x :=
        (hg'.mono (by rw [Set.uIcc_of_le hx.1]; exact Set.Icc_subset_Icc_right hx.2)).intervalIntegrable
      have hi2 : IntervalIntegrable g' MeasureTheory.volume x y :=
        (hg'.mono (Set.uIcc_subset_Icc hx hy)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hconst : ∫ _ in x..y, g' x = (y - x) * g' x := by simp
      rw [hftc y hy, hftc x hx, smul_eq_mul,
          intervalIntegral.integral_sub hi2 intervalIntegrable_const, hconst]
      linarith
    have hle : ∀ t ∈ Set.uIoc x y, ‖g' t - g' x‖ ≤ ε / 2 := fun t ht => by
      have ht_Icc : t ∈ Set.Icc a b := Set.uIcc_subset_Icc hx hy (Set.uIoc_subset_uIcc ht)
      have htd : dist t x < δ := by
        rw [Real.dist_eq] at hxy ⊢
        rcases Set.mem_uIcc.mp (Set.uIoc_subset_uIcc ht) with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_lt] at hxy ⊢; exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
        · rw [abs_lt] at hxy ⊢; exact ⟨by linarith [hxy.1], by linarith [hxy.2]⟩
      exact le_of_lt (by simpa [Real.dist_eq] using hosc ht_Icc htd)
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hle
    have hne : ‖y - x‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hyx)
    rw [dist_zero_right, Real.norm_of_nonneg (by positivity)]
    rw [hsub]
    calc ‖y - x‖⁻¹ * ‖∫ t in x..y, (g' t - g' x)‖
        ≤ ‖y - x‖⁻¹ * ((ε / 2) * |y - x|) :=
          mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr (norm_nonneg _))
      _ = ε / 2 := by rw [← Real.norm_eq_abs]; field_simp [hne]
      _ < ε := half_lt_self hε

private lemma evenSmooth_divR_props {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ smoothOrder ψ) (hev : ∀ x : ℝ, ψ (-x) = ψ x) :
    ∃ ψ₁ : ℝ → ℝ,
      ContDiff ℝ smoothOrder ψ₁ ∧
      (∀ x : ℝ, ψ₁ (-x) = ψ₁ x) ∧
      ∀ x : ℝ, deriv ψ x = x * ψ₁ x := by
  have hd1_cd : ContDiff ℝ smoothOrder (deriv ψ) := by
    have h := (contDiffOn_univ.mpr hψ).derivWithin uniqueDiffOn_univ
      (m := smoothOrder) (by simp [smoothOrder])
    rw [derivWithin_univ] at h
    exact contDiffOn_univ.mp h
  have hd2_cd : ContDiff ℝ smoothOrder (deriv (deriv ψ)) := by
    have h := (contDiffOn_univ.mpr hd1_cd).derivWithin uniqueDiffOn_univ
      (m := smoothOrder) (by simp [smoothOrder])
    rw [derivWithin_univ] at h
    exact contDiffOn_univ.mp h
  have hd1_odd : ∀ y : ℝ, deriv ψ (-y) = -deriv ψ y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => ψ (-x)) (-deriv ψ (-y)) y := by
      have hc := HasDerivAt.comp (h₂ := ψ) (h := fun x : ℝ => -x) y
        ((hψ.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt)
        (hasDerivAt_id y).neg
      exact hc.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => ψ (-x)) (deriv ψ y) y := by
      rw [show (fun x : ℝ => ψ (-x)) = ψ from funext hev]
      exact (hψ.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt
    linarith [h1.unique h2]
  have hd1_zero : deriv ψ 0 = 0 := by
    have h0 := hd1_odd 0; rw [neg_zero] at h0; linarith
  have hd2_even : ∀ y : ℝ, deriv (deriv ψ) (-y) = deriv (deriv ψ) y := by
    intro y
    have h1 : HasDerivAt (fun x : ℝ => deriv ψ (-x)) (-deriv (deriv ψ) (-y)) y := by
      have hc := HasDerivAt.comp (h₂ := deriv ψ) (h := fun x : ℝ => -x) y
        ((hd1_cd.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt)
        (hasDerivAt_id y).neg
      exact hc.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x : ℝ => deriv ψ (-x)) (-deriv (deriv ψ) y) y := by
      rw [show (fun x : ℝ => deriv ψ (-x)) = fun x => -deriv ψ x from funext hd1_odd]
      exact ((hd1_cd.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt).neg
    linarith [h1.unique h2]
  let ψ₁ : ℝ → ℝ := fun x => ∫ t in (0 : ℝ)..1, deriv (deriv ψ) (t * x)
  have hψ₁_cd : ContDiff ℝ smoothOrder ψ₁ := by
    have hfn : ψ₁ = fun x => ∫ t in (0 : ℝ)..1, (1 : ℝ) * deriv (deriv ψ) (t * x) := by
      ext x; simp [ψ₁]
    rw [hfn]; exact contDiff_int01_mul continuous_const hd2_cd
  refine ⟨ψ₁, hψ₁_cd, fun x => ?_, fun x => ?_⟩
  · dsimp [ψ₁]
    refine intervalIntegral.integral_congr fun t _ => ?_
    rw [mul_neg, hd2_even]
  · dsimp [ψ₁]
    rw [← intervalIntegral.integral_const_mul]
    have hhd : ∀ t : ℝ, HasDerivAt (fun s : ℝ => deriv ψ (s * x))
        (x * deriv (deriv ψ) (t * x)) t := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => s * x) x t := by
        simpa [one_mul] using (hasDerivAt_id t).mul_const x
      have hc := HasDerivAt.comp (h₂ := deriv ψ) (h := fun s : ℝ => s * x) t
        ((hd1_cd.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt) hlin
      exact hc.congr_deriv (by ring)
    have hcont : Continuous (fun t : ℝ => x * deriv (deriv ψ) (t * x)) :=
      continuous_const.mul (hd2_cd.continuous.comp (continuous_id.mul continuous_const))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hhd t)
          (hcont.intervalIntegrable 0 1)]
    simp [hd1_zero]

private lemma contDiffOn_even_comp_sqrt_right {a b : ℝ} (hab : a < b)
    {U : Set ℝ} (hU : IsOpen U) (hsub : Set.Icc a b ⊆ U)
    {u : ℝ → ℝ} (hu : ContDiffOn ℝ smoothOrder u U)
    (hu_pos : ∀ z ∈ Set.Ico a b, 0 < u z) :
    ∀ {ψ : ℝ → ℝ}, ContDiff ℝ smoothOrder ψ → (∀ x : ℝ, ψ (-x) = ψ x) →
      ContDiffOn ℝ smoothOrder (fun z => ψ (Real.sqrt (u z))) (Set.Icc a b) := by
  have hU_uniq : UniqueDiffOn ℝ (Set.Icc a b) := uniqueDiffOn_Icc hab
  have hdu_cd : ContDiffOn ℝ smoothOrder (deriv u) U :=
    (hu.derivWithin hU.uniqueDiffOn (m := smoothOrder) (by simp [smoothOrder])).congr
      fun z hz => (derivWithin_of_isOpen hU hz).symm
  have hnat : ∀ (n : ℕ) {ψ : ℝ → ℝ}, ContDiff ℝ smoothOrder ψ → (∀ x : ℝ, ψ (-x) = ψ x) →
      ContDiffOn ℝ (n : WithTop ℕ∞) (fun z => ψ (Real.sqrt (u z))) (Set.Icc a b) := by
    intro n
    induction n with
    | zero =>
        intro ψ hψ _
        rw [Nat.cast_zero, contDiffOn_zero]
        exact hψ.continuous.comp_continuousOn
          (Real.continuous_sqrt.comp_continuousOn (hu.continuousOn.mono hsub))
    | succ n ih =>
        intro ψ hψ hev
        obtain ⟨ψ₁, hψ₁_cd, hψ₁_ev, hψ₁_eq⟩ := evenSmooth_divR_props hψ hev
        let g : ℝ → ℝ := fun z => ψ (Real.sqrt (u z))
        let g' : ℝ → ℝ := fun z => ((1 / 2 : ℝ) * deriv u z) * ψ₁ (Real.sqrt (u z))
        have hg_cont : ContinuousOn g (Set.Icc a b) :=
          hψ.continuous.comp_continuousOn
            (Real.continuous_sqrt.comp_continuousOn (hu.continuousOn.mono hsub))
        have hg'_cd : ContDiffOn ℝ (n : WithTop ℕ∞) g' (Set.Icc a b) :=
          ((contDiffOn_const.mul (hdu_cd.mono hsub)).of_le
            (WithTop.coe_le_coe.mpr le_top)).mul (ih hψ₁_cd hψ₁_ev)
        have hd_ioo : ∀ z ∈ Set.Ioo a b, HasDerivAt g (g' z) z := by
          intro z hz
          have hpos : 0 < u z := hu_pos z ⟨le_of_lt hz.1, hz.2⟩
          have hr_ne : Real.sqrt (u z) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
          have hdu_z : HasDerivAt u (deriv u z) z :=
            ((hu.contDiffAt (hU.mem_nhds (hsub ⟨le_of_lt hz.1, le_of_lt hz.2⟩))).differentiableAt
              (by simp [smoothOrder])).hasDerivAt
          have hsqrt_z : HasDerivAt (fun y => Real.sqrt (u y))
              (deriv u z / (2 * Real.sqrt (u z))) z := hdu_z.sqrt hpos.ne'
          have hc := ((hψ.differentiable (by simp [smoothOrder])).differentiableAt.hasDerivAt).comp z hsqrt_z
          refine hc.congr_deriv ?_
          rw [hψ₁_eq (Real.sqrt (u z))]
          dsimp [g']; field_simp [hr_ne]
        have hd_icc := hasDerivWithinAt_Icc_of_hasDerivAt_Ioo hg_cont hg'_cd.continuousOn hd_ioo
        have hcast : (((n + 1 : ℕ) : WithTop ℕ∞)) = (n : WithTop ℕ∞) + 1 := by norm_cast
        rw [hcast, contDiffOn_succ_iff_derivWithin hU_uniq]
        refine ⟨fun z hz => (hd_icc z hz).differentiableWithinAt,
          fun htop => absurd htop (by simp), ?_⟩
        exact hg'_cd.congr fun z hz => (hd_icc z hz).derivWithin (hU_uniq z hz)
  intro ψ hψ hev
  exact contDiffOn_infty.mpr fun n => hnat n hψ hev

private lemma contDiffOn_even_comp_cylRadius (b : ℝ) {ψ : ℝ → ℝ}
    (hψ : ContDiff ℝ smoothOrder ψ) (hev : ∀ x : ℝ, ψ (-x) = ψ x) :
    ContDiffOn ℝ smoothOrder
      (fun z => ψ (cylThetaExp b true z * cylRho true z)) (Set.Icc (-1 / 2 : ℝ) 1) ∧
    ContDiffOn ℝ smoothOrder
      (fun z => ψ (cylThetaExp b false z * cylRho false z)) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
  let uN : ℝ → ℝ := fun z => (cylThetaExp b true z) ^ 2 * (1 - z) / (1 + z)
  have huN_cd : ContDiffOn ℝ smoothOrder uN (Set.Ioo (-1 : ℝ) 2) := by
    have hex : ContDiff ℝ smoothOrder (cylThetaExp b true) := by
      unfold cylThetaExp; fun_prop
    exact (((hex.pow 2).mul (by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ => 1 - z)).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ => 1 + z).contDiffOn)
      fun z hz => by linarith [hz.1]
  have huN_pos : ∀ z ∈ Set.Ico (-1 / 2 : ℝ) 1, 0 < uN z := fun z hz => by
    dsimp [uN]
    have hE : 0 < cylThetaExp b true z := Real.exp_pos _
    have h1 : 0 < 1 - z := by linarith [hz.2]
    have h2 : 0 < 1 + z := by linarith [hz.1]
    positivity
  have hN_eq : ∀ z ∈ Set.Icc (-1 / 2 : ℝ) 1,
      Real.sqrt (uN z) = cylThetaExp b true z * cylRho true z := by
    intro z hz
    dsimp [uN, cylRho, poleSign]
    have hE : 0 ≤ (cylThetaExp b true z) ^ 2 := sq_nonneg _
    have hE_pos : 0 ≤ cylThetaExp b true z := (Real.exp_pos _).le
    rw [one_mul, mul_div_assoc, Real.sqrt_mul hE, Real.sqrt_sq hE_pos]
  have hN : ContDiffOn ℝ smoothOrder
      (fun z => ψ (cylThetaExp b true z * cylRho true z)) (Set.Icc (-1 / 2 : ℝ) 1) :=
    (contDiffOn_even_comp_sqrt_right (by norm_num) isOpen_Ioo
      (fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩) huN_cd huN_pos hψ hev).congr
      fun z hz => congrArg ψ (hN_eq z hz).symm
  -- South pole `z ∈ [-1, 1/2]` via `y = -z ∈ [-1/2, 1]`:
  let uS_flip : ℝ → ℝ := fun y => (cylThetaExp b false (-y)) ^ 2 * (1 - y) / (1 + y)
  have huS_cd : ContDiffOn ℝ smoothOrder uS_flip (Set.Ioo (-1 : ℝ) 2) := by
    have hex : ContDiff ℝ smoothOrder (fun y : ℝ => cylThetaExp b false (-y)) := by
      unfold cylThetaExp; fun_prop
    exact (((hex.pow 2).mul (by fun_prop : ContDiff ℝ smoothOrder fun y : ℝ => 1 - y)).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun y : ℝ => 1 + y).contDiffOn)
      fun y hy => by linarith [hy.1]
  have huS_pos : ∀ y ∈ Set.Ico (-1 / 2 : ℝ) 1, 0 < uS_flip y := fun y hy => by
    dsimp [uS_flip]
    have hE : 0 < cylThetaExp b false (-y) := Real.exp_pos _
    have h1 : 0 < 1 - y := by linarith [hy.2]
    have h2 : 0 < 1 + y := by linarith [hy.1]
    positivity
  have hS_flip := contDiffOn_even_comp_sqrt_right (by norm_num) isOpen_Ioo
    (fun y hy => ⟨by linarith [hy.1], by linarith [hy.2]⟩) huS_cd huS_pos hψ hev
  have hneg_maps : MapsTo (fun z : ℝ => -z) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) (Set.Icc (-1 / 2 : ℝ) 1) :=
    fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have hS : ContDiffOn ℝ smoothOrder
      (fun z => ψ (cylThetaExp b false z * cylRho false z)) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
    refine (hS_flip.comp contDiff_id.neg.contDiffOn hneg_maps).congr fun z _ => ?_
    change ψ (cylThetaExp b false z * cylRho false z) = ψ (Real.sqrt (uS_flip (-z)))
    congr 1
    dsimp [uS_flip, cylRho, poleSign]
    rw [neg_neg]
    have hE : 0 ≤ (cylThetaExp b false z) ^ 2 := sq_nonneg _
    have hE_pos : 0 ≤ cylThetaExp b false z := (Real.exp_pos _).le
    have h1 : 1 - -1 * z = 1 - -z := by ring
    have h2 : 1 + -1 * z = 1 + -z := by ring
    rw [h1, h2, mul_div_assoc, Real.sqrt_mul hE, Real.sqrt_sq hE_pos]
  exact ⟨hN, hS⟩

private lemma contDiffOn_Icc_glue_zero {qS qN : ℝ → ℂ}
    (hS : ContDiffOn ℝ smoothOrder qS (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)))
    (hN : ContDiffOn ℝ smoothOrder qN (Set.Icc (-1 / 2 : ℝ) 1))
    (heq : ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), qS z = qN z) :
    let q : ℝ → ℂ := fun z => if z ≤ 0 then qS z else qN z
    ContDiffOn ℝ smoothOrder q (Set.Icc (-1 : ℝ) 1) ∧
    (∀ z ∈ Set.Ioo (-1 : ℝ) 1, (z ≤ 0 → q z = qS z) ∧ (0 ≤ z → q z = qN z)) := by
  intro q
  refine ⟨fun x hx => ?_, fun z _ => ⟨fun hle => by dsimp [q]; split_ifs; rfl, fun hge => ?_⟩⟩
  · by_cases hx_lt : x < (1 / 4 : ℝ)
    · have hx_S : x ∈ Set.Icc (-1 : ℝ) (1 / 2 : ℝ) := ⟨hx.1, by linarith⟩
      have hnhds_sub : Set.Icc (-1 : ℝ) 1 ∩ Set.Iio (1 / 4 : ℝ) ⊆ Set.Icc (-1 : ℝ) (1 / 2 : ℝ) :=
        fun z hz => ⟨hz.1.1, by linarith [Set.mem_Iio.mp hz.2]⟩
      have hmem : Set.Icc (-1 : ℝ) 1 ∩ Set.Iio (1 / 4 : ℝ) ∈ 𝓝[Set.Icc (-1 : ℝ) 1] x :=
        inter_mem_nhdsWithin _ (isOpen_Iio.mem_nhds hx_lt)
      have hev : q =ᶠ[𝓝[Set.Icc (-1 : ℝ) 1] x] qS := by
        filter_upwards [hmem] with z hz
        dsimp [q]
        split_ifs with hle
        · rfl
        · push Not at hle
          exact (heq z ⟨by linarith, by linarith [Set.mem_Iio.mp hz.2]⟩).symm
      exact ((hS x hx_S).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem hnhds_sub)).congr_of_eventuallyEq hev (by
          dsimp [q]; split_ifs with hle
          · rfl
          · push Not at hle; exact (heq x ⟨by linarith, by linarith⟩).symm)
    · have hx_gt : (-1 / 4 : ℝ) < x := by linarith
      have hx_N : x ∈ Set.Icc (-1 / 2 : ℝ) 1 := ⟨by linarith, hx.2⟩
      have hnhds_sub : Set.Icc (-1 : ℝ) 1 ∩ Set.Ioi (-1 / 4 : ℝ) ⊆ Set.Icc (-1 / 2 : ℝ) 1 :=
        fun z hz => ⟨by linarith [Set.mem_Ioi.mp hz.2], hz.1.2⟩
      have hmem : Set.Icc (-1 : ℝ) 1 ∩ Set.Ioi (-1 / 4 : ℝ) ∈ 𝓝[Set.Icc (-1 : ℝ) 1] x :=
        inter_mem_nhdsWithin _ (isOpen_Ioi.mem_nhds hx_gt)
      have hev : q =ᶠ[𝓝[Set.Icc (-1 : ℝ) 1] x] qN := by
        filter_upwards [hmem] with z hz
        dsimp [q]
        split_ifs with hle
        · exact heq z ⟨by linarith [Set.mem_Ioi.mp hz.2], by linarith⟩
        · rfl
      exact ((hN x hx_N).mono_of_mem_nhdsWithin
        (Filter.mem_of_superset hmem hnhds_sub)).congr_of_eventuallyEq hev (by
          dsimp [q]; split_ifs with hle
          · exact heq x ⟨by linarith, by linarith⟩
          · rfl)
  · dsimp [q]
    split_ifs with hle
    · have hz0 : z = 0 := le_antisymm hle hge
      subst hz0
      exact heq 0 ⟨by norm_num, by norm_num⟩
    · rfl

private lemma contDiffOn_complex_of_re_im {s : Set ℝ} {f : ℝ → ℂ}
    (hre : ContDiffOn ℝ smoothOrder (fun z => (f z).re) s)
    (him : ContDiffOn ℝ smoothOrder (fun z => (f z).im) s) :
    ContDiffOn ℝ smoothOrder f s := by
  have hfn : f = fun z => ((f z).re : ℂ) + ((f z).im : ℂ) * Complex.I :=
    funext fun z => (Complex.re_add_im _).symm
  rw [hfn]
  exact (Complex.ofRealCLM.contDiff.comp_contDiffOn hre).add
    ((Complex.ofRealCLM.contDiff.comp_contDiffOn him).mul contDiffOn_const)

/-- **Global `C^∞([-1, 1])` Pole Factorization of All Azimuthal Helicity and Scalar Modes (`m = 2k`)**:
For any `halfTurn2`-even `f₁, f₂, g₀ : SmoothSphereFn`, `b ∈ (-1, 1)`, and `k : ℤ` (`m = 2k`),
the `m`-th azimuthal Fourier modes of `uH = g22⁻¹ Hc22`, `vH = sdet⁻¹ Hc23` (`ap = (uH - i vH)/2`,
`am = (uH + i vH)/2`), and `ωc` factor across `(-1, 1)` with globally `C^∞([-1, 1])` quotients
`q_p, q_m, q_ω : ℝ → ℂ`:
- `ap(z) = (1 - z)^{|k + 1|} (1 + z)^{|k - 1|} q_p(z)`,
- `am(z) = (1 - z)^{|k - 1|} (1 + z)^{|k + 1|} q_m(z)`,
- `cω(z) = (1 - z²)^{|k|} q_ω(z)`. -/
private lemma cylMode1D_helicity_and_omega_pole_factor (b : ℝ)
    (W₀ : Sym2KillingL) (g₀ : SmoothSphereFn)
    (hW_ht : ∀ a d : Fin 3, SmoothSphereFn.halfTurnLinear (W₀ a d) =
      (killHalfTurnSign a * killHalfTurnSign d) • W₀ a d)
    (hW_ch : ∀ (c : Bool) (d e : Fin 3) (q : Pt2),
      let W22 := fun q' => (1 / 2 : ℝ) *
        (planar22OfKilling c (fun a m => (W₀ a m).chart c) q' -
         planar33OfKilling c (fun a m => (W₀ a m).chart c) q')
      let W23 := planar23OfKilling c (fun a m => (W₀ a m).chart c)
      (W₀ d e).chart c q =
        killingChartOfPlanar c W22 W23 (fun q' => -W22 q') d e q)
    (hg₀ : SmoothSphereFn.halfTurnLinear g₀ = g₀)
    (k : ℤ) :
    let H := unifPullSym2Smooth b W₀
    let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
    let m : ℤ := 2 * k
    let c22 := cylMode1D m (cylPullH22 H true)
    let c23 := cylMode1D m (cylPullH23 H true)
    let cω := cylMode1D m (cylPullOmega ω_in true)
    let ap : ℝ → ℂ := fun z =>
      (((cylKerrG22_1D b z : ℂ))⁻¹ * c22 z - Complex.I * (((cylKerrSdet b : ℂ))⁻¹ * c23 z)) / 2
    let am : ℝ → ℂ := fun z =>
      (((cylKerrG22_1D b z : ℂ))⁻¹ * c22 z + Complex.I * (((cylKerrSdet b : ℂ))⁻¹ * c23 z)) / 2
    ∃ (q_p q_m q_ω : ℝ → ℂ),
      ContDiffOn ℝ smoothOrder q_p (Set.Icc (-1 : ℝ) 1) ∧
      ContDiffOn ℝ smoothOrder q_m (Set.Icc (-1 : ℝ) 1) ∧
      ContDiffOn ℝ smoothOrder q_ω (Set.Icc (-1 : ℝ) 1) ∧
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        ap z = ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z ∧
        am z = ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z ∧
        cω z = ((1 - z ^ 2 : ℝ) : ℂ) ^ k.natAbs * q_ω z) := by
  intro H ω_in m c22 c23 cω ap am
  -- Smoothness and `halfTurn2`-evenness of `(W22 c, W23 c)` and `g₀.chart c`:
  let W22 : Bool → Pt2 → ℝ := fun c q' => (1 / 2 : ℝ) *
    (planar22OfKilling c (fun a d => (W₀ a d).chart c) q' -
     planar33OfKilling c (fun a d => (W₀ a d).chart c) q')
  let W23 : Bool → Pt2 → ℝ := fun c => planar23OfKilling c (fun a d => (W₀ a d).chart c)
  have hW_cd : ∀ c : Bool, ContDiff ℝ smoothOrder (W22 c) ∧ ContDiff ℝ smoothOrder (W23 c) := by
    intro c
    have hcd := fun a d => (W₀ a d).smooth c
    have hwt : ContDiff ℝ smoothOrder (fun q : Pt2 => 16 / (1 + normSq2 q) ^ 4) :=
      contDiff_const.div ((contDiff_const.add contDiff_normSq2_smooth).pow 4)
        fun q => pow_ne_zero 4 (one_add_normSq2_ne_zero q)
    have hp22 : ContDiff ℝ smoothOrder (planar22OfKilling c (fun a d => (W₀ a d).chart c)) :=
      hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecX c a).mul (contDiff_killVecX c d)).mul (hcd a d))
    have hp23 : ContDiff ℝ smoothOrder (planar23OfKilling c (fun a d => (W₀ a d).chart c)) :=
      hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        (contDiff_const.mul (((contDiff_killVecX c a).mul (contDiff_killVecY c d)).add
          ((contDiff_killVecY c a).mul (contDiff_killVecX c d)))).mul (hcd a d))
    have hp33 : ContDiff ℝ smoothOrder (planar33OfKilling c (fun a d => (W₀ a d).chart c)) :=
      hwt.mul (ContDiff.sum fun a _ => ContDiff.sum fun d _ =>
        ((contDiff_killVecY c a).mul (contDiff_killVecY c d)).mul (hcd a d))
    exact ⟨contDiff_const.mul (hp22.sub hp33), hp23⟩
  have hW_even : ∀ (c : Bool) (p : Pt2),
      W22 c (halfTurn2 p) = W22 c p ∧ W23 c (halfTurn2 p) = W23 c p := by
    intro c p
    obtain ⟨e22, e23, e33⟩ := planarOfKilling_halfTurn2 c W₀ hW_ht p
    exact ⟨by dsimp [W22]; rw [e22, e33], e23⟩
  have hg₀_even : ∀ (c : Bool) (p : Pt2), g₀.chart c (halfTurn2 p) = g₀.chart c p := fun c p => by
    change (SmoothSphereFn.halfTurnLinear g₀).chart c p = g₀.chart c p
    rw [hg₀]
  have hcd_pull := contDiffOn_cylPullH_and_omega le_rfl H ω_in true
  -- Integral representations of `ap z`, `am z`, `cω z` on `(-1, 1)`:
  have hap_am_int : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      ap z = ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((((cylKerrG22_1D b z)⁻¹ * cylPullH22 H true (mkVec4 0 1 z φ) : ℝ) : ℂ) -
            Complex.I * (((cylKerrSdet b)⁻¹ * cylPullH23 H true (mkVec4 0 1 z φ) : ℝ) : ℂ)) / 2 ∧
      am z = ∫ φ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((((cylKerrG22_1D b z)⁻¹ * cylPullH22 H true (mkVec4 0 1 z φ) : ℝ) : ℂ) +
            Complex.I * (((cylKerrSdet b)⁻¹ * cylPullH23 H true (mkVec4 0 1 z φ) : ℝ) : ℂ)) / 2 := by
    intro z hz
    have hz_abs : |z| < 1 := abs_lt.mpr hz
    have hcont : ∀ F : Vec4 → ℝ, ContDiffOn ℝ smoothOrder F cylBand4 →
        IntervalIntegrable
          (fun φ : ℝ => Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) * (F (mkVec4 0 1 z φ) : ℂ))
          volume 0 (2 * Real.pi) := by
      intro F hF
      have hlin : Continuous (fun φ : ℝ => mkVec4 0 1 z 0 + φ • basisVec4 3) :=
        continuous_const.add (continuous_id.smul continuous_const)
      have hfn : (fun φ : ℝ => F (mkVec4 0 1 z φ)) =
          fun φ : ℝ => F (mkVec4 0 1 z 0 + φ • basisVec4 3) := by
        ext φ; congr 1; ext i; fin_cases i <;> simp [mkVec4, basisVec4_apply]
      have hcF : Continuous (fun φ : ℝ => F (mkVec4 0 1 z φ)) := by
        rw [hfn]; exact hF.continuousOn.comp_continuous hlin fun _ => by
          change |(mkVec4 0 1 z 0 + _ • basisVec4 3) 2| < 1
          simpa [mkVec4, basisVec4_apply] using hz_abs
      exact ((Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul
        (Complex.continuous_ofReal.comp hcF)).intervalIntegrable _ _
    have hi22 := hcont _ hcd_pull.1
    have hi23 := hcont _ hcd_pull.2.1
    dsimp only [ap, am, c22, c23, cylMode1D, azimCoeff]
    refine ⟨?_, ?_⟩
    · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_sub (hi22.const_mul _) ((hi23.const_mul _).const_mul _),
          ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun φ _ => by push_cast; ring
    · rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add (hi22.const_mul _) ((hi23.const_mul _).const_mul _),
          ← intervalIntegral.integral_div]
      refine intervalIntegral.integral_congr fun φ _ => by push_cast; ring
  -- Prefactor smoothness on `[-1/2, 1]` (`c = true`) and `[-1, 1/2]` (`c = false`):
  have hpreN_cd : ContDiffOn ℝ smoothOrder (cylHelicityPrefactor b true) (Set.Icc (-1 / 2 : ℝ) 1) := by
    unfold cylHelicityPrefactor cylThetaExp; dsimp [poleSign]
    refine (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        8 * (1 + 1 * z) ^ 2 *
          ((1 + 1 * z) + (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 2 * (1 - 1 * z)) ^ 2).contDiffOn)
      fun z hz => ?_)
    have h1 : 0 < 1 + 1 * z := by linarith [hz.1]
    have h2 : 0 ≤ (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 2 * (1 - 1 * z) :=
      mul_nonneg (sq_nonneg _) (by linarith [hz.2])
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1.ne'))
      (pow_ne_zero 2 (by linarith))
  have hpreS_cd : ContDiffOn ℝ smoothOrder (cylHelicityPrefactor b false) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
    unfold cylHelicityPrefactor cylThetaExp; dsimp [poleSign]
    refine (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        8 * (1 + -1 * z) ^ 2 *
          ((1 + -1 * z) + (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 2 * (1 - -1 * z)) ^ 2).contDiffOn)
      fun z hz => ?_)
    have h1 : 0 < 1 + -1 * z := by linarith [hz.2]
    have h2 : 0 ≤ (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 2 * (1 - -1 * z) :=
      mul_nonneg (sq_nonneg _) (by linarith [hz.1])
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 h1.ne'))
      (pow_ne_zero 2 (by linarith))
  have homN_cd : ContDiffOn ℝ smoothOrder (cylOmegaPrefactor b true) (Set.Icc (-1 / 2 : ℝ) 1) := by
    unfold cylOmegaPrefactor cylThetaExp; dsimp [poleSign]
    refine (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        ((1 + 1 * z) + (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 2 * (1 - 1 * z)) ^ 4).contDiffOn)
      fun z hz => ?_).neg
    have h1 : 0 < 1 + 1 * z := by linarith [hz.1]
    have h2 : 0 ≤ (Real.exp (thetaSpinCoeff b * 1 * z)) ^ 2 * (1 - 1 * z) :=
      mul_nonneg (sq_nonneg _) (by linarith [hz.2])
    exact pow_ne_zero 4 (by linarith)
  have homS_cd : ContDiffOn ℝ smoothOrder (cylOmegaPrefactor b false) (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
    unfold cylOmegaPrefactor cylThetaExp; dsimp [poleSign]
    refine (((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 4 * (1 + b ^ 2 * z ^ 2) ^ 2).contDiffOn).div
      ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
        ((1 + -1 * z) + (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 2 * (1 - -1 * z)) ^ 4).contDiffOn)
      fun z hz => ?_).neg
    have h1 : 0 < 1 + -1 * z := by linarith [hz.2]
    have h2 : 0 ≤ (Real.exp (thetaSpinCoeff b * -1 * z)) ^ 2 * (1 - -1 * z) :=
      mul_nonneg (sq_nonneg _) (by linarith [hz.1])
    exact pow_ne_zero 4 (by linarith)
  -- Helper building a single glued `C^∞([-1, 1])` quotient given North/South `polarEvenFourier` data:
  have hbuild : ∀ (aN aS : ℕ) (f : ℝ → ℂ)
      (preN preS : ℝ → ℝ)
      (hpreN : ContDiffOn ℝ smoothOrder preN (Set.Icc (-1 / 2 : ℝ) 1))
      (hpreS : ContDiffOn ℝ smoothOrder preS (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)))
      (ψN ψS : ℝ → ℂ)
      (hψN_re : ContDiff ℝ smoothOrder (fun r => (ψN r).re))
      (hψN_im : ContDiff ℝ smoothOrder (fun r => (ψN r).im))
      (hψN_ev : ∀ r, ψN (-r) = ψN r)
      (hψS_re : ContDiff ℝ smoothOrder (fun r => (ψS r).re))
      (hψS_im : ContDiff ℝ smoothOrder (fun r => (ψS r).im))
      (hψS_ev : ∀ r, ψS (-r) = ψS r)
      (hfN : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        f z = (preN z : ℂ) * ((cylThetaExp b true z * cylRho true z : ℝ) : ℂ) ^ (2 * aN) *
          ψN (cylThetaExp b true z * cylRho true z))
      (hfS : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        f z = (preS z : ℂ) * ((cylThetaExp b false z * cylRho false z : ℝ) : ℂ) ^ (2 * aS) *
          ψS (cylThetaExp b false z * cylRho false z)),
      ∃ q : ℝ → ℂ,
        ContDiffOn ℝ smoothOrder q (Set.Icc (-1 : ℝ) 1) ∧
        ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
          f z = ((1 - z : ℝ) : ℂ) ^ aN * ((1 + z : ℝ) : ℂ) ^ aS * q z := by
    intro aN aS f preN preS hpreN hpreS ψN ψS hψN_re hψN_im hψN_ev hψS_re hψS_im hψS_ev hfN hfS
    let wN : ℝ → ℝ := fun z =>
      preN z * (cylThetaExp b true z) ^ (2 * aN) / ((1 + z) ^ aN * (1 + z) ^ aS)
    let wS : ℝ → ℝ := fun z =>
      preS z * (cylThetaExp b false z) ^ (2 * aS) / ((1 - z) ^ aS * (1 - z) ^ aN)
    have hwN_cd : ContDiffOn ℝ smoothOrder wN (Set.Icc (-1 / 2 : ℝ) 1) := by
      dsimp [wN]; unfold cylThetaExp
      exact (hpreN.mul ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          (Real.exp (thetaSpinCoeff b * poleSign true * z)) ^ (2 * aN)).contDiffOn)).div
        ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ => (1 + z) ^ aN * (1 + z) ^ aS).contDiffOn)
        fun z hz => mul_ne_zero (pow_ne_zero aN (by linarith [hz.1]))
          (pow_ne_zero aS (by linarith [hz.1]))
    have hwS_cd : ContDiffOn ℝ smoothOrder wS (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) := by
      dsimp [wS]; unfold cylThetaExp
      exact (hpreS.mul ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ =>
          (Real.exp (thetaSpinCoeff b * poleSign false * z)) ^ (2 * aS)).contDiffOn)).div
        ((by fun_prop : ContDiff ℝ smoothOrder fun z : ℝ => (1 - z) ^ aS * (1 - z) ^ aN).contDiffOn)
        fun z hz => mul_ne_zero (pow_ne_zero aS (by linarith [hz.2]))
          (pow_ne_zero aN (by linarith [hz.2]))
    let qN : ℝ → ℂ := fun z => (wN z : ℂ) * ψN (cylThetaExp b true z * cylRho true z)
    let qS : ℝ → ℂ := fun z => (wS z : ℂ) * ψS (cylThetaExp b false z * cylRho false z)
    have hqN_cd : ContDiffOn ℝ smoothOrder qN (Set.Icc (-1 / 2 : ℝ) 1) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hwN_cd).mul
        (contDiffOn_complex_of_re_im
          (contDiffOn_even_comp_cylRadius b hψN_re (fun x => congrArg Complex.re (hψN_ev x))).1
          (contDiffOn_even_comp_cylRadius b hψN_im (fun x => congrArg Complex.im (hψN_ev x))).1)
    have hqS_cd : ContDiffOn ℝ smoothOrder qS (Set.Icc (-1 : ℝ) (1 / 2 : ℝ)) :=
      (Complex.ofRealCLM.contDiff.comp_contDiffOn hwS_cd).mul
        (contDiffOn_complex_of_re_im
          (contDiffOn_even_comp_cylRadius b hψS_re (fun x => congrArg Complex.re (hψS_ev x))).2
          (contDiffOn_even_comp_cylRadius b hψS_im (fun x => congrArg Complex.im (hψS_ev x))).2)
    have hN_fac : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        f z = ((1 - z : ℝ) : ℂ) ^ aN * ((1 + z : ℝ) : ℂ) ^ aS * qN z := by
      intro z hz
      rw [hfN z hz]
      have h1pz_pos : 0 < 1 + z := by linarith [hz.1]
      have h1mz_pos : 0 < 1 - z := by linarith [hz.2]
      have hρN_sq : (cylRho true z) ^ 2 = (1 - z) / (1 + z) := by
        unfold cylRho; dsimp [poleSign]; rw [one_mul]; exact Real.sq_sqrt (div_pos h1mz_pos h1pz_pos).le
      have hpowN : ((cylThetaExp b true z * cylRho true z : ℝ) : ℂ) ^ (2 * aN) =
          ((cylThetaExp b true z : ℂ)) ^ (2 * aN) * ((1 - z : ℝ) : ℂ) ^ aN /
            ((1 + z : ℝ) : ℂ) ^ aN := by
        have hr : (cylThetaExp b true z * cylRho true z) ^ (2 * aN) =
            (cylThetaExp b true z) ^ (2 * aN) * (1 - z) ^ aN / (1 + z) ^ aN := by
          rw [mul_pow, pow_mul (cylRho true z) 2 aN, hρN_sq, div_pow, mul_div_assoc]
        calc ((cylThetaExp b true z * cylRho true z : ℝ) : ℂ) ^ (2 * aN)
            = (((cylThetaExp b true z * cylRho true z) ^ (2 * aN) : ℝ) : ℂ) :=
                (Complex.ofReal_pow _ _).symm
          _ = (((cylThetaExp b true z) ^ (2 * aN) * (1 - z) ^ aN / (1 + z) ^ aN : ℝ) : ℂ) :=
                congrArg _ hr
          _ = _ := by
                rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
                  Complex.ofReal_pow, Complex.ofReal_pow]
      have hwN_c : (wN z : ℂ) =
          (preN z : ℂ) * ((cylThetaExp b true z : ℂ)) ^ (2 * aN) /
            (((1 + z : ℝ) : ℂ) ^ aN * ((1 + z : ℝ) : ℂ) ^ aS) := by
        dsimp [wN]
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
      rw [hpowN]; dsimp only [qN]; rw [hwN_c]
      have h1p_ne : ((1 + z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1pz_pos.ne'
      field_simp [h1p_ne]
    have hS_fac : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        f z = ((1 - z : ℝ) : ℂ) ^ aN * ((1 + z : ℝ) : ℂ) ^ aS * qS z := by
      intro z hz
      rw [hfS z hz]
      have h1pz_pos : 0 < 1 + z := by linarith [hz.1]
      have h1mz_pos : 0 < 1 - z := by linarith [hz.2]
      have hρS_sq : (cylRho false z) ^ 2 = (1 + z) / (1 - z) := by
        unfold cylRho; dsimp [poleSign]
        have h1 : 1 - -1 * z = 1 + z := by ring
        have h2 : 1 + -1 * z = 1 - z := by ring
        rw [h1, h2]; exact Real.sq_sqrt (div_pos h1pz_pos h1mz_pos).le
      have hpowS : ((cylThetaExp b false z * cylRho false z : ℝ) : ℂ) ^ (2 * aS) =
          ((cylThetaExp b false z : ℂ)) ^ (2 * aS) * ((1 + z : ℝ) : ℂ) ^ aS /
            ((1 - z : ℝ) : ℂ) ^ aS := by
        have hr : (cylThetaExp b false z * cylRho false z) ^ (2 * aS) =
            (cylThetaExp b false z) ^ (2 * aS) * (1 + z) ^ aS / (1 - z) ^ aS := by
          rw [mul_pow, pow_mul (cylRho false z) 2 aS, hρS_sq, div_pow, mul_div_assoc]
        calc ((cylThetaExp b false z * cylRho false z : ℝ) : ℂ) ^ (2 * aS)
            = (((cylThetaExp b false z * cylRho false z) ^ (2 * aS) : ℝ) : ℂ) :=
                (Complex.ofReal_pow _ _).symm
          _ = (((cylThetaExp b false z) ^ (2 * aS) * (1 + z) ^ aS / (1 - z) ^ aS : ℝ) : ℂ) :=
                congrArg _ hr
          _ = _ := by
                rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_pow,
                  Complex.ofReal_pow, Complex.ofReal_pow]
      have hwS_c : (wS z : ℂ) =
          (preS z : ℂ) * ((cylThetaExp b false z : ℂ)) ^ (2 * aS) /
            (((1 - z : ℝ) : ℂ) ^ aS * ((1 - z : ℝ) : ℂ) ^ aN) := by
        dsimp [wS]
        rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul,
          Complex.ofReal_pow, Complex.ofReal_pow, Complex.ofReal_pow]
      rw [hpowS]; dsimp only [qS]; rw [hwS_c]
      have h1m_ne : ((1 - z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1mz_pos.ne'
      field_simp [h1m_ne]
    have hq_eq : ∀ z ∈ Set.Ioo (-1 / 2 : ℝ) (1 / 2 : ℝ), qS z = qN z := by
      intro z hz
      have hz1 : z ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      have h1m_ne : ((1 - z : ℝ) : ℂ) ^ aN ≠ 0 :=
        pow_ne_zero aN (Complex.ofReal_ne_zero.mpr (by linarith [hz.2]))
      have h1p_ne : ((1 + z : ℝ) : ℂ) ^ aS ≠ 0 :=
        pow_ne_zero aS (Complex.ofReal_ne_zero.mpr (by linarith [hz.1]))
      have heq := (hS_fac z hz1).symm.trans (hN_fac z hz1)
      exact mul_left_cancel₀ (mul_ne_zero h1m_ne h1p_ne) heq
    obtain ⟨hq_cd, hq_side⟩ := contDiffOn_Icc_glue_zero hqS_cd hqN_cd hq_eq
    refine ⟨fun z => if z ≤ 0 then qS z else qN z, hq_cd, fun z hz => ?_⟩
    by_cases hle : z ≤ 0
    · rw [(hq_side z hz).1 hle]; exact hS_fac z hz
    · push Not at hle; rw [(hq_side z hz).2 hle.le]; exact hN_fac z hz
  -- Apply `polarEvenFourier_factor` to the 6 chart modes:
  obtain ⟨ψpN, hpN_re, hpN_im, hpN_ev, hpN_fac⟩ := polarEvenFourier_factor (k + 1)
    (hW_cd true).1 (hW_cd true).2 (fun p => (hW_even true p).1) (fun p => (hW_even true p).2)
  obtain ⟨ψpS, hpS_re, hpS_im, hpS_ev, hpS_fac⟩ := polarEvenFourier_factor (k - 1)
    (hW_cd false).1 (hW_cd false).2.neg
    (fun p => (hW_even false p).1) (fun p => congrArg Neg.neg (hW_even false p).2)
  obtain ⟨ψmN, hmN_re, hmN_im, hmN_ev, hmN_fac⟩ := polarEvenFourier_factor (k - 1)
    (hW_cd true).1 (hW_cd true).2.neg
    (fun p => (hW_even true p).1) (fun p => congrArg Neg.neg (hW_even true p).2)
  obtain ⟨ψmS, hmS_re, hmS_im, hmS_ev, hmS_fac⟩ := polarEvenFourier_factor (k + 1)
    (hW_cd false).1 (hW_cd false).2 (fun p => (hW_even false p).1) (fun p => (hW_even false p).2)
  obtain ⟨ψoN, hoN_re, hoN_im, hoN_ev, hoN_fac⟩ := polarEvenFourier_factor k
    (g₀.smooth true) (contDiff_const (c := (0 : ℝ)))
    (hg₀_even true) (fun _ => rfl)
  obtain ⟨ψoS, hoS_re, hoS_im, hoS_ev, hoS_fac⟩ := polarEvenFourier_factor k
    (g₀.smooth false) (contDiff_const (c := (0 : ℝ)))
    (hg₀_even false) (fun _ => rfl)
  -- Build `q_p`, `q_m`, `q_ω`:
  obtain ⟨q_p, hqp_cd, hqp_fac⟩ := hbuild (k + 1).natAbs (k - 1).natAbs ap
    (cylHelicityPrefactor b true) (cylHelicityPrefactor b false) hpreN_cd hpreS_cd
    ψpN ψpS hpN_re hpN_im hpN_ev hpS_re hpS_im hpS_ev
    (fun z hz => by
      rw [(hap_am_int z hz).1, mul_assoc, ← hpN_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hev := (cylHelicity_and_omega_eval b W₀ g₀ hW_ch true hz φ).2.1
      dsimp only [poleSign, ↓reduceIte] at hev
      have hdiv : ((((cylKerrG22_1D b z)⁻¹ * cylPullH22 H true (mkVec4 0 1 z φ) : ℝ) : ℂ) -
          Complex.I * (((cylKerrSdet b)⁻¹ * cylPullH23 H true (mkVec4 0 1 z φ) : ℝ) : ℂ)) / 2 =
          (cylHelicityPrefactor b true z : ℂ) * Complex.exp (-2 * (1 : ℂ) * Complex.I * (φ : ℂ)) *
            ((W22 true (cylThetaExp b true z * cylRho true z * Real.cos φ,
                cylThetaExp b true z * cylRho true z * Real.sin φ) : ℂ) +
              (1 : ℂ) * Complex.I *
                (W23 true (cylThetaExp b true z * cylRho true z * Real.cos φ,
                  cylThetaExp b true z * cylRho true z * Real.sin φ) : ℂ)) := hev
      rw [mul_div_assoc, hdiv]
      have hex : Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((cylHelicityPrefactor b true z : ℂ) * Complex.exp (-2 * (1 : ℂ) * Complex.I * (φ : ℂ))) =
          (cylHelicityPrefactor b true z : ℂ) *
            Complex.exp (-Complex.I * (((2 * (k + 1) : ℤ) : ℂ)) * (φ : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [m]; push_cast; ring
      rw [← mul_assoc, hex]; ring)
    (fun z hz => by
      rw [(hap_am_int z hz).1, mul_assoc, ← hpS_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hev := (cylHelicity_and_omega_eval b W₀ g₀ hW_ch false hz φ).2.1
      rw [mul_div_assoc, hev]
      simp only [poleSign, Bool.false_eq_true, ↓reduceIte]
      have hex : Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((cylHelicityPrefactor b false z : ℂ) * Complex.exp (-2 * ((-1 : ℝ) : ℂ) * Complex.I * (φ : ℂ))) =
          (cylHelicityPrefactor b false z : ℂ) *
            Complex.exp (-Complex.I * (((2 * (k - 1) : ℤ) : ℂ)) * (φ : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [m]; push_cast; ring
      rw [← mul_assoc, hex]; dsimp [W22, W23]; push_cast; ring)
  obtain ⟨q_m, hqm_cd, hqm_fac⟩ := hbuild (k - 1).natAbs (k + 1).natAbs am
    (cylHelicityPrefactor b true) (cylHelicityPrefactor b false) hpreN_cd hpreS_cd
    ψmN ψmS hmN_re hmN_im hmN_ev hmS_re hmS_im hmS_ev
    (fun z hz => by
      rw [(hap_am_int z hz).2, mul_assoc, ← hmN_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hev := (cylHelicity_and_omega_eval b W₀ g₀ hW_ch true hz φ).2.2
      rw [mul_div_assoc, hev]
      simp only [poleSign, ↓reduceIte]
      have hex : Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((cylHelicityPrefactor b true z : ℂ) * Complex.exp (2 * ((1 : ℝ) : ℂ) * Complex.I * (φ : ℂ))) =
          (cylHelicityPrefactor b true z : ℂ) *
            Complex.exp (-Complex.I * (((2 * (k - 1) : ℤ) : ℂ)) * (φ : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [m]; push_cast; ring
      rw [← mul_assoc, hex]; dsimp [W22, W23]; push_cast; ring)
    (fun z hz => by
      rw [(hap_am_int z hz).2, mul_assoc, ← hmS_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      have hev := (cylHelicity_and_omega_eval b W₀ g₀ hW_ch false hz φ).2.2
      rw [mul_div_assoc, hev]
      simp only [poleSign, Bool.false_eq_true, ↓reduceIte]
      have hex : Complex.exp (-Complex.I * (m : ℂ) * (φ : ℂ)) *
          ((cylHelicityPrefactor b false z : ℂ) * Complex.exp (2 * ((-1 : ℝ) : ℂ) * Complex.I * (φ : ℂ))) =
          (cylHelicityPrefactor b false z : ℂ) *
            Complex.exp (-Complex.I * (((2 * (k + 1) : ℤ) : ℂ)) * (φ : ℂ)) := by
        rw [mul_left_comm, ← Complex.exp_add]; congr 2; dsimp [m]; push_cast; ring
      rw [← mul_assoc, hex]; dsimp [W22, W23]; push_cast; ring)
  obtain ⟨q_ω, hqω_cd, hqω_fac⟩ := hbuild k.natAbs k.natAbs cω
    (cylOmegaPrefactor b true) (cylOmegaPrefactor b false) homN_cd homS_cd
    ψoN ψoS hoN_re hoN_im hoN_ev hoS_re hoS_im hoS_ev
    (fun z hz => by
      dsimp only [cω, cylMode1D, azimCoeff]
      rw [mul_assoc, ← hoN_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [(cylHelicity_and_omega_eval b W₀ g₀ hW_ch true hz φ).1]
      dsimp [m]; push_cast; ring)
    (fun z hz => by
      dsimp only [cω, cylMode1D, azimCoeff]
      rw [mul_assoc, ← hoS_fac]
      unfold polarFourier
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun φ _ => ?_
      rw [(cylHelicity_and_omega_eval b W₀ g₀ hW_ch false hz φ).1]
      dsimp [m]; push_cast; ring)
  refine ⟨q_p, q_m, q_ω, hqp_cd, hqm_cd, hqω_cd, fun z hz => ⟨hqp_fac z hz, hqm_fac z hz, ?_⟩⟩
  rw [hqω_fac z hz]
  congr 1
  rw [← mul_pow]
  congr 1; push_cast; ring


/-- **Complete 1D Smooth Helicity-Mode Reduction of `ker (subextremalPSubCLM)`**:
To prove `x = 0` for `x ∈ ker (subextremalPSubCLM b hb s)`, it suffices to show that for every
even azimuthal harmonic `m = 2 * k` (`k : ℤ`), any pair of globally smooth quotients
`q_p, q_m ∈ C^∞([-1, 1], ℂ)` whose pole-weighted helicity amplitudes `(ap, am)` and reconstructed
tracefree metric perturbation `(c22, c23, c33)` satisfy the tracefree cylindrical Stage-5 ODE
vanishes on `(-1, 1)`. -/
private theorem ker_subextremalPSubCLM_modes (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8))
    (hx : subextremalPSubCLM b hb s x = 0)
    (hmode : ∀ (k : ℤ) (q_p q_m : ℝ → ℂ),
      ContDiffOn ℝ smoothOrder q_p (Set.Icc (-1 : ℝ) 1) →
      ContDiffOn ℝ smoothOrder q_m (Set.Icc (-1 : ℝ) 1) →
      let m : ℤ := 2 * k
      let ap : ℝ → ℂ := fun z =>
        ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z
      let am : ℝ → ℂ := fun z =>
        ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z
      let c22 : ℝ → ℂ := fun z => (cylKerrG22_1D b z : ℂ) * (ap z + am z)
      let c23 : ℝ → ℂ := fun z => Complex.I * (cylKerrSdet b : ℂ) * (ap z - am z)
      let c33 : ℝ → ℂ := fun z => -(cylKerrG33_1D b z : ℂ) * (ap z + am z)
      let δJ_re := cylPSubInitJet b (azimModeRe m c22) (azimModeRe m c23) (azimModeRe m c33)
      let δJ_im := cylPSubInitJet b (azimModeIm m c22) (azimModeIm m c23) (azimModeIm m c33)
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ φ : ℝ,
        let w := mkVec4 0 1 z φ
        ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_re w 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_re w 2 = 0 ∧
         cylF5RHS b δJ_re w 1 = 0) ∧
        ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b δJ_im w 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b δJ_im w 2 = 0 ∧
         cylF5RHS b δJ_im w 1 = 0)) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, q_p z = 0 ∧ q_m z = 0) :
    x = 0 := by
  obtain ⟨f₁, f₂, hf₁, hf₂, _, _, _, _, hpi, htr, hf5, hinj⟩ :=
    ker_subextremalPSubCLM_cylindrical b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  obtain ⟨_, _, _, hW_ht, hW_ch⟩ := roundSpin2SynthSmooth_props f₁ f₂ hf₁ hf₂
  let H₂ := unifPullSym2Smooth b W₀
  let Hc22 := cylPullH22 H₂ true
  let Hc23 := cylPullH23 H₂ true
  let Hc33 := cylPullH33 H₂ true
  obtain ⟨hcd22, hcd23, hcd33, _⟩ := contDiffOn_cylPullH_and_omega le_rfl H₂ f₁ true
  have hdep : ∀ {x' y' : Vec4}, x' 2 = y' 2 → x' 3 = y' 3 → _ := fun h2 h3 => cylPullH_and_omega_depend_23 H₂ f₁ true h2 h3
  obtain ⟨_, _, hinj22⟩ := cylMode1D_props hcd22 (fun _ _ h2 h3 => (hdep h2 h3).1) (fun w => (hpi w).1)
  obtain ⟨_, _, hinj23⟩ := cylMode1D_props hcd23 (fun _ _ h2 h3 => (hdep h2 h3).2.1) (fun w => (hpi w).2.1)
  have hmode_zero : ∀ k : ℤ, ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      cylMode1D (2 * k) Hc22 z = 0 ∧ cylMode1D (2 * k) Hc23 z = 0 := by
    intro k
    obtain ⟨_, _, _, _, _, _, htr_m, hf5_m⟩ := cylPSub_azimMode_zero_of_cyl b hb
      hcd22 hcd23 hcd33
      (fun _ _ h2 h3 => (hdep h2 h3).1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.2.1)
      hpi htr hf5 k
    obtain ⟨q_p, q_m, _, hqp_cd, hqm_cd, _, hfac⟩ :=
      cylMode1D_helicity_and_omega_pole_factor b W₀ f₁ hW_ht hW_ch hf₁ k
    let m : ℤ := 2 * k
    let ap : ℝ → ℂ := fun z =>
      ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z
    let am : ℝ → ℂ := fun z =>
      ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z
    let c22' : ℝ → ℂ := fun z => (cylKerrG22_1D b z : ℂ) * (ap z + am z)
    let c23' : ℝ → ℂ := fun z => Complex.I * (cylKerrSdet b : ℂ) * (ap z - am z)
    let c33' : ℝ → ℂ := fun z => -(cylKerrG33_1D b z : ℂ) * (ap z + am z)
    have hc_eq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        cylMode1D m Hc22 z = c22' z ∧
        cylMode1D m Hc23 z = c23' z ∧
        cylMode1D m Hc33 z = c33' z := by
      intro z hz
      obtain ⟨hp_eq, hm_eq, _⟩ := hfac z hz
      have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have hg22_ne : (cylKerrG22_1D b z : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by unfold cylKerrG22_1D; positivity))
      have hsdet_ne : (cylKerrSdet b : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by unfold cylKerrSdet; positivity))
      have he22 : cylMode1D m Hc22 z = c22' z := by
        dsimp only [c22', ap, am]
        rw [← hp_eq, ← hm_eq]
        field_simp [hg22_ne]; ring
      have he23 : cylMode1D m Hc23 z = c23' z := by
        have hdiff : ap z - am z =
            -Complex.I * ((cylKerrSdet b : ℂ)⁻¹ * cylMode1D m Hc23 z) := by
          dsimp only [ap, am]; rw [← hp_eq, ← hm_eq]; ring
        dsimp only [c23']; rw [hdiff]
        have h1 : Complex.I * (cylKerrSdet b : ℂ) *
            (-Complex.I * ((cylKerrSdet b : ℂ)⁻¹ * cylMode1D m Hc23 z)) =
            -(Complex.I ^ 2) * ((cylKerrSdet b : ℂ) * (cylKerrSdet b : ℂ)⁻¹) *
              cylMode1D m Hc23 z := by ring
        rw [h1, Complex.I_sq, mul_inv_cancel₀ hsdet_ne]; ring
      have he33 : cylMode1D m Hc33 z = c33' z := by
        have ht := htr_m z hz
        rw [he22] at ht
        dsimp only [c22', c33'] at ht ⊢
        apply mul_left_cancel₀ hg22_ne
        linear_combination ht
      exact ⟨he22, he23, he33⟩
    -- `cylF5RHS` depends only on values inside `cylBand4 = {|w 2| < 1}` where `cylMode1D m Hc = c'`:
    obtain ⟨hΩ, hg22_pos, hdet0⟩ := cylUnitKerrVacJet_pos_on_band b
    have hJ_bg := jetSmoothOnCyl_cylUnitKerrVacJet b hb
    obtain ⟨ec1, _, ec2, ec3, ec4, ec5⟩ :=
      genLinStages_eqOn_of_eqOn isOpen_cylBand4 mapsTo_projH4_cylBand4 hJ_bg hΩ hg22_pos hdet0
    have hjet_re : JetFieldEqOn cylBand4
        (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33'))
        (cylPSubInitJet b (azimModeRe m (cylMode1D m Hc22))
          (azimModeRe m (cylMode1D m Hc23)) (azimModeRe m (cylMode1D m Hc33))) := by
      apply mk_jetFieldEqOn; intro w hw
      have hw_ioo : w 2 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hw
      obtain ⟨e22, e23, e33⟩ := hc_eq (w 2) hw_ioo
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp only [cylPSubInitJet, azimModeRe, e22, e23, e33]
    have hjet_im : JetFieldEqOn cylBand4
        (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33'))
        (cylPSubInitJet b (azimModeIm m (cylMode1D m Hc22))
          (azimModeIm m (cylMode1D m Hc23)) (azimModeIm m (cylMode1D m Hc33))) := by
      apply mk_jetFieldEqOn; intro w hw
      have hw_ioo : w 2 ∈ Set.Ioo (-1 : ℝ) 1 := abs_lt.mp hw
      obtain ⟨e22, e23, e33⟩ := hc_eq (w 2) hw_ioo
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp only [cylPSubInitJet, azimModeIm, e22, e23, e33]
    have hf5_re_eq := ec5 (ec4 (ec3 (-unitKerrKappa b) (ec2 (-unitKerrKappa b)
      (ec1 (-2 * unitKerrKappa b) hjet_re))))
    have hf5_im_eq := ec5 (ec4 (ec3 (-unitKerrKappa b) (ec2 (-unitKerrKappa b)
      (ec1 (-2 * unitKerrKappa b) hjet_im))))
    have hq_zero := hmode k q_p q_m hqp_cd hqm_cd fun z hz φ => by
      have hw : mkVec4 0 1 z φ ∈ cylBand4 := by
        change |(mkVec4 0 1 z φ) 2| < 1; simpa [mkVec4_two, abs_lt] using hz
      have hre0 := hf5_re_eq (mkVec4 0 1 z φ) hw 0
      have hre1 := hf5_re_eq (mkVec4 0 1 z φ) hw 1
      have hre2 := hf5_re_eq (mkVec4 0 1 z φ) hw 2
      have him0 := hf5_im_eq (mkVec4 0 1 z φ) hw 0
      have him1 := hf5_im_eq (mkVec4 0 1 z φ) hw 1
      have him2 := hf5_im_eq (mkVec4 0 1 z φ) hw 2
      change cylF5RHS b (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) _ _ = cylF5RHS b _ _ _ at hre0 hre1 hre2
      change cylF5RHS b (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) _ _ = cylF5RHS b _ _ _ at him0 him1 him2
      change ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) (mkVec4 0 1 z φ) 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) (mkVec4 0 1 z φ) 2 = 0 ∧
        cylF5RHS b (cylPSubInitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) (mkVec4 0 1 z φ) 1 = 0) ∧
        ((cylKerrG22_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) (mkVec4 0 1 z φ) 0 -
          (cylKerrG33_1D b z)⁻¹ * cylF5RHS b (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) (mkVec4 0 1 z φ) 2 = 0 ∧
        cylF5RHS b (cylPSubInitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) (mkVec4 0 1 z φ) 1 = 0)
      rw [hre0, hre1, hre2, him0, him1, him2]
      exact hf5_m z hz φ
    intro z hz
    obtain ⟨hq_p0, hq_m0⟩ := hq_zero z hz
    obtain ⟨e22, e23, _⟩ := hc_eq z hz
    rw [e22, e23]
    dsimp [c22', c23', ap, am]
    rw [hq_p0, hq_m0]; simp
  exact hinj fun z hz φ =>
    ⟨hinj22 (fun k z' hz' => (hmode_zero k z' hz').1) z hz φ,
     hinj23 (fun k z' hz' => (hmode_zero k z' hz').2) z hz φ⟩

/-- **Complete 1D Smooth Helicity-Scalar Mode Reduction of `ker (subextremalQShearCLM)`**:
To prove `x = 0` for `x ∈ ker (subextremalQShearCLM b hb s)`, it suffices to show that for every
even azimuthal harmonic `m = 2 * k` (`k : ℤ`), any triple of globally smooth quotients
`q_p, q_m, q_ω ∈ C^∞([-1, 1], ℂ)` whose pole-weighted helicity-scalar amplitudes `(ap, am, cω)`
satisfy the cylindrical Stage-2 ODE vanishes on `(-1, 1)`. -/
private theorem ker_subextremalQShearCLM_modes (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (x : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4))
    (hx : subextremalQShearCLM b hb s x = 0)
    (hmode : ∀ (k : ℤ) (q_p q_m q_ω : ℝ → ℂ),
      ContDiffOn ℝ smoothOrder q_p (Set.Icc (-1 : ℝ) 1) →
      ContDiffOn ℝ smoothOrder q_m (Set.Icc (-1 : ℝ) 1) →
      ContDiffOn ℝ smoothOrder q_ω (Set.Icc (-1 : ℝ) 1) →
      let m : ℤ := 2 * k
      let ap : ℝ → ℂ := fun z =>
        ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z
      let am : ℝ → ℂ := fun z =>
        ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z
      let cω : ℝ → ℂ := fun z => ((1 - z ^ 2 : ℝ) : ℂ) ^ k.natAbs * q_ω z
      let c22 : ℝ → ℂ := fun z => (cylKerrG22_1D b z : ℂ) * (ap z + am z)
      let c23 : ℝ → ℂ := fun z => Complex.I * (cylKerrSdet b : ℂ) * (ap z - am z)
      let c33 : ℝ → ℂ := fun z => -(cylKerrG33_1D b z : ℂ) * (ap z + am z)
      let δJs_re := cylQShearSym2InitJet b (azimModeRe m c22) (azimModeRe m c23) (azimModeRe m c33)
      let δJo_re := cylQShearOmegaInitJet b (azimModeRe m cω)
      let δJs_im := cylQShearSym2InitJet b (azimModeIm m c22) (azimModeIm m c23) (azimModeIm m c33)
      let δJo_im := cylQShearOmegaInitJet b (azimModeIm m cω)
      (∀ z ∈ Set.Ioo (-1 : ℝ) 1, ∀ (φ : ℝ) (i : Fin 3),
        let w := mkVec4 0 1 z φ
        cylF2RHS b δJs_re w i + cylF2RHS b δJo_re w i = 0 ∧
        cylF2RHS b δJs_im w i + cylF2RHS b δJo_im w i = 0) →
      ∀ z ∈ Set.Ioo (-1 : ℝ) 1, q_p z = 0 ∧ q_m z = 0 ∧ q_ω z = 0) :
    x = 0 := by
  obtain ⟨f₁, f₂, g₀, hf₁, hf₂, hg₀, _, _, _, _, hpi, htr, hf2, hinj⟩ :=
    ker_subextremalQShearCLM_cylindrical b hb s x hx
  let W₀ := roundSpin2SynthSmooth f₁ f₂
  obtain ⟨_, _, _, hW_ht, hW_ch⟩ := roundSpin2SynthSmooth_props f₁ f₂ hf₁ hf₂
  let H₁ := unifPullSym2Smooth b W₀
  let ω_in := (2 : ℝ) • unifPullScalarSmooth b g₀
  let Hc22 := cylPullH22 H₁ true
  let Hc23 := cylPullH23 H₁ true
  let Hc33 := cylPullH33 H₁ true
  let ωc := cylPullOmega ω_in true
  obtain ⟨hcd22, hcd23, hcd33, hcdω⟩ := contDiffOn_cylPullH_and_omega le_rfl H₁ ω_in true
  have hdep : ∀ {x' y' : Vec4}, x' 2 = y' 2 → x' 3 = y' 3 → _ := fun h2 h3 => cylPullH_and_omega_depend_23 H₁ ω_in true h2 h3
  obtain ⟨_, _, hinj22⟩ := cylMode1D_props hcd22 (fun _ _ h2 h3 => (hdep h2 h3).1) (fun w => (hpi w).1)
  obtain ⟨_, _, hinj23⟩ := cylMode1D_props hcd23 (fun _ _ h2 h3 => (hdep h2 h3).2.1) (fun w => (hpi w).2.1)
  obtain ⟨_, _, hinjω⟩ := cylMode1D_props hcdω (fun _ _ h2 h3 => (hdep h2 h3).2.2.2) (fun w => (hpi w).2.2.2)
  have hmode_zero : ∀ k : ℤ, ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
      cylMode1D (2 * k) Hc22 z = 0 ∧
      cylMode1D (2 * k) Hc23 z = 0 ∧
      cylMode1D (2 * k) ωc z = 0 := by
    intro k
    obtain ⟨_, _, _, _, _, _, _, _, htr_m, hf2_m⟩ := cylQShear_azimMode_zero_of_cyl b hb
      hcd22 hcd23 hcd33 hcdω
      (fun _ _ h2 h3 => (hdep h2 h3).1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.2.1)
      (fun _ _ h2 h3 => (hdep h2 h3).2.2.2)
      hpi htr hf2 k
    obtain ⟨q_p, q_m, q_ω, hqp_cd, hqm_cd, hqω_cd, hfac⟩ :=
      cylMode1D_helicity_and_omega_pole_factor b W₀ g₀ hW_ht hW_ch hg₀ k
    let m : ℤ := 2 * k
    let ap : ℝ → ℂ := fun z =>
      ((1 - z : ℝ) : ℂ) ^ (k + 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k - 1).natAbs * q_p z
    let am : ℝ → ℂ := fun z =>
      ((1 - z : ℝ) : ℂ) ^ (k - 1).natAbs * ((1 + z : ℝ) : ℂ) ^ (k + 1).natAbs * q_m z
    let cω' : ℝ → ℂ := fun z => ((1 - z ^ 2 : ℝ) : ℂ) ^ k.natAbs * q_ω z
    let c22' : ℝ → ℂ := fun z => (cylKerrG22_1D b z : ℂ) * (ap z + am z)
    let c23' : ℝ → ℂ := fun z => Complex.I * (cylKerrSdet b : ℂ) * (ap z - am z)
    let c33' : ℝ → ℂ := fun z => -(cylKerrG33_1D b z : ℂ) * (ap z + am z)
    have hc_eq : ∀ z ∈ Set.Ioo (-1 : ℝ) 1,
        cylMode1D m Hc22 z = c22' z ∧
        cylMode1D m Hc23 z = c23' z ∧
        cylMode1D m Hc33 z = c33' z ∧
        cylMode1D m ωc z = cω' z := by
      intro z hz
      obtain ⟨hp_eq, hm_eq, hω_eq⟩ := hfac z hz
      have h1mz2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      have hg22_ne : (cylKerrG22_1D b z : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by unfold cylKerrG22_1D; positivity))
      have hsdet_ne : (cylKerrSdet b : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (ne_of_gt (by unfold cylKerrSdet; positivity))
      have he22 : cylMode1D m Hc22 z = c22' z := by
        dsimp only [c22', ap, am]
        rw [← hp_eq, ← hm_eq]
        field_simp [hg22_ne]; ring
      have he23 : cylMode1D m Hc23 z = c23' z := by
        have hdiff : ap z - am z =
            -Complex.I * ((cylKerrSdet b : ℂ)⁻¹ * cylMode1D m Hc23 z) := by
          dsimp only [ap, am]; rw [← hp_eq, ← hm_eq]; ring
        dsimp only [c23']; rw [hdiff]
        have h1 : Complex.I * (cylKerrSdet b : ℂ) *
            (-Complex.I * ((cylKerrSdet b : ℂ)⁻¹ * cylMode1D m Hc23 z)) =
            -(Complex.I ^ 2) * ((cylKerrSdet b : ℂ) * (cylKerrSdet b : ℂ)⁻¹) *
              cylMode1D m Hc23 z := by ring
        rw [h1, Complex.I_sq, mul_inv_cancel₀ hsdet_ne]; ring
      have he33 : cylMode1D m Hc33 z = c33' z := by
        have ht := htr_m z hz
        rw [he22] at ht
        dsimp only [c22', c33'] at ht ⊢
        apply mul_left_cancel₀ hg22_ne
        linear_combination ht
      exact ⟨he22, he23, he33, hω_eq⟩
    obtain ⟨hΩ, hg22_pos, hdet0⟩ := cylUnitKerrVacJet_pos_on_band b
    have hJ_bg := jetSmoothOnCyl_cylUnitKerrVacJet b hb
    obtain ⟨ec1, ec2, _, _, _, _⟩ :=
      genLinStages_eqOn_of_eqOn isOpen_cylBand4 mapsTo_projH4_cylBand4 hJ_bg hΩ hg22_pos hdet0
    have hjets_re : JetFieldEqOn cylBand4
        (cylQShearSym2InitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33'))
        (cylQShearSym2InitJet b (azimModeRe m (cylMode1D m Hc22))
          (azimModeRe m (cylMode1D m Hc23)) (azimModeRe m (cylMode1D m Hc33))) := by
      apply mk_jetFieldEqOn; intro w hw
      obtain ⟨e22, e23, e33, _⟩ := hc_eq (w 2) (abs_lt.mp hw)
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp only [cylQShearSym2InitJet, azimModeRe, e22, e23, e33]
    have hjeto_re : JetFieldEqOn cylBand4
        (cylQShearOmegaInitJet b (azimModeRe m cω'))
        (cylQShearOmegaInitJet b (azimModeRe m (cylMode1D m ωc))) := by
      apply mk_jetFieldEqOn; intro w hw
      obtain ⟨_, _, _, eω⟩ := hc_eq (w 2) (abs_lt.mp hw)
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp [cylQShearOmegaInitJet, azimModeRe]; rw [eω]
    have hjets_im : JetFieldEqOn cylBand4
        (cylQShearSym2InitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33'))
        (cylQShearSym2InitJet b (azimModeIm m (cylMode1D m Hc22))
          (azimModeIm m (cylMode1D m Hc23)) (azimModeIm m (cylMode1D m Hc33))) := by
      apply mk_jetFieldEqOn; intro w hw
      obtain ⟨e22, e23, e33, _⟩ := hc_eq (w 2) (abs_lt.mp hw)
      refine ⟨rfl, ?_, ?_, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
        simp only [cylQShearSym2InitJet, azimModeIm, e22, e23, e33]
    have hjeto_im : JetFieldEqOn cylBand4
        (cylQShearOmegaInitJet b (azimModeIm m cω'))
        (cylQShearOmegaInitJet b (azimModeIm m (cylMode1D m ωc))) := by
      apply mk_jetFieldEqOn; intro w hw
      obtain ⟨_, _, _, eω⟩ := hc_eq (w 2) (abs_lt.mp hw)
      refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      dsimp [cylQShearOmegaInitJet, azimModeIm]; rw [eω]
    have hfs_re := ec2 (ec1 (-unitKerrKappa b) hjets_re)
    have hfo_re := ec2 (ec1 (-unitKerrKappa b) hjeto_re)
    have hfs_im := ec2 (ec1 (-unitKerrKappa b) hjets_im)
    have hfo_im := ec2 (ec1 (-unitKerrKappa b) hjeto_im)
    have hq_zero := hmode k q_p q_m q_ω hqp_cd hqm_cd hqω_cd fun z hz φ i => by
      have hw : mkVec4 0 1 z φ ∈ cylBand4 := by
        change |(mkVec4 0 1 z φ) 2| < 1; simpa [mkVec4_two, abs_lt] using hz
      have es_re := hfs_re (mkVec4 0 1 z φ) hw i
      have eo_re := hfo_re (mkVec4 0 1 z φ) hw i
      have es_im := hfs_im (mkVec4 0 1 z φ) hw i
      have eo_im := hfo_im (mkVec4 0 1 z φ) hw i
      change cylF2RHS b (cylQShearSym2InitJet b (azimModeRe m c22') (azimModeRe m c23') (azimModeRe m c33')) (mkVec4 0 1 z φ) i +
          cylF2RHS b (cylQShearOmegaInitJet b (azimModeRe m cω')) (mkVec4 0 1 z φ) i = 0 ∧
        cylF2RHS b (cylQShearSym2InitJet b (azimModeIm m c22') (azimModeIm m c23') (azimModeIm m c33')) (mkVec4 0 1 z φ) i +
          cylF2RHS b (cylQShearOmegaInitJet b (azimModeIm m cω')) (mkVec4 0 1 z φ) i = 0
      change cylF2RHS b _ _ _ = cylF2RHS b _ _ _ at es_re eo_re es_im eo_im
      rw [es_re, eo_re, es_im, eo_im]
      exact hf2_m z hz φ i
    intro z hz
    obtain ⟨hq_p0, hq_m0, hq_ω0⟩ := hq_zero z hz
    obtain ⟨e22, e23, _, eω⟩ := hc_eq z hz
    rw [e22, e23, eω]
    dsimp [c22', c23', cω', ap, am]
    rw [hq_p0, hq_m0, hq_ω0]; simp
  exact hinj fun z hz φ =>
    ⟨hinj22 (fun k z' hz' => (hmode_zero k z' hz').1) z hz φ,
     hinj23 (fun k z' hz' => (hmode_zero k z' hz').2.1) z hz φ,
     hinjω (fun k z' hz' => (hmode_zero k z' hz').2.2) z hz φ⟩

end TruthMines.SubextremalKerrHorizonGluing
end
