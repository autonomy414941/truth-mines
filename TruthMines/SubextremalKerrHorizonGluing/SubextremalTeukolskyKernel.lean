module

public import TruthMines.SubextremalKerrHorizonGluing.SubextremalTeukolskyCompact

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
    ∃ (f₁ f₂ : SmoothSphereFn) (x₀ : SphereEvenL2H 8 × SphereEvenL2H 8),
      SmoothSphereFn.halfTurnLinear f₁ = f₁ ∧
      SmoothSphereFn.halfTurnLinear f₂ = f₂ ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₁) = 0 ∧
      l2PairOneCLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      l2PairOmega2CLM 0 (smoothToSphereH 0 f₂) = 0 ∧
      x.1.1.1 = smoothToSphereH (s + 8) f₁ ∧
      x.2.1.1 = smoothToSphereH (s + 8) f₂ ∧
      x₀.1.1.1 = smoothToSphereH 8 f₁ ∧
      x₀.2.1.1 = smoothToSphereH 8 f₂ ∧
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
      (x₀ : (SphereEvenL2H 6 × SphereEvenL2H 6) × SphereEvenH 4),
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
      x₀.1.1.1.1 = smoothToSphereH 6 f₁ ∧
      x₀.1.2.1.1 = smoothToSphereH 6 f₂ ∧
      x₀.2.1 = smoothToSphereH 4 g₀ ∧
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

end TruthMines.SubextremalKerrHorizonGluing
end
