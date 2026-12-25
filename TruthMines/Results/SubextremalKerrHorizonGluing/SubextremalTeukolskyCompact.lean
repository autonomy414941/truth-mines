module

public import TruthMines.Results.SubextremalKerrHorizonGluing.SubextremalTeukolskyUniformize

/-!
# Full `+1` Sobolev Smoothing and Rellich Compactness of `𝒬_shear - 𝒬_principal` and `𝒫_sub - 𝒫_principal`

Combines the Stage 1–5 top-symbol identities and the six uniformized 2nd-order `+1` smoothing
theorems with the constant-coefficient elliptic principal models `qShearPrincipalEquiv` and
`pSubPrincipalEquiv` to establish Rellich `IsCompactOperator` perturbation across all `b ∈ (-1, 1)`.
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

/-! ### 4C-3c. Full `+1` Sobolev Smoothing and Rellich Compactness of `𝒬_shear - 𝒬_principal` and `𝒫_sub - 𝒫_principal` -/

lemma FactorsThroughSym2KillingIncl.comp_left_of_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s : ℕ} {D₀ : Sym2KillingH r →L[ℝ] Sym2KillingH s}
    {D₁ : Sym2KillingH (r + 1) →L[ℝ] Sym2KillingH (s + 1)}
    (hcomm : D₀.comp (sym2KillingIncl (r + 1) r (by omega)) =
      (sym2KillingIncl (s + 1) s (by omega)).comp D₁)
    {T : E →L[ℝ] Sym2KillingH r} (hT : FactorsThroughSym2KillingIncl r T) :
    FactorsThroughSym2KillingIncl s (D₀.comp T) := by
  rcases hT with ⟨R, rfl⟩
  exact ⟨D₁.comp R, by rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.comp_assoc]⟩

lemma FactorsThroughSym2KillingIncl.toSphere_of_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s : ℕ} {D₀ : Sym2KillingH r →L[ℝ] SphereH s}
    {D₁ : Sym2KillingH (r + 1) →L[ℝ] SphereH (s + 1)}
    (hcomm : D₀.comp (sym2KillingIncl (r + 1) r (by omega)) =
      (sphereIncl (s + 1) s (by omega)).comp D₁)
    {T : E →L[ℝ] Sym2KillingH r} (hT : FactorsThroughSym2KillingIncl r T) :
    FactorsThroughSphereIncl s (D₀.comp T) := by
  rcases hT with ⟨R, rfl⟩
  exact ⟨D₁.comp R, by rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.comp_assoc]⟩

lemma FactorsThroughSphereIncl.toSym2Killing_of_comm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r s : ℕ} {D₀ : SphereH r →L[ℝ] Sym2KillingH s}
    {D₁ : SphereH (r + 1) →L[ℝ] Sym2KillingH (s + 1)}
    (hcomm : D₀.comp (sphereIncl (r + 1) r (by omega)) =
      (sym2KillingIncl (s + 1) s (by omega)).comp D₁)
    {T : E →L[ℝ] SphereH r} (hT : FactorsThroughSphereIncl r T) :
    FactorsThroughSym2KillingIncl s (D₀.comp T) := by
  rcases hT with ⟨R, rfl⟩
  exact ⟨D₁.comp R, by rw [← ContinuousLinearMap.comp_assoc, hcomm, ContinuousLinearMap.comp_assoc]⟩

lemma evenRetractCLM_comp_sphereIncl (s r : ℕ) (hrs : r ≤ s) :
    (evenRetractCLM r).comp (sphereIncl s r hrs) =
      (sphereEvenIncl s r hrs).comp (evenRetractCLM s) := by
  refine ContinuousLinearMap.ext fun u => Subtype.ext ?_
  simp only [ContinuousLinearMap.comp_apply, coe_evenRetractCLM_apply, coe_sphereEvenIncl_apply,
    evenProjH, _root_.smul_apply, _root_.add_apply, ContinuousLinearMap.id_apply,
    map_smul, map_add, halfTurnCLM_sphereIncl]

lemma retractEvenL2CLM_comp_sphereEvenIncl (s r : ℕ) (hrs : r ≤ s) :
    (retractEvenL2CLM r).comp (sphereEvenIncl s r hrs) =
      (sphereEvenL2Incl s r hrs).comp (retractEvenL2CLM s) := by
  refine ContinuousLinearMap.ext fun u => Subtype.ext (Subtype.ext ?_)
  have h1 := congrFun (congrArg DFunLike.coe (l2PairOneCLM_comp_incl s r hrs)) u.1
  have h2 := congrFun (congrArg DFunLike.coe (l2PairOmega2CLM_comp_incl s r hrs)) u.1
  dsimp at h1 h2
  change (projEvenL2CLM r (sphereEvenIncl s r hrs u)).1 =
    sphereIncl s r hrs ((projEvenL2CLM s u).1)
  rw [coe_projEvenL2CLM_apply, coe_projEvenL2CLM_apply, coe_sphereEvenIncl_apply,
      map_sub, map_sub, map_smul, map_smul, sphereIncl_smooth, sphereIncl_smooth, h1, h2]

lemma retractEvenL2_evenRetract_comp_sphereIncl (s r : ℕ) (hrs : r ≤ s) :
    ((retractEvenL2CLM r).comp (evenRetractCLM r)).comp (sphereIncl s r hrs) =
      (sphereEvenL2Incl s r hrs).comp ((retractEvenL2CLM s).comp (evenRetractCLM s)) := by
  rw [ContinuousLinearMap.comp_assoc, evenRetractCLM_comp_sphereIncl,
      ← ContinuousLinearMap.comp_assoc, retractEvenL2CLM_comp_sphereEvenIncl,
      ContinuousLinearMap.comp_assoc]

lemma isCompactOperator_prod {E F₁ F₂ : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {A : E →L[ℝ] F₁} {B : E →L[ℝ] F₂}
    (hA : IsCompactOperator A) (hB : IsCompactOperator B) :
    IsCompactOperator (A.prod B) := by
  have heq : A.prod B =
      (ContinuousLinearMap.inl ℝ F₁ F₂).comp A + (ContinuousLinearMap.inr ℝ F₁ F₂).comp B := by
    ext x <;> simp
  rw [heq]
  exact (hA.clm_comp (ContinuousLinearMap.inl ℝ F₁ F₂)).add
    (hB.clm_comp (ContinuousLinearMap.inr ℝ F₁ F₂))

/-- Ambient `SphereH` powers `(1 - Δ_γ)²`, `(1 - Δ_γ)³`, `(1 - Δ_γ)⁴`. -/
def oneSubLapSqH (r : ℕ) : SphereH (r + 4) →L[ℝ] SphereH r :=
  (oneSubSphereLapCLM r).comp (oneSubSphereLapCLM (r + 2))

def oneSubLapCubeH (r : ℕ) : SphereH (r + 6) →L[ℝ] SphereH r :=
  (oneSubSphereLapCLM r).comp (oneSubLapSqH (r + 2))

def oneSubLapPow4H (r : ℕ) : SphereH (r + 8) →L[ℝ] SphereH r :=
  (oneSubSphereLapCLM r).comp (oneSubLapCubeH (r + 2))

lemma factorsThroughSphereIncl_half_lap_biharmonic_sub_cube (r : ℕ) :
    FactorsThroughSphereIncl r
      ((1 / 2 : ℝ) • ((sphereLapH r).comp (biharmonicSpin2H (r + 2))) -
       (-1 / 4 : ℝ) • oneSubLapCubeH r) := by
  have heq :
      (1 / 2 : ℝ) • ((sphereLapH r).comp (biharmonicSpin2H (r + 2))) -
        (-1 / 4 : ℝ) • oneSubLapCubeH r =
      (sphereIncl (r + 2) r (by omega)).comp
        ((5 / 4 : ℝ) • oneSubLapSqH (r + 2) -
         (7 / 4 : ℝ) • ((oneSubSphereLapCLM (r + 2)).comp (sphereIncl (r + 6) (r + 4) (by omega))) +
         (3 / 4 : ℝ) • sphereIncl (r + 6) (r + 2) (by omega)) := by
    apply clm_eq_of_smoothToSphereH_eq; intro f
    unfold oneSubLapCubeH oneSubLapSqH
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, biharmonicSpin2H_smooth, sphereLapH_smooth,
      oneSubSphereLapCLM_smooth, sphereIncl_smooth,
      ← smoothToSphereH_smul, ← smoothToSphereH_sub, ← smoothToSphereH_add,
      map_sub, map_add, LinearMap.map_smul]
    congr 1; ext ch p
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart]
    ring
  rw [heq]
  exact FactorsThroughSphereIncl.of_incl_le (by omega : r + 1 ≤ r + 2) _

lemma factorsThroughSphereIncl_two_biharmonic_sub_sq (r : ℕ) :
    FactorsThroughSphereIncl r ((2 : ℝ) • biharmonicSpin2H r - oneSubLapSqH r) := by
  have heq :
      (2 : ℝ) • biharmonicSpin2H r - oneSubLapSqH r =
      (sphereIncl (r + 2) r (by omega)).comp
        ((-4 : ℝ) • oneSubSphereLapCLM (r + 2) +
         (3 : ℝ) • sphereIncl (r + 4) (r + 2) (by omega)) := by
    apply clm_eq_of_smoothToSphereH_eq; intro f
    unfold oneSubLapSqH
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, biharmonicSpin2H_smooth,
      oneSubSphereLapCLM_smooth, sphereIncl_smooth,
      ← smoothToSphereH_smul, ← smoothToSphereH_sub, ← smoothToSphereH_add,
      map_sub, map_add, LinearMap.map_smul]
    congr 1; ext ch p
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart]
    ring
  rw [heq]
  exact FactorsThroughSphereIncl.of_incl_le (by omega : r + 1 ≤ r + 2) _

lemma factorsThroughSphereIncl_two_lap_sub_neg_two_oneSubLap (r : ℕ) :
    FactorsThroughSphereIncl r
      ((2 : ℝ) • sphereLapH r - (-2 : ℝ) • oneSubSphereLapCLM r) := by
  have heq :
      (2 : ℝ) • sphereLapH r - (-2 : ℝ) • oneSubSphereLapCLM r =
      (sphereIncl (r + 2) r (by omega)).comp ((2 : ℝ) • ContinuousLinearMap.id ℝ (SphereH (r + 2))) := by
    apply clm_eq_of_smoothToSphereH_eq; intro f
    simp only [_root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, sphereLapH_smooth, oneSubSphereLapCLM_smooth, sphereIncl_smooth,
      ← smoothToSphereH_smul, ← smoothToSphereH_sub]
    congr 1; ext ch p
    simp only [SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart]
    ring
  rw [heq]
  exact FactorsThroughSphereIncl.of_incl_le (by omega : r + 1 ≤ r + 2) _

lemma factorsThroughSphereIncl_pSub_u1_poly_sub (r : ℕ) :
    FactorsThroughSphereIncl r
      ((1 / 2 : ℝ) • ((sphereLapH r).comp ((sphereLapH (r + 2)).comp (biharmonicSpin2H (r + 4)))) -
       (2 : ℝ) • ((biharmonicSpin2H r).comp (biharmonicSpin2H (r + 4))) -
       (-1 / 4 : ℝ) • oneSubLapPow4H r) := by
  have heq :
      (1 / 2 : ℝ) • ((sphereLapH r).comp ((sphereLapH (r + 2)).comp (biharmonicSpin2H (r + 4)))) -
        (2 : ℝ) • ((biharmonicSpin2H r).comp (biharmonicSpin2H (r + 4))) -
        (-1 / 4 : ℝ) • oneSubLapPow4H r =
      (sphereIncl (r + 2) r (by omega)).comp
        ((10 / 4 : ℝ) • oneSubLapCubeH (r + 2) -
         (32 / 4 : ℝ) • ((oneSubLapSqH (r + 2)).comp (sphereIncl (r + 8) (r + 6) (by omega))) +
         (38 / 4 : ℝ) • ((oneSubSphereLapCLM (r + 2)).comp (sphereIncl (r + 8) (r + 4) (by omega))) -
         (15 / 4 : ℝ) • sphereIncl (r + 8) (r + 2) (by omega)) := by
    apply clm_eq_of_smoothToSphereH_eq; intro f
    unfold oneSubLapPow4H oneSubLapCubeH oneSubLapSqH
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, biharmonicSpin2H_smooth, sphereLapH_smooth,
      oneSubSphereLapCLM_smooth, sphereIncl_smooth,
      ← smoothToSphereH_smul, ← smoothToSphereH_sub, ← smoothToSphereH_add,
      map_sub, map_add, LinearMap.map_smul]
    congr 1; ext ch p
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart]
    ring
  rw [heq]
  exact FactorsThroughSphereIncl.of_incl_le (by omega : r + 1 ≤ r + 2) _

lemma factorsThroughSphereIncl_pSub_u2_poly_sub (r : ℕ) :
    FactorsThroughSphereIncl r
      ((-1 / 2 : ℝ) • ((sphereLapH r).comp ((sphereLapH (r + 2)).comp (biharmonicSpin2H (r + 4)))) -
       (-1 / 4 : ℝ) • oneSubLapPow4H r) := by
  have heq :
      (-1 / 2 : ℝ) • ((sphereLapH r).comp ((sphereLapH (r + 2)).comp (biharmonicSpin2H (r + 4)))) -
        (-1 / 4 : ℝ) • oneSubLapPow4H r =
      (sphereIncl (r + 2) r (by omega)).comp
        ((6 / 4 : ℝ) • oneSubLapCubeH (r + 2) -
         (12 / 4 : ℝ) • ((oneSubLapSqH (r + 2)).comp (sphereIncl (r + 8) (r + 6) (by omega))) +
         (10 / 4 : ℝ) • ((oneSubSphereLapCLM (r + 2)).comp (sphereIncl (r + 8) (r + 4) (by omega))) -
         (3 / 4 : ℝ) • sphereIncl (r + 8) (r + 2) (by omega)) := by
    apply clm_eq_of_smoothToSphereH_eq; intro f
    unfold oneSubLapPow4H oneSubLapCubeH oneSubLapSqH
    simp only [_root_.sub_apply, _root_.add_apply, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, biharmonicSpin2H_smooth, sphereLapH_smooth,
      oneSubSphereLapCLM_smooth, sphereIncl_smooth,
      ← smoothToSphereH_smul, ← smoothToSphereH_sub, ← smoothToSphereH_add,
      map_sub, map_add, LinearMap.map_smul]
    congr 1; ext ch p
    simp only [SmoothSphereFn.add_chart, SmoothSphereFn.sub_chart, SmoothSphereFn.smul_chart]
    ring
  rw [heq]
  exact FactorsThroughSphereIncl.of_incl_le (by omega : r + 1 ≤ r + 2) _

lemma sym2KillingLapH_comp_sym2KillingIncl (s r : ℕ) (hrs : r ≤ s) :
    (sym2KillingLapH r).comp (sym2KillingIncl (s + 2) (r + 2) (by omega)) =
      (sym2KillingIncl s r hrs).comp (sym2KillingLapH s) := by
  ext T a d
  exact congrFun (congrArg DFunLike.coe (sphereLapH_comp_sphereIncl s r hrs)) (T a d)

/-- Product Sobolev inclusion `(SphereEvenL2H r₁ × SphereEvenL2H r₁) →L[ℝ] (SphereEvenL2H r₂ × SphereEvenL2H r₂)`. -/
def pSubSpaceIncl (r₁ r₂ : ℕ) (h : r₂ ≤ r₁) :
    (SphereEvenL2H r₁ × SphereEvenL2H r₁) →L[ℝ] (SphereEvenL2H r₂ × SphereEvenL2H r₂) :=
  ((sphereEvenL2Incl r₁ r₂ h).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((sphereEvenL2Incl r₁ r₂ h).comp (ContinuousLinearMap.snd ℝ _ _))

lemma isCompactOperator_pSubSpaceIncl {r₁ r₂ : ℕ} (h : r₂ < r₁) :
    IsCompactOperator (pSubSpaceIncl r₁ r₂ (le_of_lt h)) :=
  isCompactOperator_prod
    ((isCompactOperator_sphereEvenL2Incl h).comp_clm _)
    ((isCompactOperator_sphereEvenL2Incl h).comp_clm _)

/-- Codomain Sobolev inclusion for `subextremalQShearCLM`. -/
def qShearCodomainIncl (s₁ s₂ : ℕ) (h : s₂ ≤ s₁) :
    ((SphereEvenL2H s₁ × SphereEvenL2H s₁) × SphereEvenH (s₁ + 2)) →L[ℝ]
      ((SphereEvenL2H s₂ × SphereEvenL2H s₂) × SphereEvenH (s₂ + 2)) :=
  ((pSubSpaceIncl s₁ s₂ h).comp (ContinuousLinearMap.fst ℝ _ _)).prod
    ((sphereEvenIncl (s₁ + 2) (s₂ + 2) (by omega)).comp (ContinuousLinearMap.snd ℝ _ _))

lemma isCompactOperator_qShearCodomainIncl {s₁ s₂ : ℕ} (h : s₂ < s₁) :
    IsCompactOperator (qShearCodomainIncl s₁ s₂ (le_of_lt h)) :=
  isCompactOperator_prod
    ((isCompactOperator_pSubSpaceIncl h).comp_clm _)
    ((isCompactOperator_sphereEvenIncl (by omega : s₂ + 2 < s₁ + 2)).comp_clm _)

private lemma qShear_out1_halg
    {Dom E₂ S₀ S₂ S₄ S₆ : Type*}
    [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [NormedAddCommGroup S₄] [NormedSpace ℝ S₄]
    [NormedAddCommGroup S₆] [NormedSpace ℝ S₆]
    (Div0 : E₂ →L[ℝ] S₀) (S2 M2 : Dom →L[ℝ] E₂)
    (Lap0 : S₂ →L[ℝ] S₀) (Bih2 : S₆ →L[ℝ] S₂) (Cube0 : S₆ →L[ℝ] S₀)
    (Bih0 Sq0 : S₄ →L[ℝ] S₀) (fst_u1 : Dom →L[ℝ] S₆) (trd_G : Dom →L[ℝ] S₄)
    (hsimp1 : (-1 / 2 : ℝ) • (Div0.comp M2) =
      (1 / 2 : ℝ) • (Lap0.comp (Bih2.comp fst_u1)) + (2 : ℝ) • (Bih0.comp trd_G)) :
    (-1 / 2 : ℝ) • (Div0.comp S2) -
      ((-1 / 4 : ℝ) • (Cube0.comp fst_u1) + Sq0.comp trd_G) =
    (-1 / 2 : ℝ) • (Div0.comp (S2 - M2)) +
      (((1 / 2 : ℝ) • (Lap0.comp Bih2) - (-1 / 4 : ℝ) • Cube0).comp fst_u1) +
      (((2 : ℝ) • Bih0 - Sq0).comp trd_G) := by
  have hs : (-1 / 2 : ℝ) • (Div0.comp (S2 - M2)) =
      (-1 / 2 : ℝ) • (Div0.comp S2) - (-1 / 2 : ℝ) • (Div0.comp M2) := by
    ext x; simp [smul_sub]
  rw [hs, hsimp1]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_assoc]
  module

private lemma qShear_out2_halg
    {Dom E₂ E₄ S₀ S₂ S₆ : Type*}
    [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [NormedAddCommGroup S₆] [NormedSpace ℝ S₆]
    (Curl0 : E₂ →L[ℝ] S₀) (S2 M2 : Dom →L[ℝ] E₂) (LapE2 : E₄ →L[ℝ] E₂)
    (Lap0 : S₂ →L[ℝ] S₀) (Curl2 : E₄ →L[ℝ] S₂) (W0 : Dom →L[ℝ] E₄)
    (Bih2 : S₆ →L[ℝ] S₂) (Cube0 : S₆ →L[ℝ] S₀) (snd_u2 : Dom →L[ℝ] S₆)
    (hsimp2 : (-1 / 2 : ℝ) • (Curl0.comp M2) = (1 / 2 : ℝ) • (Curl0.comp (LapE2.comp W0)))
    (hcurl : Lap0.comp (Curl2.comp W0) = Lap0.comp (Bih2.comp snd_u2)) :
    (-1 / 2 : ℝ) • (Curl0.comp S2) - (-1 / 4 : ℝ) • (Cube0.comp snd_u2) =
    (-1 / 2 : ℝ) • (Curl0.comp (S2 - M2)) +
      (1 / 2 : ℝ) • ((Curl0.comp LapE2 - Lap0.comp Curl2).comp W0) +
      (((1 / 2 : ℝ) • (Lap0.comp Bih2) - (-1 / 4 : ℝ) • Cube0).comp snd_u2) := by
  have hs : (-1 / 2 : ℝ) • (Curl0.comp (S2 - M2)) =
      (-1 / 2 : ℝ) • (Curl0.comp S2) - (-1 / 2 : ℝ) • (Curl0.comp M2) := by
    ext x; simp [smul_sub]
  rw [hs, hsimp2]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp,
    ContinuousLinearMap.comp_assoc, hcurl]
  module

private lemma qShear_out3_halg
    {Dom E₂ E₄ S₂ S₄ S₆ : Type*}
    [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [NormedAddCommGroup S₄] [NormedSpace ℝ S₄]
    [NormedAddCommGroup S₆] [NormedSpace ℝ S₆]
    (UTr2 : E₂ →L[ℝ] S₂) (F2 : Dom →L[ℝ] E₂) (Div2 : E₄ →L[ℝ] S₂) (W0 : Dom →L[ℝ] E₄)
    (Bih2 Sq2 : S₆ →L[ℝ] S₂) (fst_u1 : Dom →L[ℝ] S₆)
    (Lap2 OneSub2 : S₄ →L[ℝ] S₂) (trd_G : Dom →L[ℝ] S₄)
    (hdiv : Div2.comp W0 = Bih2.comp fst_u1) :
    (-1 / 2 : ℝ) • (UTr2.comp F2) - (Sq2.comp fst_u1 - (2 : ℝ) • (OneSub2.comp trd_G)) =
    (-1 / 2 : ℝ) • (UTr2.comp F2 - ((-4 : ℝ) • (Div2.comp W0) + (-4 : ℝ) • (Lap2.comp trd_G))) +
      (((2 : ℝ) • Bih2 - Sq2).comp fst_u1) +
      (((2 : ℝ) • Lap2 - (-2 : ℝ) • OneSub2).comp trd_G) := by
  rw [hdiv]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp]
  module

private lemma divDivKillingH_tracefreeHessSym2H (r : ℕ) (u : SphereH (r + 4)) :
    divDivKillingH r (tracefreeHessSym2H (r + 2) u) = biharmonicSpin2H r u :=
  (round_spin2_hodge_identities_H r u).1

private lemma curlDivKillingH_tracefreeHessSym2H (r : ℕ) (u : SphereH (r + 4)) :
    curlDivKillingH r (tracefreeHessSym2H (r + 2) u) = 0 :=
  (round_spin2_hodge_identities_H r u).2.2.1

private lemma clm_decomp_comp_right
    {Dom E₄ S₄ E₆ : Type*}
    [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    [NormedAddCommGroup S₄] [NormedSpace ℝ S₄]
    [NormedAddCommGroup E₆] [NormedSpace ℝ E₆]
    (KF : E₆ →L[ℝ] E₄) (H2 : Dom →L[ℝ] E₆) (K_op : Dom →L[ℝ] E₄)
    (UW PushTf : E₄ →L[ℝ] E₄) (UTr : S₄ →L[ℝ] E₄) (PushTr : E₄ →L[ℝ] S₄)
    (hKop : K_op = KF.comp H2)
    (hdec : KF = UW.comp (PushTf.comp KF) + UTr.comp (PushTr.comp KF)) :
    K_op = UW.comp (PushTf.comp K_op) + UTr.comp (PushTr.comp K_op) := by
  ext x
  have e := congrFun (congrArg DFunLike.coe hdec) (H2 x)
  have ek := congrFun (congrArg DFunLike.coe hKop) x
  dsimp at e ek ⊢
  rw [ek, ← ek]; simpa [ek] using e

private lemma pSub_halg_helper
    {Dom E₂ E₄ S₄ : Type*}
    [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    [NormedAddCommGroup S₄] [NormedSpace ℝ S₄]
    (U3 : E₂ →L[ℝ] E₂) (BK : E₄ →L[ℝ] E₂)
    (F5 S5 BW1_H2 R3_H2 : Dom →L[ℝ] E₂)
    (UW PushTf RTf4 : E₄ →L[ℝ] E₄) (K_op Lap4_W0 Comm4_W0 : Dom →L[ℝ] E₄)
    (RTf2 : E₂ →L[ℝ] E₂) (Lap2 : E₄ →L[ℝ] E₂)
    (UTr : S₄ →L[ℝ] E₄) (PushTr : E₄ →L[ℝ] S₄) (Div4_W0 : Dom →L[ℝ] S₄)
    (Hess2 : S₄ →L[ℝ] E₂)
    (hS5_def : S5 = U3.comp F5)
    (hF5_def : F5 = BK.comp K_op + BW1_H2 + R3_H2)
    (hK : K_op = UW.comp (PushTf.comp K_op) + UTr.comp (PushTr.comp K_op))
    (hComm4 : Comm4_W0 = Lap4_W0 - RTf4.comp Lap4_W0) :
    S5 - (Lap2.comp Lap4_W0 + (-4 : ℝ) • (Hess2.comp Div4_W0)) =
    (U3.comp BK).comp (UW.comp (PushTf.comp K_op - RTf4.comp Lap4_W0)) +
      ((U3.comp (BK.comp (UW.comp RTf4)) - RTf2.comp Lap2).comp Lap4_W0) -
      ((Lap2.comp RTf4 - RTf2.comp Lap2).comp Lap4_W0) -
      (Lap2.comp Comm4_W0) +
      (U3.comp BK).comp (UTr.comp (PushTr.comp K_op - (4 : ℝ) • Div4_W0)) +
      (4 : ℝ) • (((U3.comp (BK.comp UTr) - (-1 : ℝ) • Hess2)).comp Div4_W0) +
      U3.comp BW1_H2 +
      U3.comp R3_H2 := by
  have hk : ∀ x, K_op x = UW (PushTf (K_op x)) + UTr (PushTr (K_op x)) :=
    fun x => congrFun (congrArg DFunLike.coe hK) x
  rw [hS5_def, hF5_def, hComm4]
  ext x
  simp only [ContinuousLinearMap.comp_apply, _root_.add_apply, _root_.sub_apply,
    _root_.smul_apply, map_add, map_sub, map_smul]
  conv_lhs => rw [hk x]
  simp only [map_add]
  module

private lemma pSub_out1_halg
    {Dom E₂ S₀ S₈ : Type*}
    [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    [NormedAddCommGroup S₈] [NormedSpace ℝ S₈]
    (Div0 : E₂ →L[ℝ] S₀) (S5 M5 : Dom →L[ℝ] E₂)
    (P0 Pow4 : S₈ →L[ℝ] S₀) (fst_u1 : Dom →L[ℝ] S₈)
    (hsimp1 : (1 / 2 : ℝ) • (Div0.comp M5) = P0.comp fst_u1) :
    (1 / 2 : ℝ) • (Div0.comp S5) - (-1 / 4 : ℝ) • (Pow4.comp fst_u1) =
    (1 / 2 : ℝ) • (Div0.comp (S5 - M5)) + ((P0 - (-1 / 4 : ℝ) • Pow4).comp fst_u1) := by
  have hs : (1 / 2 : ℝ) • (Div0.comp (S5 - M5)) =
      (1 / 2 : ℝ) • (Div0.comp S5) - (1 / 2 : ℝ) • (Div0.comp M5) := by
    ext x; simp [smul_sub]
  rw [hs, hsimp1]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.smul_comp]
  module

private lemma pSub_out2_halg
    {Dom E₂ E₄ E₆ S₀ S₂ S₄ S₈ : Type*}
    [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E₄] [NormedSpace ℝ E₄]
    [NormedAddCommGroup E₆] [NormedSpace ℝ E₆]
    [NormedAddCommGroup S₀] [NormedSpace ℝ S₀]
    [NormedAddCommGroup S₂] [NormedSpace ℝ S₂]
    [NormedAddCommGroup S₄] [NormedSpace ℝ S₄]
    [NormedAddCommGroup S₈] [NormedSpace ℝ S₈]
    (Curl0 : E₂ →L[ℝ] S₀) (S5 M5 : Dom →L[ℝ] E₂)
    (LapE2 : E₄ →L[ℝ] E₂) (LapE4 : E₆ →L[ℝ] E₄) (W0 : Dom →L[ℝ] E₆)
    (Lap0 : S₂ →L[ℝ] S₀) (Curl2 : E₄ →L[ℝ] S₂)
    (Lap2 : S₄ →L[ℝ] S₂) (Curl4 : E₆ →L[ℝ] S₄)
    (Bih4 : S₈ →L[ℝ] S₄) (Pow4 : S₈ →L[ℝ] S₀) (snd_u2 : Dom →L[ℝ] S₈)
    (hsimp2 : (-1 / 2 : ℝ) • (Curl0.comp M5) =
      (-1 / 2 : ℝ) • (Curl0.comp (LapE2.comp (LapE4.comp W0))))
    (hcurl : Curl4.comp W0 = Bih4.comp snd_u2) :
    (-1 / 2 : ℝ) • (Curl0.comp S5) - (-1 / 4 : ℝ) • (Pow4.comp snd_u2) =
    (-1 / 2 : ℝ) • (Curl0.comp (S5 - M5)) +
      (-1 / 2 : ℝ) • ((Curl0.comp LapE2 - Lap0.comp Curl2).comp (LapE4.comp W0)) +
      (-1 / 2 : ℝ) • (Lap0.comp ((Curl2.comp LapE4 - Lap2.comp Curl4).comp W0)) +
      (((-1 / 2 : ℝ) • (Lap0.comp (Lap2.comp Bih4)) - (-1 / 4 : ℝ) • Pow4).comp snd_u2) := by
  have hs : (-1 / 2 : ℝ) • (Curl0.comp (S5 - M5)) =
      (-1 / 2 : ℝ) • (Curl0.comp S5) - (-1 / 2 : ℝ) • (Curl0.comp M5) := by
    ext x; simp [smul_sub]
  rw [hs, hsimp2]
  simp only [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
    ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hcurl]
  module

lemma FactorsThroughSym2KillingIncl.congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {T₁ T₂ : E →L[ℝ] Sym2KillingH r}
    (h : T₁ = T₂) (hT : FactorsThroughSym2KillingIncl r T₁) :
    FactorsThroughSym2KillingIncl r T₂ := h ▸ hT

lemma FactorsThroughSphereIncl.congr
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r : ℕ} {T₁ T₂ : E →L[ℝ] SphereH r}
    (h : T₁ = T₂) (hT : FactorsThroughSphereIncl r T₁) :
    FactorsThroughSphereIncl r T₂ := h ▸ hT

private lemma qShear_S2_sub_generic
    {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (trd_G : Dom →L[ℝ] SphereH (s + 4))
    (W0 H1 : Dom →L[ℝ] Sym2KillingH (s + 4))
    (om_in : Dom →L[ℝ] SphereH (s + 4))
    (F2_tot S2 : Dom →L[ℝ] Sym2KillingH (s + 2))
    (hW0_tf : (roundTanTracefreeCLM (s + 4)).comp W0 = W0)
    (hH1_def : H1 = (unifPullSym2CLM b hb (s + 4)).comp W0)
    (hom_def : om_in = (2 : ℝ) • ((unifPullScalarCLM b hb (s + 4)).comp trd_G))
    (hF2_def : F2_tot = (kerrF2Sym2CLM b hb (s + 2)).comp H1 + (kerrF2OmegaCLM b hb (s + 2)).comp om_in)
    (hS2_def : S2 = (unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp F2_tot) :
    FactorsThroughSym2KillingIncl (s + 2)
      (S2 - ((-1 : ℝ) • ((sym2KillingLapH (s + 2)).comp W0) +
        (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp trd_G))) ∧
    FactorsThroughSphereIncl (s + 2)
      ((unifPushTraceCLM b hb (s + 2)).comp F2_tot -
       ((-4 : ℝ) • ((divDivKillingH (s + 2)).comp W0) +
        (-4 : ℝ) • ((sphereLapH (s + 2)).comp trd_G))) := by
  have hW0_tf22 : (roundTanTracefreeCLM (s + 2 + 2)).comp W0 = W0 := by
    with_reducible_and_instances exact hW0_tf
  have hH1_22 : (unifPullSym2CLM b hb (s + 2 + 2)).comp W0 = H1 := by rw [hH1_def]
  have hom_22 : ((2 : ℝ) • unifPullScalarCLM b hb (s + 2 + 2)).comp trd_G = om_in := by
    rw [hom_def, ContinuousLinearMap.smul_comp]
  refine ⟨?_, ?_⟩
  · have h1 : FactorsThroughSym2KillingIncl (s + 2)
        ((unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp ((kerrF2Sym2CLM b hb (s + 2)).comp H1) -
         (-1 : ℝ) • ((sym2KillingLapH (s + 2)).comp W0)) := by
      have hb1 := (factorsThroughSym2KillingIncl_unifTf_kerrF2Sym2_sub b hb (s + 2)).comp_right W0
      have hc1 := ((factorsThroughSym2KillingIncl_sym2KillingLapH_roundTanTracefreeCLM_sub
        (s + 2)).smul (-1 : ℝ)).comp_right W0
      have hrew1 :
          ((unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp
            ((kerrF2Sym2CLM b hb (s + 2)).comp
              ((unifPullSym2CLM b hb (s + 2 + 2)).comp (roundTanTracefreeCLM (s + 2 + 2)))) -
           (-1 : ℝ) • ((roundTanTracefreeCLM (s + 2)).comp (sym2KillingLapH (s + 2)))).comp W0 -
          ((-1 : ℝ) • ((sym2KillingLapH (s + 2)).comp (roundTanTracefreeCLM (s + 2 + 2)) -
            (roundTanTracefreeCLM (s + 2)).comp (sym2KillingLapH (s + 2)))).comp W0 =
          (unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp ((kerrF2Sym2CLM b hb (s + 2)).comp H1) -
           (-1 : ℝ) • ((sym2KillingLapH (s + 2)).comp W0) := by
        simp (config := { zeta := false }) only [ContinuousLinearMap.sub_comp,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hW0_tf22, hH1_22]
        with_reducible_and_instances module
      with_reducible_and_instances exact (hb1.sub hc1).congr hrew1
    have h3 : FactorsThroughSym2KillingIncl (s + 2)
        ((unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp ((kerrF2OmegaCLM b hb (s + 2)).comp om_in) -
         (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp trd_G)) := by
      have hb3 := (factorsThroughSym2KillingIncl_unifTf_kerrF2Omega_sub b hb (s + 2)).comp_right trd_G
      have heq3 :
          ((unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp
            ((kerrF2OmegaCLM b hb (s + 2)).comp ((2 : ℝ) • unifPullScalarCLM b hb (s + 2 + 2))) -
           (-4 : ℝ) • tracefreeHessSym2H (s + 2)).comp trd_G =
          (unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp ((kerrF2OmegaCLM b hb (s + 2)).comp om_in) -
           (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp trd_G) := by
        simp (config := { zeta := false }) only [ContinuousLinearMap.sub_comp,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hom_22]
      with_reducible_and_instances exact hb3.congr heq3
    have hsplit : S2 - ((-1 : ℝ) • ((sym2KillingLapH (s + 2)).comp W0) +
          (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp trd_G)) =
        ((unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp ((kerrF2Sym2CLM b hb (s + 2)).comp H1) -
          (-1 : ℝ) • ((sym2KillingLapH (s + 2)).comp W0)) +
        ((unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp ((kerrF2OmegaCLM b hb (s + 2)).comp om_in) -
          (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp trd_G)) := by
      rw [hS2_def, hF2_def, ContinuousLinearMap.comp_add]; with_reducible_and_instances abel
    with_reducible_and_instances exact (h1.add h3).congr hsplit.symm
  · have h2 : FactorsThroughSphereIncl (s + 2)
        ((unifPushTraceCLM b hb (s + 2)).comp ((kerrF2Sym2CLM b hb (s + 2)).comp H1) -
         (-4 : ℝ) • ((divDivKillingH (s + 2)).comp W0)) := by
      have hb2 := (factorsThroughSphereIncl_unifTrace_kerrF2Sym2_sub b hb (s + 2)).comp_right W0
      have heq2 :
          ((unifPushTraceCLM b hb (s + 2)).comp
            ((kerrF2Sym2CLM b hb (s + 2)).comp
              ((unifPullSym2CLM b hb (s + 2 + 2)).comp (roundTanTracefreeCLM (s + 2 + 2)))) -
           (-4 : ℝ) • ((divDivKillingH (s + 2)).comp (roundTanTracefreeCLM (s + 2 + 2)))).comp W0 =
          (unifPushTraceCLM b hb (s + 2)).comp ((kerrF2Sym2CLM b hb (s + 2)).comp H1) -
           (-4 : ℝ) • ((divDivKillingH (s + 2)).comp W0) := by
        simp (config := { zeta := false }) only [ContinuousLinearMap.sub_comp,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hW0_tf22, hH1_22]
      with_reducible_and_instances exact hb2.congr heq2
    have h4 : FactorsThroughSphereIncl (s + 2)
        ((unifPushTraceCLM b hb (s + 2)).comp ((kerrF2OmegaCLM b hb (s + 2)).comp om_in) -
         (-4 : ℝ) • ((sphereLapH (s + 2)).comp trd_G)) := by
      have hb4 := (factorsThroughSphereIncl_unifTrace_kerrF2Omega_sub b hb (s + 2)).comp_right trd_G
      have heq4 :
          ((unifPushTraceCLM b hb (s + 2)).comp
            ((kerrF2OmegaCLM b hb (s + 2)).comp ((2 : ℝ) • unifPullScalarCLM b hb (s + 2 + 2))) -
           (-4 : ℝ) • sphereLapH (s + 2)).comp trd_G =
          (unifPushTraceCLM b hb (s + 2)).comp ((kerrF2OmegaCLM b hb (s + 2)).comp om_in) -
           (-4 : ℝ) • ((sphereLapH (s + 2)).comp trd_G) := by
        simp (config := { zeta := false }) only [ContinuousLinearMap.sub_comp,
          ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hom_22]
      with_reducible_and_instances exact hb4.congr heq4
    have hsplit :
        (unifPushTraceCLM b hb (s + 2)).comp F2_tot -
          ((-4 : ℝ) • ((divDivKillingH (s + 2)).comp W0) +
           (-4 : ℝ) • ((sphereLapH (s + 2)).comp trd_G)) =
        ((unifPushTraceCLM b hb (s + 2)).comp ((kerrF2Sym2CLM b hb (s + 2)).comp H1) -
          (-4 : ℝ) • ((divDivKillingH (s + 2)).comp W0)) +
        ((unifPushTraceCLM b hb (s + 2)).comp ((kerrF2OmegaCLM b hb (s + 2)).comp om_in) -
          (-4 : ℝ) • ((sphereLapH (s + 2)).comp trd_G)) := by
      rw [hF2_def, ContinuousLinearMap.comp_add]; with_reducible_and_instances abel
    with_reducible_and_instances exact (h2.add h4).congr hsplit.symm

private lemma qShear_out_factors_generic
    {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (fst_u1 snd_u2 : Dom →L[ℝ] SphereH (s + 6)) (trd_G : Dom →L[ℝ] SphereH (s + 4))
    (W0 : Dom →L[ℝ] Sym2KillingH (s + 4))
    (F2_tot S2 : Dom →L[ℝ] Sym2KillingH (s + 2))
    (hW0_def : W0 = (roundSpin2SynthH (s + 4)).comp (fst_u1.prod snd_u2))
    (hS2_sub : FactorsThroughSym2KillingIncl (s + 2)
      (S2 - ((-1 : ℝ) • ((sym2KillingLapH (s + 2)).comp W0) +
        (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp trd_G))))
    (hTr_sub : FactorsThroughSphereIncl (s + 2)
      ((unifPushTraceCLM b hb (s + 2)).comp F2_tot -
       ((-4 : ℝ) • ((divDivKillingH (s + 2)).comp W0) +
        (-4 : ℝ) • ((sphereLapH (s + 2)).comp trd_G)))) :
    FactorsThroughSphereIncl s
      ((-1 / 2 : ℝ) • ((divDivKillingH s).comp S2) -
       ((-1 / 4 : ℝ) • ((oneSubLapCubeH s).comp fst_u1) + (oneSubLapSqH s).comp trd_G)) ∧
    FactorsThroughSphereIncl s
      ((-1 / 2 : ℝ) • ((curlDivKillingH s).comp S2) -
       (-1 / 4 : ℝ) • ((oneSubLapCubeH s).comp snd_u2)) ∧
    FactorsThroughSphereIncl (s + 2)
      ((-1 / 2 : ℝ) • ((unifPushTraceCLM b hb (s + 2)).comp F2_tot) -
       ((oneSubLapSqH (s + 2)).comp fst_u1 -
        (2 : ℝ) • ((oneSubSphereLapCLM (s + 2)).comp trd_G))) := by
  refine ⟨?_, ?_, ?_⟩
  · have hd1 := (hS2_sub.toSphere_of_comm
      (divDivKillingH_comp_sym2KillingIncl (s + 1) s (by omega))).smul (-1 / 2 : ℝ)
    have hsimp1 :
        (-1 / 2 : ℝ) • ((divDivKillingH s).comp
          ((-1 : ℝ) • ((sym2KillingLapH (s + 2)).comp W0) +
           (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp trd_G))) =
        (1 / 2 : ℝ) • ((sphereLapH s).comp ((biharmonicSpin2H (s + 2)).comp fst_u1)) +
          (2 : ℝ) • ((biharmonicSpin2H s).comp trd_G) := by
      rw [hW0_def]
      apply ContinuousLinearMap.ext; intro x
      simp (config := { zeta := false }) only [ContinuousLinearMap.comp_apply,
        _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.prod_apply,
        map_add, map_smul, divDivKillingH_sym2KillingLapH,
        divDivKillingH_roundSpin2SynthH, divDivKillingH_tracefreeHessSym2H]
      with_reducible_and_instances module
    have hp_u1 := (factorsThroughSphereIncl_half_lap_biharmonic_sub_cube s).comp_right fst_u1
    have hp_G := (factorsThroughSphereIncl_two_biharmonic_sub_sq s).comp_right trd_G
    have halg :=
      qShear_out1_halg (divDivKillingH s) S2 _ (sphereLapH s) (biharmonicSpin2H (s + 2))
        (oneSubLapCubeH s) (biharmonicSpin2H s) (oneSubLapSqH s) fst_u1 trd_G hsimp1
    with_reducible_and_instances exact ((hd1.add hp_u1).add hp_G).congr halg.symm
  · have hd2 := (hS2_sub.toSphere_of_comm
      (curlDivKillingH_comp_sym2KillingIncl (s + 1) s (by omega))).smul (-1 / 2 : ℝ)
    have hcomm_curl := ((factorsThroughSphereIncl_curlDivKillingH_sym2KillingLapH_sub s).comp_right W0).smul
      (1 / 2 : ℝ)
    have hp_u2 := (factorsThroughSphereIncl_half_lap_biharmonic_sub_cube s).comp_right snd_u2
    have hsimp2 :
        (-1 / 2 : ℝ) • ((curlDivKillingH s).comp
          ((-1 : ℝ) • ((sym2KillingLapH (s + 2)).comp W0) +
           (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp trd_G))) =
        (1 / 2 : ℝ) • ((curlDivKillingH s).comp ((sym2KillingLapH (s + 2)).comp W0)) := by
      apply ContinuousLinearMap.ext; intro x
      simp (config := { zeta := false }) only [ContinuousLinearMap.comp_apply,
        _root_.add_apply, _root_.smul_apply, map_add, map_smul,
        curlDivKillingH_tracefreeHessSym2H, smul_zero, add_zero]
      with_reducible_and_instances module
    have hcurl_W0 : (sphereLapH s).comp ((curlDivKillingH (s + 2)).comp W0) =
        (sphereLapH s).comp ((biharmonicSpin2H (s + 2)).comp snd_u2) := by
      rw [hW0_def]; apply ContinuousLinearMap.ext; intro x
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
      rw [curlDivKillingH_roundSpin2SynthH]
    have halg :=
      qShear_out2_halg (curlDivKillingH s) S2 _ (sym2KillingLapH (s + 2))
        (sphereLapH s) (curlDivKillingH (s + 2)) W0 (biharmonicSpin2H (s + 2))
        (oneSubLapCubeH s) snd_u2 hsimp2 hcurl_W0
    with_reducible_and_instances exact ((hd2.add hcomm_curl).add hp_u2).congr halg.symm
  · have hd3 := hTr_sub.smul (-1 / 2 : ℝ)
    have hp_u1 := (factorsThroughSphereIncl_two_biharmonic_sub_sq (s + 2)).comp_right fst_u1
    have hp_G := (factorsThroughSphereIncl_two_lap_sub_neg_two_oneSubLap (s + 2)).comp_right trd_G
    have hdiv_W0 : (divDivKillingH (s + 2)).comp W0 = (biharmonicSpin2H (s + 2)).comp fst_u1 := by
      rw [hW0_def]; apply ContinuousLinearMap.ext; intro x
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
      rw [divDivKillingH_roundSpin2SynthH]
    have halg :
        (-1 / 2 : ℝ) • ((unifPushTraceCLM b hb (s + 2)).comp F2_tot) -
          ((oneSubLapSqH (s + 2)).comp fst_u1 -
           (2 : ℝ) • ((oneSubSphereLapCLM (s + 2)).comp trd_G)) =
        (-1 / 2 : ℝ) • ((unifPushTraceCLM b hb (s + 2)).comp F2_tot -
          ((-4 : ℝ) • ((divDivKillingH (s + 2)).comp W0) +
           (-4 : ℝ) • ((sphereLapH (s + 2)).comp trd_G))) +
        (((2 : ℝ) • biharmonicSpin2H (s + 2) - oneSubLapSqH (s + 2)).comp fst_u1) +
        (((2 : ℝ) • sphereLapH (s + 2) - (-2 : ℝ) • oneSubSphereLapCLM (s + 2)).comp trd_G) := by
      with_reducible_and_instances
        exact qShear_out3_halg (unifPushTraceCLM b hb (s + 2)) F2_tot (divDivKillingH (s + 2)) W0
          (biharmonicSpin2H (s + 2)) (oneSubLapSqH (s + 2)) fst_u1
          (sphereLapH (s + 2)) (oneSubSphereLapCLM (s + 2)) trd_G hdiv_W0
    with_reducible_and_instances exact ((hd3.add hp_u1).add hp_G).congr halg.symm

private lemma qShearPrincipalEquiv_apply_eq (s : ℕ)
    (fst_u1 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ] SphereH (s + 6))
    (snd_u2 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ] SphereH (s + 6))
    (trd_G : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ] SphereH (s + 4))
    (projL2_s : SphereH s →L[ℝ] SphereEvenL2H s)
    (hfu1 : fst_u1 = (SphereEvenSubmodule (s + 6)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))
    (hfu2 : snd_u2 = (SphereEvenSubmodule (s + 6)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))
    (htrd : trd_G = (SphereEvenSubmodule (s + 4)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))
    (hproj_s : projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s))
    (x : (SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) :
    (qShearPrincipalEquiv s).toContinuousLinearMap x =
      ((projL2_s ((-1 / 4 : ℝ) • oneSubLapCubeH s (fst_u1 x) + oneSubLapSqH s (trd_G x)),
        projL2_s ((-1 / 4 : ℝ) • oneSubLapCubeH s (snd_u2 x))),
       evenRetractCLM (s + 2)
        (oneSubLapSqH (s + 2) (fst_u1 x) - (2 : ℝ) • oneSubSphereLapCLM (s + 2) (trd_G x))) := by
  rcases x with ⟨⟨u₁, u₂⟩, G⟩
  have hu1_eq : fst_u1 ((u₁, u₂), G) = u₁.1.1 := by rw [hfu1]; rfl
  have hu2_eq : snd_u2 ((u₁, u₂), G) = u₂.1.1 := by rw [hfu2]; rfl
  have hG_eq : trd_G ((u₁, u₂), G) = G.1 := by rw [htrd]; rfl
  rw [hu1_eq, hu2_eq, hG_eq]
  have hq_coe : (qShearPrincipalEquiv s).toContinuousLinearMap ((u₁, u₂), G) =
      qShearPrincipalCLM s ((u₁, u₂), G) := rfl
  rw [hq_coe, qShearPrincipalCLM_apply]
  have hcube_val : ∀ w : SphereEvenL2H (s + 6),
      (oneSubLapL2CubeEquiv s w).1.1 = oneSubLapCubeH s w.1.1 := fun _ => rfl
  have hG_sq :
      oneSubLapL2SqEquiv s (retractEvenL2CLM (s + 4) G) =
      projL2_s (oneSubLapSqH s G.1) := by
    change oneSubSphereLapL2Equiv s
      (oneSubSphereLapL2Equiv (s + 2) (retractEvenL2CLM (s + 4) G)) = _
    rw [← retractEvenL2CLM_oneSubSphereLapEven, ← retractEvenL2CLM_oneSubSphereLapEven, hproj_s]
    dsimp only [ContinuousLinearMap.comp_apply]
    congr 1
    have hval : (oneSubSphereLapEvenEquiv s (oneSubSphereLapEvenEquiv (s + 2) G)).1 =
        oneSubLapSqH s G.1 := rfl
    rw [← hval, evenRetractCLM_subtype]
  have hretL2 : ∀ v : SphereEvenL2H s, projL2_s v.1.1 = v := fun v => by
    rw [hproj_s]; dsimp only [ContinuousLinearMap.comp_apply]
    rw [evenRetractCLM_subtype, retractEvenL2CLM_subtype]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · change (-1 / 4 : ℝ) • oneSubLapL2CubeEquiv s u₁ +
        oneSubLapL2SqEquiv s (retractEvenL2CLM (s + 4) G) =
      projL2_s ((-1 / 4 : ℝ) • oneSubLapCubeH s u₁.1.1 + oneSubLapSqH s G.1)
    rw [map_add, map_smul, ← hG_sq, ← hcube_val u₁, hretL2]
  · change (-1 / 4 : ℝ) • oneSubLapL2CubeEquiv s u₂ =
      projL2_s ((-1 / 4 : ℝ) • oneSubLapCubeH s u₂.1.1)
    rw [map_smul, ← hcube_val u₂, hretL2]
  · let v3 : SphereEvenH (s + 2) :=
      (oneSubLapL2SqEquiv (s + 2) u₁).1 - (2 : ℝ) • oneSubSphereLapEvenEquiv (s + 2) G
    have hv3 : v3.1 = oneSubLapSqH (s + 2) u₁.1.1 - (2 : ℝ) • oneSubSphereLapCLM (s + 2) G.1 := rfl
    change v3 = evenRetractCLM (s + 2)
      (oneSubLapSqH (s + 2) u₁.1.1 - (2 : ℝ) • oneSubSphereLapCLM (s + 2) G.1)
    rw [← hv3, evenRetractCLM_subtype]

private lemma subextremalQShearCLM_eq_parts (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (fst_u1 snd_u2 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ] SphereH (s + 6))
    (trd_G : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ] SphereH (s + 4))
    (W0 H1 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ] Sym2KillingH (s + 4))
    (om_in : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ] SphereH (s + 4))
    (F2_tot S2 : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ] Sym2KillingH (s + 2))
    (projL2_s : SphereH s →L[ℝ] SphereEvenL2H s)
    (hfu1 : fst_u1 = (SphereEvenSubmodule (s + 6)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
        ((ContinuousLinearMap.fst ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))
    (hfu2 : snd_u2 = (SphereEvenSubmodule (s + 6)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 6)).subtypeL.comp
        ((ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.fst ℝ _ _))))
    (htrd : trd_G = (SphereEvenSubmodule (s + 4)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _))
    (hW0 : W0 = (roundSpin2SynthH (s + 4)).comp (fst_u1.prod snd_u2))
    (hH1 : H1 = (unifPullSym2CLM b hb (s + 4)).comp W0)
    (hom : om_in = (2 : ℝ) • ((unifPullScalarCLM b hb (s + 4)).comp trd_G))
    (hF2 : F2_tot = (kerrF2Sym2CLM b hb (s + 2)).comp H1 + (kerrF2OmegaCLM b hb (s + 2)).comp om_in)
    (hS2 : S2 = (unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp F2_tot)
    (hproj_s : projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s)) :
    subextremalQShearCLM b hb s =
      ((((-1 / 2 : ℝ) • (projL2_s.comp ((divDivKillingH s).comp S2))).prod
        ((-1 / 2 : ℝ) • (projL2_s.comp ((curlDivKillingH s).comp S2)))).prod
       ((-1 / 2 : ℝ) • ((evenRetractCLM (s + 2)).comp
         ((unifPushTraceCLM b hb (s + 2)).comp F2_tot)))) := by
  unfold subextremalQShearCLM
  dsimp only
  rw [← hfu1, ← hfu2, ← htrd, ← hW0, ← hH1, ← hom, ← hF2, ← hS2, ← hproj_s]

/-- **`+1` Sobolev Smoothing of `subextremalQShearCLM - qShearPrincipalEquiv`**:
For every `b ∈ (-1, 1)` and `s ∈ ℕ`, `subextremalQShearCLM b hb s - (qShearPrincipalEquiv s).toContinuousLinearMap`
factors through `qShearCodomainIncl (s + 1) s` (providing both Rellich compactness and `+1`-per-step
elliptic kernel bootstrapping to `C^∞(S²)`). -/
theorem exists_factor_subextremalQShearCLM_sub_principal (b : ℝ) (hb : |b| < 1) (s : ℕ) :
    ∃ R : ((SphereEvenL2H (s + 6) × SphereEvenL2H (s + 6)) × SphereEvenH (s + 4)) →L[ℝ]
        ((SphereEvenL2H (s + 1) × SphereEvenL2H (s + 1)) × SphereEvenH (s + 3)),
      subextremalQShearCLM b hb s - (qShearPrincipalEquiv s).toContinuousLinearMap =
        (qShearCodomainIncl (s + 1) s (by omega)).comp R := by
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
  have hW0_tf : (roundTanTracefreeCLM (s + 4)).comp W0 = W0 := by
    rw [hW0, ← ContinuousLinearMap.comp_assoc, roundTanTracefreeCLM_comp_roundSpin2SynthH]
  obtain ⟨H1, hH1⟩ : ∃ H1 : Dom →L[ℝ] Sym2KillingH (s + 4),
      H1 = (unifPullSym2CLM b hb (s + 4)).comp W0 := ⟨_, rfl⟩
  obtain ⟨om_in, hom⟩ : ∃ om_in : Dom →L[ℝ] SphereH (s + 4),
      om_in = (2 : ℝ) • ((unifPullScalarCLM b hb (s + 4)).comp trd_G) := ⟨_, rfl⟩
  obtain ⟨F2_tot, hF2⟩ : ∃ F2_tot : Dom →L[ℝ] Sym2KillingH (s + 2),
      F2_tot = (kerrF2Sym2CLM b hb (s + 2)).comp H1 + (kerrF2OmegaCLM b hb (s + 2)).comp om_in := ⟨_, rfl⟩
  obtain ⟨S2, hS2⟩ : ∃ S2 : Dom →L[ℝ] Sym2KillingH (s + 2),
      S2 = (unifPushWeightedTracefreeCLM 2 b hb (s + 2)).comp F2_tot := ⟨_, rfl⟩
  obtain ⟨hS2_sub, hTr_sub⟩ :=
    qShear_S2_sub_generic b hb s trd_G W0 H1 om_in F2_tot S2 hW0_tf hH1 hom hF2 hS2
  obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩, ⟨R₃, hR₃⟩⟩ :=
    qShear_out_factors_generic b hb s fst_u1 snd_u2 trd_G W0 F2_tot S2 hW0 hS2_sub hTr_sub
  let projL2 := fun r : ℕ => (retractEvenL2CLM r).comp (evenRetractCLM r)
  obtain ⟨projL2_s, hproj_s⟩ : ∃ projL2_s : SphereH s →L[ℝ] SphereEvenL2H s,
      projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s) := ⟨_, rfl⟩
  refine ⟨(((projL2 (s + 1)).comp R₁).prod ((projL2 (s + 1)).comp R₂)).prod
    ((evenRetractCLM (s + 3)).comp R₃), ?_⟩
  have hc1 := retractEvenL2_evenRetract_comp_sphereIncl (s + 1) s (by omega)
  have hc3 := evenRetractCLM_comp_sphereIncl (s + 3) (s + 2) (by omega)
  have hQ_def := subextremalQShearCLM_eq_parts b hb s fst_u1 snd_u2 trd_G W0 H1 om_in F2_tot S2
    projL2_s hfu1 hfu2 htrd hW0 hH1 hom hF2 hS2 hproj_s
  have hc1' : projL2_s.comp (sphereIncl (s + 1) s (by omega)) =
      (sphereEvenL2Incl (s + 1) s (by omega)).comp (projL2 (s + 1)) := by
    rw [hproj_s]; exact hc1
  apply ContinuousLinearMap.ext; intro x
  have hsub_x : (subextremalQShearCLM b hb s - (qShearPrincipalEquiv s).toContinuousLinearMap) x =
      subextremalQShearCLM b hb s x - (qShearPrincipalEquiv s).toContinuousLinearMap x := rfl
  rw [hsub_x, hQ_def, qShearPrincipalEquiv_apply_eq s fst_u1 snd_u2 trd_G projL2_s hfu1 hfu2 htrd hproj_s x]
  have e1 := congrFun (congrArg DFunLike.coe hR₁) x
  have e2 := congrFun (congrArg DFunLike.coe hR₂) x
  have e3 := congrFun (congrArg DFunLike.coe hR₃) x
  have c1 := congrFun (congrArg DFunLike.coe hc1') (R₁ x)
  have c2 := congrFun (congrArg DFunLike.coe hc1') (R₂ x)
  have c3 := congrFun (congrArg DFunLike.coe hc3) (R₃ x)
  simp (config := { zetaDelta := false }) only [qShearCodomainIncl, pSubSpaceIncl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    _root_.sub_apply, _root_.add_apply, _root_.smul_apply] at c1 c2 c3 ⊢
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · rw [Prod.fst_sub, Prod.fst_sub]; dsimp only
    rw [← map_smul, ← map_sub, ← c1]; exact congrArg projL2_s e1
  · rw [Prod.fst_sub, Prod.snd_sub]; dsimp only
    rw [← map_smul, ← map_sub, ← c2]; exact congrArg projL2_s e2
  · rw [Prod.snd_sub]; dsimp only
    rw [← map_smul, ← map_sub, ← c3]; exact congrArg (evenRetractCLM (s + 2)) e3

/-- **Rellich Compactness of `subextremalQShearCLM - qShearPrincipalEquiv`** across all `b ∈ (-1, 1)`. -/
theorem isCompactOperator_subextremalQShearCLM_sub_principal (b : ℝ) (hb : |b| < 1) (s : ℕ) :
    IsCompactOperator (subextremalQShearCLM b hb s - (qShearPrincipalEquiv s).toContinuousLinearMap) := by
  obtain ⟨R, hR⟩ := exists_factor_subextremalQShearCLM_sub_principal b hb s
  rw [hR]
  exact (isCompactOperator_qShearCodomainIncl (by omega : s < s + 1)).comp_clm R

private lemma pSub_K_sub_generic
    {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (W0 H2 : Dom →L[ℝ] Sym2KillingH (s + 6)) (K_op : Dom →L[ℝ] Sym2KillingH (s + 4))
    (hW0_tf : (roundTanTracefreeCLM (s + 6)).comp W0 = W0)
    (hH2_def : H2 = (unifPullSym2CLM b hb (s + 6)).comp W0)
    (hKop_def : K_op = (kerrKFullCLM b hb (s + 4)).comp H2) :
    FactorsThroughSym2KillingIncl (s + 4)
      ((unifPushWeightedTracefreeCLM 2 b hb (s + 4)).comp K_op -
       ((roundTanTracefreeCLM (s + 4)).comp ((sym2KillingLapH (s + 4)).comp W0))) ∧
    FactorsThroughSphereIncl (s + 4)
      ((unifPushTraceCLM b hb (s + 4)).comp K_op -
       (4 : ℝ) • ((divDivKillingH (s + 4)).comp W0)) := by
  have hW0_tf42 : (roundTanTracefreeCLM (s + 4 + 2)).comp W0 = W0 := by
    with_reducible_and_instances exact hW0_tf
  have hH2_42 : (unifPullSym2CLM b hb (s + 4 + 2)).comp W0 = H2 := by rw [hH2_def]
  refine ⟨?_, ?_⟩
  · have hsum := ((factorsThroughSym2KillingIncl_kerrKFullCLM_add_kerrF2Sym2CLM b hb
      (s + 4)).comp_right H2).comp_left_of_comm
      (unifPushWeightedTracefreeCLM_comp_sym2KillingIncl 2 b hb (s + 5) (s + 4) (by omega))
    have hb1 := (factorsThroughSym2KillingIncl_unifTf_kerrF2Sym2_sub b hb (s + 4)).comp_right W0
    have halg :
        (unifPushWeightedTracefreeCLM 2 b hb (s + 4)).comp K_op -
          ((roundTanTracefreeCLM (s + 4)).comp ((sym2KillingLapH (s + 4)).comp W0)) =
        (unifPushWeightedTracefreeCLM 2 b hb (s + 4)).comp
          ((kerrKFullCLM b hb (s + 4) + kerrF2Sym2CLM b hb (s + 4)).comp H2) -
        (((unifPushWeightedTracefreeCLM 2 b hb (s + 4)).comp
          ((kerrF2Sym2CLM b hb (s + 4)).comp
            ((unifPullSym2CLM b hb (s + 4 + 2)).comp (roundTanTracefreeCLM (s + 4 + 2)))) -
         (-1 : ℝ) • ((roundTanTracefreeCLM (s + 4)).comp (sym2KillingLapH (s + 4)))).comp W0) := by
      rw [hKop_def]
      simp (config := { zeta := false }) only [ContinuousLinearMap.add_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hW0_tf42, hH2_42]
      with_reducible_and_instances module
    with_reducible_and_instances exact (hsum.sub hb1).congr halg.symm
  · have hsum := ((factorsThroughSym2KillingIncl_kerrKFullCLM_add_kerrF2Sym2CLM b hb
      (s + 4)).comp_right H2).toSphere_of_comm
      (unifPushTraceCLM_comp_sym2KillingIncl b hb (s + 5) (s + 4) (by omega))
    have hb2 := (factorsThroughSphereIncl_unifTrace_kerrF2Sym2_sub b hb (s + 4)).comp_right W0
    have halg :
        (unifPushTraceCLM b hb (s + 4)).comp K_op -
          (4 : ℝ) • ((divDivKillingH (s + 4)).comp W0) =
        (unifPushTraceCLM b hb (s + 4)).comp
          ((kerrKFullCLM b hb (s + 4) + kerrF2Sym2CLM b hb (s + 4)).comp H2) -
        (((unifPushTraceCLM b hb (s + 4)).comp
          ((kerrF2Sym2CLM b hb (s + 4)).comp
            ((unifPullSym2CLM b hb (s + 4 + 2)).comp (roundTanTracefreeCLM (s + 4 + 2)))) -
         (-4 : ℝ) • ((divDivKillingH (s + 4)).comp (roundTanTracefreeCLM (s + 4 + 2)))).comp W0) := by
      rw [hKop_def]
      simp (config := { zeta := false }) only [ContinuousLinearMap.add_comp,
        ContinuousLinearMap.comp_add, ContinuousLinearMap.sub_comp,
        ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_assoc, hW0_tf42, hH2_42]
      with_reducible_and_instances module
    with_reducible_and_instances exact (hsum.sub hb2).congr halg.symm

private lemma kerrF5CLM_eq_s4 (b : ℝ) (hb : |b| < 1) (s : ℕ)
    {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    (H2 : Dom →L[ℝ] Sym2KillingH (s + 6)) :
    (kerrF5CLM b hb (s + 2)).comp H2 =
      (kerrBSubKOnlyCLM b hb (s + 2)).comp ((kerrKFullCLM b hb (s + 4)).comp H2) +
      (kerrBSubW1CLM b hb (s + 2)).comp ((kerrW1RawCLM b hb (s + 4)).comp H2) +
      (kerrRSub3CLM b hb (s + 2)).comp H2 := by
  dsimp only [kerrF5CLM]
  simp (config := { zeta := false }) only [ContinuousLinearMap.add_comp,
    ContinuousLinearMap.comp_assoc]

private lemma pSub_S5_sum_factors_generic
    {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (W0 H2 : Dom →L[ℝ] Sym2KillingH (s + 6))
    (K_op : Dom →L[ℝ] Sym2KillingH (s + 4))
    (hK_tf_sub : FactorsThroughSym2KillingIncl (s + 4)
      ((unifPushWeightedTracefreeCLM 2 b hb (s + 4)).comp K_op -
       ((roundTanTracefreeCLM (s + 4)).comp ((sym2KillingLapH (s + 4)).comp W0))))
    (hK_tr_sub : FactorsThroughSphereIncl (s + 4)
      ((unifPushTraceCLM b hb (s + 4)).comp K_op -
       (4 : ℝ) • ((divDivKillingH (s + 4)).comp W0))) :
    FactorsThroughSym2KillingIncl (s + 2)
      (((unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp (kerrBSubKOnlyCLM b hb (s + 2))).comp
        ((unifPullWeightedSym2CLM b hb (s + 4)).comp
          ((unifPushWeightedTracefreeCLM 2 b hb (s + 4)).comp K_op -
           (roundTanTracefreeCLM (s + 4)).comp ((sym2KillingLapH (s + 4)).comp W0))) +
       (((unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp
          ((kerrBSubKOnlyCLM b hb (s + 2)).comp
            ((unifPullWeightedSym2CLM b hb (s + 2 + 2)).comp (roundTanTracefreeCLM (s + 2 + 2)))) -
         (roundTanTracefreeCLM (s + 2)).comp (sym2KillingLapH (s + 2))).comp
          ((sym2KillingLapH (s + 4)).comp W0)) -
       (((sym2KillingLapH (s + 2)).comp (roundTanTracefreeCLM (s + 2 + 2)) -
         (roundTanTracefreeCLM (s + 2)).comp (sym2KillingLapH (s + 2))).comp
          ((sym2KillingLapH (s + 4)).comp W0)) -
       (sym2KillingLapH (s + 2)).comp
         (((sym2KillingLapH (s + 4)).comp (roundTanTracefreeCLM (s + 4 + 2)) -
           (roundTanTracefreeCLM (s + 4)).comp (sym2KillingLapH (s + 4))).comp W0) +
       ((unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp (kerrBSubKOnlyCLM b hb (s + 2))).comp
         ((unifPullPureTraceCLM b hb (s + 4)).comp
           ((unifPushTraceCLM b hb (s + 4)).comp K_op -
            (4 : ℝ) • ((divDivKillingH (s + 4)).comp W0))) +
       (4 : ℝ) • (((unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp
         ((kerrBSubKOnlyCLM b hb (s + 2)).comp (unifPullPureTraceCLM b hb (s + 2 + 2))) -
         (-1 : ℝ) • tracefreeHessSym2H (s + 2)).comp ((divDivKillingH (s + 4)).comp W0)) +
       (unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp
         ((kerrBSubW1CLM b hb (s + 2)).comp ((kerrW1RawCLM b hb (s + 4)).comp H2)) +
       (unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp
         ((kerrRSub3CLM b hb (s + 2)).comp H2)) := by
  have hOpBK_comm :
      ((unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp (kerrBSubKOnlyCLM b hb (s + 2))).comp
        (sym2KillingIncl (s + 5) (s + 4) (by omega)) =
      (sym2KillingIncl (s + 3) (s + 2) (by omega)).comp
        ((unifPushWeightedTracefreeCLM 3 b hb (s + 3)).comp (kerrBSubKOnlyCLM b hb (s + 3))) := by
    rw [ContinuousLinearMap.comp_assoc,
        (kerrLiftedCLMs_comp_incl b hb (s + 3) (s + 2) (by omega)).2.2.2.2.1,
        ← ContinuousLinearMap.comp_assoc,
        unifPushWeightedTracefreeCLM_comp_sym2KillingIncl 3 b hb (s + 3) (s + 2) (by omega),
        ContinuousLinearMap.comp_assoc]
  have htf_rem := (hK_tf_sub.comp_left_of_comm
    (unifPullWeightedSym2CLM_comp_sym2KillingIncl b hb (s + 5) (s + 4) (by omega))).comp_left_of_comm
    hOpBK_comm
  have htr_rem := (hK_tr_sub.toSym2Killing_of_comm
    (unifPullPureTraceCLM_comp_sphereIncl b hb (s + 5) (s + 4) (by omega))).comp_left_of_comm
    hOpBK_comm
  have hb5a := (factorsThroughSym2KillingIncl_unifTf_kerrBSubKOnly_tf_sub b hb (s + 2)).comp_right
    ((sym2KillingLapH (s + 4)).comp W0)
  have hcomm_tf1 := (factorsThroughSym2KillingIncl_sym2KillingLapH_roundTanTracefreeCLM_sub
    (s + 2)).comp_right ((sym2KillingLapH (s + 4)).comp W0)
  have hcomm_tf2 := ((factorsThroughSym2KillingIncl_sym2KillingLapH_roundTanTracefreeCLM_sub
    (s + 4)).comp_right W0).comp_left_of_comm
    (sym2KillingLapH_comp_sym2KillingIncl (s + 3) (s + 2) (by omega))
  have hb5b := ((factorsThroughSym2KillingIncl_unifTf_kerrBSubKOnly_pureTrace_sub b hb
    (s + 2)).comp_right ((divDivKillingH (s + 4)).comp W0)).smul (4 : ℝ)
  have hW1_rem := (((factorsThroughSym2KillingIncl_kerrBSubW1CLM b hb (s + 2)).comp_right
    ((kerrW1RawCLM b hb (s + 4)).comp H2))).comp_left_of_comm
    (unifPushWeightedTracefreeCLM_comp_sym2KillingIncl 3 b hb (s + 3) (s + 2) (by omega))
  have hR3_rem := ((factorsThroughSym2KillingIncl_kerrRSub3CLM b hb (s + 2)).comp_right
    H2).comp_left_of_comm
    (unifPushWeightedTracefreeCLM_comp_sym2KillingIncl 3 b hb (s + 3) (s + 2) (by omega))
  with_reducible_and_instances
    exact (((((((htf_rem.add hb5a).sub hcomm_tf1).sub hcomm_tf2).add htr_rem).add hb5b).add
      hW1_rem).add hR3_rem)

private lemma pSub_S5_sub_generic
    {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (W0 H2 : Dom →L[ℝ] Sym2KillingH (s + 6))
    (K_op : Dom →L[ℝ] Sym2KillingH (s + 4))
    (F5 S5 : Dom →L[ℝ] Sym2KillingH (s + 2))
    (hW0_tf : (roundTanTracefreeCLM (s + 6)).comp W0 = W0)
    (hKop_def : K_op = (kerrKFullCLM b hb (s + 4)).comp H2)
    (hF5_def : F5 = (kerrF5CLM b hb (s + 2)).comp H2)
    (hS5_def : S5 = (unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp F5)
    (hK_tf_sub : FactorsThroughSym2KillingIncl (s + 4)
      ((unifPushWeightedTracefreeCLM 2 b hb (s + 4)).comp K_op -
       ((roundTanTracefreeCLM (s + 4)).comp ((sym2KillingLapH (s + 4)).comp W0))))
    (hK_tr_sub : FactorsThroughSphereIncl (s + 4)
      ((unifPushTraceCLM b hb (s + 4)).comp K_op -
       (4 : ℝ) • ((divDivKillingH (s + 4)).comp W0))) :
    FactorsThroughSym2KillingIncl (s + 2)
      (S5 - ((sym2KillingLapH (s + 2)).comp ((sym2KillingLapH (s + 4)).comp W0) +
        (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp ((divDivKillingH (s + 4)).comp W0)))) := by
  have hsum := pSub_S5_sum_factors_generic b hb s W0 H2 K_op hK_tf_sub hK_tr_sub
  have hK_dec : K_op =
      (unifPullWeightedSym2CLM b hb (s + 4)).comp
        ((unifPushWeightedTracefreeCLM 2 b hb (s + 4)).comp K_op) +
      (unifPullPureTraceCLM b hb (s + 4)).comp
        ((unifPushTraceCLM b hb (s + 4)).comp K_op) := by
    with_reducible_and_instances
      exact clm_decomp_comp_right (kerrKFullCLM b hb (s + 4)) H2 K_op
        (unifPullWeightedSym2CLM b hb (s + 4)) (unifPushWeightedTracefreeCLM 2 b hb (s + 4))
        (unifPullPureTraceCLM b hb (s + 4)) (unifPushTraceCLM b hb (s + 4))
        hKop_def (kerrKFullCLM_decomp b hb (s + 4))
  have hF5_exp : F5 =
      (kerrBSubKOnlyCLM b hb (s + 2)).comp K_op +
      ((kerrBSubW1CLM b hb (s + 2)).comp ((kerrW1RawCLM b hb (s + 4)).comp H2)) +
      (kerrRSub3CLM b hb (s + 2)).comp H2 := by
    rw [hF5_def, kerrF5CLM_eq_s4, ← hKop_def]
  have hW0_tf42 : (roundTanTracefreeCLM (s + 4 + 2)).comp W0 = W0 := by
    with_reducible_and_instances exact hW0_tf
  have hComm4 :
      ((sym2KillingLapH (s + 4)).comp (roundTanTracefreeCLM (s + 4 + 2)) -
        (roundTanTracefreeCLM (s + 4)).comp (sym2KillingLapH (s + 4))).comp W0 =
      (sym2KillingLapH (s + 4)).comp W0 -
        (roundTanTracefreeCLM (s + 4)).comp ((sym2KillingLapH (s + 4)).comp W0) := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_assoc, hW0_tf42,
        ContinuousLinearMap.comp_assoc]
  with_reducible_and_instances
    exact hsum.congr
      (pSub_halg_helper
        (unifPushWeightedTracefreeCLM 3 b hb (s + 2))
        (kerrBSubKOnlyCLM b hb (s + 2))
        F5 S5
        ((kerrBSubW1CLM b hb (s + 2)).comp ((kerrW1RawCLM b hb (s + 4)).comp H2))
        ((kerrRSub3CLM b hb (s + 2)).comp H2)
        (unifPullWeightedSym2CLM b hb (s + 4))
        (unifPushWeightedTracefreeCLM 2 b hb (s + 4))
        (roundTanTracefreeCLM (s + 4))
        K_op
        ((sym2KillingLapH (s + 4)).comp W0)
        (((sym2KillingLapH (s + 4)).comp (roundTanTracefreeCLM (s + 4 + 2)) -
          (roundTanTracefreeCLM (s + 4)).comp (sym2KillingLapH (s + 4))).comp W0)
        (roundTanTracefreeCLM (s + 2))
        (sym2KillingLapH (s + 2))
        (unifPullPureTraceCLM b hb (s + 4))
        (unifPushTraceCLM b hb (s + 4))
        ((divDivKillingH (s + 4)).comp W0)
        (tracefreeHessSym2H (s + 2))
        hS5_def hF5_exp hK_dec hComm4).symm

private lemma pSub_out_factors_generic
    {Dom : Type*} [NormedAddCommGroup Dom] [NormedSpace ℝ Dom]
    (s : ℕ)
    (fst_u1 snd_u2 : Dom →L[ℝ] SphereH (s + 8))
    (W0 : Dom →L[ℝ] Sym2KillingH (s + 6))
    (S5 : Dom →L[ℝ] Sym2KillingH (s + 2))
    (hW0_def : W0 = (roundSpin2SynthH (s + 6)).comp (fst_u1.prod snd_u2))
    (hS5_sub : FactorsThroughSym2KillingIncl (s + 2)
      (S5 - ((sym2KillingLapH (s + 2)).comp ((sym2KillingLapH (s + 4)).comp W0) +
        (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp ((divDivKillingH (s + 4)).comp W0))))) :
    FactorsThroughSphereIncl s
      ((1 / 2 : ℝ) • ((divDivKillingH s).comp S5) -
       (-1 / 4 : ℝ) • ((oneSubLapPow4H s).comp fst_u1)) ∧
    FactorsThroughSphereIncl s
      ((-1 / 2 : ℝ) • ((curlDivKillingH s).comp S5) -
       (-1 / 4 : ℝ) • ((oneSubLapPow4H s).comp snd_u2)) := by
  refine ⟨?_, ?_⟩
  · have hd1 := (hS5_sub.toSphere_of_comm
      (divDivKillingH_comp_sym2KillingIncl (s + 1) s (by omega))).smul (1 / 2 : ℝ)
    have hp1 := (factorsThroughSphereIncl_pSub_u1_poly_sub s).comp_right fst_u1
    have hsimp1 :
        (1 / 2 : ℝ) • ((divDivKillingH s).comp
          ((sym2KillingLapH (s + 2)).comp ((sym2KillingLapH (s + 4)).comp W0) +
           (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp ((divDivKillingH (s + 4)).comp W0)))) =
        ((1 / 2 : ℝ) • ((sphereLapH s).comp ((sphereLapH (s + 2)).comp (biharmonicSpin2H (s + 4)))) -
         (2 : ℝ) • ((biharmonicSpin2H s).comp (biharmonicSpin2H (s + 4)))).comp fst_u1 := by
      rw [hW0_def]
      apply ContinuousLinearMap.ext; intro x
      simp (config := { zeta := false }) only [ContinuousLinearMap.comp_apply,
        _root_.add_apply, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.prod_apply,
        map_add, map_smul, divDivKillingH_sym2KillingLapH,
        divDivKillingH_roundSpin2SynthH, divDivKillingH_tracefreeHessSym2H]
      with_reducible_and_instances module
    have halg :=
      pSub_out1_halg (divDivKillingH s) S5 _ _ (oneSubLapPow4H s) fst_u1 hsimp1
    with_reducible_and_instances exact (hd1.add hp1).congr halg.symm
  · have hd2 := (hS5_sub.toSphere_of_comm
      (curlDivKillingH_comp_sym2KillingIncl (s + 1) s (by omega))).smul (-1 / 2 : ℝ)
    have hc_curl1 := ((factorsThroughSphereIncl_curlDivKillingH_sym2KillingLapH_sub s).comp_right
      ((sym2KillingLapH (s + 4)).comp W0)).smul (-1 / 2 : ℝ)
    have hc_curl2 := (((factorsThroughSphereIncl_curlDivKillingH_sym2KillingLapH_sub
      (s + 2)).comp_right W0).comp_left_of_comm
      (sphereLapH_comp_sphereIncl (s + 1) s (by omega))).smul (-1 / 2 : ℝ)
    have hp2 := (factorsThroughSphereIncl_pSub_u2_poly_sub s).comp_right snd_u2
    have hsimp2 :
        (-1 / 2 : ℝ) • ((curlDivKillingH s).comp
          ((sym2KillingLapH (s + 2)).comp ((sym2KillingLapH (s + 4)).comp W0) +
           (-4 : ℝ) • ((tracefreeHessSym2H (s + 2)).comp ((divDivKillingH (s + 4)).comp W0)))) =
        (-1 / 2 : ℝ) • ((curlDivKillingH s).comp
          ((sym2KillingLapH (s + 2)).comp ((sym2KillingLapH (s + 4)).comp W0))) := by
      apply ContinuousLinearMap.ext; intro x
      simp (config := { zeta := false }) only [ContinuousLinearMap.comp_apply,
        _root_.add_apply, _root_.smul_apply, map_add, map_smul,
        curlDivKillingH_tracefreeHessSym2H, smul_zero, add_zero]
    have hcurl_W0 : (curlDivKillingH (s + 4)).comp W0 = (biharmonicSpin2H (s + 4)).comp snd_u2 := by
      rw [hW0_def]; apply ContinuousLinearMap.ext; intro x
      dsimp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
      rw [curlDivKillingH_roundSpin2SynthH]
    have halg :=
      pSub_out2_halg (curlDivKillingH s) S5 _ (sym2KillingLapH (s + 2))
        (sym2KillingLapH (s + 4)) W0 (sphereLapH s) (curlDivKillingH (s + 2))
        (sphereLapH (s + 2)) (curlDivKillingH (s + 4)) (biharmonicSpin2H (s + 4))
        (oneSubLapPow4H s) snd_u2 hsimp2 hcurl_W0
    with_reducible_and_instances exact (((hd2.add hc_curl1).add hc_curl2).add hp2).congr halg.symm

private lemma pSubPrincipalEquiv_apply_eq (s : ℕ)
    (fst_u1 snd_u2 : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] SphereH (s + 8))
    (projL2_s : SphereH s →L[ℝ] SphereEvenL2H s)
    (hfu1 : fst_u1 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)))
    (hfu2 : snd_u2 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)))
    (hproj_s : projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s))
    (x : SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) :
    (pSubPrincipalEquiv s).toContinuousLinearMap x =
      (projL2_s ((-1 / 4 : ℝ) • oneSubLapPow4H s (fst_u1 x)),
       projL2_s ((-1 / 4 : ℝ) • oneSubLapPow4H s (snd_u2 x))) := by
  rcases x with ⟨u₁, u₂⟩
  have hu1_eq : fst_u1 (u₁, u₂) = u₁.1.1 := by rw [hfu1]; rfl
  have hu2_eq : snd_u2 (u₁, u₂) = u₂.1.1 := by rw [hfu2]; rfl
  rw [hu1_eq, hu2_eq]
  have hpow4_val : ∀ w : SphereEvenL2H (s + 8),
      (oneSubLapL2Pow4Equiv s w).1.1 = oneSubLapPow4H s w.1.1 := fun _ => rfl
  have hretL2 : ∀ v : SphereEvenL2H s, projL2_s v.1.1 = v := fun v => by
    rw [hproj_s]; dsimp only [ContinuousLinearMap.comp_apply]
    rw [evenRetractCLM_subtype, retractEvenL2CLM_subtype]
  refine Prod.ext ?_ ?_
  · change (-1 / 4 : ℝ) • oneSubLapL2Pow4Equiv s u₁ =
      projL2_s ((-1 / 4 : ℝ) • oneSubLapPow4H s u₁.1.1)
    rw [map_smul, ← hpow4_val u₁, hretL2]
  · change (-1 / 4 : ℝ) • oneSubLapL2Pow4Equiv s u₂ =
      projL2_s ((-1 / 4 : ℝ) • oneSubLapPow4H s u₂.1.1)
    rw [map_smul, ← hpow4_val u₂, hretL2]

private lemma subextremalPSubCLM_eq_parts (b : ℝ) (hb : |b| < 1) (s : ℕ)
    (fst_u1 snd_u2 : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] SphereH (s + 8))
    (W0 H2 : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] Sym2KillingH (s + 6))
    (F5 S5 : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ] Sym2KillingH (s + 2))
    (projL2_s : SphereH s →L[ℝ] SphereEvenL2H s)
    (hfu1 : fst_u1 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)))
    (hfu2 : snd_u2 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
      ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)))
    (hW0 : W0 = (roundSpin2SynthH (s + 6)).comp (fst_u1.prod snd_u2))
    (hH2 : H2 = (unifPullSym2CLM b hb (s + 6)).comp W0)
    (hF5 : F5 = (kerrF5CLM b hb (s + 2)).comp H2)
    (hS5 : S5 = (unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp F5)
    (hproj_s : projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s)) :
    subextremalPSubCLM b hb s =
      (((1 / 2 : ℝ) • (projL2_s.comp ((divDivKillingH s).comp S5))).prod
       ((-1 / 2 : ℝ) • (projL2_s.comp ((curlDivKillingH s).comp S5)))) := by
  unfold subextremalPSubCLM
  dsimp only
  rw [← hfu1, ← hfu2, ← hW0, ← hH2, ← hF5, ← hS5, ← hproj_s]

/-- **`+1` Sobolev Smoothing of `subextremalPSubCLM - pSubPrincipalEquiv`**:
For every `b ∈ (-1, 1)` and `s ∈ ℕ`, `subextremalPSubCLM b hb s - (pSubPrincipalEquiv s).toContinuousLinearMap`
factors through `pSubSpaceIncl (s + 1) s` (providing both Rellich compactness and `+1`-per-step
elliptic kernel bootstrapping to `C^∞(S²)`). -/
theorem exists_factor_subextremalPSubCLM_sub_principal (b : ℝ) (hb : |b| < 1) (s : ℕ) :
    ∃ R : (SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)) →L[ℝ]
        (SphereEvenL2H (s + 1) × SphereEvenL2H (s + 1)),
      subextremalPSubCLM b hb s - (pSubPrincipalEquiv s).toContinuousLinearMap =
        (pSubSpaceIncl (s + 1) s (by omega)).comp R := by
  let Dom := SphereEvenL2H (s + 8) × SphereEvenL2H (s + 8)
  obtain ⟨fst_u1, hfu1⟩ : ∃ fst_u1 : Dom →L[ℝ] SphereH (s + 8),
      fst_u1 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.fst ℝ _ _)) := ⟨_, rfl⟩
  obtain ⟨snd_u2, hfu2⟩ : ∃ snd_u2 : Dom →L[ℝ] SphereH (s + 8),
      snd_u2 = (SphereEvenSubmodule (s + 8)).subtypeL.comp
        ((SphereEvenL2Submodule (s + 8)).subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)) := ⟨_, rfl⟩
  obtain ⟨W0, hW0⟩ : ∃ W0 : Dom →L[ℝ] Sym2KillingH (s + 6),
      W0 = (roundSpin2SynthH (s + 6)).comp (fst_u1.prod snd_u2) := ⟨_, rfl⟩
  have hW0_tf : (roundTanTracefreeCLM (s + 6)).comp W0 = W0 := by
    rw [hW0, ← ContinuousLinearMap.comp_assoc, roundTanTracefreeCLM_comp_roundSpin2SynthH]
  obtain ⟨H2, hH2⟩ : ∃ H2 : Dom →L[ℝ] Sym2KillingH (s + 6),
      H2 = (unifPullSym2CLM b hb (s + 6)).comp W0 := ⟨_, rfl⟩
  obtain ⟨F5, hF5⟩ : ∃ F5 : Dom →L[ℝ] Sym2KillingH (s + 2),
      F5 = (kerrF5CLM b hb (s + 2)).comp H2 := ⟨_, rfl⟩
  obtain ⟨S5, hS5⟩ : ∃ S5 : Dom →L[ℝ] Sym2KillingH (s + 2),
      S5 = (unifPushWeightedTracefreeCLM 3 b hb (s + 2)).comp F5 := ⟨_, rfl⟩
  let K_op := (kerrKFullCLM b hb (s + 4)).comp H2
  obtain ⟨hK_tf_sub, hK_tr_sub⟩ := pSub_K_sub_generic b hb s W0 H2 K_op hW0_tf hH2 rfl
  have hS5_sub := pSub_S5_sub_generic b hb s W0 H2 K_op F5 S5 hW0_tf rfl hF5 hS5 hK_tf_sub hK_tr_sub
  obtain ⟨⟨R₁, hR₁⟩, ⟨R₂, hR₂⟩⟩ := pSub_out_factors_generic s fst_u1 snd_u2 W0 S5 hW0 hS5_sub
  let projL2 := fun r : ℕ => (retractEvenL2CLM r).comp (evenRetractCLM r)
  obtain ⟨projL2_s, hproj_s⟩ : ∃ projL2_s : SphereH s →L[ℝ] SphereEvenL2H s,
      projL2_s = (retractEvenL2CLM s).comp (evenRetractCLM s) := ⟨_, rfl⟩
  refine ⟨((projL2 (s + 1)).comp R₁).prod ((projL2 (s + 1)).comp R₂), ?_⟩
  have hc1 := retractEvenL2_evenRetract_comp_sphereIncl (s + 1) s (by omega)
  have hP_def := subextremalPSubCLM_eq_parts b hb s fst_u1 snd_u2 W0 H2 F5 S5
    projL2_s hfu1 hfu2 hW0 hH2 hF5 hS5 hproj_s
  have hc1' : projL2_s.comp (sphereIncl (s + 1) s (by omega)) =
      (sphereEvenL2Incl (s + 1) s (by omega)).comp (projL2 (s + 1)) := by
    rw [hproj_s]; exact hc1
  apply ContinuousLinearMap.ext; intro x
  have hsub_x : (subextremalPSubCLM b hb s - (pSubPrincipalEquiv s).toContinuousLinearMap) x =
      subextremalPSubCLM b hb s x - (pSubPrincipalEquiv s).toContinuousLinearMap x := rfl
  rw [hsub_x, hP_def, pSubPrincipalEquiv_apply_eq s fst_u1 snd_u2 projL2_s hfu1 hfu2 hproj_s x]
  have e1 := congrFun (congrArg DFunLike.coe hR₁) x
  have e2 := congrFun (congrArg DFunLike.coe hR₂) x
  have c1 := congrFun (congrArg DFunLike.coe hc1') (R₁ x)
  have c2 := congrFun (congrArg DFunLike.coe hc1') (R₂ x)
  simp (config := { zetaDelta := false }) only [pSubSpaceIncl,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    _root_.sub_apply, _root_.smul_apply] at c1 c2 ⊢
  refine Prod.ext ?_ ?_
  · rw [Prod.fst_sub]; dsimp only
    rw [← map_smul, ← map_sub, ← c1]; exact congrArg projL2_s e1
  · rw [Prod.snd_sub]; dsimp only
    rw [← map_smul, ← map_sub, ← c2]; exact congrArg projL2_s e2

/-- **Rellich Compactness of `subextremalPSubCLM - pSubPrincipalEquiv`** across all `b ∈ (-1, 1)`. -/
theorem isCompactOperator_subextremalPSubCLM_sub_principal (b : ℝ) (hb : |b| < 1) (s : ℕ) :
    IsCompactOperator (subextremalPSubCLM b hb s - (pSubPrincipalEquiv s).toContinuousLinearMap) := by
  obtain ⟨R, hR⟩ := exists_factor_subextremalPSubCLM_sub_principal b hb s
  rw [hR]
  exact (isCompactOperator_pSubSpaceIncl (by omega : s < s + 1)).comp_clm R

end TruthMines.SubextremalKerrHorizonGluing
end