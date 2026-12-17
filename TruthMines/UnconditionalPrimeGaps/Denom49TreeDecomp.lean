import TruthMines.UnconditionalPrimeGaps.Denom49V0DataB

/-!
# Exact `K = 49` Denominator K2-Outermost Tree Decomposition & `v0` Certificate (`Denom49TreeDecomp`)

1. Proves `probedThreeArrayEnergy_49_eq_canonical` reducing `probedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49`
   to `canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49`.
2. Uses coordinate-swap invariance (`Equiv.swap 0 1` on `canonCfg2` and `canonCfg3`) and linearity
   of `oneSiteCorrStep` to prove `probedThreeArrayEnergy_49_eq_tree`, decomposing the `K = 49`
   three-array denominator into 7 K2-outermost branches (`v0_49 + v1ll_49 + v2hh_49 + vL_49 +
   v2lh_49 + v3_49 + v4_2h_49`) where every `.two` site except `v2hh_49` sits outermost at `(0, 0)`.
3. Machine-certifies `(104441498 : ℝ) / 100000000 ≤ v0_49 ∧ v0_49 ≤ (104441574 : ℝ) / 100000000`
   via `S = 88` Chebyshev tube arithmetic (`decide +kernel`).
-/

set_option autoImplicit false

open scoped BigOperators
open MeasureTheory Set

namespace TruthMines.UnconditionalPrimeGaps

/-! ## Section 1: `IsOrthBoxBounded` Closure & Swap-0-1 Invariance on `canonCfg2` / `canonCfg3` -/

lemma isOrthBoxBounded_mono {T_extra : ℕ} {B₁ B₂ : ℝ} (hle : B₁ ≤ B₂)
    {U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ}
    (hU : IsOrthBoxBounded B₁ U) :
    IsOrthBoxBounded B₂ U := by
  intro p q
  rcases hU p q with ⟨hm, hsupp, M, hM, hbd⟩
  refine ⟨hm, fun x y hx hy hgt => hsupp x y hx hy ?_, M, hM, fun x y hx0 _ hy0 _ => ?_⟩
  · rcases hgt with hx2 | hy2
    · exact Or.inl (lt_of_le_of_lt hle hx2)
    · exact Or.inr (lt_of_le_of_lt hle hy2)
  · by_cases h1 : x ≤ B₁ ∧ y ≤ B₁
    · exact hbd x y hx0 h1.1 hy0 h1.2
    · have hgt : B₁ < x ∨ B₁ < y := by
        by_contra hc; push Not at hc; exact h1 hc
      rw [hsupp x y hx0 hy0 hgt, abs_zero]
      exact hM

lemma isOrthBoxBounded_const_mul {T_extra : ℕ} {B : ℝ} (c : ℝ)
    {U : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ}
    (hU : IsOrthBoxBounded B U) :
    IsOrthBoxBounded B (fun p q x y => c * U p q x y) := by
  intro p q
  rcases hU p q with ⟨hm, hsupp, M, hM, hbd⟩
  refine ⟨measurable_const.mul hm,
    fun x y hx hy hgt => by dsimp only; rw [hsupp x y hx hy hgt, mul_zero],
    |c| * M, mul_nonneg (abs_nonneg c) hM,
    fun x y hx0 hxB hy0 hyB => ?_⟩
  dsimp only; rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hbd x y hx0 hxB hy0 hyB) (abs_nonneg c)

lemma isOrthBoxBounded_add {T_extra : ℕ} {B : ℝ}
    {U₁ U₂ : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ}
    (h1 : IsOrthBoxBounded B U₁) (h2 : IsOrthBoxBounded B U₂) :
    IsOrthBoxBounded B (fun p q x y => U₁ p q x y + U₂ p q x y) := by
  intro p q
  rcases h1 p q with ⟨hm1, hs1, M1, hM1, hb1⟩
  rcases h2 p q with ⟨hm2, hs2, M2, hM2, hb2⟩
  refine ⟨hm1.add hm2,
    fun x y hx hy hgt => by dsimp only; rw [hs1 x y hx hy hgt, hs2 x y hx hy hgt, add_zero],
    M1 + M2, add_nonneg hM1 hM2,
    fun x y hx0 hxB hy0 hyB => ?_⟩
  dsimp only
  exact (abs_add_le _ _).trans (add_le_add (hb1 x y hx0 hxB hy0 hyB) (hb2 x y hx0 hxB hy0 hyB))

lemma oneSiteCorrStep_sub {T_extra : ℕ} {B : ℝ} (hB : 0 ≤ B)
    {g : ℝ → ℝ} (hg : Continuous g)
    {φ : Fin T_extra → ℝ → ℝ} (hφ : ∀ a, Continuous (φ a))
    (ins : SiteInsertion)
    {U₁ U₂ : Fin (T_extra + 1) → Fin (T_extra + 1) → ℝ → ℝ → ℝ}
    (h1 : IsOrthBoxBounded B U₁) (h2 : IsOrthBoxBounded B U₂)
    (u v : Fin (T_extra + 1)) (X Y : ℝ) :
    oneSiteCorrStep g φ ins (fun p q x y => U₁ p q x y - U₂ p q x y) u v X Y =
      oneSiteCorrStep g φ ins U₁ u v X Y - oneSiteCorrStep g φ ins U₂ u v X Y := by
  have hrew : (fun p q x y => U₁ p q x y - U₂ p q x y) =
      (fun p q x y => U₁ p q x y + (-1 : ℝ) * U₂ p q x y) := by
    ext p q x y; ring
  rw [hrew, oneSiteCorrStep_add hB hg hφ ins h1 (isOrthBoxBounded_const_mul (-1) h2),
    oneSiteCorrStep_const_mul]
  ring

private lemma canonCfg2_comp_swap01 {n : ℕ} (hn : 2 ≤ n) (i₀ i₁ : SiteInsertion) :
    canonCfg2 n i₀ i₁ ∘ Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, hn⟩ = canonCfg2 n i₁ i₀ := by
  ext l
  dsimp only [Function.comp, canonCfg2]
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, hn⟩
  by_cases hl0 : l = z0
  · subst hl0; rw [Equiv.swap_apply_left]; rfl
  · by_cases hl1 : l = z1
    · subst hl1; rw [Equiv.swap_apply_right]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hl0 hl1]
      have hv0 : l.1 ≠ 0 := fun h => hl0 (Fin.ext h)
      have hv1 : l.1 ≠ 1 := fun h => hl1 (Fin.ext h)
      simp [hv0, hv1]

private lemma canonCfg3_comp_swap01 {n : ℕ} (hn : 2 ≤ n) (i₀ i₁ i₂ : SiteInsertion) :
    canonCfg3 n i₀ i₁ i₂ ∘ Equiv.swap (⟨0, by omega⟩ : Fin n) ⟨1, hn⟩ = canonCfg3 n i₁ i₀ i₂ := by
  ext l
  dsimp only [Function.comp, canonCfg3]
  let z0 : Fin n := ⟨0, by omega⟩
  let z1 : Fin n := ⟨1, hn⟩
  by_cases hl0 : l = z0
  · subst hl0; rw [Equiv.swap_apply_left]; rfl
  · by_cases hl1 : l = z1
    · subst hl1; rw [Equiv.swap_apply_right]; rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hl0 hl1]
      have hv0 : l.1 ≠ 0 := fun h => hl0 (Fin.ext h)
      have hv1 : l.1 ≠ 1 := fun h => hl1 (Fin.ext h)
      simp [hv0, hv1]

/-! ## Section 2: `K = 49` K2-Outermost 7-Branch Tree Definitions & Algebraic Reduction -/

noncomputable def HF49_vec : Fin 5 → ℝ → ℝ :=
  scaledHVec 49 54 α49 cHF0_49 cHF_49

noncomputable def HU49_vec : Fin 5 → ℝ → ℝ :=
  scaledHVec 49 54 β49 cHU0_49 cHU_49

lemma continuous_g49 : Continuous g49 :=
  continuous_evalChebScaled 54 α49 cg49

lemma continuous_φ49 (a : Fin 4) : Continuous (φ49 a) :=
  continuous_evalChebScaled 54 α49 (cphis49 a)

lemma isOrthBoxBounded_bgCorrW_FF49 (m_sub3 : ℕ) :
    IsOrthBoxBounded α49 (bgCorrW g49 φ49 m_sub3 α49 HF49_vec α49 HF49_vec) := by
  have h := isOrthBoxBounded_bgCorrW continuous_g49 continuous_φ49 m_sub3
    α49 (continuous_scaledHVec 49 54 α49 cHF0_49 cHF_49)
    α49 (continuous_scaledHVec 49 54 α49 cHF0_49 cHF_49)
  have hmax : max (0 : ℝ) (max α49 α49) = α49 := by
    rw [max_self, max_eq_right α49_pos.le]
  rwa [hmax] at h

lemma isOrthBoxBounded_bgCorrW_FU49 (m_sub3 : ℕ) :
    IsOrthBoxBounded α49 (bgCorrW g49 φ49 m_sub3 α49 HF49_vec β49 HU49_vec) := by
  have h := isOrthBoxBounded_bgCorrW continuous_g49 continuous_φ49 m_sub3
    α49 (continuous_scaledHVec 49 54 α49 cHF0_49 cHF_49)
    β49 (continuous_scaledHVec 49 54 β49 cHU0_49 cHU_49)
  have hmax : max (0 : ℝ) (max α49 β49) = α49 := by
    rw [max_eq_left β49_le_α49, max_eq_right α49_pos.le]
  rwa [hmax] at h

lemma isOrthBoxBounded_bgCorrW_UU49 (m_sub3 : ℕ) :
    IsOrthBoxBounded α49 (bgCorrW g49 φ49 m_sub3 β49 HU49_vec β49 HU49_vec) := by
  have h := isOrthBoxBounded_bgCorrW continuous_g49 continuous_φ49 m_sub3
    β49 (continuous_scaledHVec 49 54 β49 cHU0_49 cHU_49)
    β49 (continuous_scaledHVec 49 54 β49 cHU0_49 cHU_49)
  have hmax : max (0 : ℝ) (max β49 β49) = β49 := by
    rw [max_self, max_eq_right β49_pos.le]
  rw [hmax] at h
  exact isOrthBoxBounded_mono β49_le_α49 h

/-- Weighted `(FF, FU, UU)` linear combination of `bgCorrW` at `(m_sub3 + 3)` background sites. -/
noncomputable def bgCombo49 (m_sub3 : ℕ) (cFF cFU cUU : ℝ) :
    Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  fun p q X Y =>
    cFF * bgCorrW g49 φ49 m_sub3 α49 HF49_vec α49 HF49_vec p q X Y +
    cFU * bgCorrW g49 φ49 m_sub3 α49 HF49_vec β49 HU49_vec p q X Y +
    cUU * bgCorrW g49 φ49 m_sub3 β49 HU49_vec β49 HU49_vec p q X Y

lemma isOrthBoxBounded_bgCombo49 (m_sub3 : ℕ) (cFF cFU cUU : ℝ) :
    IsOrthBoxBounded α49 (bgCombo49 m_sub3 cFF cFU cUU) :=
  isOrthBoxBounded_add
    (isOrthBoxBounded_add
      (isOrthBoxBounded_const_mul cFF (isOrthBoxBounded_bgCorrW_FF49 m_sub3))
      (isOrthBoxBounded_const_mul cFU (isOrthBoxBounded_bgCorrW_FU49 m_sub3)))
    (isOrthBoxBounded_const_mul cUU (isOrthBoxBounded_bgCorrW_UU49 m_sub3))

lemma oneSiteCorrStep_linear3 (ins : SiteInsertion) (cFF cFU cUU : ℝ)
    {U₁ U₂ U₃ : Fin 5 → Fin 5 → ℝ → ℝ → ℝ}
    (h1 : IsOrthBoxBounded α49 U₁) (h2 : IsOrthBoxBounded α49 U₂) (h3 : IsOrthBoxBounded α49 U₃) :
    oneSiteCorrStep g49 φ49 ins
      (fun p q x y => cFF * U₁ p q x y + cFU * U₂ p q x y + cUU * U₃ p q x y) =
    fun p q x y =>
      cFF * oneSiteCorrStep g49 φ49 ins U₁ p q x y +
      cFU * oneSiteCorrStep g49 φ49 ins U₂ p q x y +
      cUU * oneSiteCorrStep g49 φ49 ins U₃ p q x y := by
  ext u v X Y
  rw [oneSiteCorrStep_add α49_pos.le continuous_g49 continuous_φ49 ins
        (isOrthBoxBounded_add (isOrthBoxBounded_const_mul cFF h1) (isOrthBoxBounded_const_mul cFU h2))
        (isOrthBoxBounded_const_mul cUU h3),
      oneSiteCorrStep_add α49_pos.le continuous_g49 continuous_φ49 ins
        (isOrthBoxBounded_const_mul cFF h1) (isOrthBoxBounded_const_mul cFU h2),
      oneSiteCorrStep_const_mul, oneSiteCorrStep_const_mul, oneSiteCorrStep_const_mul]

/-- The 9 base background combinations for `K = 49`. -/
noncomputable def W0_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  bgCombo49 46 (1 - 2 * pkt49.c_star + 2 * pkt49.c_star ^ 2)
    (2 * pkt49.c_star - 2 * pkt49.c_star ^ 2) (pkt49.c_star ^ 2)

noncomputable def W1ll_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  bgCombo49 45 98 (-98) 49

noncomputable def W1l_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  bgCombo49 45 (49 * (-2 + 4 * pkt49.c_star)) (49 * (2 - 4 * pkt49.c_star)) (98 * pkt49.c_star)

noncomputable def W2hh_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  bgCombo49 44 2352 (-2352) 1176

noncomputable def W2ll_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  bgCombo49 44 4704 (-4704) 2352

noncomputable def W2h_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  bgCombo49 44 (2352 * (-1 + 2 * pkt49.c_star)) (2352 * (1 - 2 * pkt49.c_star)) (2352 * pkt49.c_star)

noncomputable def W2lh_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  bgCombo49 44 9408 (-9408) 4704

noncomputable def W3_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  bgCombo49 43 221088 (-221088) 110544

noncomputable def W4_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  bgCombo49 42 2542512 (-2542512) 1271256

/-- Intermediate tree nodes and the 7 K2-outermost root values for `K = 49`. -/
noncomputable def v0_49 : ℝ := W0_49 0 0 0 0

noncomputable def v1ll_49 : ℝ :=
  oneSiteCorrStep g49 φ49 (.two probeL49 probeL49) W1ll_49 0 0 0 0

noncomputable def v2hh_49 : ℝ :=
  oneSiteCorrStep g49 φ49 (.two probeH49 probeH49)
    (oneSiteCorrStep g49 φ49 (.two probeH49 probeH49) W2hh_49) 0 0 0 0

noncomputable def UL_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  fun p q X Y => oneSiteCorrStep g49 φ49 (.one probeL49) W2ll_49 p q X Y + W1l_49 p q X Y

noncomputable def vL_49 : ℝ :=
  oneSiteCorrStep g49 φ49 (.one probeL49) UL_49 0 0 0 0

noncomputable def U2lh_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  oneSiteCorrStep g49 φ49 (.one probeH49) W2lh_49

noncomputable def v2lh_49 : ℝ :=
  (1 / 2 : ℝ) *
    (oneSiteCorrStep g49 φ49 (.two probeL49 probeH49) U2lh_49 0 0 0 0 +
      oneSiteCorrStep g49 φ49 (.two probeH49 probeL49) U2lh_49 0 0 0 0)

noncomputable def U3_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  oneSiteCorrStep g49 φ49 (.one probeH49) (oneSiteCorrStep g49 φ49 (.one probeH49) W3_49)

noncomputable def v3_49 : ℝ :=
  oneSiteCorrStep g49 φ49 (.one probeL49) U3_49 0 0 0 0 +
    oneSiteCorrStep g49 φ49 (.two probeH49 probeH49) U3_49 0 0 0 0

noncomputable def U4_2h_49 : Fin 5 → Fin 5 → ℝ → ℝ → ℝ :=
  fun p q X Y =>
    oneSiteCorrStep g49 φ49 (.one probeH49)
      (oneSiteCorrStep g49 φ49 (.one probeH49)
        (oneSiteCorrStep g49 φ49 (.one probeH49) W4_49)) p q X Y +
    oneSiteCorrStep g49 φ49 (.one probeH49) W2h_49 p q X Y

noncomputable def v4_2h_49 : ℝ :=
  oneSiteCorrStep g49 φ49 (.one probeH49) U4_2h_49 0 0 0 0

private noncomputable def Φ_FF49 : (Fin 49 → ℝ) → (Fin 49 → ℝ) → ℝ :=
  fun x y => truncSimplex 49 α49 F49 x * truncSimplex 49 α49 F49 y

private noncomputable def Φ_FU49 : (Fin 49 → ℝ) → (Fin 49 → ℝ) → ℝ :=
  fun x y => truncSimplex 49 α49 F49 x * truncSimplex 49 β49 U49 y

private noncomputable def Φ_UU49 : (Fin 49 → ℝ) → (Fin 49 → ℝ) → ℝ :=
  fun x y => truncSimplex 49 β49 U49 x * truncSimplex 49 β49 U49 y

lemma isCoordPolynomial_F49 : IsCoordPolynomial 49 F49 :=
  isCoordPolynomial_symChebProfile 49 4 54 α49 α49 cg49 cphis49 cHF0_49 cHF_49

lemma isCoordPolynomial_U49 : IsCoordPolynomial 49 U49 :=
  isCoordPolynomial_symChebProfile 49 4 54 α49 β49 cg49 cphis49 cHU0_49 cHU_49

lemma isPermSymmetric_F49 : IsPermSymmetric 49 F49 :=
  isPermSymmetric_symChebProfile 49 4 54 α49 α49 cg49 cphis49 cHF0_49 cHF_49

lemma isPermSymmetric_U49 : IsPermSymmetric 49 U49 :=
  isPermSymmetric_symChebProfile 49 4 54 α49 β49 cg49 cphis49 cHU0_49 cHU_49

private lemma perm_Φ49 {γ₁ γ₂ : ℝ} {G₁ G₂ : (Fin 49 → ℝ) → ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂)
    (hG₁ : IsCoordPolynomial 49 G₁) (hG₂ : IsCoordPolynomial 49 G₂)
    (hS₁ : IsPermSymmetric 49 G₁) (hS₂ : IsPermSymmetric 49 G₂)
    (cfg : Fin 49 → SiteInsertion) (σ : Equiv.Perm (Fin 49)) :
    multiSitePairing 49 (cfg ∘ σ)
      (fun x y => truncSimplex 49 γ₁ G₁ x * truncSimplex 49 γ₂ G₂ y) =
    multiSitePairing 49 cfg
      (fun x y => truncSimplex 49 γ₁ G₁ x * truncSimplex 49 γ₂ G₂ y) := by
  have h1 := multiSitePairing_perm_truncSimplex cfg σ hγ₁ hγ₂ hG₁ hG₂
  have heq : (fun x y : Fin 49 → ℝ =>
      truncSimplex 49 γ₁ G₁ (x ∘ σ.symm) * truncSimplex 49 γ₂ G₂ (y ∘ σ.symm)) =
    fun x y => truncSimplex 49 γ₁ G₁ x * truncSimplex 49 γ₂ G₂ y := by
    ext x y
    rw [truncSimplex_perm γ₁ hS₁ σ.symm x, truncSimplex_perm γ₂ hS₂ σ.symm y]
  rwa [heq] at h1

private lemma swap01_cfg2_49 {Φ : (Fin 49 → ℝ) → (Fin 49 → ℝ) → ℝ}
    (hperm : ∀ (cfg : Fin 49 → SiteInsertion) (σ : Equiv.Perm (Fin 49)),
      multiSitePairing 49 (cfg ∘ σ) Φ = multiSitePairing 49 cfg Φ)
    (i₀ i₁ : SiteInsertion) :
    multiSitePairing 49 (canonCfg2 49 i₁ i₀) Φ =
      multiSitePairing 49 (canonCfg2 49 i₀ i₁) Φ := by
  rw [← canonCfg2_comp_swap01 (by decide : 2 ≤ 49) i₀ i₁]
  exact hperm _ _

private lemma swap01_cfg3_49 {Φ : (Fin 49 → ℝ) → (Fin 49 → ℝ) → ℝ}
    (hperm : ∀ (cfg : Fin 49 → SiteInsertion) (σ : Equiv.Perm (Fin 49)),
      multiSitePairing 49 (cfg ∘ σ) Φ = multiSitePairing 49 cfg Φ)
    (i₀ i₁ i₂ : SiteInsertion) :
    multiSitePairing 49 (canonCfg3 49 i₁ i₀ i₂) Φ =
      multiSitePairing 49 (canonCfg3 49 i₀ i₁ i₂) Φ := by
  rw [← canonCfg3_comp_swap01 (by decide : 2 ≤ 49) i₀ i₁ i₂]
  exact hperm _ _

private lemma combo49_cfg0 (cFF cFU cUU : ℝ) :
    cFF * multiSitePairing 49 (canonCfg0 49) Φ_FF49 +
    cFU * multiSitePairing 49 (canonCfg0 49) Φ_FU49 +
    cUU * multiSitePairing 49 (canonCfg0 49) Φ_UU49 =
    bgCombo49 46 cFF cFU cUU 0 0 0 0 := by
  have hFF := multiSitePairing_canonCfg0_symCheb 46 54 α49 α49 α49 cg49 cphis49 cHF0_49 cHF_49 cHF0_49 cHF_49
  have hFU := multiSitePairing_canonCfg0_symCheb 46 54 α49 α49 β49 cg49 cphis49 cHF0_49 cHF_49 cHU0_49 cHU_49
  have hUU := multiSitePairing_canonCfg0_symCheb 46 54 α49 β49 β49 cg49 cphis49 cHU0_49 cHU_49 cHU0_49 cHU_49
  dsimp only at hFF hFU hUU
  unfold Φ_FF49 Φ_FU49 Φ_UU49 F49 U49 bgCombo49 HF49_vec HU49_vec g49 φ49
  rw [hFF, hFU, hUU]

private lemma combo49_cfg1 (cFF cFU cUU : ℝ) (i₀ : SiteInsertion) :
    cFF * multiSitePairing 49 (canonCfg1 49 i₀) Φ_FF49 +
    cFU * multiSitePairing 49 (canonCfg1 49 i₀) Φ_FU49 +
    cUU * multiSitePairing 49 (canonCfg1 49 i₀) Φ_UU49 =
    oneSiteCorrStep g49 φ49 i₀ (bgCombo49 45 cFF cFU cUU) 0 0 0 0 := by
  have hFF := multiSitePairing_canonCfg1_symCheb 45 54 α49 α49 α49 cg49 cphis49 cHF0_49 cHF_49 cHF0_49 cHF_49 i₀
  have hFU := multiSitePairing_canonCfg1_symCheb 45 54 α49 α49 β49 cg49 cphis49 cHF0_49 cHF_49 cHU0_49 cHU_49 i₀
  have hUU := multiSitePairing_canonCfg1_symCheb 45 54 α49 β49 β49 cg49 cphis49 cHU0_49 cHU_49 cHU0_49 cHU_49 i₀
  dsimp only at hFF hFU hUU
  rw [show bgCombo49 45 cFF cFU cUU = fun p q x y =>
        cFF * bgCorrW g49 φ49 45 α49 HF49_vec α49 HF49_vec p q x y +
        cFU * bgCorrW g49 φ49 45 α49 HF49_vec β49 HU49_vec p q x y +
        cUU * bgCorrW g49 φ49 45 β49 HU49_vec β49 HU49_vec p q x y from rfl,
      oneSiteCorrStep_linear3 i₀ cFF cFU cUU
        (isOrthBoxBounded_bgCorrW_FF49 45)
        (isOrthBoxBounded_bgCorrW_FU49 45)
        (isOrthBoxBounded_bgCorrW_UU49 45)]
  unfold Φ_FF49 Φ_FU49 Φ_UU49 F49 U49 HF49_vec HU49_vec g49 φ49
  rw [hFF, hFU, hUU]

private lemma combo49_cfg2 (cFF cFU cUU : ℝ) (i₀ i₁ : SiteInsertion) :
    cFF * multiSitePairing 49 (canonCfg2 49 i₀ i₁) Φ_FF49 +
    cFU * multiSitePairing 49 (canonCfg2 49 i₀ i₁) Φ_FU49 +
    cUU * multiSitePairing 49 (canonCfg2 49 i₀ i₁) Φ_UU49 =
    oneSiteCorrStep g49 φ49 i₀
      (oneSiteCorrStep g49 φ49 i₁ (bgCombo49 44 cFF cFU cUU)) 0 0 0 0 := by
  have hFF := multiSitePairing_canonCfg2_symCheb 44 54 α49 α49 α49 cg49 cphis49 cHF0_49 cHF_49 cHF0_49 cHF_49 i₀ i₁
  have hFU := multiSitePairing_canonCfg2_symCheb 44 54 α49 α49 β49 cg49 cphis49 cHF0_49 cHF_49 cHU0_49 cHU_49 i₀ i₁
  have hUU := multiSitePairing_canonCfg2_symCheb 44 54 α49 β49 β49 cg49 cphis49 cHU0_49 cHU_49 cHU0_49 cHU_49 i₀ i₁
  dsimp only at hFF hFU hUU
  have h1 := oneSiteCorrStep_linear3 i₁ cFF cFU cUU
    (isOrthBoxBounded_bgCorrW_FF49 44)
    (isOrthBoxBounded_bgCorrW_FU49 44)
    (isOrthBoxBounded_bgCorrW_UU49 44)
  have h0 := oneSiteCorrStep_linear3 i₀ cFF cFU cUU
    (isOrthBoxBounded_oneSiteCorrStep α49_pos.le continuous_g49 continuous_φ49 i₁
      (isOrthBoxBounded_bgCorrW_FF49 44))
    (isOrthBoxBounded_oneSiteCorrStep α49_pos.le continuous_g49 continuous_φ49 i₁
      (isOrthBoxBounded_bgCorrW_FU49 44))
    (isOrthBoxBounded_oneSiteCorrStep α49_pos.le continuous_g49 continuous_φ49 i₁
      (isOrthBoxBounded_bgCorrW_UU49 44))
  change _ = oneSiteCorrStep g49 φ49 i₀ (oneSiteCorrStep g49 φ49 i₁
    (fun p q x y =>
      cFF * bgCorrW g49 φ49 44 α49 HF49_vec α49 HF49_vec p q x y +
      cFU * bgCorrW g49 φ49 44 α49 HF49_vec β49 HU49_vec p q x y +
      cUU * bgCorrW g49 φ49 44 β49 HU49_vec β49 HU49_vec p q x y)) 0 0 0 0
  rw [h1, h0]
  unfold Φ_FF49 Φ_FU49 Φ_UU49 F49 U49 HF49_vec HU49_vec g49 φ49
  rw [hFF, hFU, hUU]

private lemma combo49_cfg3 (cFF cFU cUU : ℝ) (i₀ i₁ i₂ : SiteInsertion) :
    cFF * multiSitePairing 49 (canonCfg3 49 i₀ i₁ i₂) Φ_FF49 +
    cFU * multiSitePairing 49 (canonCfg3 49 i₀ i₁ i₂) Φ_FU49 +
    cUU * multiSitePairing 49 (canonCfg3 49 i₀ i₁ i₂) Φ_UU49 =
    oneSiteCorrStep g49 φ49 i₀
      (oneSiteCorrStep g49 φ49 i₁
        (oneSiteCorrStep g49 φ49 i₂ (bgCombo49 43 cFF cFU cUU))) 0 0 0 0 := by
  have hFF := multiSitePairing_canonCfg3_symCheb 43 54 α49 α49 α49 cg49 cphis49 cHF0_49 cHF_49 cHF0_49 cHF_49 i₀ i₁ i₂
  have hFU := multiSitePairing_canonCfg3_symCheb 43 54 α49 α49 β49 cg49 cphis49 cHF0_49 cHF_49 cHU0_49 cHU_49 i₀ i₁ i₂
  have hUU := multiSitePairing_canonCfg3_symCheb 43 54 α49 β49 β49 cg49 cphis49 cHU0_49 cHU_49 cHU0_49 cHU_49 i₀ i₁ i₂
  dsimp only at hFF hFU hUU
  have hB := α49_pos.le
  have hg := continuous_g49
  have hφ := continuous_φ49
  have h2 := oneSiteCorrStep_linear3 i₂ cFF cFU cUU
    (isOrthBoxBounded_bgCorrW_FF49 43)
    (isOrthBoxBounded_bgCorrW_FU49 43)
    (isOrthBoxBounded_bgCorrW_UU49 43)
  have h1 := oneSiteCorrStep_linear3 i₁ cFF cFU cUU
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂ (isOrthBoxBounded_bgCorrW_FF49 43))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂ (isOrthBoxBounded_bgCorrW_FU49 43))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂ (isOrthBoxBounded_bgCorrW_UU49 43))
  have h0 := oneSiteCorrStep_linear3 i₀ cFF cFU cUU
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₁
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂ (isOrthBoxBounded_bgCorrW_FF49 43)))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₁
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂ (isOrthBoxBounded_bgCorrW_FU49 43)))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₁
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂ (isOrthBoxBounded_bgCorrW_UU49 43)))
  change _ = oneSiteCorrStep g49 φ49 i₀ (oneSiteCorrStep g49 φ49 i₁ (oneSiteCorrStep g49 φ49 i₂
    (fun p q x y =>
      cFF * bgCorrW g49 φ49 43 α49 HF49_vec α49 HF49_vec p q x y +
      cFU * bgCorrW g49 φ49 43 α49 HF49_vec β49 HU49_vec p q x y +
      cUU * bgCorrW g49 φ49 43 β49 HU49_vec β49 HU49_vec p q x y))) 0 0 0 0
  rw [h2, h1, h0]
  unfold Φ_FF49 Φ_FU49 Φ_UU49 F49 U49 HF49_vec HU49_vec g49 φ49
  rw [hFF, hFU, hUU]

private lemma combo49_cfg4 (cFF cFU cUU : ℝ) (i₀ i₁ i₂ i₃ : SiteInsertion) :
    cFF * multiSitePairing 49 (canonCfg4 49 i₀ i₁ i₂ i₃) Φ_FF49 +
    cFU * multiSitePairing 49 (canonCfg4 49 i₀ i₁ i₂ i₃) Φ_FU49 +
    cUU * multiSitePairing 49 (canonCfg4 49 i₀ i₁ i₂ i₃) Φ_UU49 =
    oneSiteCorrStep g49 φ49 i₀
      (oneSiteCorrStep g49 φ49 i₁
        (oneSiteCorrStep g49 φ49 i₂
          (oneSiteCorrStep g49 φ49 i₃ (bgCombo49 42 cFF cFU cUU)))) 0 0 0 0 := by
  have hB := α49_pos.le
  have hg := continuous_g49
  have hφ := continuous_φ49
  have h3 := oneSiteCorrStep_linear3 i₃ cFF cFU cUU
    (isOrthBoxBounded_bgCorrW_FF49 42)
    (isOrthBoxBounded_bgCorrW_FU49 42)
    (isOrthBoxBounded_bgCorrW_UU49 42)
  have h2 := oneSiteCorrStep_linear3 i₂ cFF cFU cUU
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ (isOrthBoxBounded_bgCorrW_FF49 42))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ (isOrthBoxBounded_bgCorrW_FU49 42))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ (isOrthBoxBounded_bgCorrW_UU49 42))
  have h1 := oneSiteCorrStep_linear3 i₁ cFF cFU cUU
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ (isOrthBoxBounded_bgCorrW_FF49 42)))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ (isOrthBoxBounded_bgCorrW_FU49 42)))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ (isOrthBoxBounded_bgCorrW_UU49 42)))
  have h0 := oneSiteCorrStep_linear3 i₀ cFF cFU cUU
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₁
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂
        (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ (isOrthBoxBounded_bgCorrW_FF49 42))))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₁
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂
        (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ (isOrthBoxBounded_bgCorrW_FU49 42))))
    (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₁
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₂
        (isOrthBoxBounded_oneSiteCorrStep hB hg hφ i₃ (isOrthBoxBounded_bgCorrW_UU49 42))))
  change _ = oneSiteCorrStep g49 φ49 i₀ (oneSiteCorrStep g49 φ49 i₁
    (oneSiteCorrStep g49 φ49 i₂ (oneSiteCorrStep g49 φ49 i₃
    (fun p q x y =>
      cFF * bgCorrW g49 φ49 42 α49 HF49_vec α49 HF49_vec p q x y +
      cFU * bgCorrW g49 φ49 42 α49 HF49_vec β49 HU49_vec p q x y +
      cUU * bgCorrW g49 φ49 42 β49 HU49_vec β49 HU49_vec p q x y)))) 0 0 0 0
  have hFF := multiSitePairing_canonCfg4_symCheb 42 54 α49 α49 α49 cg49 cphis49 cHF0_49 cHF_49 cHF0_49 cHF_49 i₀ i₁ i₂ i₃
  have hFU := multiSitePairing_canonCfg4_symCheb 42 54 α49 α49 β49 cg49 cphis49 cHF0_49 cHF_49 cHU0_49 cHU_49 i₀ i₁ i₂ i₃
  have hUU := multiSitePairing_canonCfg4_symCheb 42 54 α49 β49 β49 cg49 cphis49 cHU0_49 cHU_49 cHU0_49 cHU_49 i₀ i₁ i₂ i₃
  dsimp only at hFF hFU hUU
  rw [h3, h2, h1, h0]
  unfold Φ_FF49 Φ_FU49 Φ_UU49 F49 U49 HF49_vec HU49_vec g49 φ49
  rw [hFF, hFU, hUU]

private lemma canonicalLinearPairing_pkt49 {Φ : (Fin 49 → ℝ) → (Fin 49 → ℝ) → ℝ} :
    canonicalLinearPairing 49 pkt49 Φ =
      pkt49.c_star * multiSitePairing 49 (canonCfg0 49) Φ +
      49 * multiSitePairing 49 (canonCfg1 49 (.one probeL49)) Φ +
      1176 * multiSitePairing 49 (canonCfg2 49 (.one probeH49) (.one probeH49)) Φ := by
  unfold canonicalLinearPairing
  change pkt49.c_star * multiSitePairing 49 (canonCfg0 49) Φ +
    ((49 : ℕ) : ℝ) * (∑ a : Fin 1, multiSitePairing 49 (canonCfg1 49 (.one probeL49)) Φ) +
    (((49 : ℕ) : ℝ) * (((49 : ℕ) : ℝ) - 1) / 2) *
      (∑ b₁ : Fin 1, ∑ b₂ : Fin 1,
        multiSitePairing 49 (canonCfg2 49 (.one probeH49) (.one probeH49)) Φ) = _
  simp only [Fin.sum_univ_one, Nat.cast_ofNat]
  ring

private lemma canonicalQuadPairing_pkt49 {Φ : (Fin 49 → ℝ) → (Fin 49 → ℝ) → ℝ}
    (hperm : ∀ (cfg : Fin 49 → SiteInsertion) (σ : Equiv.Perm (Fin 49)),
      multiSitePairing 49 (cfg ∘ σ) Φ = multiSitePairing 49 cfg Φ) :
    canonicalQuadPairing 49 pkt49 Φ =
      pkt49.c_star ^ 2 * multiSitePairing 49 (canonCfg0 49) Φ
      + 98 * pkt49.c_star * multiSitePairing 49 (canonCfg1 49 (.one probeL49)) Φ
      + 2352 * pkt49.c_star * multiSitePairing 49 (canonCfg2 49 (.one probeH49) (.one probeH49)) Φ
      + 49 * multiSitePairing 49 (canonCfg1 49 (.two probeL49 probeL49)) Φ
      + 2352 * multiSitePairing 49 (canonCfg2 49 (.one probeL49) (.one probeL49)) Φ
      + 2352 * (multiSitePairing 49 (canonCfg2 49 (.two probeL49 probeH49) (.one probeH49)) Φ +
                multiSitePairing 49 (canonCfg2 49 (.two probeH49 probeL49) (.one probeH49)) Φ)
      + 1176 * multiSitePairing 49 (canonCfg2 49 (.two probeH49 probeH49) (.two probeH49 probeH49)) Φ
      + 110544 * (multiSitePairing 49 (canonCfg3 49 (.one probeL49) (.one probeH49) (.one probeH49)) Φ +
                  multiSitePairing 49 (canonCfg3 49 (.two probeH49 probeH49) (.one probeH49) (.one probeH49)) Φ)
      + 1271256 * multiSitePairing 49
          (canonCfg4 49 (.one probeH49) (.one probeH49) (.one probeH49) (.one probeH49)) Φ := by
  unfold canonicalQuadPairing
  dsimp only
  change pkt49.c_star ^ 2 * multiSitePairing 49 (canonCfg0 49) Φ
    + 2 * pkt49.c_star * ((49 : ℕ) : ℝ) *
        (∑ _ : Fin 1, multiSitePairing 49 (canonCfg1 49 (.one probeL49)) Φ)
    + pkt49.c_star * ((49 : ℕ) : ℝ) * (((49 : ℕ) : ℝ) - 1) *
        (∑ _ : Fin 1, ∑ _ : Fin 1,
          multiSitePairing 49 (canonCfg2 49 (.one probeH49) (.one probeH49)) Φ)
    + ((49 : ℕ) : ℝ) *
        (∑ _ : Fin 1, ∑ _ : Fin 1,
          multiSitePairing 49 (canonCfg1 49 (.two probeL49 probeL49)) Φ)
    + ((49 : ℕ) : ℝ) * (((49 : ℕ) : ℝ) - 1) *
        (∑ _ : Fin 1, ∑ _ : Fin 1,
          multiSitePairing 49 (canonCfg2 49 (.one probeL49) (.one probeL49)) Φ)
    + (((49 : ℕ) : ℝ) * (((49 : ℕ) : ℝ) - 1) / 2) *
        (∑ _ : Fin 1, ∑ _ : Fin 1, ∑ _ : Fin 1,
          (multiSitePairing 49 (canonCfg2 49 (.two probeL49 probeH49) (.one probeH49)) Φ +
           multiSitePairing 49 (canonCfg2 49 (.one probeH49) (.two probeL49 probeH49)) Φ +
           multiSitePairing 49 (canonCfg2 49 (.two probeH49 probeL49) (.one probeH49)) Φ +
           multiSitePairing 49 (canonCfg2 49 (.one probeH49) (.two probeH49 probeL49)) Φ))
    + ((49 : ℕ) : ℝ) * (((49 : ℕ) : ℝ) - 1) * (((49 : ℕ) : ℝ) - 2) *
        (∑ _ : Fin 1, ∑ _ : Fin 1, ∑ _ : Fin 1,
          multiSitePairing 49 (canonCfg3 49 (.one probeL49) (.one probeH49) (.one probeH49)) Φ)
    + (((49 : ℕ) : ℝ) * (((49 : ℕ) : ℝ) - 1) / 4) *
        (∑ _ : Fin 1, ∑ _ : Fin 1, ∑ _ : Fin 1, ∑ _ : Fin 1,
          (multiSitePairing 49 (canonCfg2 49 (.two probeH49 probeH49) (.two probeH49 probeH49)) Φ +
           multiSitePairing 49 (canonCfg2 49 (.two probeH49 probeH49) (.two probeH49 probeH49)) Φ))
    + (((49 : ℕ) : ℝ) * (((49 : ℕ) : ℝ) - 1) * (((49 : ℕ) : ℝ) - 2) / 4) *
        (∑ _ : Fin 1, ∑ _ : Fin 1, ∑ _ : Fin 1, ∑ _ : Fin 1,
          (multiSitePairing 49 (canonCfg3 49 (.two probeH49 probeH49) (.one probeH49) (.one probeH49)) Φ +
           multiSitePairing 49 (canonCfg3 49 (.one probeH49) (.two probeH49 probeH49) (.one probeH49)) Φ +
           multiSitePairing 49 (canonCfg3 49 (.two probeH49 probeH49) (.one probeH49) (.one probeH49)) Φ +
           multiSitePairing 49 (canonCfg3 49 (.one probeH49) (.two probeH49 probeH49) (.one probeH49)) Φ))
    + (((49 : ℕ) : ℝ) * (((49 : ℕ) : ℝ) - 1) * (((49 : ℕ) : ℝ) - 2) * (((49 : ℕ) : ℝ) - 3) / 4) *
        (∑ _ : Fin 1, ∑ _ : Fin 1, ∑ _ : Fin 1, ∑ _ : Fin 1,
          multiSitePairing 49
            (canonCfg4 49 (.one probeH49) (.one probeH49) (.one probeH49) (.one probeH49)) Φ) = _
  simp only [Fin.sum_univ_one, Nat.cast_ofNat]
  rw [swap01_cfg2_49 hperm (.two probeL49 probeH49) (.one probeH49),
      swap01_cfg2_49 hperm (.two probeH49 probeL49) (.one probeH49),
      swap01_cfg3_49 hperm (.two probeH49 probeH49) (.one probeH49) (.one probeH49)]
  ring

/-- **Exact K2-Outermost 7-Branch Tree Decomposition of `canonicalProbedThreeArrayEnergy 49`**:
Every `.two` site except `v2hh_49` sits outermost at `(X, Y) = (0, 0)`. -/
theorem canonicalProbedThreeArrayEnergy_49_eq_tree :
    canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 =
      v0_49 + v1ll_49 + v2hh_49 + vL_49 + v2lh_49 + v3_49 + v4_2h_49 := by
  have hpFF : ∀ (cfg : Fin 49 → SiteInsertion) (σ : Equiv.Perm (Fin 49)),
      multiSitePairing 49 (cfg ∘ σ) Φ_FF49 = multiSitePairing 49 cfg Φ_FF49 :=
    perm_Φ49 α49_pos α49_pos isCoordPolynomial_F49 isCoordPolynomial_F49
      isPermSymmetric_F49 isPermSymmetric_F49
  have hpFU : ∀ (cfg : Fin 49 → SiteInsertion) (σ : Equiv.Perm (Fin 49)),
      multiSitePairing 49 (cfg ∘ σ) Φ_FU49 = multiSitePairing 49 cfg Φ_FU49 :=
    perm_Φ49 α49_pos β49_pos isCoordPolynomial_F49 isCoordPolynomial_U49
      isPermSymmetric_F49 isPermSymmetric_U49
  have hpUU : ∀ (cfg : Fin 49 → SiteInsertion) (σ : Equiv.Perm (Fin 49)),
      multiSitePairing 49 (cfg ∘ σ) Φ_UU49 = multiSitePairing 49 cfg Φ_UU49 :=
    perm_Φ49 β49_pos β49_pos isCoordPolynomial_U49 isCoordPolynomial_U49
      isPermSymmetric_U49 isPermSymmetric_U49
  unfold canonicalProbedThreeArrayEnergy
  change multiSitePairing 49 (canonCfg0 49) Φ_FF49
    - 2 * canonicalLinearPairing 49 pkt49 Φ_FF49
    + 2 * canonicalLinearPairing 49 pkt49 Φ_FU49
    + 2 * canonicalQuadPairing 49 pkt49 Φ_FF49
    - 2 * canonicalQuadPairing 49 pkt49 Φ_FU49
    + canonicalQuadPairing 49 pkt49 Φ_UU49 = _
  rw [canonicalLinearPairing_pkt49, canonicalLinearPairing_pkt49,
      canonicalQuadPairing_pkt49 hpFF, canonicalQuadPairing_pkt49 hpFU,
      canonicalQuadPairing_pkt49 hpUU]
  have h0 := combo49_cfg0
    (1 - 2 * pkt49.c_star + 2 * pkt49.c_star ^ 2)
    (2 * pkt49.c_star - 2 * pkt49.c_star ^ 2)
    (pkt49.c_star ^ 2)
  have h1ll := combo49_cfg1 98 (-98) 49 (.two probeL49 probeL49)
  have h1l := combo49_cfg1
    (49 * (-2 + 4 * pkt49.c_star)) (49 * (2 - 4 * pkt49.c_star)) (98 * pkt49.c_star)
    (.one probeL49)
  have h2hh := combo49_cfg2 2352 (-2352) 1176
    (.two probeH49 probeH49) (.two probeH49 probeH49)
  have h2ll := combo49_cfg2 4704 (-4704) 2352 (.one probeL49) (.one probeL49)
  have h2h := combo49_cfg2
    (2352 * (-1 + 2 * pkt49.c_star)) (2352 * (1 - 2 * pkt49.c_star)) (2352 * pkt49.c_star)
    (.one probeH49) (.one probeH49)
  have h2lh_a := combo49_cfg2 9408 (-9408) 4704 (.two probeL49 probeH49) (.one probeH49)
  have h2lh_b := combo49_cfg2 9408 (-9408) 4704 (.two probeH49 probeL49) (.one probeH49)
  have h3_a := combo49_cfg3 221088 (-221088) 110544
    (.one probeL49) (.one probeH49) (.one probeH49)
  have h3_b := combo49_cfg3 221088 (-221088) 110544
    (.two probeH49 probeH49) (.one probeH49) (.one probeH49)
  have h4 := combo49_cfg4 2542512 (-2542512) 1271256
    (.one probeH49) (.one probeH49) (.one probeH49) (.one probeH49)
  have hB := α49_pos.le
  have hg := continuous_g49
  have hφ := continuous_φ49
  have hL_lin : vL_49 =
      oneSiteCorrStep g49 φ49 (.one probeL49)
        (oneSiteCorrStep g49 φ49 (.one probeL49) W2ll_49) 0 0 0 0 +
      oneSiteCorrStep g49 φ49 (.one probeL49) W1l_49 0 0 0 0 :=
    oneSiteCorrStep_add hB hg hφ (.one probeL49)
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ (.one probeL49)
        (isOrthBoxBounded_bgCombo49 44 4704 (-4704) 2352))
      (isOrthBoxBounded_bgCombo49 45 _ _ _) 0 0 0 0
  have h4_lin : v4_2h_49 =
      oneSiteCorrStep g49 φ49 (.one probeH49)
        (oneSiteCorrStep g49 φ49 (.one probeH49)
          (oneSiteCorrStep g49 φ49 (.one probeH49)
            (oneSiteCorrStep g49 φ49 (.one probeH49) W4_49))) 0 0 0 0 +
      oneSiteCorrStep g49 φ49 (.one probeH49)
        (oneSiteCorrStep g49 φ49 (.one probeH49) W2h_49) 0 0 0 0 :=
    oneSiteCorrStep_add hB hg hφ (.one probeH49)
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ (.one probeH49)
        (isOrthBoxBounded_oneSiteCorrStep hB hg hφ (.one probeH49)
          (isOrthBoxBounded_oneSiteCorrStep hB hg hφ (.one probeH49)
            (isOrthBoxBounded_bgCombo49 42 2542512 (-2542512) 1271256))))
      (isOrthBoxBounded_oneSiteCorrStep hB hg hφ (.one probeH49)
        (isOrthBoxBounded_bgCombo49 44 _ _ _)) 0 0 0 0
  unfold v0_49 v1ll_49 v2hh_49 v2lh_49 v3_49 U2lh_49 U3_49
  rw [hL_lin, h4_lin]
  dsimp only [W0_49, W1ll_49, W1l_49, W2hh_49, W2ll_49, W2h_49, W2lh_49, W3_49, W4_49] at *
  linarith

theorem probedThreeArrayEnergy_49_eq_canonical :
    probedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 =
      canonicalProbedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 :=
  probedThreeArrayEnergy_eq_canonical (by decide : 4 ≤ 49) α49_pos β49_pos pkt49
    isCoordPolynomial_F49 isCoordPolynomial_U49 isPermSymmetric_F49 isPermSymmetric_U49

theorem probedThreeArrayEnergy_49_eq_tree :
    probedThreeArrayEnergy 49 α49 β49 pkt49 F49 U49 =
      v0_49 + v1ll_49 + v2hh_49 + vL_49 + v2lh_49 + v3_49 + v4_2h_49 :=
  probedThreeArrayEnergy_49_eq_canonical.trans canonicalProbedThreeArrayEnergy_49_eq_tree

/-! ## Section 3: Machine-Checked `S = 88` Tube Bounds for `v0_49` -/

private lemma inChebTube_mkHVec88List {γ : ℝ} (hγ : 0 < γ)
    (cH0 : List ℤ) (cH : Fin 4 → List ℤ) (p : Fin 5) :
    let t := (mkHVec88List cH0 cH).getD p.1 ([], 0)
    InChebTube 88 γ t.1 t.2 (scaledHVec 49 54 γ cH0 cH p) := by
  have hp88 : ∀ cs : List ℤ, InChebTube 88 γ (promote54To88 cs) 0 (evalChebScaled 54 γ cs) :=
    fun cs => inChebTube_congr_fn (InChebTube.of_poly 88 γ (promote54To88 cs))
      (evalChebScaled_promote54To88 γ cs)
  fin_cases p
  · exact hp88 cH0
  · exact inChebTube_fastTubeDivNat hγ (by norm_num : 0 < 49) (hp88 (cH 0))
  · exact inChebTube_fastTubeDivNat hγ (by norm_num : 0 < 49) (hp88 (cH 1))
  · exact inChebTube_fastTubeDivNat hγ (by norm_num : 0 < 49) (hp88 (cH 2))
  · exact inChebTube_fastTubeDivNat hγ (by norm_num : 0 < 49) (hp88 (cH 3))

lemma inChebTube_hfAlpha88 (p : Fin 5) :
    InChebTube 88 α49 (hfAlpha88_data p).1 (hfAlpha88_data p).2 (HF49_vec p) :=
  inChebTube_of_pair_eq (congrArg (fun l => l.getD p.1 ([], 0)) hfAlpha88_list_eq)
    (inChebTube_mkHVec88List α49_pos cHF0_49 cHF_49 p)

lemma inChebTube_huBeta88 (p : Fin 5) :
    InChebTube 88 β49 (huBeta88_data p).1 (huBeta88_data p).2 (HU49_vec p) :=
  inChebTube_of_pair_eq (congrArg (fun l => l.getD p.1 ([], 0)) huBeta88_list_eq)
    (inChebTube_mkHVec88List β49_pos cHU0_49 cHU_49 p)

private lemma map_getD_fin5 {α β : Type} (f : α → β)
    (a0 a1 a2 a3 a4 d : α) (b : β) (p : Fin 5) :
    f ([a0, a1, a2, a3, a4].getD p.1 d) = ([a0, a1, a2, a3, a4].map f).getD p.1 b := by
  fin_cases p <;> rfl

lemma inChebTube_hfBeta88 (p : Fin 5) :
    InChebTube 88 β49 (hfBeta88_data p).1 (hfBeta88_data p).2 (HF49_vec p) := by
  have hmem : ∀ τ ∈ Icc 0 β49, τ ∈ Icc 0 α49 :=
    fun _ hτ => ⟨hτ.1, hτ.2.trans β49_le_α49⟩
  have hz : ∀ τ : ℝ, 2 * (τ / α49) - 1 =
        (((-7 : ℤ) : ℝ) + ((59 : ℤ) : ℝ) * (2 * (τ / β49) - 1)) / ((66 : ℕ) : ℝ) := by
    intro τ; unfold α49 β49; push_cast; ring
  have haff := inChebTube_sAffineTube 88 β49_pos (-7) 59 (by norm_num : 0 < 66)
    (inChebTube_hfAlpha88 p) (L := fun τ => τ) continuous_id hmem hz
  have hmap : (let t := hfAlpha88_data p; sAffineTube (-7) 59 66 t.1 t.2) =
      (hfAlpha88_list.map (fun t => sAffineTube (-7) 59 66 t.1 t.2)).getD p.1 ([], 0) :=
    map_getD_fin5 (fun t : List ℤ × ℕ => sAffineTube (-7) 59 66 t.1 t.2) _ _ _ _ _ ([], 0) ([], 0) p
  have hlist : hfAlpha88_list.map (fun t => sAffineTube (-7) 59 66 t.1 t.2) = hfBeta88_list := by
    rw [← hfAlpha88_list_eq]; exact hfBeta88_list_eq
  exact inChebTube_of_pair_eq (hmap.trans (congrArg (fun l => l.getD p.1 ([], 0)) hlist)) haff

lemma sBilinearInt88_bounds {γ : ℝ} (hγ : 0 < γ) {num den : ℕ} (hden : 0 < den)
    (hscale : ((num : ℝ) / (den : ℝ)) * (2 / γ) = 1)
    {bg : Fin 5 → Fin 5 → List ℤ × ℕ} {tA tB : Fin 5 → List ℤ × ℕ}
    {bgFn : Fin 5 → Fin 5 → ℝ → ℝ} {aFn bFn : Fin 5 → ℝ → ℝ}
    (hbg : ∀ p q, InChebTube 88 γ (bg p q).1 (bg p q).2 (bgFn p q))
    (hA : ∀ p, InChebTube 88 γ (tA p).1 (tA p).2 (aFn p))
    (hB : ∀ q, InChebTube 88 γ (tB q).1 (tB q).2 (bFn q)) :
    let LH := sBilinearInt88 num den bg tA tB
    (LH.1 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) ≤
        (∫ τ in (0 : ℝ)..γ, ∑ p : Fin 5, ∑ q : Fin 5, bgFn p q τ * aFn p τ * bFn q τ) ∧
      (∫ τ in (0 : ℝ)..γ, ∑ p : Fin 5, ∑ q : Fin 5, bgFn p q τ * aFn p τ * bFn q τ) ≤
        (LH.2 : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
  dsimp only [sBilinearInt88]
  rw [forceNatB_eq, optBind_some, forceNatBList_eq, optBind_some, forceNatB_eq, optBind_some]
  set B := fastPow2 200
  set tot := sFastSumFin5 fun p =>
    sFastSumFin5 fun q =>
      sTubeMul88K (fastPow2 8) B (mkTreePows 8 B).2 (fastPow2 89) 152 (bg p q)
        (sTubeMul88K (fastPow2 8) B (mkTreePows 8 B).2 (fastPow2 89) 104 (tA p) (tB q))
  have hpair : ∀ p q : Fin 5,
      let prod := sTubeMul88K (fastPow2 8) B (mkTreePows 8 B).2 (fastPow2 89) 152 (bg p q)
        (sTubeMul88K (fastPow2 8) B (mkTreePows 8 B).2 (fastPow2 89) 104 (tA p) (tB q))
      InChebTube 88 γ prod.1 prod.2 (fun τ => bgFn p q τ * aFn p τ * bFn q τ) := by
    intro p q
    have hab := inChebTube_sTubeMul88K hγ 8 B 104 (hA p) (hB q)
    have h3 := inChebTube_sTubeMul88K hγ 8 B 152 (hbg p q) hab
    refine inChebTube_congr_fn h3 ?_
    ext τ; ring
  have htot : InChebTube 88 γ tot.1 tot.2
      (fun τ => ∑ p : Fin 5, ∑ q : Fin 5, bgFn p q τ * aFn p τ * bFn q τ) :=
    inChebTube_sFastSumFin5 _ _ fun p =>
      inChebTube_sFastSumFin5 _ _ fun q => hpair p q
  have hint := inChebTube_polyIntZ hγ htot (num : ℤ) hden
  have hpt := hint.2 γ ⟨hγ.le, le_rfl⟩
  have hscale' : ((((num : ℕ) : ℤ) : ℝ) / ((den : ℕ) : ℝ)) * (2 / γ) = 1 := by
    simpa using hscale
  have hat1 : evalChebScaled 88 γ (polyIntZ (num : ℤ) den tot.1) γ =
      (((polyIntZ (num : ℤ) den tot.1).sum : ℤ) : ℝ) * ((2 : ℝ)⁻¹ ^ 88) := by
    unfold evalChebScaled
    rw [div_self hγ.ne', show (2 : ℝ) * 1 - 1 = 1 by norm_num, evalChebZ_at_one, mul_comm]
  have hpint_eq : (sPolyInt (.pos num) den (tot.1.map ofIntS)).map toIntS =
      polyIntZ (num : ℤ) den tot.1 := by
    rw [map_toIntS_sPolyInt _ hden]
    have hmap : (tot.1.map ofIntS).map toIntS = tot.1 := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]; rfl
  have herr_eq : ceilDivNat (2 * ((num : ℕ) : ℤ).natAbs * tot.2) den + 3 * tot.1.length =
      ceilDivNat ((2 * num) * tot.2) den + 3 * tot.1.length := by
    simp [Nat.mul_assoc]
  dsimp only at hpt
  rw [hscale', one_mul, hat1, herr_eq, ← hpint_eq] at hpt
  set pint := (sPolyInt (.pos num) den (tot.1.map ofIntS)).map toIntS
  set perr : ℕ := ceilDivNat ((2 * num) * tot.2) den + 3 * tot.1.length
  set I : ℝ := ∫ τ in (0 : ℝ)..γ, ∑ p : Fin 5, ∑ q : Fin 5, bgFn p q τ * aFn p τ * bFn q τ
  have hneg := neg_abs_le (I - (pint.sum : ℝ) * ((2 : ℝ)⁻¹ ^ 88))
  have hpos := le_abs_self (I - (pint.sum : ℝ) * ((2 : ℝ)⁻¹ ^ 88))
  dsimp only
  rw [Int.cast_sub, Int.cast_add, Int.cast_natCast, sub_mul, add_mul]
  exact ⟨by linarith, by linarith⟩

/-- **Machine-Checked Bounds on `v0_49`**:
`1.04441498 ≤ v0_49 ≤ 1.04441574` (`± 3.8 × 10⁻⁷`). -/
theorem v0_49_bounds :
    (104441498 : ℝ) / 100000000 ≤ v0_49 ∧
      v0_49 ≤ (104441574 : ℝ) / 100000000 := by
  have h46_fn : ∀ p q, InChebTube 88 α49 (bgDensity49_data 4 p q).1 (bgDensity49_data 4 p q).2
      (bgDensity g49 φ49 46 p q) := fun p q => inChebTube_bgDensity49 4 p q
  have hbFF := sBilinearInt88_bounds α49_pos (by norm_num : 0 < 125)
    (by unfold α49; norm_num : ((66 : ℝ) / 125) * (2 / α49) = 1)
    h46_fn inChebTube_hfAlpha88 inChebTube_hfAlpha88
  have hbFU := sBilinearInt88_bounds β49_pos (by norm_num : 0 < 125)
    (by unfold β49; norm_num : ((59 : ℝ) / 125) * (2 / β49) = 1)
    inChebTube_bg46Beta49 inChebTube_hfBeta88 inChebTube_huBeta88
  have hbUU := sBilinearInt88_bounds β49_pos (by norm_num : 0 < 125)
    (by unfold β49; norm_num : ((59 : ℝ) / 125) * (2 / β49) = 1)
    inChebTube_bg46Beta49 inChebTube_huBeta88 inChebTube_huBeta88
  dsimp only at hbFF hbFU hbUU
  rw [bFF_v0_eq] at hbFF
  rw [bFU_v0_eq] at hbFU
  rw [bUU_v0_eq] at hbUU
  have hv0_eq : v0_49 =
      (1 - 2 * pkt49.c_star + 2 * pkt49.c_star ^ 2) *
        (∫ τ in (0 : ℝ)..α49,
          ∑ p : Fin 5, ∑ q : Fin 5, bgDensity g49 φ49 46 p q τ * HF49_vec p τ * HF49_vec q τ) +
      (2 * pkt49.c_star - 2 * pkt49.c_star ^ 2) *
        (∫ τ in (0 : ℝ)..β49,
          ∑ p : Fin 5, ∑ q : Fin 5, bgDensity g49 φ49 46 p q τ * HF49_vec p τ * HU49_vec q τ) +
      (pkt49.c_star ^ 2) *
        (∫ τ in (0 : ℝ)..β49,
          ∑ p : Fin 5, ∑ q : Fin 5, bgDensity g49 φ49 46 p q τ * HU49_vec p τ * HU49_vec q τ) := by
    unfold v0_49 W0_49 bgCombo49 bgCorrW bgCorrIntegrand
    have hm1 : max (0 : ℝ) (min (α49 - 0) (α49 - 0)) = α49 := by
      rw [sub_zero, min_self, max_eq_right α49_pos.le]
    have hm2 : max (0 : ℝ) (min (α49 - 0) (β49 - 0)) = β49 := by
      rw [sub_zero, sub_zero, min_eq_right β49_le_α49, max_eq_right β49_pos.le]
    have hm3 : max (0 : ℝ) (min (β49 - 0) (β49 - 0)) = β49 := by
      rw [sub_zero, min_self, max_eq_right β49_pos.le]
    simp only [hm1, hm2, hm3, Fin.cases_zero, zero_add]
  have hc_val : pkt49.c_star = (cStarZ49 : ℝ) * ((2 : ℝ)⁻¹ ^ 54) := rfl
  rw [hv0_eq, hc_val]
  unfold cStarZ49 at *
  norm_num at hbFF hbFU hbUU ⊢
  exact ⟨by linarith [hbFF.1, hbFU.1, hbUU.1], by linarith [hbFF.2, hbFU.2, hbUU.2]⟩

end TruthMines.UnconditionalPrimeGaps
