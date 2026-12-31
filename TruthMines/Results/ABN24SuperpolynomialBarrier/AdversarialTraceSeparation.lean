module

public import TruthMines.Results.ABN24SuperpolynomialBarrier.RotatedBellEnergy

/-!
# Holevo–Helstrom Output Trace-Distance Separation Against `adv_ε(W)`

Proves that whenever `2 * B + 2 ≤ (k + 1) / 2`, `k + 1 ≤ D`, `3 * (D * 2^k) * δ^2 ≤ 1 / 25`,
and `ε * 2^k < 1 / 2`, the output marginal `abnOutputState hΨ` of `abnFlipState D k B hk1 hkD δ`
has trace distance strictly greater than `9 / 10` from every Definition 4.2 `ε`-noisy mixed state
`ρ` (`IsABN24NoisyMixed (abnTreeLayers D k hk1 hkD) (2^D) ε ρ`), via the `R = 2^(D - k)`-block
majority-`|GHZ_-⟩` orthogonal projector `abnMajGHZMinusEffect` and `TruthMines.Core`'s
`re_hsInner_effect_sub_le_traceDistance`.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ABN24SuperpolynomialBarrier

noncomputable section

open TruthMines.Core
open TruthMines.Core.LinearAlgebra
open TruthMines.Core.InformationTheory.Quantum

private theorem ite_true_of {α : Type*} {P : Prop} [Decidable P] (h : P) (a b : α) :
    (if P then a else b) = a := by
  cases ‹Decidable P› with
  | isTrue _ => rfl
  | isFalse hn => exact absurd h hn

private theorem ite_false_of {α : Type*} {P : Prop} [Decidable P] (h : ¬ P) (a b : α) :
    (if P then a else b) = b := by
  cases ‹Decidable P› with
  | isTrue hp => exact absurd hp h
  | isFalse _ => rfl

/-! ## 1. Orthogonal Projectors, `hsInner` Identities, and Single-Block `|GHZ_±⟩` Projectors -/

theorem isQuantumEffect_of_proj {ι : Type*} [Fintype ι] [DecidableEq ι]
    {P : Matrix ι ι ℂ} (hPH : Pᴴ = P) (hPP : P * P = P) :
    IsQuantumEffect P := by
  have h1 : P = Pᴴ * P := by rw [hPH, hPP]
  have h1subH : (1 - P)ᴴ = 1 - P := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hPH]
  have h1subP : (1 - P) * (1 - P) = 1 - P := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, hPP]
    abel
  have h2 : 1 - P = (1 - P)ᴴ * (1 - P) := by rw [h1subH, h1subP]
  refine ⟨?_, ?_⟩
  · rw [h1]; exact Matrix.posSemidef_conjTranspose_mul_self P
  · rw [h2]; exact Matrix.posSemidef_conjTranspose_mul_self (1 - P)

theorem hsInner_pureVec_of_conjTranspose_eq {ι : Type} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hMH : Mᴴ = M) {ψ : ι → ℂ} (hψ : IsUnitVec ψ) :
    hsInner M (DensityMatrix.pureVec hψ).mat = star ψ ⬝ᵥ (M *ᵥ ψ) := by
  unfold hsInner DensityMatrix.pureVec
  rw [hMH]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

theorem hsInner_abnOutputState_of_conjTranspose_eq {n D : ℕ}
    {M : Matrix (ABNOut n) (ABNOut n) ℂ} (hMH : Mᴴ = M)
    {Ψ : ABNVec n D} (hΨ : IsUnitVec Ψ) :
    hsInner M (abnOutputState hΨ).mat =
      ∑ b : ABNBulk n D, star (fun y => Ψ (b, y)) ⬝ᵥ (M *ᵥ fun y => Ψ (b, y)) := by
  unfold abnOutputState hsInner DensityMatrix.pureVec
  rw [hMH]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, dotProduct, Matrix.mulVec]
  trans (∑ y₁ : ABNOut n, ∑ b : ABNBulk n D, ∑ y₂ : ABNOut n,
      star (Ψ (b, y₁)) * (M y₁ y₂ * Ψ (b, y₂)))
  · refine Finset.sum_congr rfl fun y₁ _ => ?_
    trans (∑ y₂ : ABNOut n, ∑ b : ABNBulk n D, star (Ψ (b, y₁)) * (M y₁ y₂ * Ψ (b, y₂)))
    · refine Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    exact Finset.sum_comm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun y₁ _ => (Finset.mul_sum _ _ _).symm

/-- Single-block `2^k`-qubit `|GHZ_+⟩` state `((√2)⁻¹) • (|0⟩ + |1^(2^k)⟩)`. -/
def ghzPlusVec (k : ℕ) : TreeBits k → ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (outKet 0 + outKet (onesBits k))

/-- Single-block `2^k`-qubit `|GHZ_-⟩` state `((√2)⁻¹) • (|0⟩ - |1^(2^k)⟩)`. -/
def ghzMinusVec (k : ℕ) : TreeBits k → ℂ :=
  (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) • (outKet 0 - outKet (onesBits k))

theorem isUnitVec_ghzMinusVec (k : ℕ) : IsUnitVec (ghzMinusVec k) := by
  unfold IsUnitVec
  have hne : onesBits k ≠ (0 : TreeBits k) := onesBits_ne_zero k
  let pair : Finset (TreeBits k) := {0, onesBits k}
  have hsub : (∑ y : TreeBits k, ‖ghzMinusVec k y‖ ^ 2) =
      ∑ y ∈ pair, ‖ghzMinusVec k y‖ ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ pair) fun y _ hy => ?_
    have hy0 : y ≠ 0 := fun h => hy (by simp [pair, h])
    have hy1 : y ≠ onesBits k := fun h => hy (by simp [pair, h])
    unfold ghzMinusVec outKet
    simp only [Pi.smul_apply, Pi.sub_apply, ite_false_of hy0, ite_false_of hy1,
      sub_zero, smul_zero, norm_zero]
    norm_num
  rw [hsub, Finset.sum_pair hne.symm]
  unfold ghzMinusVec outKet
  simp only [Pi.smul_apply, Pi.sub_apply, ↓reduceIte,
    ite_false_of hne.symm, ite_false_of hne, sub_zero, zero_sub, smul_eq_mul,
    mul_one, mul_neg, norm_neg, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (1 / 2 : ℝ) := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [hsq]
  norm_num

theorem dotProduct_star_ghzMinusVec_ghzPlusVec (k : ℕ) :
    star (ghzMinusVec k) ⬝ᵥ ghzPlusVec k = 0 := by
  unfold dotProduct
  simp only [Pi.star_apply]
  have hne : onesBits k ≠ (0 : TreeBits k) := onesBits_ne_zero k
  let pair : Finset (TreeBits k) := {0, onesBits k}
  have hsub : (∑ y : TreeBits k, star (ghzMinusVec k y) * ghzPlusVec k y) =
      ∑ y ∈ pair, star (ghzMinusVec k y) * ghzPlusVec k y := by
    symm
    refine Finset.sum_subset (Finset.subset_univ pair) fun y _ hy => ?_
    have hy0 : y ≠ 0 := fun h => hy (by simp [pair, h])
    have hy1 : y ≠ onesBits k := fun h => hy (by simp [pair, h])
    unfold ghzMinusVec ghzPlusVec outKet
    simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply,
      ite_false_of hy0, ite_false_of hy1, sub_zero, add_zero, smul_zero, star_zero, mul_zero]
  rw [hsub, Finset.sum_pair hne.symm]
  unfold ghzMinusVec ghzPlusVec outKet
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, ↓reduceIte,
    ite_false_of hne.symm, ite_false_of hne, smul_eq_mul, add_zero, sub_zero,
    zero_sub, mul_one, mul_neg, star_neg]
  ring

/-- Single-block rank-1 orthogonal projector `|GHZ_-⟩⟨GHZ_-|`. -/
def ghzMinusProj (k : ℕ) : Matrix (TreeBits k) (TreeBits k) ℂ :=
  (DensityMatrix.pureVec (isUnitVec_ghzMinusVec k)).mat

theorem conjTranspose_ghzMinusProj (k : ℕ) : (ghzMinusProj k)ᴴ = ghzMinusProj k :=
  (DensityMatrix.pureVec (isUnitVec_ghzMinusVec k)).isHermitian.eq

theorem ghzMinusProj_mul_self (k : ℕ) : ghzMinusProj k * ghzMinusProj k = ghzMinusProj k :=
  DensityMatrix.pureVec_mul_self (isUnitVec_ghzMinusVec k)

theorem ghzMinusProj_mulVec (k : ℕ) (v : TreeBits k → ℂ) :
    ghzMinusProj k *ᵥ v = (star (ghzMinusVec k) ⬝ᵥ v) • ghzMinusVec k := by
  funext x
  simp only [ghzMinusProj, DensityMatrix.pureVec, Matrix.mulVec, dotProduct,
    Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [← Finset.mul_sum, mul_comm]

theorem ghzMinusProj_mulVec_ghzPlusVec (k : ℕ) :
    ghzMinusProj k *ᵥ ghzPlusVec k = 0 := by
  rw [ghzMinusProj_mulVec, dotProduct_star_ghzMinusVec_ghzPlusVec, zero_smul]

/-- Single-block 2-outcome measurement projector (`b = 1` projects onto `|GHZ_-⟩`,
`b = 0` onto `(I - |GHZ_-⟩⟨GHZ_-|)`). -/
def ghzOutcomeProj (k : ℕ) (b : Fin 2) : Matrix (TreeBits k) (TreeBits k) ℂ :=
  if b = 1 then ghzMinusProj k else 1 - ghzMinusProj k

theorem conjTranspose_ghzOutcomeProj (k : ℕ) (b : Fin 2) :
    (ghzOutcomeProj k b)ᴴ = ghzOutcomeProj k b := by
  unfold ghzOutcomeProj
  by_cases hb : b = 1
  · rw [ite_true_of hb, conjTranspose_ghzMinusProj]
  · rw [ite_false_of hb, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
      conjTranspose_ghzMinusProj]

theorem ghzOutcomeProj_mul (k : ℕ) (a b : Fin 2) :
    ghzOutcomeProj k a * ghzOutcomeProj k b =
      if a = b then ghzOutcomeProj k a else 0 := by
  unfold ghzOutcomeProj
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  rcases fin2_eq_zero_or_one a with rfl | rfl <;>
    rcases fin2_eq_zero_or_one b with rfl | rfl
  · rw [ite_false_of h01, ite_true_of rfl, Matrix.sub_mul, Matrix.one_mul,
      Matrix.mul_sub, Matrix.mul_one, ghzMinusProj_mul_self]
    abel
  · rw [ite_false_of h01, ite_true_of rfl, ite_false_of h01,
      Matrix.sub_mul, Matrix.one_mul, ghzMinusProj_mul_self, sub_self]
  · rw [ite_true_of rfl, ite_false_of h01, ite_false_of h10,
      Matrix.mul_sub, Matrix.mul_one, ghzMinusProj_mul_self, sub_self]
  · rw [ite_true_of rfl, ite_true_of rfl, ghzMinusProj_mul_self]

/-! ## 2. `R`-Block Outcome Projectors and the Majority-`|GHZ_-⟩` Quantum Effect -/

/-- `R = 2^(D - k)`-block tensor-product outcome projector on `ABNOut (2^D)`. -/
def abnBlockOutcomeProj {D k : ℕ} (hkD : k ≤ D)
    (s : Fin (2 ^ (D - k)) → Fin 2) : Matrix (ABNOut (2 ^ D)) (ABNOut (2 ^ D)) ℂ :=
  Matrix.of fun x y =>
    ∏ r : Fin (2 ^ (D - k)),
      ghzOutcomeProj k (s r) (blockSlice hkD x r) (blockSlice hkD y r)

theorem conjTranspose_abnBlockOutcomeProj {D k : ℕ} (hkD : k ≤ D)
    (s : Fin (2 ^ (D - k)) → Fin 2) :
    (abnBlockOutcomeProj hkD s)ᴴ = abnBlockOutcomeProj hkD s := by
  ext x y
  simp only [Matrix.conjTranspose_apply, abnBlockOutcomeProj, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  have h := congrFun (congrFun (conjTranspose_ghzOutcomeProj k (s r))
    (blockSlice hkD x r)) (blockSlice hkD y r)
  simpa [Matrix.conjTranspose_apply] using h

theorem abnBlockOutcomeProj_mul {D k : ℕ} (hkD : k ≤ D)
    (s₁ s₂ : Fin (2 ^ (D - k)) → Fin 2) :
    abnBlockOutcomeProj hkD s₁ * abnBlockOutcomeProj hkD s₂ =
      if s₁ = s₂ then abnBlockOutcomeProj hkD s₁ else 0 := by
  ext x z
  rw [Matrix.mul_apply, ← Equiv.sum_comp (outBlockEquiv hkD).symm]
  have hpt : ∀ fy : Fin (2 ^ (D - k)) → TreeBits k,
      abnBlockOutcomeProj hkD s₁ x ((outBlockEquiv hkD).symm fy) *
        abnBlockOutcomeProj hkD s₂ ((outBlockEquiv hkD).symm fy) z =
      ∏ r : Fin (2 ^ (D - k)),
        (ghzOutcomeProj k (s₁ r) (blockSlice hkD x r) (fy r) *
          ghzOutcomeProj k (s₂ r) (fy r) (blockSlice hkD z r)) := by
    intro fy
    unfold abnBlockOutcomeProj
    rw [Matrix.of_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hy : blockSlice hkD ((outBlockEquiv hkD).symm fy) r = fy r :=
      congrFun ((outBlockEquiv hkD).apply_symm_apply fy) r
    rw [hy]
  rw [Finset.sum_congr rfl fun fy _ => hpt fy,
    ← Fintype.prod_sum (fun r yr =>
      ghzOutcomeProj k (s₁ r) (blockSlice hkD x r) yr *
        ghzOutcomeProj k (s₂ r) yr (blockSlice hkD z r))]
  have hprod : (∏ r : Fin (2 ^ (D - k)),
      ∑ yr : TreeBits k,
        ghzOutcomeProj k (s₁ r) (blockSlice hkD x r) yr *
          ghzOutcomeProj k (s₂ r) yr (blockSlice hkD z r)) =
      ∏ r : Fin (2 ^ (D - k)),
        (ghzOutcomeProj k (s₁ r) * ghzOutcomeProj k (s₂ r))
          (blockSlice hkD x r) (blockSlice hkD z r) := by
    refine Finset.prod_congr rfl fun r _ => rfl
  rw [hprod]
  by_cases hs : s₁ = s₂
  · subst hs
    rw [ite_true_of rfl]
    unfold abnBlockOutcomeProj
    rw [Matrix.of_apply]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [ghzOutcomeProj_mul, ite_true_of rfl]
  · rw [ite_false_of hs, Matrix.zero_apply]
    have hex : ∃ r₀ : Fin (2 ^ (D - k)), s₁ r₀ ≠ s₂ r₀ := by
      by_contra hnone; apply hs; funext r; by_contra hne; exact hnone ⟨r, hne⟩
    rcases hex with ⟨r₀, hr₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
    rw [ghzOutcomeProj_mul, ite_false_of hr₀, Matrix.zero_apply]

/-- Finset of strict-majority-`1` outcome strings (`2^(D - k) < 2 * #{r : s r = 1}`). -/
def majOutcomeFinset (D k : ℕ) : Finset (Fin (2 ^ (D - k)) → Fin 2) :=
  Finset.univ.filter fun s =>
    2 ^ (D - k) < 2 * (Finset.univ.filter fun r : Fin (2 ^ (D - k)) => s r = 1).card

/-- Strict-majority-`|GHZ_-⟩` measurement projector across the `R = 2^(D - k)` blocks. -/
def abnMajGHZMinusEffect {D k : ℕ} (hkD : k ≤ D) :
    Matrix (ABNOut (2 ^ D)) (ABNOut (2 ^ D)) ℂ :=
  ∑ s ∈ majOutcomeFinset D k, abnBlockOutcomeProj hkD s

theorem conjTranspose_abnMajGHZMinusEffect {D k : ℕ} (hkD : k ≤ D) :
    (abnMajGHZMinusEffect hkD)ᴴ = abnMajGHZMinusEffect hkD := by
  unfold abnMajGHZMinusEffect
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun s _ => conjTranspose_abnBlockOutcomeProj hkD s

theorem abnMajGHZMinusEffect_mul_self {D k : ℕ} (hkD : k ≤ D) :
    abnMajGHZMinusEffect hkD * abnMajGHZMinusEffect hkD = abnMajGHZMinusEffect hkD := by
  unfold abnMajGHZMinusEffect
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s₁ hs₁ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single s₁]
  · rw [abnBlockOutcomeProj_mul, ite_true_of rfl]
  · intro s₂ _ hs₂
    rw [abnBlockOutcomeProj_mul, ite_false_of (Ne.symm hs₂)]
  · intro h; exact absurd hs₁ h

theorem isQuantumEffect_abnMajGHZMinusEffect {D k : ℕ} (hkD : k ≤ D) :
    IsQuantumEffect (abnMajGHZMinusEffect hkD) :=
  isQuantumEffect_of_proj (conjTranspose_abnMajGHZMinusEffect hkD)
    (abnMajGHZMinusEffect_mul_self hkD)

theorem abnBlockOutcomeProj_mulVec_prod {D k : ℕ} (hkD : k ≤ D)
    (s : Fin (2 ^ (D - k)) → Fin 2)
    (φ : Fin (2 ^ (D - k)) → (TreeBits k → ℂ)) (x : ABNOut (2 ^ D)) :
    (abnBlockOutcomeProj hkD s *ᵥ (fun y => ∏ r, φ r (blockSlice hkD y r))) x =
      ∏ r : Fin (2 ^ (D - k)), (ghzOutcomeProj k (s r) *ᵥ φ r) (blockSlice hkD x r) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (outBlockEquiv hkD).symm]
  have hpt : ∀ fy : Fin (2 ^ (D - k)) → TreeBits k,
      abnBlockOutcomeProj hkD s x ((outBlockEquiv hkD).symm fy) *
        (∏ r : Fin (2 ^ (D - k)), φ r (blockSlice hkD ((outBlockEquiv hkD).symm fy) r)) =
      ∏ r : Fin (2 ^ (D - k)),
        (ghzOutcomeProj k (s r) (blockSlice hkD x r) (fy r) * φ r (fy r)) := by
    intro fy
    unfold abnBlockOutcomeProj
    rw [Matrix.of_apply, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hy : blockSlice hkD ((outBlockEquiv hkD).symm fy) r = fy r :=
      congrFun ((outBlockEquiv hkD).apply_symm_apply fy) r
    rw [hy]
  rw [Finset.sum_congr rfl fun fy _ => hpt fy,
    ← Fintype.prod_sum (fun r yr =>
      ghzOutcomeProj k (s r) (blockSlice hkD x r) yr * φ r yr)]

/-! ## 3. Exact Block Factorization of `abnNoisyCircuitApply` and Adversarial Kernel Property -/

theorem abnInitValid_eq_smul_outKet_zero {m : ℕ} {ξ : ABNOut m → ℂ}
    (hξ : ABNInitValid m ξ) :
    ξ = (ξ 0) • outKet (0 : ABNOut m) := by
  funext y
  simp only [Pi.smul_apply, smul_eq_mul, outKet]
  by_cases hy : y = 0
  · subst hy; rw [ite_true_of rfl, mul_one]
  · rw [ite_false_of hy, mul_zero]
    have hex : ∃ j : Fin m, y j ≠ 0 := by
      by_contra hnone; apply hy; funext j; by_contra hne; exact hnone ⟨j, hne⟩
    rcases hex with ⟨j, hj⟩
    exact hξ y ⟨j, j.2, hj⟩

theorem outKet_zero_eq_prod_blockSlice {D k : ℕ} (hkD : k ≤ D) :
    outKet (0 : ABNOut (2 ^ D)) =
      fun y => ∏ r : Fin (2 ^ (D - k)), outKet (0 : TreeBits k) (blockSlice hkD y r) := by
  funext y
  unfold outKet
  by_cases hy : y = 0
  · subst hy
    rw [ite_true_of rfl]
    symm
    refine Finset.prod_eq_one fun r _ => ?_
    have hr : blockSlice hkD (0 : ABNOut (2 ^ D)) r = 0 := rfl
    rw [hr, ite_true_of rfl]
  · rw [ite_false_of hy]
    have hex : ∃ w : Fin (2 ^ D), y w ≠ 0 := by
      by_contra hnone; apply hy; funext w; by_contra hne; exact hnone ⟨w, hne⟩
    rcases hex with ⟨w, hw⟩
    let r₀ := wireBlock hkD w
    let u₀ := wireLocal k w
    have hslice_ne : blockSlice hkD y r₀ ≠ 0 := by
      intro h0
      have hu := congrFun h0 u₀
      dsimp [blockSlice, r₀, u₀] at hu
      rw [mkWire_block_local hkD w] at hu
      exact hw hu
    symm
    exact Finset.prod_eq_zero (Finset.mem_univ r₀) (ite_false_of hslice_ne _ _)

theorem pauliStringOp_I (m : ℕ) :
    pauliStringOp (fun _ : Fin m => SinglePauli.I) = 1 := by
  ext x y
  unfold pauliStringOp
  rw [Matrix.of_apply, Matrix.one_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [ite_true_of rfl]
    refine Finset.prod_eq_one fun w _ => ?_
    rcases fin2_eq_zero_or_one (x w) with h | h <;> rw [h] <;> rfl
  · rw [ite_false_of hxy]
    have hex : ∃ w : Fin m, x w ≠ y w := by
      by_contra hnone; apply hxy; funext w; by_contra hne; exact hnone ⟨w, hne⟩
    rcases hex with ⟨w₀, hw₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ w₀) ?_
    rcases fin2_eq_zero_or_one (x w₀) with hx | hx <;>
      rcases fin2_eq_zero_or_one (y w₀) with hy | hy
    · exact absurd (hx.trans hy.symm) hw₀
    · rw [hx, hy]; rfl
    · rw [hx, hy]; rfl
    · exact absurd (hx.trans hy.symm) hw₀

theorem pauliStringOp_mulVec_prod_blockSlice {D k : ℕ} (hkD : k ≤ D)
    (P : Fin (2 ^ D) → SinglePauli)
    (φ : Fin (2 ^ (D - k)) → (TreeBits k → ℂ)) :
    pauliStringOp P *ᵥ (fun y => ∏ r, φ r (blockSlice hkD y r)) =
      fun x => ∏ r : Fin (2 ^ (D - k)),
        (pauliStringOp (fun u => P (mkWire hkD r u)) *ᵥ φ r) (blockSlice hkD x r) := by
  let eW : (Fin (2 ^ (D - k)) × Fin (2 ^ k)) ≃ Fin (2 ^ D) :=
    { toFun := fun p => mkWire hkD p.1 p.2
      invFun := fun w => (wireBlock hkD w, wireLocal k w)
      left_inv := fun ⟨r, u⟩ => Prod.ext (wireBlock_mkWire hkD r u) (wireLocal_mkWire hkD r u)
      right_inv := mkWire_block_local hkD }
  have hentry : ∀ x y : ABNOut (2 ^ D),
      pauliStringOp P x y =
        ∏ r : Fin (2 ^ (D - k)),
          pauliStringOp (fun u => P (mkWire hkD r u)) (blockSlice hkD x r) (blockSlice hkD y r) := by
    intro x y
    unfold pauliStringOp
    rw [Matrix.of_apply, ← Equiv.prod_comp eW, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [Matrix.of_apply]
    rfl
  funext x
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (outBlockEquiv hkD).symm]
  have hpt : ∀ fy : Fin (2 ^ (D - k)) → TreeBits k,
      pauliStringOp P x ((outBlockEquiv hkD).symm fy) *
        (∏ r : Fin (2 ^ (D - k)), φ r (blockSlice hkD ((outBlockEquiv hkD).symm fy) r)) =
      ∏ r : Fin (2 ^ (D - k)),
        (pauliStringOp (fun u => P (mkWire hkD r u)) (blockSlice hkD x r) (fy r) * φ r (fy r)) := by
    intro fy
    rw [hentry, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hy : blockSlice hkD ((outBlockEquiv hkD).symm fy) r = fy r :=
      congrFun ((outBlockEquiv hkD).apply_symm_apply fy) r
    rw [hy]
  rw [Finset.sum_congr rfl fun fy _ => hpt fy,
    ← Fintype.prod_sum (fun r yr =>
      pauliStringOp (fun u => P (mkWire hkD r u)) (blockSlice hkD x r) yr * φ r yr)]

theorem abnGateUnitary_liftBlockGate_mulVec_prod {D k : ℕ} (hkD : k ≤ D)
    (r₀ : Fin (2 ^ (D - k))) (g₀ : ABNTwoQubitGate (2 ^ k))
    (φ : Fin (2 ^ (D - k)) → (TreeBits k → ℂ)) :
    abnGateUnitary (liftBlockGate hkD r₀ g₀) *ᵥ (fun y => ∏ r, φ r (blockSlice hkD y r)) =
      fun x => ∏ r : Fin (2 ^ (D - k)),
        (Function.update φ r₀ (abnGateUnitary g₀ *ᵥ φ r₀) r) (blockSlice hkD x r) := by
  have hentry : ∀ x y : ABNOut (2 ^ D),
      abnGateUnitary (liftBlockGate hkD r₀ g₀) x y =
        ∏ r : Fin (2 ^ (D - k)),
          if r = r₀ then abnGateUnitary g₀ (blockSlice hkD x r) (blockSlice hkD y r)
          else if blockSlice hkD x r = blockSlice hkD y r then 1 else 0 := by
    intro x y
    conv_lhs => unfold abnGateUnitary; rw [Matrix.of_apply]
    have hiff :
        (∀ w : Fin (2 ^ D),
          w ≠ (liftBlockGate hkD r₀ g₀).j₁ → w ≠ (liftBlockGate hkD r₀ g₀).j₂ → x w = y w) ↔
        ((∀ r : Fin (2 ^ (D - k)), r ≠ r₀ → blockSlice hkD x r = blockSlice hkD y r) ∧
         (∀ u : Fin (2 ^ k), u ≠ g₀.j₁ → u ≠ g₀.j₂ →
           blockSlice hkD x r₀ u = blockSlice hkD y r₀ u)) := by
      constructor
      · intro hc
        refine ⟨fun r hr => ?_, fun u a b => ?_⟩
        · funext u
          dsimp [blockSlice]
          have h1 : mkWire hkD r u ≠ mkWire hkD r₀ g₀.j₁ := fun h =>
            hr (by have := congrArg (wireBlock hkD) h; simpa using this)
          have h2 : mkWire hkD r u ≠ mkWire hkD r₀ g₀.j₂ := fun h =>
            hr (by have := congrArg (wireBlock hkD) h; simpa using this)
          exact hc (mkWire hkD r u) h1 h2
        · dsimp [blockSlice]
          have h1 : mkWire hkD r₀ u ≠ mkWire hkD r₀ g₀.j₁ := fun h =>
            a (by have := congrArg (wireLocal k) h; simpa using this)
          have h2 : mkWire hkD r₀ u ≠ mkWire hkD r₀ g₀.j₂ := fun h =>
            b (by have := congrArg (wireLocal k) h; simpa using this)
          exact hc (mkWire hkD r₀ u) h1 h2
      · rintro ⟨hother, h0⟩ w a b
        rw [← mkWire_block_local hkD w]
        by_cases hr : wireBlock hkD w = r₀
        · rw [hr]
          refine h0 (wireLocal k w) (fun h => a ?_) (fun h => b ?_)
          · dsimp [liftBlockGate]; rw [← mkWire_block_local hkD w, hr, h]
          · dsimp [liftBlockGate]; rw [← mkWire_block_local hkD w, hr, h]
        · exact congrFun (hother (wireBlock hkD w) hr) (wireLocal k w)
    by_cases hc : ∀ w : Fin (2 ^ D),
        w ≠ (liftBlockGate hkD r₀ g₀).j₁ → w ≠ (liftBlockGate hkD r₀ g₀).j₂ → x w = y w
    · obtain ⟨hother, h0⟩ := hiff.mp hc
      rw [ite_true_of hc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hrest : (∏ r ∈ Finset.univ.erase r₀,
          if r = r₀ then abnGateUnitary g₀ (blockSlice hkD x r) (blockSlice hkD y r)
          else if blockSlice hkD x r = blockSlice hkD y r then (1 : ℂ) else 0) = 1 := by
        refine Finset.prod_eq_one fun r hr => ?_
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        rw [ite_false_of hne, ite_true_of (hother r hne)]
      rw [hrest, mul_one, ite_true_of rfl]
      unfold abnGateUnitary
      rw [Matrix.of_apply, ite_true_of h0]; rfl
    · rw [ite_false_of hc]
      by_cases hother : ∀ r : Fin (2 ^ (D - k)), r ≠ r₀ → blockSlice hkD x r = blockSlice hkD y r
      · have nh0 : ¬ (∀ u : Fin (2 ^ k), u ≠ g₀.j₁ → u ≠ g₀.j₂ →
            blockSlice hkD x r₀ u = blockSlice hkD y r₀ u) :=
          fun h0 => hc (hiff.mpr ⟨hother, h0⟩)
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
        rw [ite_true_of rfl]
        unfold abnGateUnitary
        rw [Matrix.of_apply, ite_false_of nh0]
      · have hex : ∃ r₁ : Fin (2 ^ (D - k)), r₁ ≠ r₀ ∧ blockSlice hkD x r₁ ≠ blockSlice hkD y r₁ := by
          by_contra hnone; apply hother; intro r hr; by_contra hne; exact hnone ⟨r, hr, hne⟩
        rcases hex with ⟨r₁, hr₁, hne₁⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ r₁) ?_
        rw [ite_false_of hr₁, ite_false_of hne₁]
  funext x
  simp only [Matrix.mulVec, dotProduct]
  rw [← Equiv.sum_comp (outBlockEquiv hkD).symm]
  have hpt : ∀ fy : Fin (2 ^ (D - k)) → TreeBits k,
      abnGateUnitary (liftBlockGate hkD r₀ g₀) x ((outBlockEquiv hkD).symm fy) *
        (∏ r : Fin (2 ^ (D - k)), φ r (blockSlice hkD ((outBlockEquiv hkD).symm fy) r)) =
      ∏ r : Fin (2 ^ (D - k)),
        ((if r = r₀ then abnGateUnitary g₀ (blockSlice hkD x r) (fy r)
          else if blockSlice hkD x r = fy r then 1 else 0) * φ r (fy r)) := by
    intro fy
    rw [hentry, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun r _ => ?_
    have hy : blockSlice hkD ((outBlockEquiv hkD).symm fy) r = fy r :=
      congrFun ((outBlockEquiv hkD).apply_symm_apply fy) r
    rw [hy]
  rw [Finset.sum_congr rfl fun fy _ => hpt fy,
    ← Fintype.prod_sum (fun r yr =>
      (if r = r₀ then abnGateUnitary g₀ (blockSlice hkD x r) yr
       else if blockSlice hkD x r = yr then 1 else 0) * φ r yr)]
  refine Finset.prod_congr rfl fun r _ => ?_
  by_cases hr : r = r₀
  · subst hr
    rw [Function.update_self]
    simp only [Matrix.mulVec, dotProduct, ↓reduceIte]
  · rw [Function.update_of_ne hr]
    rw [Finset.sum_eq_single (blockSlice hkD x r)]
    · rw [ite_false_of hr, ite_true_of rfl, one_mul]
    · intro yr _ hyr
      rw [ite_false_of hr, ite_false_of (Ne.symm hyr), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h

theorem prod_liftBlockGate_mulVec_prod {D k : ℕ} (hkD : k ≤ D)
    (r₀ : Fin (2 ^ (D - k))) (L : List (ABNTwoQubitGate (2 ^ k)))
    (φ : Fin (2 ^ (D - k)) → (TreeBits k → ℂ)) :
    (((L.map (liftBlockGate hkD r₀)).map abnGateUnitary).prod) *ᵥ
        (fun y => ∏ r, φ r (blockSlice hkD y r)) =
      fun x => ∏ r : Fin (2 ^ (D - k)),
        (Function.update φ r₀ ((L.map abnGateUnitary).prod *ᵥ φ r₀) r) (blockSlice hkD x r) := by
  induction L with
  | nil =>
      simp only [List.map_nil, List.prod_nil, Matrix.one_mulVec]
      funext x
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hr : r = r₀
      · subst hr; rw [Function.update_self]
      · rw [Function.update_of_ne hr]
  | cons g₀ gs ih =>
      simp only [List.map_cons, List.prod_cons, ← Matrix.mulVec_mulVec]
      rw [ih, abnGateUnitary_liftBlockGate_mulVec_prod]
      funext x
      refine Finset.prod_congr rfl fun r _ => ?_
      by_cases hr : r = r₀
      · subst hr; simp only [Function.update_self]
      · simp only [Function.update_of_ne hr]

theorem abnTreeLayers_mulVec_prod {D k : ℕ} (hk1 : 1 ≤ k) (hkD : k ≤ D) (ℓ : Fin D)
    (φ : Fin (2 ^ (D - k)) → (TreeBits k → ℂ)) :
    ((abnTreeLayers D k hk1 hkD ℓ).map abnGateUnitary).prod *ᵥ
        (fun y => ∏ r, φ r (blockSlice hkD y r)) =
      fun x => ∏ r : Fin (2 ^ (D - k)),
        (blockLayerUnitary k hk1 ℓ.1 *ᵥ φ r) (blockSlice hkD x r) := by
  unfold abnTreeLayers
  have hrec : ∀ (R_list : List (Fin (2 ^ (D - k)))), R_list.Nodup →
      (((R_list.flatMap fun r => (blockLayerGates k hk1 ℓ.1).map (liftBlockGate hkD r)).map
          abnGateUnitary).prod) *ᵥ (fun y => ∏ r, φ r (blockSlice hkD y r)) =
        fun x => ∏ r : Fin (2 ^ (D - k)),
          (if r ∈ R_list then blockLayerUnitary k hk1 ℓ.1 *ᵥ φ r else φ r)
            (blockSlice hkD x r) := by
    intro R_list
    induction R_list with
    | nil =>
        intro _
        simp only [List.flatMap_nil, List.map_nil, List.prod_nil, Matrix.one_mulVec,
          List.not_mem_nil, ↓reduceIte]
    | cons r₀ rs ih =>
        intro hnd
        obtain ⟨hnot_mem, hnd_rs⟩ := List.nodup_cons.mp hnd
        rw [List.flatMap_cons, List.map_append, List.prod_append, ← Matrix.mulVec_mulVec,
          ih hnd_rs, prod_liftBlockGate_mulVec_prod]
        funext x
        refine Finset.prod_congr rfl fun r _ => ?_
        by_cases hr : r = r₀
        · subst hr
          rw [Function.update_self, ite_false_of hnot_mem,
            ite_true_of List.mem_cons_self]
          rfl
        · rw [Function.update_of_ne hr]
          by_cases hm : r ∈ rs
          · rw [ite_true_of hm, ite_true_of (List.mem_cons_of_mem r₀ hm)]
          · have hnm : r ∉ r₀ :: rs := fun h => by
              rcases List.mem_cons.mp h with heq | hmem
              · exact hr heq
              · exact hm hmem
            rw [ite_false_of hm, ite_false_of hnm]
  rw [hrec (List.finRange (2 ^ (D - k))) (List.nodup_finRange _)]
  funext x
  refine Finset.prod_congr rfl fun r _ => ?_
  rw [ite_true_of (List.mem_finRange r)]

theorem abnNoisyCircuitApply_abnTreeLayers_outKet_zero {D k : ℕ} (hk1 : 1 ≤ k) (hkD : k ≤ D) :
    ∀ (d : ℕ) (idx : Fin d → Fin D) (E : Fin (d + 1) → (Fin (2 ^ D) → SinglePauli)),
      abnNoisyCircuitApply d (fun i => abnTreeLayers D k hk1 hkD (idx i)) E (outKet 0) =
        fun y => ∏ r : Fin (2 ^ (D - k)),
          abnNoisyCircuitApply d (fun i => blockLayerGates k hk1 (idx i).1)
            (fun i u => E i (mkWire hkD r u)) (outKet 0) (blockSlice hkD y r)
  | 0, _, E => by
      unfold abnNoisyCircuitApply
      rw [outKet_zero_eq_prod_blockSlice hkD, pauliStringOp_mulVec_prod_blockSlice hkD]
  | d + 1, idx, E => by
      unfold abnNoisyCircuitApply
      dsimp only
      rw [abnNoisyCircuitApply_abnTreeLayers_outKet_zero hk1 hkD d
            (fun i => idx i.castSucc) (fun i => E i.castSucc),
          abnTreeLayers_mulVec_prod hk1 hkD (idx (Fin.last d)),
          pauliStringOp_mulVec_prod_blockSlice hkD (E (Fin.last (d + 1)))]
      rfl

theorem abnNoisyCircuitApply_all_I_eq_blockBellCircuitVec {k : ℕ} (hk1 : 1 ≤ k) :
    ∀ (d : ℕ) (E₀ : Fin (d + 1) → (Fin (2 ^ k) → SinglePauli)),
      (∀ (i : Fin (d + 1)) (u : Fin (2 ^ k)), E₀ i u = SinglePauli.I) →
      abnNoisyCircuitApply d (fun i : Fin d => blockLayerGates k hk1 i.1) E₀ (outKet 0) =
        blockBellCircuitVec k hk1 d (fun _ => ABNBellLabel.bI)
  | 0, E₀, hI => by
      unfold abnNoisyCircuitApply blockBellCircuitVec
      have h0 : E₀ 0 = fun _ => SinglePauli.I := funext (hI 0)
      rw [h0, pauliStringOp_I, Matrix.one_mulVec, zeroOutKet_eq_outKet]
  | d + 1, E₀, hI => by
      unfold abnNoisyCircuitApply blockBellCircuitVec
      dsimp only
      simp only [Fin.val_castSucc, Fin.val_last]
      have ih := abnNoisyCircuitApply_all_I_eq_blockBellCircuitVec hk1 d
        (fun i => E₀ i.castSucc) (fun i u => hI i.castSucc u)
      have hlast : E₀ (Fin.last (d + 1)) = fun _ => SinglePauli.I :=
        funext (hI (Fin.last (d + 1)))
      rw [ih, hlast, pauliStringOp_I, Matrix.one_mulVec, bellPauliStringOp_bI, Matrix.one_mulVec]
      rfl

theorem abnMajGHZMinusEffect_mulVec_advSubspace_eq_zero
    {D k : ℕ} (hk1 : 1 ≤ k) (hkD1 : k + 1 ≤ D)
    {ε : ℝ} (hε : ε * ((2 ^ k : ℕ) : ℝ) < 1 / 2) :
    let hkD : k ≤ D := by omega
    ∀ v ∈ ABN24AdvSubspace (abnTreeLayers D k hk1 hkD) (2 ^ D) ε,
      abnMajGHZMinusEffect hkD *ᵥ v = 0 := by
  dsimp only
  set hkD : k ≤ D := by omega
  let kerSub : Submodule ℂ (ABNOut (2 ^ D) → ℂ) :=
    LinearMap.ker (Matrix.mulVecLin (abnMajGHZMinusEffect hkD))
  suffices hspan : ABN24AdvSubspace (abnTreeLayers D k hk1 hkD) (2 ^ D) ε ≤ kerSub by
    intro v hv
    exact hspan hv
  unfold ABN24AdvSubspace
  refine Submodule.span_le.mpr ?_
  rintro v ⟨S, E, ξ, hbudget, hsupp, hinit, rfl⟩
  change abnMajGHZMinusEffect hkD *ᵥ
    abnNoisyCircuitApply D (abnTreeLayers D k hk1 hkD) E ξ = 0
  have hlin_ξ : abnNoisyCircuitApply D (abnTreeLayers D k hk1 hkD) E ξ =
      (ξ 0) • abnNoisyCircuitApply D (abnTreeLayers D k hk1 hkD) E (outKet 0) := by
    have hsmul : ∀ (d : ℕ) (L : Fin d → List (ABNTwoQubitGate (2 ^ D)))
        (Ed : Fin (d + 1) → (Fin (2 ^ D) → SinglePauli)) (c : ℂ) (w : ABNOut (2 ^ D) → ℂ),
        abnNoisyCircuitApply d L Ed (c • w) = c • abnNoisyCircuitApply d L Ed w := by
      intro d
      induction d with
      | zero =>
          intro L Ed c w
          unfold abnNoisyCircuitApply
          rw [Matrix.mulVec_smul]
      | succ d ih =>
          intro L Ed c w
          unfold abnNoisyCircuitApply
          dsimp only
          rw [ih, Matrix.mulVec_smul, Matrix.mulVec_smul]
    conv_lhs => rw [abnInitValid_eq_smul_outKet_zero hinit]
    exact hsmul D _ E (ξ 0) (outKet 0)
  rw [hlin_ξ, Matrix.mulVec_smul]
  suffices h0 : abnMajGHZMinusEffect hkD *ᵥ
      abnNoisyCircuitApply D (abnTreeLayers D k hk1 hkD) E (outKet 0) = 0 by
    rw [h0, smul_zero]
  have hfactor : abnNoisyCircuitApply D (abnTreeLayers D k hk1 hkD) E (outKet 0) =
      fun y => ∏ r : Fin (2 ^ (D - k)),
        abnNoisyCircuitApply D (fun i => blockLayerGates k hk1 i.1)
          (fun i u => E i (mkWire hkD r u)) (outKet 0) (blockSlice hkD y r) :=
    abnNoisyCircuitApply_abnTreeLayers_outKet_zero hk1 hkD D id E
  rw [hfactor]
  let φ : Fin (2 ^ (D - k)) → (TreeBits k → ℂ) := fun r =>
    abnNoisyCircuitApply D (fun i => blockLayerGates k hk1 i.1)
      (fun i u => E i (mkWire hkD r u)) (outKet 0)
  let Touched : Finset (Fin (2 ^ (D - k))) :=
    Finset.univ.biUnion fun i : Fin (D + 1) => (S i).image (wireBlock hkD)
  have hcard_touched : 2 * Touched.card < 2 ^ (D - k) := by
    have hnat_le : Touched.card ≤ ∑ i : Fin (D + 1), (S i).card := by
      calc Touched.card
          ≤ ∑ i : Fin (D + 1), ((S i).image (wireBlock hkD)).card := Finset.card_biUnion_le
        _ ≤ ∑ i : Fin (D + 1), (S i).card :=
            Finset.sum_le_sum fun i _ => Finset.card_image_le
    have hreal_le : (Touched.card : ℝ) ≤ ∑ i : Fin (D + 1), ((S i).card : ℝ) := by
      exact_mod_cast hnat_le
    have hR_pos : (0 : ℝ) < ((2 ^ (D - k) : ℕ) : ℝ) := by positivity
    have hpow_split : ((2 ^ D : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((2 ^ (D - k) : ℕ) : ℝ) := by
      norm_cast
      rw [← Nat.pow_add, Nat.add_sub_of_le hkD]
    have hlt_real : (Touched.card : ℝ) < (1 / 2 : ℝ) * ((2 ^ (D - k) : ℕ) : ℝ) := by
      calc (Touched.card : ℝ)
          ≤ ∑ i : Fin (D + 1), ((S i).card : ℝ) := hreal_le
        _ ≤ ε * ((2 ^ D : ℕ) : ℝ) := hbudget
        _ = (ε * ((2 ^ k : ℕ) : ℝ)) * ((2 ^ (D - k) : ℕ) : ℝ) := by rw [hpow_split]; ring
        _ < (1 / 2 : ℝ) * ((2 ^ (D - k) : ℕ) : ℝ) :=
            mul_lt_mul_of_pos_right hε hR_pos
    have hlt2 : (2 * (Touched.card : ℝ)) < ((2 ^ (D - k) : ℕ) : ℝ) := by linarith
    exact_mod_cast hlt2
  unfold abnMajGHZMinusEffect
  funext x
  have hsum_mv : ∀ (F : Finset (Fin (2 ^ (D - k)) → Fin 2)),
      ((∑ s ∈ F, abnBlockOutcomeProj hkD s) *ᵥ (fun y => ∏ r, φ r (blockSlice hkD y r))) x =
        ∑ s ∈ F, (abnBlockOutcomeProj hkD s *ᵥ (fun y => ∏ r, φ r (blockSlice hkD y r))) x := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp
    | @insert s fs hs ih =>
        rw [Finset.sum_insert hs, Matrix.add_mulVec, Pi.add_apply, ih, Finset.sum_insert hs]
  rw [hsum_mv]
  refine Finset.sum_eq_zero fun s hs => ?_
  rw [abnBlockOutcomeProj_mulVec_prod]
  have hs_maj : 2 ^ (D - k) < 2 * (Finset.univ.filter fun r => s r = 1).card :=
    (Finset.mem_filter.mp hs).2
  have hcard_lt : Touched.card < (Finset.univ.filter fun r => s r = 1).card := by omega
  have hex_untouched : ∃ r₀ ∈ Finset.univ.filter (fun r => s r = 1), r₀ ∉ Touched := by
    by_contra hnone
    have hsub : Finset.univ.filter (fun r => s r = 1) ⊆ Touched := by
      intro r hr
      by_contra hnot
      exact hnone ⟨r, hr, hnot⟩
    exact absurd (Finset.card_le_card hsub) (not_le_of_gt hcard_lt)
  rcases hex_untouched with ⟨r₀, hr₀_one, hr₀_unt⟩
  have hs_r0 : s r₀ = 1 := (Finset.mem_filter.mp hr₀_one).2
  have hall_I : ∀ (i : Fin (D + 1)) (u : Fin (2 ^ k)),
      E i (mkWire hkD r₀ u) = SinglePauli.I := by
    intro i u
    by_contra hneI
    have hmem_supp : mkWire hkD r₀ u ∈ pauliSupport (E i) := by
      simp [pauliSupport, hneI]
    have hmem_S : mkWire hkD r₀ u ∈ S i := hsupp i hmem_supp
    apply hr₀_unt
    simp only [Touched, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image]
    exact ⟨i, mkWire hkD r₀ u, hmem_S, wireBlock_mkWire hkD r₀ u⟩
  have hφ_r0 : φ r₀ = ghzPlusVec k := by
    dsimp [φ]
    rw [abnNoisyCircuitApply_all_I_eq_blockBellCircuitVec hk1 D _ hall_I,
        blockBellCircuitVec_bI hk1 hkD1]
    rfl
  refine Finset.prod_eq_zero (Finset.mem_univ r₀) ?_
  rw [hs_r0, hφ_r0]
  unfold ghzOutcomeProj
  rw [ite_true_of rfl, ghzMinusProj_mulVec_ghzPlusVec, Pi.zero_apply]

theorem hsInner_abnMajGHZMinusEffect_noisyMixed_eq_zero
    {D k : ℕ} (hk1 : 1 ≤ k) (hkD1 : k + 1 ≤ D)
    {ε : ℝ} (hε : ε * ((2 ^ k : ℕ) : ℝ) < 1 / 2)
    (ρ : DensityMatrix (ABNOut (2 ^ D)))
    (hρ : IsABN24NoisyMixed (abnTreeLayers D k hk1 (by omega)) (2 ^ D) ε ρ) :
    hsInner (abnMajGHZMinusEffect (D := D) (k := k) (by omega)) ρ.mat = 0 := by
  set hkD : k ≤ D := by omega
  rcases hρ with ⟨m, w, ψ, hψ, _, _, hmem, hmat⟩
  rw [hmat]
  have hsum_lin : ∀ (F : Finset (Fin m)),
      hsInner (abnMajGHZMinusEffect hkD)
        (∑ r ∈ F, (w r : ℂ) • (DensityMatrix.pureVec (hψ r)).mat) =
      ∑ r ∈ F, (w r : ℂ) * hsInner (abnMajGHZMinusEffect hkD) (DensityMatrix.pureVec (hψ r)).mat := by
    intro F
    induction F using Finset.induction_on with
    | empty => simp [hsInner]
    | @insert r fs hr ih =>
        rw [Finset.sum_insert hr, Finset.sum_insert hr, ← ih]
        unfold hsInner
        rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [hsum_lin]
  refine Finset.sum_eq_zero fun r _ => ?_
  rw [hsInner_pureVec_of_conjTranspose_eq (conjTranspose_abnMajGHZMinusEffect hkD) (hψ r),
      abnMajGHZMinusEffect_mulVec_advSubspace_eq_zero hk1 hkD1 hε (ψ r) (hmem r),
      dotProduct_zero, mul_zero]

/-! ## 4. Single-Block `|GHZ_-⟩` Overlap, `R`-Block Majority Tail, and Trace-Distance Lower Bound -/

/-- Single-block `|GHZ_-⟩` detection probability on `blockFlipState D k B hk1 δ`. -/
def blockGHZMinusProb (D k B : ℕ) (hk1 : 1 ≤ k) (δ : ℝ) : ℝ :=
  ∑ br : ABNBulk (2 ^ k) D,
    ‖star (ghzMinusVec k) ⬝ᵥ fun yr => blockFlipState D k B hk1 δ (br, yr)‖ ^ 2

theorem blockGHZMinusProb_bounds (D k B : ℕ) (hk1 : 1 ≤ k) (δ : ℝ) :
    0 ≤ blockGHZMinusProb D k B hk1 δ ∧ blockGHZMinusProb D k B hk1 δ ≤ 1 := by
  refine ⟨Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  have hpt : ∀ br : ABNBulk (2 ^ k) D,
      ‖star (ghzMinusVec k) ⬝ᵥ fun yr => blockFlipState D k B hk1 δ (br, yr)‖ ^ 2 ≤
        ∑ yr : TreeBits k, ‖blockFlipState D k B hk1 δ (br, yr)‖ ^ 2 := by
    intro br
    let v : TreeBits k → ℂ := fun yr => blockFlipState D k B hk1 δ (br, yr)
    let Q0 : Matrix (TreeBits k) (TreeBits k) ℂ := 1 - ghzMinusProj k
    have hQ0H : Q0ᴴ = Q0 := by
      dsimp [Q0]; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, conjTranspose_ghzMinusProj]
    have hQ0P : Q0 * Q0 = Q0 := by
      dsimp [Q0]
      rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, ghzMinusProj_mul_self]
      abel
    have hnn : 0 ≤ expVal (Q0ᴴ * Q0) v := expVal_conjTranspose_mul_self_nonneg Q0 v
    rw [hQ0H, hQ0P] at hnn
    unfold expVal at hnn
    dsimp [Q0] at hnn
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, Complex.sub_re,
        ghzMinusProj_mulVec, dotProduct_smul, smul_eq_mul] at hnn
    have hv_norm : (star v ⬝ᵥ v).re = ∑ yr : TreeBits k, ‖v yr‖ ^ 2 := by
      simp only [dotProduct, Complex.re_sum, Pi.star_apply]
      refine Finset.sum_congr rfl fun yr _ => ?_
      rw [complex_star_mul_eq_norm_sq, Complex.ofReal_re]
    have hproj_norm : ((star (ghzMinusVec k) ⬝ᵥ v) * (star v ⬝ᵥ ghzMinusVec k)).re =
        ‖star (ghzMinusVec k) ⬝ᵥ v‖ ^ 2 := by
      have hconj : star v ⬝ᵥ ghzMinusVec k = star (star (ghzMinusVec k) ⬝ᵥ v) := by
        simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, mul_comm]
      rw [hconj, complex_mul_star_eq_norm_sq, Complex.ofReal_re]
    linarith
  refine (Finset.sum_le_sum fun br _ => hpt br).trans ?_
  have hu : ∑ x : ABNSystem (2 ^ k) D, ‖blockFlipState D k B hk1 δ x‖ ^ 2 = 1 :=
    isUnitVec_blockFlipState D k B hk1 δ
  rw [Fintype.sum_prod_type] at hu
  exact hu.le

theorem blockOutcome_quadForm_eq (D k B : ℕ) (hk1 : 1 ≤ k) (δ : ℝ) (b : Fin 2) :
    (∑ br : ABNBulk (2 ^ k) D,
      star (fun yr => blockFlipState D k B hk1 δ (br, yr)) ⬝ᵥ
        (ghzOutcomeProj k b *ᵥ fun yr => blockFlipState D k B hk1 δ (br, yr))) =
      ((if b = 1 then blockGHZMinusProb D k B hk1 δ
        else 1 - blockGHZMinusProb D k B hk1 δ : ℝ) : ℂ) := by
  have h1_eval : (∑ br : ABNBulk (2 ^ k) D,
      star (fun yr => blockFlipState D k B hk1 δ (br, yr)) ⬝ᵥ
        (ghzMinusProj k *ᵥ fun yr => blockFlipState D k B hk1 δ (br, yr))) =
      ((blockGHZMinusProb D k B hk1 δ : ℝ) : ℂ) := by
    unfold blockGHZMinusProb
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun br _ => ?_
    let v : TreeBits k → ℂ := fun yr => blockFlipState D k B hk1 δ (br, yr)
    change star v ⬝ᵥ (ghzMinusProj k *ᵥ v) = ((‖star (ghzMinusVec k) ⬝ᵥ v‖ ^ 2 : ℝ) : ℂ)
    rw [ghzMinusProj_mulVec, dotProduct_smul, smul_eq_mul]
    have hconj : star v ⬝ᵥ ghzMinusVec k = star (star (ghzMinusVec k) ⬝ᵥ v) := by
      simp only [dotProduct, star_sum, star_mul, Pi.star_apply, star_star, mul_comm]
    rw [hconj, complex_mul_star_eq_norm_sq]
  unfold ghzOutcomeProj
  by_cases hb : b = 1
  · rw [ite_true_of hb, ite_true_of hb, h1_eval]
  · rw [ite_false_of hb, ite_false_of hb]
    have htot : (∑ br : ABNBulk (2 ^ k) D,
        star (fun yr => blockFlipState D k B hk1 δ (br, yr)) ⬝ᵥ
          (fun yr => blockFlipState D k B hk1 δ (br, yr))) = 1 := by
      have hpt : ∀ br : ABNBulk (2 ^ k) D,
          star (fun yr => blockFlipState D k B hk1 δ (br, yr)) ⬝ᵥ
            (fun yr => blockFlipState D k B hk1 δ (br, yr)) =
          ∑ yr : TreeBits k, ((‖blockFlipState D k B hk1 δ (br, yr)‖ ^ 2 : ℝ) : ℂ) := by
        intro br
        simp only [dotProduct, Pi.star_apply]
        exact Finset.sum_congr rfl fun yr _ => complex_star_mul_eq_norm_sq _
      have hu : ∑ x : ABNSystem (2 ^ k) D, ‖blockFlipState D k B hk1 δ x‖ ^ 2 = 1 :=
        isUnitVec_blockFlipState D k B hk1 δ
      rw [Fintype.sum_prod_type] at hu
      simp_rw [hpt, ← Complex.ofReal_sum]
      rw [hu, Complex.ofReal_one]
    have hsub : ∀ br : ABNBulk (2 ^ k) D,
        star (fun yr => blockFlipState D k B hk1 δ (br, yr)) ⬝ᵥ
          ((1 - ghzMinusProj k) *ᵥ fun yr => blockFlipState D k B hk1 δ (br, yr)) =
        star (fun yr => blockFlipState D k B hk1 δ (br, yr)) ⬝ᵥ
          (fun yr => blockFlipState D k B hk1 δ (br, yr)) -
        star (fun yr => blockFlipState D k B hk1 δ (br, yr)) ⬝ᵥ
          (ghzMinusProj k *ᵥ fun yr => blockFlipState D k B hk1 δ (br, yr)) := by
      intro br
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
    simp_rw [hsub]
    rw [Finset.sum_sub_distrib, htot, h1_eval, Complex.ofReal_sub, Complex.ofReal_one]

theorem blockGHZMinusProb_ge_twentyfour_twentyfifths
    {D k B : ℕ} (hk1 : 1 ≤ k) (hkD1 : k + 1 ≤ D)
    (hB : 2 * B + 2 ≤ (k + 1) / 2)
    {δ : ℝ} (hδ_small : 3 * ((D * 2 ^ k : ℝ)) * δ ^ 2 ≤ 1 / 25) :
    (24 / 25 : ℝ) ≤ blockGHZMinusProb D k B hk1 δ := by
  let α : (Fin D × Fin (2 ^ k) → ABNBellLabel) → ℂ := fun P =>
    ((blockBellWeight δ P : ℝ) : ℂ) *
      ∑ yr : TreeBits k,
        star (ghzMinusVec k yr) *
          (((treeCutSign B yr : ℝ) : ℂ) * blockBellCircuitVec k hk1 D P yr)
  have hf_exp : ∀ br : ABNBulk (2 ^ k) D,
      (star (ghzMinusVec k) ⬝ᵥ fun yr => blockFlipState D k B hk1 δ (br, yr)) =
        ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel, α P * blockBulkBellVec P br := by
    intro br
    simp only [dotProduct, Pi.star_apply, blockFlipState, blockGroundState]
    trans (∑ yr : TreeBits k,
        ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
          (star (ghzMinusVec k yr) *
            (((treeCutSign B yr : ℝ) : ℂ) *
              (((blockBellWeight δ P : ℝ) : ℂ) * blockBellCircuitVec k hk1 D P yr))) *
          blockBulkBellVec P br)
    · refine Finset.sum_congr rfl fun yr _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun P _ => by ring
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    dsimp [α]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun yr _ => by ring
  have hparseval : blockGHZMinusProb D k B hk1 δ =
      ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel, ‖α P‖ ^ 2 := by
    unfold blockGHZMinusProb
    have hnsq : ∀ z : ℂ, ‖z‖ ^ 2 = (star z * z).re := fun z => by
      rw [complex_star_mul_eq_norm_sq, Complex.ofReal_re]
    have hre : (∑ br : ABNBulk (2 ^ k) D,
        ‖star (ghzMinusVec k) ⬝ᵥ fun yr => blockFlipState D k B hk1 δ (br, yr)‖ ^ 2) =
        (∑ br : ABNBulk (2 ^ k) D,
          star (∑ P, α P * blockBulkBellVec P br) *
            (∑ Q, α Q * blockBulkBellVec Q br)).re := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun br _ => ?_
      rw [hf_exp br, hnsq]
    rw [hre]
    have hswap :
        (∑ br : ABNBulk (2 ^ k) D,
          star (∑ P, α P * blockBulkBellVec P br) *
            (∑ Q, α Q * blockBulkBellVec Q br)) =
        ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
          ∑ Q : Fin D × Fin (2 ^ k) → ABNBellLabel,
            (star (α P) * α Q) *
              ∑ br : ABNBulk (2 ^ k) D, star (blockBulkBellVec P br) * blockBulkBellVec Q br := by
      trans (∑ br : ABNBulk (2 ^ k) D,
          ∑ P, ∑ Q, (star (α P) * α Q) *
            (star (blockBulkBellVec P br) * blockBulkBellVec Q br))
      · refine Finset.sum_congr rfl fun br _ => ?_
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun Q _ => by rw [star_mul]; ring
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun Q _ => (Finset.mul_sum _ _ _).symm
    rw [hswap]
    have hdiag :
        (∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel,
          ∑ Q : Fin D × Fin (2 ^ k) → ABNBellLabel,
            (star (α P) * α Q) *
              ∑ br : ABNBulk (2 ^ k) D, star (blockBulkBellVec P br) * blockBulkBellVec Q br) =
        ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel, star (α P) * α P := by
      refine Finset.sum_congr rfl fun P _ => ?_
      rw [Finset.sum_eq_single P]
      · rw [sum_star_blockBulkBellVec_mul, ite_true_of rfl, mul_one]
      · intro Q _ hQP
        rw [sum_star_blockBulkBellVec_mul, ite_false_of (Ne.symm hQP), mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hdiag, Complex.re_sum]
    exact Finset.sum_congr rfl fun P _ => (hnsq (α P)).symm
  rw [hparseval]
  let P0 : Fin D × Fin (2 ^ k) → ABNBellLabel := fun _ => .bI
  have hsingle : ‖α P0‖ ^ 2 ≤ ∑ P : Fin D × Fin (2 ^ k) → ABNBellLabel, ‖α P‖ ^ 2 :=
    Finset.single_le_sum (fun P _ => sq_nonneg ‖α P‖) (Finset.mem_univ P0)
  refine le_trans ?_ hsingle
  have hflip_P0 : (fun yr : TreeBits k =>
      ((treeCutSign B yr : ℝ) : ℂ) * blockBellCircuitVec k hk1 D P0 yr) =
      ((treeCutSign B (0 : TreeBits k) : ℝ) : ℂ) • ghzMinusVec k := by
    have hP0 := blockBellCircuitVec_bI (D := D) hk1 hkD1
    have hcompl0 : treeCutSign B (onesBits k) = - treeCutSign B (0 : TreeBits k) := by
      simpa [zero_add] using treeCutSign_compl hk1 hB (0 : TreeBits k)
    funext yr
    change ((treeCutSign B yr : ℝ) : ℂ) * blockBellCircuitVec k hk1 D (fun _ => .bI) yr = _
    rw [hP0]
    unfold ghzMinusVec outKet
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    by_cases hy0 : yr = 0
    · subst hy0
      have hne : (0 : TreeBits k) ≠ onesBits k := (onesBits_ne_zero k).symm
      rw [ite_true_of rfl, ite_false_of hne]
      ring
    · by_cases hy1 : yr = onesBits k
      · subst hy1
        rw [ite_false_of hy0, ite_true_of rfl, hcompl0, Complex.ofReal_neg]
        ring
      · rw [ite_false_of hy0, ite_false_of hy1]
        ring
  have hα_P0 : ‖α P0‖ ^ 2 = (blockBellWeight δ P0) ^ 2 := by
    dsimp only [α]
    have hsum_eq : (∑ yr : TreeBits k,
        star (ghzMinusVec k yr) *
          (((treeCutSign B yr : ℝ) : ℂ) * blockBellCircuitVec k hk1 D P0 yr)) =
        ((treeCutSign B (0 : TreeBits k) : ℝ) : ℂ) := by
      have hpt : ∀ yr : TreeBits k,
          star (ghzMinusVec k yr) *
            (((treeCutSign B yr : ℝ) : ℂ) * blockBellCircuitVec k hk1 D P0 yr) =
          ((treeCutSign B (0 : TreeBits k) : ℝ) : ℂ) * ((‖ghzMinusVec k yr‖ ^ 2 : ℝ) : ℂ) := by
        intro yr
        have hv := congrFun hflip_P0 yr
        dsimp at hv
        rw [hv]
        have hmul : star (ghzMinusVec k yr) *
            (((treeCutSign B (0 : TreeBits k) : ℝ) : ℂ) * ghzMinusVec k yr) =
            ((treeCutSign B (0 : TreeBits k) : ℝ) : ℂ) *
              (star (ghzMinusVec k yr) * ghzMinusVec k yr) := by
          ring
        rw [hmul, complex_star_mul_eq_norm_sq]
      have hu : ∑ yr : TreeBits k, ‖ghzMinusVec k yr‖ ^ 2 = 1 := isUnitVec_ghzMinusVec k
      simp_rw [hpt, ← Finset.mul_sum, ← Complex.ofReal_sum, hu, Complex.ofReal_one, mul_one]
    rw [hsum_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Complex.norm_real, Real.norm_eq_abs, sq_abs, treeCutSign_sq, mul_one]
  rw [hα_P0]
  unfold blockBellWeight
  have hcard0 : (Finset.univ.filter fun loc : Fin D × Fin (2 ^ k) => P0 loc ≠ .bI).card = 0 := by
    simp [P0]
  rw [hcard0, pow_zero, mul_one]
  set N : ℕ := D * 2 ^ k
  set u : ℝ := 3 * δ ^ 2
  have hu_nn : 0 ≤ u := by dsimp [u]; positivity
  have hden_pos : 0 < 1 + u := by linarith
  have hsq_inv : (((Real.sqrt (1 + u))⁻¹) ^ N) ^ 2 = ((1 + u)⁻¹) ^ N := by
    rw [← pow_mul, mul_comm N 2, pow_mul, inv_pow, Real.sq_sqrt hden_pos.le]
  rw [hsq_inv]
  have hN_pos : 1 ≤ N := Nat.mul_pos (by omega) (by positivity)
  have hNu : (N : ℝ) * u ≤ 1 / 25 := by
    have hcast : (N : ℝ) = ((D * 2 ^ k : ℝ)) := by dsimp [N]; push_cast; rfl
    rw [hcast]; linarith
  have hu_le25 : u ≤ 1 / 25 := by
    have h1N : (1 : ℝ) * u ≤ (N : ℝ) * u :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hN_pos) hu_nn
    linarith
  have hstep_inv : 1 - u ≤ (1 + u)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ hden_pos]
    nlinarith [sq_nonneg u]
  have hbern : ∀ m : ℕ, 1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, Nat.cast_add, Nat.cast_one]
        have ih' : (1 - (m : ℝ) * u) * (1 - u) ≤ (1 - u) ^ m * (1 - u) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        have hmul_nn : 0 ≤ (m : ℝ) * u ^ 2 := mul_nonneg hm_nn (sq_nonneg u)
        nlinarith
  calc (24 / 25 : ℝ)
      ≤ 1 - (N : ℝ) * u := by linarith
    _ ≤ (1 - u) ^ N := hbern N
    _ ≤ ((1 + u)⁻¹) ^ N := pow_le_pow_left₀ (by linarith) hstep_inv N

theorem hsInner_abnBlockOutcomeProj_abnOutputState
    {D k B : ℕ} (hk1 : 1 ≤ k) (hkD : k ≤ D) (δ : ℝ)
    (hΨ : IsUnitVec (abnFlipState D k B hk1 hkD δ))
    (s : Fin (2 ^ (D - k)) → Fin 2) :
    hsInner (abnBlockOutcomeProj hkD s) (abnOutputState hΨ).mat =
      ((∏ r : Fin (2 ^ (D - k)),
        if s r = 1 then blockGHZMinusProb D k B hk1 δ
        else 1 - blockGHZMinusProb D k B hk1 δ : ℝ) : ℂ) := by
  rw [hsInner_abnOutputState_of_conjTranspose_eq (conjTranspose_abnBlockOutcomeProj hkD s) hΨ]
  have hb_eval : ∀ b : ABNBulk (2 ^ D) D,
      star (fun y => abnFlipState D k B hk1 hkD δ (b, y)) ⬝ᵥ
        (abnBlockOutcomeProj hkD s *ᵥ fun y => abnFlipState D k B hk1 hkD δ (b, y)) =
      ∏ r : Fin (2 ^ (D - k)),
        star (fun yr => blockFlipState D k B hk1 δ (blockBulkSlice hkD b r, yr)) ⬝ᵥ
          (ghzOutcomeProj k (s r) *ᵥ
            fun yr => blockFlipState D k B hk1 δ (blockBulkSlice hkD b r, yr)) := by
    intro b
    let φ : Fin (2 ^ (D - k)) → (TreeBits k → ℂ) :=
      fun r yr => blockFlipState D k B hk1 δ (blockBulkSlice hkD b r, yr)
    have hstate : (fun y => abnFlipState D k B hk1 hkD δ (b, y)) =
        fun y => ∏ r : Fin (2 ^ (D - k)), φ r (blockSlice hkD y r) := by
      funext y
      exact abnFlipState_eq_prod_blockFlipState D k B hk1 hkD δ b y
    rw [hstate]
    have hmv : abnBlockOutcomeProj hkD s *ᵥ (fun y => ∏ r, φ r (blockSlice hkD y r)) =
        fun x => ∏ r, (ghzOutcomeProj k (s r) *ᵥ φ r) (blockSlice hkD x r) := by
      funext x
      exact abnBlockOutcomeProj_mulVec_prod hkD s φ x
    rw [hmv]
    simp only [dotProduct, Pi.star_apply]
    rw [← Equiv.sum_comp (outBlockEquiv hkD).symm]
    have hpt : ∀ fy : Fin (2 ^ (D - k)) → TreeBits k,
        star (∏ r, φ r (blockSlice hkD ((outBlockEquiv hkD).symm fy) r)) *
          (∏ r, (ghzOutcomeProj k (s r) *ᵥ φ r)
            (blockSlice hkD ((outBlockEquiv hkD).symm fy) r)) =
        ∏ r : Fin (2 ^ (D - k)),
          (star (φ r (fy r)) * (ghzOutcomeProj k (s r) *ᵥ φ r) (fy r)) := by
      intro fy
      rw [star_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun r _ => ?_
      have hy : blockSlice hkD ((outBlockEquiv hkD).symm fy) r = fy r :=
        congrFun ((outBlockEquiv hkD).apply_symm_apply fy) r
      rw [hy]
    rw [Finset.sum_congr rfl fun fy _ => hpt fy,
      ← Fintype.prod_sum (fun r yr =>
        star (φ r yr) * (ghzOutcomeProj k (s r) *ᵥ φ r) yr)]
  simp_rw [hb_eval]
  rw [← Equiv.sum_comp (bulkBlockEquiv hkD).symm]
  have hfb : ∀ fb : Fin (2 ^ (D - k)) → ABNBulk (2 ^ k) D,
      (∏ r : Fin (2 ^ (D - k)),
        star (fun yr => blockFlipState D k B hk1 δ
          (blockBulkSlice hkD ((bulkBlockEquiv hkD).symm fb) r, yr)) ⬝ᵥ
          (ghzOutcomeProj k (s r) *ᵥ fun yr => blockFlipState D k B hk1 δ
            (blockBulkSlice hkD ((bulkBlockEquiv hkD).symm fb) r, yr))) =
      ∏ r : Fin (2 ^ (D - k)),
        star (fun yr => blockFlipState D k B hk1 δ (fb r, yr)) ⬝ᵥ
          (ghzOutcomeProj k (s r) *ᵥ fun yr => blockFlipState D k B hk1 δ (fb r, yr)) := by
    intro fb
    refine Finset.prod_congr rfl fun r _ => ?_
    have hb : blockBulkSlice hkD ((bulkBlockEquiv hkD).symm fb) r = fb r :=
      congrFun ((bulkBlockEquiv hkD).apply_symm_apply fb) r
    rw [hb]
  simp_rw [hfb]
  rw [← Fintype.prod_sum (fun r br =>
      star (fun yr => blockFlipState D k B hk1 δ (br, yr)) ⬝ᵥ
        (ghzOutcomeProj k (s r) *ᵥ fun yr => blockFlipState D k B hk1 δ (br, yr))),
    Complex.ofReal_prod]
  refine Finset.prod_congr rfl fun r _ => ?_
  exact blockOutcome_quadForm_eq D k B hk1 δ (s r)

/-- Elementary `R`-trial i.i.d. Bernoulli majority tail via Markov's inequality on the zero count:
for `1 ≤ R` and `0 ≤ p ≤ 1`, `P(2 * #{r : s r = 1} > R) ≥ 1 - 2 * (1 - p)`. -/
theorem iid_majority_prob_ge {R : ℕ} (hR : 1 ≤ R) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    1 - 2 * (1 - p) ≤
      ∑ s ∈ Finset.univ.filter (fun s : Fin R → Fin 2 =>
        R < 2 * (Finset.univ.filter fun r : Fin R => s r = 1).card),
        ∏ r : Fin R, (if s r = 1 then p else 1 - p) := by
  let W : (Fin R → Fin 2) → ℝ := fun s => ∏ r : Fin R, if s r = 1 then p else 1 - p
  have hW_nn : ∀ s : Fin R → Fin 2, 0 ≤ W s := by
    intro s
    exact Finset.prod_nonneg fun r _ => by split_ifs <;> linarith
  have hsum_one : (∑ s : Fin R → Fin 2, W s) = 1 := by
    dsimp [W]
    rw [← Fintype.prod_sum (fun (_ : Fin R) (b : Fin 2) => if b = 1 then p else 1 - p)]
    refine Finset.prod_eq_one fun r _ => ?_
    rw [Fin.sum_univ_two]
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    rw [ite_false_of h01, ite_true_of rfl]
    ring
  have hzero_exp : ∀ r₀ : Fin R,
      (∑ s : Fin R → Fin 2, (if s r₀ = 0 then (1 : ℝ) else 0) * W s) = 1 - p := by
    intro r₀
    have hfactor : ∀ s : Fin R → Fin 2,
        (if s r₀ = 0 then (1 : ℝ) else 0) * W s =
        ∏ r : Fin R,
          if r = r₀ then (if s r = 0 then 1 - p else 0)
          else (if s r = 1 then p else 1 - p) := by
      intro s
      dsimp [W]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), ← mul_assoc]
      conv_rhs => rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
      have hrest : (∏ r ∈ Finset.univ.erase r₀, if s r = 1 then p else 1 - p) =
          ∏ r ∈ Finset.univ.erase r₀,
            if r = r₀ then (if s r = 0 then 1 - p else 0)
            else (if s r = 1 then p else 1 - p) := by
        refine Finset.prod_congr rfl fun r hr => ?_
        have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
        rw [ite_false_of hne]
      rw [hrest, ite_true_of rfl]
      congr 1
      rcases fin2_eq_zero_or_one (s r₀) with h0 | h1
      · have h01 : (0 : Fin 2) ≠ 1 := by decide
        rw [h0, ite_true_of rfl, ite_false_of h01, ite_true_of rfl, one_mul]
      · have h10 : (1 : Fin 2) ≠ 0 := by decide
        rw [h1, ite_false_of h10, ite_true_of rfl, ite_false_of h10, zero_mul]
    simp_rw [hfactor]
    rw [← Fintype.prod_sum (fun (r : Fin R) (b : Fin 2) =>
        if r = r₀ then (if b = 0 then 1 - p else 0) else (if b = 1 then p else 1 - p)),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
    have hhead : (∑ b : Fin 2, if r₀ = r₀ then (if b = 0 then 1 - p else 0)
        else (if b = 1 then p else 1 - p)) = 1 - p := by
      rw [Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [ite_true_of rfl, ite_true_of rfl, ite_true_of rfl, ite_false_of h10, add_zero]
    have htail : (∏ r ∈ Finset.univ.erase r₀,
        ∑ b : Fin 2, if r = r₀ then (if b = 0 then 1 - p else 0)
          else (if b = 1 then p else 1 - p)) = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      have hne : r ≠ r₀ := (Finset.mem_erase.mp hr).1
      rw [Fin.sum_univ_two]
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      rw [ite_false_of hne, ite_false_of hne, ite_false_of h01, ite_true_of rfl]
      ring
    rw [hhead, htail, mul_one]
  let zCount : (Fin R → Fin 2) → ℕ :=
    fun s => (Finset.univ.filter fun r : Fin R => s r = 0).card
  let oCount : (Fin R → Fin 2) → ℕ :=
    fun s => (Finset.univ.filter fun r : Fin R => s r = 1).card
  have hcount_sum : ∀ s : Fin R → Fin 2, zCount s + oCount s = R := by
    intro s
    have hdisj : Disjoint (Finset.univ.filter fun r : Fin R => s r = 0)
        (Finset.univ.filter fun r : Fin R => s r = 1) := by
      rw [Finset.disjoint_left]
      intro r h0 h1
      have e0 := (Finset.mem_filter.mp h0).2
      have e1 := (Finset.mem_filter.mp h1).2
      have : (0 : Fin 2) = 1 := e0.symm.trans e1
      exact absurd this (by decide)
    have hunion : (Finset.univ.filter fun r : Fin R => s r = 0) ∪
        (Finset.univ.filter fun r : Fin R => s r = 1) = Finset.univ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact fin2_eq_zero_or_one (s r)
    dsimp [zCount, oCount]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hexp_zCount : (∑ s : Fin R → Fin 2, (zCount s : ℝ) * W s) = (R : ℝ) * (1 - p) := by
    have hcard_as_sum : ∀ s : Fin R → Fin 2,
        (zCount s : ℝ) = ∑ r₀ : Fin R, if s r₀ = 0 then (1 : ℝ) else 0 := by
      intro s
      dsimp [zCount]
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun r₀ _ => by split_ifs <;> simp
    have hpt : ∀ s : Fin R → Fin 2,
        (zCount s : ℝ) * W s = ∑ r₀ : Fin R, (if s r₀ = 0 then (1 : ℝ) else 0) * W s := by
      intro s
      rw [hcard_as_sum s, Finset.sum_mul]
    simp_rw [hpt]
    rw [Finset.sum_comm]
    simp_rw [hzero_exp]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  let Maj := Finset.univ.filter (fun s : Fin R → Fin 2 => R < 2 * oCount s)
  let Bad := Finset.univ.filter (fun s : Fin R → Fin 2 => ¬ (R < 2 * oCount s))
  have hpart : (∑ s ∈ Maj, W s) + (∑ s ∈ Bad, W s) = 1 := by
    rw [← hsum_one]
    dsimp [Maj, Bad]
    rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hm : R < 2 * oCount s
    · rw [ite_true_of hm, ite_false_of (not_not.mpr hm), add_zero]
    · rw [ite_false_of hm, ite_true_of hm, zero_add]
  have hbad_markov : ((R : ℝ) / 2) * (∑ s ∈ Bad, W s) ≤ (R : ℝ) * (1 - p) := by
    rw [Finset.mul_sum, ← hexp_zCount]
    have h1 : (∑ s ∈ Bad, ((R : ℝ) / 2) * W s) ≤ ∑ s ∈ Bad, (zCount s : ℝ) * W s := by
      refine Finset.sum_le_sum fun s hs => ?_
      have hnot_maj : ¬ (R < 2 * oCount s) := (Finset.mem_filter.mp hs).2
      have hcs := hcount_sum s
      have h2z : R ≤ 2 * zCount s := by omega
      have h2z_real : (R : ℝ) ≤ 2 * (zCount s : ℝ) := by exact_mod_cast h2z
      have hhalf : (R : ℝ) / 2 ≤ (zCount s : ℝ) := by linarith
      exact mul_le_mul_of_nonneg_right hhalf (hW_nn s)
    refine h1.trans ?_
    exact Finset.sum_le_univ_sum_of_nonneg fun s => mul_nonneg (Nat.cast_nonneg _) (hW_nn s)
  have hR_pos : (0 : ℝ) < (R : ℝ) := by exact_mod_cast hR
  have hbad_le : (∑ s ∈ Bad, W s) ≤ 2 * (1 - p) := by
    have hmul : (R : ℝ) * (∑ s ∈ Bad, W s) ≤ (R : ℝ) * (2 * (1 - p)) := by linarith
    exact le_of_mul_le_mul_left hmul hR_pos
  change 1 - 2 * (1 - p) ≤ ∑ s ∈ Maj, W s
  linarith

/-- **Output Trace-Distance Separation (`> 9 / 10`) Against `adv_ε(W)` (`ABN24` Def. 4.2):**
Whenever `1 ≤ k`, `k + 1 ≤ D`, `2 * B + 2 ≤ (k + 1) / 2`, `3 * (D * 2^k) * δ^2 ≤ 1 / 25`,
and `ε * 2^k < 1 / 2`, `abnOutputState hΨ` has trace distance `> 9 / 10` from every
`ε`-noisy mixed state `ρ` in the coherent Pauli-superposition adversarial hull. -/
theorem traceDistance_abnOutputState_gt_nine_tenths
    {D k B : ℕ} (hk1 : 1 ≤ k) (hkD1 : k + 1 ≤ D)
    (hB : 2 * B + 2 ≤ (k + 1) / 2)
    {δ ε : ℝ} (hδ_small : 3 * ((D * 2 ^ k : ℝ)) * δ ^ 2 ≤ 1 / 25)
    (hε_small : ε * ((2 ^ k : ℕ) : ℝ) < 1 / 2)
    (hΨ : IsUnitVec (abnFlipState D k B hk1 (by omega) δ))
    (ρ : DensityMatrix (ABNOut (2 ^ D)))
    (hρ : IsABN24NoisyMixed (abnTreeLayers D k hk1 (by omega)) (2 ^ D) ε ρ) :
    (9 / 10 : ℝ) < traceDistance (abnOutputState hΨ) ρ := by
  set hkD : k ≤ D := by omega
  have hhh := re_hsInner_effect_sub_le_traceDistance (abnOutputState hΨ) ρ
    (isQuantumEffect_abnMajGHZMinusEffect hkD)
  have hsub_inner :
      hsInner (abnMajGHZMinusEffect hkD) ((abnOutputState hΨ).mat - ρ.mat) =
      hsInner (abnMajGHZMinusEffect hkD) (abnOutputState hΨ).mat -
        hsInner (abnMajGHZMinusEffect hkD) ρ.mat := by
    unfold hsInner
    rw [Matrix.mul_sub, Matrix.trace_sub]
  have hzero_ρ : hsInner (abnMajGHZMinusEffect hkD) ρ.mat = 0 :=
    hsInner_abnMajGHZMinusEffect_noisyMixed_eq_zero hk1 hkD1 hε_small ρ hρ
  rw [hsub_inner, hzero_ρ, sub_zero] at hhh
  have hout_eval :
      (hsInner (abnMajGHZMinusEffect hkD) (abnOutputState hΨ).mat).re =
      ∑ s ∈ majOutcomeFinset D k,
        ∏ r : Fin (2 ^ (D - k)),
          (if s r = 1 then blockGHZMinusProb D k B hk1 δ
           else 1 - blockGHZMinusProb D k B hk1 δ) := by
    unfold abnMajGHZMinusEffect
    have hlin : ∀ F : Finset (Fin (2 ^ (D - k)) → Fin 2),
        hsInner (∑ s ∈ F, abnBlockOutcomeProj hkD s) (abnOutputState hΨ).mat =
        ∑ s ∈ F, hsInner (abnBlockOutcomeProj hkD s) (abnOutputState hΨ).mat := by
      intro F
      induction F using Finset.induction_on with
      | empty => simp [hsInner]
      | @insert s fs hs ih =>
          rw [Finset.sum_insert hs, Finset.sum_insert hs, ← ih]
          unfold hsInner
          rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.trace_add]
    rw [hlin, Complex.re_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hsInner_abnBlockOutcomeProj_abnOutputState hk1 hkD δ hΨ s, Complex.ofReal_re]
  rw [hout_eval] at hhh
  have hp_bounds := blockGHZMinusProb_bounds D k B hk1 δ
  have hp_ge := blockGHZMinusProb_ge_twentyfour_twentyfifths hk1 hkD1 hB hδ_small
  have hR_pos : 1 ≤ 2 ^ (D - k) := Nat.one_le_two_pow
  have hmaj_ge := iid_majority_prob_ge hR_pos hp_bounds.1 hp_bounds.2
  unfold majOutcomeFinset at hhh
  linarith

end

end TruthMines.Results.ABN24SuperpolynomialBarrier