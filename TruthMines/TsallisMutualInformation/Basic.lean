module

public import TruthMines.Core.BooleanAnalysis.Basic
public import TruthMines.Core.BooleanAnalysis.HalfStability
public import TruthMines.Core.BooleanAnalysis.MonotoneCompression
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Order-1/2 Tsallis Mutual Information and Unbalanced Courtade–Kumar Foundations

Formal problem specification, `{0, 1} ↔ {-1, 1}` dictionary, symmetry/polarization reductions,
and unconditional base/extreme-bias regimes for Conjecture 3.11 of Javanmard, Mirrokni, and
Woodruff (`arXiv:2612.11578`, *q-Stability and Tsallis Entropy Bounds for Boolean Functions*):

For any finite index type `ι`, any correlation `ρ ∈ [-1, 1]`, and any arbitrary-bias Boolean
function `g : (ι → Bool) → ℝ` taking values in `{0, 1}`, let `d(ρ) = (1 - |ρ|) / 2`,
`b(p) = 2(√p + √(1 - p) - 1)`, and `h₂(p) = -p log p - (1 - p) log(1 - p)` (in nats). Then:
* **Order-1/2 Tsallis Mutual Information Conjecture (`OrderHalfTsallisMIConjecture`)**:
  `I_{1/2}^{Tsallis}(g(X); Y) := b(E[g]) - E[b(T_ρ g)] ≤ b(1/2) - b(d(ρ))`,
  with equality for `0 < |ρ| < 1` if and only if `g` is a coordinate dictator or anti-dictator.
* **General Unbalanced Courtade–Kumar Theorem (`UnbalancedCourtadeKumar`)**:
  `I(g(X); Y) := h₂(E[g]) - E[h₂(T_ρ g)] ≤ log 2 - h₂(d(ρ))`,
  with equality for `0 < |ρ| < 1` if and only if `g` is a coordinate dictator or anti-dictator.
-/

@[expose] public section

namespace TruthMines.TsallisMutualInformation

open Finset Real TruthMines.Core.BooleanAnalysis

section Definitions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `{0, 1}`-valued Boolean function on the discrete cube `ι → Bool`. -/
def IsZeroOne (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x, g x = 0 ∨ g x = 1

/-- `[0, 1]`-valued bounded function on the discrete cube `ι → Bool`. -/
def IsUnitBounded (g : (ι → Bool) → ℝ) : Prop :=
  ∀ x, 0 ≤ g x ∧ g x ≤ 1

/-- `{0, 1}`-valued coordinate dictator `1_{x_i = true}` or anti-dictator `1_{x_i = false}`. -/
def IsZeroOneDictator (g : (ι → Bool) → ℝ) : Prop :=
  ∃ i : ι, (∀ x, g x = if x i then 1 else 0) ∨ (∀ x, g x = if x i then 0 else 1)

/-- Affine bijection `g ↦ 2g - 1` sending `{0, 1}`-valued functions to `{-1, 1}`-valued functions. -/
def signedOfZeroOne (g : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  2 * g x - 1

/-- Inverse affine bijection `f ↦ (1 + f) / 2` sending `{-1, 1}` to `{0, 1}`. -/
noncomputable def zeroOneOfSigned (f : (ι → Bool) → ℝ) (x : ι → Bool) : ℝ :=
  (1 + f x) / 2

/-- Binary symmetric channel crossover probability `d(ρ) = (1 - |ρ|) / 2` associated to correlation `ρ`. -/
noncomputable def bscCrossover (ρ : ℝ) : ℝ :=
  (1 - |ρ|) / 2

/-- Binary Shannon entropy `h₂(p) = -p log p - (1 - p) log(1 - p)` in nats (`0 log 0 = 0` via `Real.log 0 = 0`). -/
noncomputable def binEntropy (p : ℝ) : ℝ :=
  -p * Real.log p - (1 - p) * Real.log (1 - p)

/-- Order-1/2 Tsallis mutual information `b(E[g]) - E[b(T_ρ g)]` for `g : (ι → Bool) → ℝ`. -/
noncomputable def tsallisMI (ρ : ℝ) (g : (ι → Bool) → ℝ) : ℝ :=
  tsallisHalf (E g) - E (fun x => tsallisHalf (T ρ g x))

/-- Shannon mutual information `h₂(E[g]) - E[h₂(T_ρ g)]` in nats for `g : (ι → Bool) → ℝ`. -/
noncomputable def shannonMI (ρ : ℝ) (g : (ι → Bool) → ℝ) : ℝ :=
  binEntropy (E g) - E (fun x => binEntropy (T ρ g x))

/-- Signed order-1/2 stability deficit `D(E[f]) - E[D(T_ρ f)]` for `f : (ι → Bool) → ℝ`. -/
noncomputable def DDeficit (ρ : ℝ) (f : (ι → Bool) → ℝ) : ℝ :=
  D (E f) - E (fun x => D (T ρ f x))

end Definitions

/-- Conjecture 3.11 of Javanmard–Mirrokni–Woodruff (`arXiv:2612.11578`):
order-1/2 Tsallis mutual information of any arbitrary-bias Boolean function across a `ρ`-correlated
binary symmetric channel is maximized by dictators, with strict uniqueness for `0 < |ρ| < 1`. -/
def OrderHalfTsallisMIConjecture : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} (_hρ : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (_hg : IsZeroOne g),
    tsallisMI ρ g ≤ tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) ∧
    (0 < |ρ| → |ρ| < 1 →
      tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) →
      IsZeroOneDictator g)

/-- Signed `{-1, 1}` formulation of Conjecture 3.11:
`D(E[f]) - E[D(T_ρ f)] ≤ √2 - D(ρ)` for all Boolean `f`, with dictator uniqueness for `0 < |ρ| < 1`. -/
def SignedOrderHalfTsallisConjecture : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} (_hρ : |ρ| ≤ 1)
    {f : (ι → Bool) → ℝ} (_hf : IsBoolean f),
    DDeficit ρ f ≤ Real.sqrt 2 - D ρ ∧
    (0 < |ρ| → |ρ| < 1 → DDeficit ρ f = Real.sqrt 2 - D ρ → IsDictator f)

/-- The General Unbalanced Courtade–Kumar Inequality with strict dictator uniqueness on `0 < |ρ| < 1`. -/
def UnbalancedCourtadeKumar : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : ℝ} (_hρ : |ρ| ≤ 1)
    {g : (ι → Bool) → ℝ} (_hg : IsZeroOne g),
    shannonMI ρ g ≤ Real.log 2 - binEntropy (bscCrossover ρ) ∧
    (0 < |ρ| → |ρ| < 1 →
      shannonMI ρ g = Real.log 2 - binEntropy (bscCrossover ρ) →
      IsZeroOneDictator g)

section Dictionary

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
theorem isUnitBounded_of_isZeroOne {g : (ι → Bool) → ℝ} (hg : IsZeroOne g) : IsUnitBounded g := by
  intro x
  rcases hg x with h | h <;> rw [h] <;> constructor <;> norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem zeroOneOfSigned_signedOfZeroOne (g : (ι → Bool) → ℝ) :
    zeroOneOfSigned (signedOfZeroOne g) = g := by
  funext x
  unfold zeroOneOfSigned signedOfZeroOne
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem signedOfZeroOne_zeroOneOfSigned (f : (ι → Bool) → ℝ) :
    signedOfZeroOne (zeroOneOfSigned f) = f := by
  funext x
  unfold signedOfZeroOne zeroOneOfSigned
  ring

omit [Fintype ι] [DecidableEq ι] in
theorem isBoolean_signedOfZeroOne_iff {g : (ι → Bool) → ℝ} :
    IsBoolean (signedOfZeroOne g) ↔ IsZeroOne g := by
  constructor
  · intro hf x
    rcases hf x with h | h
    · right; unfold signedOfZeroOne at h; linarith
    · left; unfold signedOfZeroOne at h; linarith
  · intro hg x
    rcases hg x with h | h
    · right; unfold signedOfZeroOne; rw [h]; norm_num
    · left; unfold signedOfZeroOne; rw [h]; norm_num

omit [Fintype ι] [DecidableEq ι] in
theorem isZeroOne_zeroOneOfSigned_iff {f : (ι → Bool) → ℝ} :
    IsZeroOne (zeroOneOfSigned f) ↔ IsBoolean f := by
  rw [← isBoolean_signedOfZeroOne_iff, signedOfZeroOne_zeroOneOfSigned]

omit [Fintype ι] [DecidableEq ι] in
theorem isBounded_signedOfZeroOne_iff {g : (ι → Bool) → ℝ} :
    IsBounded (signedOfZeroOne g) ↔ IsUnitBounded g := by
  constructor
  · intro hf x
    have ⟨hl, hr⟩ := abs_le.mp (hf x)
    unfold signedOfZeroOne at hl hr
    exact ⟨by linarith, by linarith⟩
  · intro hg x
    have ⟨hl, hr⟩ := hg x
    unfold signedOfZeroOne
    exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [Fintype ι] [DecidableEq ι] in
theorem isDictator_signedOfZeroOne_iff {g : (ι → Bool) → ℝ} :
    IsDictator (signedOfZeroOne g) ↔ IsZeroOneDictator g := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · refine ⟨i, Or.inl fun x => ?_⟩
      have h := hi x
      unfold signedOfZeroOne at h
      cases hxi : x i <;> simp [sgn, hxi] at h ⊢ <;> linarith
    · refine ⟨i, Or.inr fun x => ?_⟩
      have h := hi x
      unfold signedOfZeroOne at h
      cases hxi : x i <;> simp [sgn, hxi] at h ⊢ <;> linarith
  · rintro ⟨i, hi | hi⟩
    · refine ⟨i, Or.inl fun x => ?_⟩
      unfold signedOfZeroOne
      rw [hi x]
      cases x i <;> norm_num [sgn]
    · refine ⟨i, Or.inr fun x => ?_⟩
      unfold signedOfZeroOne
      rw [hi x]
      cases x i <;> norm_num [sgn]

omit [Fintype ι] [DecidableEq ι] in
theorem isZeroOneDictator_zeroOneOfSigned_iff {f : (ι → Bool) → ℝ} :
    IsZeroOneDictator (zeroOneOfSigned f) ↔ IsDictator f := by
  rw [← isDictator_signedOfZeroOne_iff, signedOfZeroOne_zeroOneOfSigned]

theorem E_signedOfZeroOne (g : (ι → Bool) → ℝ) :
    E (signedOfZeroOne g) = 2 * E g - 1 := by
  unfold signedOfZeroOne
  rw [E_sub, E_smul, E_const]

theorem T_signedOfZeroOne (ρ : ℝ) (g : (ι → Bool) → ℝ) (x : ι → Bool) :
    T ρ (signedOfZeroOne g) x = 2 * T ρ g x - 1 := by
  unfold signedOfZeroOne
  rw [T_sub, T_smul, T_const]

theorem abs_E_le_one_of_isBounded {f : (ι → Bool) → ℝ} (hf : IsBounded f) : |E f| ≤ 1 := by
  rw [abs_le]
  constructor
  · calc (-1 : ℝ) = E (fun _ => -1) := (E_const (-1)).symm
      _ ≤ E f := E_mono fun x => (abs_le.mp (hf x)).1
  · calc E f ≤ E (fun _ => 1) := E_mono fun x => (abs_le.mp (hf x)).2
      _ = 1 := E_const 1

theorem E_mem_Icc_of_isUnitBounded {g : (ι → Bool) → ℝ} (hg : IsUnitBounded g) :
    E g ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_le.mp (abs_E_le_one_of_isBounded (isBounded_signedOfZeroOne_iff.mpr hg))
  rw [E_signedOfZeroOne] at h
  exact ⟨by linarith, by linarith⟩

theorem T_mem_Icc_of_isUnitBounded {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ}
    (hg : IsUnitBounded g) (x : ι → Bool) :
    T ρ g x ∈ Set.Icc (0 : ℝ) 1 := by
  have h := abs_le.mp (abs_T_le_one hρ (isBounded_signedOfZeroOne_iff.mpr hg) x)
  rw [T_signedOfZeroOne] at h
  exact ⟨by linarith, by linarith⟩

theorem bscCrossover_mem_Icc {ρ : ℝ} (hρ : |ρ| ≤ 1) : bscCrossover ρ ∈ Set.Icc (0 : ℝ) 1 := by
  unfold bscCrossover
  have h0 : 0 ≤ |ρ| := abs_nonneg ρ
  exact ⟨by linarith, by linarith⟩

theorem tsallisHalf_eq_two_mul_D_sub_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    tsallisHalf p = 2 * (D (2 * p - 1) - 1) := by
  unfold tsallisHalf
  rw [s1_eq_D hp0 hp1]

/-- Exact equivalence between order-1/2 Tsallis mutual information on `[0, 1]`-valued functions and
twice the signed `D`-deficit of `f = 2g - 1`. -/
theorem tsallisMI_eq_two_mul_DDeficit {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ}
    (hg : IsUnitBounded g) :
    tsallisMI ρ g = 2 * DDeficit ρ (signedOfZeroOne g) := by
  obtain ⟨hEg0, hEg1⟩ := E_mem_Icc_of_isUnitBounded hg
  unfold tsallisMI DDeficit
  rw [tsallisHalf_eq_two_mul_D_sub_one hEg0 hEg1, ← E_signedOfZeroOne]
  have hpoint : (fun x => tsallisHalf (T ρ g x)) =
      fun x => 2 * D (T ρ (signedOfZeroOne g) x) - 2 := by
    funext x
    obtain ⟨hTx0, hTx1⟩ := T_mem_Icc_of_isUnitBounded hρ hg x
    rw [tsallisHalf_eq_two_mul_D_sub_one hTx0 hTx1, ← T_signedOfZeroOne]
    ring
  rw [hpoint, E_sub, E_smul, E_const]
  ring

/-- The dictator target `b(1/2) - b(d(ρ))` equals `2 (√2 - D(ρ))` for all `|ρ| ≤ 1`. -/
theorem tsallisHalf_half_sub_bscCrossover {ρ : ℝ} (hρ : |ρ| ≤ 1) :
    tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) = 2 * (Real.sqrt 2 - D ρ) := by
  obtain ⟨hd0, hd1⟩ := bscCrossover_mem_Icc hρ
  rw [tsallisHalf_eq_two_mul_D_sub_one (by norm_num) (by norm_num),
    tsallisHalf_eq_two_mul_D_sub_one hd0 hd1]
  have e1 : (2 : ℝ) * (1 / 2) - 1 = 0 := by ring
  have e2 : 2 * bscCrossover ρ - 1 = -|ρ| := by unfold bscCrossover; ring
  rw [e1, e2, D_zero, D_neg, D_abs]
  ring

/-- Equivalence of the `{0, 1}` and signed `{-1, 1}` formulations of Conjecture 3.11. -/
theorem orderHalfTsallisMIConjecture_iff_signed :
    OrderHalfTsallisMIConjecture ↔ SignedOrderHalfTsallisConjecture := by
  constructor
  · intro H ι _ _ ρ hρ f hf
    let g := zeroOneOfSigned f
    have hg : IsZeroOne g := isZeroOne_zeroOneOfSigned_iff.mpr hf
    obtain ⟨hle, heq⟩ := H hρ hg
    rw [tsallisMI_eq_two_mul_DDeficit hρ (isUnitBounded_of_isZeroOne hg),
      signedOfZeroOne_zeroOneOfSigned, tsallisHalf_half_sub_bscCrossover hρ] at hle heq
    refine ⟨by linarith, fun h0 h1 hdef => ?_⟩
    exact isZeroOneDictator_zeroOneOfSigned_iff.mp (heq h0 h1 (by linarith))
  · intro H ι _ _ ρ hρ g hg
    let f := signedOfZeroOne g
    have hf : IsBoolean f := isBoolean_signedOfZeroOne_iff.mpr hg
    obtain ⟨hle, heq⟩ := H hρ hf
    rw [tsallisMI_eq_two_mul_DDeficit hρ (isUnitBounded_of_isZeroOne hg),
      tsallisHalf_half_sub_bscCrossover hρ]
    refine ⟨by linarith, fun h0 h1 hmi => ?_⟩
    exact isDictator_signedOfZeroOne_iff.mp (heq h0 h1 (by linarith))

end Dictionary

section JensenAndFoundations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Uniform finite-cube Jensen inequality for convex functions. -/
theorem convexOn_map_E_le {s : Set ℝ} {Ψ : ℝ → ℝ} (hΨ : ConvexOn ℝ s Ψ)
    {u : (ι → Bool) → ℝ} (hu : ∀ x, u x ∈ s) :
    Ψ (E u) ≤ E (fun x => Ψ (u x)) := by
  let w : (ι → Bool) → ℝ := fun _ => (1 : ℝ) / 2 ^ Fintype.card ι
  have hw0 : ∀ x ∈ (Finset.univ : Finset (ι → Bool)), 0 ≤ w x := fun _ _ => by positivity
  have hw1 : ∑ x ∈ (Finset.univ : Finset (ι → Bool)), w x = 1 := by
    simp only [w, Finset.sum_const, Finset.card_univ, card_cube, nsmul_eq_mul]
    push_cast
    exact mul_one_div_cancel (pow_ne_zero _ two_ne_zero)
  have h := hΨ.map_sum_le (t := Finset.univ) (w := w) (p := u) hw0 hw1 (fun x _ => hu x)
  have hsum : ∀ F : (ι → Bool) → ℝ, (∑ x : ι → Bool, w x • F x) = E F := by
    intro F
    simp only [w, smul_eq_mul, E, div_eq_inv_mul, ← Finset.mul_sum, mul_one]
  simpa only [hsum] using h

/-- Uniform finite-cube Jensen inequality for concave functions. -/
theorem concaveOn_E_map_le {s : Set ℝ} {Ψ : ℝ → ℝ} (hΨ : ConcaveOn ℝ s Ψ)
    {u : (ι → Bool) → ℝ} (hu : ∀ x, u x ∈ s) :
    E (fun x => Ψ (u x)) ≤ Ψ (E u) := by
  have h := convexOn_map_E_le hΨ.neg hu
  simpa [E_neg] using h

/-- Nonnegativity of the signed `D`-deficit (data-processing / concavity of `D`). -/
theorem DDeficit_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) {f : (ι → Bool) → ℝ} (hf : IsBounded f) :
    0 ≤ DDeficit ρ f := by
  unfold DDeficit
  have hmem : ∀ x, T ρ f x ∈ Set.Icc (-1 : ℝ) 1 :=
    fun x => abs_le.mp (abs_T_le_one hρ hf x)
  have hj := concaveOn_E_map_le D_strictConcaveOn.concaveOn hmem
  rw [E_T] at hj
  linarith

/-- Nonnegativity of order-1/2 Tsallis mutual information on `[0, 1]`-valued functions. -/
theorem tsallisMI_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ} (hg : IsUnitBounded g) :
    0 ≤ tsallisMI ρ g := by
  rw [tsallisMI_eq_two_mul_DDeficit hρ hg]
  have h := DDeficit_nonneg hρ (isBounded_signedOfZeroOne_iff.mpr hg)
  linarith

theorem DDeficit_zero (f : (ι → Bool) → ℝ) : DDeficit 0 f = 0 := by
  unfold DDeficit
  simp only [T_zero, E_const, sub_self]

theorem DDeficit_of_isConst (ρ : ℝ) {f : (ι → Bool) → ℝ} (hc : IsConst f) :
    DDeficit ρ f = 0 := by
  have hfeq : f = fun _ => f (fun _ => false) := funext fun x => hc x (fun _ => false)
  rw [hfeq]
  unfold DDeficit
  simp only [T_const, E_const, sub_self]

theorem DDeficit_one_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    DDeficit 1 f = D (E f) - 1 := by
  have hD1 : ∀ x, D (T 1 f x) = 1 := by
    intro x
    rw [T_one]
    rcases hf x with h | h <;> rw [h]
    · exact D_one
    · exact D_neg_one
  unfold DDeficit
  simp only [hD1, E_const]

theorem DDeficit_neg_corr (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    DDeficit (-ρ) f = DDeficit ρ f := by
  unfold DDeficit
  congr 1
  have h : (fun x => D (T (-ρ) f x)) = fun x => (fun y => D (T ρ f y)) (fun i => !x i) := by
    funext x; dsimp only; rw [T_neg]
  rw [h]
  exact E_comp_not (fun y => D (T ρ f y))

theorem DDeficit_neg_one_of_isBoolean {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    DDeficit (-1) f = D (E f) - 1 := by
  rw [DDeficit_neg_corr, DDeficit_one_of_isBoolean hf]

theorem DDeficit_neg_fun (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    DDeficit ρ (fun x => -f x) = DDeficit ρ f := by
  unfold DDeficit
  have hT : ∀ x, T ρ (fun y => -f y) x = -T ρ f x := by
    intro x
    have := T_smul ρ (-1) f x
    simpa using this
  simp only [E_neg, D_neg, hT]

theorem DDeficit_reflectMask (ρ : ℝ) (m : ι → Bool) (f : (ι → Bool) → ℝ) :
    DDeficit ρ (fun x => f (reflectMask m x)) = DDeficit ρ f := by
  unfold DDeficit
  rw [E_comp_reflectMask]
  congr 1
  have h : (fun x => D (T ρ (fun y => f (reflectMask m y)) x)) =
      fun x => (fun y => D (T ρ f y)) (reflectMask m x) := by
    funext x; dsimp only; rw [T_comp_reflectMask]
  rw [h]
  exact E_comp_reflectMask m (fun y => D (T ρ f y))

theorem DDeficit_dualFun (ρ : ℝ) (f : (ι → Bool) → ℝ) :
    DDeficit ρ (dualFun f) = DDeficit ρ f := by
  have hdual : dualFun f = fun x => -(f (reflectMask (fun _ => true) x)) := by
    funext x
    rfl
  rw [hdual, DDeficit_neg_fun, DDeficit_reflectMask]

theorem DDeficit_sgn (ρ : ℝ) (i : ι) :
    DDeficit ρ (fun x => sgn (x i)) = Real.sqrt 2 - D ρ := by
  unfold DDeficit
  rw [E_sgn, D_zero]
  have hD : ∀ x : ι → Bool, D (T ρ (fun y => sgn (y i)) x) = D ρ := by
    intro x
    rw [T_sgn]
    rcases sgn_eq_or (x i) with h | h <;> rw [h]
    · simp
    · simp [D_neg]
  simp only [hD, E_const]

/-- Exact attainment of the signed Tsallis deficit bound `√2 - D(ρ)` on every signed dictator. -/
theorem DDeficit_of_isDictator (ρ : ℝ) {f : (ι → Bool) → ℝ} (hd : IsDictator f) :
    DDeficit ρ f = Real.sqrt 2 - D ρ := by
  rcases hd with ⟨i, hi | hi⟩
  · rw [show f = fun x => sgn (x i) from funext hi]
    exact DDeficit_sgn ρ i
  · rw [show f = fun x => -(fun y => sgn (y i)) x from funext hi, DDeficit_neg_fun]
    exact DDeficit_sgn ρ i

/-- Exact attainment of `b(1/2) - b(d(ρ))` on every `{0, 1}` dictator or anti-dictator. -/
theorem tsallisMI_of_isZeroOneDictator {ρ : ℝ} (hρ : |ρ| ≤ 1) {g : (ι → Bool) → ℝ}
    (hd : IsZeroOneDictator g) :
    tsallisMI ρ g = tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) := by
  have hfd : IsDictator (signedOfZeroOne g) := isDictator_signedOfZeroOne_iff.mpr hd
  have hgB : IsZeroOne g := isBoolean_signedOfZeroOne_iff.mp hfd.isBoolean_and_balanced.1
  rw [tsallisMI_eq_two_mul_DDeficit hρ (isUnitBounded_of_isZeroOne hgB),
    DDeficit_of_isDictator ρ hfd, tsallisHalf_half_sub_bscCrossover hρ]

omit [Fintype ι] [DecidableEq ι] in
theorem isDictator_neg_iff {f : (ι → Bool) → ℝ} :
    IsDictator (fun x => -f x) ↔ IsDictator f := by
  constructor
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inr fun x => by linarith [hi x]⟩
    · exact ⟨i, Or.inl fun x => by linarith [hi x]⟩
  · rintro ⟨i, hi | hi⟩
    · exact ⟨i, Or.inr fun x => by linarith [hi x]⟩
    · exact ⟨i, Or.inl fun x => by linarith [hi x]⟩

/-- **Arbitrary-bias monotone polarization reduction with strict dictator rigidity**:
to establish Conjecture 3.11 on `ι → Bool` at correlation `ρ` (and `-ρ`) for `0 < |ρ| < 1`,
it suffices to prove the signed inequality (and equality characterization) for *monotone*
Boolean functions `h` with *nonnegative expectation* `0 ≤ E h` at positive correlation `|ρ|`. -/
theorem monotone_nonneg_mean_reduction {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    (hmono_pos : ∀ {h : (ι → Bool) → ℝ}, IsBoolean h → Monotone h → 0 ≤ E h →
      DDeficit |ρ| h ≤ Real.sqrt 2 - D |ρ| ∧
      (DDeficit |ρ| h = Real.sqrt 2 - D |ρ| → IsDictator h))
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    DDeficit ρ f ≤ Real.sqrt 2 - D ρ ∧
    (DDeficit ρ f = Real.sqrt 2 - D ρ → IsDictator f) := by
  have hDabs_def : DDeficit ρ f = DDeficit |ρ| f := by
    rcases le_or_gt 0 ρ with h0 | hneg
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg hneg, DDeficit_neg_corr]
  rw [hDabs_def, ← D_abs ρ]
  let f₀ : (ι → Bool) → ℝ := if 0 ≤ E f then f else fun x => -f x
  have hf₀B : IsBoolean f₀ := by
    unfold f₀
    split_ifs
    · exact hf
    · intro x; rcases hf x with h | h <;> simp [h]
  have hf₀E : 0 ≤ E f₀ := by
    unfold f₀
    split_ifs with h
    · exact h
    · rw [E_neg]; linarith
  have hf₀_def : DDeficit |ρ| f₀ = DDeficit |ρ| f := by
    unfold f₀
    split_ifs
    · rfl
    · exact DDeficit_neg_fun |ρ| f
  have hf₀_dict : IsDictator f₀ → IsDictator f := by
    unfold f₀
    split_ifs
    · exact id
    · exact isDictator_neg_iff.mp
  obtain ⟨g, hgB, hgM, hgE, hgle, hgeq⟩ := compression_main hf₀B hρ0.le hρ1.le
  have hdef_le : DDeficit |ρ| f₀ ≤ DDeficit |ρ| g := by
    unfold DDeficit
    rw [hgE]
    linarith
  have hg_nonneg : 0 ≤ E g := by rwa [hgE]
  obtain ⟨hg_ub, hg_dict⟩ := hmono_pos hgB hgM hg_nonneg
  rw [← hf₀_def]
  refine ⟨hdef_le.trans hg_ub, fun heq => ?_⟩
  have hfg_eq : DDeficit |ρ| g = Real.sqrt 2 - D |ρ| := le_antisymm hg_ub (heq ▸ hdef_le)
  have hED_eq : E (fun x => D (T |ρ| g x)) = E (fun x => D (T |ρ| f₀ x)) := by
    unfold DDeficit at heq hfg_eq
    rw [hgE] at hfg_eq
    linarith
  obtain ⟨m, hm⟩ := hgeq hρ0 hρ1 hED_eq
  exact hf₀_dict (isDictator_of_reflectMask m (hg_dict hfg_eq) hm)

/-- **Unconditional Extreme-Bias Theorem (Signed Form)**:
for `0 < |ρ| < 1`, any Boolean function `f` whose bias satisfies `D(E[f]) - 1 ≤ √2 - D(ρ)`
satisfies the *strict* order-1/2 Tsallis deficit inequality `D(E[f]) - E[D(T_ρ f)] < √2 - D(ρ)`. -/
theorem DDeficit_lt_of_extreme_bias {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    {f : (ι → Bool) → ℝ} (hf : IsBoolean f) (hbias : D (E f) - 1 ≤ Real.sqrt 2 - D ρ) :
    DDeficit ρ f < Real.sqrt 2 - D ρ := by
  by_cases hnc : IsConst f
  · rw [DDeficit_of_isConst ρ hnc]
    have hlt := D_lt_sqrt_two hρ0 hρ1.le
    linarith
  · have hpt : ∀ x, 1 < D (T ρ f x) :=
      fun x => D_gt_one (abs_T_lt_one_of_not_isConst hρ1 hf hnc x)
    have hEgt : 1 < E (fun x => D (T ρ f x)) := by
      have hle : ∀ x, (1 : ℝ) ≤ D (T ρ f x) := fun x => (hpt x).le
      simpa only [E_const] using E_lt_of_le_of_lt hle (fun _ => false) (hpt (fun _ => false))
    unfold DDeficit
    linarith

/-- **Unconditional Extreme-Bias Theorem (`{0, 1}` Tsallis Mutual Information Form)**:
for `0 < |ρ| < 1`, every `{0, 1}` Boolean function `g` with extreme bias
`s₁(E[g]) ≤ s₁(1/2) - s₁(d(ρ))` satisfies the strict inequality
`I_{1/2}^{Tsallis}(g(X); Y) < b(1/2) - b(d(ρ))`. -/
theorem tsallisMI_lt_of_extreme_bias {ρ : ℝ} (hρ0 : 0 < |ρ|) (hρ1 : |ρ| < 1)
    {g : (ι → Bool) → ℝ} (hg : IsZeroOne g)
    (hbias : s1 (E g) ≤ s1 (1 / 2) - s1 (bscCrossover ρ)) :
    tsallisMI ρ g < tsallisHalf (1 / 2) - tsallisHalf (bscCrossover ρ) := by
  have hgU := isUnitBounded_of_isZeroOne hg
  obtain ⟨hEg0, hEg1⟩ := E_mem_Icc_of_isUnitBounded hgU
  obtain ⟨hd0, hd1⟩ := bscCrossover_mem_Icc hρ1.le
  rw [s1_eq_D hEg0 hEg1, s1_half, s1_eq_D hd0 hd1] at hbias
  have e2 : 2 * bscCrossover ρ - 1 = -|ρ| := by unfold bscCrossover; ring
  rw [e2, D_neg, D_abs, ← E_signedOfZeroOne] at hbias
  have hlt := DDeficit_lt_of_extreme_bias hρ0 hρ1 (isBoolean_signedOfZeroOne_iff.mpr hg)
    (by linarith)
  rw [tsallisMI_eq_two_mul_DDeficit hρ1.le hgU, tsallisHalf_half_sub_bscCrossover hρ1.le]
  linarith

/-- **Unconditional Low-Dimension Theorem (`card ι ≤ 1`)**:
Conjecture 3.11 holds with strict dictator characterization on any cube of dimension at most `1`. -/
theorem DDeficit_of_card_le_one {ρ : ℝ} (hρ : |ρ| ≤ 1)
    (hcard : Fintype.card ι ≤ 1) {f : (ι → Bool) → ℝ} (hf : IsBoolean f) :
    DDeficit ρ f ≤ Real.sqrt 2 - D ρ ∧
    (0 < |ρ| → |ρ| < 1 → DDeficit ρ f = Real.sqrt 2 - D ρ → IsDictator f) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with hc0 | hc1
  · have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hc0
    have hconst : IsConst f := fun x y => congrArg f (Subsingleton.elim x y)
    rw [DDeficit_of_isConst ρ hconst]
    refine ⟨by linarith [D_le_sqrt_two ρ], fun h0 _ heq => ?_⟩
    exfalso
    have hlt := D_lt_sqrt_two h0 hρ
    linarith
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hc1
    let xT : ι → Bool := fun _ => true
    let xF : ι → Bool := fun _ => false
    have hcases : ∀ x : ι → Bool, x = xT ∨ x = xF := by
      intro x
      cases hxi : x i₀
      · right; funext j; rw [hi₀ j, hxi]
      · left; funext j; rw [hi₀ j, hxi]
    by_cases hTF : f xT = f xF
    · have hconst : IsConst f := by
        intro x y
        rcases hcases x with rfl | rfl <;> rcases hcases y with rfl | rfl <;> simp [hTF]
      rw [DDeficit_of_isConst ρ hconst]
      refine ⟨by linarith [D_le_sqrt_two ρ], fun h0 _ heq => ?_⟩
      exfalso
      linarith [D_lt_sqrt_two h0 hρ]
    · have hdict : IsDictator f := by
        rcases hf xT with hT | hT <;> rcases hf xF with hF | hF
        · exact absurd (hT.trans hF.symm) hTF
        · refine ⟨i₀, Or.inl fun x => ?_⟩
          rcases hcases x with rfl | rfl
          · simp [xT, sgn, hT]
          · simp [xF, sgn, hF]
        · refine ⟨i₀, Or.inr fun x => ?_⟩
          rcases hcases x with rfl | rfl
          · simp [xT, sgn, hT]
          · simp [xF, sgn, hF]
        · exact absurd (hT.trans hF.symm) hTF
      rw [DDeficit_of_isDictator ρ hdict]
      exact ⟨le_rfl, fun _ _ _ => hdict⟩

end JensenAndFoundations

end TruthMines.TsallisMutualInformation
end
