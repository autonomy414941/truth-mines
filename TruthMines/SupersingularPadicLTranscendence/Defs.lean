module

public import Mathlib.Analysis.Normed.Field.Ultra
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Nat.Choose.Dvd
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.NumberTheory.Padics.Complex
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.Topology.Algebra.InfiniteSum.Ring
public import TruthMines.Core.NumberTheory.Transcendence.Fields.Kaehler

/-!
# Rigid-Analytic Open-Disc Algebras, Bounded Meromorphic Base Field `ℬ`, Normalized Logarithm
  Matrices `S_a`, and Pollack's Half-Logarithms `s₁, s₂`

Foundational definitions and `0`-`sorry` rigid-analytic theorems for
`TruthMines.SupersingularPadicLTranscendence`:

* `OpenUnitDiscSeries K`, `BoundedPowerSeries K`: `K`-subalgebras of `K⟦X⟧` consisting of rigid
  power series convergent on `|z| < 1` and uniformly coefficient-bounded power series.
* `MeromorphicDiscField K := FractionRing (OpenUnitDiscSeries K)` and
  `BoundedMeromorphicField K : IntermediateField K (MeromorphicDiscField K)`, together with the
  quotient characterization `mem_boundedMeromorphicField_iff`.
* `normLogMatrix K p a` (`S_a(X) = lim_{n → ∞} C₁(X) ⋯ C_n(X) C_a^{-n}`), Pollack's normalized
  half-logarithms `pollackPlusHalfLog` (`s₁`) and `pollackMinusHalfLog` (`s₂`), and
  `padicLogDisc`, with exact `0`-`sorry` proofs of:
  - `normLogMatrix_zero_trace`: `S_0(X) = diag(s₁(X), s₂(X))`;
  - `det_normLogMatrix_eq_mul_halfLogs`: `det S_a(X) = s₁(X) * s₂(X)` for all `a ∈ p ℤ`;
  - `normLogMatrix_neg_trace`: `S_{-a}(X) = diag(1, -1) * S_a(X) * diag(1, -1)`;
  - `evalDisc_normLogMatrix_of_pow_eq_one`: finite stabilization at `p^m`-th roots of unity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open scoped Matrix PowerSeries BigOperators Topology
open Filter PowerSeries

namespace TruthMines.SupersingularPadicLTranscendence

/-! ## Section 1: `OpenUnitDiscSeries K`, `BoundedPowerSeries K`, and `BoundedMeromorphicField K` -/

section DiscAlgebras

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

/-- Formal power series `f ∈ K⟦X⟧` converging on every closed subdisc `|z| ≤ r < 1` of the open
ultrametric unit disc. -/
def IsOpenUnitDiscConvergent (f : K⟦X⟧) : Prop :=
  ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ ‖coeff n f‖ * r ^ n

/-- Uniformly coefficient-bounded formal power series `f ∈ K⟦X⟧` (`∃ B, ∀ n, ‖coeff n f‖ ≤ B`). -/
def IsBoundedPowerSeries (f : K⟦X⟧) : Prop :=
  ∃ B : ℝ, ∀ n : ℕ, ‖coeff n f‖ ≤ B

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_of_bdd_at_all_radii {f : K⟦X⟧}
    (hbdd : ∀ s : ℝ, 0 < s → s < 1 → ∃ B : ℝ, ∀ n : ℕ, ‖coeff n f‖ * s ^ n ≤ B) :
    IsOpenUnitDiscConvergent K f := by
  intro r hr0 hr1
  let s : ℝ := (r + 1) / 2
  have hs0 : 0 < s := by dsimp [s]; linarith
  have hs1 : s < 1 := by dsimp [s]; linarith
  have hrs : r < s := by dsimp [s]; linarith
  obtain ⟨B, hB⟩ := hbdd s hs0 hs1
  let M : ℝ := max B 0
  have hq0 : 0 ≤ r / s := div_nonneg hr0.le hs0.le
  have hq1 : r / s < 1 := (div_lt_one hs0).mpr hrs
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
    (fun n ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left M)
  have hs_ne : s ^ n ≠ 0 := pow_ne_zero n hs0.ne'
  calc ‖coeff n f‖ * r ^ n
      = (‖coeff n f‖ * s ^ n) * (r / s) ^ n := by
        rw [div_pow r s n, mul_assoc, mul_div_cancel₀ _ hs_ne]
    _ ≤ M * (r / s) ^ n :=
        mul_le_mul_of_nonneg_right ((hB n).trans (le_max_left B 0)) (pow_nonneg hq0 n)

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_of_isBoundedPowerSeries {f : K⟦X⟧}
    (hf : IsBoundedPowerSeries K f) : IsOpenUnitDiscConvergent K f := by
  rcases hf with ⟨B, hB⟩
  refine isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun s hs0 hs1 ↦ ⟨max B 0, fun n ↦ ?_⟩
  calc ‖coeff n f‖ * s ^ n
      ≤ max B 0 * 1 := mul_le_mul ((hB n).trans (le_max_left B 0))
          (pow_le_one₀ hs0.le hs1.le) (pow_nonneg hs0.le n) (le_max_right B 0)
    _ = max B 0 := mul_one _

omit [IsUltrametricDist K] in
lemma isBoundedPowerSeries_zero : IsBoundedPowerSeries K 0 :=
  ⟨0, fun n ↦ by simp⟩

omit [IsUltrametricDist K] in
lemma isBoundedPowerSeries_C (c : K) : IsBoundedPowerSeries K (C c) :=
  ⟨‖c‖, fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [coeff_C]
    · simp [coeff_C, hn]⟩

omit [IsUltrametricDist K] in
lemma isBoundedPowerSeries_X : IsBoundedPowerSeries K X :=
  ⟨1, fun n ↦ by
    rcases eq_or_ne n 1 with rfl | hn
    · simp [coeff_X]
    · simp [coeff_X, hn]⟩

omit [IsUltrametricDist K] in
lemma isBoundedPowerSeries_add {f g : K⟦X⟧}
    (hf : IsBoundedPowerSeries K f) (hg : IsBoundedPowerSeries K g) :
    IsBoundedPowerSeries K (f + g) := by
  rcases hf with ⟨Bf, hBf⟩
  rcases hg with ⟨Bg, hBg⟩
  refine ⟨Bf + Bg, fun n ↦ ?_⟩
  rw [map_add]
  exact (norm_add_le _ _).trans (add_le_add (hBf n) (hBg n))

lemma isBoundedPowerSeries_mul {f g : K⟦X⟧}
    (hf : IsBoundedPowerSeries K f) (hg : IsBoundedPowerSeries K g) :
    IsBoundedPowerSeries K (f * g) := by
  rcases hf with ⟨Bf, hBf⟩
  rcases hg with ⟨Bg, hBg⟩
  let Mf := max Bf 0
  let Mg := max Bg 0
  have hMf0 : 0 ≤ Mf := le_max_right Bf 0
  have hMg0 : 0 ≤ Mg := le_max_right Bg 0
  refine ⟨Mf * Mg, fun n ↦ ?_⟩
  rw [coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (mul_nonneg hMf0 hMg0) fun ij _ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul ((hBf ij.1).trans (le_max_left Bf 0))
    ((hBg ij.2).trans (le_max_left Bg 0)) (norm_nonneg _) hMf0

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_zero : IsOpenUnitDiscConvergent K 0 :=
  isOpenUnitDiscConvergent_of_isBoundedPowerSeries K (isBoundedPowerSeries_zero K)

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_C (c : K) : IsOpenUnitDiscConvergent K (C c) :=
  isOpenUnitDiscConvergent_of_isBoundedPowerSeries K (isBoundedPowerSeries_C K c)

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_X : IsOpenUnitDiscConvergent K X :=
  isOpenUnitDiscConvergent_of_isBoundedPowerSeries K (isBoundedPowerSeries_X K)

omit [IsUltrametricDist K] in
lemma isOpenUnitDiscConvergent_add {f g : K⟦X⟧}
    (hf : IsOpenUnitDiscConvergent K f) (hg : IsOpenUnitDiscConvergent K g) :
    IsOpenUnitDiscConvergent K (f + g) := by
  intro r hr0 hr1
  refine Summable.of_nonneg_of_le
    (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n))
    (fun n ↦ ?_) ((hf r hr0 hr1).add (hg r hr0 hr1))
  rw [map_add, ← add_mul]
  exact mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hr0.le n)

lemma isOpenUnitDiscConvergent_mul {f g : K⟦X⟧}
    (hf : IsOpenUnitDiscConvergent K f) (hg : IsOpenUnitDiscConvergent K g) :
    IsOpenUnitDiscConvergent K (f * g) := by
  refine isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun s hs0 hs1 ↦ ?_
  obtain ⟨Bf, hBf⟩ := (hf s hs0 hs1).tendsto_atTop_zero.bddAbove_range
  obtain ⟨Bg, hBg⟩ := (hg s hs0 hs1).tendsto_atTop_zero.bddAbove_range
  have hBf0 : 0 ≤ Bf := le_trans (by positivity) (hBf ⟨0, rfl⟩)
  have hBg0 : 0 ≤ Bg := le_trans (by positivity) (hBg ⟨0, rfl⟩)
  refine ⟨Bf * Bg, fun n ↦ ?_⟩
  rw [coeff_mul]
  have hs_pos : 0 < s ^ n := pow_pos hs0 n
  rw [← le_div_iff₀ hs_pos]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg hBf0 hBg0) hs_pos.le) fun ij hij ↦ ?_
  rw [le_div_iff₀ hs_pos, norm_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]
  calc ‖coeff ij.1 f‖ * ‖coeff ij.2 g‖ * (s ^ ij.1 * s ^ ij.2)
      = (‖coeff ij.1 f‖ * s ^ ij.1) * (‖coeff ij.2 g‖ * s ^ ij.2) := by ring
    _ ≤ Bf * Bg := mul_le_mul (hBf ⟨ij.1, rfl⟩) (hBg ⟨ij.2, rfl⟩)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hs0.le _)) hBf0

/-- The `K`-subalgebra `A(K) ⊂ K⟦X⟧` of rigid-analytic power series on the open unit disc
([Sprung 2012, Definition 6.10](https://arxiv.org/pdf/0903.3419#page=16)). -/
def OpenUnitDiscSeries : Subalgebra K K⟦X⟧ where
  carrier := { f | IsOpenUnitDiscConvergent K f }
  mul_mem' {f g} hf hg := isOpenUnitDiscConvergent_mul K hf hg
  one_mem' := by change IsOpenUnitDiscConvergent K 1; simpa using isOpenUnitDiscConvergent_C K 1
  add_mem' {f g} hf hg := isOpenUnitDiscConvergent_add K hf hg
  zero_mem' := isOpenUnitDiscConvergent_zero K
  algebraMap_mem' c := isOpenUnitDiscConvergent_C K c

/-- The `K`-subalgebra `𝒪_bdd(K) ⊂ K⟦X⟧` of uniformly coefficient-bounded power series
`{ ∑_{j ≥ 0} c_j X^j ∈ K⟦X⟧ : sup_j ‖c_j‖ < ∞ }`. -/
def BoundedPowerSeries : Subalgebra K K⟦X⟧ where
  carrier := { f | IsBoundedPowerSeries K f }
  mul_mem' {f g} hf hg := isBoundedPowerSeries_mul K hf hg
  one_mem' := by change IsBoundedPowerSeries K 1; simpa using isBoundedPowerSeries_C K 1
  add_mem' {f g} hf hg := isBoundedPowerSeries_add K hf hg
  zero_mem' := isBoundedPowerSeries_zero K
  algebraMap_mem' c := isBoundedPowerSeries_C K c

/-- Canonical injective `K`-algebra inclusion `BoundedPowerSeries K →ₐ[K] OpenUnitDiscSeries K`. -/
def boundedToOpenDiscAlgHom : BoundedPowerSeries K →ₐ[K] OpenUnitDiscSeries K where
  toFun f := ⟨f.1, isOpenUnitDiscConvergent_of_isBoundedPowerSeries K f.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

lemma boundedToOpenDiscAlgHom_injective :
    Function.Injective (boundedToOpenDiscAlgHom K) := by
  intro f g h
  exact Subtype.ext (congrArg (fun x : OpenUnitDiscSeries K ↦ x.1) h)

/-- Ambient field `ℳ(K) = Frac(OpenUnitDiscSeries K)` of rigid meromorphic germs on the open
`p`-adic unit disc. -/
def MeromorphicDiscField : Type _ :=
  FractionRing (OpenUnitDiscSeries K)

instance : Field (MeromorphicDiscField K) :=
  inferInstanceAs (Field (FractionRing (OpenUnitDiscSeries K)))

instance : Algebra K (MeromorphicDiscField K) :=
  inferInstanceAs (Algebra K (FractionRing (OpenUnitDiscSeries K)))

instance : Algebra (OpenUnitDiscSeries K) (MeromorphicDiscField K) :=
  inferInstanceAs (Algebra (OpenUnitDiscSeries K) (FractionRing (OpenUnitDiscSeries K)))

instance : IsScalarTower K (OpenUnitDiscSeries K) (MeromorphicDiscField K) :=
  inferInstanceAs (IsScalarTower K (OpenUnitDiscSeries K) (FractionRing (OpenUnitDiscSeries K)))

instance : IsFractionRing (OpenUnitDiscSeries K) (MeromorphicDiscField K) :=
  inferInstanceAs (IsFractionRing (OpenUnitDiscSeries K) (FractionRing (OpenUnitDiscSeries K)))

attribute [irreducible] MeromorphicDiscField

/-- Canonical embedding `OpenUnitDiscSeries K →+* MeromorphicDiscField K`. -/
abbrev toMero {K : Type*} [NormedField K] [IsUltrametricDist K] :
    OpenUnitDiscSeries K →+* MeromorphicDiscField K :=
  algebraMap (OpenUnitDiscSeries K) (MeromorphicDiscField K)

/-- Canonical `K`-algebra homomorphism `BoundedPowerSeries K →ₐ[K] MeromorphicDiscField K`. -/
def boundedToMeroAlgHom : BoundedPowerSeries K →ₐ[K] MeromorphicDiscField K where
  toRingHom := (toMero (K := K)).comp (boundedToOpenDiscAlgHom K).toRingHom
  commutes' _ := rfl

lemma boundedToMeroAlgHom_injective :
    Function.Injective (boundedToMeroAlgHom K) :=
  (IsFractionRing.injective (OpenUnitDiscSeries K) (MeromorphicDiscField K)).comp
    (boundedToOpenDiscAlgHom_injective K)

/-- Canonical `K`-algebra embedding `FractionRing (BoundedPowerSeries K) →ₐ[K] MeromorphicDiscField K`. -/
def fracBoundedToMeroAlgHom :
    FractionRing (BoundedPowerSeries K) →ₐ[K] MeromorphicDiscField K where
  toRingHom := IsFractionRing.lift (boundedToMeroAlgHom_injective K)
  commutes' c := by
    change IsFractionRing.lift (boundedToMeroAlgHom_injective K)
      (algebraMap (BoundedPowerSeries K) (FractionRing (BoundedPowerSeries K))
        (algebraMap K (BoundedPowerSeries K) c)) = _
    rw [IsFractionRing.lift_algebraMap]
    rfl

/-- The base field `ℬ(K) ⊂ MeromorphicDiscField K` of quotients of uniformly coefficient-bounded
power series:
`ℬ(K) = Frac { ∑_{j ≥ 0} c_j X^j ∈ K⟦X⟧ : sup_j ‖c_j‖ < ∞ }`. -/
def BoundedMeromorphicField : IntermediateField K (MeromorphicDiscField K) :=
  (fracBoundedToMeroAlgHom K).fieldRange

/-- Characterization of `BoundedMeromorphicField K` inside `MeromorphicDiscField K` as quotients
`f / g` (`g ≠ 0`) of uniformly coefficient-bounded series in `BoundedPowerSeries K`. -/
theorem mem_boundedMeromorphicField_iff (x : MeromorphicDiscField K) :
    x ∈ BoundedMeromorphicField K ↔
      ∃ (f g : BoundedPowerSeries K), g ≠ 0 ∧
        x = boundedToMeroAlgHom K f / boundedToMeroAlgHom K g := by
  constructor
  · rintro ⟨q, rfl⟩
    obtain ⟨f, g, hg, rfl⟩ := IsFractionRing.div_surjective (A := BoundedPowerSeries K) q
    refine ⟨f, g, mem_nonZeroDivisors_iff_ne_zero.mp hg, ?_⟩
    change (fracBoundedToMeroAlgHom K) (algebraMap _ _ f / algebraMap _ _ g) = _
    rw [map_div₀]
    congr 1 <;> exact IsFractionRing.lift_algebraMap (boundedToMeroAlgHom_injective K) _
  · rintro ⟨f, g, hg, rfl⟩
    refine ⟨algebraMap _ _ f / algebraMap _ _ g, ?_⟩
    change (fracBoundedToMeroAlgHom K) (algebraMap _ _ f / algebraMap _ _ g) = _
    rw [map_div₀]
    congr 1 <;> exact IsFractionRing.lift_algebraMap (boundedToMeroAlgHom_injective K) _

end DiscAlgebras

/-! ## Section 2: Supremum Norm `discNorm`, Ultrametric Gauss's Lemma, Open-Disc Evaluation,
    and Ultrametric Limit Construction -/

section DiscNormAndLimits

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma discSeries_summable (f : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦ ‖coeff n f.1‖ * r ^ n :=
  f.property r hr0 hr1

lemma discSeries_tendsto_zero (f : OpenUnitDiscSeries K) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ‖coeff n f.1‖ * r ^ n) atTop (nhds 0) :=
  (discSeries_summable f hr0 hr1).tendsto_atTop_zero

lemma discSeries_bddAbove (f : OpenUnitDiscSeries K) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    BddAbove (Set.range fun n : ℕ ↦ ‖coeff n f.1‖ * r ^ n) :=
  (discSeries_tendsto_zero f hr0 hr1).bddAbove_range

/-- Coordinate variable `X ∈ OpenUnitDiscSeries K`. -/
def discX (K : Type*) [NormedField K] [IsUltrametricDist K] : OpenUnitDiscSeries K :=
  ⟨X, isOpenUnitDiscConvergent_X K⟩

/-- Constant scalar `C c ∈ OpenUnitDiscSeries K`. -/
def discC {K : Type*} [NormedField K] [IsUltrametricDist K] (c : K) : OpenUnitDiscSeries K :=
  algebraMap K (OpenUnitDiscSeries K) c

@[simp]
lemma coe_discX : ((discX K : OpenUnitDiscSeries K) : K⟦X⟧) = X := rfl

@[simp]
lemma coe_discC (c : K) : ((discC c : OpenUnitDiscSeries K) : K⟦X⟧) = C c := rfl

@[simp]
lemma discC_zero : discC (0 : K) = 0 := map_zero _

@[simp]
lemma discC_one : discC (1 : K) = 1 := map_one _

@[simp]
lemma discC_neg (c : K) : discC (-c) = -discC c := map_neg _ c

/-- Coordinate variable `X ∈ BoundedPowerSeries K`. -/
def bddX (K : Type*) [NormedField K] [IsUltrametricDist K] : BoundedPowerSeries K :=
  ⟨X, isBoundedPowerSeries_X K⟩

lemma toMero_discX_mem_bounded (K : Type*) [NormedField K] [IsUltrametricDist K] :
    toMero (discX K) ∈ BoundedMeromorphicField K := by
  rw [mem_boundedMeromorphicField_iff]
  refine ⟨bddX K, 1, one_ne_zero, ?_⟩
  rw [map_one, div_one]
  rfl

/-- Supremum norm `|f|_r = sup_{n ≥ 0} ‖c_n‖ r^n` on `|z| ≤ r < 1`
([Sprung 2012, Definition 4.1](https://arxiv.org/pdf/0903.3419#page=10)). -/
def discNorm (f : OpenUnitDiscSeries K) (r : ℝ) : ℝ :=
  ⨆ n : ℕ, ‖coeff n f.1‖ * r ^ n

lemma coeff_norm_mul_pow_le_discNorm (f : OpenUnitDiscSeries K) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (n : ℕ) :
    ‖coeff n f.1‖ * r ^ n ≤ discNorm f r :=
  le_ciSup (discSeries_bddAbove f hr0 hr1) n

lemma discNorm_nonneg (f : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    0 ≤ discNorm f r :=
  le_trans (by positivity) (coeff_norm_mul_pow_le_discNorm f hr0 hr1 0)

lemma discNorm_le_iff (f : OpenUnitDiscSeries K) {r B : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (_hB : 0 ≤ B) :
    discNorm f r ≤ B ↔ ∀ n : ℕ, ‖coeff n f.1‖ * r ^ n ≤ B :=
  ⟨fun h n ↦ (coeff_norm_mul_pow_le_discNorm f hr0 hr1 n).trans h, fun h ↦ ciSup_le h⟩

@[simp]
lemma discNorm_zero (r : ℝ) : discNorm (0 : OpenUnitDiscSeries K) r = 0 := by
  simp [discNorm]

@[simp]
lemma discNorm_neg (f : OpenUnitDiscSeries K) (r : ℝ) : discNorm (-f) r = discNorm f r := by
  unfold discNorm; congr 1; ext n; simp

lemma discNorm_C (c : K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discC c) r = ‖c‖ := by
  apply le_antisymm
  · refine (discNorm_le_iff (discC c) hr0 hr1 (norm_nonneg c)).mpr fun n ↦ ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [coeff_C]
    · simp [coeff_C, hn]
  · simpa using coeff_norm_mul_pow_le_discNorm (discC c) hr0 hr1 0

lemma discNorm_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (1 : OpenUnitDiscSeries K) r = 1 := by
  have h1 : (1 : OpenUnitDiscSeries K) = discC 1 := (map_one _).symm
  rw [h1, discNorm_C 1 hr0 hr1, norm_one]

lemma discNorm_X {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discX K) r = r := by
  apply le_antisymm
  · refine (discNorm_le_iff (discX K) hr0 hr1 hr0.le).mpr fun n ↦ ?_
    change ‖coeff n (X : K⟦X⟧)‖ * r ^ n ≤ r
    rcases eq_or_ne n 1 with rfl | hn
    · simp [coeff_X]
    · simp [coeff_X, hn, hr0.le]
  · have h1 := coeff_norm_mul_pow_le_discNorm (discX K) hr0 hr1 1
    change ‖coeff 1 (X : K⟦X⟧)‖ * r ^ 1 ≤ discNorm (discX K) r at h1
    simpa using h1

lemma discNorm_eq_zero_iff (f : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm f r = 0 ↔ f = 0 := by
  constructor
  · intro h
    ext n
    have hn := coeff_norm_mul_pow_le_discNorm f hr0 hr1 n
    rw [h] at hn
    have hpow : 0 < r ^ n := pow_pos hr0 n
    have hnorm0 : ‖coeff n f.1‖ = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_left hn hpow) (norm_nonneg _)
    simpa using norm_eq_zero.mp hnorm0
  · rintro rfl; exact discNorm_zero r

lemma discNorm_add_le (f g : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (f + g) r ≤ max (discNorm f r) (discNorm g r) := by
  refine (discNorm_le_iff (f + g) hr0 hr1
    (le_max_of_le_left (discNorm_nonneg f hr0 hr1))).mpr fun n ↦ ?_
  change ‖coeff n (f.1 + g.1)‖ * r ^ n ≤ _
  rw [map_add]
  calc ‖coeff n f.1 + coeff n g.1‖ * r ^ n
      ≤ max ‖coeff n f.1‖ ‖coeff n g.1‖ * r ^ n :=
        mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) (pow_nonneg hr0.le n)
    _ = max (‖coeff n f.1‖ * r ^ n) (‖coeff n g.1‖ * r ^ n) :=
        max_mul_of_nonneg _ _ (pow_nonneg hr0.le n)
    _ ≤ max (discNorm f r) (discNorm g r) :=
        max_le_max (coeff_norm_mul_pow_le_discNorm f hr0 hr1 n)
          (coeff_norm_mul_pow_le_discNorm g hr0 hr1 n)

lemma discNorm_sub_le (f g : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (f - g) r ≤ max (discNorm f r) (discNorm g r) := by
  rw [sub_eq_add_neg, ← discNorm_neg g r]
  exact discNorm_add_le f (-g) hr0 hr1

lemma discNorm_sum_le {ι : Type*} (s : Finset ι) (F : ι → OpenUnitDiscSeries K)
    {r B : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, discNorm (F i) r ≤ B) :
    discNorm (∑ i ∈ s, F i) r ≤ B := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hB0
  | insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (discNorm_add_le (F a) (∑ i ∈ t, F i) hr0 hr1).trans
        (max_le (hB a (Finset.mem_insert_self a t))
          (ih fun i hi ↦ hB i (Finset.mem_insert_of_mem hi)))

lemma discNorm_mul_le (f g : OpenUnitDiscSeries K) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (f * g) r ≤ discNorm f r * discNorm g r := by
  refine (discNorm_le_iff (f * g) hr0 hr1
    (mul_nonneg (discNorm_nonneg f hr0 hr1) (discNorm_nonneg g hr0 hr1))).mpr fun n ↦ ?_
  change ‖coeff n (f.1 * g.1)‖ * r ^ n ≤ _
  rw [coeff_mul]
  have hpow_pos : 0 < r ^ n := pow_pos hr0 n
  rw [← le_div_iff₀ hpow_pos]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
    (div_nonneg (mul_nonneg (discNorm_nonneg f hr0 hr1) (discNorm_nonneg g hr0 hr1)) hpow_pos.le)
    fun ij hij ↦ ?_
  rw [le_div_iff₀ hpow_pos, norm_mul, ← Finset.mem_antidiagonal.mp hij, pow_add]
  calc ‖coeff ij.1 f.1‖ * ‖coeff ij.2 g.1‖ * (r ^ ij.1 * r ^ ij.2)
      = (‖coeff ij.1 f.1‖ * r ^ ij.1) * (‖coeff ij.2 g.1‖ * r ^ ij.2) := by ring
    _ ≤ discNorm f r * discNorm g r :=
      mul_le_mul (coeff_norm_mul_pow_le_discNorm f hr0 hr1 ij.1)
        (coeff_norm_mul_pow_le_discNorm g hr0 hr1 ij.2)
        (mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le _))
        (discNorm_nonneg f hr0 hr1)

lemma discNorm_pow_le (f : OpenUnitDiscSeries K) (m : ℕ) {r : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (f ^ m) r ≤ (discNorm f r) ^ m := by
  induction m with
  | zero => rw [pow_zero, pow_zero, discNorm_one hr0 hr1]
  | succ m ih =>
      rw [pow_succ, pow_succ]
      exact (discNorm_mul_le _ _ hr0 hr1).trans
        (mul_le_mul_of_nonneg_right ih (discNorm_nonneg f hr0 hr1))

section CompleteEvalAndLimit

variable [CompleteSpace K]

lemma summable_evalDisc (f : OpenUnitDiscSeries K) {z : K} (hz : ‖z‖ < 1) :
    Summable fun n : ℕ ↦ coeff n f.1 * z ^ n := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hr0 : 0 < r := by dsimp [r]; linarith
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ ≤ r := by dsimp [r]; linarith
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (discSeries_summable f hr0 hr1)
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzr n) (norm_nonneg _)

/-- Evaluation ring homomorphism `f ↦ f(z) = ∑'_{n ≥ 0} c_n z^n` at any `z ∈ K` with `‖z‖ < 1`. -/
def evalDiscHom {z : K} (hz : ‖z‖ < 1) : OpenUnitDiscSeries K →+* K where
  toFun f := ∑' n : ℕ, coeff n f.1 * z ^ n
  map_zero' := by simp
  map_one' := by
    change (∑' n : ℕ, coeff n (1 : K⟦X⟧) * z ^ n) = 1
    rw [tsum_eq_single 0]
    · simp
    · intro n hn; simp [coeff_one, hn]
  map_add' f g := by
    change (∑' n : ℕ, coeff n (f.1 + g.1) * z ^ n) = _
    simp only [map_add, add_mul]
    exact (summable_evalDisc f hz).tsum_add (summable_evalDisc g hz)
  map_mul' f g := by
    let r : ℝ := (‖z‖ + 1) / 2
    have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
    have hr0 : 0 < r := by dsimp [r]; linarith
    have hr1 : r < 1 := by dsimp [r]; linarith
    have hzr : ‖z‖ ≤ r := by dsimp [r]; linarith
    have hfn : Summable fun n : ℕ ↦ ‖coeff n f.1 * z ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (discSeries_summable f hr0 hr1)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzr n) (norm_nonneg _)
    have hgn : Summable fun n : ℕ ↦ ‖coeff n g.1 * z ^ n‖ := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
        (discSeries_summable g hr0 hr1)
      rw [norm_mul, norm_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz0 hzr n) (norm_nonneg _)
    symm
    calc (∑' n : ℕ, coeff n f.1 * z ^ n) * (∑' n : ℕ, coeff n g.1 * z ^ n)
        = ∑' n : ℕ, ∑ ij ∈ Finset.antidiagonal n,
            (coeff ij.1 f.1 * z ^ ij.1) * (coeff ij.2 g.1 * z ^ ij.2) :=
          tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hfn hgn
      _ = ∑' n : ℕ, coeff n (f.1 * g.1) * z ^ n := by
          congr 1; ext n
          rw [coeff_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun ij hij ↦ ?_
          rw [← Finset.mem_antidiagonal.mp hij, pow_add]
          ring

@[simp]
lemma evalDiscHom_C {z : K} (hz : ‖z‖ < 1) (c : K) :
    evalDiscHom hz (discC c) = c := by
  change (∑' n : ℕ, coeff n (C c) * z ^ n) = c
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [coeff_C, hn]

@[simp]
lemma evalDiscHom_X {z : K} (hz : ‖z‖ < 1) :
    evalDiscHom hz (discX K) = z := by
  change (∑' n : ℕ, coeff n (X : K⟦X⟧) * z ^ n) = z
  rw [tsum_eq_single 1]
  · simp
  · intro n hn; simp [coeff_X, hn]

theorem norm_evalDiscHom_le (f : OpenUnitDiscSeries K) {z : K} (hz : ‖z‖ < 1)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hzr : ‖z‖ ≤ r) :
    ‖evalDiscHom hz f‖ ≤ discNorm f r := by
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (discNorm_nonneg f hr0 hr1)
    fun n ↦ ?_
  rw [norm_mul, norm_pow]
  calc ‖coeff n f.1‖ * ‖z‖ ^ n
      ≤ ‖coeff n f.1‖ * r ^ n :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) hzr n) (norm_nonneg _)
    _ ≤ discNorm f r := coeff_norm_mul_pow_le_discNorm f hr0 hr1 n

lemma summable_coeff_diff_of_summable_discNorm {F : ℕ → OpenUnitDiscSeries K}
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    (d : ℕ) :
    Summable fun n : ℕ ↦ coeff d (F (n + 1)).1 - coeff d (F n).1 := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hpow : (0 : ℝ) < (1 / 2 : ℝ) ^ d := pow_pos hr0 d
  refine Summable.of_norm ?_
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    ((hsum (1 / 2) hr0 hr1).mul_left (((1 / 2 : ℝ) ^ d)⁻¹))
  rw [← map_sub, inv_mul_eq_div, le_div_iff₀ hpow]
  exact coeff_norm_mul_pow_le_discNorm (F (n + 1) - F n) hr0 hr1 d

omit [CompleteSpace K] in
lemma discNorm_telescoping_le (F : ℕ → OpenUnitDiscSeries K)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N m : ℕ) :
    discNorm (F (N + m) - F N) r ≤
      ∑ k ∈ Finset.range m, discNorm (F (N + k + 1) - F (N + k)) r := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hsplit : F (N + (m + 1)) - F N =
          (F (N + m) - F N) + (F (N + m + 1) - F (N + m)) := by
        rw [Nat.add_assoc]; abel
      rw [hsplit, Finset.sum_range_succ]
      calc discNorm ((F (N + m) - F N) + (F (N + m + 1) - F (N + m))) r
          ≤ max (discNorm (F (N + m) - F N) r) (discNorm (F (N + m + 1) - F (N + m)) r) :=
            discNorm_add_le _ _ hr0 hr1
        _ ≤ (∑ k ∈ Finset.range m, discNorm (F (N + k + 1) - F (N + k)) r) +
              discNorm (F (N + m + 1) - F (N + m)) r := by
            have h1 : 0 ≤ discNorm (F (N + m + 1) - F (N + m)) r := discNorm_nonneg _ hr0 hr1
            have h2 : 0 ≤ ∑ k ∈ Finset.range m, discNorm (F (N + k + 1) - F (N + k)) r :=
              Finset.sum_nonneg fun k _ ↦ discNorm_nonneg _ hr0 hr1
            exact max_le (ih.trans (le_add_of_nonneg_right h1)) (le_add_of_nonneg_left h2)

/-- Limit in `OpenUnitDiscSeries K` of any sequence `F` with summable `discNorm` increments at
every radius `r ∈ (0, 1)`. -/
def discLimitOfSummableDiff (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r) :
    OpenUnitDiscSeries K :=
  ⟨PowerSeries.mk fun d : ℕ ↦
      coeff d (F 0).1 + ∑' n : ℕ, (coeff d (F (n + 1)).1 - coeff d (F n).1),
    isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun s hs0 hs1 ↦ by
      refine ⟨discNorm (F 0) s + ∑' n : ℕ, discNorm (F (n + 1) - F n) s, fun d ↦ ?_⟩
      rw [coeff_mk]
      have htend : Tendsto (fun m : ℕ ↦ coeff d (F m).1) atTop
          (nhds (coeff d (F 0).1 + ∑' n : ℕ, (coeff d (F (n + 1)).1 - coeff d (F n).1))) := by
        have hhas := (summable_coeff_diff_of_summable_discNorm hsum d).hasSum.tendsto_sum_nat
        have htel : ∀ m : ℕ,
            coeff d (F 0).1 + (∑ n ∈ Finset.range m, (coeff d (F (n + 1)).1 - coeff d (F n).1)) =
              coeff d (F m).1 := by
          intro m; induction m with
          | zero => simp
          | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; abel
        simpa only [htel] using (tendsto_const_nhds (x := coeff d (F 0).1)).add hhas
      refine le_of_tendsto' (htend.norm.mul_const (s ^ d)) fun m ↦ ?_
      have hsplit : coeff d (F m).1 = coeff d (F 0).1 + coeff d (F (0 + m) - F 0).1 := by
        simp [map_sub]
      rw [hsplit]
      calc ‖coeff d (F 0).1 + coeff d (F (0 + m) - F 0).1‖ * s ^ d
          ≤ (‖coeff d (F 0).1‖ + ‖coeff d (F (0 + m) - F 0).1‖) * s ^ d :=
            mul_le_mul_of_nonneg_right (norm_add_le _ _) (pow_nonneg hs0.le d)
        _ = ‖coeff d (F 0).1‖ * s ^ d + ‖coeff d (F (0 + m) - F 0).1‖ * s ^ d := add_mul _ _ _
        _ ≤ discNorm (F 0) s + discNorm (F (0 + m) - F 0) s :=
            add_le_add (coeff_norm_mul_pow_le_discNorm (F 0) hs0 hs1 d)
              (coeff_norm_mul_pow_le_discNorm _ hs0 hs1 d)
        _ ≤ discNorm (F 0) s + ∑ k ∈ Finset.range m, discNorm (F (k + 1) - F k) s := by
            gcongr; simpa using discNorm_telescoping_le F hs0 hs1 0 m
        _ ≤ discNorm (F 0) s + ∑' n : ℕ, discNorm (F (n + 1) - F n) s := by
            gcongr
            exact (hsum s hs0 hs1).sum_le_tsum (Finset.range m) fun k _ ↦
              discNorm_nonneg _ hs0 hs1⟩

lemma tendsto_coeff_discLimit (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    (d : ℕ) :
    Tendsto (fun m : ℕ ↦ coeff d (F m).1) atTop
      (nhds (coeff d (discLimitOfSummableDiff F hsum).1)) := by
  unfold discLimitOfSummableDiff
  rw [coeff_mk]
  have hhas := (summable_coeff_diff_of_summable_discNorm hsum d).hasSum.tendsto_sum_nat
  have htel : ∀ m : ℕ,
      coeff d (F 0).1 + (∑ n ∈ Finset.range m, (coeff d (F (n + 1)).1 - coeff d (F n).1)) =
        coeff d (F m).1 := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ← add_assoc, ih]; abel
  simpa only [htel] using (tendsto_const_nhds (x := coeff d (F 0).1)).add hhas

lemma discNorm_discLimit_sub_le_tsum (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    discNorm (discLimitOfSummableDiff F hsum - F N) r ≤
      ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r := by
  have htail_sum : Summable fun k : ℕ ↦ discNorm (F (N + k + 1) - F (N + k)) r := by
    have heq : (fun k : ℕ ↦ discNorm (F (N + k + 1) - F (N + k)) r) =
        fun k : ℕ ↦ discNorm (F (k + N + 1) - F (k + N)) r := by
      ext k; rw [Nat.add_comm N k]
    rw [heq]; exact (summable_nat_add_iff N).mpr (hsum r hr0 hr1)
  have hB0 : 0 ≤ ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r :=
    tsum_nonneg fun k ↦ discNorm_nonneg _ hr0 hr1
  refine (discNorm_le_iff _ hr0 hr1 hB0).mpr fun d ↦ ?_
  change ‖coeff d ((discLimitOfSummableDiff F hsum).1 - (F N).1)‖ * r ^ d ≤ _
  rw [map_sub]
  have hshift : Tendsto (fun m : ℕ ↦ coeff d (F (N + m)).1) atTop
      (nhds (coeff d (discLimitOfSummableDiff F hsum).1)) := by
    simpa only [Function.comp_def, Nat.add_comm _ N] using
      (tendsto_coeff_discLimit F hsum d).comp (tendsto_add_atTop_nat N)
  refine le_of_tendsto' ((hshift.sub tendsto_const_nhds).norm.mul_const (r ^ d)) fun m ↦ ?_
  have hsub_m : coeff d (F (N + m)).1 - coeff d (F N).1 = coeff d (F (N + m) - F N).1 := by
    change coeff d (F (N + m)).1 - coeff d (F N).1 = coeff d ((F (N + m)).1 - (F N).1)
    rw [map_sub]
  calc ‖coeff d (F (N + m)).1 - coeff d (F N).1‖ * r ^ d
      = ‖coeff d (F (N + m) - F N).1‖ * r ^ d := by rw [hsub_m]
    _ ≤ discNorm (F (N + m) - F N) r := coeff_norm_mul_pow_le_discNorm _ hr0 hr1 d
    _ ≤ ∑ k ∈ Finset.range m, discNorm (F (N + k + 1) - F (N + k)) r :=
        discNorm_telescoping_le F hr0 hr1 N m
    _ ≤ ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r :=
        htail_sum.sum_le_tsum (Finset.range m) fun k _ ↦ discNorm_nonneg _ hr0 hr1

lemma tendsto_discNorm_discLimit (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ ↦ discNorm (discLimitOfSummableDiff F hsum - F N) r) atTop (nhds 0) := by
  have htail_zero :
      Tendsto (fun N : ℕ ↦ ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r) atTop (nhds 0) := by
    have h1 := tendsto_sum_nat_add (fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    have h2 : ∀ N : ℕ,
        (∑' k : ℕ, discNorm (F (k + N + 1) - F (k + N)) r) =
          ∑' k : ℕ, discNorm (F (N + k + 1) - F (N + k)) r := by
      intro N; congr 1; ext k; rw [Nat.add_comm k N]
    simpa only [h2] using h1
  exact squeeze_zero (fun N ↦ discNorm_nonneg _ hr0 hr1)
    (discNorm_discLimit_sub_le_tsum F hsum hr0 hr1) htail_zero

lemma tendsto_evalDisc_discLimit (F : ℕ → OpenUnitDiscSeries K)
    (hsum : ∀ r : ℝ, 0 < r → r < 1 → Summable fun n : ℕ ↦ discNorm (F (n + 1) - F n) r)
    {z : K} (hz : ‖z‖ < 1) :
    Tendsto (fun N : ℕ ↦ evalDiscHom hz (F N)) atTop
      (nhds (evalDiscHom hz (discLimitOfSummableDiff F hsum))) := by
  let r : ℝ := (‖z‖ + 1) / 2
  have hr0 : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hzr : ‖z‖ ≤ r := by dsimp [r]; linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun N ↦ ?_)
    (tendsto_discNorm_discLimit F hsum hr0 hr1)
  rw [← norm_neg, neg_sub, ← map_sub]
  exact norm_evalDiscHom_le _ hz hr0 hr1 hzr

omit [CompleteSpace K] in
/-- Two `OpenUnitDiscSeries K` elements are equal whenever their `discNorm` difference vanishes at
some radius `r ∈ (0, 1)`. -/
lemma eq_of_tendsto_discNorm_sub_zero {f g : OpenUnitDiscSeries K}
    {F : ℕ → OpenUnitDiscSeries K} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf : Tendsto (fun N : ℕ ↦ discNorm (f - F N) r) atTop (nhds 0))
    (hg : Tendsto (fun N : ℕ ↦ discNorm (g - F N) r) atTop (nhds 0)) :
    f = g := by
  suffices h0 : discNorm (f - g) r = 0 by
    exact sub_eq_zero.mp ((discNorm_eq_zero_iff (f - g) hr0 hr1).mp h0)
  apply le_antisymm _ (discNorm_nonneg (f - g) hr0 hr1)
  have htend : Tendsto (fun N : ℕ ↦ max (discNorm (f - F N) r) (discNorm (g - F N) r))
      atTop (nhds 0) := by
    simpa using hf.max hg
  refine ge_of_tendsto' htend fun N ↦ ?_
  have hsplit : f - g = (f - F N) - (g - F N) := by abel
  rw [hsplit]
  exact discNorm_sub_le (f - F N) (g - F N) hr0 hr1

end CompleteEvalAndLimit

end DiscNormAndLimits


/-! ## Section 3: Ultrametric Cast Bounds, Mahler Substitution `X ↦ (1 + X)^p - 1`,
    Normalized Logarithm Matrix `S_a(X)`, Pollack Half-Logarithms `s₁, s₂`, and `log_p(1 + X)` -/

section UltrametricArithmeticAndMahler

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma norm_natCast_le_one_ultra (m : ℕ) : ‖(m : K)‖ ≤ 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Nat.cast_succ]
      exact (IsUltrametricDist.norm_add_le_max (m : K) 1).trans (by simpa using ih)

lemma norm_intCast_le_one_ultra (z : ℤ) : ‖(z : K)‖ ≤ 1 := by
  rcases Int.eq_nat_or_neg z with ⟨m, rfl | rfl⟩
  · simpa using norm_natCast_le_one_ultra (K := K) m
  · simpa using norm_natCast_le_one_ultra (K := K) m

lemma norm_natCast_le_inv_of_dvd {p m : ℕ} (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (hdvd : p ∣ m) : ‖(m : K)‖ ≤ (p : ℝ)⁻¹ := by
  rcases hdvd with ⟨q, rfl⟩
  rw [Nat.cast_mul, norm_mul, hp_norm]
  have hp0 : 0 ≤ (p : ℝ)⁻¹ := by positivity
  calc (p : ℝ)⁻¹ * ‖(q : K)‖ ≤ (p : ℝ)⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left (norm_natCast_le_one_ultra q) hp0
    _ = (p : ℝ)⁻¹ := mul_one _

/-- In any ultrametric normed field `K` with `‖(p : K)‖ = p⁻¹` (`p` prime), every positive natural
number `n ≥ 1` satisfies `(n : ℝ)⁻¹ ≤ ‖(n : K)‖`. -/
lemma inv_le_norm_natCast_of_prime_norm {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    ∀ {n : ℕ}, 1 ≤ n → (n : ℝ)⁻¹ ≤ ‖(n : K)‖ := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro hn1
      by_cases hdvd : p ∣ n
      · rcases hdvd with ⟨m, rfl⟩
        have hm1 : 1 ≤ m := by
          rcases eq_or_ne m 0 with rfl | hm0
          · simp at hn1
          · exact Nat.pos_of_ne_zero hm0
        have hm_lt : m < p * m := by
          have hp2 := hp.two_le
          nlinarith
        push_cast
        rw [norm_mul, hp_norm, mul_inv]
        exact mul_le_mul_of_nonneg_left (ih m hm_lt hm1) (inv_nonneg.mpr hp_pos.le)
      · have hcop : Nat.Coprime p n := hp.coprime_iff_not_dvd.mpr hdvd
        have hbez : (1 : ℤ) = (p : ℤ) * Nat.gcdA p n + (n : ℤ) * Nat.gcdB p n := by
          have h := Nat.gcd_eq_gcd_ab p n
          rw [hcop.gcd_eq_one, Nat.cast_one] at h
          exact h
        have h1_le : (1 : ℝ) ≤ ‖(n : K)‖ := by
          have hcast : (1 : K) = (p : K) * (Nat.gcdA p n : K) + (n : K) * (Nat.gcdB p n : K) := by
            have hc := congrArg (Int.cast (R := K)) hbez
            push_cast at hc
            exact hc
          have hle : (1 : ℝ) ≤ max ((p : ℝ)⁻¹ * 1) (‖(n : K)‖ * 1) := by
            calc (1 : ℝ) = ‖(1 : K)‖ := norm_one.symm
              _ = ‖(p : K) * (Nat.gcdA p n : K) + (n : K) * (Nat.gcdB p n : K)‖ := by rw [← hcast]
              _ ≤ max ‖(p : K) * (Nat.gcdA p n : K)‖ ‖(n : K) * (Nat.gcdB p n : K)‖ :=
                  IsUltrametricDist.norm_add_le_max _ _
              _ ≤ max ((p : ℝ)⁻¹ * 1) (‖(n : K)‖ * 1) := by
                  rw [norm_mul, norm_mul, hp_norm]
                  exact max_le_max
                    (mul_le_mul_of_nonneg_left (norm_intCast_le_one_ultra _) (by positivity))
                    (mul_le_mul_of_nonneg_left (norm_intCast_le_one_ultra _) (norm_nonneg _))
          simp only [mul_one] at hle
          rcases le_max_iff.mp hle with hbad | hok
          · linarith
          · exact hok
        have hn_inv_le : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn1)
        exact hn_inv_le.trans h1_le

lemma norm_finsum_le_of_forall_le {ι : Type*} {f : ι → K} {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i : ι, ‖f i‖ ≤ B) :
    ‖finsum f‖ ≤ B := by
  classical
  by_cases hfin : f.HasFiniteSupport
  · rw [finsum_eq_sum f hfin]
    exact IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hB0 fun i _ ↦ hB i
  · rw [finsum_of_infinite_support hfin, norm_zero]
    exact hB0

/-- Formal Mahler substitution series `(1 + X)^p - 1 ∈ K⟦X⟧`. -/
def mahlerArg (K : Type*) [CommRing K] (p : ℕ) : K⟦X⟧ :=
  (1 + X) ^ p - 1

lemma constantCoeff_mahlerArg (K : Type*) [CommRing K] (p : ℕ) :
    constantCoeff (mahlerArg K p) = 0 := by
  unfold mahlerArg
  simp

lemma hasSubst_mahlerArg (K : Type*) [CommRing K] (p : ℕ) :
    HasSubst (mahlerArg K p) :=
  HasSubst.of_constantCoeff_zero' (constantCoeff_mahlerArg K p)

/-- `(1 + X)^{p^k} - 1 ∈ OpenUnitDiscSeries K`. -/
def discOmega (p k : ℕ) : OpenUnitDiscSeries K :=
  (1 + discX K) ^ (p ^ k) - 1

@[simp]
lemma coe_discOmega_one (p : ℕ) :
    ((discOmega (K := K) p 1 : OpenUnitDiscSeries K) : K⟦X⟧) = mahlerArg K p := by
  unfold discOmega mahlerArg
  simp

lemma discOmega_succ {p : ℕ} (k : ℕ) :
    discOmega (K := K) p (k + 1) = (1 + discOmega p k) ^ p - 1 := by
  unfold discOmega
  rw [add_sub_cancel, pow_succ, pow_mul]

lemma discNorm_discOmega_zero (p : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discOmega (K := K) p 0) r = r := by
  unfold discOmega
  rw [pow_zero, pow_one, add_sub_cancel_left, discNorm_X hr0 hr1]

lemma discNorm_one_add_X {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (1 + discX K) r ≤ 1 := by
  calc discNorm (1 + discX K) r
      ≤ max (discNorm (1 : OpenUnitDiscSeries K) r) (discNorm (discX K) r) :=
        discNorm_add_le _ _ hr0 hr1
    _ = max 1 r := by rw [discNorm_one hr0 hr1, discNorm_X hr0 hr1]
    _ = 1 := max_eq_left hr1.le

lemma discNorm_discOmega_le_r (p k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discOmega (K := K) p k) r ≤ r := by
  induction k with
  | zero => rw [discNorm_discOmega_zero p hr0 hr1]
  | succ k ih =>
      rw [discOmega_succ]
      rcases eq_or_ne p 0 with rfl | hp0
      · simp [hr0.le]
      · have hexp : (1 + discOmega (K := K) p k) ^ p - 1 =
            ∑ j ∈ (Finset.range (p + 1)).erase 0,
              discC (p.choose j : K) * (discOmega p k) ^ j := by
          rw [add_comm (1 : OpenUnitDiscSeries K), add_pow]
          simp only [one_pow, mul_one]
          have h0_mem : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
          rw [← Finset.add_sum_erase _ _ h0_mem]
          simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_left]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_comm]; rfl
        rw [hexp]
        refine discNorm_sum_le _ _ hr0 hr1 hr0.le fun j hj ↦ ?_
        rcases Finset.mem_erase.mp hj with ⟨hj0, _⟩
        have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
        calc discNorm (discC (p.choose j : K) * (discOmega p k) ^ j) r
            ≤ discNorm (discC (p.choose j : K)) r * discNorm ((discOmega p k) ^ j) r :=
              discNorm_mul_le _ _ hr0 hr1
          _ ≤ 1 * (discNorm (discOmega p k) r) ^ j := by
              rw [discNorm_C _ hr0 hr1]
              exact mul_le_mul (norm_natCast_le_one_ultra _)
                (discNorm_pow_le _ j hr0 hr1) (discNorm_nonneg _ hr0 hr1) zero_le_one
          _ ≤ r ^ j := by
              rw [one_mul]
              exact pow_le_pow_left₀ (discNorm_nonneg _ hr0 hr1) ih j
          _ ≤ r ^ 1 := pow_le_pow_of_le_one hr0.le hr1.le hj1
          _ = r := pow_one r

lemma norm_coeff_mahlerArg_pow_le_one (p d e : ℕ) :
    ‖coeff e ((mahlerArg K p) ^ d)‖ ≤ 1 := by
  have h1 : ∀ m : ℕ, ‖coeff m (mahlerArg K p)‖ ≤ 1 := by
    intro m
    have hexp : mahlerArg K p =
        ∑ j ∈ (Finset.range (p + 1)).erase 0, C (p.choose j : K) * X ^ j := by
      unfold mahlerArg
      rw [add_comm (1 : K⟦X⟧), add_pow]
      simp only [one_pow, mul_one]
      have h0_mem : (0 : ℕ) ∈ Finset.range (p + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ p)
      rw [← Finset.add_sum_erase _ _ h0_mem]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm, ← map_natCast C (p.choose j)]
    rw [hexp, map_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun j _ ↦ ?_
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs <;> simp [norm_natCast_le_one_ultra]
  induction d generalizing e with
  | zero =>
      rw [pow_zero]
      rcases eq_or_ne e 0 with rfl | he
      · simp [coeff_one]
      · simp [coeff_one, he]
  | succ d ih =>
      rw [pow_succ, coeff_mul]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one fun ij _ ↦ ?_
      rw [norm_mul]
      calc ‖coeff ij.1 ((mahlerArg K p) ^ d)‖ * ‖coeff ij.2 (mahlerArg K p)‖
          ≤ 1 * 1 := mul_le_mul (ih ij.1) (h1 ij.2) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1

lemma isBoundedPowerSeries_subst_mahlerArg (p : ℕ) {f : K⟦X⟧}
    (hf : IsBoundedPowerSeries K f) :
    IsBoundedPowerSeries K (f.subst (mahlerArg K p)) := by
  rcases hf with ⟨B, hB⟩
  let M := max B 0
  have hM0 : 0 ≤ M := le_max_right B 0
  refine ⟨M, fun e ↦ ?_⟩
  rw [coeff_subst' (hasSubst_mahlerArg K p)]
  refine norm_finsum_le_of_forall_le hM0 fun d ↦ ?_
  rw [smul_eq_mul, norm_mul]
  calc ‖coeff d f‖ * ‖coeff e ((mahlerArg K p) ^ d)‖
      ≤ M * 1 := mul_le_mul ((hB d).trans (le_max_left B 0))
          (norm_coeff_mahlerArg_pow_le_one p d e) (norm_nonneg _) hM0
    _ = M := mul_one M

lemma coeff_subst_mahlerArg_norm_mul_pow_le (p : ℕ) (f : OpenUnitDiscSeries K)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (e : ℕ) :
    ‖coeff e (f.1.subst (mahlerArg K p))‖ * r ^ e ≤ discNorm f r := by
  have hr_pos : 0 < r ^ e := pow_pos hr0 e
  rw [coeff_subst' (hasSubst_mahlerArg K p), ← le_div_iff₀ hr_pos]
  refine norm_finsum_le_of_forall_le
    (div_nonneg (discNorm_nonneg f hr0 hr1) hr_pos.le) fun d ↦ ?_
  rw [le_div_iff₀ hr_pos, smul_eq_mul, norm_mul, mul_assoc]
  have hu_pow : ‖coeff e ((mahlerArg K p) ^ d)‖ * r ^ e ≤ r ^ d := by
    have hcoe : ((mahlerArg K p) ^ d : K⟦X⟧) = ((discOmega (K := K) p 1) ^ d).1 := by
      simp [coe_discOmega_one]
    rw [hcoe]
    calc ‖coeff e (((discOmega (K := K) p 1) ^ d).1)‖ * r ^ e
        ≤ discNorm ((discOmega (K := K) p 1) ^ d) r :=
          coeff_norm_mul_pow_le_discNorm _ hr0 hr1 e
      _ ≤ (discNorm (discOmega (K := K) p 1) r) ^ d := discNorm_pow_le _ d hr0 hr1
      _ ≤ r ^ d := pow_le_pow_left₀ (discNorm_nonneg _ hr0 hr1)
          (discNorm_discOmega_le_r p 1 hr0 hr1) d
  calc ‖coeff d f.1‖ * (‖coeff e ((mahlerArg K p) ^ d)‖ * r ^ e)
      ≤ ‖coeff d f.1‖ * r ^ d := mul_le_mul_of_nonneg_left hu_pow (norm_nonneg _)
    _ ≤ discNorm f r := coeff_norm_mul_pow_le_discNorm f hr0 hr1 d

lemma subst_C_mahlerArg {R : Type*} [CommRing R] (p : ℕ) (c : R) :
    (C c : R⟦X⟧).subst (mahlerArg R p) = C c := by
  ext n
  rw [coeff_subst' (hasSubst_mahlerArg R p), finsum_eq_single _ 0]
  · simp [coeff_C]
  · intro d hd; simp [coeff_C, hd]

lemma subst_one_mahlerArg {R : Type*} [CommRing R] (p : ℕ) :
    (1 : R⟦X⟧).subst (mahlerArg R p) = 1 := by
  simpa using subst_C_mahlerArg (R := R) p 1

lemma subst_zero_mahlerArg {R : Type*} [CommRing R] (p : ℕ) :
    (0 : R⟦X⟧).subst (mahlerArg R p) = 0 := by
  simpa using subst_C_mahlerArg (R := R) p 0

/-- Mahler substitution endomorphism `φ_p : OpenUnitDiscSeries K →ₐ[K] OpenUnitDiscSeries K`
sending `f(X) ↦ f((1 + X)^p - 1)`. -/
def mahlerSubstDisc (K : Type*) [NormedField K] [IsUltrametricDist K] (p : ℕ) :
    OpenUnitDiscSeries K →ₐ[K] OpenUnitDiscSeries K where
  toFun f := ⟨f.1.subst (mahlerArg K p),
    isOpenUnitDiscConvergent_of_bdd_at_all_radii K fun s hs0 hs1 ↦
      ⟨discNorm f s, coeff_subst_mahlerArg_norm_mul_pow_le p f hs0 hs1⟩⟩
  map_one' := Subtype.ext (subst_one_mahlerArg p)
  map_mul' f g := Subtype.ext (subst_mul (hasSubst_mahlerArg K p) f.1 g.1)
  map_zero' := Subtype.ext (subst_zero_mahlerArg p)
  map_add' f g := Subtype.ext (subst_add (hasSubst_mahlerArg K p) f.1 g.1)
  commutes' c := Subtype.ext (subst_C_mahlerArg p c)

/-- Mahler substitution endomorphism on `BoundedPowerSeries K`, preserving coefficient
boundedness. -/
def mahlerSubstBdd (K : Type*) [NormedField K] [IsUltrametricDist K] (p : ℕ) :
    BoundedPowerSeries K →ₐ[K] BoundedPowerSeries K where
  toFun f := ⟨f.1.subst (mahlerArg K p), isBoundedPowerSeries_subst_mahlerArg p f.2⟩
  map_one' := Subtype.ext (subst_one_mahlerArg p)
  map_mul' f g := Subtype.ext (subst_mul (hasSubst_mahlerArg K p) f.1 g.1)
  map_zero' := Subtype.ext (subst_zero_mahlerArg p)
  map_add' f g := Subtype.ext (subst_add (hasSubst_mahlerArg K p) f.1 g.1)
  commutes' c := Subtype.ext (subst_C_mahlerArg p c)

@[simp]
lemma coe_mahlerSubstDisc (p : ℕ) (f : OpenUnitDiscSeries K) :
    ((mahlerSubstDisc K p f : OpenUnitDiscSeries K) : K⟦X⟧) = f.1.subst (mahlerArg K p) := rfl

@[simp]
lemma mahlerSubstDisc_X (p : ℕ) :
    mahlerSubstDisc K p (discX K) = (1 + discX K) ^ p - 1 := by
  apply Subtype.ext
  change (X : K⟦X⟧).subst (mahlerArg K p) = (1 + X) ^ p - 1
  rw [subst_X (hasSubst_mahlerArg K p)]
  rfl

@[simp]
lemma mahlerSubstDisc_C (p : ℕ) (c : K) :
    mahlerSubstDisc K p (discC c) = discC c :=
  (mahlerSubstDisc K p).commutes c

lemma discNorm_mahlerSubstDisc_le (p : ℕ) (f : OpenUnitDiscSeries K)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (mahlerSubstDisc K p f) r ≤ discNorm f r :=
  (discNorm_le_iff _ hr0 hr1 (discNorm_nonneg f hr0 hr1)).mpr
    (coeff_subst_mahlerArg_norm_mul_pow_le p f hr0 hr1)

lemma boundedToOpenDisc_mahlerSubstBdd (p : ℕ) (f : BoundedPowerSeries K) :
    boundedToOpenDiscAlgHom K (mahlerSubstBdd K p f) =
      mahlerSubstDisc K p (boundedToOpenDiscAlgHom K f) := rfl

end UltrametricArithmeticAndMahler

section NormLogMatrixAndHalfLogs

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

/-- Cyclotomic step polynomial `F_{k+1}(1 + X) = ∑_{h < p} (1 + X)^{p^k h} ∈ OpenUnitDiscSeries K`. -/
def phiStepDisc (p k : ℕ) : OpenUnitDiscSeries K :=
  ∑ h ∈ Finset.range p, (1 + discX K) ^ (p ^ k * h)

/-- Column-coordinate step matrix `C_{k+1}(X) = [[a, 1], [-F_{k+1}(1 + X), 0]]`. -/
def colStepDisc (p : ℕ) (a : ℤ) (k : ℕ) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  !![discC (a : K), 1; -phiStepDisc p k, 0]

/-- Column-coordinate constant specialization matrix `C_a = [[a, 1], [-p, 0]]`. -/
def colConstMatrix (K : Type*) [Field K] (p : ℕ) (a : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  !![(a : K), 1; -(p : K), 0]

/-- Explicit inverse `C_a⁻¹ = p⁻¹ [[0, -1], [p, a]]`. -/
def colConstMatrixInv (K : Type*) [Field K] (p : ℕ) (a : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  (p : K)⁻¹ • !![(0 : K), -1; (p : K), (a : K)]

/-- Finite column-coordinate product `C_1(X) ⋯ C_n(X) ∈ M₂(OpenUnitDiscSeries K)`. -/
def colHnDisc (p : ℕ) (a : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K)
  | 0 => 1
  | n + 1 => colHnDisc p a n * colStepDisc p a n

/-- Normalized finite approximation `S_{a, n}(X) = C_1(X) ⋯ C_n(X) C_a^{-n}`. -/
def normLogApprox (K : Type*) [NormedField K] [IsUltrametricDist K]
    (p : ℕ) (a : ℤ) (n : ℕ) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  colHnDisc p a n * ((colConstMatrixInv K p a) ^ n).map discC

/-- Sprung's row/sign-alignment matrix `Y_a = [[0, 1], [-1, -a]]`
([Sprung 2012, Notation 3.7](https://arxiv.org/pdf/0903.3419#page=9)). -/
def sprungYtilde (K : Type*) [Field K] (a : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  !![(0 : K), 1; -1, -(a : K)]

/-- Sprung's uncompleted step matrix `A_{k+1}(X) = [[a, F_{k+1}(1 + X)], [-1, 0]]`. -/
def sprungStepDisc (p : ℕ) (a : ℤ) (k : ℕ) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  !![discC (a : K), phiStepDisc p k; -1, 0]

/-- Explicit inverse `A_a⁻¹ = p⁻¹ [[0, -p], [1, a]]` of Sprung's constant matrix `A_a = [[a, p], [-1, 0]]`. -/
def sprungConstMatrixInv (K : Type*) [Field K] (p : ℕ) (a : ℤ) : Matrix (Fin 2) (Fin 2) K :=
  (p : K)⁻¹ • !![(0 : K), -(p : K); 1, (a : K)]

/-- Sprung's finite zero-finding matrix `H_n(X) = Y_a A_1(X) ⋯ A_n(X)`. -/
def sprungHnDisc (p : ℕ) (a : ℤ) : ℕ → Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K)
  | 0 => (sprungYtilde K a).map discC
  | n + 1 => sprungHnDisc p a n * sprungStepDisc p a n

/-- Exponent offset `c(p)` (`c(2) = 2`, `c(p) = 1` for `p ≠ 2`,
[Sprung 2012, Definition 6.8](https://arxiv.org/pdf/0903.3419#page=16)). -/
def sprungCExp (p : ℕ) : ℕ :=
  if p = 2 then 2 else 1

lemma matrix_map_ringHom_mul {R₁ R₂ F : Type*} [Semiring R₁] [Semiring R₂]
    [FunLike F R₁ R₂] [RingHomClass F R₁ R₂]
    (φ : F) (M N : Matrix (Fin 2) (Fin 2) R₁) :
    (M * N).map φ = M.map φ * N.map φ := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]

lemma matrix_map_discC_mul (A B : Matrix (Fin 2) (Fin 2) K) :
    (A * B).map (discC (K := K)) = A.map discC * B.map discC :=
  matrix_map_ringHom_mul (algebraMap K (OpenUnitDiscSeries K)) A B

lemma matrix_map_discC_one :
    (1 : Matrix (Fin 2) (Fin 2) K).map (discC (K := K)) = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

omit [IsUltrametricDist K] in
lemma colConstMatrix_mul_inv [CharZero K] {p : ℕ} (hp : p ≠ 0) (a : ℤ) :
    colConstMatrix K p a * colConstMatrixInv K p a = 1 := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [colConstMatrix, colConstMatrixInv, hpK]; try ring)

omit [IsUltrametricDist K] in
lemma inv_mul_colConstMatrix [CharZero K] {p : ℕ} (hp : p ≠ 0) (a : ℤ) :
    colConstMatrixInv K p a * colConstMatrix K p a = 1 := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [colConstMatrix, colConstMatrixInv, hpK]; try (field_simp [hpK]; ring))

lemma discX_mul_phiStepDisc_zero (p : ℕ) :
    discX K * phiStepDisc p 0 = (1 + discX K) ^ p - 1 := by
  unfold phiStepDisc
  simp only [pow_zero, one_mul]
  have hgeom := geom_sum_mul (1 + discX K) p
  have hsub : (1 + discX K) - 1 = discX K := by abel
  rw [hsub] at hgeom
  rw [mul_comm]
  exact hgeom

lemma mahlerSubstDisc_phiStepDisc (p k : ℕ) :
    mahlerSubstDisc K p (phiStepDisc p k) = phiStepDisc p (k + 1) := by
  unfold phiStepDisc
  rw [map_sum]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [map_pow, map_add, map_one, mahlerSubstDisc_X, add_sub_cancel, ← pow_mul, pow_succ', mul_assoc]

lemma mahlerSubstDisc_colStepDisc (p : ℕ) (a : ℤ) (k : ℕ) :
    (colStepDisc (K := K) p a k).map (mahlerSubstDisc K p) = colStepDisc p a (k + 1) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [colStepDisc, mahlerSubstDisc_phiStepDisc]

lemma discNorm_phiStepDisc_le_one (p k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (phiStepDisc (K := K) p k) r ≤ 1 := by
  unfold phiStepDisc
  refine discNorm_sum_le _ _ hr0 hr1 zero_le_one fun h _ ↦ ?_
  calc discNorm ((1 + discX K) ^ (p ^ k * h)) r
      ≤ (discNorm (1 + discX K) r) ^ (p ^ k * h) := discNorm_pow_le _ _ hr0 hr1
    _ ≤ 1 ^ (p ^ k * h) := pow_le_pow_left₀ (discNorm_nonneg _ hr0 hr1)
        (discNorm_one_add_X hr0 hr1) _
    _ = 1 := one_pow _

lemma discNorm_colStepDisc_le_one (p : ℕ) (a : ℤ) (k : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i₁ i₂ : Fin 2) :
    discNorm (colStepDisc (K := K) p a k i₁ i₂) r ≤ 1 := by
  fin_cases i₁ <;> fin_cases i₂
  · change discNorm (discC (a : K)) r ≤ 1
    rw [discNorm_C _ hr0 hr1]; exact norm_intCast_le_one_ultra a
  · change discNorm (1 : OpenUnitDiscSeries K) r ≤ 1
    rw [discNorm_one hr0 hr1]
  · change discNorm (-phiStepDisc p k) r ≤ 1
    rw [discNorm_neg]; exact discNorm_phiStepDisc_le_one p k hr0 hr1
  · change discNorm (0 : OpenUnitDiscSeries K) r ≤ 1
    rw [discNorm_zero]; exact zero_le_one

lemma discNorm_colHnDisc_le_one (p : ℕ) (a : ℤ) (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i₁ i₂ : Fin 2) :
    discNorm (colHnDisc (K := K) p a n i₁ i₂) r ≤ 1 := by
  induction n generalizing i₁ i₂ with
  | zero =>
      fin_cases i₁ <;> fin_cases i₂ <;>
        simp [colHnDisc, discNorm_one hr0 hr1]
  | succ n ih =>
      change discNorm (∑ k : Fin 2, colHnDisc p a n i₁ k * colStepDisc p a n k i₂) r ≤ 1
      refine discNorm_sum_le _ _ hr0 hr1 zero_le_one fun k _ ↦ ?_
      calc discNorm (colHnDisc p a n i₁ k * colStepDisc p a n k i₂) r
          ≤ discNorm (colHnDisc p a n i₁ k) r * discNorm (colStepDisc p a n k i₂) r :=
            discNorm_mul_le _ _ hr0 hr1
        _ ≤ 1 * 1 := mul_le_mul (ih i₁ k) (discNorm_colStepDisc_le_one p a n hr0 hr1 k i₂)
            (discNorm_nonneg _ hr0 hr1) zero_le_one
        _ = 1 := one_mul 1

lemma norm_colConstMatrixInv_pow_le {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) :
    ∀ (n : ℕ) (i j : Fin 2),
      ‖((colConstMatrixInv K p a ^ n) i j)‖ ≤ (p : ℝ) ^ ((n + 1) / 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.pos
  have hpK_ne : (p : K) ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hp_norm; exact (inv_pos.mpr hp_pos).ne hp_norm
  have hnorm_pinv : ‖(p : K)⁻¹‖ = (p : ℝ) := by rw [norm_inv, hp_norm, inv_inv]
  rcases ha with ⟨b, rfl⟩
  have h1 : ∀ i j : Fin 2, ‖colConstMatrixInv K p ((p : ℤ) * b) i j‖ ≤ (p : ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, colConstMatrixInv, Matrix.smul_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul]
    · simp [hp_pos.le]
    · rw [mul_neg, mul_one, norm_neg, hnorm_pinv]
    · rw [inv_mul_cancel₀ hpK_ne, norm_one]; exact hp_ge1
    · push_cast; rw [inv_mul_cancel_left₀ hpK_ne]; exact (norm_intCast_le_one_ultra b).trans hp_ge1
  have h2 : ∀ i j : Fin 2, ‖((colConstMatrixInv K p ((p : ℤ) * b) ^ 2) i j)‖ ≤ (p : ℝ) := by
    intro i j
    rw [sq]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, colConstMatrixInv, Matrix.mul_apply,
        Fin.sum_univ_two, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
    · have : (p : K)⁻¹ * 0 * ((p : K)⁻¹ * 0) + (p : K)⁻¹ * (-1) * ((p : K)⁻¹ * (p : K)) =
          -(p : K)⁻¹ := by field_simp [hpK_ne]; ring
      rw [this, norm_neg, hnorm_pinv]
    · have : (p : K)⁻¹ * 0 * ((p : K)⁻¹ * (-1)) +
          (p : K)⁻¹ * (-1) * ((p : K)⁻¹ * (((p : ℤ) * b : ℤ) : K)) = -(p : K)⁻¹ * (b : K) := by
        push_cast; field_simp [hpK_ne]; ring
      rw [this, norm_mul, norm_neg, hnorm_pinv]
      exact mul_le_of_le_one_right hp_pos.le (norm_intCast_le_one_ultra b)
    · have : (p : K)⁻¹ * (p : K) * ((p : K)⁻¹ * 0) +
          (p : K)⁻¹ * (((p : ℤ) * b : ℤ) : K) * ((p : K)⁻¹ * (p : K)) = (b : K) := by
        push_cast; field_simp [hpK_ne]; ring
      rw [this]; exact (norm_intCast_le_one_ultra b).trans hp_ge1
    · have : (p : K)⁻¹ * (p : K) * ((p : K)⁻¹ * (-1)) +
          (p : K)⁻¹ * (((p : ℤ) * b : ℤ) : K) * ((p : K)⁻¹ * (((p : ℤ) * b : ℤ) : K)) =
            (p : K)⁻¹ * (((p : ℤ) * b ^ 2 - 1 : ℤ) : K) := by
        push_cast; field_simp [hpK_ne]; ring
      rw [this, norm_mul, hnorm_pinv]
      exact mul_le_of_le_one_right hp_pos.le (norm_intCast_le_one_ultra _)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | _ | m
      · intro i j; fin_cases i <;> fin_cases j <;> simp
      · intro i j; simpa using h1 i j
      · intro i j
        rw [pow_add _ m 2, Matrix.mul_apply]
        have hdiv : (m + 2 + 1) / 2 = (m + 1) / 2 + 1 := by omega
        rw [hdiv, pow_succ]
        have hp_pow0 : (0 : ℝ) ≤ (p : ℝ) ^ ((m + 1) / 2) * (p : ℝ) :=
          mul_nonneg (pow_nonneg hp_pos.le _) hp_pos.le
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hp_pow0 fun k _ ↦ ?_
        rw [norm_mul]
        exact mul_le_mul (ih m (by omega) i k) (h2 k j) (norm_nonneg _)
          (pow_nonneg hp_pos.le ((m + 1) / 2))

lemma discNorm_discOmega_succ_le {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discOmega (K := K) p (k + 1)) r ≤
      max ((p : ℝ)⁻¹ * discNorm (discOmega (K := K) p k) r)
        ((discNorm (discOmega (K := K) p k) r) ^ p) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hu_le_r : discNorm (discOmega (K := K) p k) r ≤ r := discNorm_discOmega_le_r p k hr0 hr1
  have hu0 : 0 ≤ discNorm (discOmega (K := K) p k) r :=
    discNorm_nonneg (discOmega (K := K) p k) hr0 hr1
  have hexp : discOmega (K := K) p (k + 1) =
      (discOmega p k) ^ p +
        ∑ j ∈ (Finset.range p).erase 0, discC (p.choose j : K) * (discOmega p k) ^ j := by
    rw [discOmega_succ, add_comm (1 : OpenUnitDiscSeries K), add_pow]
    simp only [one_pow, mul_one]
    rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one]
    have h0_mem : (0 : ℕ) ∈ Finset.range p := Finset.mem_range.mpr hp.pos
    rw [← Finset.add_sum_erase _ _ h0_mem]
    simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one]
    have hcomm : (∑ j ∈ (Finset.range p).erase 0,
        (discOmega (K := K) p k) ^ j * (p.choose j : OpenUnitDiscSeries K)) =
          ∑ j ∈ (Finset.range p).erase 0, discC (p.choose j : K) * (discOmega p k) ^ j := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [mul_comm]; simp [discC]
    rw [hcomm]; abel
  rw [hexp]
  refine (discNorm_add_le ((discOmega (K := K) p k) ^ p)
    (∑ j ∈ (Finset.range p).erase 0, discC (p.choose j : K) * (discOmega p k) ^ j) hr0 hr1).trans ?_
  rw [max_comm]
  refine max_le_max ?_ (discNorm_pow_le _ p hr0 hr1)
  refine discNorm_sum_le _ _ hr0 hr1 (mul_nonneg hp_inv_pos.le hu0) fun j hj ↦ ?_
  rcases Finset.mem_erase.mp hj with ⟨hj0, hjp⟩
  rw [Finset.mem_range] at hjp
  have hj1 : 1 ≤ j := Nat.pos_of_ne_zero hj0
  have hdvd : p ∣ p.choose j := hp.dvd_choose_self hj0 hjp
  calc discNorm (discC (p.choose j : K) * (discOmega p k) ^ j) r
      ≤ discNorm (discC (p.choose j : K)) r * discNorm ((discOmega p k) ^ j) r :=
        discNorm_mul_le _ _ hr0 hr1
    _ ≤ (p : ℝ)⁻¹ * (discNorm (discOmega p k) r) ^ j := by
        rw [discNorm_C _ hr0 hr1]
        exact mul_le_mul (norm_natCast_le_inv_of_dvd hp_norm hdvd)
          (discNorm_pow_le _ j hr0 hr1) (discNorm_nonneg _ hr0 hr1) hp_inv_pos.le
    _ ≤ (p : ℝ)⁻¹ * discNorm (discOmega p k) r :=
        mul_le_mul_of_nonneg_left
          (by simpa using pow_le_pow_of_le_one hu0 (hu_le_r.trans hr1.le) hj1) hp_inv_pos.le

lemma discNorm_discOmega_geometric_le {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) (k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (discOmega (K := K) p k) r ≤ (max (p : ℝ)⁻¹ (r ^ (p - 1))) ^ k * r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : 0 ≤ max (p : ℝ)⁻¹ (r ^ (p - 1)) := le_max_of_le_left (inv_nonneg.mpr hp_pos.le)
  induction k with
  | zero => simp [discNorm_discOmega_zero p hr0 hr1]
  | succ k ih =>
      have hu0 : 0 ≤ discNorm (discOmega (K := K) p k) r :=
        discNorm_nonneg (discOmega (K := K) p k) hr0 hr1
      have hu_r : discNorm (discOmega (K := K) p k) r ≤ r := discNorm_discOmega_le_r p k hr0 hr1
      have hstep := discNorm_discOmega_succ_le (K := K) hp hp_norm k hr0 hr1
      have hp_split : (discNorm (discOmega (K := K) p k) r) ^ p =
          (discNorm (discOmega (K := K) p k) r) ^ (p - 1) *
            discNorm (discOmega (K := K) p k) r := by
        rw [← pow_succ, Nat.sub_add_cancel hp.pos]
      have hmax_le : max ((p : ℝ)⁻¹ * discNorm (discOmega (K := K) p k) r)
          ((discNorm (discOmega (K := K) p k) r) ^ p) ≤
            max (p : ℝ)⁻¹ (r ^ (p - 1)) * discNorm (discOmega (K := K) p k) r := by
        rw [hp_split]
        exact max_le (mul_le_mul_of_nonneg_right (le_max_left _ _) hu0)
          (mul_le_mul_of_nonneg_right
            ((pow_le_pow_left₀ hu0 hu_r (p - 1)).trans (le_max_right _ _)) hu0)
      calc discNorm (discOmega (K := K) p (k + 1)) r
          ≤ max (p : ℝ)⁻¹ (r ^ (p - 1)) * discNorm (discOmega p k) r := hstep.trans hmax_le
        _ ≤ max (p : ℝ)⁻¹ (r ^ (p - 1)) * ((max (p : ℝ)⁻¹ (r ^ (p - 1))) ^ k * r) :=
            mul_le_mul_of_nonneg_left ih hq0
        _ = (max (p : ℝ)⁻¹ (r ^ (p - 1))) ^ (k + 1) * r := by rw [pow_succ']; ring

lemma discNorm_discOmega_phase2_le {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {N : ℕ} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hN : discNorm (discOmega (K := K) p N) r ≤ ((p : ℝ)⁻¹) ^ 2) (t : ℕ) :
    discNorm (discOmega (K := K) p (N + t)) r ≤ ((p : ℝ)⁻¹) ^ (t + 2) := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_inv0 : (0 : ℝ) ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp_pos.le
  have hp_inv1 : (p : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hp.pos)
  induction t with
  | zero => simpa using hN
  | succ t ih =>
      rw [← Nat.add_assoc]
      refine (discNorm_discOmega_succ_le hp hp_norm (N + t) hr0 hr1).trans (max_le ?_ ?_)
      · calc (p : ℝ)⁻¹ * discNorm (discOmega p (N + t)) r
            ≤ (p : ℝ)⁻¹ * ((p : ℝ)⁻¹) ^ (t + 2) := mul_le_mul_of_nonneg_left ih hp_inv0
          _ = ((p : ℝ)⁻¹) ^ (t + 1 + 2) := by rw [pow_succ']; ring
      · have hu0 : 0 ≤ discNorm (discOmega (K := K) p (N + t)) r := discNorm_nonneg _ hr0 hr1
        calc (discNorm (discOmega p (N + t)) r) ^ p
            ≤ (((p : ℝ)⁻¹) ^ (t + 2)) ^ p := pow_le_pow_left₀ hu0 ih p
          _ = ((p : ℝ)⁻¹) ^ ((t + 2) * p) := (pow_mul _ _ _).symm
          _ ≤ ((p : ℝ)⁻¹) ^ (t + 1 + 2) := by
              have hp2 := hp.two_le
              exact pow_le_pow_of_le_one hp_inv0 hp_inv1 (by nlinarith)

lemma discNorm_phiStepDisc_sub_p_le (p k : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    discNorm (phiStepDisc (K := K) p k - discC (p : K)) r ≤
      discNorm (discOmega (K := K) p k) r := by
  have hu0 : 0 ≤ discNorm (discOmega (K := K) p k) r := discNorm_nonneg _ hr0 hr1
  have hu1 : discNorm (discOmega (K := K) p k) r ≤ 1 :=
    (discNorm_discOmega_le_r p k hr0 hr1).trans hr1.le
  have hdiff : phiStepDisc (K := K) p k - discC (p : K) =
      ∑ h ∈ Finset.range p, ((1 + discOmega p k) ^ h - 1) := by
    unfold phiStepDisc discOmega
    have hpC : (discC (p : K) : OpenUnitDiscSeries K) = ∑ _h ∈ Finset.range p, 1 := by
      simp [discC]
    rw [hpC, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [add_sub_cancel, pow_mul]
  rw [hdiff]
  have hterm_le : ∀ h : ℕ,
      discNorm ((1 + discOmega (K := K) p k) ^ h - 1) r ≤
        discNorm (discOmega (K := K) p k) r := by
    intro h
    induction h with
    | zero => rw [pow_zero, sub_self, discNorm_zero]; exact hu0
    | succ h ih =>
        have hstep : (1 + discOmega (K := K) p k) ^ (h + 1) - 1 =
            ((1 + discOmega (K := K) p k) ^ h - 1) * (1 + discOmega (K := K) p k) +
              discOmega (K := K) p k := by
          rw [pow_succ]; ring
        rw [hstep]
        have h1u : discNorm (1 + discOmega (K := K) p k) r ≤ 1 := by
          refine (discNorm_add_le (1 : OpenUnitDiscSeries K)
            (discOmega (K := K) p k) hr0 hr1).trans ?_
          rw [discNorm_one hr0 hr1]
          exact max_le le_rfl hu1
        refine (discNorm_add_le _ _ hr0 hr1).trans (max_le ?_ le_rfl)
        exact (discNorm_mul_le _ _ hr0 hr1).trans
          ((mul_le_mul_of_nonneg_right ih (discNorm_nonneg _ hr0 hr1)).trans
            (mul_le_of_le_one_right hu0 h1u))
  exact discNorm_sum_le _ _ hr0 hr1 hu0 fun h _ ↦ hterm_le h

lemma discNorm_normLogApprox_diff_le [CharZero K] {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) (n : ℕ)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (i j : Fin 2) :
    discNorm (normLogApprox K p a (n + 1) i j - normLogApprox K p a n i j) r ≤
      discNorm (discOmega (K := K) p n) r * (p : ℝ) ^ ((n + 2) / 2) := by
  have hstep_eq :
      normLogApprox K p a (n + 1) - normLogApprox K p a n =
        colHnDisc p a n *
          (colStepDisc p a n - (colConstMatrix K p a).map discC) *
          ((colConstMatrixInv K p a) ^ (n + 1)).map discC := by
    change colHnDisc p a n * colStepDisc p a n *
        ((colConstMatrixInv K p a) ^ (n + 1)).map discC -
          colHnDisc p a n * ((colConstMatrixInv K p a) ^ n).map discC = _
    have hC_inv : (colConstMatrix K p a).map (discC (K := K)) *
        ((colConstMatrixInv K p a) ^ (n + 1)).map (discC (K := K)) =
          ((colConstMatrixInv K p a) ^ n).map (discC (K := K)) := by
      rw [pow_succ', matrix_map_discC_mul, ← Matrix.mul_assoc, ← matrix_map_discC_mul,
        colConstMatrix_mul_inv hp.ne_zero a, matrix_map_discC_one, Matrix.one_mul]
    rw [Matrix.mul_sub, Matrix.sub_mul,
      Matrix.mul_assoc (colHnDisc p a n) ((colConstMatrix K p a).map discC), hC_inv]
  have hentry :
      normLogApprox K p a (n + 1) i j - normLogApprox K p a n i j =
        colHnDisc p a n i 1 * (-(phiStepDisc p n - discC (p : K))) *
          discC (((colConstMatrixInv K p a) ^ (n + 1)) 0 j) := by
    have h := congrFun (congrFun hstep_eq i) j
    rw [Matrix.sub_apply] at h
    rw [h]
    dsimp [discC]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply, Matrix.map_apply,
      colStepDisc, colConstMatrix, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, discC, map_neg, map_one, map_zero]
    ring
  rw [hentry]
  have hH : discNorm (colHnDisc (K := K) p a n i 1) r ≤ 1 :=
    discNorm_colHnDisc_le_one p a n hr0 hr1 i 1
  have hPhi : discNorm (-(phiStepDisc (K := K) p n - discC (p : K))) r ≤
      discNorm (discOmega (K := K) p n) r := by
    rw [discNorm_neg]; exact discNorm_phiStepDisc_sub_p_le p n hr0 hr1
  have hC : ‖((colConstMatrixInv K p a ^ (n + 1)) 0 j)‖ ≤ (p : ℝ) ^ ((n + 2) / 2) :=
    norm_colConstMatrixInv_pow_le hp hp_norm ha (n + 1) 0 j
  calc discNorm (colHnDisc p a n i 1 * -(phiStepDisc p n - discC (p : K)) *
          discC (((colConstMatrixInv K p a) ^ (n + 1)) 0 j)) r
      ≤ (discNorm (colHnDisc p a n i 1) r *
          discNorm (-(phiStepDisc p n - discC (p : K))) r) *
          discNorm (discC (((colConstMatrixInv K p a) ^ (n + 1)) 0 j)) r := by
        refine (discNorm_mul_le _ _ hr0 hr1).trans ?_
        exact mul_le_mul_of_nonneg_right (discNorm_mul_le _ _ hr0 hr1) (discNorm_nonneg _ hr0 hr1)
    _ ≤ (1 * discNorm (discOmega p n) r) * (p : ℝ) ^ ((n + 2) / 2) := by
        rw [discNorm_C _ hr0 hr1]
        refine mul_le_mul (mul_le_mul hH hPhi (discNorm_nonneg _ hr0 hr1) zero_le_one) hC
          (norm_nonneg _) (mul_nonneg zero_le_one (discNorm_nonneg _ hr0 hr1))
    _ = discNorm (discOmega p n) r * (p : ℝ) ^ ((n + 2) / 2) := by rw [one_mul]

theorem summable_normLogApprox_diff [CharZero K] {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) (i j : Fin 2)
    (r : ℝ) (hr0 : 0 < r) (hr1 : r < 1) :
    Summable fun n : ℕ ↦
      discNorm (normLogApprox K p a (n + 1) i j - normLogApprox K p a n i j) r := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp_inv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr hp_pos
  have hp_inv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)
  let q := max (p : ℝ)⁻¹ (r ^ (p - 1))
  have hq0 : 0 ≤ q := le_max_of_le_left hp_inv_pos.le
  have hq1 : q < 1 := max_lt hp_inv_lt (pow_lt_one₀ hr0.le hr1 (by have := hp.two_le; omega))
  have hlim0 : Tendsto (fun k : ℕ ↦ q ^ k * r) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const r
  rcases Filter.eventually_atTop.mp (hlim0.eventually (gt_mem_nhds (pow_pos hp_inv_pos 2))) with
    ⟨N, hN_lt⟩
  have hN : discNorm (discOmega (K := K) p N) r ≤ ((p : ℝ)⁻¹) ^ 2 :=
    (discNorm_discOmega_geometric_le hp hp_norm N hr0 hr1).trans (hN_lt N le_rfl).le
  rw [← summable_nat_add_iff N]
  let C : ℝ := (p : ℝ) ^ ((N + 3) / 2)
  have hgeom_even : Summable fun m : ℕ ↦ ((p : ℝ)⁻¹) ^ m :=
    summable_geometric_of_lt_one hp_inv_pos.le hp_inv_lt
  have hhalf_sum : Summable fun t : ℕ ↦ C * ((p : ℝ)⁻¹) ^ (t / 2) := by
    have hpair : Summable fun m : ℕ ↦ C * ((p : ℝ)⁻¹) ^ m + C * ((p : ℝ)⁻¹) ^ m :=
      (hgeom_even.mul_left C).add (hgeom_even.mul_left C)
    refine summable_of_sum_le (f := fun t : ℕ ↦ C * ((p : ℝ)⁻¹) ^ (t / 2))
      (c := ∑' m : ℕ, (C * ((p : ℝ)⁻¹) ^ m + C * ((p : ℝ)⁻¹) ^ m))
      (fun _ ↦ by positivity) fun s ↦ ?_
    classical
    let B := (s.sup id) / 2 + 1
    have hsub : s ⊆ (Finset.range B).biUnion fun m ↦ {2 * m, 2 * m + 1} := by
      intro t ht
      rw [Finset.mem_biUnion]
      refine ⟨t / 2, Finset.mem_range.mpr ?_, ?_⟩
      · have hle : t ≤ s.sup id := Finset.le_sup (f := id) ht
        omega
      · simp; omega
    calc ∑ t ∈ s, C * ((p : ℝ)⁻¹) ^ (t / 2)
        ≤ ∑ t ∈ (Finset.range B).biUnion (fun m ↦ {2 * m, 2 * m + 1}),
            C * ((p : ℝ)⁻¹) ^ (t / 2) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
      _ = ∑ m ∈ Finset.range B, (C * ((p : ℝ)⁻¹) ^ m + C * ((p : ℝ)⁻¹) ^ m) := by
          rw [Finset.sum_biUnion]
          · refine Finset.sum_congr rfl fun m _ ↦ ?_
            rw [Finset.sum_pair (by omega)]
            have hdiv1 : (2 * m) / 2 = m := by omega
            have hdiv2 : (2 * m + 1) / 2 = m := by omega
            rw [hdiv1, hdiv2]
          · intro m₁ _ m₂ _ hne
            simp only [Finset.disjoint_left, Finset.mem_insert, Finset.mem_singleton]
            rintro x (rfl | rfl) (h | h) <;> omega
      _ ≤ ∑' m : ℕ, (C * ((p : ℝ)⁻¹) ^ m + C * ((p : ℝ)⁻¹) ^ m) :=
          hpair.sum_le_tsum (Finset.range B) fun _ _ ↦ by positivity
  refine Summable.of_nonneg_of_le (fun _ ↦ discNorm_nonneg _ hr0 hr1) (fun t ↦ ?_) hhalf_sum
  have h1 := discNorm_normLogApprox_diff_le hp hp_norm ha (t + N) hr0 hr1 i j
  have h2 := discNorm_discOmega_phase2_le hp hp_norm hr0 hr1 hN t
  calc discNorm (normLogApprox K p a (t + N + 1) i j - normLogApprox K p a (t + N) i j) r
      ≤ discNorm (discOmega p (N + t)) r * (p : ℝ) ^ ((N + t + 2) / 2) := by
        simpa only [Nat.add_comm t N, Nat.add_assoc] using h1
    _ ≤ ((p : ℝ)⁻¹) ^ (t + 2) * (p : ℝ) ^ ((N + t + 2) / 2) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
    _ ≤ C * ((p : ℝ)⁻¹) ^ (t / 2) := by
        dsimp [C]
        have hpos1 : (0 : ℝ) < (p : ℝ) ^ (t + 2) := pow_pos hp_pos (t + 2)
        have hpos2 : (0 : ℝ) < (p : ℝ) ^ (t / 2) := pow_pos hp_pos (t / 2)
        have hp_ne : (p : ℝ) ≠ 0 := hp_pos.ne'
        refine le_of_mul_le_mul_right ?_ (mul_pos hpos1 hpos2)
        rw [inv_pow, inv_pow]
        have hl : ((p : ℝ) ^ (t + 2))⁻¹ * (p : ℝ) ^ ((N + t + 2) / 2) *
            ((p : ℝ) ^ (t + 2) * (p : ℝ) ^ (t / 2)) =
              (p : ℝ) ^ ((N + t + 2) / 2 + t / 2) := by
          field_simp [pow_ne_zero (t + 2) hp_ne]
          rw [← pow_add]
        have hr_eq : (p : ℝ) ^ ((N + 3) / 2) * ((p : ℝ) ^ (t / 2))⁻¹ *
            ((p : ℝ) ^ (t + 2) * (p : ℝ) ^ (t / 2)) =
              (p : ℝ) ^ ((N + 3) / 2 + (t + 2)) := by
          field_simp [pow_ne_zero (t / 2) hp_ne]
          rw [← pow_add]
        rw [hl, hr_eq]
        exact pow_le_pow_right₀ (by exact_mod_cast hp.pos) (by omega)

section CompleteNormLogMatrix

variable [CompleteSpace K] [CharZero K]

/-- Normalized rigid-analytic logarithm matrix
`S_a(X) = lim_{n → ∞} C_1(X) ⋯ C_n(X) C_a^{-n} ∈ M₂(OpenUnitDiscSeries K)`. -/
def normLogMatrix (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (ha : (p : ℤ) ∣ a) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  fun i j ↦ discLimitOfSummableDiff (fun n ↦ normLogApprox K p a n i j)
    (summable_normLogApprox_diff hp hp_norm ha i j)

/-- Pollack's normalized even-level (`+`) half-logarithm
`s₁(X) = S_0(X)_{0, 0} = ∏_{j ≥ 0} (Φ_p((1 + X)^{p^{2j+1}}) / p) ∈ OpenUnitDiscSeries K`
([Pollack 2003, §4.1, Lemma 4.1](https://projecteuclid.org/journals/duke-mathematical-journal/volume-118/issue-3/On-the-p-adic-L-function-of-a-modular-form/10.1215/S0012-7094-03-11835-9)). -/
def pollackPlusHalfLog (K : Type*) [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (p : ℕ) (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) : OpenUnitDiscSeries K :=
  normLogMatrix K p 0 hp hp_norm (dvd_zero _) 0 0

/-- Pollack's normalized odd-level (`-`) half-logarithm
`s₂(X) = S_0(X)_{1, 1} = ∏_{j ≥ 0} (Φ_p((1 + X)^{p^{2j}}) / p) ∈ OpenUnitDiscSeries K`
([Pollack 2003, §4.1, Lemma 4.1](https://projecteuclid.org/journals/duke-mathematical-journal/volume-118/issue-3/On-the-p-adic-L-function-of-a-modular-form/10.1215/S0012-7094-03-11835-9)). -/
def pollackMinusHalfLog (K : Type*) [NormedField K] [IsUltrametricDist K]
    [CompleteSpace K] [CharZero K] (p : ℕ) (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) : OpenUnitDiscSeries K :=
  normLogMatrix K p 0 hp hp_norm (dvd_zero _) 1 1

/-- Finite partial product `∏_{j < m} (p⁻¹ F_{2j+2}(1 + X))` approximating `s₁(X)`. -/
def pollackPlusApprox (K : Type*) [NormedField K] [IsUltrametricDist K] (p m : ℕ) :
    OpenUnitDiscSeries K :=
  ∏ j ∈ Finset.range m, (discC (p : K)⁻¹ * phiStepDisc p (2 * j + 1))

/-- Finite partial product `∏_{j < m} (p⁻¹ F_{2j+1}(1 + X))` approximating `s₂(X)`. -/
def pollackMinusApprox (K : Type*) [NormedField K] [IsUltrametricDist K] (p m : ℕ) :
    OpenUnitDiscSeries K :=
  ∏ j ∈ Finset.range m, (discC (p : K)⁻¹ * phiStepDisc p (2 * j))

lemma tendsto_normLogApprox (p : ℕ) (a : ℤ) (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) (ha : (p : ℤ) ∣ a) (i j : Fin 2)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun N : ℕ ↦ discNorm (normLogMatrix K p a hp hp_norm ha i j -
      normLogApprox K p a N i j) r) atTop (nhds 0) := by
  unfold normLogMatrix
  exact tendsto_discNorm_discLimit (fun n ↦ normLogApprox K p a n i j)
    (summable_normLogApprox_diff hp hp_norm ha i j) hr0 hr1

omit [CompleteSpace K] [CharZero K] in
lemma tendsto_discNorm_add {f₀ g₀ : OpenUnitDiscSeries K}
    {F G : ℕ → OpenUnitDiscSeries K} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf : Tendsto (fun N : ℕ ↦ discNorm (f₀ - F N) r) atTop (nhds 0))
    (hg : Tendsto (fun N : ℕ ↦ discNorm (g₀ - G N) r) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ discNorm ((f₀ + g₀) - (F N + G N)) r) atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ discNorm_nonneg _ hr0 hr1) (fun N ↦ ?_) (by simpa using hf.max hg)
  have hsplit : (f₀ + g₀) - (F N + G N) = (f₀ - F N) + (g₀ - G N) := by abel
  rw [hsplit]
  exact discNorm_add_le _ _ hr0 hr1

omit [CompleteSpace K] [CharZero K] in
lemma tendsto_discNorm_sub {f₀ g₀ : OpenUnitDiscSeries K}
    {F G : ℕ → OpenUnitDiscSeries K} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf : Tendsto (fun N : ℕ ↦ discNorm (f₀ - F N) r) atTop (nhds 0))
    (hg : Tendsto (fun N : ℕ ↦ discNorm (g₀ - G N) r) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ discNorm ((f₀ - g₀) - (F N - G N)) r) atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ discNorm_nonneg _ hr0 hr1) (fun N ↦ ?_) (by simpa using hf.max hg)
  have hsplit : (f₀ - g₀) - (F N - G N) = (f₀ - F N) - (g₀ - G N) := by abel
  rw [hsplit]
  exact discNorm_sub_le _ _ hr0 hr1

omit [CompleteSpace K] [CharZero K] in
lemma tendsto_discNorm_mul {f₀ g₀ : OpenUnitDiscSeries K}
    {F G : ℕ → OpenUnitDiscSeries K} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf : Tendsto (fun N : ℕ ↦ discNorm (f₀ - F N) r) atTop (nhds 0))
    (hg : Tendsto (fun N : ℕ ↦ discNorm (g₀ - G N) r) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ discNorm (f₀ * g₀ - F N * G N) r) atTop (nhds 0) := by
  have hlim : Tendsto (fun N : ℕ ↦
      max (max (discNorm (f₀ - F N) r * discNorm (g₀ - G N) r)
        (discNorm (f₀ - F N) r * discNorm g₀ r))
        (discNorm f₀ r * discNorm (g₀ - G N) r)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N ↦ discNorm (f₀ - F N) r * discNorm (g₀ - G N) r) atTop (nhds 0) := by
      simpa using hf.mul hg
    have h2 : Tendsto (fun N ↦ discNorm (f₀ - F N) r * discNorm g₀ r) atTop (nhds 0) := by
      simpa using hf.mul_const (discNorm g₀ r)
    have h3 : Tendsto (fun N ↦ discNorm f₀ r * discNorm (g₀ - G N) r) atTop (nhds 0) := by
      simpa using hg.const_mul (discNorm f₀ r)
    simpa using (h1.max h2).max h3
  refine squeeze_zero (fun _ ↦ discNorm_nonneg _ hr0 hr1) (fun N ↦ ?_) hlim
  have hsplit : f₀ * g₀ - F N * G N =
      -((f₀ - F N) * (g₀ - G N)) + (f₀ - F N) * g₀ + f₀ * (g₀ - G N) := by ring
  rw [hsplit]
  refine (discNorm_add_le _ _ hr0 hr1).trans (max_le_max ?_ (discNorm_mul_le _ _ hr0 hr1))
  refine (discNorm_add_le _ _ hr0 hr1).trans (max_le_max ?_ (discNorm_mul_le _ _ hr0 hr1))
  rw [discNorm_neg]
  exact discNorm_mul_le _ _ hr0 hr1

omit [CompleteSpace K] [CharZero K] in
lemma tendsto_discNorm_mahlerSubstDisc (p : ℕ) {f₀ : OpenUnitDiscSeries K}
    {F : ℕ → OpenUnitDiscSeries K} {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hf : Tendsto (fun N : ℕ ↦ discNorm (f₀ - F N) r) atTop (nhds 0)) :
    Tendsto (fun N : ℕ ↦ discNorm (mahlerSubstDisc K p f₀ - mahlerSubstDisc K p (F N)) r)
      atTop (nhds 0) := by
  refine squeeze_zero (fun _ ↦ discNorm_nonneg _ hr0 hr1) (fun N ↦ ?_) hf
  rw [← map_sub]
  exact discNorm_mahlerSubstDisc_le p (f₀ - F N) hr0 hr1

omit [CompleteSpace K] [CharZero K] in
lemma mahlerSubstDisc_colHnDisc (p : ℕ) (a : ℤ) (n : ℕ) :
    colStepDisc (K := K) p a 0 * (colHnDisc p a n).map (mahlerSubstDisc K p) =
      colHnDisc p a (n + 1) := by
  induction n with
  | zero =>
      have h1 : (1 : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K)).map (mahlerSubstDisc K p) = 1 := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp
      simp [colHnDisc, h1]
  | succ n ih =>
      change colStepDisc (K := K) p a 0 *
        Matrix.map (colHnDisc (K := K) p a n * colStepDisc (K := K) p a n)
          (mahlerSubstDisc K p) =
          colHnDisc (K := K) p a (n + 1) * colStepDisc (K := K) p a (n + 1)
      rw [matrix_map_ringHom_mul (mahlerSubstDisc K p),
        ← Matrix.mul_assoc, ih, mahlerSubstDisc_colStepDisc]

/-- **Mahler Functional Equation of `S_a(X)`**:
`C_1(X) S_a((1 + X)^p - 1) = S_a(X) C_a` in `M₂(OpenUnitDiscSeries K)`. -/
theorem mahler_normLogMatrix {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) :
    colStepDisc (K := K) p a 0 *
        (normLogMatrix K p a hp hp_norm ha).map (mahlerSubstDisc K p) =
      normLogMatrix K p a hp hp_norm ha * (colConstMatrix K p a).map discC := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hstep : ∀ n : ℕ,
      colStepDisc (K := K) p a 0 *
          (normLogApprox K p a n).map (mahlerSubstDisc K p) =
        normLogApprox K p a (n + 1) * (colConstMatrix K p a).map discC := by
    intro n
    unfold normLogApprox
    have hconst : ∀ M : Matrix (Fin 2) (Fin 2) K,
        (M.map (discC (K := K))).map (mahlerSubstDisc K p) = M.map discC := by
      intro M; refine Matrix.ext fun i j ↦ ?_; simp
    rw [matrix_map_ringHom_mul (mahlerSubstDisc K p),
      hconst, ← Matrix.mul_assoc,
      mahlerSubstDisc_colHnDisc, Matrix.mul_assoc, ← matrix_map_discC_mul, pow_succ,
      Matrix.mul_assoc ((colConstMatrixInv K p a) ^ n),
      inv_mul_colConstMatrix hp.ne_zero a, Matrix.mul_one]
  refine Matrix.ext fun i j ↦ ?_
  let F : ℕ → OpenUnitDiscSeries K := fun n ↦
    (colStepDisc (K := K) p a 0 * (normLogApprox K p a n).map (mahlerSubstDisc K p)) i j
  refine eq_of_tendsto_discNorm_sub_zero (F := F) hr0 hr1 ?_ ?_
  · simp only [F, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    refine tendsto_discNorm_add hr0 hr1
      (tendsto_discNorm_mul hr0 hr1 (by simp)
        (tendsto_discNorm_mahlerSubstDisc p hr0 hr1 (tendsto_normLogApprox p a hp hp_norm ha 0 j hr0 hr1)))
      (tendsto_discNorm_mul hr0 hr1 (by simp)
        (tendsto_discNorm_mahlerSubstDisc p hr0 hr1 (tendsto_normLogApprox p a hp hp_norm ha 1 j hr0 hr1)))
  · have hF_eq : ∀ n : ℕ, F n =
        (normLogApprox K p a (n + 1) * (colConstMatrix K p a).map discC) i j := fun n ↦
      congrFun (congrFun (hstep n) i) j
    simp only [hF_eq, Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply]
    refine tendsto_discNorm_add hr0 hr1
      (tendsto_discNorm_mul hr0 hr1
        ((tendsto_normLogApprox p a hp hp_norm ha i 0 hr0 hr1).comp (tendsto_add_atTop_nat 1))
        (by simp))
      (tendsto_discNorm_mul hr0 hr1
        ((tendsto_normLogApprox p a hp hp_norm ha i 1 hr0 hr1).comp (tendsto_add_atTop_nat 1))
        (by simp))

omit [CompleteSpace K] in
lemma normLogApprox_zero_trace_even {p : ℕ} (hp : p ≠ 0) (m : ℕ) :
    normLogApprox K p 0 (2 * m) =
      !![pollackPlusApprox K p m, 0; 0, pollackMinusApprox K p m] := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  induction m with
  | zero =>
      refine Matrix.ext fun i j ↦ ?_
      fin_cases i <;> fin_cases j <;>
        simp [normLogApprox, colHnDisc, pollackPlusApprox, pollackMinusApprox]
  | succ m ih =>
      have hsq : (colConstMatrixInv K p 0) ^ 2 =
          !![-(p : K)⁻¹, 0; 0, -(p : K)⁻¹] := by
        rw [sq]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [colConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two, hpK]
      have hpow : (colConstMatrixInv K p 0) ^ (2 * (m + 1)) =
          ((colConstMatrixInv K p 0) ^ (2 * m)) * !![-(p : K)⁻¹, 0; 0, -(p : K)⁻¹] := by
        rw [Nat.mul_succ, pow_add, hsq]
      have hcomm : ∀ M : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K),
          M * ((colConstMatrixInv K p 0 ^ (2 * m)).map discC) =
            ((colConstMatrixInv K p 0 ^ (2 * m)).map discC) * M := by
        have hdiag : ∀ k : ℕ, (colConstMatrixInv K p 0) ^ (2 * k) =
            !![(-(p : K)⁻¹) ^ k, 0; 0, (-(p : K)⁻¹) ^ k] := by
          intro k
          induction k with
          | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
          | succ k ihk =>
              rw [Nat.mul_succ, pow_add, ihk, hsq]
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [Matrix.mul_apply, Fin.sum_univ_two, pow_succ]
        intro M
        rw [hdiag m]
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]
      have h2step : colHnDisc (K := K) p 0 (2 * (m + 1)) =
          colHnDisc p 0 (2 * m) *
            !![-phiStepDisc p (2 * m + 1), 0; 0, -phiStepDisc p (2 * m)] := by
        have hidx : 2 * (m + 1) = 2 * m + 1 + 1 := by omega
        rw [hidx, colHnDisc, colHnDisc, Matrix.mul_assoc]
        congr 1
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          simp [colStepDisc, Matrix.mul_apply, Fin.sum_univ_two]
      have hdiag_mul : ∀ a₁ a₂ b₁ b₂ : OpenUnitDiscSeries K,
          !![a₁, 0; 0, a₂] * !![b₁, 0; 0, b₂] = !![a₁ * b₁, 0; 0, a₂ * b₂] := by
        intro a₁ a₂ b₁ b₂
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      have hrhs_mat :
          !![-phiStepDisc (K := K) p (2 * m + 1), 0; 0, -phiStepDisc p (2 * m)] *
            (!![-(p : K)⁻¹, 0; 0, -(p : K)⁻¹]).map discC =
            !![discC (p : K)⁻¹ * phiStepDisc p (2 * m + 1), 0;
              0, discC (p : K)⁻¹ * phiStepDisc p (2 * m)] := by
        refine Matrix.ext fun i j ↦ ?_
        fin_cases i <;> fin_cases j <;>
          (simp [Matrix.mul_apply, Fin.sum_univ_two]; try ring)
      calc normLogApprox K p 0 (2 * (m + 1))
          = colHnDisc p 0 (2 * (m + 1)) *
              ((colConstMatrixInv K p 0 ^ (2 * (m + 1))).map discC) := rfl
        _ = (colHnDisc p 0 (2 * m) * ((colConstMatrixInv K p 0 ^ (2 * m)).map discC)) *
              (!![-phiStepDisc p (2 * m + 1), 0; 0, -phiStepDisc p (2 * m)] *
                (!![-(p : K)⁻¹, 0; 0, -(p : K)⁻¹]).map discC) := by
            rw [h2step, hpow, matrix_map_discC_mul, ← Matrix.mul_assoc,
              Matrix.mul_assoc (colHnDisc p 0 (2 * m)), hcomm]
            simp [Matrix.mul_assoc]
        _ = normLogApprox K p 0 (2 * m) *
              !![discC (p : K)⁻¹ * phiStepDisc p (2 * m + 1), 0;
                0, discC (p : K)⁻¹ * phiStepDisc p (2 * m)] := by
            rw [hrhs_mat]; rfl
        _ = !![pollackPlusApprox K p (m + 1), 0; 0, pollackMinusApprox K p (m + 1)] := by
            rw [ih, hdiag_mul]
            simp only [pollackPlusApprox, pollackMinusApprox, Finset.prod_range_succ]

/-- **Trace-Zero Diagonalization of `S_0(X)`**:
`S_0(X) = diag(s₁(X), s₂(X))`. -/
theorem normLogMatrix_zero_trace {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    normLogMatrix K p 0 hp hp_norm (dvd_zero _) =
      !![pollackPlusHalfLog K p hp hp_norm, 0; 0, pollackMinusHalfLog K p hp hp_norm] := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hev : Tendsto (fun m : ℕ ↦ 2 * m) atTop atTop :=
    tendsto_atTop_mono (f := id) (fun m ↦ by dsimp; omega) tendsto_id
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j
  · rfl
  · refine eq_of_tendsto_discNorm_sub_zero (F := fun _ ↦ 0) hr0 hr1 ?_ (by simp)
    have hsub := (tendsto_normLogApprox p 0 hp hp_norm (dvd_zero _) 0 1 hr0 hr1).comp hev
    exact hsub.congr fun m ↦ by
      dsimp [Function.comp_def]
      rw [normLogApprox_zero_trace_even hp.ne_zero m]
      rfl
  · refine eq_of_tendsto_discNorm_sub_zero (F := fun _ ↦ 0) hr0 hr1 ?_ (by simp)
    have hsub := (tendsto_normLogApprox p 0 hp hp_norm (dvd_zero _) 1 0 hr0 hr1).comp hev
    exact hsub.congr fun m ↦ by
      dsimp [Function.comp_def]
      rw [normLogApprox_zero_trace_even hp.ne_zero m]
      rfl
  · rfl

/-- Mahler shift `s₂((1 + X)^p - 1) = s₁(X)`. -/
theorem mahler_pollackMinusHalfLog {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    mahlerSubstDisc K p (pollackMinusHalfLog K p hp hp_norm) =
      pollackPlusHalfLog K p hp hp_norm := by
  have h := congrFun (congrFun (mahler_normLogMatrix (K := K) hp hp_norm (a := 0) (dvd_zero _)) 0) 1
  rw [normLogMatrix_zero_trace hp hp_norm] at h
  simpa [colStepDisc, colConstMatrix, Matrix.mul_apply, Fin.sum_univ_two, discC] using h

/-- Mahler shift `Φ_p(1 + X) * s₁((1 + X)^p - 1) = p * s₂(X)`. -/
theorem mahler_pollackPlusHalfLog {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    phiStepDisc p 0 * mahlerSubstDisc K p (pollackPlusHalfLog K p hp hp_norm) =
      discC (p : K) * pollackMinusHalfLog K p hp hp_norm := by
  have h := congrFun (congrFun (mahler_normLogMatrix (K := K) hp hp_norm (a := 0) (dvd_zero _)) 1) 0
  rw [normLogMatrix_zero_trace hp hp_norm] at h
  simp [colStepDisc, colConstMatrix, Matrix.mul_apply, Fin.sum_univ_two, discC] at h
  dsimp [discC]
  rw [map_natCast]
  linear_combination -h

omit [CompleteSpace K] in
lemma det_normLogApprox_eq_zero_trace {p : ℕ} (hp : p ≠ 0) (a : ℤ) (n : ℕ) :
    Matrix.det (normLogApprox K p a n) = Matrix.det (normLogApprox K p 0 n) := by
  have hdet_colHn : ∀ b : ℤ, ∀ m : ℕ,
      Matrix.det (colHnDisc (K := K) p b m) = ∏ k ∈ Finset.range m, phiStepDisc p k := by
    intro b m
    induction m with
    | zero => simp [colHnDisc]
    | succ m ih =>
        rw [colHnDisc, Matrix.det_mul, ih, Finset.prod_range_succ]
        congr 1
        simp [colStepDisc, Matrix.det_fin_two]
  have hdet_inv : ∀ b : ℤ,
      Matrix.det ((colConstMatrixInv K p b).map (discC (K := K))) = discC (p : K)⁻¹ := by
    intro b
    have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hdetK : Matrix.det (colConstMatrixInv K p b) = (p : K)⁻¹ := by
      simp [colConstMatrixInv, Matrix.det_fin_two]
      field_simp [hpK]
    have hmap : Matrix.det ((colConstMatrixInv K p b).map (discC (K := K))) =
        discC (Matrix.det (colConstMatrixInv K p b)) := by
      simp [Matrix.det_fin_two, discC]
    rw [hmap, hdetK]
  have hdet_pow : ∀ b : ℤ,
      Matrix.det (((colConstMatrixInv K p b) ^ n).map (discC (K := K))) =
        (discC (p : K)⁻¹) ^ n := by
    intro b
    induction n with
    | zero => rw [pow_zero, pow_zero, matrix_map_discC_one, Matrix.det_one]
    | succ n ih =>
        rw [pow_succ, matrix_map_discC_mul, Matrix.det_mul, ih, hdet_inv b, pow_succ]
  unfold normLogApprox
  rw [Matrix.det_mul, Matrix.det_mul, hdet_colHn a n, hdet_colHn 0 n, hdet_pow a, hdet_pow 0]

/-- **Universal Determinant Identity**:
`det S_a(X) = s₁(X) * s₂(X)` for every `a ∈ p ℤ`. -/
theorem det_normLogMatrix_eq_mul_halfLogs {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) :
    Matrix.det (normLogMatrix K p a hp hp_norm ha) =
      pollackPlusHalfLog K p hp hp_norm * pollackMinusHalfLog K p hp hp_norm := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  have hdet_tend : ∀ (b : ℤ) (hb : (p : ℤ) ∣ b),
      Tendsto (fun N : ℕ ↦ discNorm (Matrix.det (normLogMatrix K p b hp hp_norm hb) -
        Matrix.det (normLogApprox K p b N)) (1 / 2)) atTop (nhds 0) := by
    intro b hb
    simp only [Matrix.det_fin_two]
    exact tendsto_discNorm_sub hr0 hr1
      (tendsto_discNorm_mul hr0 hr1
        (tendsto_normLogApprox p b hp hp_norm hb 0 0 hr0 hr1)
        (tendsto_normLogApprox p b hp hp_norm hb 1 1 hr0 hr1))
      (tendsto_discNorm_mul hr0 hr1
        (tendsto_normLogApprox p b hp hp_norm hb 0 1 hr0 hr1)
        (tendsto_normLogApprox p b hp hp_norm hb 1 0 hr0 hr1))
  have heq0 : Matrix.det (normLogMatrix K p a hp hp_norm ha) =
      Matrix.det (normLogMatrix K p 0 hp hp_norm (dvd_zero _)) := by
    refine eq_of_tendsto_discNorm_sub_zero
      (F := fun N ↦ Matrix.det (normLogApprox K p 0 N)) hr0 hr1 ?_ (hdet_tend 0 (dvd_zero _))
    exact (hdet_tend a ha).congr fun N ↦ by rw [det_normLogApprox_eq_zero_trace hp.ne_zero a N]
  rw [heq0, normLogMatrix_zero_trace hp hp_norm]
  simp [Matrix.det_fin_two]

/-- Classical `p`-adic logarithm power series
`log_p(1 + X) = ∑_{n ≥ 1} (-1)^{n+1} X^n / n ∈ OpenUnitDiscSeries K`
(backed directly by Mathlib's `PowerSeries.log K`). -/
def padicLogDisc (K : Type*) [NormedField K] [IsUltrametricDist K] [CharZero K]
    {p : ℕ} (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    OpenUnitDiscSeries K :=
  ⟨PowerSeries.log K, fun r hr0 hr1 ↦ by
    have hgeom : Summable fun n : ℕ ↦ (n : ℝ) ^ 1 * r ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by rw [Real.norm_of_nonneg hr0.le]; exact hr1)
    refine Summable.of_nonneg_of_le
      (fun n ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr0.le n)) (fun n ↦ ?_) hgeom
    rw [pow_one, coeff_log]
    rcases eq_or_ne n 0 with rfl | hn0
    · simp
    · simp only [hn0, ↓reduceIte, map_div₀, map_pow, map_neg, map_one, map_natCast,
        norm_div, norm_pow, norm_neg, norm_one, one_pow]
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have hnorm_ge : (n : ℝ)⁻¹ ≤ ‖(n : K)‖ := inv_le_norm_natCast_of_prime_norm hp hp_norm hn1
      have hnorm_pos : 0 < ‖(n : K)‖ := lt_of_lt_of_le (inv_pos.mpr hn_pos) hnorm_ge
      have hinv_le : 1 / ‖(n : K)‖ ≤ (n : ℝ) := by
        rw [one_div]
        exact inv_le_of_inv_le₀ hn_pos hnorm_ge
      exact mul_le_mul_of_nonneg_right hinv_le (pow_nonneg hr0.le n)⟩

omit [CompleteSpace K] in
@[simp]
lemma coe_padicLogDisc {p : ℕ} (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    ((padicLogDisc K hp hp_norm : OpenUnitDiscSeries K) : K⟦X⟧) = PowerSeries.log K := rfl

omit [CompleteSpace K] in
lemma mahler_padicLogDisc {p : ℕ} (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    mahlerSubstDisc K p (padicLogDisc K hp hp_norm) =
      discC (p : K) * padicLogDisc K hp hp_norm := by
  apply Subtype.ext
  change (PowerSeries.log K).subst (mahlerArg K p) = C (p : K) * PowerSeries.log K
  have : HasUniqueDiv K := ⟨fun n hn x y h ↦ by
    simp only [nsmul_eq_mul] at h
    exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn) h⟩
  refine PowerSeries.derivative.ext ?_ ?_
  · have hu : IsUnit ((1 + X : K⟦X⟧) ^ p) :=
      ((PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).pow p)
    rw [← hu.mul_left_inj]
    have hu_eq : (1 + X : K⟦X⟧) ^ p = 1 + mahlerArg K p := by
      unfold mahlerArg; abel
    have hderiv_arg : d⁄dX (mahlerArg K p) = (p : K⟦X⟧) * (1 + X) ^ (p - 1) := by
      unfold mahlerArg
      rw [map_sub, derivative_one, sub_zero, derivative_pow, map_add, derivative_one,
        derivative_X, zero_add, mul_one]
    have hlhs : d⁄dX ((PowerSeries.log K).subst (mahlerArg K p)) * (1 + X) ^ p =
        (p : K⟦X⟧) * (1 + X) ^ (p - 1) := by
      rw [PowerSeries.derivative_subst (hasSubst_mahlerArg K p), hu_eq]
      calc (d⁄dX (PowerSeries.log K)).subst (mahlerArg K p) * d⁄dX (mahlerArg K p) *
              (1 + mahlerArg K p)
          = ((d⁄dX (PowerSeries.log K)).subst (mahlerArg K p) * (1 + mahlerArg K p)) *
              d⁄dX (mahlerArg K p) := by ring
        _ = ((d⁄dX (PowerSeries.log K) * (1 + X)).subst (mahlerArg K p)) *
              d⁄dX (mahlerArg K p) := by
            congr 1
            have h1x : 1 + mahlerArg K p = (1 + X : K⟦X⟧).subst (mahlerArg K p) := by
              rw [subst_add (hasSubst_mahlerArg K p), subst_X (hasSubst_mahlerArg K p),
                subst_one_mahlerArg p]
            rw [h1x, ← subst_mul (hasSubst_mahlerArg K p)]
        _ = (p : K⟦X⟧) * (1 + X) ^ (p - 1) := by
            rw [PowerSeries.derivative_log_mul_one_add_X, subst_one_mahlerArg p, one_mul,
              hderiv_arg]
    have hrhs : d⁄dX (C (p : K) * PowerSeries.log K) * (1 + X) ^ p =
        (p : K⟦X⟧) * (1 + X) ^ (p - 1) := by
      have hp_pow : (1 + X : K⟦X⟧) ^ p = (1 + X) * (1 + X) ^ (p - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hp.pos]
      have hderiv_C : d⁄dX (C (p : K) * PowerSeries.log K) =
          C (p : K) * d⁄dX (PowerSeries.log K) := by
        rw [Derivation.leibniz, derivative_C]
        simp [smul_eq_mul]
      rw [hderiv_C, hp_pow]
      calc C (p : K) * d⁄dX (PowerSeries.log K) * ((1 + X) * (1 + X) ^ (p - 1))
          = C (p : K) * (d⁄dX (PowerSeries.log K) * (1 + X)) * (1 + X) ^ (p - 1) := by ring
        _ = (p : K⟦X⟧) * (1 + X) ^ (p - 1) := by
            rw [PowerSeries.derivative_log_mul_one_add_X, mul_one, map_natCast]
    rw [hlhs, hrhs]
  · rw [← coeff_zero_eq_constantCoeff_apply, coeff_subst' (hasSubst_mahlerArg K p),
      finsum_eq_single _ 0]
    · simp
    · intro d hd
      have hu : mahlerArg K p = X * (phiStepDisc (K := K) p 0).1 := by
        have hval := congrArg Subtype.val (discX_mul_phiStepDisc_zero (K := K) p)
        simpa [mahlerArg] using hval.symm
      have hd_pos : ¬ 0 ≥ d := not_le.mpr (Nat.pos_of_ne_zero hd)
      rw [hu, mul_pow, coeff_X_pow_mul', ite_eq_right hd_pos, smul_zero]

/-- **Finite Stabilization of `S_a(X)` at `p^m`-th Roots of Unity**:
whenever `ζ^(p^m) = 1` and `‖ζ - 1‖ < 1`, evaluating `S_a(X)` at `z = ζ - 1` stabilizes at step
`m`: `S_a(ζ - 1) = C_1(ζ - 1) ⋯ C_m(ζ - 1) C_a^{-m}`. -/
theorem evalDisc_normLogMatrix_of_pow_eq_one {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a)
    {m : ℕ} {ζ : K} (hζ : ζ ^ (p ^ m) = 1) (hz : ‖ζ - 1‖ < 1) :
    (normLogMatrix K p a hp hp_norm ha).map (evalDiscHom hz) =
      (colHnDisc (K := K) p a m).map (evalDiscHom hz) *
        (colConstMatrixInv K p a) ^ m := by
  have hstep_eval : ∀ k : ℕ, m ≤ k →
      (colStepDisc (K := K) p a k).map (evalDiscHom hz) = colConstMatrix K p a := by
    intro k hmk
    have hζk : ζ ^ (p ^ k) = 1 := by
      have hk : k = m + (k - m) := (Nat.add_sub_of_le hmk).symm
      rw [hk, pow_add, pow_mul, hζ, one_pow]
    have hphi : evalDiscHom hz (phiStepDisc (K := K) p k) = (p : K) := by
      unfold phiStepDisc
      rw [map_sum]
      have h1x : evalDiscHom hz (1 + discX K) = ζ := by
        rw [map_add, map_one, evalDiscHom_X]; ring
      have hterm : ∀ h ∈ Finset.range p,
          evalDiscHom hz ((1 + discX K) ^ (p ^ k * h)) = (1 : K) := by
        intro h _
        rw [map_pow, h1x, pow_mul, hζk, one_pow]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    ext r s
    fin_cases r <;> fin_cases s <;>
      simp [colStepDisc, colConstMatrix, hphi]
  have hconst_from_m : ∀ k : ℕ, m ≤ k →
      (normLogApprox K p a k).map (evalDiscHom hz) =
        (colHnDisc (K := K) p a m).map (evalDiscHom hz) *
          (colConstMatrixInv K p a) ^ m := by
    have hmap_const : ∀ M : Matrix (Fin 2) (Fin 2) K,
        (M.map (discC (K := K))).map (evalDiscHom hz) = M := by
      intro M; ext r s; simp
    intro k hmk
    induction k, hmk using Nat.le_induction with
    | base =>
        unfold normLogApprox
        rw [matrix_map_ringHom_mul (evalDiscHom hz), hmap_const]
    | succ k hmk ih =>
        change ((colHnDisc p a k * colStepDisc p a k) *
          ((colConstMatrixInv K p a) ^ (k + 1)).map discC).map (evalDiscHom hz) = _
        rw [matrix_map_ringHom_mul (evalDiscHom hz), matrix_map_ringHom_mul (evalDiscHom hz),
          hstep_eval k hmk, hmap_const, pow_succ', ← Matrix.mul_assoc,
          Matrix.mul_assoc _ (colConstMatrix K p a),
          colConstMatrix_mul_inv hp.ne_zero a, Matrix.mul_one]
        unfold normLogApprox at ih
        rw [matrix_map_ringHom_mul (evalDiscHom hz), hmap_const] at ih
        exact ih
  ext i j
  have htend := tendsto_evalDisc_discLimit
    (fun n ↦ normLogApprox K p a n i j)
    (summable_normLogApprox_diff hp hp_norm ha i j) hz
  have hev : Tendsto (fun n ↦ evalDiscHom hz (normLogApprox K p a n i j)) atTop
      (nhds (((colHnDisc (K := K) p a m).map (evalDiscHom hz) *
        (colConstMatrixInv K p a) ^ m) i j)) := by
    refine tendsto_nhds_of_eventually_eq (Filter.eventually_atTop.mpr ⟨m, fun k hmk ↦ ?_⟩)
    have hk := congrFun (congrFun (hconst_from_m k hmk) i) j
    simpa using hk
  unfold normLogMatrix
  exact tendsto_nhds_unique htend hev

omit [CharZero K] in
lemma evalDiscHom_zero_eq_coeff_zero (f : OpenUnitDiscSeries K) :
    evalDiscHom (z := (0 : K)) (by simp) f = coeff 0 f.1 := by
  change (∑' n : ℕ, coeff n f.1 * (0 : K) ^ n) = coeff 0 f.1
  rw [tsum_eq_single 0]
  · simp
  · intro n hn; simp [hn]

lemma coeff_zero_normLogMatrix {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) :
    (normLogMatrix K p a hp hp_norm ha).map (fun f ↦ coeff 0 f.1) = 1 := by
  have hz : ‖(1 : K) - 1‖ < 1 := by simp
  have h := evalDisc_normLogMatrix_of_pow_eq_one (K := K) hp hp_norm ha (m := 0) (ζ := 1)
    (by simp) hz
  have h1 : (colHnDisc (K := K) p a 0).map (evalDiscHom hz) = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [colHnDisc]
  rw [h1, pow_zero, Matrix.mul_one] at h
  ext i j
  have hij := congrFun (congrFun h i) j
  simp only [Matrix.map_apply] at hij ⊢
  have hz0 : evalDiscHom hz (normLogMatrix K p a hp hp_norm ha i j) =
      evalDiscHom (z := (0 : K)) (by simp) (normLogMatrix K p a hp hp_norm ha i j) := by
    change (∑' n : ℕ, coeff n (normLogMatrix K p a hp hp_norm ha i j).1 * ((1 : K) - 1) ^ n) =
      ∑' n : ℕ, coeff n (normLogMatrix K p a hp hp_norm ha i j).1 * (0 : K) ^ n
    simp [sub_self]
  rw [← evalDiscHom_zero_eq_coeff_zero, ← hz0, hij]

/-- **Pollack Factorization of `log_p(1 + X)`**:
`X * det S_a(X) = X * s₁(X) * s₂(X) = log_p(1 + X)`. -/
theorem discX_mul_det_normLogMatrix_eq_padicLogDisc {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) :
    discX K * Matrix.det (normLogMatrix K p a hp hp_norm ha) =
      padicLogDisc K hp hp_norm := by
  rw [det_normLogMatrix_eq_mul_halfLogs hp hp_norm ha]
  let L₁ : OpenUnitDiscSeries K :=
    discX K * (pollackPlusHalfLog K p hp hp_norm * pollackMinusHalfLog K p hp hp_norm)
  let L₂ : OpenUnitDiscSeries K := padicLogDisc K hp hp_norm
  change L₁ = L₂
  have hmahler_L₁ : mahlerSubstDisc K p L₁ = discC (p : K) * L₁ := by
    dsimp [L₁]
    rw [map_mul, map_mul, mahlerSubstDisc_X, ← discX_mul_phiStepDisc_zero p,
      mahler_pollackMinusHalfLog hp hp_norm]
    calc (discX K * phiStepDisc p 0) *
          (mahlerSubstDisc K p (pollackPlusHalfLog K p hp hp_norm) *
            pollackPlusHalfLog K p hp hp_norm)
        = discX K * (phiStepDisc p 0 *
            mahlerSubstDisc K p (pollackPlusHalfLog K p hp hp_norm)) *
            pollackPlusHalfLog K p hp hp_norm := by ring
      _ = discX K * (discC (p : K) * pollackMinusHalfLog K p hp hp_norm) *
            pollackPlusHalfLog K p hp hp_norm := by rw [mahler_pollackPlusHalfLog hp hp_norm]
      _ = discC (p : K) *
            (discX K * (pollackPlusHalfLog K p hp hp_norm *
              pollackMinusHalfLog K p hp hp_norm)) := by ring
  let h : K⟦X⟧ := L₁.1 - L₂.1
  suffices hh : ∀ n : ℕ, coeff n h = 0 by
    apply Subtype.ext; ext n; exact sub_eq_zero.mp (hh n)
  have hh_mahler : h.subst (mahlerArg K p) = C (p : K) * h := by
    dsimp [h]
    rw [subst_sub (hasSubst_mahlerArg K p)]
    have h1 : L₁.1.subst (mahlerArg K p) = C (p : K) * L₁.1 :=
      congrArg Subtype.val hmahler_L₁
    have h2 : L₂.1.subst (mahlerArg K p) = C (p : K) * L₂.1 :=
      congrArg Subtype.val (mahler_padicLogDisc (K := K) hp hp_norm)
    rw [h1, h2, mul_sub]
  have hh0 : coeff 0 h = 0 := by
    dsimp [h, L₁, L₂]
    rw [map_sub]
    have hc1 : coeff 0 (X * ((pollackPlusHalfLog K p hp hp_norm).1 *
        (pollackMinusHalfLog K p hp hp_norm).1)) = 0 := coeff_zero_X_mul _
    have hc2 : coeff 0 (PowerSeries.log K) = 0 := by simp
    change coeff 0 (X * (_ * _)) - coeff 0 (PowerSeries.log K) = 0
    rw [hc1, hc2, sub_self]
  have hh1 : coeff 1 h = 0 := by
    dsimp [h, L₁, L₂]
    rw [map_sub]
    have hs1 : coeff 0 (pollackPlusHalfLog K p hp hp_norm).1 = 1 := by
      have hm := congrFun (congrFun (coeff_zero_normLogMatrix (K := K) hp hp_norm (a := 0)
        (dvd_zero _)) 0) 0
      simpa [pollackPlusHalfLog] using hm
    have hs2 : coeff 0 (pollackMinusHalfLog K p hp hp_norm).1 = 1 := by
      have hm := congrFun (congrFun (coeff_zero_normLogMatrix (K := K) hp hp_norm (a := 0)
        (dvd_zero _)) 1) 1
      simpa [pollackMinusHalfLog] using hm
    have hc1 : coeff 1 (X * ((pollackPlusHalfLog K p hp hp_norm).1 *
        (pollackMinusHalfLog K p hp hp_norm).1)) = 1 := by
      rw [coeff_succ_X_mul, coeff_zero_eq_constantCoeff, map_mul,
        ← coeff_zero_eq_constantCoeff_apply, ← coeff_zero_eq_constantCoeff_apply, hs1, hs2, mul_one]
    change coeff 1 (X * (_ * _)) - coeff 1 (PowerSeries.log K) = 0
    rw [hc1, PowerSeries.coeff_one_log, sub_self]
  have hu_fact : mahlerArg K p = X * (phiStepDisc (K := K) p 0).1 := by
    have hval := congrArg Subtype.val (discX_mul_phiStepDisc_zero (K := K) p)
    simpa [mahlerArg] using hval.symm
  have hQ0 : constantCoeff (phiStepDisc (K := K) p 0).1 = (p : K) := by
    rw [← coeff_zero_eq_constantCoeff_apply, ← evalDiscHom_zero_eq_coeff_zero]
    unfold phiStepDisc
    rw [map_sum]
    simp [evalDiscHom_X]
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      rcases n with _ | _ | m
      · exact hh0
      · exact hh1
      · set N := m + 2
        have hN2 : 2 ≤ N := by omega
        have hlhs : coeff N (h.subst (mahlerArg K p)) = coeff N h * (p : K) ^ N := by
          rw [coeff_subst' (hasSubst_mahlerArg K p)]
          rw [finsum_eq_single _ N]
          · rw [smul_eq_mul]; congr 1
            rw [hu_fact, mul_pow, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self,
              coeff_zero_eq_constantCoeff, map_pow, hQ0]
          · intro d hd_ne
            rcases lt_trichotomy d N with hlt | rfl | hgt
            · rw [ih d hlt, zero_smul]
            · exact (hd_ne rfl).elim
            · rw [hu_fact, mul_pow, coeff_X_pow_mul']
              simp [not_le.mpr hgt]
        have hrhs : coeff N (h.subst (mahlerArg K p)) = (p : K) * coeff N h := by
          rw [hh_mahler, coeff_C_mul]
        have heq : coeff N h * ((p : K) ^ N - (p : K)) = 0 := by
          linear_combination hlhs.symm.trans hrhs
        have hp_lt : p < p ^ N := by
          calc p = p ^ 1 := (pow_one p).symm
            _ < p ^ N := Nat.pow_lt_pow_right hp.one_lt (by omega)
        have hne : (p : K) ^ N - (p : K) ≠ 0 := by
          intro h0
          have hcast : ((p ^ N : ℕ) : K) = (p : K) := by
            simpa using sub_eq_zero.mp h0
          exact hp_lt.ne' (Nat.cast_injective hcast)
        exact (mul_eq_zero.mp heq).resolve_right hne

/-- **Negative-Trace Symmetry of `S_a(X)`**:
`S_{-a}(X) = diag(1, -1) S_a(X) diag(1, -1)`. -/
theorem normLogMatrix_neg_trace {p : ℕ} (hp : Nat.Prime p)
    (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹) {a : ℤ} (ha : (p : ℤ) ∣ a) :
    normLogMatrix K p (-a) hp hp_norm (dvd_neg.mpr ha) =
      (!![(1 : K), 0; 0, -1]).map discC *
        normLogMatrix K p a hp hp_norm ha *
        (!![(1 : K), 0; 0, -1]).map discC := by
  have hr0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hr1 : (1 / 2 : ℝ) < 1 := by norm_num
  let J : Matrix (Fin 2) (Fin 2) K := !![(1 : K), 0; 0, -1]
  let Jd : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) := J.map discC
  have hJ_sq : J * J = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [J, Matrix.mul_apply, Fin.sum_univ_two]
  have hJd_sq : Jd * Jd = 1 := by
    dsimp [Jd]; rw [← matrix_map_discC_mul, hJ_sq, matrix_map_discC_one]
  have hcol : ∀ n : ℕ, Jd * colHnDisc p a n * Jd = (-1 : OpenUnitDiscSeries K) ^ n • colHnDisc p (-a) n := by
    intro n
    induction n with
    | zero =>
        simp only [colHnDisc, Matrix.mul_one, hJd_sq, pow_zero, one_smul]
    | succ n ih =>
        have hstep : Jd * colStepDisc p a n * Jd = -colStepDisc p (-a) n := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [Jd, J, colStepDisc, Matrix.mul_apply, Fin.sum_univ_two, discC]
        calc Jd * (colHnDisc p a n * colStepDisc p a n) * Jd
            = (Jd * colHnDisc p a n * 1) * colStepDisc p a n * Jd := by simp [Matrix.mul_assoc]
          _ = (Jd * colHnDisc p a n * (Jd * Jd)) * colStepDisc p a n * Jd := by rw [hJd_sq]
          _ = (Jd * colHnDisc p a n * Jd) * (Jd * colStepDisc p a n * Jd) := by
              simp [Matrix.mul_assoc]
          _ = ((-1 : OpenUnitDiscSeries K) ^ n • colHnDisc p (-a) n) * (-colStepDisc p (-a) n) := by
              rw [ih, hstep]
          _ = (-1 : OpenUnitDiscSeries K) ^ (n + 1) • (colHnDisc p (-a) n * colStepDisc p (-a) n) := by
              rw [pow_succ]; refine Matrix.ext fun i j ↦ ?_
              simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have hinv : ∀ n : ℕ,
      J * (colConstMatrixInv K p a) ^ n * J = (-1 : K) ^ n • (colConstMatrixInv K p (-a)) ^ n := by
    intro n
    induction n with
    | zero => simp [hJ_sq]
    | succ n ih =>
        have hstep : J * colConstMatrixInv K p a * J = -colConstMatrixInv K p (-a) := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [J, colConstMatrixInv, Matrix.mul_apply, Fin.sum_univ_two]
        calc J * ((colConstMatrixInv K p a) ^ n * colConstMatrixInv K p a) * J
            = (J * (colConstMatrixInv K p a) ^ n * 1) * colConstMatrixInv K p a * J := by
              simp [Matrix.mul_assoc]
          _ = (J * (colConstMatrixInv K p a) ^ n * (J * J)) * colConstMatrixInv K p a * J := by
              rw [hJ_sq]
          _ = (J * (colConstMatrixInv K p a) ^ n * J) * (J * colConstMatrixInv K p a * J) := by
              simp [Matrix.mul_assoc]
          _ = ((-1 : K) ^ n • (colConstMatrixInv K p (-a)) ^ n) * (-colConstMatrixInv K p (-a)) := by
              rw [ih, hstep]
          _ = (-1 : K) ^ (n + 1) • ((colConstMatrixInv K p (-a)) ^ n * colConstMatrixInv K p (-a)) := by
              rw [pow_succ]; ext i j; simp [Matrix.mul_apply, Fin.sum_univ_two]; ring
  have happrox : ∀ n : ℕ, normLogApprox K p (-a) n = Jd * normLogApprox K p a n * Jd := by
    intro n
    unfold normLogApprox
    calc colHnDisc p (-a) n * ((colConstMatrixInv K p (-a)) ^ n).map discC
        = ((-1 : OpenUnitDiscSeries K) ^ n • colHnDisc p (-a) n) *
            (((-1 : K) ^ n • (colConstMatrixInv K p (-a)) ^ n).map discC) := by
          refine Matrix.ext fun i j ↦ ?_
          simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply, Matrix.map_apply,
            smul_eq_mul, discC, map_mul, map_pow, map_neg, map_one]
          have hsq : (-1 : OpenUnitDiscSeries K) ^ n * (-1 : OpenUnitDiscSeries K) ^ n = 1 := by
            have h1 : (-1 : OpenUnitDiscSeries K) * -1 = 1 := by ring
            rw [← mul_pow, h1, one_pow]
          calc colHnDisc p (-a) n i 0 * (algebraMap K _) (((colConstMatrixInv K p (-a)) ^ n) 0 j) +
                colHnDisc p (-a) n i 1 * (algebraMap K _) (((colConstMatrixInv K p (-a)) ^ n) 1 j)
              = ((-1 : OpenUnitDiscSeries K) ^ n * (-1 : OpenUnitDiscSeries K) ^ n) *
                  (colHnDisc p (-a) n i 0 *
                    (algebraMap K _) (((colConstMatrixInv K p (-a)) ^ n) 0 j) +
                  colHnDisc p (-a) n i 1 *
                    (algebraMap K _) (((colConstMatrixInv K p (-a)) ^ n) 1 j)) := by
                rw [hsq, one_mul]
            _ = _ := by ring
      _ = (Jd * colHnDisc p a n * Jd) *
            (Jd * ((colConstMatrixInv K p a) ^ n).map discC * Jd) := by
          rw [← hcol n, ← hinv n]
          dsimp [Jd]
          rw [matrix_map_discC_mul, matrix_map_discC_mul]
      _ = Jd * (colHnDisc p a n * ((colConstMatrixInv K p a) ^ n).map discC) * Jd := by
          calc (Jd * colHnDisc p a n * Jd) *
                (Jd * ((colConstMatrixInv K p a) ^ n).map discC * Jd)
              = Jd * colHnDisc p a n * (Jd * Jd) *
                  ((colConstMatrixInv K p a) ^ n).map discC * Jd := by simp [Matrix.mul_assoc]
            _ = Jd * (colHnDisc p a n * ((colConstMatrixInv K p a) ^ n).map discC) * Jd := by
                rw [hJd_sq, Matrix.mul_one]; simp [Matrix.mul_assoc]
  have hJ00 : ∀ M : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K), (Jd * M * Jd) 0 0 = M 0 0 :=
    fun M ↦ by simp [Jd, J, Matrix.mul_apply, Fin.sum_univ_two, discC]
  have hJ01 : ∀ M : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K), (Jd * M * Jd) 0 1 = -M 0 1 :=
    fun M ↦ by simp [Jd, J, Matrix.mul_apply, Fin.sum_univ_two, discC]; ring
  have hJ10 : ∀ M : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K), (Jd * M * Jd) 1 0 = -M 1 0 :=
    fun M ↦ by simp [Jd, J, Matrix.mul_apply, Fin.sum_univ_two, discC]; ring
  have hJ11 : ∀ M : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K), (Jd * M * Jd) 1 1 = M 1 1 :=
    fun M ↦ by simp [Jd, J, Matrix.mul_apply, Fin.sum_univ_two, discC]; ring
  refine Matrix.ext fun i j ↦ ?_
  refine eq_of_tendsto_discNorm_sub_zero
    (F := fun N ↦ normLogApprox K p (-a) N i j) hr0 hr1
    (tendsto_normLogApprox p (-a) hp hp_norm (dvd_neg.mpr ha) i j hr0 hr1) ?_
  have hrew : ∀ N : ℕ, normLogApprox K p (-a) N i j = (Jd * normLogApprox K p a N * Jd) i j :=
    fun N ↦ congrFun (congrFun (happrox N) i) j
  simp only [hrew]
  change Tendsto (fun N ↦ discNorm ((Jd * normLogMatrix K p a hp hp_norm ha * Jd) i j -
    (Jd * normLogApprox K p a N * Jd) i j) (1 / 2)) atTop (nhds 0)
  fin_cases i <;> fin_cases j
  · simp only [Fin.zero_eta, hJ00]
    exact tendsto_normLogApprox p a hp hp_norm ha 0 0 hr0 hr1
  · simp only [Fin.zero_eta, Fin.mk_one, hJ01]
    refine (tendsto_normLogApprox p a hp hp_norm ha 0 1 hr0 hr1).congr fun N ↦ ?_
    rw [← discNorm_neg]; congr 1; abel
  · simp only [Fin.mk_one, Fin.zero_eta, hJ10]
    refine (tendsto_normLogApprox p a hp hp_norm ha 1 0 hr0 hr1).congr fun N ↦ ?_
    rw [← discNorm_neg]; congr 1; abel
  · simp only [Fin.mk_one, hJ11]
    exact tendsto_normLogApprox p a hp hp_norm ha 1 1 hr0 hr1

/-- Sprung's literal `2 × 2` rigid-analytic logarithm matrix
`Log_{α,β}(1 + X) = (lim_{n → ∞} H_n(X) A_a^{-(n + c(p))}) [[1, 1], [-α⁻¹, -β⁻¹]]`
([Sprung 2012, Definition 6.8](https://arxiv.org/pdf/0903.3419#page=16)), obtained via the exact
matrix intertwining `H_n(X) A_a^{-n} = S_{a, n}(X) Y_a`. -/
def sprungLogMatrix (K : Type*) [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K]
    (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (hp_norm : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (ha : (p : ℤ) ∣ a) (α β : K) : Matrix (Fin 2) (Fin 2) (OpenUnitDiscSeries K) :=
  normLogMatrix K p a hp hp_norm ha *
    ((sprungYtilde K a) * (sprungConstMatrixInv K p a) ^ sprungCExp p *
      !![(1 : K), 1; -α⁻¹, -β⁻¹]).map discC

omit [CompleteSpace K] in
/-- Exact step-level intertwining `H_n(X) A_a^{-n} = S_{a, n}(X) Y_a` justifying the factorization
of Sprung's `Log_{α,β}(1 + X)` through `S_a(X)`. -/
theorem sprungHn_mul_inv_eq_normLogApprox_mul_ytilde {p : ℕ} (hp : p ≠ 0) (a : ℤ) (n : ℕ) :
    sprungHnDisc (K := K) p a n * ((sprungConstMatrixInv K p a) ^ n).map discC =
      normLogApprox K p a n * (sprungYtilde K a).map discC := by
  have hpK : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp
  have hcol_inter : ∀ m : ℕ,
      sprungHnDisc (K := K) p a m = colHnDisc p a m * (sprungYtilde K a).map discC := by
    intro m
    induction m with
    | zero => simp [sprungHnDisc, colHnDisc]
    | succ m ih =>
        have hstep : (sprungYtilde K a).map (discC (K := K)) * sprungStepDisc p a m =
            colStepDisc p a m * (sprungYtilde K a).map discC := by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [sprungYtilde, sprungStepDisc, colStepDisc, Matrix.mul_apply, Fin.sum_univ_two,
              discC]
        rw [sprungHnDisc, ih, Matrix.mul_assoc, hstep, ← Matrix.mul_assoc, ← colHnDisc]
  have hinv_inter : ∀ m : ℕ,
      sprungYtilde K a * (sprungConstMatrixInv K p a) ^ m =
        (colConstMatrixInv K p a) ^ m * sprungYtilde K a := by
    have h1 : sprungYtilde K a * sprungConstMatrixInv K p a =
        colConstMatrixInv K p a * sprungYtilde K a := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [sprungYtilde, sprungConstMatrixInv, colConstMatrixInv, Matrix.mul_apply,
          Fin.sum_univ_two, hpK] <;> ring
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        rw [pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← pow_succ]
  unfold normLogApprox
  rw [hcol_inter n, Matrix.mul_assoc, ← matrix_map_discC_mul, hinv_inter n,
    matrix_map_discC_mul, Matrix.mul_assoc]

end CompleteNormLogMatrix

end NormLogMatrixAndHalfLogs

end TruthMines.SupersingularPadicLTranscendence

end
