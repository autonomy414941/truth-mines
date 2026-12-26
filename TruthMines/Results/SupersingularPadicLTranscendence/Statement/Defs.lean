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
lemma discC_zero : discC (0 : K) = 0 := map_zero _

@[simp]
lemma discC_one : discC (1 : K) = 1 := map_one _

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
    change ‖coeff n (C c)‖ * r ^ n ≤ ‖c‖
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · simp [coeff_C, hn]
  · have h0 := coeff_norm_mul_pow_le_discNorm (discC c) hr0 hr1 0
    change ‖coeff 0 (C c)‖ * r ^ 0 ≤ discNorm (discC c) r at h0
    simpa using h0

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

/-- `(1 + X)^{p^k} - 1 ∈ OpenUnitDiscSeries K`. -/
def discOmega (p k : ℕ) : OpenUnitDiscSeries K :=
  (1 + discX K) ^ (p ^ k) - 1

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

end CompleteNormLogMatrix

end NormLogMatrixAndHalfLogs

end TruthMines.SupersingularPadicLTranscendence

end
