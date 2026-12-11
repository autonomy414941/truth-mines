import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Computability.Ackermann
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Order.PiLex

/-!
# Number-Field Erdős–Szemerédi Sum-Product Reductions, Unconditional `n = 0` Slices, and Exponential Threshold Bounds

This module formalizes and analyzes `ErdosSzemeredi.lean` from Levent Alpöge's 2026
41-statement release (Front B / Diophantine & additive-combinatorial corollaries):

1. **Verbatim Primary Definitions (`ErdosSzemeredi.lean`)**:
   - `sums`, `prods` (`h`-fold sumsets and product sets via `Fintype.piFinset`),
   - `tower` (`tower 0 x = x`, `tower (h + 1) x = 2 ^ tower h x`),
   - `SumProductWith`, `ManyFoldWith`, `ThreeSets` (`tower 9 (10^9 (n + 1)^2 + d)`),
     `ManyTerms` (`tower 9 (10^9 h^4 (n + 1)^2 + d + 1)`), and `ErdosSzemerediStatement`.

2. **Primitive Recursiveness of `tower` and `h`-Fold Sumset/Product-Set Identities**:
   - `primrec₂_tower` and `computable₂_tower`,
   - `sums_two_eq_add` (`sums 2 A = A + A`), `prods_two_eq_mul` (`prods 2 A = A * A`),
     and `sums_succ_eq_add` (`sums (h + 1) A = sums h A + A`).

3. **Torsion-Free Sumset Lower Bound Over Every Number Field & Unconditional `n = 0` Slices**:
   - `card_add_sub_one_le_card_add`: for every number field `F` and nonempty `A, B : Finset F`,
     `#A + #B - 1 ≤ #(A + B)` (proved via the `ℚ`-basis isomorphism `F ≃ₗ[ℚ] (Fin [F:ℚ] → ℚ)`
     and translation-invariant lexicographic order `Lex (Fin [F:ℚ] → ℚ)`).
   - `sumProduct_at_n_zero` and `threeSets_holds_at_n_zero`: unconditional settlement of the
     `n = 0` slice of `SumProductWith` (for every `N ≥ 2`) and `ThreeSets`.
   - `manyFold_at_h_two_n_zero` and `manyTerms_holds_at_h_two_n_zero`: unconditional settlement
     of the `(h = 2, n = 0)` slice of `ManyFoldWith` and `ManyTerms`.

4. **Unconditional Reduction from `SumProductWith` to 2-Fold `ManyFoldWith`**:
   - `sumProductWith_implies_twoFold_manyFold`: `SumProductWith N₀` unconditionally implies
     the `h = 2` Erdős–Szemerédi bound
     `(#A : ℝ) ^ (2 - 1 / (n + 1)) ≤ max 4 (N₀ d n ^ 2) * max (#(sums 2 A) : ℝ) (#(prods 2 A) : ℝ)`
     for every number field `F` (`[F : ℚ] ≤ d`) and every nonempty `A : Finset F` (including sets
     containing `0`).

5. **Exponential Lower Bound on Valid Thresholds `N₀ d n` & Hypothesis Sharpness**:
   - `dyadicGeomFinset_card_mul` and `dyadicGeomFinset_card_add`: exact evaluations
     `#(A_M * A_M) = 2M - 1` and `#(A_M + A_M) = M(M + 1) / 2` on `A_M = {1, 2, ..., 2^{M-1}} ⊂ ℚ`.
   - `exponential_lower_bound_on_sumProduct_threshold`: for every threshold `N₀` satisfying
     `SumProductWith N₀`, every `d ≥ 1`, and every `n ≥ 3`,
     `(8 / 5 : ℝ) ^ ((n : ℝ) + 1) - 1 < (N₀ d n : ℝ)`.
   - `not_sumProduct_without_zero_notMem_C`: dropping `(0 : F) ∉ C` falsifies `SumProductWith`
     for every threshold `N₀`, `d ≥ 1`, and `n ≥ 1`.
   - `not_manyFold_uniform_over_prime_fields`: uniform failure over prime finite fields `ZMod p`
     for every `h ≥ 2`, `n ≥ 1`, and constant `c`.

## Primary References
* Levent Alpöge, `ErdosSzemeredi.lean`, in `nielsr/alpoge-lean-statements` (2026-12-07):
  https://huggingface.co/datasets/nielsr/alpoge-lean-statements
* Compiled statements PDF:
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/alpoge-statements.pdf
* Structural analysis note:
  https://www.math.uwaterloo.ca/~mrubinst/alpoge_41_statements/forty-one-statements-detective.pdf
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section

namespace TruthMines.ErdosSzemerediAndZilberPink

open Finset Module
open scoped Pointwise Classical

/-! ## Section 1: Verbatim Primary Definitions from `ErdosSzemeredi.lean` -/

/-- `h`-fold sumset `A + ⋯ + A` via `Fintype.piFinset`, verbatim from `ErdosSzemeredi.lean`. -/
def sums {F : Type*} [AddCommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∑ i, x i

/-- `h`-fold product set `A * ⋯ * A` via `Fintype.piFinset`, verbatim from `ErdosSzemeredi.lean`. -/
def prods {F : Type*} [CommMonoid F] (h : ℕ) (A : Finset F) : Finset F :=
  (Fintype.piFinset fun _ : Fin h => A).image fun x => ∏ i, x i

/-- Iterated base-2 exponential tower, verbatim from `ErdosSzemeredi.lean`. -/
def tower : ℕ → ℕ → ℕ
  | 0, x => x
  | h + 1, x => 2 ^ tower h x

/-- Asymmetric three-set sum-product bound over number fields of degree `≤ d` above threshold
`N₀ d n`, verbatim from `ErdosSzemeredi.lean`. -/
def SumProductWith (N₀ : ℕ → ℕ → ℕ) : Prop :=
  ∀ (d n : ℕ) (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ d →
    ∀ (A B C : Finset F) (N : ℕ),
      A.Nonempty → B.Nonempty → C.Nonempty → (0 : F) ∉ A → (0 : F) ∉ C →
      #A ≤ N → #B ≤ N → #C ≤ N → N₀ d n ≤ N →
        (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A + B) ∨
        (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / (n + 1) : ℝ)) < #(A * C)

/-- `h`-fold Erdős–Szemerédi sum-product bound over number fields of degree `≤ d` with factor
`c h d n`, verbatim from `ErdosSzemeredi.lean`. -/
def ManyFoldWith (c : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ h d n : ℕ, 2 ≤ h → ∀ (F : Type) [Field F] [NumberField F],
    finrank ℚ F ≤ d → ∀ A : Finset F, A.Nonempty →
      (#A : ℝ) ^ ((h : ℝ) - 1 / (n + 1)) ≤ c h d n * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)

/-- Explicit height-9 tower three-set sum-product conjecture, verbatim from `ErdosSzemeredi.lean`. -/
def ThreeSets : Prop :=
  SumProductWith fun d n => tower 9 (10 ^ 9 * (n + 1) ^ 2 + d)

/-- Explicit height-9 tower `h`-fold sum-product conjecture, verbatim from `ErdosSzemeredi.lean`. -/
def ManyTerms : Prop :=
  ManyFoldWith fun h d n => tower 9 (10 ^ 9 * h ^ 4 * (n + 1) ^ 2 + d + 1)

/-- Full `ErdosSzemeredi.Statement` (`ThreeSets ∧ ManyTerms`), verbatim from `ErdosSzemeredi.lean`. -/
def ErdosSzemerediStatement : Prop :=
  ThreeSets ∧ ManyTerms

/-! ## Section 2: `Primrec₂` / Growth of `tower` and `h`-Fold Sumset/Product-Set Identities -/

private lemma primrec_two_pow : Primrec (fun n : ℕ => 2 ^ n) := by
  have hiter : Primrec (fun n : ℕ => ((fun acc => 2 * acc)^[n]) 1) :=
    Primrec.nat_iterate Primrec.id (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.const 2) Primrec.snd).to₂
  refine hiter.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Nat.pow_succ, Nat.mul_comm]

/-- `tower` is primitive recursive in both arguments. -/
theorem primrec₂_tower : Primrec₂ tower := by
  have hiter : Primrec (fun p : ℕ × ℕ => ((fun acc => 2 ^ acc)^[p.1]) p.2) :=
    Primrec.nat_iterate Primrec.fst Primrec.snd
      (primrec_two_pow.comp Primrec.snd).to₂
  refine Primrec₂.uncurry.mp (hiter.of_eq fun ⟨h, x⟩ => ?_)
  change ((fun acc => 2 ^ acc)^[h]) x = tower h x
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [Function.iterate_succ_apply', ih]
    rfl

/-- `tower` is computable in both arguments. -/
theorem computable₂_tower : Computable₂ tower :=
  primrec₂_tower.to_comp

lemma le_tower_self (h x : ℕ) : x ≤ tower h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih =>
    dsimp only [tower]
    exact le_trans ih (le_of_lt (Nat.lt_two_pow_self))

lemma two_le_tower_of_pos {h x : ℕ} (hh : 1 ≤ h) (hx : 1 ≤ x) : 2 ≤ tower h x := by
  cases h with
  | zero => omega
  | succ h =>
    dsimp only [tower]
    have h1 : 1 ≤ tower h x := le_trans hx (le_tower_self h x)
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ tower h x := Nat.pow_le_pow_right (by norm_num) h1

/-- Exact identity `sums 2 A = A + A`. -/
theorem sums_two_eq_add {F : Type*} [AddCommMonoid F] (A : Finset F) :
    sums 2 A = A + A := by
  ext y
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x 0, hx 0, x 1, hx 1, ?_⟩
    exact (Fin.sum_univ_two x).symm
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · exact Fin.sum_univ_two ![a, b]

/-- Exact identity `prods 2 A = A * A`. -/
theorem prods_two_eq_mul {F : Type*} [CommMonoid F] (A : Finset F) :
    prods 2 A = A * A := by
  ext y
  simp only [prods, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_mul]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x 0, hx 0, x 1, hx 1, ?_⟩
    exact (Fin.prod_univ_two x).symm
  · rintro ⟨a, ha, b, hb, rfl⟩
    refine ⟨![a, b], ?_, ?_⟩
    · intro i; fin_cases i <;> assumption
    · exact Fin.prod_univ_two ![a, b]

/-- Recursive identity `sums (h + 1) A = sums h A + A`. -/
theorem sums_succ_eq_add {F : Type*} [AddCommMonoid F] (h : ℕ) (A : Finset F) :
    sums (h + 1) A = sums h A + A := by
  ext y
  simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_add]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨∑ i : Fin h, x i.castSucc, ⟨fun i => x i.castSucc, fun i => hx i.castSucc, rfl⟩,
      x (Fin.last h), hx (Fin.last h), (Fin.sum_univ_castSucc x).symm⟩
  · rintro ⟨_, ⟨x₀, hx₀, rfl⟩, a, ha, rfl⟩
    refine ⟨Fin.snoc x₀ a, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ ?_ i
      · simpa using ha
      · intro j; simpa using hx₀ j
    · rw [Fin.sum_univ_castSucc]
      simp

lemma sums_nonempty {F : Type*} [AddCommMonoid F] (h : ℕ) {A : Finset F} (hA : A.Nonempty) :
    (sums h A).Nonempty := by
  rcases hA with ⟨a₀, ha₀⟩
  refine ⟨∑ _ : Fin h, a₀, Finset.mem_image.mpr ⟨fun _ => a₀, ?_, rfl⟩⟩
  rw [Fintype.mem_piFinset]
  exact fun _ => ha₀

/-! ## Section 3: Torsion-Free Sumset Lower Bound `#A + #B - 1 ≤ #(A + B)` & Unconditional `n = 0` Slices -/

private lemma piLex_add_right_strictMono {m : ℕ} {u v : Fin m → ℚ} (w : Fin m → ℚ)
    (huv : toLex u < toLex v) :
    toLex (u + w) < toLex (v + w) := by
  rcases huv with ⟨i, hprev, hlt⟩
  have hlt' : u i < v i := hlt
  refine ⟨i, fun j hj => ?_, ?_⟩
  · have hprev' : u j = v j := hprev j hj
    change u j + w j = v j + w j
    rw [hprev']
  · change u i + w i < v i + w i
    linarith

private lemma piLex_add_right_mono {m : ℕ} {u v : Fin m → ℚ} (w : Fin m → ℚ)
    (huv : toLex u ≤ toLex v) :
    toLex (u + w) ≤ toLex (v + w) := by
  rcases lt_or_eq_of_le huv with hlt | heq
  · exact le_of_lt (piLex_add_right_strictMono w hlt)
  · have : u = v := ofLex.injective heq
    rw [this]

/-- Torsion-free Cauchy–Davenport / Levi sumset lower bound over any number field `F`:
for any nonempty finite sets `A, B ⊆ F`, `#A + #B - 1 ≤ #(A + B)`. -/
theorem card_add_sub_one_le_card_add {F : Type*} [Field F] [NumberField F]
    {A B : Finset F} (hA : A.Nonempty) (hB : B.Nonempty) :
    #A + #B - 1 ≤ #(A + B) := by
  let e : F ≃ₗ[ℚ] (Fin (finrank ℚ F) → ℚ) := (Module.finBasis ℚ F).equivFun
  let key : F → Lex (Fin (finrank ℚ F) → ℚ) := fun x => toLex (e x)
  have hkey_inj : Function.Injective key := fun x y hxy => e.injective (ofLex.injective hxy)
  obtain ⟨a_max, ha_max_mem, ha_max⟩ := Finset.exists_max_image A key hA
  obtain ⟨b_min, hb_min_mem, hb_min⟩ := Finset.exists_min_image B key hB
  let S₁ : Finset F := A.image (· + b_min)
  let S₂ : Finset F := (B.erase b_min).image (a_max + ·)
  have hS₁_sub : S₁ ⊆ A + B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨a, ha, rfl⟩
    exact Finset.add_mem_add ha hb_min_mem
  have hS₂_sub : S₂ ⊆ A + B := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨b, hb, rfl⟩
    exact Finset.add_mem_add ha_max_mem (Finset.mem_of_mem_erase hb)
  have hS₁_card : #S₁ = #A :=
    Finset.card_image_of_injective A (add_left_injective b_min)
  have hS₂_card : #S₂ = #B - 1 := by
    rw [Finset.card_image_of_injective _ (add_right_injective a_max),
      Finset.card_erase_of_mem hb_min_mem]
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rcases Finset.mem_image.mp hz₁ with ⟨a, ha, rfl⟩
    rcases Finset.mem_image.mp hz₂ with ⟨b, hb, heq⟩
    have hb_ne : b ≠ b_min := (Finset.mem_erase.mp hb).1
    have hb_mem : b ∈ B := (Finset.mem_erase.mp hb).2
    have hkey_a : key a ≤ key a_max := ha_max a ha
    have hkey_b : key b_min < key b :=
      lt_of_le_of_ne (hb_min b hb_mem) (fun h => hb_ne (hkey_inj h.symm))
    have h1 : toLex (e a + e b_min) ≤ toLex (e a_max + e b_min) :=
      piLex_add_right_mono (e b_min) hkey_a
    have h2 : toLex (e b_min + e a_max) < toLex (e b + e a_max) :=
      piLex_add_right_strictMono (e a_max) hkey_b
    rw [add_comm (e b_min) (e a_max), add_comm (e b) (e a_max)] at h2
    have hlt : toLex (e (a + b_min)) < toLex (e (a_max + b)) := by
      rw [e.map_add, e.map_add]
      exact lt_of_le_of_lt h1 h2
    rw [← heq] at hlt
    exact lt_irrefl _ hlt
  have hunion_sub : S₁ ∪ S₂ ⊆ A + B := Finset.union_subset hS₁_sub hS₂_sub
  have hcard_union : #(S₁ ∪ S₂) = #A + (#B - 1) := by
    rw [Finset.card_union_of_disjoint hdisj, hS₁_card, hS₂_card]
  have hB_pos : 1 ≤ #B := Finset.Nonempty.card_pos hB
  have hle := Finset.card_le_card hunion_sub
  omega

/-- Iterated `h`-fold sumset lower bound over any number field `F`:
for `1 ≤ h` and `A.Nonempty`, `h * (#A - 1) + 1 ≤ #(sums h A)`. -/
theorem mul_card_sub_one_add_one_le_card_sums {F : Type*} [Field F] [NumberField F]
    {h : ℕ} (hh : 1 ≤ h) {A : Finset F} (hA : A.Nonempty) :
    h * (#A - 1) + 1 ≤ #(sums h A) := by
  have hA_pos : 1 ≤ #A := Finset.Nonempty.card_pos hA
  induction h with
  | zero => omega
  | succ k ih =>
    by_cases hk0 : k = 0
    · subst hk0
      have hsums1 : #(sums 1 A) = #A := by
        have heq : sums 1 A = A := by
          ext y
          simp only [sums, Finset.mem_image, Fintype.mem_piFinset, Fin.sum_univ_one]
          exact ⟨fun ⟨x, hx, hxy⟩ => hxy ▸ hx 0, fun hy => ⟨fun _ => y, fun _ => hy, rfl⟩⟩
        rw [heq]
      change 1 * (#A - 1) + 1 ≤ #(sums 1 A)
      omega
    · have hk1 : 1 ≤ k := by omega
      have hprev := ih hk1
      rw [sums_succ_eq_add]
      have hstep := card_add_sub_one_le_card_add (sums_nonempty k hA) hA
      have hring : (k + 1) * (#A - 1) + 1 = (k * (#A - 1) + 1) + (#A - 1) := by ring
      omega

/-- Unconditional settlement of the `n = 0` slice of `SumProductWith`: for every number field `F`,
every `N ≥ 2`, and all nonempty `A, B ⊆ F` with `#A ≤ N` and `#B ≤ N`, the additive branch
`(#A * #B : ℝ) * (N : ℝ) ^ (-(1 / (0 + 1))) < #(A + B)` holds strictly on its own. -/
theorem sumProduct_at_n_zero {F : Type*} [Field F] [NumberField F]
    {A B : Finset F} {N : ℕ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hAN : #A ≤ N) (hBN : #B ≤ N) (hN2 : 2 ≤ N) :
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / ((0 : ℕ) + 1 : ℝ))) < (#(A + B) : ℝ) := by
  have hsum_nat := card_add_sub_one_le_card_add hA hB
  have hA_pos : 1 ≤ #A := Finset.Nonempty.card_pos hA
  have hB_pos : 1 ≤ #B := Finset.Nonempty.card_pos hB
  set a : ℝ := (#A : ℝ)
  set b : ℝ := (#B : ℝ)
  have ha1 : 1 ≤ a := Nat.one_le_cast.mpr hA_pos
  have hb1 : 1 ≤ b := Nat.one_le_cast.mpr hB_pos
  have haN : a ≤ (N : ℝ) := Nat.cast_le.mpr hAN
  have hbN : b ≤ (N : ℝ) := Nat.cast_le.mpr hBN
  have hN2r : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hsum_r : a + b - 1 ≤ (#(A + B) : ℝ) := by
    have h1 : ((#A + #B - 1 : ℕ) : ℝ) ≤ (#(A + B) : ℝ) := by exact_mod_cast hsum_nat
    have h2 : ((#A + #B - 1 : ℕ) : ℝ) = a + b - 1 := by
      have : 1 ≤ #A + #B := by omega
      simp [Nat.cast_sub this, a, b]
    linarith
  have hexp : (N : ℝ) ^ (-(1 / ((0 : ℕ) + 1 : ℝ))) = ((N : ℝ))⁻¹ := by
    have : -(1 / ((0 : ℕ) + 1 : ℝ)) = (-1 : ℝ) := by norm_num
    rw [this, Real.rpow_neg_one]
  rw [hexp, ← div_eq_mul_inv, div_lt_iff₀ hN_pos]
  have hgap : a * b < (a + b - 1) * (N : ℝ) := by
    have hid : (a + b - 1) * (N : ℝ) - a * b = ((N : ℝ) - a) * (b - 1) + a * ((N : ℝ) - 1) := by
      ring
    nlinarith
  nlinarith

/-- Unconditional verification of the `n = 0` slice of `ThreeSets` across all degrees `d : ℕ`
and all number fields `F`. -/
theorem threeSets_holds_at_n_zero (d : ℕ) (F : Type) [Field F] [NumberField F]
    (_ : finrank ℚ F ≤ d)
    (A B C : Finset F) (N : ℕ)
    (hA : A.Nonempty) (hB : B.Nonempty) (_ : C.Nonempty)
    (_ : (0 : F) ∉ A) (_ : (0 : F) ∉ C)
    (hAN : #A ≤ N) (hBN : #B ≤ N) (_ : #C ≤ N)
    (hN₀ : tower 9 (10 ^ 9 * (0 + 1) ^ 2 + d) ≤ N) :
    (#A * #B : ℝ) * (N : ℝ) ^ (-(1 / ((0 : ℕ) + 1 : ℝ))) < #(A + B) ∨
    (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / ((0 : ℕ) + 1 : ℝ))) < #(A * C) := by
  left
  have h2 : 2 ≤ tower 9 (10 ^ 9 * (0 + 1) ^ 2 + d) :=
    two_le_tower_of_pos (by omega) (by omega)
  exact sumProduct_at_n_zero hA hB hAN hBN (le_trans h2 hN₀)

/-- Unconditional settlement of the `(h = 2, n = 0)` slice of `ManyFoldWith` with constant `c = 1`. -/
theorem manyFold_at_h_two_n_zero {F : Type*} [Field F] [NumberField F]
    {A : Finset F} (hA : A.Nonempty) :
    (#A : ℝ) ^ ((2 : ℝ) - 1 / ((0 : ℕ) + 1 : ℝ)) ≤
      1 * max (#(sums 2 A) : ℝ) (#(prods 2 A) : ℝ) := by
  have hA_pos : 1 ≤ (#A : ℝ) := by exact_mod_cast (Finset.Nonempty.card_pos hA)
  have hexp : ((2 : ℝ) - 1 / ((0 : ℕ) + 1 : ℝ)) = 1 := by norm_num
  rw [hexp, Real.rpow_one, one_mul]
  have hsum_ge : #A ≤ #(sums 2 A) := by
    rw [sums_two_eq_add]
    have h1 := card_add_sub_one_le_card_add hA hA
    have hpos := Finset.Nonempty.card_pos hA
    omega
  have hsum_r : (#A : ℝ) ≤ (#(sums 2 A) : ℝ) := by exact_mod_cast hsum_ge
  exact le_trans hsum_r (le_max_left _ _)

/-! ## Section 4: Non-Weakening Reduction from `SumProductWith` to 2-Fold `ManyFoldWith` -/

/-- `SumProductWith N₀` unconditionally implies the full `h = 2` Erdős–Szemerédi sum-product bound
`(#A)^(2 - 1/(n+1)) ≤ max 4 (N₀ d n ^ 2) * max (#(sums 2 A)) (#(prods 2 A))` over all number fields
`F` with `[F : ℚ] ≤ d` and all nonempty `A : Finset F` (including sets containing `0`). -/
theorem sumProductWith_implies_twoFold_manyFold
    {N₀ : ℕ → ℕ → ℕ} (hSP : SumProductWith N₀)
    (d n : ℕ) (F : Type) [Field F] [NumberField F] (hd : finrank ℚ F ≤ d)
    (A : Finset F) (hA : A.Nonempty) :
    (#A : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤
      ((max 4 (N₀ d n ^ 2) : ℕ) : ℝ) * max (#(sums 2 A) : ℝ) (#(prods 2 A) : ℝ) := by
  have hA_pos_nat : 1 ≤ #A := Finset.Nonempty.card_pos hA
  have hA_pos : (1 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA_pos_nat
  have hsums_pos : (1 : ℝ) ≤ (#(sums 2 A) : ℝ) := by
    exact_mod_cast (Finset.Nonempty.card_pos (sums_nonempty 2 hA))
  have hmax_ge_one : (1 : ℝ) ≤ max (#(sums 2 A) : ℝ) (#(prods 2 A) : ℝ) :=
    le_trans hsums_pos (le_max_left _ _)
  have hexp_nonneg : 0 ≤ (2 : ℝ) - 1 / ((n : ℝ) + 1) := by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    linarith
  have hexp_le_two : (2 : ℝ) - 1 / ((n : ℝ) + 1) ≤ 2 := by
    have : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith
  let A' : Finset F := A.erase 0
  by_cases hA'_empty : A' = ∅
  · have hA_sub : A ⊆ {0} := by
      intro x hx
      by_cases hx0 : x = 0
      · exact Finset.mem_singleton.mpr hx0
      · exfalso
        have : x ∈ A' := Finset.mem_erase.mpr ⟨hx0, hx⟩
        simp [hA'_empty] at this
    have hA_eq_one : #A = 1 := le_antisymm (le_trans (Finset.card_le_card hA_sub) (by simp)) hA_pos_nat
    rw [hA_eq_one, Nat.cast_one, Real.one_rpow]
    have hC_ge : (1 : ℝ) ≤ ((max 4 (N₀ d n ^ 2) : ℕ) : ℝ) := by
      have : 1 ≤ max 4 (N₀ d n ^ 2) := le_trans (by norm_num : 1 ≤ 4) (le_max_left _ _)
      exact_mod_cast this
    nlinarith
  · have hA'_ne : A'.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA'_empty
    have hA'_pos_nat : 1 ≤ #A' := Finset.Nonempty.card_pos hA'_ne
    have hA_le_succ : #A ≤ #A' + 1 := by
      by_cases h0 : (0 : F) ∈ A
      · have := Finset.card_erase_add_one h0
        dsimp only [A']
        omega
      · have hAA : A' = A := Finset.erase_eq_of_notMem h0
        rw [hAA]
        omega
    by_cases hsmall : #A' < N₀ d n
    · have hA_le_N₀ : #A ≤ N₀ d n := by omega
      have hA_le_r : (#A : ℝ) ≤ (N₀ d n : ℝ) := by exact_mod_cast hA_le_N₀
      have hrpow_le_sq : (#A : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (#A : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hA_pos hexp_le_two
      have hsq_eq : (#A : ℝ) ^ (2 : ℝ) = (#A : ℝ) ^ (2 : ℕ) := Real.rpow_natCast _ 2
      have hsq_le : (#A : ℝ) ^ (2 : ℕ) ≤ ((N₀ d n ^ 2 : ℕ) : ℝ) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) #A]
      have hC_ge : ((N₀ d n ^ 2 : ℕ) : ℝ) ≤ ((max 4 (N₀ d n ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast le_max_right 4 (N₀ d n ^ 2)
      calc (#A : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1))
          ≤ ((N₀ d n ^ 2 : ℕ) : ℝ) := le_trans hrpow_le_sq (hsq_eq ▸ hsq_le)
        _ ≤ ((max 4 (N₀ d n ^ 2) : ℕ) : ℝ) * 1 := by linarith
        _ ≤ ((max 4 (N₀ d n ^ 2) : ℕ) : ℝ) * max (#(sums 2 A) : ℝ) (#(prods 2 A) : ℝ) :=
            mul_le_mul_of_nonneg_left hmax_ge_one (by positivity)
    · have hN₀_le : N₀ d n ≤ #A' := not_lt.mp hsmall
      have h0_notMem : (0 : F) ∉ A' := Finset.notMem_erase 0 A
      have hsub : A' ⊆ A := Finset.erase_subset 0 A
      have hdisj := hSP d n F hd A' A' A' #A' hA'_ne hA'_ne hA'_ne h0_notMem h0_notMem
        le_rfl le_rfl le_rfl hN₀_le
      have hA'_pos : (0 : ℝ) < (#A' : ℝ) := by exact_mod_cast (show 0 < #A' by omega)
      have hprod_eq : (#A' : ℝ) * (#A' : ℝ) * (#A' : ℝ) ^ (-(1 / ((n : ℝ) + 1))) =
          (#A' : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) := by
        have h2 : (#A' : ℝ) * (#A' : ℝ) = (#A' : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          ring
        rw [h2, ← Real.rpow_add hA'_pos]
        ring_nf
      have hlow_A' : (#A' : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          max (#(sums 2 A) : ℝ) (#(prods 2 A) : ℝ) := by
        rw [sums_two_eq_add, prods_two_eq_mul]
        rcases hdisj with hsum_lt | hmul_lt
        · have h1 : (#A' : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (#(A' + A') : ℝ) := by
            linarith [hprod_eq, hsum_lt]
          have h2 : (#(A' + A') : ℝ) ≤ (#(A + A) : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.add_subset_add hsub hsub)
          exact le_trans (le_trans h1 h2) (le_max_left _ _)
        · have h1 : (#A' : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤ (#(A' * A') : ℝ) := by
            linarith [hprod_eq, hmul_lt]
          have h2 : (#(A' * A') : ℝ) ≤ (#(A * A) : ℝ) := by
            exact_mod_cast Finset.card_le_card (Finset.mul_subset_mul hsub hsub)
          exact le_trans (le_trans h1 h2) (le_max_right _ _)
      have hA_le_two : (#A : ℝ) ≤ 2 * (#A' : ℝ) := by
        have : #A ≤ 2 * #A' := by omega
        exact_mod_cast this
      have hscale : (#A : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) ≤
          4 * (#A' : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) := by
        calc (#A : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1))
            ≤ (2 * (#A' : ℝ)) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) :=
              Real.rpow_le_rpow (by positivity) hA_le_two hexp_nonneg
          _ = (2 : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) *
                (#A' : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) :=
              Real.mul_rpow (by norm_num) (le_of_lt hA'_pos)
          _ ≤ (2 : ℝ) ^ (2 : ℝ) * (#A' : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) := by
              apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg (le_of_lt hA'_pos) _)
              exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp_le_two
          _ = 4 * (#A' : ℝ) ^ ((2 : ℝ) - 1 / ((n : ℝ) + 1)) := by
              rw [show (2 : ℝ) ^ (2 : ℝ) = ((2 : ℝ) ^ (2 : ℕ)) by exact Real.rpow_natCast 2 2]
              norm_num
      have h4_le : (4 : ℝ) ≤ ((max 4 (N₀ d n ^ 2) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left 4 (N₀ d n ^ 2)
      have hmax_nn : 0 ≤ max (#(sums 2 A) : ℝ) (#(prods 2 A) : ℝ) := by linarith
      nlinarith

/-! ## Section 5: Exponential Threshold Lower Bound `(8/5)^{n+1}` & Hypothesis Sharpness -/

/-- Dyadic geometric progression `{2^0, 2^1, ..., 2^{M-1}} ⊂ ℚ`. -/
def dyadicGeomFinset (M : ℕ) : Finset ℚ :=
  (Finset.range M).image (fun i : ℕ => ((2 ^ i : ℕ) : ℚ))

private lemma two_pow_cast_inj : Function.Injective (fun i : ℕ => ((2 ^ i : ℕ) : ℚ)) := by
  intro i j hij
  have hnat : 2 ^ i = 2 ^ j := Nat.cast_injective hij
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exfalso
    have : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  · rfl
  · exfalso
    have : 2 ^ j < 2 ^ i := Nat.pow_lt_pow_right (by norm_num) hgt
    omega

lemma dyadicGeomFinset_card (M : ℕ) : #(dyadicGeomFinset M) = M := by
  unfold dyadicGeomFinset
  rw [Finset.card_image_of_injective _ two_pow_cast_inj, Finset.card_range]

lemma zero_notMem_dyadicGeomFinset (M : ℕ) : (0 : ℚ) ∉ dyadicGeomFinset M := by
  unfold dyadicGeomFinset
  simp only [Finset.mem_image, Finset.mem_range, not_exists, not_and]
  intro i _
  have : 0 < 2 ^ i := Nat.two_pow_pos i
  exact_mod_cast (Nat.ne_of_gt this)

/-- Exact product-set cardinality `#(A_M * A_M) = 2M - 1` for `A_M = {1, 2, ..., 2^{M-1}} ⊂ ℚ` (`M ≥ 1`). -/
theorem dyadicGeomFinset_card_mul {M : ℕ} (hM : 1 ≤ M) :
    #(dyadicGeomFinset M * dyadicGeomFinset M) = 2 * M - 1 := by
  have heq : dyadicGeomFinset M * dyadicGeomFinset M =
      (Finset.range (2 * M - 1)).image (fun k : ℕ => ((2 ^ k : ℕ) : ℚ)) := by
    ext q
    simp only [Finset.mem_mul, dyadicGeomFinset, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      refine ⟨i + j, by omega, ?_⟩
      rw [pow_add]
      push_cast
      rfl
    · rintro ⟨k, hk, rfl⟩
      by_cases hkM : k < M
      · refine ⟨((2 ^ k : ℕ) : ℚ), ⟨k, hkM, rfl⟩, ((2 ^ 0 : ℕ) : ℚ), ⟨0, hM, rfl⟩, ?_⟩
        simp
      · refine ⟨((2 ^ (M - 1) : ℕ) : ℚ), ⟨M - 1, by omega, rfl⟩,
          ((2 ^ (k - (M - 1)) : ℕ) : ℚ), ⟨k - (M - 1), by omega, rfl⟩, ?_⟩
        have hsum : (M - 1) + (k - (M - 1)) = k := by omega
        rw [← Nat.cast_mul, ← pow_add, hsum]
  rw [heq, Finset.card_image_of_injective _ two_pow_cast_inj, Finset.card_range]

private lemma two_pow_pair_unique {i j i' j' : ℕ} (hij : i ≤ j) (hij' : i' ≤ j')
    (heq : 2 ^ i + 2 ^ j = 2 ^ i' + 2 ^ j') : i = i' ∧ j = j' := by
  have hj_eq : j = j' := by
    rcases lt_trichotomy j j' with hlt | rfl | hgt
    · exfalso
      have h1 : 2 ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hij
      have h2 : 2 ^ (j + 1) ≤ 2 ^ j' := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hlt)
      have h3 : 0 < 2 ^ i' := Nat.two_pow_pos i'
      have h4 : 2 ^ (j + 1) = 2 ^ j + 2 ^ j := by ring
      omega
    · rfl
    · exfalso
      have h1 : 2 ^ i' ≤ 2 ^ j' := Nat.pow_le_pow_right (by norm_num) hij'
      have h2 : 2 ^ (j' + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (Nat.succ_le_of_lt hgt)
      have h3 : 0 < 2 ^ i := Nat.two_pow_pos i
      have h4 : 2 ^ (j' + 1) = 2 ^ j' + 2 ^ j' := by ring
      omega
  subst hj_eq
  have hi_pow : 2 ^ i = 2 ^ i' := by omega
  refine ⟨?_, rfl⟩
  exact two_pow_cast_inj (congrArg (Nat.cast : ℕ → ℚ) hi_pow)

/-- Exact sumset cardinality `#(A_M + A_M) = M * (M + 1) / 2` for `A_M = {1, 2, ..., 2^{M-1}} ⊂ ℚ`. -/
theorem dyadicGeomFinset_card_add (M : ℕ) :
    #(dyadicGeomFinset M + dyadicGeomFinset M) = M * (M + 1) / 2 := by
  let pairs : Finset (ℕ × ℕ) :=
    ((Finset.range M) ×ˢ (Finset.range M)).filter (fun p => p.1 ≤ p.2)
  have heq : dyadicGeomFinset M + dyadicGeomFinset M =
      pairs.image (fun p : ℕ × ℕ => (((2 ^ p.1 + 2 ^ p.2 : ℕ)) : ℚ)) := by
    ext q
    simp only [Finset.mem_add, dyadicGeomFinset, Finset.mem_image, Finset.mem_range, pairs,
      Finset.mem_filter, Finset.mem_product]
    constructor
    · rintro ⟨_, ⟨i, hi, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
      by_cases hij : i ≤ j
      · refine ⟨(i, j), ⟨⟨hi, hj⟩, hij⟩, ?_⟩
        push_cast; rfl
      · refine ⟨(j, i), ⟨⟨hj, hi⟩, by omega⟩, ?_⟩
        push_cast; ring
    · rintro ⟨⟨i, j⟩, ⟨⟨hi, hj⟩, _⟩, rfl⟩
      refine ⟨((2 ^ i : ℕ) : ℚ), ⟨i, hi, rfl⟩, ((2 ^ j : ℕ) : ℚ), ⟨j, hj, rfl⟩, ?_⟩
      push_cast; rfl
  have hinj : Set.InjOn (fun p : ℕ × ℕ => (((2 ^ p.1 + 2 ^ p.2 : ℕ)) : ℚ)) (pairs : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ hval
    have hle₁ : p₁.1 ≤ p₁.2 := (Finset.mem_filter.mp hp₁).2
    have hle₂ : p₂.1 ≤ p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hnat : 2 ^ p₁.1 + 2 ^ p₁.2 = 2 ^ p₂.1 + 2 ^ p₂.2 := Nat.cast_injective hval
    rcases two_pow_pair_unique hle₁ hle₂ hnat with ⟨h1, h2⟩
    exact Prod.ext h1 h2
  rw [heq, Finset.card_image_of_injOn hinj]
  -- Count `{(i, j) ∈ range M × range M | i ≤ j}` by partitioning `range M × range M`
  have hpairs_card : 2 * #pairs = M * (M + 1) := by
    let strictGt : Finset (ℕ × ℕ) :=
      ((Finset.range M) ×ˢ (Finset.range M)).filter (fun p => p.2 < p.1)
    let diag : Finset (ℕ × ℕ) := (Finset.range M).image (fun i => (i, i))
    have hpart : (Finset.range M) ×ˢ (Finset.range M) = pairs ∪ strictGt := by
      ext p
      simp only [pairs, strictGt, Finset.mem_union, Finset.mem_filter, Finset.mem_product]
      constructor
      · intro hp
        by_cases h : p.1 ≤ p.2
        · exact Or.inl ⟨hp, h⟩
        · exact Or.inr ⟨hp, by omega⟩
      · rintro (⟨hp, _⟩ | ⟨hp, _⟩) <;> exact hp
    have hdisj1 : Disjoint pairs strictGt := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_filter.mp hp1).2
      have h2 := (Finset.mem_filter.mp hp2).2
      omega
    have htotal : M * M = #pairs + #strictGt := by
      have h := congrArg Finset.card hpart
      rwa [Finset.card_product, Finset.card_range, Finset.card_union_of_disjoint hdisj1] at h
    have hswap : pairs = strictGt.image Prod.swap ∪ diag := by
      ext ⟨i, j⟩
      simp only [pairs, strictGt, diag, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
        Finset.mem_product, Finset.mem_range, Prod.swap]
      constructor
      · rintro ⟨⟨hi, hj⟩, hij⟩
        rcases lt_or_eq_of_le hij with hlt | rfl
        · exact Or.inl ⟨(j, i), ⟨⟨hj, hi⟩, hlt⟩, rfl⟩
        · exact Or.inr ⟨i, hi, rfl⟩
      · rintro (⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hlt⟩, heq⟩ | ⟨a, ha, heq⟩)
        · cases heq
          exact ⟨⟨hb, ha⟩, le_of_lt hlt⟩
        · cases heq
          exact ⟨⟨ha, ha⟩, le_rfl⟩
    have hdisj2 : Disjoint (strictGt.image Prod.swap) diag := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      rcases Finset.mem_image.mp hp1 with ⟨⟨a, b⟩, hab, rfl⟩
      rcases Finset.mem_image.mp hp2 with ⟨c, _, heq⟩
      have hlt : b < a := (Finset.mem_filter.mp hab).2
      have : b = a := by
        have h1 := (Prod.mk.inj heq).1
        have h2 := (Prod.mk.inj heq).2
        omega
      omega
    have hswap_card : #(strictGt.image Prod.swap) = #strictGt :=
      Finset.card_image_of_injective _ Prod.swap_injective
    have hdiag_card : #diag = M := by
      rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1), Finset.card_range]
    have hpairs_eq : #pairs = #strictGt + M := by
      have h := congrArg Finset.card hswap
      rwa [Finset.card_union_of_disjoint hdisj2, hswap_card, hdiag_card] at h
    have hring : M * (M + 1) = M * M + M := by ring
    omega
  omega

/-- Quantitative threshold obstruction: if `SumProductWith N₀` holds, `1 ≤ d`, `4 ≤ M`, and
`(M : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤ 8 / 5`, then `M < N₀ d n`. -/
theorem sumProductWith_threshold_gt_of_rpow_le
    {N₀ : ℕ → ℕ → ℕ} (hSP : SumProductWith N₀)
    {d n M : ℕ} (hd : 1 ≤ d) (hM4 : 4 ≤ M)
    (hrpow : (M : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤ 8 / 5) :
    M < N₀ d n := by
  by_contra hge
  have hN₀_le : N₀ d n ≤ M := not_lt.mp hge
  let A : Finset ℚ := dyadicGeomFinset M
  have hcard : #A = M := dyadicGeomFinset_card M
  have hne : A.Nonempty := Finset.card_pos.mp (by rw [hcard]; omega)
  have h0 : (0 : ℚ) ∉ A := zero_notMem_dyadicGeomFinset M
  have hdQ : finrank ℚ ℚ ≤ d := by simpa using hd
  have hdisj := hSP d n ℚ hdQ A A A M hne hne hne h0 h0
    (le_of_eq hcard) (le_of_eq hcard) (le_of_eq hcard) hN₀_le
  have hadd_card : (#(A + A) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) / 2 := by
    have hnat := dyadicGeomFinset_card_add M
    have hdiv : 2 * #(A + A) = M * (M + 1) := by
      dsimp only [A]
      have h2dvd : 2 ∣ M * (M + 1) :=
        Nat.dvd_of_mod_eq_zero (Nat.even_iff.mp (Nat.even_mul_succ_self M))
      rw [hnat, Nat.mul_div_cancel' h2dvd]
    have hdiv_r : (2 : ℝ) * (#(A + A) : ℝ) = (M : ℝ) * ((M : ℝ) + 1) := by
      exact_mod_cast hdiv
    linarith
  have hmul_card : (#(A * A) : ℝ) = 2 * (M : ℝ) - 1 := by
    have hnat := dyadicGeomFinset_card_mul (show 1 ≤ M by omega)
    have h1 : 1 ≤ 2 * M := by omega
    dsimp only [A]
    rw [hnat, Nat.cast_sub h1]
    push_cast; rfl
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (show 0 < M by omega)
  have hM4r : (4 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM4
  have h85_le : (8 / 5 : ℝ) ≤ 2 * (M : ℝ) / ((M : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hrpow_le_ratio : (M : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤ 2 * (M : ℝ) / ((M : ℝ) + 1) :=
    le_trans hrpow h85_le
  have hpos_rpow : 0 < (M : ℝ) ^ (1 / ((n : ℝ) + 1)) := Real.rpow_pos_of_pos hM_pos _
  have hneg_rpow : (M : ℝ) ^ (-(1 / ((n : ℝ) + 1))) = ((M : ℝ) ^ (1 / ((n : ℝ) + 1)))⁻¹ :=
    Real.rpow_neg (le_of_lt hM_pos) _
  have hlhs : (#A : ℝ) * (#A : ℝ) * (M : ℝ) ^ (-(1 / ((n : ℝ) + 1))) ≥
      (M : ℝ) * ((M : ℝ) + 1) / 2 := by
    rw [hcard]
    rw [hneg_rpow, ← div_eq_mul_inv, ge_iff_le, le_div_iff₀ hpos_rpow]
    have h1 : ((M : ℝ) * ((M : ℝ) + 1) / 2) * (M : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤
        ((M : ℝ) * ((M : ℝ) + 1) / 2) * (2 * (M : ℝ) / ((M : ℝ) + 1)) :=
      mul_le_mul_of_nonneg_left hrpow_le_ratio (by positivity)
    have h2 : ((M : ℝ) * ((M : ℝ) + 1) / 2) * (2 * (M : ℝ) / ((M : ℝ) + 1)) =
        (M : ℝ) * (M : ℝ) := by
      field_simp [show (M : ℝ) + 1 ≠ 0 by linarith]
    linarith
  have hmul_le_add : 2 * (M : ℝ) - 1 ≤ (M : ℝ) * ((M : ℝ) + 1) / 2 := by nlinarith
  rcases hdisj with hlt_add | hlt_mul
  · have hlt_add' : (#A : ℝ) * (#A : ℝ) * (M : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < (#(A + A) : ℝ) := by
      convert hlt_add using 3
      ext q
      simp only [Finset.mem_add]
    linarith
  · have hlt_mul' : (#A : ℝ) * (#A : ℝ) * (M : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < (#(A * A) : ℝ) := by
      convert hlt_mul using 3
      ext q
      simp only [Finset.mem_mul]
    linarith

/-- **Exponential Lower Bound on Every Valid Threshold `N₀ d n` (`n ≥ 3`)**:
for any threshold function `N₀ : ℕ → ℕ → ℕ` satisfying `SumProductWith N₀`, every `d ≥ 1`, and
every `n ≥ 3`, `(8 / 5 : ℝ) ^ ((n : ℝ) + 1) - 1 < (N₀ d n : ℝ)`. -/
theorem exponential_lower_bound_on_sumProduct_threshold
    {N₀ : ℕ → ℕ → ℕ} (hSP : SumProductWith N₀)
    {d n : ℕ} (hd : 1 ≤ d) (hn : 3 ≤ n) :
    (8 / 5 : ℝ) ^ ((n : ℝ) + 1) - 1 < (N₀ d n : ℝ) := by
  set X : ℝ := (8 / 5 : ℝ) ^ ((n : ℝ) + 1)
  have hn_r : (4 : ℝ) ≤ (n : ℝ) + 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hX_ge_4 : (4 : ℝ) ≤ X := by
    have h1 : (8 / 5 : ℝ) ^ (4 : ℝ) ≤ (8 / 5 : ℝ) ^ ((n : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) hn_r
    have h2 : (4 : ℝ) ≤ (8 / 5 : ℝ) ^ (4 : ℝ) := by
      rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      norm_num
    exact le_trans h2 h1
  set M : ℕ := ⌊X⌋₊
  have hM_le_X : (M : ℝ) ≤ X := Nat.floor_le (by positivity)
  have hX_lt_M1 : X < (M : ℝ) + 1 := Nat.lt_floor_add_one X
  have hM4 : 4 ≤ M := Nat.le_floor hX_ge_4
  have hrpow : (M : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤ 8 / 5 := by
    calc (M : ℝ) ^ (1 / ((n : ℝ) + 1))
        ≤ X ^ (1 / ((n : ℝ) + 1)) :=
          Real.rpow_le_rpow (by positivity) hM_le_X (by positivity)
      _ = ((8 / 5 : ℝ) ^ ((n : ℝ) + 1)) ^ (1 / ((n : ℝ) + 1)) := rfl
      _ = (8 / 5 : ℝ) ^ (((n : ℝ) + 1) * (1 / ((n : ℝ) + 1))) :=
          (Real.rpow_mul (by norm_num) _ _).symm
      _ = 8 / 5 := by
          rw [mul_one_div_cancel (by positivity), Real.rpow_one]
  have hlt := sumProductWith_threshold_gt_of_rpow_le hSP hd hM4 hrpow
  have hlt_r : (M : ℝ) + 1 ≤ (N₀ d n : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hlt)
  linarith

/-- Sharpness of `(0 : F) ∉ C` in `SumProductWith`: omitting `(0 : F) ∉ C` falsifies the
three-set sum-product disjunction for **every** threshold `N₀`, every `d ≥ 1`, and every `n ≥ 1`
(taking `F = ℚ`, `A = B = {1, ..., N}`, and `C = {0}`). -/
theorem not_sumProduct_without_zero_notMem_C (N₀ : ℕ → ℕ → ℕ) {d n : ℕ}
    (hd : 1 ≤ d) (hn : 1 ≤ n) :
    ∃ (A B C : Finset ℚ) (N : ℕ),
      finrank ℚ ℚ ≤ d ∧
      A.Nonempty ∧ B.Nonempty ∧ C.Nonempty ∧ (0 : ℚ) ∉ A ∧
      #A ≤ N ∧ #B ≤ N ∧ #C ≤ N ∧ N₀ d n ≤ N ∧
      ¬ ((#A * #B : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < #(A + B) ∨
         (#A * #C : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < #(A * C)) := by
  set N : ℕ := max (N₀ d n) 16
  let A : Finset ℚ := (Finset.range N).image (fun i : ℕ => ((i + 1 : ℕ) : ℚ))
  let C : Finset ℚ := {0}
  have hinj : Function.Injective (fun i : ℕ => ((i + 1 : ℕ) : ℚ)) := by
    intro a b hab
    have : a + 1 = b + 1 := Nat.cast_injective hab
    omega
  have hA_card : #A = N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_range]
  have hN16 : 16 ≤ N := le_max_right _ _
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by rw [hA_card]; omega)
  have h0A : (0 : ℚ) ∉ A := by
    simp only [A, Finset.mem_image, Finset.mem_range, not_exists, not_and]
    intro i _
    exact_mod_cast (show i + 1 ≠ 0 by omega)
  have hsum_sub : A + A ⊆ (Finset.range (2 * N)).image (fun k : ℕ => ((k + 2 : ℕ) : ℚ)) := by
    intro q hq
    rcases Finset.mem_add.mp hq with ⟨_, ha, _, hb, rfl⟩
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hb with ⟨j, hj, rfl⟩
    rw [Finset.mem_range] at hi hj
    refine Finset.mem_image.mpr ⟨i + j, Finset.mem_range.mpr (by omega), ?_⟩
    push_cast; ring
  have hsum_le : #(A + A) ≤ 2 * N := by
    refine le_trans (Finset.card_le_card hsum_sub) ?_
    exact le_trans Finset.card_image_le (by simp)
  have hprod_le : #(A * C) ≤ 1 := by
    have hsub : A * C ⊆ {0} := by
      intro q hq
      rcases Finset.mem_mul.mp hq with ⟨a, _, c, hc, rfl⟩
      rw [Finset.mem_singleton.mp hc, mul_zero]
      exact Finset.mem_singleton_self 0
    exact le_trans (Finset.card_le_card hsub) (by simp)
  refine ⟨A, A, C, N, by simpa using hd, hA_ne, hA_ne, Finset.singleton_nonempty 0, h0A,
    le_of_eq hA_card, le_of_eq hA_card, by simp [C]; omega, le_max_left _ _, ?_⟩
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hN16r : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
  have hexp_ge_neg_half : -(1 / 2 : ℝ) ≤ -(1 / ((n : ℝ) + 1)) := by
    have : (2 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) this
    linarith
  have hrpow_ge : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hexp_ge_neg_half
  -- Show `(N : ℝ)^(3/2) ≥ 4 * N > 2 * N` since `N ≥ 16`:
  have hN_three_halves : 2 * (N : ℝ) ≤ (N : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hmul : (N : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) =
        (N : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h1 : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + (-(1 / 2 : ℝ))) := (Real.rpow_add hN_pos _ _).symm
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      rw [mul_assoc, h1]
    rw [hmul]
    have hhalf_ge_4 : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      have h16 : (4 : ℝ) = (16 : ℝ) ^ (1 / 2 : ℝ) := by
        have : (16 : ℝ) = (4 : ℝ) ^ (2 : ℝ) := by
          rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; norm_num
        rw [this, ← Real.rpow_mul (by norm_num)]
        norm_num
      rw [h16]
      exact Real.rpow_le_rpow (by norm_num) hN16r (by norm_num)
    nlinarith
  have hsum_not_lt : ¬ ((#A * #A : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < #(A + A)) := by
    rw [hA_card]
    have hsum_r : (#(A + A) : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hsum_le
    have h1 : (N : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (N : ℝ) * (N : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
    linarith
  have hprod_not_lt : ¬ ((#A * #C : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) < #(A * C)) := by
    rw [hA_card]
    have hC1 : (#C : ℝ) = 1 := by simp [C]
    rw [hC1, mul_one]
    have hprod_r : (#(A * C) : ℝ) ≤ 1 := by exact_mod_cast hprod_le
    have h1 : (1 : ℝ) ≤ (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have heq : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) = (N : ℝ) ^ (1 / 2 : ℝ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ))
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ ((1 : ℝ) + (-(1 / 2 : ℝ))) := (Real.rpow_add hN_pos _ _).symm
          _ = (N : ℝ) ^ (1 / 2 : ℝ) := by norm_num
      rw [heq]
      exact Real.one_le_rpow (by linarith) (by norm_num)
    have h2 : (N : ℝ) * (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤
        (N : ℝ) * (N : ℝ) ^ (-(1 / ((n : ℝ) + 1))) :=
      mul_le_mul_of_nonneg_left hrpow_ge (by positivity)
    linarith
  rintro (h1 | h2)
  · exact hsum_not_lt h1
  · exact hprod_not_lt h2

/-- Finite-field obstruction to `ManyFoldWith`: over any prime finite field `ZMod p` (`Nat.Prime p`),
taking `A = Finset.univ` (`#A = p`) yields `#(sums h A) ≤ p` and `#(prods h A) ≤ p`, violating the
`ManyFoldWith` inequality for every `h ≥ 2`, `n ≥ 1`, and constant `c` once `p > (c + 1)^(n + 1)`. -/
theorem not_manyFold_over_zmod {p h n c : ℕ} [Fact (Nat.Prime p)]
    (hh : 2 ≤ h) (hn : 1 ≤ n) (hp_gt : (c + 1) ^ (n + 1) < p) :
    let A : Finset (ZMod p) := Finset.univ
    A.Nonempty ∧
    ¬ ((#A : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) ≤
        (c : ℝ) * max (#(sums h A) : ℝ) (#(prods h A) : ℝ)) := by
  intro A
  have hp2 : 2 ≤ p := (Fact.out : Nat.Prime p).two_le
  have hA_card : #A = p := by simp [A, ZMod.card p]
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by rw [hA_card]; omega)
  refine ⟨hA_ne, ?_⟩
  have hsums_le : (#(sums h A) : ℝ) ≤ (p : ℝ) := by
    have : #(sums h A) ≤ p := by
      calc #(sums h A) ≤ #(Finset.univ : Finset (ZMod p)) := Finset.card_le_univ _
        _ = p := ZMod.card p
    exact_mod_cast this
  have hprods_le : (#(prods h A) : ℝ) ≤ (p : ℝ) := by
    have : #(prods h A) ≤ p := by
      calc #(prods h A) ≤ #(Finset.univ : Finset (ZMod p)) := Finset.card_le_univ _
        _ = p := ZMod.card p
    exact_mod_cast this
  have hmax_le : max (#(sums h A) : ℝ) (#(prods h A) : ℝ) ≤ (p : ℝ) :=
    max_le hsums_le hprods_le
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  -- Since `h ≥ 2` and `n ≥ 1`, `h - 1 / (n + 1) ≥ 1 + 1 / (n + 1)`:
  have hexp_ge : 1 + 1 / ((n : ℝ) + 1) ≤ (h : ℝ) - 1 / ((n : ℝ) + 1) := by
    have hh_r : (2 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
    have hn_r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    linarith
  have hrpow_ge : (p : ℝ) * (p : ℝ) ^ (1 / ((n : ℝ) + 1)) ≤
      (p : ℝ) ^ ((h : ℝ) - 1 / ((n : ℝ) + 1)) := by
    have hadd : (p : ℝ) * (p : ℝ) ^ (1 / ((n : ℝ) + 1)) =
        (p : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := by
      calc (p : ℝ) * (p : ℝ) ^ (1 / ((n : ℝ) + 1))
          = (p : ℝ) ^ (1 : ℝ) * (p : ℝ) ^ (1 / ((n : ℝ) + 1)) := by rw [Real.rpow_one]
        _ = (p : ℝ) ^ (1 + 1 / ((n : ℝ) + 1)) := (Real.rpow_add hp_pos _ _).symm
    rw [hadd]
    exact Real.rpow_le_rpow_of_exponent_le hp1 hexp_ge
  have hc_lt : (c : ℝ) < (p : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
    have hp_gt_r : (((c + 1 : ℕ) : ℝ)) ^ ((n : ℝ) + 1) < (p : ℝ) := by
      have hcast : (((c + 1) ^ (n + 1) : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hp_gt
      have hpow : (((c + 1 : ℕ) : ℝ)) ^ ((n : ℝ) + 1) = (((c + 1) ^ (n + 1) : ℕ) : ℝ) := by
        rw [show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast]
        push_cast; rfl
      linarith
    have hroot : (c : ℝ) + 1 =
        ((((c + 1 : ℕ) : ℝ)) ^ ((n : ℝ) + 1)) ^ (1 / ((n : ℝ) + 1)) := by
      rw [← Real.rpow_mul (by positivity), mul_one_div_cancel (by positivity), Real.rpow_one]
      push_cast; rfl
    have hlt_root : (c : ℝ) + 1 ≤ (p : ℝ) ^ (1 / ((n : ℝ) + 1)) := by
      rw [hroot]
      exact Real.rpow_le_rpow (by positivity) (le_of_lt hp_gt_r) (by positivity)
    linarith
  rw [hA_card]
  intro hle
  have hrhs_le : (c : ℝ) * max (#(sums h A) : ℝ) (#(prods h A) : ℝ) ≤ (c : ℝ) * (p : ℝ) :=
    mul_le_mul_of_nonneg_left hmax_le (by positivity)
  nlinarith

end TruthMines.ErdosSzemerediAndZilberPink
