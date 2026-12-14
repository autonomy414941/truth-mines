import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import TruthMines.BitLevelMatrixMultiplication.KroneckerWordRAM
import TruthMines.BitLevelMatrixMultiplication.MultiEntryInterference

/-!
# Sharp Kronecker Word Length, 2-Adic No-Shift Word-RAM Lower Bounds, and Uniform Word-RAM Solvers

This module completes the Wave-2 Word-RAM theory across packing optimality, shift-free lower
bounds, and single-program uniform execution:

1. **Exact Sharp Monomial Kronecker Degree `B₁ B₂ B₃ + B₂ - 2` & Compact Carry-Free Extraction
   (`kronecker_monomial_degree_ge_sharp`, `compactKronecker3D_single_mul_extracts_matmul`,
   `compactKronecker3D_bitvec_extracts_matmul`)**:
   Upgrades the Wave-1 `B₁ B₂ B₃ - 1` sumset degree bound to the **exact** universal threshold
   `B₁ * B₂ * B₃ + B₂ - 2` for arbitrary collision-free monomial exponent maps over any nontrivial
   semiring, matched with equality by the entangled-polynomial exponent schedule
   `compactLeftSlot B₂ i k = i * B₂ + k` and `compactRightSlot B₁ B₂ k j = j * B₁ * B₂ + (B₂ - 1 - k)`
   (cf. Yu–Maddah-Ali–Avestimehr, *IEEE Trans. Inf. Theory* 66(7):4552–4569, 2020, Eqs. (28)–(29)).
   This compresses the carry-free 3D Kronecker `BitVec W` word width from `B₁ * B₃ * (2 B₂ - 1) * S`
   down to `(B₁ * B₂ * B₃ + B₂ - 1) * S` (exact width-reduction ratio
   `B₁ B₃ (2 B₂ - 1) / (B₁ B₂ B₃ + B₂ - 1)`, approaching `2` as `B₁, B₂, B₃ → ∞` and equal to `1`
   when `B₂ = 1`) with zero extra radix bits (`B₂ * M² < R`).

2. **2-Adic LSB Homomorphism Theorem & Arbitrary-Word-Length Shift-Free Word-RAM Lower Bound vs.
   `0`-Nonlinear & `1`-Multiplication Shift Collapse (`noShiftWordRAM_nonlinear_gates_lower`,
   `zeroNonlinearShiftMatMulProg_nonlinearCount_eq_zero`,
   `singleMulShiftMatMulProg_nonlinearCount_eq_one`)**:
   Because two's-complement ring arithmetic and bitwise Boolean operations on `BitVec W` (`W ≥ 1`)
   are 2-adically causal (their least-significant bit `lsbZMod2 : BitVec W → ZMod 2` depends only on
   operand LSBs), every direct shift-free `StdInstr.isTwoAdicDirect` Word-RAM program
   (`{one, const, add, sub, mul, bitAnd, bitOr, bitXor}`, excluding `udiv`, `shl`, `shr`, indirect
   `load`/`store`, and `bltz`) solving `IntMatMulProblem` on `{0, 1}` matrices at **arbitrary** word
   length `W ≥ 1` compiles into a `SixVsSeven.Circuit` of size equal to the number of
   `{mul, bitAnd, bitOr}` instructions (`{one, const, add, sub, bitXor}` are free). Pairing with
   `sixVsSeven_fullCube_matMul_lower` forces at least `(51 / 40) n² - (17 / 5) n` nonlinear
   instructions (`> n²` for `n ≥ 13`, `> (5 / 4) n²` for `n ≥ 137`; upgraded to `2 n² - n` and
   extended to indirect `load`/`store` and `bltz` on unrestricted `Int → BitVec W` memory in
   `UnrestrictedWorkspaceAndGateElimination.lean`) at **every** word length `W`, whereas adding
   `.shr` collapses `countP isNonlinearTwoAdic` to **`0`** on `{0, 1}` inputs at
   `2 * (n + 1) ≤ 2 ^ W` (`zeroNonlinearShiftMatMulProg`) and to **`1`** on general nonnegative
   `M`-bounded inputs at `W ≥ (n³ + n - 1) * S + 1` (`singleMulShiftMatMulProg`).

3. **End-to-End `1`-Multiplication Shift-Packed Word-RAM Solver
   (`singleMulShiftMatMulProg_solves`, `length_singleMulShiftMatMulProg`)**:
   Proves that `singleMulShiftMatMulProg n hn S` (`countP isNonlinearTwoAdic = 1`) solves exact
   nonnegative `M`-bounded `IntMatMulProblem` (`IntMatMulProblem.SolvedByStd`) in `11 * n ^ 2 + 5`
   steps at word length `W ≥ (n * n * n + n - 1) * S + 1` whenever `n * M ^ 2 < 2 ^ S` (see the
   companion module `UniformWordRAMSolver.lean` for the single-program uniform `O(n³)` and
   linear-word `O(n²)` solvers).
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators Classical
open TruthMines.Core.ComputationalModels.WordRAM

/-! ## Section 1: Exact Sharp Kronecker Degree `B₁ B₂ B₃ + B₂ - 2` & Compact 3D Extraction -/

/-- **Exact Sharp Monomial Kronecker Sumset Lower Bound (`B₁ B₂ B₃ + B₂ - 2`)**:
For any positive block dimensions `(B₁, B₂, B₃)` and exponent maps `α : Fin B₁ → Fin B₂ → ℕ`,
`β : Fin B₂ → Fin B₃ → ℕ`, `γ : Fin B₁ → Fin B₃ → ℕ` such that:
1. every diagonal inner-product term coalesces on `γ`: `α i k + β k j = γ i j`, and
2. no cross or off-target term collides with `γ`:
   `α i k + β k' j = γ i₀ j₀ → i = i₀ ∧ j = j₀ ∧ k = k'`,
there exist `i : Fin B₁`, `k k' : Fin B₂`, `j : Fin B₃` with
`B₁ * B₂ * B₃ + B₂ - 2 ≤ α i k + β k' j`. -/
theorem kronecker_monomial_degree_ge_sharp {B₁ B₂ B₃ : ℕ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃)
    (α : Fin B₁ → Fin B₂ → ℕ) (β : Fin B₂ → Fin B₃ → ℕ) (γ : Fin B₁ → Fin B₃ → ℕ)
    (hcoal : ∀ (i : Fin B₁) (k : Fin B₂) (j : Fin B₃), α i k + β k j = γ i j)
    (hnocoll : ∀ (i i₀ : Fin B₁) (k k' : Fin B₂) (j j₀ : Fin B₃),
      α i k + β k' j = γ i₀ j₀ → i = i₀ ∧ j = j₀ ∧ k = k') :
    ∃ (i : Fin B₁) (k k' : Fin B₂) (j : Fin B₃),
      B₁ * B₂ * B₃ + B₂ - 2 ≤ α i k + β k' j := by
  let i₀ : Fin B₁ := ⟨0, hB₁⟩
  let j₀ : Fin B₃ := ⟨0, hB₃⟩
  have hneB₂ : (Finset.univ : Finset (Fin B₂)).Nonempty :=
    ⟨⟨0, hB₂⟩, Finset.mem_univ _⟩
  obtain ⟨k_min, _, hmin⟩ := Finset.exists_min_image Finset.univ (fun k => β k j₀) hneB₂
  obtain ⟨k_max, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun k => β k j₀) hneB₂
  -- 1. `k ↦ β k j₀` is injective on `Fin B₂`, forcing `β k_min j₀ + (B₂ - 1) ≤ β k_max j₀`.
  have hβ_inj : Function.Injective (fun k : Fin B₂ => β k j₀) := by
    intro k₁ k₂ heq
    dsimp only at heq
    have hhit : α i₀ k₁ + β k₂ j₀ = γ i₀ j₀ := by
      rw [← heq, hcoal i₀ k₁ j₀]
    exact (hnocoll i₀ i₀ k₁ k₂ j₀ j₀ hhit).2.2
  have hβ_gap : β k_min j₀ + (B₂ - 1) ≤ β k_max j₀ := by
    let ψ : Fin B₂ → Fin (β k_max j₀ - β k_min j₀ + 1) := fun k =>
      ⟨β k j₀ - β k_min j₀, by
        have h1 := hmin k (Finset.mem_univ k)
        have h2 := hmax k (Finset.mem_univ k)
        omega⟩
    have hψ_inj : Function.Injective ψ := by
      intro k₁ k₂ h
      have hv := congrArg Fin.val h
      dsimp [ψ] at hv
      have h1 := hmin k₁ (Finset.mem_univ k₁)
      have h2 := hmin k₂ (Finset.mem_univ k₂)
      have hbeq : β k₁ j₀ = β k₂ j₀ := by omega
      exact hβ_inj hbeq
    have hcard := Fintype.card_le_of_injective ψ hψ_inj
    simp only [Fintype.card_fin] at hcard
    have hmin_le_max : β k_min j₀ ≤ β k_max j₀ := hmin k_max (Finset.mem_univ k_max)
    omega
  -- 2. `Φ(i, k, j) = α i k + β k_min j` is injective on `Fin B₁ × Fin B₂ × Fin B₃`.
  let Φ : Fin B₁ × Fin B₂ × Fin B₃ → ℕ := fun p => α p.1 p.2.1 + β k_min p.2.2
  have hΦ_inj : Function.Injective Φ := by
    rintro ⟨i₁, k₁, j₁⟩ ⟨i₂, k₂, j₂⟩ heq
    dsimp [Φ] at heq
    have hc1 : α i₁ k_min + β k_min j₁ = α i₁ k₂ + β k₂ j₁ :=
      (hcoal i₁ k_min j₁).trans (hcoal i₁ k₂ j₁).symm
    have hc2 : α i₂ k_min + β k_min j₂ = γ i₂ j₂ := hcoal i₂ k_min j₂
    have hc3 : (α i₁ k₂ + β k₂ j₀) + (α i₂ k_min + β k_min j₀) =
        (α i₁ k_min + β k_min j₀) + (α i₂ k₂ + β k₂ j₀) := by
      rw [hcoal i₁ k₂ j₀, hcoal i₂ k_min j₀, hcoal i₁ k_min j₀, hcoal i₂ k₂ j₀]
    have hhit : α i₁ k₁ + β k₂ j₁ = γ i₂ j₂ := by omega
    rcases hnocoll i₁ i₂ k₁ k₂ j₁ j₂ hhit with ⟨rfl, rfl, rfl⟩
    rfl
  have hne3 : (Finset.univ : Finset (Fin B₁ × Fin B₂ × Fin B₃)).Nonempty :=
    ⟨(i₀, k_min, j₀), Finset.mem_univ _⟩
  obtain ⟨⟨i_star, k_star, j_star⟩, _, hΦ_max⟩ :=
    Finset.exists_max_image Finset.univ Φ hne3
  have hΦ_bound : B₁ * B₂ * B₃ - 1 ≤ α i_star k_star + β k_min j_star := by
    let Ψ : Fin B₁ × Fin B₂ × Fin B₃ → Fin (Φ (i_star, k_star, j_star) + 1) := fun p =>
      ⟨Φ p, Nat.lt_succ_of_le (hΦ_max p (Finset.mem_univ p))⟩
    have hΨ_inj : Function.Injective Ψ := fun p q h => hΦ_inj (congrArg Fin.val h)
    have hcard := Fintype.card_le_of_injective Ψ hΨ_inj
    simp only [Fintype.card_prod, Fintype.card_fin] at hcard
    rw [← Nat.mul_assoc] at hcard
    dsimp [Φ] at hcard
    omega
  -- 3. Transfer the `B₂ - 1` gap from `j₀` to `j_star` via coalescence at `i₀`.
  have hshift :
      (α i₀ k_min + β k_min j_star) + (α i₀ k_max + β k_max j₀) =
        (α i₀ k_max + β k_max j_star) + (α i₀ k_min + β k_min j₀) := by
    rw [hcoal i₀ k_min j_star, hcoal i₀ k_max j₀, hcoal i₀ k_max j_star, hcoal i₀ k_min j₀]
  have hpos_prod : 1 ≤ B₁ * B₂ * B₃ := Nat.mul_pos (Nat.mul_pos hB₁ hB₂) hB₃
  refine ⟨i_star, k_star, k_max, j_star, ?_⟩
  omega

/-- Degree-optimal compact left slot `i * B₂ + k` (stride `B₂`). -/
def compactLeftSlot (B₂ : ℕ) {B₁ : ℕ} (i : Fin B₁) (k : Fin B₂) : ℕ :=
  i.1 * B₂ + k.1

/-- Degree-optimal compact right slot `j * B₁ * B₂ + (B₂ - 1 - k)` (stride `B₁ * B₂`). -/
def compactRightSlot (B₁ B₂ : ℕ) {B₃ : ℕ} (k : Fin B₂) (j : Fin B₃) : ℕ :=
  j.1 * (B₁ * B₂) + (B₂ - 1 - k.1)

/-- Degree-optimal compact target slot `(j * B₁ + i) * B₂ + (B₂ - 1)`. -/
def compactTargetSlot (B₁ B₂ : ℕ) {B₃ : ℕ} (i : Fin B₁) (j : Fin B₃) : ℕ :=
  (j.1 * B₁ + i.1) * B₂ + (B₂ - 1)

/-- Compact mixed-radix packing of left block `X : Fin B₁ → Fin B₂ → ℕ`. -/
def compactPackLeft (R : ℕ) {B₁ B₂ : ℕ} (X : Fin B₁ → Fin B₂ → ℕ) : ℕ :=
  ∑ i : Fin B₁, ∑ k : Fin B₂, X i k * R ^ compactLeftSlot B₂ i k

/-- Compact mixed-radix packing of right block `Y : Fin B₂ → Fin B₃ → ℕ`. -/
def compactPackRight (R B₁ : ℕ) {B₂ B₃ : ℕ} (Y : Fin B₂ → Fin B₃ → ℕ) : ℕ :=
  ∑ k : Fin B₂, ∑ j : Fin B₃, Y k j * R ^ compactRightSlot B₁ B₂ k j

lemma compactLeftSlot_add_compactRightSlot_lt {B₁ B₂ B₃ : ℕ}
    (i : Fin B₁) (k k' : Fin B₂) (j : Fin B₃) :
    compactLeftSlot B₂ i k + compactRightSlot B₁ B₂ k' j < B₁ * B₂ * B₃ + B₂ - 1 := by
  have hi : i.1 + 1 ≤ B₁ := i.2
  have hj : j.1 + 1 ≤ B₃ := j.2
  have hk : k.1 < B₂ := k.2
  have hk' : k'.1 < B₂ := k'.2
  have h1 : j.1 * B₁ + i.1 + 1 ≤ B₁ * B₃ := by nlinarith
  have hpos_p : 1 ≤ B₁ * B₃ := Nat.mul_pos (by omega) (by omega)
  have h2 : compactLeftSlot B₂ i k + compactRightSlot B₁ B₂ k' j =
      (j.1 * B₁ + i.1) * B₂ + (k.1 + (B₂ - 1 - k'.1)) := by
    unfold compactLeftSlot compactRightSlot; ring
  have h3 : k.1 + (B₂ - 1 - k'.1) ≤ 2 * B₂ - 2 := by omega
  have h4 : (j.1 * B₁ + i.1) * B₂ ≤ (B₁ * B₃ - 1) * B₂ :=
    Nat.mul_le_mul_right B₂ (by omega)
  have h5 : (B₁ * B₃ - 1) * B₂ = B₁ * B₂ * B₃ - B₂ := by
    rw [Nat.sub_mul, one_mul]; ring_nf
  have hpos : B₂ ≤ B₁ * B₂ * B₃ := by nlinarith
  omega

lemma compactTargetSlot_lt {B₁ B₂ B₃ : ℕ} (hB₂ : 0 < B₂) (i : Fin B₁) (j : Fin B₃) :
    compactTargetSlot B₁ B₂ i j < B₁ * B₂ * B₃ + B₂ - 1 := by
  let k₀ : Fin B₂ := ⟨0, hB₂⟩
  have heq : compactTargetSlot B₁ B₂ i j =
      compactLeftSlot B₂ i k₀ + compactRightSlot B₁ B₂ k₀ j := by
    unfold compactTargetSlot compactLeftSlot compactRightSlot
    dsimp [k₀]
    have : 0 + (B₂ - 1 - 0) = B₂ - 1 := by omega
    linarith
  rw [heq]
  exact compactLeftSlot_add_compactRightSlot_lt i k₀ k₀ j

lemma compactSlot_inj_given_k {B₁ B₂ B₃ : ℕ}
    (k : Fin B₂) {p₁ p₂ : Fin B₁ × Fin B₂ × Fin B₃}
    (heq : compactLeftSlot B₂ p₁.1 k + compactRightSlot B₁ B₂ p₁.2.1 p₁.2.2 =
      compactLeftSlot B₂ p₂.1 k + compactRightSlot B₁ B₂ p₂.2.1 p₂.2.2) :
    p₁ = p₂ := by
  rcases p₁ with ⟨i₁, k₁, j₁⟩
  rcases p₂ with ⟨i₂, k₂, j₂⟩
  dsimp only at heq
  have hrew : ∀ (i : Fin B₁) (k' : Fin B₂) (j : Fin B₃),
      compactLeftSlot B₂ i k + compactRightSlot B₁ B₂ k' j =
        (j.1 * B₁ + i.1) * B₂ + (k.1 + (B₂ - 1 - k'.1)) := fun i k' j => by
    unfold compactLeftSlot compactRightSlot; ring
  rw [hrew, hrew] at heq
  have hk : k.1 < B₂ := k.2
  have hk₁ : k₁.1 < B₂ := k₁.2
  have hk₂ : k₂.1 < B₂ := k₂.2
  have hi₁ : i₁.1 < B₁ := i₁.2
  have hi₂ : i₂.1 < B₁ := i₂.2
  have heq_cancel :
      (j₁.1 * B₁ + i₁.1) * B₂ + (B₂ - 1 - k₁.1) =
        (j₂.1 * B₁ + i₂.1) * B₂ + (B₂ - 1 - k₂.1) := by omega
  have hr₁ : B₂ - 1 - k₁.1 < B₂ := by omega
  have hr₂ : B₂ - 1 - k₂.1 < B₂ := by omega
  have hq : j₁.1 * B₁ + i₁.1 = j₂.1 * B₁ + i₂.1 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hgap : (j₁.1 * B₁ + i₁.1 + 1) * B₂ ≤ (j₂.1 * B₁ + i₂.1) * B₂ :=
        Nat.mul_le_mul_right B₂ hlt
      rw [Nat.add_one_mul] at hgap
      omega
    · have hgap : (j₂.1 * B₁ + i₂.1 + 1) * B₂ ≤ (j₁.1 * B₁ + i₁.1) * B₂ :=
        Nat.mul_le_mul_right B₂ hgt
      rw [Nat.add_one_mul] at hgap
      omega
  rw [hq] at heq
  have hk_eq : k₁.1 = k₂.1 := by omega
  have hj_eq : j₁.1 = j₂.1 := by
    have := congrArg (· / B₁) hq
    rwa [Nat.add_comm (j₁.1 * B₁), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hi₁, zero_add,
      Nat.add_comm (j₂.1 * B₁), Nat.add_mul_div_right _ _ (by omega),
      Nat.div_eq_of_lt hi₂, zero_add] at this
  have hi_eq : i₁.1 = i₂.1 := by nlinarith
  exact Prod.ext (Fin.ext hi_eq) (Prod.ext (Fin.ext hk_eq) (Fin.ext hj_eq))

lemma compactSlot_eq_compactTargetSlot_iff {B₁ B₂ B₃ : ℕ}
    (i i₀ : Fin B₁) (k k' : Fin B₂) (j j₀ : Fin B₃) :
    compactLeftSlot B₂ i k + compactRightSlot B₁ B₂ k' j = compactTargetSlot B₁ B₂ i₀ j₀ ↔
      i = i₀ ∧ j = j₀ ∧ k = k' := by
  constructor
  · intro heq
    have hrhs : compactTargetSlot B₁ B₂ i₀ j₀ =
        compactLeftSlot B₂ i₀ k + compactRightSlot B₁ B₂ k j₀ := by
      have hk : k.1 < B₂ := k.2
      unfold compactTargetSlot compactLeftSlot compactRightSlot
      have hsub : k.1 + (B₂ - 1 - k.1) = B₂ - 1 := by omega
      linarith
    have hinj := compactSlot_inj_given_k k
      (p₁ := (i, k', j)) (p₂ := (i₀, k, j₀)) (heq.trans hrhs)
    rcases Prod.mk.inj hinj with ⟨hi, hrest⟩
    rcases Prod.mk.inj hrest with ⟨hk', hj⟩
    exact ⟨hi, hj, hk'.symm⟩
  · rintro ⟨rfl, rfl, rfl⟩
    have hk : k.1 < B₂ := k.2
    unfold compactTargetSlot compactLeftSlot compactRightSlot
    have hsub : k.1 + (B₂ - 1 - k.1) = B₂ - 1 := by omega
    linarith

/-- **Exact Attainment of the `B₁ B₂ B₃ + B₂ - 2` Monomial Kronecker Degree Bound**:
`compactLeftSlot`, `compactRightSlot`, and `compactTargetSlot` (the entangled-polynomial exponent
schedule of Yu–Maddah-Ali–Avestimehr, *IEEE Trans. Inf. Theory* 66(7):4552–4569, 2020) satisfy
coalescence, collision freedom, and
`compactLeftSlot B₂ i k + compactRightSlot B₁ B₂ k' j ≤ B₁ * B₂ * B₃ + B₂ - 2` for all indices
(`B₁, B₂, B₃ > 0`), certifying tightness of `kronecker_monomial_degree_ge_sharp`. -/
theorem kronecker_monomial_degree_sharp_attained {B₁ B₂ B₃ : ℕ}
    (hB₁ : 0 < B₁) (hB₂ : 0 < B₂) (hB₃ : 0 < B₃) :
    (∀ (i : Fin B₁) (k : Fin B₂) (j : Fin B₃),
      compactLeftSlot B₂ i k + compactRightSlot B₁ B₂ k j = compactTargetSlot B₁ B₂ i j) ∧
    (∀ (i i₀ : Fin B₁) (k k' : Fin B₂) (j j₀ : Fin B₃),
      compactLeftSlot B₂ i k + compactRightSlot B₁ B₂ k' j = compactTargetSlot B₁ B₂ i₀ j₀ →
        i = i₀ ∧ j = j₀ ∧ k = k') ∧
    (∀ (i : Fin B₁) (k k' : Fin B₂) (j : Fin B₃),
      compactLeftSlot B₂ i k + compactRightSlot B₁ B₂ k' j ≤ B₁ * B₂ * B₃ + B₂ - 2) := by
  refine ⟨fun i k j => (compactSlot_eq_compactTargetSlot_iff i i k k j j).mpr ⟨rfl, rfl, rfl⟩,
    fun i i₀ k k' j j₀ h => (compactSlot_eq_compactTargetSlot_iff i i₀ k k' j j₀).mp h,
    fun i k k' j => ?_⟩
  have hlt := compactLeftSlot_add_compactRightSlot_lt i k k' j
  have hpos : 2 ≤ B₁ * B₂ * B₃ + B₂ := by
    have : 1 ≤ B₁ * B₂ * B₃ := Nat.mul_pos (Nat.mul_pos hB₁ hB₂) hB₃
    omega
  omega

/-- Digit `t` of the compact mixed-radix convolution `compactPackLeft R X * compactPackRight R B₁ Y`. -/
def compactConvDigit {B₁ B₂ B₃ : ℕ} (X : Fin B₁ → Fin B₂ → ℕ) (Y : Fin B₂ → Fin B₃ → ℕ)
    (t : Fin (B₁ * B₂ * B₃ + B₂ - 1)) : ℕ :=
  ∑ k : Fin B₂, ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
    if compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
      X p.1 k * Y p.2.1 p.2.2
    else 0

lemma compactPackLeft_mul_compactPackRight_eq_radix_sum (R : ℕ) {B₁ B₂ B₃ : ℕ}
    (X : Fin B₁ → Fin B₂ → ℕ) (Y : Fin B₂ → Fin B₃ → ℕ) :
    compactPackLeft R X * compactPackRight R B₁ Y =
      ∑ t : Fin (B₁ * B₂ * B₃ + B₂ - 1), compactConvDigit X Y t * R ^ t.1 := by
  unfold compactPackLeft compactPackRight compactConvDigit
  have hflat :
      (∑ i : Fin B₁, ∑ k : Fin B₂, X i k * R ^ compactLeftSlot B₂ i k) *
        (∑ k' : Fin B₂, ∑ j : Fin B₃, Y k' j * R ^ compactRightSlot B₁ B₂ k' j) =
      ∑ k : Fin B₂, ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
        (X p.1 k * Y p.2.1 p.2.2) *
          R ^ (compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2) := by
    rw [Finset.sum_mul]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hmid :
        (∑ i : Fin B₁, (X i k * R ^ compactLeftSlot B₂ i k) *
          ∑ k' : Fin B₂, ∑ j : Fin B₃, Y k' j * R ^ compactRightSlot B₁ B₂ k' j) =
        ∑ i : Fin B₁, ∑ k' : Fin B₂, ∑ j : Fin B₃,
          (X i k * Y k' j) * R ^ (compactLeftSlot B₂ i k + compactRightSlot B₁ B₂ k' j) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_add]
      ring
    rw [hmid]
    symm
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i _ => Fintype.sum_prod_type _
  rw [hflat]
  trans (∑ t : Fin (B₁ * B₂ * B₃ + B₂ - 1), ∑ k : Fin B₂, ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
    (if compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
      X p.1 k * Y p.2.1 p.2.2 else 0) * R ^ t.1)
  · trans (∑ k : Fin B₂, ∑ t : Fin (B₁ * B₂ * B₃ + B₂ - 1), ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
      (if compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
        X p.1 k * Y p.2.1 p.2.2 else 0) * R ^ t.1)
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      let tₚ : Fin (B₁ * B₂ * B₃ + B₂ - 1) :=
        ⟨compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2,
          compactLeftSlot_add_compactRightSlot_lt p.1 k p.2.1 p.2.2⟩
      rw [Finset.sum_eq_single tₚ]
      · simp [tₚ]
      · intro t _ hne
        have hval : compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 ≠ t.1 :=
          fun h => hne (Fin.ext h.symm)
        simp [hval]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · exact Finset.sum_comm
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ => (Finset.sum_mul _ _ _).symm

lemma compactConvDigit_le {B₁ B₂ B₃ M : ℕ}
    {X : Fin B₁ → Fin B₂ → ℕ} {Y : Fin B₂ → Fin B₃ → ℕ}
    (hX : ∀ i k, X i k ≤ M) (hY : ∀ k j, Y k j ≤ M)
    (t : Fin (B₁ * B₂ * B₃ + B₂ - 1)) :
    compactConvDigit X Y t ≤ B₂ * M ^ 2 := by
  unfold compactConvDigit
  have hinner : ∀ k : Fin B₂,
      (∑ p : Fin B₁ × Fin B₂ × Fin B₃,
        if compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
          X p.1 k * Y p.2.1 p.2.2
        else 0) ≤ M ^ 2 := by
    intro k
    by_cases hex : ∃ p : Fin B₁ × Fin B₂ × Fin B₃,
        compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 = t.1
    · rcases hex with ⟨p₀, hp₀⟩
      rw [Finset.sum_eq_single p₀]
      · simp only [hp₀, ↓reduceIte, sq]
        exact Nat.mul_le_mul (hX p₀.1 k) (hY p₀.2.1 p₀.2.2)
      · intro p _ hne
        have hval : compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 ≠ t.1 :=
          fun h => hne (compactSlot_inj_given_k k (h.trans hp₀.symm))
        simp [hval]
      · intro habs; exact (habs (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_zero]
      · exact Nat.zero_le _
      · intro p _
        have hval : compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 ≠ t.1 :=
          fun h => hex ⟨p, h⟩
        simp [hval]
  calc
    (∑ k : Fin B₂, ∑ p : Fin B₁ × Fin B₂ × Fin B₃,
      if compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 = t.1 then
        X p.1 k * Y p.2.1 p.2.2
      else 0) ≤ ∑ _k : Fin B₂, M ^ 2 := Finset.sum_le_sum fun k _ => hinner k
    _ = B₂ * M ^ 2 := by simp

lemma compactConvDigit_targetSlot {B₁ B₂ B₃ : ℕ} (hB₂ : 0 < B₂)
    (X : Fin B₁ → Fin B₂ → ℕ) (Y : Fin B₂ → Fin B₃ → ℕ)
    (i₀ : Fin B₁) (j₀ : Fin B₃) :
    compactConvDigit X Y ⟨compactTargetSlot B₁ B₂ i₀ j₀, compactTargetSlot_lt hB₂ i₀ j₀⟩ =
      ∑ k : Fin B₂, X i₀ k * Y k j₀ := by
  unfold compactConvDigit
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single (i₀, k, j₀)]
  · have hhit : compactLeftSlot B₂ i₀ k + compactRightSlot B₁ B₂ k j₀ =
        compactTargetSlot B₁ B₂ i₀ j₀ :=
      (compactSlot_eq_compactTargetSlot_iff i₀ i₀ k k j₀ j₀).mpr ⟨rfl, rfl, rfl⟩
    simp [hhit]
  · intro p _ hne
    have hmiss : compactLeftSlot B₂ p.1 k + compactRightSlot B₁ B₂ p.2.1 p.2.2 ≠
        compactTargetSlot B₁ B₂ i₀ j₀ := by
      intro h
      rcases (compactSlot_eq_compactTargetSlot_iff p.1 i₀ k p.2.1 p.2.2 j₀).mp h with
        ⟨hi, hj, hk'⟩
      exact hne (Prod.ext hi (Prod.ext hk'.symm hj))
    simp [hmiss]
  · intro habs; exact (habs (Finset.mem_univ _)).elim

/-- **Half-Width Carry-Free 3D Kronecker Integer Extraction (`(B₁ B₂ B₃ + B₂ - 1)` Slots)**:
Whenever `X_{i,k} ≤ M`, `Y_{k,j} ≤ M`, `B₂ > 0`, and `B₂ * M² < R`, one integer multiplication
`compactPackLeft R X * compactPackRight R B₁ Y` stays strictly below `R ^ (B₁ * B₂ * B₃ + B₂ - 1)`
and extracts every inner product `(X · Y)_{i₀, j₀}` at `compactTargetSlot B₁ B₂ i₀ j₀`. -/
theorem compactKronecker3D_single_mul_extracts_matmul {B₁ B₂ B₃ M R : ℕ}
    (hB₂ : 0 < B₂) (hR : B₂ * M ^ 2 < R)
    {X : Fin B₁ → Fin B₂ → ℕ} {Y : Fin B₂ → Fin B₃ → ℕ}
    (hX : ∀ i k, X i k ≤ M) (hY : ∀ k j, Y k j ≤ M) :
    compactPackLeft R X * compactPackRight R B₁ Y < R ^ (B₁ * B₂ * B₃ + B₂ - 1) ∧
      ∀ (i₀ : Fin B₁) (j₀ : Fin B₃),
        ((compactPackLeft R X * compactPackRight R B₁ Y) /
            R ^ compactTargetSlot B₁ B₂ i₀ j₀) % R =
          ∑ k : Fin B₂, X i₀ k * Y k j₀ := by
  have hR_pos : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hR
  have hD : ∀ t : Fin (B₁ * B₂ * B₃ + B₂ - 1), compactConvDigit X Y t < R :=
    fun t => lt_of_le_of_lt (compactConvDigit_le hX hY t) hR
  rw [compactPackLeft_mul_compactPackRight_eq_radix_sum]
  refine ⟨radix_sum_lt hR_pos _ hD, fun i₀ j₀ => ?_⟩
  let t₀ : Fin (B₁ * B₂ * B₃ + B₂ - 1) :=
    ⟨compactTargetSlot B₁ B₂ i₀ j₀, compactTargetSlot_lt hB₂ i₀ j₀⟩
  change ((∑ t, compactConvDigit X Y t * R ^ t.1) / R ^ t₀.1) % R = _
  rw [radix_extract hR_pos _ hD t₀]
  exact compactConvDigit_targetSlot hB₂ X Y i₀ j₀

/-- **Half-Width `BitVec W` Carry-Free 3D Kronecker Extraction (`W ≥ (B₁ B₂ B₃ + B₂ - 1) * S`)**:
Halves the required `BitVec W` word length to `(B₁ * B₂ * B₃ + B₂ - 1) * S` (`B₂ * M² < 2^S`). -/
theorem compactKronecker3D_bitvec_extracts_matmul {B₁ B₂ B₃ M S W : ℕ}
    (hB₂ : 0 < B₂) (hS : B₂ * M ^ 2 < 2 ^ S)
    (hW : (B₁ * B₂ * B₃ + B₂ - 1) * S ≤ W)
    {X : Fin B₁ → Fin B₂ → ℕ} {Y : Fin B₂ → Fin B₃ → ℕ}
    (hX : ∀ i k, X i k ≤ M) (hY : ∀ k j, Y k j ≤ M)
    (i₀ : Fin B₁) (j₀ : Fin B₃) :
    (((BitVec.ofNat W (compactPackLeft (2 ^ S) X) *
          BitVec.ofNat W (compactPackRight (2 ^ S) B₁ Y)) >>>
        (compactTargetSlot B₁ B₂ i₀ j₀ * S)) &&&
      BitVec.ofNat W (2 ^ S - 1)).toNat =
      ∑ k : Fin B₂, X i₀ k * Y k j₀ := by
  obtain ⟨hprod_lt, hextract⟩ :=
    compactKronecker3D_single_mul_extracts_matmul hB₂ hS hX hY
  have hpow_le : (2 ^ S) ^ (B₁ * B₂ * B₃ + B₂ - 1) ≤ 2 ^ W := by
    rw [← pow_mul, mul_comm S]
    exact Nat.pow_le_pow_right (by omega) hW
  have hprod_W : compactPackLeft (2 ^ S) X * compactPackRight (2 ^ S) B₁ Y < 2 ^ W :=
    lt_of_lt_of_le hprod_lt hpow_le
  have hB₁ : 0 < B₁ := lt_of_le_of_lt (Nat.zero_le _) i₀.2
  have hB₃ : 0 < B₃ := lt_of_le_of_lt (Nat.zero_le _) j₀.2
  have hT_pos : 1 ≤ B₁ * B₂ * B₃ + B₂ - 1 := by
    have : 1 ≤ B₁ * B₂ * B₃ := Nat.mul_pos (Nat.mul_pos hB₁ hB₂) hB₃
    omega
  have hSW : S ≤ W := by nlinarith
  have hmask_W : 2 ^ S - 1 < 2 ^ W :=
    lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos S) one_pos)
      (Nat.pow_le_pow_right (by omega) hSW)
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_mul, BitVec.toNat_ofNat]
  have hmul_mod :
      ((compactPackLeft (2 ^ S) X % 2 ^ W) *
          (compactPackRight (2 ^ S) B₁ Y % 2 ^ W)) % 2 ^ W =
        compactPackLeft (2 ^ S) X * compactPackRight (2 ^ S) B₁ Y := by
    rw [← Nat.mul_mod, Nat.mod_eq_of_lt hprod_W]
  rw [hmul_mod, Nat.mod_eq_of_lt hmask_W, Nat.shiftRight_eq_div_pow,
    Nat.and_two_pow_sub_one_eq_mod, mul_comm (compactTargetSlot B₁ B₂ i₀ j₀) S, pow_mul]
  exact hextract i₀ j₀

/-! ## Section 2: 2-Adic LSB Homomorphism & Arbitrary-Word-Length Shift-Free Word-RAM Separation -/

/-- Least-significant-bit projection `BitVec W → ZMod 2` (`w ↦ (w.toNat : ZMod 2)`). -/
def lsbZMod2 {W : ℕ} (w : BitVec W) : ZMod 2 := (w.toNat : ZMod 2)

private lemma two_pow_cast_zmod2 {W : ℕ} (hW : 1 ≤ W) : ((2 ^ W : ℕ) : ZMod 2) = 0 := by
  rw [← Nat.sub_add_cancel hW, pow_succ, Nat.cast_mul]
  have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
  rw [h2, mul_zero]

private lemma mod_two_pow_cast_zmod2 {W : ℕ} (hW : 1 ≤ W) (m : ℕ) :
    ((m % 2 ^ W : ℕ) : ZMod 2) = (m : ZMod 2) := by
  conv_rhs => rw [← Nat.div_add_mod m (2 ^ W)]
  push_cast
  have h2 : (2 : ZMod 2) = 0 := by decide
  rw [h2, zero_pow (by omega), zero_mul, zero_add]

private lemma nat_cast_zmod2_eq_testBit_zero (m : ℕ) :
    (m : ZMod 2) = if m.testBit 0 then 1 else 0 := by
  rw [Nat.testBit_zero, ← ZMod.natCast_mod m 2]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
  · simp [h0]
  · simp [h1]

lemma lsbZMod2_one {W : ℕ} (hW : 1 ≤ W) : lsbZMod2 (1 : BitVec W) = 1 := by
  change (((1 : BitVec W).toNat : ℕ) : ZMod 2) = 1
  have h1 : (1 : BitVec W).toNat = 1 % 2 ^ W := BitVec.toNat_ofNat 1 W
  rw [h1, mod_two_pow_cast_zmod2 hW]
  simp

lemma lsbZMod2_ofNat {W : ℕ} (hW : 1 ≤ W) (c : ℕ) :
    lsbZMod2 (BitVec.ofNat W c) = (c : ZMod 2) := by
  unfold lsbZMod2
  rw [BitVec.toNat_ofNat, mod_two_pow_cast_zmod2 hW]

lemma lsbZMod2_ofInt_bit {W : ℕ} (hW : 1 ≤ W) (b : ZMod 2) :
    lsbZMod2 (BitVec.ofInt W (if b = 0 then 0 else 1)) = b := by
  fin_cases b
  · change lsbZMod2 (BitVec.ofNat W 0) = 0
    rw [lsbZMod2_ofNat hW]; simp
  · change lsbZMod2 (BitVec.ofInt W 1) = 1
    have h1 : BitVec.ofInt W (1 : Int) = BitVec.ofNat W 1 := rfl
    rw [h1, lsbZMod2_ofNat hW]; simp

lemma lsbZMod2_eq_toInt_cast {W : ℕ} (hW : 1 ≤ W) (w : BitVec W) :
    ((w.toInt : ℤ) : ZMod 2) = lsbZMod2 w := by
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs
  · simp [lsbZMod2]
  · push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_pow (by omega), sub_zero]
    rfl

lemma lsbZMod2_add {W : ℕ} (hW : 1 ≤ W) (x y : BitVec W) :
    lsbZMod2 (x + y) = lsbZMod2 x + lsbZMod2 y := by
  unfold lsbZMod2
  rw [BitVec.toNat_add, mod_two_pow_cast_zmod2 hW]
  push_cast
  rfl

lemma lsbZMod2_sub {W : ℕ} (hW : 1 ≤ W) (x y : BitVec W) :
    lsbZMod2 (x - y) = lsbZMod2 x + lsbZMod2 y := by
  have hsum : lsbZMod2 ((x - y) + y) = lsbZMod2 x := by rw [BitVec.sub_add_cancel]
  rw [lsbZMod2_add hW] at hsum
  have hadd : (lsbZMod2 (x - y) + lsbZMod2 y) + lsbZMod2 y = lsbZMod2 x + lsbZMod2 y :=
    congrArg (· + lsbZMod2 y) hsum
  have hdup : lsbZMod2 y + lsbZMod2 y = 0 := by
    generalize lsbZMod2 y = b
    fin_cases b <;> decide
  rwa [add_assoc, hdup, add_zero] at hadd

lemma lsbZMod2_mul {W : ℕ} (hW : 1 ≤ W) (x y : BitVec W) :
    lsbZMod2 (x * y) = lsbZMod2 x * lsbZMod2 y := by
  unfold lsbZMod2
  rw [BitVec.toNat_mul, mod_two_pow_cast_zmod2 hW]
  push_cast
  rfl

lemma lsbZMod2_and {W : ℕ} (x y : BitVec W) :
    lsbZMod2 (x &&& y) = lsbZMod2 x * lsbZMod2 y := by
  unfold lsbZMod2
  rw [BitVec.toNat_and, nat_cast_zmod2_eq_testBit_zero, nat_cast_zmod2_eq_testBit_zero x.toNat,
    nat_cast_zmod2_eq_testBit_zero y.toNat, Nat.testBit_and]
  cases x.toNat.testBit 0 <;> cases y.toNat.testBit 0 <;> decide

lemma lsbZMod2_xor {W : ℕ} (x y : BitVec W) :
    lsbZMod2 (x ^^^ y) = lsbZMod2 x + lsbZMod2 y := by
  unfold lsbZMod2
  rw [BitVec.toNat_xor, nat_cast_zmod2_eq_testBit_zero, nat_cast_zmod2_eq_testBit_zero x.toNat,
    nat_cast_zmod2_eq_testBit_zero y.toNat, Nat.testBit_xor]
  cases x.toNat.testBit 0 <;> cases y.toNat.testBit 0 <;> decide

lemma lsbZMod2_or {W : ℕ} (x y : BitVec W) :
    lsbZMod2 (x ||| y) = 1 + (1 + lsbZMod2 x) * (1 + lsbZMod2 y) := by
  unfold lsbZMod2
  rw [BitVec.toNat_or, nat_cast_zmod2_eq_testBit_zero, nat_cast_zmod2_eq_testBit_zero x.toNat,
    nat_cast_zmod2_eq_testBit_zero y.toNat, Nat.testBit_or]
  cases x.toNat.testBit 0 <;> cases y.toNat.testBit 0 <;> decide

/-- Direct 2-adically causal `StdInstr` subset `{one, const, add, sub, mul, bitAnd, bitOr, bitXor}`:
every full-word ring and bitwise Boolean operation without shifts, division, indirect memory
addressing, or branches. -/
def _root_.TruthMines.Core.ComputationalModels.WordRAM.StdInstr.isTwoAdicDirect :
    StdInstr → Bool
  | .one _ | .const _ _ | .add _ _ _ | .sub _ _ _
  | .mul _ _ _ | .bitAnd _ _ _ | .bitOr _ _ _ | .bitXor _ _ _ => true
  | .udiv _ _ _ | .shl _ _ _ | .shr _ _ _
  | .load _ _ | .store _ _ | .bltz _ _ | .accept | .reject => false

/-- Nonlinear 2-adic instructions `{mul, bitAnd, bitOr}` (whereas `{one, const, add, sub, bitXor}`
are `𝔽₂`-affine on LSBs and require `0` AND gates). -/
def _root_.TruthMines.Core.ComputationalModels.WordRAM.StdInstr.isNonlinearTwoAdic :
    StdInstr → Bool
  | .mul _ _ _ | .bitAnd _ _ _ | .bitOr _ _ _ => true
  | _ => false

private def affConst {I : Type} (g : ℕ) (c : ZMod 2) : SixVsSeven.Affine I g where
  const := c
  lin _ := 0
  gat _ := 0

private def affAdd {I : Type} {g : ℕ} (A B : SixVsSeven.Affine I g) : SixVsSeven.Affine I g where
  const := A.const + B.const
  lin i := A.lin i + B.lin i
  gat j := A.gat j + B.gat j

private def affWeaken {I : Type} {g : ℕ} (A : SixVsSeven.Affine I g) :
    SixVsSeven.Affine I (g + 1) where
  const := A.const
  lin := A.lin
  gat := Fin.lastCases 0 A.gat

private def affLastGate {I : Type} (g : ℕ) : SixVsSeven.Affine I (g + 1) where
  const := 0
  lin _ := 0
  gat j := if j = Fin.last g then 1 else 0

private lemma evalBelow_affConst {I : Type} [Fintype I] {g : ℕ} (c : ZMod 2)
    (x : I → ZMod 2) (b : ℕ) (v : (j : Fin g) → j.val < b → ZMod 2) :
    (affConst g c).evalBelow x b v = c := by
  simp [affConst, SixVsSeven.Affine.evalBelow]

private lemma evalBelow_affAdd {I : Type} [Fintype I] {g : ℕ}
    (A B : SixVsSeven.Affine I g) (x : I → ZMod 2) (b : ℕ)
    (v : (j : Fin g) → j.val < b → ZMod 2) :
    (affAdd A B).evalBelow x b v = A.evalBelow x b v + B.evalBelow x b v := by
  unfold affAdd SixVsSeven.Affine.evalBelow
  have hg :
      (∑ j : Fin g, if h : j.val < b then (A.gat j + B.gat j) * v j h else 0) =
        (∑ j : Fin g, if h : j.val < b then A.gat j * v j h else 0) +
          (∑ j : Fin g, if h : j.val < b then B.gat j * v j h else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < b <;> simp [hj, add_mul]
  rw [hg]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

private lemma evalBelow_affWeaken {I : Type} [Fintype I] {g : ℕ}
    (A : SixVsSeven.Affine I g) (x : I → ZMod 2) (b : ℕ) (hb : b ≤ g)
    (v : (j : Fin (g + 1)) → j.val < b → ZMod 2) :
    (affWeaken A).evalBelow x b v =
      A.evalBelow x b (fun j hj => v j.castSucc hj) := by
  unfold affWeaken SixVsSeven.Affine.evalBelow
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last g).val < b) := by simp; omega
  simp only [hlast, ↓reduceDIte, add_zero, Fin.lastCases_castSucc]
  rfl

private structure TwoAdicSymState (I : Type) where
  size : ℕ
  left : Fin size → SixVsSeven.Affine I size
  right : Fin size → SixVsSeven.Affine I size
  cell : Int → SixVsSeven.Affine I size

private abbrev TwoAdicSymState.unitCircuit {I : Type} (S : TwoAdicSymState I) :
    SixVsSeven.Circuit I Unit where
  size := S.size
  left := S.left
  right := S.right
  out _ := affConst S.size 0

private abbrev TwoAdicSymState.snocGate {I : Type} (S : TwoAdicSymState I)
    (L R : SixVsSeven.Affine I S.size)
    (dst : Int) (dstExpr : SixVsSeven.Affine I (S.size + 1)) : TwoAdicSymState I where
  size := S.size + 1
  left := Fin.lastCases (affWeaken L) (fun j => affWeaken (S.left j))
  right := Fin.lastCases (affWeaken R) (fun j => affWeaken (S.right j))
  cell a := if a = dst then dstExpr else affWeaken (S.cell a)

private lemma snocGate_gateVal {I : Type} [Fintype I] (S : TwoAdicSymState I)
    (L R : SixVsSeven.Affine I S.size) (dst : Int) (dstExpr : SixVsSeven.Affine I (S.size + 1))
    (x : I → ZMod 2) :
    (∀ r : Fin S.size,
      (S.snocGate L R dst dstExpr).unitCircuit.gateVal x r.castSucc =
        S.unitCircuit.gateVal x r) ∧
    (S.snocGate L R dst dstExpr).unitCircuit.gateVal x (Fin.last S.size) =
      L.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) *
        R.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) := by
  let S' := S.snocGate L R dst dstExpr
  have hprev : ∀ n : ℕ, ∀ r : Fin S.size, r.val < n →
      S'.unitCircuit.gateVal x r.castSucc = S.unitCircuit.gateVal x r := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr
      conv_lhs => rw [SixVsSeven.Circuit.gateVal]
      conv_rhs => rw [SixVsSeven.Circuit.gateVal]
      have hL : S'.unitCircuit.left r.castSucc = affWeaken (S.left r) := by
        dsimp [S', TwoAdicSymState.snocGate, TwoAdicSymState.unitCircuit]
        exact Fin.lastCases_castSucc r
      have hR : S'.unitCircuit.right r.castSucc = affWeaken (S.right r) := by
        dsimp [S', TwoAdicSymState.snocGate, TwoAdicSymState.unitCircuit]
        exact Fin.lastCases_castSucc r
      rw [hL, hR, Fin.val_castSucc, evalBelow_affWeaken _ _ _ (le_of_lt r.isLt),
        evalBelow_affWeaken _ _ _ (le_of_lt r.isLt)]
      have heq_v :
          (fun (j : Fin S.size) (hj : j.val < r.val) => S'.unitCircuit.gateVal x j.castSucc) =
          (fun (j : Fin S.size) (hj : j.val < r.val) => S.unitCircuit.gateVal x j) := by
        funext j hj
        exact ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hr))
      rw [heq_v]
  have hall_prev : ∀ r : Fin S.size,
      S'.unitCircuit.gateVal x r.castSucc = S.unitCircuit.gateVal x r :=
    fun r => hprev S.size r r.isLt
  refine ⟨hall_prev, ?_⟩
  conv_lhs => rw [SixVsSeven.Circuit.gateVal]
  have hL : S'.unitCircuit.left (Fin.last S.size) = affWeaken L := by
    dsimp [S', TwoAdicSymState.snocGate, TwoAdicSymState.unitCircuit]
    exact Fin.lastCases_last
  have hR : S'.unitCircuit.right (Fin.last S.size) = affWeaken R := by
    dsimp [S', TwoAdicSymState.snocGate, TwoAdicSymState.unitCircuit]
    exact Fin.lastCases_last
  rw [hL, hR, Fin.val_last, evalBelow_affWeaken _ _ _ le_rfl, evalBelow_affWeaken _ _ _ le_rfl]
  have heq_v :
      (fun (j : Fin S.size) (_hj : j.val < S.size) => S'.unitCircuit.gateVal x j.castSucc) =
      (fun (j : Fin S.size) (_hj : j.val < S.size) => S.unitCircuit.gateVal x j) := by
    funext j _; exact hall_prev j
  rw [heq_v]

private def TwoAdicSymState.stepInstr {I : Type} (S : TwoAdicSymState I) :
    StdInstr → TwoAdicSymState I
  | .one dst =>
    { S with cell := fun a => if a = dst then affConst S.size 1 else S.cell a }
  | .const dst c =>
    { S with cell := fun a => if a = dst then affConst S.size (c : ZMod 2) else S.cell a }
  | .add dst j k | .sub dst j k | .bitXor dst j k =>
    { S with cell := fun a => if a = dst then affAdd (S.cell j) (S.cell k) else S.cell a }
  | .mul dst j k | .bitAnd dst j k =>
    S.snocGate (S.cell j) (S.cell k) dst (affLastGate S.size)
  | .bitOr dst j k =>
    S.snocGate
      (affAdd (affConst S.size 1) (S.cell j))
      (affAdd (affConst S.size 1) (S.cell k))
      dst
      (affAdd (affConst (S.size + 1) 1) (affLastGate S.size))
  | _ => S

private lemma stepInstr_size {I : Type} (S : TwoAdicSymState I) (ins : StdInstr) :
    (S.stepInstr ins).size = S.size + (if ins.isNonlinearTwoAdic then 1 else 0) := by
  cases ins <;> rfl

private lemma stepInstr_sound {I : Type} [Fintype I] {W : ℕ} (hW : 1 ≤ W)
    (S : TwoAdicSymState I) (ins : StdInstr) (hdir : ins.isTwoAdicDirect = true)
    (x : I → ZMod 2) (m m' : Int → BitVec W)
    (hstep : stepStraightLine ins m = some m')
    (hmatch : ∀ a : Int,
      (S.cell a).evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) = lsbZMod2 (m a)) :
    ∀ a : Int,
      ((S.stepInstr ins).cell a).evalBelow x (S.stepInstr ins).size
        (fun j _ => (S.stepInstr ins).unitCircuit.gateVal x j) = lsbZMod2 (m' a) := by
  have evalLast : ∀ (L R : SixVsSeven.Affine I S.size) (dst : Int)
      (dstExpr : SixVsSeven.Affine I (S.size + 1)),
      let S' := S.snocGate L R dst dstExpr
      (affLastGate (I := I) S.size).evalBelow x S'.size
        (fun j _ => S'.unitCircuit.gateVal x j) =
      L.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) *
        R.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) := by
    intro L R dst dstExpr S'
    obtain ⟨_, hlast⟩ := snocGate_gateVal S L R dst dstExpr x
    unfold affLastGate SixVsSeven.Affine.evalBelow
    simp only [zero_add, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_eq_single (Fin.last S.size)]
    · have hlt : (Fin.last S.size).val < S.size + 1 := Nat.lt_succ_self _
      change (if h : (Fin.last S.size).val < S.size + 1 then
          (if Fin.last S.size = Fin.last S.size then (1 : ZMod 2) else 0) *
            S'.unitCircuit.gateVal x (Fin.last S.size)
        else 0) = _
      simp only [hlt, ↓reduceDIte, ↓reduceIte, one_mul]
      exact hlast
    · intro j _ hj
      by_cases hlt : j.val < S'.size <;> simp [hlt, hj]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have evalWeakenOld : ∀ (L R : SixVsSeven.Affine I S.size) (dst : Int)
      (dstExpr : SixVsSeven.Affine I (S.size + 1)) (A : SixVsSeven.Affine I S.size),
      let S' := S.snocGate L R dst dstExpr
      (affWeaken A).evalBelow x S'.size (fun j _ => S'.unitCircuit.gateVal x j) =
        A.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) := by
    intro L R dst dstExpr A S'
    obtain ⟨hprev, _⟩ := snocGate_gateVal S L R dst dstExpr x
    unfold affWeaken SixVsSeven.Affine.evalBelow
    congr 1
    change (∑ j : Fin (S.size + 1), if h : j.val < S.size + 1 then
        Fin.lastCases 0 A.gat j * S'.unitCircuit.gateVal x j else 0) = _
    rw [Fin.sum_univ_castSucc]
    have hlast_lt : (Fin.last S.size).val < S.size + 1 := Nat.lt_succ_self _
    simp only [hlast_lt, ↓reduceDIte, Fin.lastCases_last, zero_mul, add_zero,
      Fin.lastCases_castSucc]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : j.castSucc.val < S.size + 1 := Nat.lt_succ_of_lt j.isLt
    have hj0 : j.val < S.size := j.isLt
    simp only [hj1, hj0, ↓reduceDIte]
    rw [hprev j]
  cases ins with
  | one dst =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affConst]
      exact (lsbZMod2_one hW).symm
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | const dst c =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affConst, lsbZMod2_ofNat hW]
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | add dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affAdd]
      rw [hmatch j, hmatch k, lsbZMod2_add hW]
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | sub dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affAdd]
      rw [hmatch j, hmatch k, lsbZMod2_sub hW]
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | bitXor dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affAdd]
      rw [hmatch j, hmatch k, lsbZMod2_xor]
    · simp only [ha, ↓reduceIte]
      exact hmatch a
  | mul dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp only [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte]
      rw [evalLast (S.cell j) (S.cell k) dst (affLastGate S.size), hmatch j, hmatch k,
        lsbZMod2_mul hW]
    · simp only [ha, ↓reduceIte]
      rw [evalWeakenOld (S.cell j) (S.cell k) dst (affLastGate S.size) (S.cell a), hmatch a]
  | bitAnd dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp only [TwoAdicSymState.stepInstr]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte]
      rw [evalLast (S.cell j) (S.cell k) dst (affLastGate S.size), hmatch j, hmatch k,
        lsbZMod2_and]
    · simp only [ha, ↓reduceIte]
      rw [evalWeakenOld (S.cell j) (S.cell k) dst (affLastGate S.size) (S.cell a), hmatch a]
  | bitOr dst j k =>
    dsimp [stepStraightLine] at hstep; injection hstep with hm'; subst hm'
    intro a
    dsimp only [TwoAdicSymState.stepInstr]
    let L := affAdd (affConst S.size 1) (S.cell j)
    let R := affAdd (affConst S.size 1) (S.cell k)
    let E := affAdd (affConst (S.size + 1) 1) (affLastGate (I := I) S.size)
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte, evalBelow_affAdd, evalBelow_affConst]
      rw [evalLast L R dst E]
      dsimp [L, R]
      rw [evalBelow_affAdd, evalBelow_affAdd, evalBelow_affConst,
        hmatch j, hmatch k, lsbZMod2_or]
    · simp only [ha, ↓reduceIte]
      rw [evalWeakenOld L R dst E (S.cell a), hmatch a]
  | udiv _ _ _ | shl _ _ _ | shr _ _ _ | load _ _ | store _ _ | bltz _ _ | accept | reject =>
    cases hdir

private lemma fold_twoAdic_prog {I : Type} [Fintype I] {W : ℕ} (hW : 1 ≤ W)
    (P : List StdInstr) (hdir : ∀ ins ∈ P, ins.isTwoAdicDirect = true)
    (S₀ : TwoAdicSymState I) :
    ∃ S_f : TwoAdicSymState I,
      S_f.size = S₀.size + P.countP StdInstr.isNonlinearTwoAdic ∧
      ∀ (x : I → ZMod 2) (m₀ m_f : Int → BitVec W),
        runStraightLine P m₀ = some m_f →
        (∀ a : Int,
          (S₀.cell a).evalBelow x S₀.size (fun j _ => S₀.unitCircuit.gateVal x j) =
            lsbZMod2 (m₀ a)) →
        ∀ a : Int,
          (S_f.cell a).evalBelow x S_f.size (fun j _ => S_f.unitCircuit.gateVal x j) =
            lsbZMod2 (m_f a) := by
  induction P generalizing S₀ with
  | nil =>
    refine ⟨S₀, by simp, fun x m₀ m_f hrun hmatch => ?_⟩
    simp only [runStraightLine, Option.some.injEq] at hrun
    subst hrun
    exact hmatch
  | cons ins rest ih =>
    have hins : ins.isTwoAdicDirect = true := hdir ins List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.isTwoAdicDirect = true :=
      fun y hy => hdir y (List.mem_cons_of_mem _ hy)
    obtain ⟨S_f, hsz, hsound⟩ := ih hrest (S₀.stepInstr ins)
    refine ⟨S_f, ?_, ?_⟩
    · rw [hsz, stepInstr_size, List.countP_cons]
      omega
    · intro x m₀ m_f hrun hmatch
      simp only [runStraightLine] at hrun
      cases hst : stepStraightLine ins m₀ with
      | none => simp [hst] at hrun
      | some m₁ =>
        simp only [hst] at hrun
        exact hsound x m₁ m_f hrun (stepInstr_sound hW S₀ ins hins x m₀ m₁ hst hmatch)

private lemma execStd_straightLine_prefix_inv {W : ℕ} (P₀ B : List StdInstr)
    (hdir : ∀ ins ∈ B, ins.isTwoAdicDirect = true) :
    ∀ (t : ℕ) (m : Int → BitVec W) {v : Bool} {m_f : Int → BitVec W},
      execStd (P₀ ++ B ++ [StdInstr.accept]) t P₀.length m = some (v, m_f) →
      runStraightLine B m = some m_f := by
  induction B generalizing P₀ with
  | nil =>
    intro t m v m_f hex
    cases t with
    | zero => simp [execStd] at hex
    | succ t =>
      have hget : (P₀ ++ [] ++ [StdInstr.accept]).getD P₀.length .reject = .accept := by
        simp [List.getD_eq_getElem?_getD]
      simp only [execStd, hget, Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨_, rfl⟩
      rfl
  | cons ins rest ih =>
    intro t m v m_f hex
    have hins : ins.isTwoAdicDirect = true := hdir ins List.mem_cons_self
    have hrest : ∀ y ∈ rest, y.isTwoAdicDirect = true :=
      fun y hy => hdir y (List.mem_cons_of_mem _ hy)
    cases t with
    | zero => simp [execStd] at hex
    | succ t =>
      have hget : (P₀ ++ (ins :: rest) ++ [StdInstr.accept]).getD P₀.length .reject = ins := by
        rw [List.append_assoc]
        simp [List.getD_eq_getElem?_getD]
      have ih_step : ∀ m₁ : Int → BitVec W,
          execStd (P₀ ++ (ins :: rest) ++ [StdInstr.accept]) t (P₀.length + 1) m₁ =
            some (v, m_f) →
          runStraightLine rest m₁ = some m_f := fun m₁ hex₁ => by
        have hex₁' :
            execStd ((P₀ ++ [ins]) ++ rest ++ [StdInstr.accept]) t (P₀ ++ [ins]).length m₁ =
              some (v, m_f) := by
          simpa [List.append_assoc] using hex₁
        exact ih (P₀ ++ [ins]) hrest t m₁ hex₁'
      cases ins with
      | one _ | const _ _ | add _ _ _ | sub _ _ _ | mul _ _ _
      | bitAnd _ _ _ | bitOr _ _ _ | bitXor _ _ _ =>
        rw [execStd, hget] at hex
        exact ih_step _ hex
      | udiv _ _ _ | shl _ _ _ | shr _ _ _ | load _ _ | store _ _ | bltz _ _ | accept | reject =>
        cases hins

private lemma execStd_straightLine_accept_inv {W : ℕ} (B : List StdInstr)
    (hdir : ∀ ins ∈ B, ins.isTwoAdicDirect = true)
    {t : ℕ} {m : Int → BitVec W} {v : Bool} {m_f : Int → BitVec W}
    (hex : execStd (B ++ [StdInstr.accept]) t 0 m = some (v, m_f)) :
    runStraightLine B m = some m_f :=
  execStd_straightLine_prefix_inv [] B hdir t m (by simpa using hex)

private lemma length_rowByRow_eq (n : ℕ) (M : Fin n → Fin n → Int) :
    (rowByRow M).length = n * n := by
  unfold rowByRow rowByRowRect
  have hgen : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
      ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro F
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
        ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
  exact hgen n M

private lemma getElem?_rowByRow_eq {n : ℕ} (M : Fin n → Fin n → Int) (i k : Fin n) :
    (rowByRow M)[i.1 * n + k.1]? = some (M i k) := by
  unfold rowByRow rowByRowRect
  have hgen : ∀ {m : ℕ} (F : Fin m → Fin n → Int) (u : Fin m) (v : Fin n),
      ((List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => F a b).flatten)[u.1 * n + v.1]? =
        some (F u v) := by
    intro m
    induction m with
    | zero => intro _ u _; exact u.elim0
    | succ m ih =>
      intro F u v
      rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ ?_ u
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by simp [v.2])]
        simp [v.2]
      · intro u'
        have hge : (List.ofFn fun b : Fin n => F 0 b).length ≤ u'.1 * n + n + v.1 := by
          simp; omega
        have hidx : (u'.succ).1 * n + v.1 = u'.1 * n + n + v.1 := by
          simp [Fin.val_succ, Nat.succ_mul]
        rw [hidx, List.getElem?_append_right hge]
        have hsub : u'.1 * n + n + v.1 - (List.ofFn fun b : Fin n => F 0 b).length =
            u'.1 * n + v.1 := by simp; omega
        rw [hsub]
        exact ih (fun a b => F a.succ b) u' v
  exact hgen M i k

/-- **2-Adic Shift-Free Word-RAM Matrix Multiplication Lower Bound (Arbitrary Word Length `W ≥ 1`)**:
For **every** word length `W ≥ 1` (even `W ≥ n³` or `W = 2^n`), every straight-line `StdInstr`
program `B_prog ++ [StdInstr.accept]` restricted to the full-word ring and bitwise Boolean
operations `{one, const, add, sub, mul, bitAnd, bitOr, bitXor}` (`isTwoAdicDirect = true`, no
shifts `shl`/`shr`, no `udiv`, and no indirect addressing) that solves `IntMatMulProblem` on
`{0, 1}`-valued `n × n` matrices executes at least `(51 / 40) n² - (17 / 5) n` nonlinear
`{mul, bitAnd, bitOr}` instructions:
`51 * n ^ 2 - 136 * n ≤ 40 * B_prog.countP StdInstr.isNonlinearTwoAdic`
(in particular `> n²` for all `n ≥ 13`, `> n² + 2 n` for all `n ≥ 20`, and `> (5 / 4) n²` for all
`n ≥ 137`). -/
theorem noShiftWordRAM_nonlinear_gates_lower {n W t : ℕ} (hW : 1 ≤ W)
    (B_prog : List StdInstr) (hdir : ∀ ins ∈ B_prog, ins.isTwoAdicDirect = true)
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) (B_prog ++ [StdInstr.accept]) W t) :
    51 * n ^ 2 - 136 * n ≤ 40 * B_prog.countP StdInstr.isNonlinearTwoAdic ∧
      (13 ≤ n → n ^ 2 < B_prog.countP StdInstr.isNonlinearTwoAdic) ∧
      (137 ≤ n → 5 * n ^ 2 < 4 * B_prog.countP StdInstr.isNonlinearTwoAdic) := by
  let initCell (a : Int) : SixVsSeven.Affine (MatMulVar n n n) 0 :=
    if a < 0 then affConst 0 0
    else if a = 0 then affConst 0 (n : ZMod 2)
    else if hA : a.toNat - 1 < n * n then
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp at hA
        · exact hpos
      let u := a.toNat - 1
      let ik : Fin n × Fin n := (⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hA⟩,
        ⟨u % n, Nat.mod_lt u hn⟩)
      { const := 0
        lin := fun v => if v = .inl ik then 1 else 0
        gat := fun r => r.elim0 }
    else if hB : a.toNat - (1 + n * n) < n * n ∧ 1 + n * n ≤ a.toNat then
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hpos
        · simp at hB
        · exact hpos
      let u := a.toNat - (1 + n * n)
      let kj : Fin n × Fin n := (⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hB.1⟩,
        ⟨u % n, Nat.mod_lt u hn⟩)
      { const := 0
        lin := fun v => if v = .inr kj then 1 else 0
        gat := fun r => r.elim0 }
    else affConst 0 0
  let S₀ : TwoAdicSymState (MatMulVar n n n) :=
    { size := 0
      left := fun r => r.elim0
      right := fun r => r.elim0
      cell := initCell }
  obtain ⟨S_f, hsz_f, hsound_f⟩ := fold_twoAdic_prog hW B_prog hdir S₀
  dsimp [S₀] at hsz_f
  rw [zero_add] at hsz_f
  let C : SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n) :=
    { size := S_f.size
      left := S_f.left
      right := S_f.right
      out := fun ij => S_f.cell ((1 + 2 * n * n + (ij.1.1 * n + ij.2.1) : ℕ) : Int) }
  have hgate_eq : ∀ (z : MatMulVar n n n → ZMod 2) (r : Fin S_f.size),
      C.gateVal z r = S_f.unitCircuit.gateVal z r := by
    intro z
    have hgen : ∀ m : ℕ, ∀ r : Fin S_f.size, r.val < m →
        C.gateVal z r = S_f.unitCircuit.gateVal z r := by
      intro m
      induction m with
      | zero => intro r hr; omega
      | succ m ih =>
        intro r hr
        conv_lhs => rw [SixVsSeven.Circuit.gateVal]
        conv_rhs => rw [SixVsSeven.Circuit.gateVal]
        have hv :
            (fun (j : Fin S_f.size) (hj : j.val < r.val) => C.gateVal z j) =
            (fun (j : Fin S_f.size) (hj : j.val < r.val) => S_f.unitCircuit.gateVal z j) := by
          funext j hj
          exact ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hr))
        rw [hv]
    exact fun r => hgen S_f.size r r.isLt
  have hC_comp : ∀ (X Y : Fin n × Fin n → ZMod 2) (ij : Fin n × Fin n),
      C.outVal (Sum.elim X Y) ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2) := by
    intro X Y ⟨i, j⟩
    let A_int : Fin n → Fin n → Int := fun p q => if X (p, q) = 0 then 0 else 1
    let B_int : Fin n → Fin n → Int := fun p q => if Y (p, q) = 0 then 0 else 1
    have hA01 : ∀ p q, A_int p q = 0 ∨ A_int p q = 1 := fun p q => by
      dsimp [A_int]; split_ifs <;> simp
    have hB01 : ∀ p q, B_int p q = 0 ∨ B_int p q = 1 := fun p q => by
      dsimp [B_int]; split_ifs <;> simp
    obtain ⟨v, m_f, hex, _, hout⟩ := hsol A_int B_int hA01 hB01
    let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A_int, B_int))
    have hrun : runStraightLine B_prog m₀ = some m_f :=
      execStd_straightLine_accept_inv B_prog hdir hex
    -- Verify initial symbolic match `S₀` against `m₀`.
    have hinit : ∀ a : Int,
        (S₀.cell a).evalBelow (Sum.elim X Y) S₀.size
          (fun r _ => S₀.unitCircuit.gateVal (Sum.elim X Y) r) = lsbZMod2 (m₀ a) := by
      intro a
      by_cases ha_neg : a < 0
      · dsimp [S₀, initCell, m₀, loadWords]
        simp only [ha_neg, ↓reduceIte, evalBelow_affConst]
        change (0 : ZMod 2) = lsbZMod2 (BitVec.ofNat W 0)
        rw [lsbZMod2_ofNat hW]; simp
      · by_cases ha0 : a = 0
        · subst ha0
          have hm0 : m₀ 0 = BitVec.ofNat W n := by
            simp [m₀, loadWords, List.getD_eq_getElem?_getD]
          have hS0 : S₀.cell 0 = affConst 0 (n : ZMod 2) := rfl
          rw [hS0, hm0, evalBelow_affConst, lsbZMod2_ofNat hW]
        · have ha_pos : 1 ≤ a.toNat := by omega
          by_cases hA_rng : a.toNat - 1 < n * n
          · have hn : 0 < n := by
              rcases Nat.eq_zero_or_pos n with rfl | hp
              · simp at hA_rng
              · exact hp
            let u := a.toNat - 1
            let p : Fin n := ⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hA_rng⟩
            let q : Fin n := ⟨u % n, Nat.mod_lt u hn⟩
            have hu_eq : p.1 * n + q.1 = u := by
              have := Nat.div_add_mod u n
              dsimp [p, q]; nlinarith
            dsimp only [S₀, initCell]
            simp only [eq_false ha_neg, eq_false ha0, eq_true hA_rng, ↓reduceIte, ↓reduceDIte]
            unfold SixVsSeven.Affine.evalBelow
            simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
            rw [Finset.sum_eq_single (.inl (p, q))]
            · have hpq : (p, q) = (⟨(a.toNat - 1) / n, (Nat.div_lt_iff_lt_mul hn).mpr hA_rng⟩,
                  ⟨(a.toNat - 1) % n, Nat.mod_lt (a.toNat - 1) hn⟩) := rfl
              simp only [← hpq, ↓reduceIte, one_mul, Sum.elim_inl]
              dsimp [m₀, loadWords, IntMatMulProblem]
              simp only [ha_neg, ↓reduceIte, List.getD_eq_getElem?_getD]
              have ha_idx : a.toNat = u + 1 := by omega
              rw [ha_idx, List.getElem?_cons_succ,
                List.getElem?_append_left (by rw [length_rowByRow_eq]; exact hA_rng),
                ← hu_eq, getElem?_rowByRow_eq A_int p q]
              dsimp [Option.getD, A_int]
              exact (lsbZMod2_ofInt_bit hW (X (p, q))).symm
            · intro v _ hv
              have hpq : (p, q) = (⟨(a.toNat - 1) / n, (Nat.div_lt_iff_lt_mul hn).mpr hA_rng⟩,
                  ⟨(a.toNat - 1) % n, Nat.mod_lt (a.toNat - 1) hn⟩) := rfl
              simp [← hpq, hv]
            · intro habs; exact (habs (Finset.mem_univ _)).elim
          · by_cases hB_rng : a.toNat - (1 + n * n) < n * n ∧ 1 + n * n ≤ a.toNat
            · have hn : 0 < n := by
                rcases Nat.eq_zero_or_pos n with rfl | hp
                · simp at hB_rng
                · exact hp
              let u := a.toNat - (1 + n * n)
              let p : Fin n := ⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hB_rng.1⟩
              let q : Fin n := ⟨u % n, Nat.mod_lt u hn⟩
              have hu_eq : p.1 * n + q.1 = u := by
                have := Nat.div_add_mod u n
                dsimp [p, q]; nlinarith
              dsimp only [S₀, initCell]
              simp only [eq_false ha_neg, eq_false ha0, eq_false hA_rng, eq_true hB_rng,
                ↓reduceIte, ↓reduceDIte]
              unfold SixVsSeven.Affine.evalBelow
              simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
              rw [Finset.sum_eq_single (.inr (p, q))]
              · have hpq : (p, q) =
                    (⟨(a.toNat - (1 + n * n)) / n, (Nat.div_lt_iff_lt_mul hn).mpr hB_rng.1⟩,
                     ⟨(a.toNat - (1 + n * n)) % n, Nat.mod_lt (a.toNat - (1 + n * n)) hn⟩) := rfl
                simp only [← hpq, ↓reduceIte, one_mul, Sum.elim_inr]
                dsimp [m₀, loadWords, IntMatMulProblem]
                simp only [ha_neg, ↓reduceIte, List.getD_eq_getElem?_getD]
                have ha_idx : a.toNat = (n * n + u) + 1 := by omega
                rw [ha_idx, List.getElem?_cons_succ]
                have hge : (rowByRow A_int).length ≤ n * n + u := by
                  rw [length_rowByRow_eq]; omega
                rw [List.getElem?_append_right hge]
                have hsub : n * n + u - (rowByRow A_int).length = p.1 * n + q.1 := by
                  rw [length_rowByRow_eq, hu_eq]; omega
                rw [hsub, getElem?_rowByRow_eq B_int p q]
                dsimp [Option.getD, B_int]
                exact (lsbZMod2_ofInt_bit hW (Y (p, q))).symm
              · intro v _ hv
                have hpq : (p, q) =
                    (⟨(a.toNat - (1 + n * n)) / n, (Nat.div_lt_iff_lt_mul hn).mpr hB_rng.1⟩,
                     ⟨(a.toNat - (1 + n * n)) % n, Nat.mod_lt (a.toNat - (1 + n * n)) hn⟩) := rfl
                simp [← hpq, hv]
              · intro habs; exact (habs (Finset.mem_univ _)).elim
            · have h2nn : 2 * n * n = n * n + n * n := by ring
              have ha_out : 1 + 2 * n * n ≤ a.toNat := by omega
              dsimp only [S₀, initCell]
              simp only [eq_false ha_neg, eq_false ha0, eq_false hA_rng, eq_false hB_rng,
                ↓reduceIte, ↓reduceDIte, evalBelow_affConst]
              dsimp [m₀, loadWords, IntMatMulProblem]
              simp only [ha_neg, ↓reduceIte, List.getD_eq_getElem?_getD]
              have hlen_tot :
                  ((n : Int) :: (rowByRow A_int ++ rowByRow B_int)).length = 1 + 2 * n * n := by
                simp [length_rowByRow_eq]; ring
              rw [List.getElem?_eq_none (by rw [hlen_tot]; exact ha_out)]
              dsimp [Option.getD]
              change (0 : ZMod 2) = lsbZMod2 (BitVec.ofNat W 0)
              rw [lsbZMod2_ofNat hW]; simp
    have hfin := hsound_f (Sum.elim X Y) m₀ m_f hrun hinit
      ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)
    have hout_eq :
        C.outVal (Sum.elim X Y) (i, j) =
          lsbZMod2 (m_f ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)) := by
      unfold SixVsSeven.Circuit.outVal
      have hv :
          (fun (r : Fin S_f.size) (_ : r.val < S_f.size) => C.gateVal (Sum.elim X Y) r) =
          (fun (r : Fin S_f.size) (_ : r.val < S_f.size) =>
            S_f.unitCircuit.gateVal (Sum.elim X Y) r) := by
        funext r _; exact hgate_eq _ r
      change (S_f.cell ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)).evalBelow (Sum.elim X Y)
          S_f.size (fun r _ => C.gateVal (Sum.elim X Y) r) = _
      rw [hv]
      exact hfin
    rw [hout_eq, ← lsbZMod2_eq_toInt_cast hW]
    have hlen_in : (IntMatMulProblem.input (A_int, B_int)).length = 2 * n * n := by
      dsimp [IntMatMulProblem]
      rw [List.length_append, length_rowByRow_eq, length_rowByRow_eq]
      ring
    have hout_ij := hout i j
    rw [hlen_in] at hout_ij
    dsimp only at hout_ij ⊢
    rw [hout_ij]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbit_cast : ∀ b : ZMod 2, (((if b = 0 then (0 : Int) else 1) : Int) : ZMod 2) = b := by
      intro b
      by_cases hb : b = 0
      · simp [hb]
      · simp only [hb, ↓reduceIte, Int.cast_one]
        fin_cases b
        · exact (hb rfl).elim
        · rfl
    dsimp [A_int, B_int]
    rw [hbit_cast (X (i, k)), hbit_cast (Y (k, j))]
  have hlow := (sixVsSeven_fullCube_matMul_lower C hC_comp).1
  dsimp [C] at hlow
  rw [hsz_f] at hlow
  refine ⟨hlow, fun hn13 => ?_, fun hn137 => ?_⟩
  · have : 40 * n ^ 2 < 51 * n ^ 2 - 136 * n := by
      have : 136 * n < 11 * n ^ 2 := by nlinarith
      omega
    omega
  · have : 50 * n ^ 2 < 51 * n ^ 2 - 136 * n := by
      have : 136 * n < n ^ 2 := by nlinarith
      omega
    omega

/-! ### Matching Single-Multiplication Shift Collapse (`countP isNonlinearTwoAdic = 1`) -/

private def sRegPackA : Int := -1
private def sRegPackB : Int := -2
private def sRegProd : Int := -3
private def sRegShift : Int := -4
private def sRegSlotS : Int := -5
private def sRegTmp1 : Int := -6
private def sRegTmp2 : Int := -7

/-- Pack `t` matrix cells (`t ≤ n * n`) into `dst` using **only** `{const, shl, add}`
(`0` `.mul`, `0` `.bitAnd`, `0` `.bitOr`). -/
def emitShiftPack (n S : ℕ) (hn : 0 < n) (dst : Int)
    (addrOf : Fin n → Fin n → Int) (slotOf : Fin n → Fin n → ℕ) :
    (t : ℕ) → (ht : t ≤ n * n) → List StdInstr
  | 0, _ => [.const dst 0]
  | t + 1, ht =>
    let i : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
    let k : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
    emitShiftPack n S hn dst addrOf slotOf t (Nat.le_of_succ_le ht) ++
      [.const sRegShift (slotOf i k * S),
       .shl sRegTmp1 (addrOf i k) sRegShift,
       .add dst dst sRegTmp1]

/-- Extract `t` output entries (`t ≤ n * n`) from `sRegProd` using **only** `{const, shr, shl, sub}`
(`0` `.mul`, `0` `.bitAnd`, `0` `.bitOr`): `(Prod >>> (slot * S)) - (((Prod >>> (slot * S)) >>> S) <<< S)`. -/
def emitShiftSubExtract (n S : ℕ) (hn : 0 < n) :
    (t : ℕ) → (ht : t ≤ n * n) → List StdInstr
  | 0, _ => []
  | t + 1, ht =>
    let i : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
    let j : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
    let outCell : Int := ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)
    emitShiftSubExtract n S hn t (Nat.le_of_succ_le ht) ++
      [.const sRegShift (compactTargetSlot n n i j * S),
       .shr sRegTmp1 sRegProd sRegShift,
       .shr sRegTmp2 sRegTmp1 sRegSlotS,
       .shl sRegTmp2 sRegTmp2 sRegSlotS,
       .sub outCell sRegTmp1 sRegTmp2]

/-- **`1`-Multiplication Shift-Packed Word-RAM Matrix Multiplier**:
Computes exact `n × n` nonnegative integer matrix multiplication using **only `1` single `.mul`
instruction and `0` `.bitAnd`/`.bitOr` instructions** (`countP isNonlinearTwoAdic = 1`) once
bit-shifts (`shl`, `shr`) are available at cubic word length `W ≥ (n³ + n - 1) * S + 1`. -/
def singleMulShiftMatMulProg (n : ℕ) (hn : 0 < n) (S : ℕ) : List StdInstr :=
  [.const sRegSlotS S] ++
  emitShiftPack n S hn sRegPackA
    (fun i k => ((1 + (i.1 * n + k.1) : ℕ) : Int))
    (fun i k => compactLeftSlot n i k) (n * n) le_rfl ++
  emitShiftPack n S hn sRegPackB
    (fun k j => ((1 + n * n + (k.1 * n + j.1) : ℕ) : Int))
    (fun k j => compactRightSlot n n k j) (n * n) le_rfl ++
  [.mul sRegProd sRegPackA sRegPackB] ++
  emitShiftSubExtract n S hn (n * n) le_rfl ++
  [.accept]

/-- Exact `{mul, bitAnd, bitOr}` gate count of `singleMulShiftMatMulProg` is **`1`** for all `n, S`,
establishing a `1`-vs-`Θ(n²)` nonlinear-instruction separation against shift-free 2-adic Word-RAM
programs at the exact same word length `W`. -/
theorem singleMulShiftMatMulProg_nonlinearCount_eq_one (n : ℕ) (hn : 0 < n) (S : ℕ) :
    (singleMulShiftMatMulProg n hn S).countP StdInstr.isNonlinearTwoAdic = 1 := by
  have hpack0 : ∀ (dst : Int) (addrOf : Fin n → Fin n → Int) (slotOf : Fin n → Fin n → ℕ)
      (t : ℕ) (ht : t ≤ n * n),
      (emitShiftPack n S hn dst addrOf slotOf t ht).countP StdInstr.isNonlinearTwoAdic = 0 := by
    intro dst addrOf slotOf t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp [emitShiftPack, List.countP_append, ih (Nat.le_of_succ_le ht),
        StdInstr.isNonlinearTwoAdic]
  have hext0 : ∀ (t : ℕ) (ht : t ≤ n * n),
      (emitShiftSubExtract n S hn t ht).countP StdInstr.isNonlinearTwoAdic = 0 := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp [emitShiftSubExtract, List.countP_append, ih (Nat.le_of_succ_le ht),
        StdInstr.isNonlinearTwoAdic]
  simp [singleMulShiftMatMulProg, List.countP_append, List.countP_cons, hpack0, hext0,
    StdInstr.isNonlinearTwoAdic]


theorem length_singleMulShiftMatMulProg (n : ℕ) (hn : 0 < n) (S : ℕ) :
    (singleMulShiftMatMulProg n hn S).length = 11 * n ^ 2 + 5 := by
  have hpack : ∀ (dst : Int) (addrOf : Fin n → Fin n → Int) (slotOf : Fin n → Fin n → ℕ)
      (t : ℕ) (ht : t ≤ n * n),
      (emitShiftPack n S hn dst addrOf slotOf t ht).length = 1 + 3 * t := by
    intro dst addrOf slotOf t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp [emitShiftPack, List.length_append, ih (Nat.le_of_succ_le ht)]
      ring
  have hext : ∀ (t : ℕ) (ht : t ≤ n * n),
      (emitShiftSubExtract n S hn t ht).length = 5 * t := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp [emitShiftSubExtract, List.length_append, ih (Nat.le_of_succ_le ht)]
      ring
  simp only [singleMulShiftMatMulProg, List.length_append, List.length_cons, List.length_nil,
    hpack, hext]
  ring

private lemma bitvec_ofNat_shl_slot {W S slot x : ℕ}
    (hx : x < 2 ^ W) (hsh : slot * S < 2 ^ W) :
    (BitVec.ofNat W x) <<< (BitVec.ofNat W (slot * S)).toNat =
      BitVec.ofNat W (x * (2 ^ S) ^ slot) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh, BitVec.toNat_shiftLeft,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    Nat.mul_comm slot S, Nat.pow_mul]

private lemma bitvec_shift_sub_extract {W S slot P : ℕ}
    (hP : P < 2 ^ W) (hsh : slot * S < 2 ^ W) (hS : S < 2 ^ W) :
    let v1 := (BitVec.ofNat W P) >>> (BitVec.ofNat W (slot * S)).toNat
    let v2 := v1 >>> (BitVec.ofNat W S).toNat
    let v3 := v2 <<< (BitVec.ofNat W S).toNat
    v1 - v3 = BitVec.ofNat W ((P / (2 ^ S) ^ slot) % 2 ^ S) := by
  intro v1 v2 v3
  have hsh_eq : (BitVec.ofNat W (slot * S)).toNat = slot * S := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsh]
  have hS_eq : (BitVec.ofNat W S).toNat = S := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hS]
  have hpow : 2 ^ (slot * S) = (2 ^ S) ^ slot := by
    rw [Nat.mul_comm slot S, Nat.pow_mul]
  let Q := P / (2 ^ S) ^ slot
  have hQ_lt : Q < 2 ^ W := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hP
  have hv1 : v1 = BitVec.ofNat W Q := by
    apply BitVec.eq_of_toNat_eq
    dsimp [v1, Q]
    rw [hsh_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hP,
      Nat.shiftRight_eq_div_pow, hpow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQ_lt]
  have hdiv_lt : Q / 2 ^ S < 2 ^ W := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hQ_lt
  have hv2 : v2 = BitVec.ofNat W (Q / 2 ^ S) := by
    apply BitVec.eq_of_toNat_eq
    dsimp [v2]
    rw [hv1, hS_eq, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hQ_lt,
      Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt]
  have hmul_lt : (Q / 2 ^ S) * 2 ^ S < 2 ^ W :=
    Nat.lt_of_le_of_lt (Nat.div_mul_le_self Q (2 ^ S)) hQ_lt
  have hv3 : v3 = BitVec.ofNat W ((Q / 2 ^ S) * 2 ^ S) := by
    apply BitVec.eq_of_toNat_eq
    dsimp [v3]
    rw [hv2, hS_eq, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdiv_lt,
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt hmul_lt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hmul_lt]
  rw [hv1, hv3]
  have hmod : Q % 2 ^ S + (Q / 2 ^ S) * 2 ^ S = Q := by
    have := Nat.div_add_mod Q (2 ^ S)
    have hcomm : 2 ^ S * (Q / 2 ^ S) = (Q / 2 ^ S) * 2 ^ S := Nat.mul_comm _ _
    omega
  have hsub : (BitVec.ofNat W Q - BitVec.ofNat W ((Q / 2 ^ S) * 2 ^ S)) +
      BitVec.ofNat W ((Q / 2 ^ S) * 2 ^ S) =
      BitVec.ofNat W (Q % 2 ^ S) + BitVec.ofNat W ((Q / 2 ^ S) * 2 ^ S) := by
    rw [BitVec.sub_add_cancel, ← BitVec.ofNat_add, hmod]
  have hcancel := congrArg (· - BitVec.ofNat W ((Q / 2 ^ S) * 2 ^ S)) hsub
  simpa [BitVec.add_sub_cancel] using hcancel

private lemma fin_pair_mul_add_eq_iff {n : ℕ} (hn : 0 < n) (p q : Fin n × Fin n) :
    p.1.1 * n + p.2.1 = q.1.1 * n + q.2.1 ↔ p = q := by
  constructor
  · intro heq
    have hdiv := congrArg (· / n) heq
    rw [Nat.add_comm (p.1.1 * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt p.2.2, zero_add,
      Nat.add_comm (q.1.1 * n), Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt q.2.2,
      zero_add] at hdiv
    rw [hdiv] at heq
    have hmod : p.2.1 = q.2.1 := Nat.add_left_cancel heq
    exact Prod.ext (Fin.ext hdiv) (Fin.ext hmod)
  · rintro rfl; rfl

private lemma runStraightLine_emitShiftPack {W n S : ℕ} (hn : 0 < n)
    (dst : Int) (hdst_neg : dst < 0) (hdst_sh : dst ≠ sRegShift) (hdst_tmp : dst ≠ sRegTmp1)
    (addrOf : Fin n → Fin n → Int) (haddr_nn : ∀ i k, 0 ≤ addrOf i k)
    (slotOf : Fin n → Fin n → ℕ) (hslot_lt : ∀ i k, slotOf i k * S < 2 ^ W)
    (valOf : Fin n → Fin n → ℕ) (hval_lt : ∀ i k, valOf i k < 2 ^ W)
    (m : Int → BitVec W) (hm_val : ∀ i k, m (addrOf i k) = BitVec.ofNat W (valOf i k))
    (t : ℕ) (ht : t ≤ n * n) :
    ∃ m' : Int → BitVec W,
      runStraightLine (emitShiftPack n S hn dst addrOf slotOf t ht) m = some m' ∧
      m' dst = BitVec.ofNat W
        (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1.1 * n + p.2.1 < t),
          valOf p.1 p.2 * (2 ^ S) ^ slotOf p.1 p.2) ∧
      (∀ a : Int, a ≠ dst → a ≠ sRegShift → a ≠ sRegTmp1 → m' a = m a) := by
  induction t with
  | zero =>
    refine ⟨fun x => if x = dst then BitVec.ofNat W 0 else m x, rfl, ?_, ?_⟩
    · simp
    · intro a h1 _ _; simp [h1]
  | succ t ih =>
    obtain ⟨m₁, hrun₁, hdst₁, hpres₁⟩ := ih (Nat.le_of_succ_le ht)
    simp only [emitShiftPack, runStraightLine_append, hrun₁, Option.bind_some]
    set i₀ : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
    set k₀ : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
    have ht_eq : i₀.1 * n + k₀.1 = t := by
      change (t / n) * n + t % n = t
      rw [Nat.mul_comm (t / n) n, Nat.div_add_mod]
    have haddr_ne_dst : addrOf i₀ k₀ ≠ dst := by have := haddr_nn i₀ k₀; omega
    have haddr_ne_sh : addrOf i₀ k₀ ≠ sRegShift := by
      have := haddr_nn i₀ k₀; unfold sRegShift; omega
    have haddr_ne_tmp : addrOf i₀ k₀ ≠ sRegTmp1 := by
      have := haddr_nn i₀ k₀; unfold sRegTmp1; omega
    have hm₁_addr : m₁ (addrOf i₀ k₀) = BitVec.ofNat W (valOf i₀ k₀) :=
      (hpres₁ _ haddr_ne_dst haddr_ne_sh haddr_ne_tmp).trans (hm_val i₀ k₀)
    refine ⟨_, rfl, ?_, ?_⟩
    · dsimp only [runStraightLine, stepStraightLine]
      simp only [↓reduceIte, hdst_tmp, hdst_sh, haddr_ne_sh, hdst₁, hm₁_addr]
      rw [bitvec_ofNat_shl_slot (hval_lt i₀ k₀) (hslot_lt i₀ k₀), ← BitVec.ofNat_add]
      congr 1
      have hfilt : (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 * n + p.2.1 < t + 1) =
          insert (i₀, k₀) (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 * n + p.2.1 < t) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hlt
          rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with h | heq
          · exact Or.inr h
          · exact Or.inl ((fin_pair_mul_add_eq_iff hn p (i₀, k₀)).mp (heq.trans ht_eq.symm))
        · rintro (rfl | h)
          · dsimp only; rw [ht_eq]; omega
          · omega
      have hnotMem : (i₀, k₀) ∉
          (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 * n + p.2.1 < t) := by
        simp [ht_eq]
      rw [hfilt, Finset.sum_insert hnotMem, add_comm]
    · intro a h1 h2 h3
      dsimp only [runStraightLine, stepStraightLine]
      simp only [h1, h2, h3, ↓reduceIte]
      exact hpres₁ a h1 h2 h3

/-- **End-to-End Soundness of `singleMulShiftMatMulProg` (`countP isNonlinearTwoAdic = 1`)**:
For every `n ≥ 1`, nonnegative `M`-bounded `n × n` integer matrices `A, B`, slot width `S`
(`n * M ^ 2 < 2 ^ S`), and word length `W ≥ (n * n * n + n - 1) * S + 1`, the `1`-multiplication
shift-packed program `singleMulShiftMatMulProg n hn S` solves `IntMatMulProblem` in
`11 * n ^ 2 + 5` steps (`IntMatMulProblem.SolvedByStd`). -/
theorem singleMulShiftMatMulProg_solves {n M S W : ℕ} (hn : 0 < n)
    (hS : n * M ^ 2 < 2 ^ S) (hW : (n * n * n + n - 1) * S + 1 ≤ W)
    (A B : Fin n → Fin n → Int)
    (hA_nn : ∀ i k, 0 ≤ A i k) (hA_le : ∀ i k, (A i k).toNat ≤ M)
    (hB_nn : ∀ k j, 0 ≤ B k j) (hB_le : ∀ k j, (B k j).toNat ≤ M) :
    IntMatMulProblem.SolvedByStd (n := n) (A, B)
      (singleMulShiftMatMulProg n hn S) W (11 * n ^ 2 + 5) := by
  have hcub_pos : 1 ≤ n * n * n + n - 1 := by
    have : 1 ≤ n * n * n := Nat.mul_pos (Nat.mul_pos hn hn) hn
    omega
  have hSW1 : S + 1 ≤ W := by
    have : 1 * S ≤ (n * n * n + n - 1) * S := Nat.mul_le_mul_right S hcub_pos
    omega
  have hS_lt_2W : S < 2 ^ W := lt_trans (by omega : S < W) Nat.lt_two_pow_self
  have hM_lt_2S : M < 2 ^ S := by
    rcases Nat.eq_zero_or_pos M with rfl | hM_pos
    · exact Nat.two_pow_pos S
    · have h1 : M ≤ M ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right M hM_pos
      have h2 : 1 * M ^ 2 ≤ n * M ^ 2 := Nat.mul_le_mul_right (M ^ 2) hn
      omega
  have hM_lt_2W : M < 2 ^ W :=
    lt_of_lt_of_le hM_lt_2S (Nat.pow_le_pow_right (by omega) (by omega : S ≤ W))
  let X : Fin n → Fin n → ℕ := fun i k => (A i k).toNat
  let Y : Fin n → Fin n → ℕ := fun k j => (B k j).toNat
  have hX_lt : ∀ i k, X i k < 2 ^ W := fun i k => lt_of_le_of_lt (hA_le i k) hM_lt_2W
  have hY_lt : ∀ k j, Y k j < 2 ^ W := fun k j => lt_of_le_of_lt (hB_le k j) hM_lt_2W
  have hslotL_lt : ∀ i k : Fin n, compactLeftSlot n i k * S < 2 ^ W := fun i k => by
    have hlt := compactLeftSlot_add_compactRightSlot_lt (B₃ := n) i k ⟨n - 1, by omega⟩ ⟨0, hn⟩
    have hle : compactLeftSlot n i k ≤ n * n * n + n - 1 := by
      unfold compactRightSlot at hlt; omega
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right S hle) (by omega)) Nat.lt_two_pow_self
  have hslotR_lt : ∀ k j : Fin n, compactRightSlot n n k j * S < 2 ^ W := fun k j => by
    have hlt := compactLeftSlot_add_compactRightSlot_lt ⟨0, hn⟩ ⟨0, hn⟩ k j
    have hle : compactRightSlot n n k j ≤ n * n * n + n - 1 := by
      unfold compactLeftSlot at hlt; omega
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_right S hle) (by omega)) Nat.lt_two_pow_self
  have hslotT_lt : ∀ i j : Fin n, compactTargetSlot n n i j * S < 2 ^ W := fun i j => by
    have hlt := compactTargetSlot_lt hn i j
    exact lt_of_le_of_lt
      (le_trans (Nat.mul_le_mul_right S (Nat.le_of_lt hlt)) (by omega)) Nat.lt_two_pow_self
  let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))
  have hm₀_A : ∀ i k : Fin n,
      m₀ (((1 + (i.1 * n + k.1) : ℕ) : Int)) = BitVec.ofNat W (X i k) := fun i k => by
    dsimp only [m₀, IntMatMulProblem, X]
    unfold loadWords
    have hnn : ¬ (((1 + (i.1 * n + k.1) : ℕ) : Int) < 0) := by omega
    have hlt : i.1 * n + k.1 < (rowByRow A).length := by
      rw [length_rowByRow_eq]
      calc
        i.1 * n + k.1 < i.1 * n + n := Nat.add_lt_add_left k.2 _
        _ = (i.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.2
    simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
    rw [show 1 + (i.1 * n + k.1) = (i.1 * n + k.1) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left hlt, getElem?_rowByRow_eq A i k]
    dsimp only [Option.getD]
    have hcast : A i k = ((A i k).toNat : Int) := (Int.toNat_of_nonneg (hA_nn i k)).symm
    conv_lhs => rw [hcast]
    rfl
  have hm₀_B : ∀ k j : Fin n,
      m₀ (((1 + n * n + (k.1 * n + j.1) : ℕ) : Int)) = BitVec.ofNat W (Y k j) := fun k j => by
    dsimp only [m₀, IntMatMulProblem, Y]
    unfold loadWords
    have hnn : ¬ (((1 + n * n + (k.1 * n + j.1) : ℕ) : Int) < 0) := by omega
    have hge : (rowByRow A).length ≤ n * n + (k.1 * n + j.1) := by
      rw [length_rowByRow_eq]; omega
    simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
    rw [show 1 + n * n + (k.1 * n + j.1) = (n * n + (k.1 * n + j.1)) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right hge]
    have hsub : n * n + (k.1 * n + j.1) - (rowByRow A).length = k.1 * n + j.1 := by
      rw [length_rowByRow_eq]; omega
    rw [hsub, getElem?_rowByRow_eq B k j]
    dsimp only [Option.getD]
    have hcast : B k j = ((B k j).toNat : Int) := (Int.toNat_of_nonneg (hB_nn k j)).symm
    conv_lhs => rw [hcast]
    rfl
  let m₁ : Int → BitVec W := fun x => if x = sRegSlotS then BitVec.ofNat W S else m₀ x
  have hrun₁ : runStraightLine [StdInstr.const sRegSlotS S] m₀ = some m₁ := rfl
  have hm₁_A : ∀ i k : Fin n,
      m₁ (((1 + (i.1 * n + k.1) : ℕ) : Int)) = BitVec.ofNat W (X i k) := fun i k => by
    have hne : (((1 + (i.1 * n + k.1) : ℕ) : Int)) ≠ sRegSlotS := by unfold sRegSlotS; omega
    dsimp only [m₁]; simp only [hne, ↓reduceIte]; exact hm₀_A i k
  obtain ⟨m₂, hrun₂, hpackA, hpres₂⟩ :=
    runStraightLine_emitShiftPack hn sRegPackA (by decide) (by decide) (by decide)
      (fun i k => ((1 + (i.1 * n + k.1) : ℕ) : Int)) (fun _ _ => Int.natCast_nonneg _)
      (fun i k => compactLeftSlot n i k) hslotL_lt X hX_lt m₁ hm₁_A (n * n) le_rfl
  have hm₂_B : ∀ k j : Fin n,
      m₂ (((1 + n * n + (k.1 * n + j.1) : ℕ) : Int)) = BitVec.ofNat W (Y k j) := fun k j => by
    rw [hpres₂ _ (by unfold sRegPackA; omega) (by unfold sRegShift; omega)
      (by unfold sRegTmp1; omega)]
    have hne : (((1 + n * n + (k.1 * n + j.1) : ℕ) : Int)) ≠ sRegSlotS := by unfold sRegSlotS; omega
    dsimp only [m₁]; simp only [hne, ↓reduceIte]; exact hm₀_B k j
  obtain ⟨m₃, hrun₃, hpackB, hpres₃⟩ :=
    runStraightLine_emitShiftPack hn sRegPackB (by decide) (by decide) (by decide)
      (fun k j => ((1 + n * n + (k.1 * n + j.1) : ℕ) : Int)) (fun _ _ => Int.natCast_nonneg _)
      (fun k j => compactRightSlot n n k j) hslotR_lt Y hY_lt m₂ hm₂_B (n * n) le_rfl
  have hfilt_all :
      (Finset.univ.filter fun p : Fin n × Fin n => p.1.1 * n + p.2.1 < n * n) = Finset.univ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    calc
      p.1.1 * n + p.2.1 < p.1.1 * n + n := Nat.add_lt_add_left p.2.2 _
      _ = (p.1.1 + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n p.1.2
  have hm₃_A : m₃ sRegPackA = BitVec.ofNat W (compactPackLeft (2 ^ S) X) := by
    rw [hpres₃ sRegPackA (by decide) (by decide) (by decide), hpackA, hfilt_all]
    congr 1; exact Fintype.sum_prod_type _
  have hm₃_B : m₃ sRegPackB = BitVec.ofNat W (compactPackRight (2 ^ S) n Y) := by
    rw [hpackB, hfilt_all]
    congr 1; exact Fintype.sum_prod_type _
  have hm₃_S : m₃ sRegSlotS = BitVec.ofNat W S := by
    rw [hpres₃ sRegSlotS (by decide) (by decide) (by decide),
      hpres₂ sRegSlotS (by decide) (by decide) (by decide)]
    simp [m₁]
  let P_val := compactPackLeft (2 ^ S) X * compactPackRight (2 ^ S) n Y
  obtain ⟨hP_lt_R, hP_extract⟩ :=
    compactKronecker3D_single_mul_extracts_matmul (R := 2 ^ S) hn hS hA_le hB_le
  have hP_lt_2W : P_val < 2 ^ W := by
    dsimp [P_val]
    rw [← Nat.pow_mul, Nat.mul_comm S] at hP_lt_R
    exact lt_of_lt_of_le hP_lt_R (Nat.pow_le_pow_right (by omega) (by omega))
  let m₄ : Int → BitVec W := fun x =>
    if x = sRegProd then BitVec.ofNat W P_val else m₃ x
  have hrun₄ : runStraightLine [StdInstr.mul sRegProd sRegPackA sRegPackB] m₃ = some m₄ := by
    dsimp [runStraightLine, stepStraightLine, m₄, P_val]
    rw [hm₃_A, hm₃_B, ← BitVec.ofNat_mul]
  have hm₄_S : m₄ sRegSlotS = BitVec.ofNat W S := by
    dsimp [m₄]; simp only [show sRegSlotS ≠ sRegProd by decide, ↓reduceIte, hm₃_S]
  have hm₄_P : m₄ sRegProd = BitVec.ofNat W P_val := by simp [m₄]
  have hext : ∀ (t : ℕ) (ht : t ≤ n * n),
      ∃ m₅ : Int → BitVec W,
        runStraightLine (emitShiftSubExtract n S hn t ht) m₄ = some m₅ ∧
        m₅ sRegSlotS = BitVec.ofNat W S ∧
        m₅ sRegProd = BitVec.ofNat W P_val ∧
        (∀ (i j : Fin n), i.1 * n + j.1 < t →
          m₅ (((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)) =
            BitVec.ofNat W (∑ k : Fin n, X i k * Y k j)) := by
    intro t ht
    induction t with
    | zero =>
      exact ⟨m₄, rfl, hm₄_S, hm₄_P, fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
    | succ t ih =>
      obtain ⟨m₅, hrun₅, hS₅, hP₅, hout₅⟩ := ih (Nat.le_of_succ_le ht)
      simp only [emitShiftSubExtract, runStraightLine_append, hrun₅, Option.bind_some]
      set i₀ : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
      set j₀ : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
      have ht_eq : i₀.1 * n + j₀.1 = t := by
        change (t / n) * n + t % n = t
        rw [Nat.mul_comm (t / n) n, Nat.div_add_mod]
      refine ⟨_, rfl, ?_, ?_, ?_⟩
      · dsimp only [runStraightLine, stepStraightLine]
        have h1 : sRegSlotS ≠ ((1 + 2 * n * n + (t / n * n + t % n) : ℕ) : Int) := by
          unfold sRegSlotS; omega
        simp only [h1, show sRegSlotS ≠ sRegTmp2 by decide, show sRegSlotS ≠ sRegTmp1 by decide,
          show sRegSlotS ≠ sRegShift by decide, ↓reduceIte, hS₅]
      · dsimp only [runStraightLine, stepStraightLine]
        have h1 : sRegProd ≠ ((1 + 2 * n * n + (t / n * n + t % n) : ℕ) : Int) := by
          unfold sRegProd; omega
        simp only [h1, show sRegProd ≠ sRegTmp2 by decide, show sRegProd ≠ sRegTmp1 by decide,
          show sRegProd ≠ sRegShift by decide, ↓reduceIte, hP₅]
      · intro i j hij
        rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
        · have hne_ij : (i, j) ≠ (i₀, j₀) := fun h => by
            rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            rw [ht_eq] at hlt; omega
          have hne_val : i.1 * n + j.1 ≠ t / n * n + t % n := fun h =>
            hne_ij ((fin_pair_mul_add_eq_iff hn (i, j) (i₀, j₀)).mp h)
          have hne_out : (((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)) ≠
              ((1 + 2 * n * n + (t / n * n + t % n) : ℕ) : Int) := fun h =>
            hne_val (by have := Int.ofNat.inj h; omega)
          have h_t2 : (((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)) ≠ sRegTmp2 := by
            unfold sRegTmp2; omega
          have h_t1 : (((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)) ≠ sRegTmp1 := by
            unfold sRegTmp1; omega
          have h_sh : (((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)) ≠ sRegShift := by
            unfold sRegShift; omega
          dsimp only [runStraightLine, stepStraightLine]
          simp only [hne_out, h_t2, h_t1, h_sh, ↓reduceIte]
          exact hout₅ i j hlt
        · have hij_eq := (fin_pair_mul_add_eq_iff hn (i, j) (i₀, j₀)).mp (heq.trans ht_eq.symm)
          obtain ⟨hi_eq, hj_eq⟩ := Prod.mk.inj hij_eq.symm
          subst hi_eq hj_eq
          dsimp only [runStraightLine, stepStraightLine, i₀, j₀]
          simp only [↓reduceIte, show sRegTmp1 ≠ sRegTmp2 by decide,
            show sRegSlotS ≠ sRegTmp2 by decide, show sRegSlotS ≠ sRegTmp1 by decide,
            show sRegSlotS ≠ sRegShift by decide, show sRegProd ≠ sRegShift by decide,
            hP₅, hS₅]
          rw [bitvec_shift_sub_extract hP_lt_2W (hslotT_lt i₀ j₀) hS_lt_2W]
          congr 1
          exact hP_extract i₀ j₀
  obtain ⟨m_f, hrun₅, _, _, hout_all⟩ := hext (n * n) le_rfl
  let body :=
    [StdInstr.const sRegSlotS S] ++
    emitShiftPack n S hn sRegPackA
      (fun i k => ((1 + (i.1 * n + k.1) : ℕ) : Int))
      (fun i k => compactLeftSlot n i k) (n * n) le_rfl ++
    emitShiftPack n S hn sRegPackB
      (fun k j => ((1 + n * n + (k.1 * n + j.1) : ℕ) : Int))
      (fun k j => compactRightSlot n n k j) (n * n) le_rfl ++
    [StdInstr.mul sRegProd sRegPackA sRegPackB] ++
    emitShiftSubExtract n S hn (n * n) le_rfl
  have hrun_body : runStraightLine body m₀ = some m_f := by
    dsimp only [body]
    simp only [runStraightLine_append, hrun₁, Option.bind_some, hrun₂, hrun₃, hrun₄, hrun₅]
  have hprog_eq : singleMulShiftMatMulProg n hn S = body ++ [StdInstr.accept] := by
    simp only [singleMulShiftMatMulProg, body, List.append_assoc]
  have hlen_eq : body.length + 1 = 11 * n ^ 2 + 5 := by
    have h := length_singleMulShiftMatMulProg n hn S
    rw [hprog_eq, List.length_append, List.length_singleton] at h
    exact h
  refine ⟨true, m_f, ?_, ⟨fun _ => trivial, fun _ => rfl⟩, ?_⟩
  · rw [hprog_eq, ← hlen_eq]
    exact execStd_straightLine_accept body m₀ m_f hrun_body
  · intro i j
    have hij_lt : i.1 * n + j.1 < n * n := by
      calc
        i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.2
    have hlen_in : (IntMatMulProblem.input (A, B)).length = 2 * n * n := by
      dsimp [IntMatMulProblem]
      rw [List.length_append, length_rowByRow_eq, length_rowByRow_eq]; ring
    rw [hlen_in]
    change (m_f (((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int))).toInt = _
    rw [hout_all i j hij_lt]
    let val := ∑ k : Fin n, X i k * Y k j
    have hval_S : val < 2 ^ S := by
      have hle : val ≤ n * M ^ 2 := by
        calc
          val ≤ ∑ _k : Fin n, M ^ 2 :=
            Finset.sum_le_sum fun k _ => by rw [sq]; exact Nat.mul_le_mul (hA_le i k) (hB_le k j)
          _ = n * M ^ 2 := by simp
      exact lt_of_le_of_lt hle hS
    have h2val : 2 * val < 2 ^ W := by
      have hpow : 2 * 2 ^ S ≤ 2 ^ W := by
        calc
          2 * 2 ^ S = 2 ^ (S + 1) := by rw [pow_succ, mul_comm]
          _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hSW1
      omega
    have htoInt : (BitVec.ofNat W val).toInt = (val : Int) := by
      rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : val < 2 ^ W)]
      simp only [h2val, ↓reduceIte]
    rw [htoInt]
    dsimp [val, X, Y]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Int.toNat_of_nonneg (hA_nn i k), Int.toNat_of_nonneg (hB_nn k j)]

/-! ### Exact `0`-vs-`Θ(n²)` Nonlinear Separation on `{0, 1}` Matrix Multiplication via `.shr` -/

private lemma bitvec_bit_mul_via_shr {W : ℕ} (hW4 : 4 ≤ 2 ^ W) {a b : Int}
    (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) :
    ((BitVec.ofInt W a + BitVec.ofInt W b) - (BitVec.ofInt W a ^^^ BitVec.ofInt W b)) >>>
        (1#W).toNat =
      BitVec.ofInt W (a * b) := by
  have h1_lt : 1 < 2 ^ W := by omega
  have h2_lt : 2 < 2 ^ W := by omega
  have h1_toNat : (1#W).toNat = 1 := by
    change 1 % 2 ^ W = 1
    exact Nat.mod_eq_of_lt h1_lt
  rw [h1_toNat]
  have hof1 : BitVec.ofInt W 1 = BitVec.ofNat W 1 := rfl
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · simp
  · simp [BitVec.zero_xor]
  · simp [BitVec.xor_zero]
  · simp only [Int.mul_one, hof1, BitVec.xor_self, BitVec.sub_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt h1_lt, show 1 + 1 = 2 from rfl, Nat.mod_eq_of_lt h2_lt]
    rfl

private def znlDotLoop (n : ℕ) (i j : Fin n) : (k : ℕ) → (hk : k ≤ n) → List StdInstr
  | 0, _ => [.const (-1) 0]
  | k + 1, hk =>
    let addrA : Int := ((1 + (i.1 * n + k) : ℕ) : Int)
    let addrB : Int := ((1 + n * n + (k * n + j.1) : ℕ) : Int)
    znlDotLoop n i j k (Nat.le_of_succ_le hk) ++
      [.add (-2) addrA addrB,
       .bitXor (-4) addrA addrB,
       .sub (-2) (-2) (-4),
       .shr (-2) (-2) (-3),
       .add (-1) (-1) (-2)]

private def znlAllEntries (n : ℕ) (hn : 0 < n) : (t : ℕ) → (ht : t ≤ n * n) → List StdInstr
  | 0, _ => []
  | t + 1, ht =>
    let i : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
    let j : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
    znlAllEntries n hn t (Nat.le_of_succ_le ht) ++
      znlDotLoop n i j n le_rfl ++
      [.add (((1 + 2 * (n * n) + t : ℕ) : Int)) (-1) (-5)]

/-- Straight-line `{one, const, add, sub, bitXor, shr, accept}` Word-RAM program solving `{0, 1}`
`n × n` `IntMatMulProblem` using **`0` nonlinear 2-adic instructions**
(`countP StdInstr.isNonlinearTwoAdic = 0`: zero `.mul`, zero `.bitAnd`, zero `.bitOr`), via the
carry-to-bit-1 identity `a * b = ((a + b) - (a ^^^ b)) >>> 1` for `a, b ∈ {0, 1}`. -/
def zeroNonlinearShiftMatMulProg (n : ℕ) (hn : 0 < n) : List StdInstr :=
  [.one (-3), .const (-5) 0] ++ znlAllEntries n hn (n * n) le_rfl ++ [.accept]

theorem zeroNonlinearShiftMatMulProg_nonlinearCount_eq_zero (n : ℕ) (hn : 0 < n) :
    (zeroNonlinearShiftMatMulProg n hn).countP StdInstr.isNonlinearTwoAdic = 0 := by
  have hdot : ∀ (i j : Fin n) (k : ℕ) (hk : k ≤ n),
      (znlDotLoop n i j k hk).countP StdInstr.isNonlinearTwoAdic = 0 := by
    intro i j k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      simp [znlDotLoop, List.countP_append, ih (Nat.le_of_succ_le hk),
        StdInstr.isNonlinearTwoAdic]
  have hall : ∀ (t : ℕ) (ht : t ≤ n * n),
      (znlAllEntries n hn t ht).countP StdInstr.isNonlinearTwoAdic = 0 := by
    intro t ht
    induction t with
    | zero => rfl
    | succ t ih =>
      simp [znlAllEntries, List.countP_append, ih (Nat.le_of_succ_le ht), hdot,
        StdInstr.isNonlinearTwoAdic]
  simp [zeroNonlinearShiftMatMulProg, List.countP_append, hall, StdInstr.isNonlinearTwoAdic]

/-- **Complete `0`-vs-`Θ(n²)` Shift vs. Shift-Free Nonlinear Separation on `{0, 1}` Inputs**:
Whereas `noShiftWordRAM_nonlinear_gates_lower` forces at least `(51 / 40) n² - (17 / 5) n`
`{mul, bitAnd, bitOr}` instructions for **every** shift-free 2-adic direct program solving `{0, 1}`
`IntMatMulProblem` at any word length `W`, allowing `.shr` collapses
`countP StdInstr.isNonlinearTwoAdic` all the way to **`0`** already at logarithmic word length
`2 * (n + 1) ≤ 2 ^ W`. -/
theorem zeroNonlinearShiftMatMulProg_solves {n W : ℕ} (hn : 0 < n)
    (hW : 2 * (n + 1) ≤ 2 ^ W)
    (A B : Fin n → Fin n → Int)
    (hA : ∀ i k, A i k = 0 ∨ A i k = 1)
    (hB : ∀ k j, B k j = 0 ∨ B k j = 1) :
    IntMatMulProblem.SolvedByStd (n := n) (A, B)
      (zeroNonlinearShiftMatMulProg n hn) W (5 * n ^ 3 + 2 * n ^ 2 + 3) := by
  have hW4 : 4 ≤ 2 ^ W := by omega
  have hdot_len : ∀ (i j : Fin n) (k : ℕ) (hk : k ≤ n),
      (znlDotLoop n i j k hk).length = 5 * k + 1 := by
    intro i j k hk
    induction k with
    | zero => rfl
    | succ k ih => simp [znlDotLoop, ih (Nat.le_of_succ_le hk)]; ring
  have hall_len : ∀ (t : ℕ) (ht : t ≤ n * n),
      (znlAllEntries n hn t ht).length = t * (5 * n + 2) := by
    intro t ht
    induction t with
    | zero => simp [znlAllEntries]
    | succ t ih => simp [znlAllEntries, ih (Nat.le_of_succ_le ht), hdot_len]; ring
  let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))
  let m_init : Int → BitVec W :=
    fun x => if x = -5 then BitVec.ofNat W 0 else if x = -3 then 1#W else m₀ x
  have hrun_init : runStraightLine [.one (-3), .const (-5) 0] m₀ = some m_init := rfl
  have hdot_run : ∀ (i j : Fin n) (m : Int → BitVec W),
      m (-3) = 1#W → m (-5) = 0 →
      (∀ c : Int, 0 ≤ c → c < ((1 + 2 * (n * n) : ℕ) : Int) → m c = m₀ c) →
      ∀ (k : ℕ) (hk : k ≤ n),
      ∃ m' : Int → BitVec W,
        runStraightLine (znlDotLoop n i j k hk) m = some m' ∧
        m' (-3) = 1#W ∧ m' (-5) = 0 ∧
        m' (-1) = BitVec.ofInt W
          (∑ u ∈ Finset.univ.filter (fun u : Fin n => u.1 < k), A i u * B u j) ∧
        (∀ c : Int, 0 ≤ c → m' c = m c) := by
    intro i j m hm3 hm5 hm_in k hk
    induction k with
    | zero =>
      refine ⟨fun x => if x = -1 then BitVec.ofNat W 0 else m x, rfl,
        by simp [hm3], by simp [hm5], ?_, fun c hc => ?_⟩
      · have hemp : (Finset.univ.filter fun u : Fin n => u.1 < 0) = ∅ := by
          refine Finset.ext fun u => ?_; simp
        rw [hemp, Finset.sum_empty]; simp
      · have hne : c ≠ -1 := by omega
        simp [hne]
    | succ k ih =>
      obtain ⟨m₁, hrun₁, hm₁_3, hm₁_5, hm₁_acc, hm₁_pres⟩ := ih (Nat.le_of_succ_le hk)
      simp only [znlDotLoop, runStraightLine_append, hrun₁, Option.bind_some]
      let kFin : Fin n := ⟨k, hk⟩
      have hltA : i.1 * n + k < n * n := by
        calc i.1 * n + k < i.1 * n + n := Nat.add_lt_add_left hk _
          _ = (i.1 + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n i.2
      have hA_cell : m₁ (((1 + (i.1 * n + k) : ℕ) : Int)) = BitVec.ofInt W (A i kFin) := by
        rw [hm₁_pres _ (by omega), hm_in _ (by omega)
          (by exact_mod_cast (by omega : 1 + (i.1 * n + k) < 1 + 2 * (n * n)))]
        dsimp only [m₀, IntMatMulProblem, loadWords]
        have hnn : ¬ (((1 + (i.1 * n + k) : ℕ) : Int) < 0) := by omega
        simp only [kFin, hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
        rw [show 1 + (i.1 * n + k) = (i.1 * n + k) + 1 by omega, List.getElem?_cons_succ,
          List.getElem?_append_left (by rw [length_rowByRow_eq]; exact hltA),
          getElem?_rowByRow_eq A i ⟨k, hk⟩]
        rfl
      have hltB : k * n + j.1 < n * n := by
        calc k * n + j.1 < k * n + n := Nat.add_lt_add_left j.2 _
          _ = (k + 1) * n := by ring
          _ ≤ n * n := Nat.mul_le_mul_right n hk
      have hB_cell : m₁ (((1 + n * n + (k * n + j.1) : ℕ) : Int)) = BitVec.ofInt W (B kFin j) := by
        rw [hm₁_pres _ (by omega), hm_in _ (by omega)
          (by exact_mod_cast (by omega : 1 + n * n + (k * n + j.1) < 1 + 2 * (n * n)))]
        dsimp only [m₀, IntMatMulProblem, loadWords]
        have hnn : ¬ (((1 + n * n + (k * n + j.1) : ℕ) : Int) < 0) := by omega
        simp only [kFin, hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
        rw [show 1 + n * n + (k * n + j.1) = (n * n + (k * n + j.1)) + 1 by omega,
          List.getElem?_cons_succ,
          List.getElem?_append_right (by rw [length_rowByRow_eq]; omega)]
        have hsub : n * n + (k * n + j.1) - (rowByRow A).length = k * n + j.1 := by
          rw [length_rowByRow_eq]; omega
        rw [hsub, getElem?_rowByRow_eq B ⟨k, hk⟩ j]
        rfl
      refine ⟨_, rfl, ?_, ?_, ?_, fun c hc => ?_⟩
      · simp [hm₁_3]
      · simp [hm₁_5]
      · have hneA2 : (((1 + (i.1 * n + k) : ℕ) : Int)) ≠ -2 := by omega
        have hneB2 : (((1 + n * n + (k * n + j.1) : ℕ) : Int)) ≠ -2 := by omega
        dsimp only [runStraightLine, stepStraightLine]
        simp only [↓reduceIte, show (-1 : Int) ≠ -2 by decide, show (-1 : Int) ≠ -4 by decide,
          show (-2 : Int) ≠ -4 by decide, show (-3 : Int) ≠ -2 by decide,
          show (-3 : Int) ≠ -4 by decide, hneA2, hneB2,
          hm₁_acc, hm₁_3, hA_cell, hB_cell]
        rw [bitvec_bit_mul_via_shr hW4 (hA i kFin) (hB kFin j), ← BitVec.ofInt_add]
        congr 1
        have hfilt : (Finset.univ.filter fun u : Fin n => u.1 < k + 1) =
            insert kFin (Finset.univ.filter fun u : Fin n => u.1 < k) := by
          refine Finset.ext fun u => ?_
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff, kFin]; omega
        have hnotMem : kFin ∉ (Finset.univ.filter fun u : Fin n => u.1 < k) := by simp [kFin]
        rw [hfilt, Finset.sum_insert hnotMem, add_comm]
      · have h1 : c ≠ -1 := by omega
        have h2 : c ≠ -2 := by omega
        have h4 : c ≠ -4 := by omega
        simp [h1, h2, h4, hm₁_pres c hc]
  have hall_run : ∀ (t : ℕ) (ht : t ≤ n * n),
      ∃ m' : Int → BitVec W,
        runStraightLine (znlAllEntries n hn t ht) m_init = some m' ∧
        m' (-3) = 1#W ∧ m' (-5) = 0 ∧
        (∀ c : Int, 0 ≤ c → c < ((1 + 2 * (n * n) : ℕ) : Int) → m' c = m₀ c) ∧
        (∀ (i j : Fin n), i.1 * n + j.1 < t →
          m' (((1 + 2 * (n * n) + (i.1 * n + j.1) : ℕ) : Int)) =
            BitVec.ofInt W (∑ u : Fin n, A i u * B u j)) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨m_init, rfl, rfl, by simp [m_init], fun c hc0 _ => ?_,
        fun _ _ h => (Nat.not_lt_zero _ h).elim⟩
      have h5 : c ≠ -5 := by omega
      have h3 : c ≠ -3 := by omega
      simp [m_init, h5, h3]
    | succ t ih =>
      obtain ⟨m₁, hrun₁, hm₁_3, hm₁_5, hm₁_in, hm₁_out⟩ := ih (Nat.le_of_succ_le ht)
      let i₀ : Fin n := ⟨t / n, (Nat.div_lt_iff_lt_mul hn).mpr ht⟩
      let j₀ : Fin n := ⟨t % n, Nat.mod_lt t hn⟩
      obtain ⟨m₂, hrun₂, hm₂_3, hm₂_5, hm₂_acc, hm₂_pres⟩ :=
        hdot_run i₀ j₀ m₁ hm₁_3 hm₁_5 hm₁_in n le_rfl
      dsimp only [i₀, j₀] at hrun₂
      simp only [znlAllEntries, List.append_assoc, runStraightLine_append,
        hrun₁, Option.bind_some, hrun₂]
      have ht_eq : i₀.1 * n + j₀.1 = t := by
        change (t / n) * n + t % n = t; rw [Nat.mul_comm _ n, Nat.div_add_mod]
      refine ⟨_, rfl, ?_, ?_, fun c hc0 hclt => ?_, fun i j hij => ?_⟩
      · have hne : (-3 : Int) ≠ (((1 + 2 * (n * n) + t : ℕ) : Int)) := by omega
        change (if (-3 : Int) = _ then _ else m₂ (-3)) = 1#W
        simp only [hne, ↓reduceIte, hm₂_3]
      · have hne : (-5 : Int) ≠ (((1 + 2 * (n * n) + t : ℕ) : Int)) := by omega
        change (if (-5 : Int) = _ then _ else m₂ (-5)) = 0
        simp only [hne, ↓reduceIte, hm₂_5]
      · have hne : c ≠ (((1 + 2 * (n * n) + t : ℕ) : Int)) := by omega
        change (if c = _ then _ else m₂ c) = m₀ c
        simp only [hne, ↓reduceIte]
        exact (hm₂_pres c hc0).trans (hm₁_in c hc0 hclt)
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | heq
        · have hne : (((1 + 2 * (n * n) + (i.1 * n + j.1) : ℕ) : Int)) ≠
              (((1 + 2 * (n * n) + t : ℕ) : Int)) := by omega
          change (if (((1 + 2 * (n * n) + (i.1 * n + j.1) : ℕ) : Int)) = _ then _ else _) = _
          simp only [hne, ↓reduceIte]
          rw [hm₂_pres _ (by omega)]
          exact hm₁_out i j hlt
        · have hij_eq : i.1 * n + j.1 = i₀.1 * n + j₀.1 := heq.trans ht_eq.symm
          have hi_eq : i = i₀ := Fin.ext (by
            have hd1 : (i.1 * n + j.1) / n = i.1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_zero_iff.mpr (Or.inr j.2), add_zero]
            have hd2 : (i₀.1 * n + j₀.1) / n = i₀.1 := by
              rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_zero_iff.mpr (Or.inr j₀.2), add_zero]
            rw [← hd1, hij_eq, hd2])
          have hj_eq : j = j₀ := Fin.ext (by subst hi_eq; omega)
          subst hi_eq hj_eq
          rw [ht_eq]
          change (if (((1 + 2 * (n * n) + t : ℕ) : Int)) = (((1 + 2 * (n * n) + t : ℕ) : Int)) then
            m₂ (-1) + m₂ (-5) else _) = _
          simp only [↓reduceIte, hm₂_5, add_zero, hm₂_acc]
          congr 1
          have huniv : (Finset.univ.filter fun u : Fin n => u.1 < n) = Finset.univ := by
            refine Finset.ext fun u => ?_; simp
          rw [huniv]
  obtain ⟨m_f, hrun_all, _, _, _, hout_all⟩ := hall_run (n * n) le_rfl
  let body := [.one (-3), .const (-5) 0] ++ znlAllEntries n hn (n * n) le_rfl
  have hrun_body : runStraightLine body m₀ = some m_f := by
    dsimp only [body]
    rw [runStraightLine_append, hrun_init, Option.bind_some, hrun_all]
  have hlen_eq : body.length + 1 = 5 * n ^ 3 + 2 * n ^ 2 + 3 := by
    dsimp only [body]
    rw [List.length_append, hall_len]; simp; ring
  have hprog_eq : zeroNonlinearShiftMatMulProg n hn = body ++ [.accept] := rfl
  refine ⟨true, m_f, ?_, ⟨fun _ => trivial, fun _ => rfl⟩, fun i j => ?_⟩
  · rw [hprog_eq, ← hlen_eq]
    exact execStd_straightLine_accept body m₀ m_f hrun_body
  · have hij_lt : i.1 * n + j.1 < n * n := by
      calc i.1 * n + j.1 < i.1 * n + n := Nat.add_lt_add_left j.2 _
        _ = (i.1 + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n i.2
    have hlen_in : (IntMatMulProblem.input (A, B)).length = 2 * (n * n) := by
      dsimp [IntMatMulProblem]
      rw [List.length_append, length_rowByRow_eq, length_rowByRow_eq, two_mul]
    rw [hlen_in]
    change (m_f (((1 + 2 * (n * n) + (i.1 * n + j.1) : ℕ) : Int))).toInt = _
    rw [hout_all i j hij_lt]
    have hterm_b : ∀ k : Fin n, 0 ≤ A i k * B k j ∧ A i k * B k j ≤ 1 := fun k => by
      rcases hA i k with h1 | h1 <;> rcases hB k j with h2 | h2 <;> simp [h1, h2]
    have hsum_nn : 0 ≤ ∑ k : Fin n, A i k * B k j :=
      Finset.sum_nonneg fun k _ => (hterm_b k).1
    have hsum_le : ∑ k : Fin n, A i k * B k j ≤ (n : Int) := by
      calc ∑ k : Fin n, A i k * B k j ≤ ∑ _k : Fin n, (1 : Int) :=
            Finset.sum_le_sum fun k _ => (hterm_b k).2
        _ = (n : Int) := by simp
    let val : ℕ := (∑ k : Fin n, A i k * B k j).toNat
    have hval_eq : (val : Int) = ∑ k : Fin n, A i k * B k j := Int.toNat_of_nonneg hsum_nn
    have hval_le : val ≤ n := by omega
    rw [← hval_eq, show BitVec.ofInt W (val : Int) = BitVec.ofNat W val by simp,
      BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : val < 2 ^ W)]
    have h2val : 2 * val < 2 ^ W := by omega
    simp [h2val]

end TruthMines.BitLevelMatrixMultiplication
