import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TruthMines.KaplanskyZeroDivisorCharZero.SupportAndEnergyObstructions

/-!
# Zero-Divisor-Freeness and Unit-Norm Obstructions for the Hantzsche–Wendt / Promislow Group Ring

Establishes unconditional characteristic-zero zero-divisor-freeness (`NoZeroDivisors`) and integral
unit quaternion-norm obstructions for the group ring `R[P]` (`MonoidAlgebra R HantzscheWendtGroup`)
of the **Hantzsche–Wendt / Promislow flat 3-manifold group**
`P = ⟨x, y | x⁻¹ y² x = y⁻², y⁻¹ x² y = x⁻²⟩`:

1. **Group Structure, Torsion-Freeness, Non-Indicability, and Promislow's 14-Element Non-UP Set**:
   Realizes `P` via its faithful doubled crystallographic action on `ℤ³` (`1 → ℤ³ → P → C₂ × C₂ → 1`),
   proves `IsTorsionFreeGroup HantzscheWendtGroup`, proves vanishing of all homomorphisms `P → ℤ`
   (failing top-level indicability), and verifies Promislow's 14-element non-unique-product set
   `promislowSet` (`¬ HasUniqueProducts HantzscheWendtGroup`) in the pure Lean 4 kernel. Thus both
   classical characteristic-zero zero-divisor engines (unique products and indicability) fail on `P`,
   the group on which Gardam (2021, 2023) refuted Kaplansky's unit conjecture over `𝔽₂[P]` and `ℂ[P]`.
2. **Lipschitz Quaternion Quotient & Higman Integral Unit Norm Obstruction**:
   Constructs the `-1`-specialization homomorphism `hwQuatRingHom : ℤ[P] →+* LipschitzQuat` sending
   `t₁ = x², t₂ = y², t₃ = (xy)² ↦ -1` and `(1, x, y, xy) ↦ (1, i, j, k)`, proving that every
   integral unit `u ∈ ℤ[P]ˣ` satisfies `quatNorm (hwQuatRingHom u) = 1` (at least three of its four
   `(-1)`-signed coset sums vanish and the fourth is `±1`).
3. **Twisted-Quaternion Taylor-Lexicographic Embedding & Characteristic-Zero Domain Theorem**:
   Constructs the 3D formal Taylor expansion `hwTaylor` of `R[P]` around `(t₁, t₂, t₃) = (-1, -1, -1)`,
   proves faithfulness (`hwTaylor α = 0 ↔ α = 0`), extracts the lexicographically minimal nonzero
   Taylor multi-index `(μ₁, μ₂, μ₃) ∈ ℕ³`, and proves that the leading 4-component coset vector of
   `α * β` at `μ(α) + μ(β)` satisfies Euler's twisted four-square norm identity
   `r₀² + r₁² + r₂² + r₃² = (c₀² + c₁² + c₂² + c₃²)(d₀² + d₁² + d₂² + d₃²) > 0`, yielding
   `NoZeroDivisors (MonoidAlgebra R HantzscheWendtGroup)` for every strictly ordered commutative ring
   `R` (in particular `ℤ[P]`, `ℚ[P]`, and `ℝ[P]`).
-/

set_option autoImplicit false

namespace TruthMines.KaplanskyZeroDivisorCharZero

open scoped BigOperators

/-! ## 1. The Hantzsche–Wendt / Promislow Group via Faithful Crystallographic Action -/

/-- Klein four-group coset labels `P / ⟨x², y², (xy)²⟩ ≅ C₂ × C₂`. -/
inductive HWCoset : Type
  | e : HWCoset
  | x : HWCoset
  | y : HWCoset
  | z : HWCoset
  deriving DecidableEq, Repr

/-- Multiplication in `C₂ × C₂` on `HWCoset`. -/
def hwCosetMul : HWCoset → HWCoset → HWCoset
  | .e, c => c
  | c, .e => c
  | .x, .x => .e
  | .x, .y => .z
  | .x, .z => .y
  | .y, .x => .z
  | .y, .y => .e
  | .y, .z => .x
  | .z, .x => .y
  | .z, .y => .x
  | .z, .z => .e

/-- Doubled crystallographic translation offset of each coset representative on `ℤ³`. -/
def hwBase : HWCoset → ℤ × ℤ × ℤ
  | .e => (0, 0, 0)
  | .x => (1, 0, 1)
  | .y => (0, 1, 0)
  | .z => (1, -1, 1)

/-- Diagonal `±1` linear action of `HWCoset` on `ℤ³`. -/
def hwAct : HWCoset → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | .e, (v₁, v₂, v₃) => (v₁, v₂, v₃)
  | .x, (v₁, v₂, v₃) => (v₁, -v₂, -v₃)
  | .y, (v₁, v₂, v₃) => (-v₁, v₂, -v₃)
  | .z, (v₁, v₂, v₃) => (-v₁, -v₂, v₃)

/-- Non-split 2-cocycle shift `(hwBase c₁ + hwAct c₁ (hwBase c₂) - hwBase (c₁ · c₂)) / 2 ∈ ℤ³`. -/
def hwShift : HWCoset → HWCoset → ℤ × ℤ × ℤ
  | .e, _ => (0, 0, 0)
  | _, .e => (0, 0, 0)
  | .x, .x => (1, 0, 0)
  | .x, .y => (0, 0, 0)
  | .x, .z => (1, 0, 0)
  | .y, .x => (-1, 1, -1)
  | .y, .y => (0, 1, 0)
  | .y, .z => (-1, 0, -1)
  | .z, .x => (0, -1, 1)
  | .z, .y => (0, -1, 0)
  | .z, .z => (0, 0, 1)

/-- Elements of the **Hantzsche–Wendt / Promislow group** `P` in normal form
`t₁^{n₁} t₂^{n₂} t₃^{n₃} · c` (`t₁ = x²`, `t₂ = y²`, `t₃ = (xy)²`, `c ∈ {1, x, y, xy}`). -/
@[ext]
structure HantzscheWendtGroup where
  n₁ : ℤ
  n₂ : ℤ
  n₃ : ℤ
  c : HWCoset
  deriving DecidableEq, Repr

/-- Faithful doubled crystallographic affine action of `HantzscheWendtGroup` on `ℤ³`. -/
def hwAffineEval (g : HantzscheWendtGroup) (v : ℤ × ℤ × ℤ) : ℤ × ℤ × ℤ :=
  let b := hwBase g.c
  let a := hwAct g.c v
  (2 * g.n₁ + b.1 + a.1, 2 * g.n₂ + b.2.1 + a.2.1, 2 * g.n₃ + b.2.2 + a.2.2)

theorem hwAffineEval_injective : Function.Injective hwAffineEval := by
  intro g h heq
  have h0 := congrFun heq (0, 0, 0)
  have h1 := congrFun heq (1, 0, 0)
  have h2 := congrFun heq (0, 1, 0)
  rcases g with ⟨gn₁, gn₂, gn₃, gc⟩
  rcases h with ⟨hn₁, hn₂, hn₃, hc⟩
  cases gc <;> cases hc <;>
    simp only [hwAffineEval, hwBase, hwAct, Prod.mk.injEq] at h0 h1 h2 <;>
    first
    | omega
    | (ext <;> dsimp only <;> omega)

def hwMul (g h : HantzscheWendtGroup) : HantzscheWendtGroup :=
  let a := hwAct g.c (h.n₁, h.n₂, h.n₃)
  let s := hwShift g.c h.c
  ⟨g.n₁ + a.1 + s.1, g.n₂ + a.2.1 + s.2.1, g.n₃ + a.2.2 + s.2.2, hwCosetMul g.c h.c⟩

def hwInv (g : HantzscheWendtGroup) : HantzscheWendtGroup :=
  let s := hwShift g.c g.c
  let a := hwAct g.c (-g.n₁ - s.1, -g.n₂ - s.2.1, -g.n₃ - s.2.2)
  ⟨a.1, a.2.1, a.2.2, g.c⟩

instance : One HantzscheWendtGroup where
  one := ⟨0, 0, 0, .e⟩

instance : Mul HantzscheWendtGroup where
  mul := hwMul

instance : Inv HantzscheWendtGroup where
  inv := hwInv

theorem hwOne_def : (1 : HantzscheWendtGroup) = ⟨0, 0, 0, .e⟩ := rfl
theorem hwMul_eq (g h : HantzscheWendtGroup) : g * h = hwMul g h := rfl
theorem hwInv_eq (g : HantzscheWendtGroup) : g⁻¹ = hwInv g := rfl

theorem hwAffineEval_one (v : ℤ × ℤ × ℤ) :
    hwAffineEval (1 : HantzscheWendtGroup) v = v := by
  rcases v with ⟨v₁, v₂, v₃⟩
  simp [hwOne_def, hwAffineEval, hwBase, hwAct]

theorem hwAffineEval_mul (g h : HantzscheWendtGroup) (v : ℤ × ℤ × ℤ) :
    hwAffineEval (g * h) v = hwAffineEval g (hwAffineEval h v) := by
  rcases g with ⟨gn₁, gn₂, gn₃, gc⟩
  rcases h with ⟨hn₁, hn₂, hn₃, hc⟩
  rcases v with ⟨v₁, v₂, v₃⟩
  cases gc <;> cases hc <;>
    simp only [hwMul_eq, hwMul, hwAffineEval, hwBase, hwAct, hwShift, hwCosetMul,
      Prod.mk.injEq] <;>
    refine ⟨by omega, by omega, by omega⟩

theorem hwAffineEval_inv_mul (g : HantzscheWendtGroup) (v : ℤ × ℤ × ℤ) :
    hwAffineEval (g⁻¹ * g) v = v := by
  rcases g with ⟨gn₁, gn₂, gn₃, gc⟩
  rcases v with ⟨v₁, v₂, v₃⟩
  cases gc <;>
    simp only [hwInv_eq, hwMul_eq, hwInv, hwMul, hwAffineEval, hwBase, hwAct, hwShift,
      hwCosetMul, Prod.mk.injEq] <;>
    refine ⟨by omega, by omega, by omega⟩

instance : Group HantzscheWendtGroup where
  mul_assoc a b d := hwAffineEval_injective (by
    funext v
    rw [hwAffineEval_mul, hwAffineEval_mul, hwAffineEval_mul, hwAffineEval_mul])
  one_mul a := hwAffineEval_injective (by
    funext v
    rw [hwAffineEval_mul, hwAffineEval_one])
  mul_one a := hwAffineEval_injective (by
    funext v
    rw [hwAffineEval_mul, hwAffineEval_one])
  inv_mul_cancel a := hwAffineEval_injective (by
    funext v
    rw [hwAffineEval_inv_mul, hwAffineEval_one])

/-- Standard generator `x ∈ P`. -/
def hwX : HantzscheWendtGroup := ⟨0, 0, 0, .x⟩

/-- Standard generator `y ∈ P`. -/
def hwY : HantzscheWendtGroup := ⟨0, 0, 0, .y⟩

/-- Product generator `z = x * y ∈ P`. -/
def hwZ : HantzscheWendtGroup := ⟨0, 0, 0, .z⟩

/-- Pure normal-subgroup translation `t₁^{n₁} t₂^{n₂} t₃^{n₃} ∈ N ≅ ℤ³`. -/
def hwTrans (n₁ n₂ n₃ : ℤ) : HantzscheWendtGroup := ⟨n₁, n₂, n₃, .e⟩

/-- Canonical coset representative in `{1, x, y, z}`. -/
def hwCosetRep : HWCoset → HantzscheWendtGroup
  | .e => 1
  | .x => hwX
  | .y => hwY
  | .z => hwZ

theorem hwX_mul_hwY : hwX * hwY = hwZ := by decide

theorem hwX_mul_hwY_ne_hwY_mul_hwX : hwX * hwY ≠ hwY * hwX := by decide

/-- First defining Hantzsche–Wendt / Promislow relation: `x⁻¹ * y² * x = (y²)⁻¹`. -/
theorem hwX_conj_hwY_sq : hwX⁻¹ * (hwY ^ 2) * hwX = (hwY ^ 2)⁻¹ := by decide

/-- Second defining Hantzsche–Wendt / Promislow relation: `y⁻¹ * x² * y = (x²)⁻¹`. -/
theorem hwY_conj_hwX_sq : hwY⁻¹ * (hwX ^ 2) * hwY = (hwX ^ 2)⁻¹ := by decide

theorem hwTrans_add (a₁ a₂ a₃ b₁ b₂ b₃ : ℤ) :
    hwTrans (a₁ + b₁) (a₂ + b₂) (a₃ + b₃) = hwTrans a₁ a₂ a₃ * hwTrans b₁ b₂ b₃ := by
  simp [hwMul_eq, hwTrans, hwMul, hwAct, hwShift, hwCosetMul]

theorem hwTrans_pow (n₁ n₂ n₃ : ℤ) (k : ℕ) :
    (hwTrans n₁ n₂ n₃) ^ k = hwTrans ((k : ℤ) * n₁) ((k : ℤ) * n₂) ((k : ℤ) * n₃) := by
  induction k with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ k ih =>
    rw [pow_succ, ih]
    have h1 : ((k + 1 : ℕ) : ℤ) * n₁ = (k : ℤ) * n₁ + n₁ := by push_cast; ring
    have h2 : ((k + 1 : ℕ) : ℤ) * n₂ = (k : ℤ) * n₂ + n₂ := by push_cast; ring
    have h3 : ((k + 1 : ℕ) : ℤ) * n₃ = (k : ℤ) * n₃ + n₃ := by push_cast; ring
    rw [h1, h2, h3, hwTrans_add]

theorem hwTrans_eq_one_of_pow_eq_one {n₁ n₂ n₃ : ℤ} {k : ℕ} (hk : 0 < k)
    (hpow : (hwTrans n₁ n₂ n₃) ^ k = 1) :
    hwTrans n₁ n₂ n₃ = 1 := by
  rw [hwTrans_pow] at hpow
  have hk0 : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hk)
  have h1 : (k : ℤ) * n₁ = 0 := congrArg HantzscheWendtGroup.n₁ hpow
  have h2 : (k : ℤ) * n₂ = 0 := congrArg HantzscheWendtGroup.n₂ hpow
  have h3 : (k : ℤ) * n₃ = 0 := congrArg HantzscheWendtGroup.n₃ hpow
  have hn₁ : n₁ = 0 := (mul_eq_zero.mp h1).resolve_left hk0
  have hn₂ : n₂ = 0 := (mul_eq_zero.mp h2).resolve_left hk0
  have hn₃ : n₃ = 0 := (mul_eq_zero.mp h3).resolve_left hk0
  subst hn₁; subst hn₂; subst hn₃
  rfl

/-- **Torsion-Freeness of the Hantzsche–Wendt / Promislow Group**:
`P` is torsion-free (`∀ g n, 0 < n → g^n = 1 → g = 1`). Every element in a non-identity coset
squares to a pure translation with an odd coordinate (`2 m + 1 ≠ 0`), forbidding finite order. -/
theorem hantzscheWendtGroup_isTorsionFree : IsTorsionFreeGroup HantzscheWendtGroup := by
  intro g k hk hgk
  rcases g with ⟨n₁, n₂, n₃, c⟩
  cases c with
  | e =>
    exact hwTrans_eq_one_of_pow_eq_one hk hgk
  | x =>
    have hsq : (⟨n₁, n₂, n₃, .x⟩ : HantzscheWendtGroup) ^ 2 = hwTrans (2 * n₁ + 1) 0 0 := by
      rw [sq]
      simp only [hwMul_eq, hwMul, hwAct, hwShift, hwCosetMul, hwTrans]
      ext <;> dsimp only <;> omega
    have hsq_pow : (hwTrans (2 * n₁ + 1) 0 0) ^ k = 1 := by
      rw [← hsq, ← pow_mul, mul_comm 2 k, pow_mul, hgk, one_pow]
    have htr1 := hwTrans_eq_one_of_pow_eq_one hk hsq_pow
    have hodd : 2 * n₁ + 1 = 0 := congrArg HantzscheWendtGroup.n₁ htr1
    omega
  | y =>
    have hsq : (⟨n₁, n₂, n₃, .y⟩ : HantzscheWendtGroup) ^ 2 = hwTrans 0 (2 * n₂ + 1) 0 := by
      rw [sq]
      simp only [hwMul_eq, hwMul, hwAct, hwShift, hwCosetMul, hwTrans]
      ext <;> dsimp only <;> omega
    have hsq_pow : (hwTrans 0 (2 * n₂ + 1) 0) ^ k = 1 := by
      rw [← hsq, ← pow_mul, mul_comm 2 k, pow_mul, hgk, one_pow]
    have htr1 := hwTrans_eq_one_of_pow_eq_one hk hsq_pow
    have hodd : 2 * n₂ + 1 = 0 := congrArg HantzscheWendtGroup.n₂ htr1
    omega
  | z =>
    have hsq : (⟨n₁, n₂, n₃, .z⟩ : HantzscheWendtGroup) ^ 2 = hwTrans 0 0 (2 * n₃ + 1) := by
      rw [sq]
      simp only [hwMul_eq, hwMul, hwAct, hwShift, hwCosetMul, hwTrans]
      ext <;> dsimp only <;> omega
    have hsq_pow : (hwTrans 0 0 (2 * n₃ + 1)) ^ k = 1 := by
      rw [← hsq, ← pow_mul, mul_comm 2 k, pow_mul, hgk, one_pow]
    have htr1 := hwTrans_eq_one_of_pow_eq_one hk hsq_pow
    have hodd : 2 * n₃ + 1 = 0 := congrArg HantzscheWendtGroup.n₃ htr1
    omega

theorem hwTrans_zpow_one_zero_zero (n : ℤ) :
    (hwX ^ 2) ^ n = hwTrans n 0 0 := by
  have hx2 : hwX ^ 2 = hwTrans 1 0 0 := by decide
  rw [hx2]
  cases n with
  | ofNat k =>
    change hwTrans 1 0 0 ^ (k : ℤ) = hwTrans (k : ℤ) 0 0
    rw [zpow_natCast, hwTrans_pow]
    simp
  | negSucc k =>
    rw [zpow_negSucc, hwTrans_pow]
    simp only [hwInv_eq, hwInv, hwShift, hwAct, hwTrans, mul_one, mul_zero, sub_zero]
    rfl

theorem hwTrans_zpow_zero_one_zero (n : ℤ) :
    (hwY ^ 2) ^ n = hwTrans 0 n 0 := by
  have hy2 : hwY ^ 2 = hwTrans 0 1 0 := by decide
  rw [hy2]
  cases n with
  | ofNat k =>
    change hwTrans 0 1 0 ^ (k : ℤ) = hwTrans 0 (k : ℤ) 0
    rw [zpow_natCast, hwTrans_pow]
    simp
  | negSucc k =>
    rw [zpow_negSucc, hwTrans_pow]
    simp only [hwInv_eq, hwInv, hwShift, hwAct, hwTrans, mul_one, mul_zero, sub_zero]
    rfl

theorem hwTrans_zpow_zero_zero_one (n : ℤ) :
    (hwZ ^ 2) ^ n = hwTrans 0 0 n := by
  have hz2 : hwZ ^ 2 = hwTrans 0 0 1 := by decide
  rw [hz2]
  cases n with
  | ofNat k =>
    change hwTrans 0 0 1 ^ (k : ℤ) = hwTrans 0 0 (k : ℤ)
    rw [zpow_natCast, hwTrans_pow]
    simp
  | negSucc k =>
    rw [zpow_negSucc, hwTrans_pow]
    simp only [hwInv_eq, hwInv, hwShift, hwAct, hwTrans, mul_one, mul_zero, sub_zero]
    rfl

theorem hwElem_decomp (g : HantzscheWendtGroup) :
    g = (hwX ^ 2) ^ g.n₁ * (hwY ^ 2) ^ g.n₂ * (hwZ ^ 2) ^ g.n₃ * hwCosetRep g.c := by
  rw [hwTrans_zpow_one_zero_zero, hwTrans_zpow_zero_one_zero, hwTrans_zpow_zero_zero_one]
  rcases g with ⟨n₁, n₂, n₃, c⟩
  cases c <;>
    simp only [hwCosetRep, hwOne_def, hwTrans, hwX, hwY, hwZ, hwMul_eq, hwMul,
      hwAct, hwShift, hwCosetMul] <;>
    (ext <;> dsimp only <;> omega)

/-- **Non-Indicability of the Hantzsche–Wendt Group**:
`P` has finite abelianization `P / [P, P] ≅ C₄ × C₄` (`b₁(P) = 0`), so every group homomorphism
`φ : P →* Multiplicative ℤ` is trivial. Hence `P` is not indicable (nor locally indicable). -/
theorem hantzscheWendtGroup_trivial_hom_to_int
    (φ : HantzscheWendtGroup →* Multiplicative ℤ) (g : HantzscheWendtGroup) :
    φ g = 1 := by
  have hy4 : Multiplicative.toAdd (φ hwY) = 0 := by
    have hrel : hwX⁻¹ * (hwY * hwY) * hwX = (hwY * hwY)⁻¹ := by
      simpa [sq] using hwX_conj_hwY_sq
    have hconj := congrArg (fun u => Multiplicative.toAdd (φ u)) hrel
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv] at hconj
    omega
  have hx4 : Multiplicative.toAdd (φ hwX) = 0 := by
    have hrel : hwY⁻¹ * (hwX * hwX) * hwY = (hwX * hwX)⁻¹ := by
      simpa [sq] using hwY_conj_hwX_sq
    have hconj := congrArg (fun u => Multiplicative.toAdd (φ u)) hrel
    simp only [map_mul, map_inv, toAdd_mul, toAdd_inv] at hconj
    omega
  have hφX : φ hwX = 1 := Multiplicative.toAdd.injective hx4
  have hφY : φ hwY = 1 := Multiplicative.toAdd.injective hy4
  have hφZ : φ hwZ = 1 := by
    rw [← hwX_mul_hwY, map_mul, hφX, hφY, one_mul]
  have hφRep : ∀ c : HWCoset, φ (hwCosetRep c) = 1 := by
    intro c
    cases c <;> simp [hwCosetRep, hφX, hφY, hφZ]
  rw [hwElem_decomp g]
  simp [hφX, hφY, hφZ, hφRep]

/-- Indexed enumeration of Promislow's 14-element non-unique-product set in `B(3) ⊂ P`
(Promislow, *Bull. London Math. Soc.* **20** (1988), 302–304). -/
def promislowElem : Fin 14 → HantzscheWendtGroup
  | 0 => ⟨-1, 0, 0, .e⟩
  | 1 => ⟨1, 0, 0, .e⟩
  | 2 => ⟨-1, -1, 0, .y⟩
  | 3 => ⟨0, -1, 0, .y⟩
  | 4 => ⟨0, -1, 1, .y⟩
  | 5 => ⟨0, 0, 0, .y⟩
  | 6 => ⟨0, 0, 1, .y⟩
  | 7 => ⟨1, 0, 0, .y⟩
  | 8 => ⟨-1, 0, -1, .z⟩
  | 9 => ⟨-1, 0, 0, .z⟩
  | 10 => ⟨-1, 1, 0, .z⟩
  | 11 => ⟨0, 0, -1, .z⟩
  | 12 => ⟨0, 0, 0, .z⟩
  | 13 => ⟨0, 1, -1, .z⟩

/-- Explicit duplicate-factorization table `(i', j') ≠ (i, j)` for every pair `(i, j) ∈ (Fin 14)²`. -/
def promislowDupArr : Array (Array (Fin 14 × Fin 14)) :=
  #[ #[(2, 7), (1, 0), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1), (12, 1), (13, 1)],
     #[(0, 1), (7, 2), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (8, 0), (9, 0), (10, 0), (11, 0), (12, 0), (13, 0)],
     #[(1, 2), (0, 2), (3, 3), (9, 13), (8, 13), (3, 7), (8, 11), (0, 0), (3, 11), (3, 12), (5, 12), (9, 7), (8, 7), (10, 7)],
     #[(1, 3), (0, 3), (11, 10), (2, 2), (11, 13), (0, 1), (5, 4), (2, 5), (4, 9), (11, 5), (5, 9), (2, 8), (2, 9), (5, 11)],
     #[(1, 4), (0, 4), (12, 10), (9, 10), (2, 2), (6, 3), (0, 1), (9, 12), (12, 6), (3, 8), (5, 8), (9, 6), (2, 8), (6, 11)],
     #[(1, 5), (0, 5), (7, 3), (0, 1), (3, 6), (6, 6), (13, 11), (10, 11), (4, 10), (3, 10), (13, 3), (3, 13), (2, 10), (10, 3)],
     #[(1, 6), (0, 6), (12, 9), (4, 5), (0, 1), (10, 9), (5, 5), (10, 12), (12, 4), (4, 10), (7, 13), (4, 13), (3, 13), (10, 4)],
     #[(1, 7), (0, 7), (1, 1), (5, 2), (11, 8), (13, 9), (13, 8), (5, 5), (12, 2), (11, 2), (13, 2), (4, 10), (3, 10), (6, 10)],
     #[(1, 8), (0, 8), (3, 10), (2, 10), (3, 13), (2, 9), (2, 8), (2, 12), (3, 6), (0, 1), (2, 2), (2, 6), (2, 5), (2, 4)],
     #[(1, 9), (0, 9), (4, 10), (3, 13), (4, 13), (2, 8), (4, 11), (2, 11), (0, 1), (4, 5), (4, 3), (2, 5), (4, 7), (2, 3)],
     #[(1, 10), (0, 10), (6, 10), (5, 13), (6, 13), (3, 13), (4, 13), (2, 13), (5, 5), (6, 5), (4, 5), (5, 7), (6, 7), (2, 5)],
     #[(1, 11), (0, 11), (7, 9), (3, 10), (4, 10), (3, 9), (3, 8), (2, 9), (7, 4), (5, 2), (3, 2), (3, 6), (0, 1), (3, 4)],
     #[(1, 12), (0, 12), (7, 8), (4, 10), (6, 8), (3, 8), (4, 8), (2, 8), (5, 2), (6, 2), (4, 2), (0, 1), (4, 5), (2, 2)],
     #[(1, 13), (0, 13), (7, 10), (5, 10), (6, 10), (3, 10), (4, 10), (2, 10), (7, 6), (7, 5), (5, 2), (5, 6), (5, 5), (3, 6)] ]

def promislowDupWitness (i j : Fin 14) : Fin 14 × Fin 14 :=
  (promislowDupArr.getD i.val #[]).getD j.val (0, 0)

theorem promislowElem_injective : Function.Injective promislowElem := by
  decide

theorem promislowDupWitness_valid :
    ∀ (i j : Fin 14),
      let w := promislowDupWitness i j
      (w.1 ≠ i ∨ w.2 ≠ j) ∧
        promislowElem w.1 * promislowElem w.2 = promislowElem i * promislowElem j := by
  decide

/-- Promislow's 14-element finite subset `S ⊂ P`. -/
def promislowSet : Finset HantzscheWendtGroup :=
  (Finset.univ : Finset (Fin 14)).image promislowElem

theorem promislowSet_card : promislowSet.card = 14 := by
  rw [promislowSet, Finset.card_image_of_injective _ promislowElem_injective, Finset.card_fin]

theorem promislowSet_nonempty : promislowSet.Nonempty :=
  ⟨promislowElem 0, Finset.mem_image_of_mem promislowElem (Finset.mem_univ 0)⟩

/-- **Failure of the Unique-Product Property on the Hantzsche–Wendt Group**:
`P` is torsion-free (`hantzscheWendtGroup_isTorsionFree`) yet fails `HasUniqueProducts`
(witnessed by `A = B = promislowSet` of optimal size `14`). -/
theorem hantzscheWendtGroup_not_hasUniqueProducts :
    ¬ HasUniqueProducts HantzscheWendtGroup := by
  intro hUP
  obtain ⟨a, ha, b, hb, huniq⟩ := hUP promislowSet promislowSet
    promislowSet_nonempty promislowSet_nonempty
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
  have hw := promislowDupWitness_valid i j
  set w := promislowDupWitness i j
  have hw1 : promislowElem w.1 ∈ promislowSet :=
    Finset.mem_image_of_mem promislowElem (Finset.mem_univ w.1)
  have hw2 : promislowElem w.2 ∈ promislowSet :=
    Finset.mem_image_of_mem promislowElem (Finset.mem_univ w.2)
  have heq := huniq (promislowElem w.1) hw1 (promislowElem w.2) hw2 hw.2
  rcases hw.1 with hni | hnj
  · exact hni (promislowElem_injective heq.1)
  · exact hnj (promislowElem_injective heq.2)

/-! ## 2. Lipschitz Quaternion Quotient and Higman Integral Unit Norm Obstruction -/

/-- Integer parity sign `(-1)^n ∈ {1, -1}` for `n ∈ ℤ`. -/
def hwParitySign (n : ℤ) : ℤ :=
  if n % 2 = 0 then 1 else -1

theorem hwParitySign_zero : hwParitySign 0 = 1 := rfl
theorem hwParitySign_one : hwParitySign 1 = -1 := rfl

theorem hwParitySign_add (a b : ℤ) :
    hwParitySign (a + b) = hwParitySign a * hwParitySign b := by
  unfold hwParitySign
  split_ifs <;> omega

theorem hwParitySign_neg (a : ℤ) :
    hwParitySign (-a) = hwParitySign a := by
  unfold hwParitySign
  split_ifs <;> omega

theorem hwParitySign_sq (a : ℤ) :
    hwParitySign a ^ 2 = 1 := by
  unfold hwParitySign
  split_ifs <;> norm_num

/-- The noncommutative ring `ℤ[1, i, j, k]` of **Lipschitz integral quaternions**. -/
@[ext]
structure LipschitzQuat where
  q0 : ℤ
  q1 : ℤ
  q2 : ℤ
  q3 : ℤ
  deriving DecidableEq, Repr

instance : Zero LipschitzQuat := ⟨⟨0, 0, 0, 0⟩⟩
instance : One LipschitzQuat := ⟨⟨1, 0, 0, 0⟩⟩
instance : Add LipschitzQuat := ⟨fun p q => ⟨p.q0 + q.q0, p.q1 + q.q1, p.q2 + q.q2, p.q3 + q.q3⟩⟩
instance : Neg LipschitzQuat := ⟨fun p => ⟨-p.q0, -p.q1, -p.q2, -p.q3⟩⟩
instance : Sub LipschitzQuat := ⟨fun p q => ⟨p.q0 - q.q0, p.q1 - q.q1, p.q2 - q.q2, p.q3 - q.q3⟩⟩
instance : Mul LipschitzQuat := ⟨fun p q =>
  ⟨p.q0 * q.q0 - p.q1 * q.q1 - p.q2 * q.q2 - p.q3 * q.q3,
   p.q0 * q.q1 + p.q1 * q.q0 + p.q2 * q.q3 - p.q3 * q.q2,
   p.q0 * q.q2 - p.q1 * q.q3 + p.q2 * q.q0 + p.q3 * q.q1,
   p.q0 * q.q3 + p.q1 * q.q2 - p.q2 * q.q1 + p.q3 * q.q0⟩⟩

@[simp] theorem LipschitzQuat.zero_q0 : (0 : LipschitzQuat).q0 = 0 := rfl
@[simp] theorem LipschitzQuat.zero_q1 : (0 : LipschitzQuat).q1 = 0 := rfl
@[simp] theorem LipschitzQuat.zero_q2 : (0 : LipschitzQuat).q2 = 0 := rfl
@[simp] theorem LipschitzQuat.zero_q3 : (0 : LipschitzQuat).q3 = 0 := rfl
@[simp] theorem LipschitzQuat.one_q0 : (1 : LipschitzQuat).q0 = 1 := rfl
@[simp] theorem LipschitzQuat.one_q1 : (1 : LipschitzQuat).q1 = 0 := rfl
@[simp] theorem LipschitzQuat.one_q2 : (1 : LipschitzQuat).q2 = 0 := rfl
@[simp] theorem LipschitzQuat.one_q3 : (1 : LipschitzQuat).q3 = 0 := rfl
@[simp] theorem LipschitzQuat.add_q0 (p q : LipschitzQuat) : (p + q).q0 = p.q0 + q.q0 := rfl
@[simp] theorem LipschitzQuat.add_q1 (p q : LipschitzQuat) : (p + q).q1 = p.q1 + q.q1 := rfl
@[simp] theorem LipschitzQuat.add_q2 (p q : LipschitzQuat) : (p + q).q2 = p.q2 + q.q2 := rfl
@[simp] theorem LipschitzQuat.add_q3 (p q : LipschitzQuat) : (p + q).q3 = p.q3 + q.q3 := rfl
@[simp] theorem LipschitzQuat.neg_q0 (p : LipschitzQuat) : (-p).q0 = -p.q0 := rfl
@[simp] theorem LipschitzQuat.neg_q1 (p : LipschitzQuat) : (-p).q1 = -p.q1 := rfl
@[simp] theorem LipschitzQuat.neg_q2 (p : LipschitzQuat) : (-p).q2 = -p.q2 := rfl
@[simp] theorem LipschitzQuat.neg_q3 (p : LipschitzQuat) : (-p).q3 = -p.q3 := rfl
@[simp] theorem LipschitzQuat.sub_q0 (p q : LipschitzQuat) : (p - q).q0 = p.q0 - q.q0 := rfl
@[simp] theorem LipschitzQuat.sub_q1 (p q : LipschitzQuat) : (p - q).q1 = p.q1 - q.q1 := rfl
@[simp] theorem LipschitzQuat.sub_q2 (p q : LipschitzQuat) : (p - q).q2 = p.q2 - q.q2 := rfl
@[simp] theorem LipschitzQuat.sub_q3 (p q : LipschitzQuat) : (p - q).q3 = p.q3 - q.q3 := rfl
@[simp] theorem LipschitzQuat.mul_q0 (p q : LipschitzQuat) :
    (p * q).q0 = p.q0 * q.q0 - p.q1 * q.q1 - p.q2 * q.q2 - p.q3 * q.q3 := rfl
@[simp] theorem LipschitzQuat.mul_q1 (p q : LipschitzQuat) :
    (p * q).q1 = p.q0 * q.q1 + p.q1 * q.q0 + p.q2 * q.q3 - p.q3 * q.q2 := rfl
@[simp] theorem LipschitzQuat.mul_q2 (p q : LipschitzQuat) :
    (p * q).q2 = p.q0 * q.q2 - p.q1 * q.q3 + p.q2 * q.q0 + p.q3 * q.q1 := rfl
@[simp] theorem LipschitzQuat.mul_q3 (p q : LipschitzQuat) :
    (p * q).q3 = p.q0 * q.q3 + p.q1 * q.q2 - p.q2 * q.q1 + p.q3 * q.q0 := rfl

/-- Scalar multiplication `c • q` on `LipschitzQuat` by `c ∈ ℤ`. -/
def lipschitzSmul (c : ℤ) (q : LipschitzQuat) : LipschitzQuat :=
  ⟨c * q.q0, c * q.q1, c * q.q2, c * q.q3⟩

instance : Ring LipschitzQuat where
  add_assoc a b c := by ext <;> simp <;> ring
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp <;> ring
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp

/-- Reduced quaternion norm `N(q) = q₀² + q₁² + q₂² + q₃² ∈ ℤ` on `LipschitzQuat`. -/
def quatNorm (q : LipschitzQuat) : ℤ :=
  q.q0 ^ 2 + q.q1 ^ 2 + q.q2 ^ 2 + q.q3 ^ 2

theorem quatNorm_nonneg (q : LipschitzQuat) : 0 ≤ quatNorm q := by
  unfold quatNorm
  positivity

/-- Euler's four-square multiplicativity `N(p * q) = N(p) * N(q)` on `LipschitzQuat`. -/
theorem quatNorm_mul (p q : LipschitzQuat) :
    quatNorm (p * q) = quatNorm p * quatNorm q := by
  unfold quatNorm
  simp only [LipschitzQuat.mul_q0, LipschitzQuat.mul_q1, LipschitzQuat.mul_q2, LipschitzQuat.mul_q3]
  ring

@[simp]
theorem quatNorm_one : quatNorm 1 = 1 := rfl

/-- Standard quaternion basis `(1, i, j, k)` indexed by `HWCoset`. -/
def hwQuatBasis : HWCoset → LipschitzQuat
  | .e => ⟨1, 0, 0, 0⟩
  | .x => ⟨0, 1, 0, 0⟩
  | .y => ⟨0, 0, 1, 0⟩
  | .z => ⟨0, 0, 0, 1⟩

/-- Monoid homomorphism `P →* LipschitzQuat` sending `t₁, t₂, t₃ ↦ -1` and `(e, x, y, z) ↦ (1, i, j, k)`. -/
def hwQuatMonoidHom : HantzscheWendtGroup →* LipschitzQuat where
  toFun g := lipschitzSmul (hwParitySign (g.n₁ + g.n₂ + g.n₃)) (hwQuatBasis g.c)
  map_one' := rfl
  map_mul' g h := by
    rcases g with ⟨gn₁, gn₂, gn₃, gc⟩
    rcases h with ⟨hn₁, hn₂, hn₃, hc⟩
    have hact_par : ∀ c : HWCoset,
        hwParitySign ((hwAct c (hn₁, hn₂, hn₃)).1 + (hwAct c (hn₁, hn₂, hn₃)).2.1 +
          (hwAct c (hn₁, hn₂, hn₃)).2.2) = hwParitySign (hn₁ + hn₂ + hn₃) := by
      intro c
      cases c <;>
        first
        | rfl
        | (dsimp only [hwAct]; unfold hwParitySign; split_ifs <;> omega)
    have hps0 : hwParitySign (0 + 0 + 0) = 1 := rfl
    have hps100 : hwParitySign (1 + 0 + 0) = -1 := rfl
    have hps010 : hwParitySign (0 + 1 + 0) = -1 := rfl
    have hps001 : hwParitySign (0 + 0 + 1) = -1 := rfl
    have hpsm11m1 : hwParitySign (-1 + 1 + -1) = -1 := rfl
    have hpsm10m1 : hwParitySign (-1 + 0 + -1) = 1 := rfl
    have hps0m11 : hwParitySign (0 + -1 + 1) = 1 := rfl
    have hps0m10 : hwParitySign (0 + -1 + 0) = -1 := rfl
    have hsplit : ∀ (c₁ c₂ : HWCoset),
        hwParitySign
          ((gn₁ + (hwAct c₁ (hn₁, hn₂, hn₃)).1 + (hwShift c₁ c₂).1) +
           (gn₂ + (hwAct c₁ (hn₁, hn₂, hn₃)).2.1 + (hwShift c₁ c₂).2.1) +
           (gn₃ + (hwAct c₁ (hn₁, hn₂, hn₃)).2.2 + (hwShift c₁ c₂).2.2)) =
        hwParitySign (gn₁ + gn₂ + gn₃) * hwParitySign (hn₁ + hn₂ + hn₃) *
          hwParitySign ((hwShift c₁ c₂).1 + (hwShift c₁ c₂).2.1 + (hwShift c₁ c₂).2.2) := by
      intro c₁ c₂
      have hrearr :
          (gn₁ + (hwAct c₁ (hn₁, hn₂, hn₃)).1 + (hwShift c₁ c₂).1) +
          (gn₂ + (hwAct c₁ (hn₁, hn₂, hn₃)).2.1 + (hwShift c₁ c₂).2.1) +
          (gn₃ + (hwAct c₁ (hn₁, hn₂, hn₃)).2.2 + (hwShift c₁ c₂).2.2) =
          (gn₁ + gn₂ + gn₃) +
          ((hwAct c₁ (hn₁, hn₂, hn₃)).1 + (hwAct c₁ (hn₁, hn₂, hn₃)).2.1 +
            (hwAct c₁ (hn₁, hn₂, hn₃)).2.2) +
          ((hwShift c₁ c₂).1 + (hwShift c₁ c₂).2.1 + (hwShift c₁ c₂).2.2) := by ring
      rw [hrearr, hwParitySign_add, hwParitySign_add, hact_par]
    cases gc <;> cases hc <;>
    · simp only [hwMul_eq, hwMul]
      rw [hsplit]
      ext <;>
        simp only [lipschitzSmul, hwQuatBasis, hwCosetMul, hwShift,
          hps0, hps100, hps010, hps001, hpsm11m1, hpsm10m1, hps0m11, hps0m10,
          LipschitzQuat.mul_q0, LipschitzQuat.mul_q1, LipschitzQuat.mul_q2, LipschitzQuat.mul_q3] <;>
        ring

theorem lipschitzQuat_intCast_eq (r : ℤ) :
    (Int.castRingHom LipschitzQuat r) = ⟨r, 0, 0, 0⟩ := by
  induction r using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    rw [map_add, map_one, ih]
    ext <;> simp
  | pred k ih =>
    rw [map_sub, map_one, ih]
    ext <;> simp

theorem lipschitzQuat_commute_intCast (r : ℤ) (q : LipschitzQuat) :
    Commute (Int.castRingHom LipschitzQuat r) q := by
  rw [Commute, SemiconjBy, lipschitzQuat_intCast_eq]
  ext <;> simp <;> ring

/-- Ring homomorphism `π_{Q₈} : ℤ[P] →+* LipschitzQuat` evaluating `(t₁, t₂, t₃) = (-1, -1, -1)`. -/
noncomputable def hwQuatRingHom :
    MonoidAlgebra ℤ HantzscheWendtGroup →+* LipschitzQuat :=
  MonoidAlgebra.liftNCRingHom (Int.castRingHom LipschitzQuat) hwQuatMonoidHom fun r g =>
    lipschitzQuat_commute_intCast r (hwQuatMonoidHom g)

/-- **Higman Integral Unit Quaternion-Norm Obstruction on `ℤ[P]`**:
Every unit `u ∈ (ℤ[P])ˣ` maps under `hwQuatRingHom` to one of the `8` Lipschitz units `±1, ±i, ±j, ±k`
of reduced norm `quatNorm (hwQuatRingHom u) = 1`; in particular, at least three of its four
`(-1)`-signed coset sums vanish (`q_r² ∈ {0, 1}`). -/
theorem higman_unit_lipschitz_norm_eq_one (u : (MonoidAlgebra ℤ HantzscheWendtGroup)ˣ) :
    quatNorm (hwQuatRingHom (u : MonoidAlgebra ℤ HantzscheWendtGroup)) = 1 := by
  set a : ℤ := quatNorm (hwQuatRingHom (u : MonoidAlgebra ℤ HantzscheWendtGroup))
  set b : ℤ := quatNorm (hwQuatRingHom ((u⁻¹ : (MonoidAlgebra ℤ HantzscheWendtGroup)ˣ) :
    MonoidAlgebra ℤ HantzscheWendtGroup))
  have hmul :
      hwQuatRingHom (u : MonoidAlgebra ℤ HantzscheWendtGroup) *
        hwQuatRingHom ((u⁻¹ : (MonoidAlgebra ℤ HantzscheWendtGroup)ˣ) :
          MonoidAlgebra ℤ HantzscheWendtGroup) = 1 := by
    rw [← map_mul, Units.mul_inv, map_one]
  have hnorm : a * b = 1 := by
    dsimp only [a, b]
    rw [← quatNorm_mul, hmul, quatNorm_one]
  have ha0 : 0 ≤ a := quatNorm_nonneg _
  have hb0 : 0 ≤ b := quatNorm_nonneg _
  rcases (by omega : a = 0 ∨ a = 1 ∨ 2 ≤ a) with ha_zero | h1 | ha2
  · rw [ha_zero, zero_mul] at hnorm
    norm_num at hnorm
  · exact h1
  · rcases (by omega : b = 0 ∨ 1 ≤ b) with hb_zero | hb1
    · rw [hb_zero, mul_zero] at hnorm
      norm_num at hnorm
    · nlinarith

/-! ## 3. Formal Taylor Kernel at `t = -1` and Coordinate Convolution Laws -/

/-- Identity series `1` in `ℤ⟦u⟧` (`1` at degree `0`, `0` at degrees `k ≥ 1`). -/
def psOne : ℕ → ℤ :=
  fun k => if k = 0 then 1 else 0

/-- Cauchy power-series product `(F * G)_k = ∑_{i=0}^k F_i G_{k - i}` on `ℕ → ℤ`. -/
def psMul (F G : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (k + 1), F i * G (k - i)

/-- Forward shift operator `F ↦ (-1 + u) · F` on `ℕ → ℤ`. -/
def psFwd (F : ℕ → ℤ) : ℕ → ℤ
  | 0 => -F 0
  | k + 1 => -F (k + 1) + F k

/-- Inverse shift operator `F ↦ (-1 + u)⁻¹ · F = -(1 + u + u² + ⋯) · F` on `ℕ → ℤ`. -/
def psBwd (F : ℕ → ℤ) (k : ℕ) : ℤ :=
  -∑ j ∈ Finset.range (k + 1), F j

theorem psFwd_psBwd (F : ℕ → ℤ) : psFwd (psBwd F) = F := by
  funext k
  cases k with
  | zero =>
    simp [psFwd, psBwd]
  | succ k =>
    simp only [psFwd, psBwd, Finset.sum_range_succ]
    ring

theorem psBwd_psFwd (F : ℕ → ℤ) : psBwd (psFwd F) = F := by
  have hpoint : ∀ k : ℕ, psBwd (psFwd F) k = F k := by
    intro k
    induction k with
    | zero =>
      simp [psBwd, psFwd]
    | succ k ih =>
      have hstep : psBwd (psFwd F) (k + 1) = psBwd (psFwd F) k - psFwd F (k + 1) := by
        simp only [psBwd, Finset.sum_range_succ]
        ring
      rw [hstep, ih]
      simp only [psFwd]
      ring
  funext k
  exact hpoint k

theorem psMul_psOne_left (G : ℕ → ℤ) : psMul psOne G = G := by
  funext k
  unfold psMul psOne
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    simp [hi0]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

theorem psFwd_psMul (F G : ℕ → ℤ) : psFwd (psMul F G) = psMul (psFwd F) G := by
  funext k
  cases k with
  | zero =>
    simp [psFwd, psMul]
  | succ k =>
    unfold psMul
    rw [psFwd]
    -- Split `i ∈ range (k + 2)` at `i = 0` via `Finset.sum_range_succ'`
    rw [Finset.sum_range_succ' (fun i => F i * G (k + 1 - i)) (k + 1)]
    rw [Finset.sum_range_succ' (fun i => psFwd F i * G (k + 1 - i)) (k + 1)]
    simp only [Nat.sub_zero, psFwd]
    have hsub : ∀ i : ℕ, k + 1 - (i + 1) = k - i := fun _ => Nat.succ_sub_succ_eq_sub _ _
    simp only [hsub, add_mul, neg_mul]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring

theorem psBwd_psMul (F G : ℕ → ℤ) : psBwd (psMul F G) = psMul (psBwd F) G := by
  have h1 : psFwd (psMul (psBwd F) G) = psMul F G := by
    rw [psFwd_psMul, psFwd_psBwd]
  rw [← h1, psBwd_psFwd]

/-- Formal Taylor series `(-1 + u)^n ∈ ℤ⟦u⟧` for every `n ∈ ℤ`. -/
def tauSeries : ℤ → (ℕ → ℤ)
  | Int.ofNat m => psFwd^[m] psOne
  | Int.negSucc m => psBwd^[m + 1] psOne

/-- Coefficient `τ(n, k) ∈ ℤ` of `u^k` in `(-1 + u)^n` (`n ∈ ℤ`, `k ∈ ℕ`). -/
def tau (n : ℤ) (k : ℕ) : ℤ :=
  tauSeries n k

theorem tauSeries_zero : tauSeries 0 = psOne := rfl

theorem tauSeries_add_one (n : ℤ) : tauSeries (n + 1) = psFwd (tauSeries n) := by
  cases n with
  | ofNat m =>
    change tauSeries (Int.ofNat (m + 1)) = psFwd (psFwd^[m] psOne)
    simp only [tauSeries, Function.iterate_succ_apply']
  | negSucc m =>
    cases m with
    | zero =>
      change tauSeries 0 = psFwd (psBwd psOne)
      rw [psFwd_psBwd, tauSeries_zero]
    | succ m =>
      have hsub : Int.negSucc (m + 1) + 1 = Int.negSucc m := rfl
      rw [hsub]
      simp only [tauSeries, Function.iterate_succ_apply', psFwd_psBwd]

theorem tauSeries_sub_one (n : ℤ) : tauSeries (n - 1) = psBwd (tauSeries n) := by
  have h : tauSeries ((n - 1) + 1) = psFwd (tauSeries (n - 1)) := tauSeries_add_one (n - 1)
  have hcancel : (n - 1) + 1 = n := by ring
  rw [hcancel] at h
  rw [h, psBwd_psFwd]

/-- **1D Cauchy Convolution Law**: `(-1 + u)^{n + m} = (-1 + u)^n · (-1 + u)^m` for all `n, m ∈ ℤ`. -/
theorem tauSeries_add (n m : ℤ) : tauSeries (n + m) = psMul (tauSeries n) (tauSeries m) := by
  induction n using Int.induction_on with
  | zero =>
    rw [zero_add, tauSeries_zero, psMul_psOne_left]
  | succ k ih =>
    have h1 : ((k : ℤ) + 1) + m = ((k : ℤ) + m) + 1 := by ring
    rw [h1, tauSeries_add_one, tauSeries_add_one, ih, psFwd_psMul]
  | pred k ih =>
    have h1 : (-(k : ℤ) - 1) + m = (-(k : ℤ) + m) - 1 := by ring
    rw [h1, tauSeries_sub_one, tauSeries_sub_one, ih, psBwd_psMul]

theorem tau_add (n m : ℤ) (k : ℕ) :
    tau (n + m) k = ∑ i ∈ Finset.range (k + 1), tau n i * tau m (k - i) :=
  congrFun (tauSeries_add n m) k

theorem tau_at_zero (n : ℤ) : tau n 0 = hwParitySign n := by
  induction n using Int.induction_on with
  | zero => rfl
  | succ k ih =>
    unfold tau at ih ⊢
    rw [tauSeries_add_one]
    simp only [psFwd, ih, hwParitySign_add, hwParitySign_one]
    ring
  | pred k ih =>
    unfold tau at ih ⊢
    rw [tauSeries_sub_one, psBwd, Finset.sum_range_one, ih]
    have hsub : -(k : ℤ) - 1 = -(k : ℤ) + (-1) := by ring
    have hm1 : hwParitySign (-1) = -1 := rfl
    rw [hsub, hwParitySign_add, hm1]
    ring

theorem tau_nat_eq_zero_of_lt (m : ℕ) :
    ∀ {k : ℕ}, m < k → tau (m : ℤ) k = 0 := by
  induction m with
  | zero =>
    intro k hk
    have hk0 : k ≠ 0 := ne_of_gt hk
    simp [tau, tauSeries, psOne, hk0]
  | succ m ih =>
    intro k hk
    cases k with
    | zero => omega
    | succ k =>
      have h1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      unfold tau at ih ⊢
      rw [h1, tauSeries_add_one]
      simp only [psFwd]
      rw [ih (by omega), ih (by omega)]
      ring

theorem tau_nat_diag (m : ℕ) : tau (m : ℤ) m = 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have h1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
    have habove : tau (m : ℤ) (m + 1) = 0 := tau_nat_eq_zero_of_lt m (Nat.lt_succ_self m)
    unfold tau at ih habove ⊢
    rw [h1, tauSeries_add_one]
    simp only [psFwd, habove, ih]
    ring

/-- Formal power-series multiplication by `ι(u) = (-1 + u)⁻¹ + 1 = -u - u² - u³ - ⋯`. -/
def psIota (F : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => psBwd F k

theorem psIota_sub_self (F : ℕ → ℤ) (k : ℕ) :
    psIota F k - F k = psBwd F k := by
  cases k with
  | zero =>
    simp [psIota, psBwd]
  | succ k =>
    simp only [psIota, psBwd, Finset.sum_range_succ]
    ring

/-- Powers `ι(u)^m ∈ ℤ⟦u⟧` (`m ∈ ℕ`). -/
def iotaPow (m : ℕ) : ℕ → ℤ :=
  psIota^[m] psOne

theorem iotaPow_zero : iotaPow 0 = psOne := rfl

theorem iotaPow_succ (m : ℕ) : iotaPow (m + 1) = psIota (iotaPow m) :=
  Function.iterate_succ_apply' psIota m psOne

theorem iotaPow_eq_zero_of_lt (m : ℕ) :
    ∀ {k : ℕ}, k < m → iotaPow m k = 0 := by
  induction m with
  | zero =>
    intro k hk
    omega
  | succ m ih =>
    intro k hk
    rw [iotaPow_succ]
    cases k with
    | zero => rfl
    | succ k =>
      simp only [psIota, psBwd]
      have hzero : ∑ j ∈ Finset.range (k + 1), iotaPow m j = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hjm : j < m := by
          have hjk := Finset.mem_range.mp hj
          omega
        exact ih hjm
      rw [hzero, neg_zero]

theorem iotaPow_diag (m : ℕ) : iotaPow m m = hwParitySign (m : ℤ) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iotaPow_succ]
    simp only [psIota, psBwd]
    rw [Finset.sum_eq_single m]
    · rw [ih]
      have h1 : ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 := by push_cast; ring
      rw [h1, hwParitySign_add, hwParitySign_one]
      ring
    · intro j hj hjm
      have hlt : j < m := by
        have hle := Finset.mem_range.mp hj
        omega
      exact iotaPow_eq_zero_of_lt m hlt
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self m)))

/-- Formal power-series composition `F(u) ↦ F(ι(u))` on `ℕ → ℤ`. -/
def compIota (F : ℕ → ℤ) (k : ℕ) : ℤ :=
  ∑ m ∈ Finset.range (k + 1), F m * iotaPow m k

theorem compIota_psOne : compIota psOne = psOne := by
  funext k
  unfold compIota
  rw [Finset.sum_eq_single 0]
  · simp [psOne, iotaPow_zero]
  · intro m _ hm0
    simp [psOne, hm0]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ k)))

theorem compIota_psFwd (F : ℕ → ℤ) : compIota (psFwd F) = psBwd (compIota F) := by
  funext k
  unfold compIota
  -- Reindex `psFwd F`: at `m = 0` it is `-F 0`; at `m + 1` it is `-F (m + 1) + F m`.
  rw [Finset.sum_range_succ' (fun m => psFwd F m * iotaPow m k) k]
  simp only [psFwd, add_mul, neg_mul]
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  -- Combine `-∑_{m=0}^{k-1} F(m+1) iotaPow(m+1, k) - F 0 iotaPow(0, k)` into `-∑_{m=0}^k F m iotaPow(m, k)`
  have hneg_part :
      -(∑ x ∈ Finset.range k, F (x + 1) * iotaPow (x + 1) k) + -(F 0 * iotaPow 0 k) =
        -∑ m ∈ Finset.range (k + 1), F m * iotaPow m k := by
    rw [Finset.sum_range_succ' (fun m => F m * iotaPow m k) k]
    ring
  -- Extend `∑_{x=0}^{k-1} F x * iotaPow (x + 1) k` to `range (k + 1)` using `iotaPow (k + 1) k = 0`
  have hshift_part :
      ∑ x ∈ Finset.range k, F x * iotaPow (x + 1) k =
        ∑ m ∈ Finset.range (k + 1), F m * iotaPow (m + 1) k := by
    rw [Finset.sum_range_succ (fun m => F m * iotaPow (m + 1) k) k]
    rw [iotaPow_eq_zero_of_lt (k + 1) (Nat.lt_succ_self k), mul_zero, add_zero]
  have hlhs :
      (-(∑ x ∈ Finset.range k, F (x + 1) * iotaPow (x + 1) k) +
          ∑ x ∈ Finset.range k, F x * iotaPow (x + 1) k) +
        -(F 0 * iotaPow 0 k) =
      (∑ m ∈ Finset.range (k + 1), F m * iotaPow (m + 1) k) -
        ∑ m ∈ Finset.range (k + 1), F m * iotaPow m k := by
    rw [← hshift_part]
    linarith [hneg_part]
  rw [hlhs, ← Finset.sum_sub_distrib]
  have hdiff :
      (∑ m ∈ Finset.range (k + 1), (F m * iotaPow (m + 1) k - F m * iotaPow m k)) =
        ∑ m ∈ Finset.range (k + 1), F m * psBwd (iotaPow m) k := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← mul_sub, iotaPow_succ, psIota_sub_self]
  rw [hdiff]
  unfold psBwd
  simp only [mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjk : j + 1 ≤ k + 1 := by
    have := Finset.mem_range.mp hj
    omega
  refine (Finset.sum_subset (Finset.range_mono hjk) ?_).symm
  intro m _ hnot
  have hgt : j < m := by
    have := mt Finset.mem_range.mpr hnot
    omega
  rw [iotaPow_eq_zero_of_lt m hgt, mul_zero]

theorem compIota_psBwd (F : ℕ → ℤ) : compIota (psBwd F) = psFwd (compIota F) := by
  have h := compIota_psFwd (psBwd F)
  rw [psFwd_psBwd] at h
  rw [h, psFwd_psBwd]

/-- **Inversion-Composition Identity**: `(-1 + ι(u))^n = (-1 + u)^{-n}` for all `n ∈ ℤ`. -/
theorem compIota_tauSeries (n : ℤ) : compIota (tauSeries n) = tauSeries (-n) := by
  induction n using Int.induction_on with
  | zero =>
    simp [tauSeries_zero, compIota_psOne]
  | succ k ih =>
    have hneg : -((k : ℤ) + 1) = -(k : ℤ) - 1 := by ring
    rw [tauSeries_add_one, compIota_psFwd, ih, hneg, tauSeries_sub_one]
  | pred k ih =>
    have hneg : -(-(k : ℤ) - 1) = -(-(k : ℤ)) + 1 := by ring
    rw [tauSeries_sub_one, compIota_psBwd, ih, hneg, tauSeries_add_one]

theorem tau_neg (n : ℤ) (k : ℕ) :
    tau (-n) k = ∑ m ∈ Finset.range (k + 1), tau n m * iotaPow m k :=
  (congrFun (compIota_tauSeries n) k).symm

/-- Signed 1D composition kernel: `iotaPow l q` if `neg = true`, else `δ_{l, q}`. -/
def signedKernel (neg : Bool) (l q : ℕ) : ℤ :=
  if neg then iotaPow l q else (if l = q then 1 else 0)

theorem signedKernel_eq_zero_of_lt (neg : Bool) {l q : ℕ} (hq : q < l) :
    signedKernel neg l q = 0 := by
  cases neg
  · have hne : l ≠ q := ne_of_gt hq
    simp [signedKernel, hne]
  · simp [signedKernel, iotaPow_eq_zero_of_lt l hq]

theorem signedKernel_diag (neg : Bool) (l : ℕ) :
    signedKernel neg l l = if neg then hwParitySign (l : ℤ) else 1 := by
  cases neg
  · simp [signedKernel]
  · simp [signedKernel, iotaPow_diag]

theorem tau_signed (neg : Bool) (m : ℤ) (q : ℕ) :
    tau (if neg then -m else m) q =
      ∑ l ∈ Finset.range (q + 1), tau m l * signedKernel neg l q := by
  cases neg
  · simp only [Bool.false_eq_true, ↓reduceIte, signedKernel]
    rw [Finset.sum_eq_single q]
    · simp
    · intro l _ hlq
      simp [hlq]
    · intro hnot
      exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self q)))
  · simp only [↓reduceIte, signedKernel]
    exact tau_neg m q

/-- 1D coordinate convolution kernel for `n + (±m) + s` at output degree `k` and input degrees `(i, l)`. -/
def coordKernel (neg : Bool) (s : ℤ) (k i l : ℕ) : ℤ :=
  if i ≤ k then
    ∑ q ∈ Finset.range (k - i + 1), tau s ((k - i) - q) * signedKernel neg l q
  else 0

theorem coordKernel_eq_zero_of_gt (neg : Bool) (s : ℤ) {k i l : ℕ} (hgt : k < i + l) :
    coordKernel neg s k i l = 0 := by
  unfold coordKernel
  by_cases hik : i ≤ k
  · simp only [hik, ↓reduceIte]
    refine Finset.sum_eq_zero fun q hq => ?_
    have hql : q < l := by
      have := Finset.mem_range.mp hq
      omega
    rw [signedKernel_eq_zero_of_lt neg hql, mul_zero]
  · simp only [hik, ↓reduceIte]

theorem coordKernel_diag (neg : Bool) (s : ℤ) (i l : ℕ) :
    coordKernel neg s (i + l) i l =
      hwParitySign s * (if neg then hwParitySign (l : ℤ) else 1) := by
  unfold coordKernel
  have hik : i ≤ i + l := Nat.le_add_right i l
  simp only [hik, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [Finset.sum_eq_single l]
  · simp only [Nat.sub_self, tau_at_zero, signedKernel_diag]
  · intro q hq hql
    have hlt : q < l := by
      have := Finset.mem_range.mp hq
      omega
    rw [signedKernel_eq_zero_of_lt neg hlt, mul_zero]
  · intro hnot
    exact False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self l)))

/-- **1D Twisted-Coordinate Expansion Identity**:
Expands `τ(n + (±m) + s, k)` as a bilinear sum over independent ranges `i, l ∈ range (k + 1)`. -/
theorem tau_coord_expand (neg : Bool) (s n m : ℤ) (k : ℕ) :
    tau (n + (if neg then -m else m) + s) k =
      ∑ i ∈ Finset.range (k + 1),
        ∑ l ∈ Finset.range (k + 1),
          coordKernel neg s k i l * tau n i * tau m l := by
  have hrearr : n + (if neg then -m else m) + s = n + (s + (if neg then -m else m)) := by ring
  rw [hrearr, tau_add]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hik : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [tau_add s (if neg then -m else m) (k - i)]
  -- Reindex `j ↦ q = (k - i) - j`? Even simpler: `s + (±m) = (±m) + s`!
  have hcomm : tau s (k - i - 0) = tau s (k - i - 0) := rfl
  -- Better: rewrite `tau (s + (±m)) (k - i)` as `tau ((±m) + s) (k - i)` so `q` is the first index!
  have hadd_comm :
      (∑ j ∈ Finset.range (k - i + 1), tau s j * tau (if neg then -m else m) (k - i - j)) =
        ∑ q ∈ Finset.range (k - i + 1), tau (if neg then -m else m) q * tau s (k - i - q) := by
    rw [← tau_add, ← tau_add, add_comm]
  rw [hadd_comm]
  have hinner :
      (∑ q ∈ Finset.range (k - i + 1), tau (if neg then -m else m) q * tau s (k - i - q)) =
        ∑ l ∈ Finset.range (k + 1), coordKernel neg s k i l * tau m l := by
    calc (∑ q ∈ Finset.range (k - i + 1), tau (if neg then -m else m) q * tau s (k - i - q))
        = ∑ q ∈ Finset.range (k - i + 1),
            (∑ l ∈ Finset.range (k + 1), tau m l * signedKernel neg l q) * tau s (k - i - q) := by
          refine Finset.sum_congr rfl fun q hq => ?_
          rw [tau_signed]
          congr 1
          have hqk : q + 1 ≤ k + 1 := by
            have := Finset.mem_range.mp hq
            omega
          refine Finset.sum_subset (Finset.range_mono hqk) fun l _ hnot => ?_
          have hql : q < l := by
            have := mt Finset.mem_range.mpr hnot
            omega
          rw [signedKernel_eq_zero_of_lt neg hql, mul_zero]
      _ = ∑ q ∈ Finset.range (k - i + 1),
            ∑ l ∈ Finset.range (k + 1), (tau s (k - i - q) * signedKernel neg l q) * tau m l := by
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
      _ = ∑ l ∈ Finset.range (k + 1), coordKernel neg s k i l * tau m l := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          unfold coordKernel
          simp only [hik, ↓reduceIte, Finset.sum_mul]
  rw [hinner, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => by ring

/-! ## 4. 3D Twisted-Quaternion Taylor Embedding and Unconditional Characteristic-Zero Domain Theorem -/

/-- Sign flags encoding the diagonal `±1` action `hwAct` of `HWCoset` on `(m₁, m₂, m₃)`. -/
def hwNeg1 : HWCoset → Bool | .e => false | .x => false | .y => true  | .z => true
def hwNeg2 : HWCoset → Bool | .e => false | .x => true  | .y => false | .z => true
def hwNeg3 : HWCoset → Bool | .e => false | .x => true  | .y => true  | .z => false

theorem hwAct_eq_negFlags (c : HWCoset) (m₁ m₂ m₃ : ℤ) :
    hwAct c (m₁, m₂, m₃) =
      (if hwNeg1 c then -m₁ else m₁,
       if hwNeg2 c then -m₂ else m₂,
       if hwNeg3 c then -m₃ else m₃) := by
  cases c <;> rfl

/-- Complete 4-element `Finset` of coset labels `{e, x, y, z}`. -/
def hwCosetUniv : Finset HWCoset :=
  {.e, .x, .y, .z}

theorem mem_hwCosetUniv (c : HWCoset) : c ∈ hwCosetUniv := by
  cases c <;> decide

/-- Box `[0, k₁] × [0, k₂] × [0, k₃] ⊂ ℕ³` of Taylor multi-indices. -/
def hwBox (k₁ k₂ k₃ : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  Finset.range (k₁ + 1) ×ˢ (Finset.range (k₂ + 1) ×ˢ Finset.range (k₃ + 1))

theorem sum_hwBox {M : Type*} [AddCommMonoid M] (k₁ k₂ k₃ : ℕ) (f : ℕ → ℕ → ℕ → M) :
    (∑ p ∈ hwBox k₁ k₂ k₃, f p.1 p.2.1 p.2.2) =
      ∑ i₁ ∈ Finset.range (k₁ + 1),
        ∑ i₂ ∈ Finset.range (k₂ + 1),
          ∑ i₃ ∈ Finset.range (k₃ + 1), f i₁ i₂ i₃ := by
  unfold hwBox
  rw [Finset.sum_product (Finset.range (k₁ + 1)) (Finset.range (k₂ + 1) ×ˢ Finset.range (k₃ + 1))
    (fun p => f p.1 p.2.1 p.2.2)]
  refine Finset.sum_congr rfl fun i₁ _ => ?_
  rw [Finset.sum_product (Finset.range (k₂ + 1)) (Finset.range (k₃ + 1))
    (fun q => f i₁ q.1 q.2)]

theorem triple_sum_mul {M ι₁ ι₂ ι₃ : Type*} [CommSemiring M]
    (s₁ : Finset ι₁) (s₂ : Finset ι₂) (s₃ : Finset ι₃)
    (a : ι₁ → M) (b : ι₂ → M) (d : ι₃ → M) :
    (∑ x ∈ s₁, a x) * (∑ y ∈ s₂, b y) * (∑ z ∈ s₃, d z) =
      ∑ x ∈ s₁, ∑ y ∈ s₂, ∑ z ∈ s₃, a x * b y * d z := by
  rw [Finset.sum_mul s₁, Finset.sum_mul s₁]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum s₂, Finset.sum_mul s₂]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum s₃]

/-- 3D formal Taylor coefficient of `α ∈ R[P]` at `(t₁, t₂, t₃) = (-1, -1, -1)`, multi-index
`(k₁, k₂, k₃) ∈ ℕ³`, and coset `c ∈ HWCoset`. -/
def hwTaylor {R : Type*} [CommRing R]
    (α : MonoidAlgebra R HantzscheWendtGroup) (k₁ k₂ k₃ : ℕ) (c : HWCoset) : R :=
  ∑ g ∈ α.coeff.support,
    if g.c = c then
      ((tau g.n₁ k₁ * tau g.n₂ k₂ * tau g.n₃ k₃ : ℤ) : R) * α.coeff g
    else 0

@[simp]
theorem hwTaylor_zero {R : Type*} [CommRing R] (k₁ k₂ k₃ : ℕ) (c : HWCoset) :
    hwTaylor (0 : MonoidAlgebra R HantzscheWendtGroup) k₁ k₂ k₃ c = 0 := by
  simp [hwTaylor]

theorem hwTaylor_eq_sum_superset {R : Type*} [CommRing R]
    (α : MonoidAlgebra R HantzscheWendtGroup) {S : Finset HantzscheWendtGroup}
    (hS : α.coeff.support ⊆ S) (k₁ k₂ k₃ : ℕ) (c : HWCoset) :
    hwTaylor α k₁ k₂ k₃ c =
      ∑ g ∈ S,
        if g.c = c then
          ((tau g.n₁ k₁ * tau g.n₂ k₂ * tau g.n₃ k₃ : ℤ) : R) * α.coeff g
        else 0 := by
  unfold hwTaylor
  refine Finset.sum_subset hS fun g _ hnot => ?_
  rw [Finsupp.notMem_support_iff.mp hnot, mul_zero, ite_self]

theorem hwTaylor_add {R : Type*} [CommRing R]
    (α β : MonoidAlgebra R HantzscheWendtGroup) (k₁ k₂ k₃ : ℕ) (c : HWCoset) :
    hwTaylor (α + β) k₁ k₂ k₃ c = hwTaylor α k₁ k₂ k₃ c + hwTaylor β k₁ k₂ k₃ c := by
  let S := α.coeff.support ∪ β.coeff.support
  have hS_add : (α + β).coeff.support ⊆ S :=
    Finsupp.support_add
  rw [hwTaylor_eq_sum_superset (α + β) hS_add,
      hwTaylor_eq_sum_superset α Finset.subset_union_left,
      hwTaylor_eq_sum_superset β Finset.subset_union_right,
      ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases hgc : g.c = c
  · simp only [hgc, ↓reduceIte, MonoidAlgebra.coeff_add, Finsupp.add_apply, mul_add]
  · simp only [hgc, ↓reduceIte, add_zero]

theorem hwTaylor_sum {R ι : Type*} [CommRing R]
    (s : Finset ι) (f : ι → MonoidAlgebra R HantzscheWendtGroup)
    (k₁ k₂ k₃ : ℕ) (c : HWCoset) :
    hwTaylor (∑ a ∈ s, f a) k₁ k₂ k₃ c = ∑ a ∈ s, hwTaylor (f a) k₁ k₂ k₃ c := by
  classical
  refine Finset.induction_on s (by simp) fun a s ha ih => ?_
  rw [Finset.sum_insert ha, hwTaylor_add, ih, Finset.sum_insert ha]

theorem hwTaylor_single {R : Type*} [CommRing R]
    (p : HantzscheWendtGroup) (r : R) (k₁ k₂ k₃ : ℕ) (c : HWCoset) :
    hwTaylor (MonoidAlgebra.single p r) k₁ k₂ k₃ c =
      if p.c = c then ((tau p.n₁ k₁ * tau p.n₂ k₂ * tau p.n₃ k₃ : ℤ) : R) * r else 0 := by
  have hsub : (MonoidAlgebra.single p r).coeff.support ⊆ ({p} : Finset HantzscheWendtGroup) :=
    Finsupp.support_single_subset
  rw [hwTaylor_eq_sum_superset _ hsub, Finset.sum_singleton]
  simp [MonoidAlgebra.coeff_single]

theorem monoidAlgebra_eq_sum_support {R G : Type*} [Semiring R] [DecidableEq G]
    (x : MonoidAlgebra R G) :
    x = ∑ g ∈ x.coeff.support, MonoidAlgebra.single g (x.coeff g) := by
  ext h
  simp only [MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single, Finsupp.finsetSum_apply,
    Finsupp.single_apply]
  by_cases hh : h ∈ x.coeff.support
  · rw [Finset.sum_eq_single h]
    · simp
    · intro g _ hgh
      simp [hgh]
    · intro hnot
      exact False.elim (hnot hh)
  · rw [Finsupp.notMem_support_iff.mp hh, eq_comm]
    refine Finset.sum_eq_zero fun g hg => ?_
    have hgh : g ≠ h := fun hEq => hh (hEq ▸ hg)
    simp [hgh]

/-- **3D Taylor Faithfulness**:
`α ∈ R[P]` vanishes if and only if all of its Taylor coefficients `hwTaylor α k₁ k₂ k₃ c`
at `(t₁, t₂, t₃) = (-1, -1, -1)` vanish. -/
theorem hwTaylor_eq_zero_iff {R : Type*} [CommRing R]
    (α : MonoidAlgebra R HantzscheWendtGroup) :
    (∀ (k₁ k₂ k₃ : ℕ) (c : HWCoset), hwTaylor α k₁ k₂ k₃ c = 0) ↔ α = 0 := by
  constructor
  · intro hzero
    by_contra hne
    have hsupp_ne : α.coeff.support.Nonempty := by
      rw [Finsupp.support_nonempty_iff]
      intro hc0
      apply hne
      ext g
      simp [hc0]
    obtain ⟨g₀, hg₀⟩ := hsupp_ne
    set c₀ : HWCoset := g₀.c
    let S₀ : Finset HantzscheWendtGroup := α.coeff.support.filter (fun g => g.c = c₀)
    have hg₀_S₀ : g₀ ∈ S₀ := Finset.mem_filter.mpr ⟨hg₀, rfl⟩
    have hS₀_ne : S₀.Nonempty := ⟨g₀, hg₀_S₀⟩
    -- Uniform shift `N ∈ ℕ` making `g.n₁ + N ≥ 0, g.n₂ + N ≥ 0, g.n₃ + N ≥ 0` on `S₀`
    let N : ℕ := S₀.sup (fun g => g.n₁.natAbs + g.n₂.natAbs + g.n₃.natAbs)
    have hN_nonneg : ∀ g ∈ S₀,
        0 ≤ g.n₁ + (N : ℤ) ∧ 0 ≤ g.n₂ + (N : ℤ) ∧ 0 ≤ g.n₃ + (N : ℤ) := by
      intro g hg
      have hle : g.n₁.natAbs + g.n₂.natAbs + g.n₃.natAbs ≤ N :=
        Finset.le_sup (f := fun x : HantzscheWendtGroup =>
          x.n₁.natAbs + x.n₂.natAbs + x.n₃.natAbs) hg
      omega
    -- Extract the lexicographically maximal element `g* = ⟨m₁, m₂, m₃, c₀⟩ ∈ S₀`
    let m₁ : ℤ := (S₀.image HantzscheWendtGroup.n₁).max' (hS₀_ne.image _)
    have hm₁_mem : m₁ ∈ S₀.image HantzscheWendtGroup.n₁ := Finset.max'_mem _ _
    obtain ⟨g₁, hg₁_S₀, hg₁_eq⟩ := Finset.mem_image.mp hm₁_mem
    let S₀₁ : Finset HantzscheWendtGroup := S₀.filter (fun g => g.n₁ = m₁)
    have hS₀₁_ne : S₀₁.Nonempty := ⟨g₁, Finset.mem_filter.mpr ⟨hg₁_S₀, hg₁_eq⟩⟩
    let m₂ : ℤ := (S₀₁.image HantzscheWendtGroup.n₂).max' (hS₀₁_ne.image _)
    have hm₂_mem : m₂ ∈ S₀₁.image HantzscheWendtGroup.n₂ := Finset.max'_mem _ _
    obtain ⟨g₂, hg₂_S₀₁, hg₂_eq⟩ := Finset.mem_image.mp hm₂_mem
    let S₀₂ : Finset HantzscheWendtGroup := S₀₁.filter (fun g => g.n₂ = m₂)
    have hS₀₂_ne : S₀₂.Nonempty := ⟨g₂, Finset.mem_filter.mpr ⟨hg₂_S₀₁, hg₂_eq⟩⟩
    let m₃ : ℤ := (S₀₂.image HantzscheWendtGroup.n₃).max' (hS₀₂_ne.image _)
    have hm₃_mem : m₃ ∈ S₀₂.image HantzscheWendtGroup.n₃ := Finset.max'_mem _ _
    obtain ⟨gStar, hgStar_S₀₂, hgStar_n₃⟩ := Finset.mem_image.mp hm₃_mem
    have hgStar_S₀₁ : gStar ∈ S₀₁ := (Finset.mem_filter.mp hgStar_S₀₂).1
    have hgStar_n₂ : gStar.n₂ = m₂ := (Finset.mem_filter.mp hgStar_S₀₂).2
    have hgStar_S₀ : gStar ∈ S₀ := (Finset.mem_filter.mp hgStar_S₀₁).1
    have hgStar_n₁ : gStar.n₁ = m₁ := (Finset.mem_filter.mp hgStar_S₀₁).2
    -- Target degrees `k_r* = (m_r + N).toNat`
    let k₁ : ℕ := (m₁ + (N : ℤ)).toNat
    let k₂ : ℕ := (m₂ + (N : ℤ)).toNat
    let k₃ : ℕ := (m₃ + (N : ℤ)).toNat
    have hgStar_nn := hN_nonneg gStar hgStar_S₀
    have hk₁_cast : (k₁ : ℤ) = m₁ + (N : ℤ) := Int.toNat_of_nonneg (hgStar_n₁ ▸ hgStar_nn.1)
    have hk₂_cast : (k₂ : ℤ) = m₂ + (N : ℤ) := Int.toNat_of_nonneg (hgStar_n₂ ▸ hgStar_nn.2.1)
    have hk₃_cast : (k₃ : ℤ) = m₃ + (N : ℤ) := Int.toNat_of_nonneg (hgStar_n₃ ▸ hgStar_nn.2.2)
    -- Rewrite `hwTaylor α i₁ i₂ i₃ c₀` as a sum over `S₀`
    have hTaylor_S₀ : ∀ i₁ i₂ i₃ : ℕ,
        hwTaylor α i₁ i₂ i₃ c₀ =
          ∑ g ∈ S₀, ((tau g.n₁ i₁ * tau g.n₂ i₂ * tau g.n₃ i₃ : ℤ) : R) * α.coeff g := by
      intro i₁ i₂ i₃
      unfold hwTaylor S₀
      rw [Finset.sum_filter]
    -- Convolve `hwTaylor α i₁ i₂ i₃ c₀ = 0` against `tau N (k₁ - i₁) * tau N (k₂ - i₂) * tau N (k₃ - i₃)`
    have hconv0 :
        ∑ i₁ ∈ Finset.range (k₁ + 1),
          ∑ i₂ ∈ Finset.range (k₂ + 1),
            ∑ i₃ ∈ Finset.range (k₃ + 1),
              ((tau (N : ℤ) (k₁ - i₁) * tau (N : ℤ) (k₂ - i₂) * tau (N : ℤ) (k₃ - i₃) : ℤ) : R) *
                hwTaylor α i₁ i₂ i₃ c₀ = 0 := by
      simp [hzero]
    have hconv_eq :
        (∑ i₁ ∈ Finset.range (k₁ + 1),
          ∑ i₂ ∈ Finset.range (k₂ + 1),
            ∑ i₃ ∈ Finset.range (k₃ + 1),
              ((tau (N : ℤ) (k₁ - i₁) * tau (N : ℤ) (k₂ - i₂) * tau (N : ℤ) (k₃ - i₃) : ℤ) : R) *
                hwTaylor α i₁ i₂ i₃ c₀) =
          ∑ g ∈ S₀,
            ((tau (g.n₁ + (N : ℤ)) k₁ * tau (g.n₂ + (N : ℤ)) k₂ * tau (g.n₃ + (N : ℤ)) k₃ : ℤ) : R) *
              α.coeff g := by
      have hfactor :
          ∀ g : HantzscheWendtGroup,
            ((tau (g.n₁ + (N : ℤ)) k₁ * tau (g.n₂ + (N : ℤ)) k₂ * tau (g.n₃ + (N : ℤ)) k₃ : ℤ) : R) *
              α.coeff g =
            ∑ p ∈ hwBox k₁ k₂ k₃,
              ((tau (N : ℤ) (k₁ - p.1) * tau (N : ℤ) (k₂ - p.2.1) * tau (N : ℤ) (k₃ - p.2.2) : ℤ) : R) *
                (((tau g.n₁ p.1 * tau g.n₂ p.2.1 * tau g.n₃ p.2.2 : ℤ) : R) * α.coeff g) := by
        intro g
        rw [sum_hwBox (k₁ := k₁) (k₂ := k₂) (k₃ := k₃)
          (f := fun i₁ i₂ i₃ =>
            ((tau (N : ℤ) (k₁ - i₁) * tau (N : ℤ) (k₂ - i₂) * tau (N : ℤ) (k₃ - i₃) : ℤ) : R) *
              (((tau g.n₁ i₁ * tau g.n₂ i₂ * tau g.n₃ i₃ : ℤ) : R) * α.coeff g))]
        rw [tau_add g.n₁ (N : ℤ) k₁, tau_add g.n₂ (N : ℤ) k₂, tau_add g.n₃ (N : ℤ) k₃]
        push_cast
        rw [triple_sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i₃ _ => by ring
      symm
      calc ∑ g ∈ S₀,
            ((tau (g.n₁ + (N : ℤ)) k₁ * tau (g.n₂ + (N : ℤ)) k₂ * tau (g.n₃ + (N : ℤ)) k₃ : ℤ) : R) *
              α.coeff g
          = ∑ g ∈ S₀, ∑ p ∈ hwBox k₁ k₂ k₃,
              ((tau (N : ℤ) (k₁ - p.1) * tau (N : ℤ) (k₂ - p.2.1) * tau (N : ℤ) (k₃ - p.2.2) : ℤ) : R) *
                (((tau g.n₁ p.1 * tau g.n₂ p.2.1 * tau g.n₃ p.2.2 : ℤ) : R) * α.coeff g) := by
            refine Finset.sum_congr rfl fun g _ => hfactor g
        _ = ∑ p ∈ hwBox k₁ k₂ k₃, ∑ g ∈ S₀,
              ((tau (N : ℤ) (k₁ - p.1) * tau (N : ℤ) (k₂ - p.2.1) * tau (N : ℤ) (k₃ - p.2.2) : ℤ) : R) *
                (((tau g.n₁ p.1 * tau g.n₂ p.2.1 * tau g.n₃ p.2.2 : ℤ) : R) * α.coeff g) :=
            Finset.sum_comm
        _ = ∑ p ∈ hwBox k₁ k₂ k₃,
              ((tau (N : ℤ) (k₁ - p.1) * tau (N : ℤ) (k₂ - p.2.1) * tau (N : ℤ) (k₃ - p.2.2) : ℤ) : R) *
                hwTaylor α p.1 p.2.1 p.2.2 c₀ := by
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [hTaylor_S₀, Finset.mul_sum]
        _ = ∑ i₁ ∈ Finset.range (k₁ + 1),
              ∑ i₂ ∈ Finset.range (k₂ + 1),
                ∑ i₃ ∈ Finset.range (k₃ + 1),
                  ((tau (N : ℤ) (k₁ - i₁) * tau (N : ℤ) (k₂ - i₂) * tau (N : ℤ) (k₃ - i₃) : ℤ) : R) *
                    hwTaylor α i₁ i₂ i₃ c₀ := by
            exact sum_hwBox k₁ k₂ k₃ fun i₁ i₂ i₃ =>
              ((tau (N : ℤ) (k₁ - i₁) * tau (N : ℤ) (k₂ - i₂) * tau (N : ℤ) (k₃ - i₃) : ℤ) : R) *
                hwTaylor α i₁ i₂ i₃ c₀
    rw [hconv_eq] at hconv0
    -- Collapse `∑ g ∈ S₀` to the single lex-maximal element `gStar`!
    rw [Finset.sum_eq_single gStar] at hconv0
    · rw [hgStar_n₁, hgStar_n₂, hgStar_n₃, ← hk₁_cast, ← hk₂_cast, ← hk₃_cast,
        tau_nat_diag, tau_nat_diag, tau_nat_diag] at hconv0
      simp only [mul_one, Int.cast_one, one_mul] at hconv0
      exact (Finsupp.mem_support_iff.mp (Finset.mem_filter.mp hgStar_S₀).1) hconv0
    · intro g hg hneStar
      have hgnn := hN_nonneg g hg
      have hc_eq : g.c = gStar.c := by
        rw [(Finset.mem_filter.mp hg).2, (Finset.mem_filter.mp hgStar_S₀).2]
      have hle₁ : g.n₁ ≤ m₁ := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hg)
      by_cases h1 : g.n₁ < m₁
      · have heq : g.n₁ + (N : ℤ) = ((g.n₁ + (N : ℤ)).toNat : ℤ) :=
          (Int.toNat_of_nonneg hgnn.1).symm
        have hlt : (g.n₁ + (N : ℤ)).toNat < k₁ := by omega
        rw [heq, tau_nat_eq_zero_of_lt _ hlt]
        simp
      · have hn₁_eq : g.n₁ = m₁ := by omega
        have hg_S₀₁ : g ∈ S₀₁ := Finset.mem_filter.mpr ⟨hg, hn₁_eq⟩
        have hle₂ : g.n₂ ≤ m₂ := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hg_S₀₁)
        by_cases h2 : g.n₂ < m₂
        · have heq : g.n₂ + (N : ℤ) = ((g.n₂ + (N : ℤ)).toNat : ℤ) :=
            (Int.toNat_of_nonneg hgnn.2.1).symm
          have hlt : (g.n₂ + (N : ℤ)).toNat < k₂ := by omega
          rw [heq, tau_nat_eq_zero_of_lt _ hlt]
          simp
        · have hn₂_eq : g.n₂ = m₂ := by omega
          have hg_S₀₂ : g ∈ S₀₂ := Finset.mem_filter.mpr ⟨hg_S₀₁, hn₂_eq⟩
          have hle₃ : g.n₃ ≤ m₃ := Finset.le_max' _ _ (Finset.mem_image_of_mem _ hg_S₀₂)
          have h3 : g.n₃ < m₃ := by
            by_contra hge₃
            have hn₃_eq : g.n₃ = m₃ := by omega
            apply hneStar
            ext
            · exact hn₁_eq.trans hgStar_n₁.symm
            · exact hn₂_eq.trans hgStar_n₂.symm
            · exact hn₃_eq.trans hgStar_n₃.symm
            · exact hc_eq
          have heq : g.n₃ + (N : ℤ) = ((g.n₃ + (N : ℤ)).toNat : ℤ) :=
            (Int.toNat_of_nonneg hgnn.2.2).symm
          have hlt : (g.n₃ + (N : ℤ)).toNat < k₃ := by omega
          rw [heq, tau_nat_eq_zero_of_lt _ hlt]
          simp
    · intro hnot
      exact False.elim (hnot hgStar_S₀)
  · rintro rfl
    intro k₁ k₂ k₃ c
    exact hwTaylor_zero k₁ k₂ k₃ c

/-- 3D twisted-coordinate convolution kernel for cosets `(c₁, c₂)` at output multi-index
`(k₁, k₂, k₃)` and input multi-indices `(i₁, i₂, i₃)` and `(l₁, l₂, l₃)`. -/
def hwKernel3D (c₁ c₂ : HWCoset) (k₁ k₂ k₃ : ℕ) (i l : ℕ × ℕ × ℕ) : ℤ :=
  coordKernel (hwNeg1 c₁) (hwShift c₁ c₂).1 k₁ i.1 l.1 *
    coordKernel (hwNeg2 c₁) (hwShift c₁ c₂).2.1 k₂ i.2.1 l.2.1 *
    coordKernel (hwNeg3 c₁) (hwShift c₁ c₂).2.2 k₃ i.2.2 l.2.2

theorem hwKernel3D_eq_zero_of_gt (c₁ c₂ : HWCoset) {k₁ k₂ k₃ : ℕ} {i l : ℕ × ℕ × ℕ}
    (hgt : k₁ < i.1 + l.1 ∨ k₂ < i.2.1 + l.2.1 ∨ k₃ < i.2.2 + l.2.2) :
    hwKernel3D c₁ c₂ k₁ k₂ k₃ i l = 0 := by
  unfold hwKernel3D
  rcases hgt with h1 | h2 | h3
  · rw [coordKernel_eq_zero_of_gt _ _ h1, zero_mul, zero_mul]
  · rw [coordKernel_eq_zero_of_gt _ _ h2, mul_zero, zero_mul]
  · rw [coordKernel_eq_zero_of_gt _ _ h3, mul_zero]

theorem hwKernel3D_diag (c₁ c₂ : HWCoset) (i l : ℕ × ℕ × ℕ) :
    hwKernel3D c₁ c₂ (i.1 + l.1) (i.2.1 + l.2.1) (i.2.2 + l.2.2) i l =
      hwParitySign ((hwShift c₁ c₂).1 + (hwShift c₁ c₂).2.1 + (hwShift c₁ c₂).2.2) *
        (if hwNeg1 c₁ then hwParitySign (l.1 : ℤ) else 1) *
        (if hwNeg2 c₁ then hwParitySign (l.2.1 : ℤ) else 1) *
        (if hwNeg3 c₁ then hwParitySign (l.2.2 : ℤ) else 1) := by
  unfold hwKernel3D
  rw [coordKernel_diag, coordKernel_diag, coordKernel_diag,
    hwParitySign_add, hwParitySign_add]
  ring

theorem tau_prod_mul_expand (g h : HantzscheWendtGroup) (k₁ k₂ k₃ : ℕ) :
    tau (g * h).n₁ k₁ * tau (g * h).n₂ k₂ * tau (g * h).n₃ k₃ =
      ∑ i ∈ hwBox k₁ k₂ k₃,
        ∑ l ∈ hwBox k₁ k₂ k₃,
          hwKernel3D g.c h.c k₁ k₂ k₃ i l *
            (tau g.n₁ i.1 * tau g.n₂ i.2.1 * tau g.n₃ i.2.2) *
            (tau h.n₁ l.1 * tau h.n₂ l.2.1 * tau h.n₃ l.2.2) := by
  have hm : g * h = hwMul g h := rfl
  rw [hm]
  dsimp only [hwMul]
  rw [hwAct_eq_negFlags g.c h.n₁ h.n₂ h.n₃]
  dsimp only
  rw [tau_coord_expand (hwNeg1 g.c) (hwShift g.c h.c).1 g.n₁ h.n₁ k₁,
      tau_coord_expand (hwNeg2 g.c) (hwShift g.c h.c).2.1 g.n₂ h.n₂ k₂,
      tau_coord_expand (hwNeg3 g.c) (hwShift g.c h.c).2.2 g.n₃ h.n₃ k₃]
  symm
  calc ∑ i ∈ hwBox k₁ k₂ k₃,
        ∑ l ∈ hwBox k₁ k₂ k₃,
          hwKernel3D g.c h.c k₁ k₂ k₃ i l *
            (tau g.n₁ i.1 * tau g.n₂ i.2.1 * tau g.n₃ i.2.2) *
            (tau h.n₁ l.1 * tau h.n₂ l.2.1 * tau h.n₃ l.2.2)
      = ∑ i₁ ∈ Finset.range (k₁ + 1),
          ∑ i₂ ∈ Finset.range (k₂ + 1),
            ∑ i₃ ∈ Finset.range (k₃ + 1),
              ((∑ l₁ ∈ Finset.range (k₁ + 1),
                  coordKernel (hwNeg1 g.c) (hwShift g.c h.c).1 k₁ i₁ l₁ * tau g.n₁ i₁ * tau h.n₁ l₁) *
               (∑ l₂ ∈ Finset.range (k₂ + 1),
                  coordKernel (hwNeg2 g.c) (hwShift g.c h.c).2.1 k₂ i₂ l₂ * tau g.n₂ i₂ * tau h.n₂ l₂) *
               (∑ l₃ ∈ Finset.range (k₃ + 1),
                  coordKernel (hwNeg3 g.c) (hwShift g.c h.c).2.2 k₃ i₃ l₃ * tau g.n₃ i₃ * tau h.n₃ l₃)) := by
          rw [sum_hwBox k₁ k₂ k₃ (fun i₁ i₂ i₃ =>
            ∑ l ∈ hwBox k₁ k₂ k₃,
              hwKernel3D g.c h.c k₁ k₂ k₃ (i₁, i₂, i₃) l *
                (tau g.n₁ i₁ * tau g.n₂ i₂ * tau g.n₃ i₃) *
                (tau h.n₁ l.1 * tau h.n₂ l.2.1 * tau h.n₃ l.2.2))]
          refine Finset.sum_congr rfl fun i₁ _ =>
            Finset.sum_congr rfl fun i₂ _ =>
              Finset.sum_congr rfl fun i₃ _ => ?_
          rw [sum_hwBox k₁ k₂ k₃ (fun l₁ l₂ l₃ =>
            hwKernel3D g.c h.c k₁ k₂ k₃ (i₁, i₂, i₃) (l₁, l₂, l₃) *
              (tau g.n₁ i₁ * tau g.n₂ i₂ * tau g.n₃ i₃) *
              (tau h.n₁ l₁ * tau h.n₂ l₂ * tau h.n₃ l₃))]
          unfold hwKernel3D
          dsimp only
          rw [triple_sum_mul]
          refine Finset.sum_congr rfl fun l₁ _ =>
            Finset.sum_congr rfl fun l₂ _ =>
              Finset.sum_congr rfl fun l₃ _ => by ring
    _ = (∑ i₁ ∈ Finset.range (k₁ + 1),
          ∑ l₁ ∈ Finset.range (k₁ + 1),
            coordKernel (hwNeg1 g.c) (hwShift g.c h.c).1 k₁ i₁ l₁ * tau g.n₁ i₁ * tau h.n₁ l₁) *
        (∑ i₂ ∈ Finset.range (k₂ + 1),
          ∑ l₂ ∈ Finset.range (k₂ + 1),
            coordKernel (hwNeg2 g.c) (hwShift g.c h.c).2.1 k₂ i₂ l₂ * tau g.n₂ i₂ * tau h.n₂ l₂) *
        (∑ i₃ ∈ Finset.range (k₃ + 1),
          ∑ l₃ ∈ Finset.range (k₃ + 1),
            coordKernel (hwNeg3 g.c) (hwShift g.c h.c).2.2 k₃ i₃ l₃ * tau g.n₃ i₃ * tau h.n₃ l₃) := by
          exact (triple_sum_mul _ _ _ _ _ _).symm

/-- **Exact 3D Taylor Product Formula on `R[P]`**:
Expresses every Taylor coefficient of `α * β` as a finite bilinear combination of the Taylor
coefficients of `α` and `β` over `[0, k₁] × [0, k₂] × [0, k₃]`. -/
theorem hwTaylor_mul {R : Type*} [CommRing R]
    (α β : MonoidAlgebra R HantzscheWendtGroup) (k₁ k₂ k₃ : ℕ) (c : HWCoset) :
    hwTaylor (α * β) k₁ k₂ k₃ c =
      ∑ c₁ ∈ hwCosetUniv,
        ∑ c₂ ∈ hwCosetUniv,
          if hwCosetMul c₁ c₂ = c then
            ∑ i ∈ hwBox k₁ k₂ k₃,
              ∑ l ∈ hwBox k₁ k₂ k₃,
                (hwKernel3D c₁ c₂ k₁ k₂ k₃ i l : R) *
                  hwTaylor α i.1 i.2.1 i.2.2 c₁ *
                  hwTaylor β l.1 l.2.1 l.2.2 c₂
          else 0 := by
  have hprod_decomp :
      α * β =
        ∑ g ∈ α.coeff.support,
          ∑ h ∈ β.coeff.support,
            MonoidAlgebra.single (g * h) (α.coeff g * β.coeff h) := by
    conv_lhs => rw [monoidAlgebra_eq_sum_support α, monoidAlgebra_eq_sum_support β]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [MonoidAlgebra.single_mul_single]
  rw [hprod_decomp, hwTaylor_sum]
  simp_rw [hwTaylor_sum, hwTaylor_single]
  -- Partition `g` by `c₁ ∈ hwCosetUniv` and `h` by `c₂ ∈ hwCosetUniv`
  have hpart :
      ∀ (g h : HantzscheWendtGroup),
        (if (g * h).c = c then
            ((tau (g * h).n₁ k₁ * tau (g * h).n₂ k₂ * tau (g * h).n₃ k₃ : ℤ) : R) *
              (α.coeff g * β.coeff h)
          else 0) =
        ∑ c₁ ∈ hwCosetUniv,
          ∑ c₂ ∈ hwCosetUniv,
            if hwCosetMul c₁ c₂ = c then
              if g.c = c₁ then
                if h.c = c₂ then
                  ((tau (g * h).n₁ k₁ * tau (g * h).n₂ k₂ * tau (g * h).n₃ k₃ : ℤ) : R) *
                    (α.coeff g * β.coeff h)
                else 0
              else 0
            else 0 := by
    intro g h
    have hghc : (g * h).c = hwCosetMul g.c h.c := rfl
    rw [hghc]
    rw [Finset.sum_eq_single g.c]
    · rw [Finset.sum_eq_single h.c]
      · simp
      · intro c₂ _ hc₂
        have hne : h.c ≠ c₂ := hc₂.symm
        simp [hne]
      · intro hnot
        exact False.elim (hnot (mem_hwCosetUniv h.c))
    · intro c₁ _ hc₁
      have hne : g.c ≠ c₁ := hc₁.symm
      simp [hne]
    · intro hnot
      exact False.elim (hnot (mem_hwCosetUniv g.c))
  simp_rw [hpart]
  -- Swap `(g, h)` sums inside `(c₁, c₂)` sums
  conv_lhs =>
    arg 2; ext g
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₁ _ => ?_
  conv_lhs =>
    arg 2; ext g
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c₂ _ => ?_
  by_cases hcc : hwCosetMul c₁ c₂ = c
  · simp only [hcc, ↓reduceIte]
    -- Substitute `tau_prod_mul_expand` when `g.c = c₁` and `h.c = c₂`
    have hterm :
        ∀ (g h : HantzscheWendtGroup),
          (if g.c = c₁ then
              if h.c = c₂ then
                ((tau (g * h).n₁ k₁ * tau (g * h).n₂ k₂ * tau (g * h).n₃ k₃ : ℤ) : R) *
                  (α.coeff g * β.coeff h)
              else 0
            else 0) =
          ∑ i ∈ hwBox k₁ k₂ k₃,
            ∑ l ∈ hwBox k₁ k₂ k₃,
              (hwKernel3D c₁ c₂ k₁ k₂ k₃ i l : R) *
                (if g.c = c₁ then
                  ((tau g.n₁ i.1 * tau g.n₂ i.2.1 * tau g.n₃ i.2.2 : ℤ) : R) * α.coeff g
                 else 0) *
                (if h.c = c₂ then
                  ((tau h.n₁ l.1 * tau h.n₂ l.2.1 * tau h.n₃ l.2.2 : ℤ) : R) * β.coeff h
                 else 0) := by
      intro g h
      by_cases hg1 : g.c = c₁
      · by_cases hh2 : h.c = c₂
        · simp only [hg1, hh2, ↓reduceIte]
          rw [tau_prod_mul_expand g h k₁ k₂ k₃, hg1, hh2]
          push_cast
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun l _ => by ring
        · simp [hg1, hh2]
      · simp [hg1]
    simp_rw [hterm]
    -- Swap `(g, h)` sums inside `(i, l)` sums
    conv_lhs =>
      arg 2; ext g
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs =>
      arg 2; ext g
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold hwTaylor
    rw [Finset.mul_sum (α.coeff.support), Finset.sum_mul]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [Finset.mul_sum]
  · simp [hcc]

/-- Strict lexicographic order on `ℕ × ℕ × ℕ`. -/
def lexLt3 (a b : ℕ × ℕ × ℕ) : Prop :=
  a.1 < b.1 ∨ (a.1 = b.1 ∧ a.2.1 < b.2.1) ∨ (a.1 = b.1 ∧ a.2.1 = b.2.1 ∧ a.2.2 < b.2.2)

/-- Existence of a lexicographically minimal nonzero 3D Taylor multi-index `μ ∈ ℕ³` for every
`α ≠ 0` in `R[P]`. -/
theorem exists_minLex_hwTaylor {R : Type*} [CommRing R]
    {α : MonoidAlgebra R HantzscheWendtGroup} (hα : α ≠ 0) :
    ∃ μ : ℕ × ℕ × ℕ,
      (∃ c : HWCoset, hwTaylor α μ.1 μ.2.1 μ.2.2 c ≠ 0) ∧
      ∀ (i : ℕ × ℕ × ℕ), lexLt3 i μ → ∀ c : HWCoset, hwTaylor α i.1 i.2.1 i.2.2 c = 0 := by
  classical
  have hex₁ : ∃ k₁ : ℕ, ∃ k₂ k₃ : ℕ, ∃ c : HWCoset, hwTaylor α k₁ k₂ k₃ c ≠ 0 := by
    by_contra hnot
    push Not at hnot
    exact hα ((hwTaylor_eq_zero_iff α).mp fun k₁ k₂ k₃ c => hnot k₁ k₂ k₃ c)
  let μ₁ : ℕ := Nat.find hex₁
  have hex₂ : ∃ k₂ : ℕ, ∃ k₃ : ℕ, ∃ c : HWCoset, hwTaylor α μ₁ k₂ k₃ c ≠ 0 :=
    Nat.find_spec hex₁
  let μ₂ : ℕ := Nat.find hex₂
  have hex₃ : ∃ k₃ : ℕ, ∃ c : HWCoset, hwTaylor α μ₁ μ₂ k₃ c ≠ 0 :=
    Nat.find_spec hex₂
  let μ₃ : ℕ := Nat.find hex₃
  refine ⟨(μ₁, μ₂, μ₃), Nat.find_spec hex₃, ?_⟩
  intro i hlt c
  rcases hlt with h1 | ⟨he1, h2⟩ | ⟨he1, he2, h3⟩
  · have hmin := Nat.find_min hex₁ h1
    push Not at hmin
    exact hmin i.2.1 i.2.2 c
  · have hmin := Nat.find_min hex₂ h2
    push Not at hmin
    rw [he1]
    exact hmin i.2.2 c
  · have hmin := Nat.find_min hex₃ h3
    push Not at hmin
    rw [he1, he2]
    exact hmin c

/-- **Unconditional Characteristic-Zero / Strictly-Ordered Domain Theorem for `R[P]`**:
For every strictly ordered commutative ring `R` (including `ℤ`, `ℚ`, and `ℝ`), the group ring
`MonoidAlgebra R HantzscheWendtGroup` of the torsion-free non-unique-product Hantzsche–Wendt /
Promislow group `P` has **no nonzero zero-divisors** (`NoZeroDivisors`). -/
theorem hantzscheWendt_noZeroDivisors_of_strictOrderedCommRing
    (R : Type*) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] :
    NoZeroDivisors (MonoidAlgebra R HantzscheWendtGroup) := by
  refine ⟨fun {α β} hαβ => ?_⟩
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hα, hβ⟩
  obtain ⟨μ, ⟨cα_wit, hcα_wit⟩, hμ_min⟩ := exists_minLex_hwTaylor hα
  obtain ⟨ν, ⟨cβ_wit, hcβ_wit⟩, hν_min⟩ := exists_minLex_hwTaylor hβ
  -- Evaluate `hwTaylor (α * β)` at `(μ.1 + ν.1, μ.2.1 + ν.2.1, μ.2.2 + ν.2.2)`
  have hlead :
      ∀ c : HWCoset,
        hwTaylor (α * β) (μ.1 + ν.1) (μ.2.1 + ν.2.1) (μ.2.2 + ν.2.2) c =
          ∑ c₁ ∈ hwCosetUniv,
            ∑ c₂ ∈ hwCosetUniv,
              if hwCosetMul c₁ c₂ = c then
                (hwKernel3D c₁ c₂ (μ.1 + ν.1) (μ.2.1 + ν.2.1) (μ.2.2 + ν.2.2) μ ν : R) *
                  hwTaylor α μ.1 μ.2.1 μ.2.2 c₁ *
                  hwTaylor β ν.1 ν.2.1 ν.2.2 c₂
              else 0 := by
    intro c
    rw [hwTaylor_mul]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    refine Finset.sum_congr rfl fun c₂ _ => ?_
    by_cases hcc : hwCosetMul c₁ c₂ = c
    · simp only [hcc, ↓reduceIte]
      have hμ_mem : μ ∈ hwBox (μ.1 + ν.1) (μ.2.1 + ν.2.1) (μ.2.2 + ν.2.2) := by
        rcases μ with ⟨μ₁, μ₂, μ₃⟩
        simp only [hwBox, Finset.mem_product, Finset.mem_range]
        omega
      have hν_mem : ν ∈ hwBox (μ.1 + ν.1) (μ.2.1 + ν.2.1) (μ.2.2 + ν.2.2) := by
        rcases ν with ⟨ν₁, ν₂, ν₃⟩
        simp only [hwBox, Finset.mem_product, Finset.mem_range]
        omega
      -- Collapse outer `i` sum to `i = μ`, handling `i ≠ μ` and then inner `l ≠ ν`!
      rw [Finset.sum_eq_single μ]
      · rw [Finset.sum_eq_single ν]
        · intro l _ hl_ne
          by_cases hgt :
              μ.1 + ν.1 < μ.1 + l.1 ∨ μ.2.1 + ν.2.1 < μ.2.1 + l.2.1 ∨
                μ.2.2 + ν.2.2 < μ.2.2 + l.2.2
          · rw [hwKernel3D_eq_zero_of_gt c₁ c₂ hgt, Int.cast_zero, zero_mul, zero_mul]
          · have hlex_l : lexLt3 l ν := by
              unfold lexLt3
              rcases l with ⟨l₁, l₂, l₃⟩
              rcases ν with ⟨ν₁, ν₂, ν₃⟩
              simp only [ne_eq, Prod.mk.injEq] at hl_ne
              dsimp only at hgt ⊢
              omega
            rw [hν_min l hlex_l c₂, mul_zero]
        · intro hnot
          exact False.elim (hnot hν_mem)
      · intro i _ hi_ne
        refine Finset.sum_eq_zero fun l _ => ?_
        by_cases hgt :
            μ.1 + ν.1 < i.1 + l.1 ∨ μ.2.1 + ν.2.1 < i.2.1 + l.2.1 ∨
              μ.2.2 + ν.2.2 < i.2.2 + l.2.2
        · rw [hwKernel3D_eq_zero_of_gt c₁ c₂ hgt, Int.cast_zero, zero_mul, zero_mul]
        · have hlex_pair : lexLt3 i μ ∨ lexLt3 l ν := by
            unfold lexLt3
            rcases i with ⟨i₁, i₂, i₃⟩
            rcases μ with ⟨μ₁, μ₂, μ₃⟩
            rcases l with ⟨l₁, l₂, l₃⟩
            rcases ν with ⟨ν₁, ν₂, ν₃⟩
            simp only [ne_eq, Prod.mk.injEq] at hi_ne
            dsimp only at hgt ⊢
            omega
          rcases hlex_pair with hi_lt | hl_lt
          · rw [hμ_min i hi_lt c₁, mul_zero, zero_mul]
          · rw [hν_min l hl_lt c₂, mul_zero]
      · intro hnot
        exact False.elim (hnot hμ_mem)
    · simp [hcc]
  -- Extract leading vectors `(c₀, c₁, c₂, c₃)` of `α` and `(d₀, d₁, d₂, d₃)` of `β`
  set c0 : R := hwTaylor α μ.1 μ.2.1 μ.2.2 .e
  set c1 : R := hwTaylor α μ.1 μ.2.1 μ.2.2 .x
  set c2 : R := hwTaylor α μ.1 μ.2.1 μ.2.2 .y
  set c3 : R := hwTaylor α μ.1 μ.2.1 μ.2.2 .z
  set d0 : R := hwTaylor β ν.1 ν.2.1 ν.2.2 .e
  set d1 : R := hwTaylor β ν.1 ν.2.1 ν.2.2 .x
  set d2 : R := hwTaylor β ν.1 ν.2.1 ν.2.2 .y
  set d3 : R := hwTaylor β ν.1 ν.2.1 ν.2.2 .z
  set s1 : R := (hwParitySign (ν.1 : ℤ) : R)
  set s2 : R := (hwParitySign (ν.2.1 : ℤ) : R)
  set s3 : R := (hwParitySign (ν.2.2 : ℤ) : R)
  have hs1_sq : s1 ^ 2 = 1 := by
    dsimp only [s1]
    exact_mod_cast hwParitySign_sq (ν.1 : ℤ)
  have hs2_sq : s2 ^ 2 = 1 := by
    dsimp only [s2]
    exact_mod_cast hwParitySign_sq (ν.2.1 : ℤ)
  have hs3_sq : s3 ^ 2 = 1 := by
    dsimp only [s3]
    exact_mod_cast hwParitySign_sq (ν.2.2 : ℤ)
  have hps0 : hwParitySign (0 + 0 + 0) = 1 := rfl
  have hps100 : hwParitySign (1 + 0 + 0) = -1 := rfl
  have hps010 : hwParitySign (0 + 1 + 0) = -1 := rfl
  have hps001 : hwParitySign (0 + 0 + 1) = -1 := rfl
  have hpsm11m1 : hwParitySign (-1 + 1 + -1) = -1 := rfl
  have hpsm10m1 : hwParitySign (-1 + 0 + -1) = 1 := rfl
  have hps0m11 : hwParitySign (0 + -1 + 1) = 1 := rfl
  have hps0m10 : hwParitySign (0 + -1 + 0) = -1 := rfl
  have hr0 :
      c0 * d0 - (s2 * s3 * c1) * d1 - (s1 * s3 * c2) * d2 - (s1 * s2 * c3) * d3 = 0 := by
    have h0 := hlead .e
    rw [hαβ, hwTaylor_zero] at h0
    simp only [hwCosetUniv, Finset.sum_insert, Finset.sum_singleton, reduceCtorEq, not_false_eq_true,
      Finset.mem_insert, Finset.mem_singleton, or_self, hwCosetMul, ↓reduceIte,
      hwKernel3D_diag, hwShift, hwNeg1, hwNeg2, hwNeg3, Bool.false_eq_true,
      hps0, hps100, hps010, hps001] at h0
    push_cast at h0
    change 0 = _ at h0
    linarith
  have hr1 :
      c0 * d1 + (s2 * s3 * c1) * d0 + (s1 * s3 * c2) * d3 - (s1 * s2 * c3) * d2 = 0 := by
    have h0 := hlead .x
    rw [hαβ, hwTaylor_zero] at h0
    simp only [hwCosetUniv, Finset.sum_insert, Finset.sum_singleton, reduceCtorEq, not_false_eq_true,
      Finset.mem_insert, Finset.mem_singleton, or_self, hwCosetMul, ↓reduceIte,
      hwKernel3D_diag, hwShift, hwNeg1, hwNeg2, hwNeg3, Bool.false_eq_true,
      hps0, hpsm10m1, hps0m10] at h0
    push_cast at h0
    change 0 = _ at h0
    linarith
  have hr2 :
      c0 * d2 - (s2 * s3 * c1) * d3 + (s1 * s3 * c2) * d0 + (s1 * s2 * c3) * d1 = 0 := by
    have h0 := hlead .y
    rw [hαβ, hwTaylor_zero] at h0
    simp only [hwCosetUniv, Finset.sum_insert, Finset.sum_singleton, reduceCtorEq, not_false_eq_true,
      Finset.mem_insert, Finset.mem_singleton, or_self, hwCosetMul, ↓reduceIte,
      hwKernel3D_diag, hwShift, hwNeg1, hwNeg2, hwNeg3, Bool.false_eq_true,
      hps0, hps100, hps0m11] at h0
    push_cast at h0
    change 0 = _ at h0
    linarith
  have hr3 :
      c0 * d3 + (s2 * s3 * c1) * d2 - (s1 * s3 * c2) * d1 + (s1 * s2 * c3) * d0 = 0 := by
    have h0 := hlead .z
    rw [hαβ, hwTaylor_zero] at h0
    simp only [hwCosetUniv, Finset.sum_insert, Finset.sum_singleton, reduceCtorEq, not_false_eq_true,
      Finset.mem_insert, Finset.mem_singleton, or_self, hwCosetMul, ↓reduceIte,
      hwKernel3D_diag, hwShift, hwNeg1, hwNeg2, hwNeg3, Bool.false_eq_true,
      hps0, hpsm11m1] at h0
    push_cast at h0
    change 0 = _ at h0
    linarith
  -- Apply Euler's four-square identity!
  have heuler :
      (c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2) * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2) = 0 := by
    have hfour :
        (c0 ^ 2 + (s2 * s3 * c1) ^ 2 + (s1 * s3 * c2) ^ 2 + (s1 * s2 * c3) ^ 2) *
          (d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2) =
        (c0 * d0 - (s2 * s3 * c1) * d1 - (s1 * s3 * c2) * d2 - (s1 * s2 * c3) * d3) ^ 2 +
        (c0 * d1 + (s2 * s3 * c1) * d0 + (s1 * s3 * c2) * d3 - (s1 * s2 * c3) * d2) ^ 2 +
        (c0 * d2 - (s2 * s3 * c1) * d3 + (s1 * s3 * c2) * d0 + (s1 * s2 * c3) * d1) ^ 2 +
        (c0 * d3 + (s2 * s3 * c1) * d2 - (s1 * s3 * c2) * d1 + (s1 * s2 * c3) * d0) ^ 2 := by
      ring
    have hsigns :
        c0 ^ 2 + (s2 * s3 * c1) ^ 2 + (s1 * s3 * c2) ^ 2 + (s1 * s2 * c3) ^ 2 =
          c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := by
      calc c0 ^ 2 + (s2 * s3 * c1) ^ 2 + (s1 * s3 * c2) ^ 2 + (s1 * s2 * c3) ^ 2
          = c0 ^ 2 + s2 ^ 2 * s3 ^ 2 * c1 ^ 2 + s1 ^ 2 * s3 ^ 2 * c2 ^ 2 +
              s1 ^ 2 * s2 ^ 2 * c3 ^ 2 := by ring
        _ = c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := by
              rw [hs1_sq, hs2_sq, hs3_sq]
              ring
    rw [← hsigns, hfour, hr0, hr1, hr2, hr3]
    ring
  have hc_pos : 0 < c0 ^ 2 + c1 ^ 2 + c2 ^ 2 + c3 ^ 2 := by
    have h00 := sq_nonneg c0
    have h01 := sq_nonneg c1
    have h02 := sq_nonneg c2
    have h03 := sq_nonneg c3
    cases cα_wit with
    | e => have hp := sq_pos_of_ne_zero hcα_wit; change 0 < c0 ^ 2 at hp; linarith
    | x => have hp := sq_pos_of_ne_zero hcα_wit; change 0 < c1 ^ 2 at hp; linarith
    | y => have hp := sq_pos_of_ne_zero hcα_wit; change 0 < c2 ^ 2 at hp; linarith
    | z => have hp := sq_pos_of_ne_zero hcα_wit; change 0 < c3 ^ 2 at hp; linarith
  have hd_pos : 0 < d0 ^ 2 + d1 ^ 2 + d2 ^ 2 + d3 ^ 2 := by
    have h00 := sq_nonneg d0
    have h01 := sq_nonneg d1
    have h02 := sq_nonneg d2
    have h03 := sq_nonneg d3
    cases cβ_wit with
    | e => have hp := sq_pos_of_ne_zero hcβ_wit; change 0 < d0 ^ 2 at hp; linarith
    | x => have hp := sq_pos_of_ne_zero hcβ_wit; change 0 < d1 ^ 2 at hp; linarith
    | y => have hp := sq_pos_of_ne_zero hcβ_wit; change 0 < d2 ^ 2 at hp; linarith
    | z => have hp := sq_pos_of_ne_zero hcβ_wit; change 0 < d3 ^ 2 at hp; linarith
  exact (ne_of_gt (mul_pos hc_pos hd_pos)) heuler

/-- **Zero-Divisor-Freeness of the Integral Hantzsche–Wendt Group Ring `ℤ[P]`**. -/
instance hantzscheWendt_int_noZeroDivisors :
    NoZeroDivisors (MonoidAlgebra ℤ HantzscheWendtGroup) :=
  hantzscheWendt_noZeroDivisors_of_strictOrderedCommRing ℤ

/-- **Zero-Divisor-Freeness of the Rational Hantzsche–Wendt Group Algebra `ℚ[P]`**. -/
instance hantzscheWendt_rat_noZeroDivisors :
    NoZeroDivisors (MonoidAlgebra ℚ HantzscheWendtGroup) :=
  hantzscheWendt_noZeroDivisors_of_strictOrderedCommRing ℚ

/-- **Kaplansky Idempotent Conjecture on `R[P]`**:
Over every strictly ordered commutative ring `R`, the only idempotents `e² = e` in
`MonoidAlgebra R HantzscheWendtGroup` are `0` and `1`. -/
theorem hantzscheWendt_only_trivial_idempotents
    {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (e : MonoidAlgebra R HantzscheWendtGroup) (he : e * e = e) :
    e = 0 ∨ e = 1 := by
  have : NoZeroDivisors (MonoidAlgebra R HantzscheWendtGroup) :=
    hantzscheWendt_noZeroDivisors_of_strictOrderedCommRing R
  have hprod : e * (e - 1) = 0 := by
    rw [mul_sub, mul_one, he, sub_self]
  rcases mul_eq_zero.mp hprod with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

end TruthMines.KaplanskyZeroDivisorCharZero
