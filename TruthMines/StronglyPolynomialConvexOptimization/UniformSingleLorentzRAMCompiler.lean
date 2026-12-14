module

public import TruthMines.StronglyPolynomialConvexOptimization.UniformLPOptimizationRAMCompiler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Ordered-Field RAM Compiler for Single-Lorentz / Second-Order Cone Feasibility (`Corollary 6.3`)

Compiles any uniform `OrderedFieldRAM.Program` deciding linear inequality feasibility (`pLP`,
`Theorem 1.1`) and any uniform `OrderedFieldRAM.Program` solving monotone linear complementarity
(`pLCP`, `Theorem 6.1`) into a single explicit uniform `OrderedFieldRAM.Program`
(`compileSingleLorentz`) deciding feasibility and constructing an exact primal witness for linear
inequalities together with a single Lorentz / second-order cone constraint
`A x ≤ b ∧ 0 ≤ hᵀ x + h₀ ∧ ‖F x + f₀‖₂² ≤ (hᵀ x + h₀)²` over `ℚ` (with polynomial intermediate
bit-length bounds), over `ℝ`, and over every ordered field `K : Type`:

1. **Call 0 — Zero-RHS Linear Collapse (`lorZeroMatrix`, `lorZeroRHS`, `lorZero_feasible_iff`)**:
   Tests `A x ≤ b ∧ F x + f₀ = 0 ∧ hᵀ x + h₀ = 0` via `pLP`. If feasible, exports `x` (`tag = 0`);
   otherwise every solution must satisfy `0 < hᵀ x + h₀`.
2. **Call 1 — Positive-`s` Augmented Perspective Slice (`lorAugMatrix`, `lorAugRHS`, `lorAugObj`)**:
   Maximizes `s` over `(y, s, u)` satisfying `InClosedLorentzSlice A b h h₀ y s` and
   `u = F y + s • f₀` via `compileLPOptimization`. Either certifies that no `(y, s)` in the slice
   has `0 < s` (`tag = 1`), or constructs `w₁ = (y₁, s₁, u₁)` in the slice with `0 < s₁`.
3. **Call 2 — Diagonal-Hessian Minimum-Norm AVI (`lorDiagG`, `lorAug_avi_must_succeed`)**:
   Minimizes `(1/2) wᵀ lorDiagG w = ‖u‖₂² = lorentzSliceNormSq F f₀ y s` over the nonempty
   augmented slice via `compileAVIFromMonotoneLCP`, obtaining a global minimizer
   `wStar = (yStar, sStar, uStar)` and `vStar = uStar ⬝ᵥ uStar`:
   - `1 < vStar`: infeasible (`tag = 1`).
   - `vStar < 1`: rational convex interpolation (`lorentz_witness_of_interpolate`) between `wStar`
     and `w₁` constructs an exact feasible witness `x` without square roots (`tag = 0`).
   - `vStar = 1`: if `0 < sStar`, exports `yStar / sStar` (`tag = 0`); if `sStar = 0`, proceeds to
     Call 3.
4. **Call 3 — Boundary Unique-Image Linear Optimization (`lorBdryMatrix`, `lorBdryRHS`)**:
   By `lorentz_boundary_unique_image`, maximizes `s` over the slice subject to `u = uStar` via
   `compileLPOptimization`, either constructing `x` (`tag = 0`) or certifying infeasibility
   (`tag = 1`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Finset Matrix TruthMines.Core.Optimization TruthMines.Core.Optimization.OrderedFieldRAM
open TruthMines.Core.Optimization.StructuredRAM
open scoped BigOperators Matrix

/-! ## Section 1: Input Tape Layout and Auxiliary Linear / Quadratic Systems -/

section LorentzAuxiliarySystems

theorem singleLorentzInput_length {K : Type*} {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K) :
    (singleLorentzInput A b F f₀ h h₀).length = m * d + m + k * d + k + d + 1 := by
  simp [singleLorentzInput, lpInput, matrixEntries_length]; omega

theorem singleLorentzInput_getElem?_A {K : Type*} {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    {r j : Nat} (hr : r < m) (hj : j < d) :
    (singleLorentzInput A b F f₀ h h₀)[r * d + j]? = some (A ⟨r, hr⟩ ⟨j, hj⟩) := by
  have hlt_md : r * d + j < m * d := by
    calc
      r * d + j < r * d + d := by omega
      _ = (r + 1) * d := by ring
      _ ≤ m * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hr)
  have hlen_lp : (lpInput A b).length = m * d + m := by simp [lpInput, matrixEntries_length]
  unfold singleLorentzInput
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by omega)]
  unfold lpInput
  rw [List.getElem?_append_left (by rw [matrixEntries_length]; exact hlt_md)]
  exact matrixEntries_getElem? A hr hj

theorem singleLorentzInput_getElem?_b {K : Type*} {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    {r : Nat} (hr : r < m) :
    (singleLorentzInput A b F f₀ h h₀)[m * d + r]? = some (b ⟨r, hr⟩) := by
  have hlen_lp : (lpInput A b).length = m * d + m := by simp [lpInput, matrixEntries_length]
  unfold singleLorentzInput
  rw [List.append_assoc, List.append_assoc, List.append_assoc,
    List.getElem?_append_left (by omega)]
  unfold lpInput
  rw [List.getElem?_append_right (by rw [matrixEntries_length]; omega)]
  simp [matrixEntries_length, hr]

theorem singleLorentzInput_getElem?_F {K : Type*} {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    {r j : Nat} (hr : r < k) (hj : j < d) :
    (singleLorentzInput A b F f₀ h h₀)[(m * d + m) + (r * d + j)]? =
      some (F ⟨r, hr⟩ ⟨j, hj⟩) := by
  have hlt_kd : r * d + j < k * d := by
    calc
      r * d + j < r * d + d := by omega
      _ = (r + 1) * d := by ring
      _ ≤ k * d := Nat.mul_le_mul_right d (Nat.succ_le_of_lt hr)
  have hlen1 : (lpInput A b).length = m * d + m := by simp [lpInput, matrixEntries_length]
  have hlen2 : (lpInput A b ++ matrixEntries F).length = m * d + m + k * d := by
    simp [hlen1, matrixEntries_length]
  unfold singleLorentzInput
  rw [List.append_assoc (lpInput A b ++ matrixEntries F),
    List.append_assoc (lpInput A b ++ matrixEntries F),
    List.getElem?_append_left (by omega),
    List.getElem?_append_right (by omega)]
  have hidx : (m * d + m + (r * d + j)) - (lpInput A b).length = r * d + j := by omega
  rw [hidx]
  exact matrixEntries_getElem? F hr hj

theorem singleLorentzInput_getElem?_f0 {K : Type*} {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    {r : Nat} (hr : r < k) :
    (singleLorentzInput A b F f₀ h h₀)[(m * d + m + k * d) + r]? = some (f₀ ⟨r, hr⟩) := by
  have hlen2 : (lpInput A b ++ matrixEntries F).length = m * d + m + k * d := by
    simp [lpInput, matrixEntries_length]; omega
  have hlen3 : (lpInput A b ++ matrixEntries F ++ List.ofFn f₀).length =
      m * d + m + k * d + k := by rw [List.length_append, hlen2, List.length_ofFn]
  unfold singleLorentzInput
  rw [List.append_assoc (lpInput A b ++ matrixEntries F ++ List.ofFn f₀),
    List.getElem?_append_left (by omega),
    List.getElem?_append_right (by omega)]
  have hidx : (m * d + m + k * d + r) - (lpInput A b ++ matrixEntries F).length = r := by omega
  rw [hidx]
  simp [hr]

theorem singleLorentzInput_getElem?_h {K : Type*} {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    {j : Nat} (hj : j < d) :
    (singleLorentzInput A b F f₀ h h₀)[(m * d + m + k * d + k) + j]? = some (h ⟨j, hj⟩) := by
  have hlen3 : (lpInput A b ++ matrixEntries F ++ List.ofFn f₀).length =
      m * d + m + k * d + k := by simp [lpInput, matrixEntries_length]; omega
  have hlen4 : (lpInput A b ++ matrixEntries F ++ List.ofFn f₀ ++ List.ofFn h).length =
      m * d + m + k * d + k + d := by rw [List.length_append, hlen3, List.length_ofFn]
  unfold singleLorentzInput
  rw [List.getElem?_append_left (by omega),
    List.getElem?_append_right (by omega)]
  have hidx :
      (m * d + m + k * d + k + j) -
        (lpInput A b ++ matrixEntries F ++ List.ofFn f₀).length = j := by omega
  rw [hidx]
  simp [hj]

theorem singleLorentzInput_getElem?_h0 {K : Type*} {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K) :
    (singleLorentzInput A b F f₀ h h₀)[m * d + m + k * d + k + d]? = some h₀ := by
  have hlen4 : (lpInput A b ++ matrixEntries F ++ List.ofFn f₀ ++ List.ofFn h).length =
      m * d + m + k * d + k + d := by simp [lpInput, matrixEntries_length]; omega
  unfold singleLorentzInput
  rw [List.getElem?_append_right (by omega)]
  have hidx :
      (m * d + m + k * d + k + d) -
        (lpInput A b ++ matrixEntries F ++ List.ofFn f₀ ++ List.ofFn h).length = 0 := by omega
  rw [hidx]
  rfl

/-! ### Call 0: Zero-RHS Linear Collapse System (`((m + (k + k)) + 2) × d`) -/

/-- Matrix for Call 0 (`A x ≤ b ∧ F x ≤ -f₀ ∧ -F x ≤ f₀ ∧ hᵀ x ≤ -h₀ ∧ -hᵀ x ≤ h₀`). -/
def lorZeroMatrix {K : Type*} [Neg K] {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (F : Matrix (Fin k) (Fin d) K) (h : Fin d → K) :
    Matrix (Fin ((m + (k + k)) + 2)) (Fin d) K :=
  Matrix.of fun r j =>
    if hr1 : r.val < m then A ⟨r.val, hr1⟩ j
    else if hr2 : r.val < m + k then F ⟨r.val - m, by omega⟩ j
    else if hr3 : r.val < m + (k + k) then -F ⟨r.val - (m + k), by omega⟩ j
    else if r.val < (m + (k + k)) + 1 then h j
    else -h j

/-- RHS for Call 0 (`(b, -f₀, f₀, -h₀, h₀)`). -/
def lorZeroRHS {K : Type*} [Neg K] {m k : Nat}
    (b : Fin m → K) (f₀ : Fin k → K) (h₀ : K) :
    Fin ((m + (k + k)) + 2) → K :=
  fun r =>
    if hr1 : r.val < m then b ⟨r.val, hr1⟩
    else if hr2 : r.val < m + k then -f₀ ⟨r.val - m, by omega⟩
    else if hr3 : r.val < m + (k + k) then f₀ ⟨r.val - (m + k), by omega⟩
    else if r.val < (m + (k + k)) + 1 then -h₀
    else h₀

theorem lorZero_feasible_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m k d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (x : Fin d → K) :
    LPFeasible (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) x ↔
      (SingleLorentzFeasible A b F f₀ h h₀ x ∧ h ⬝ᵥ x + h₀ = 0) := by
  constructor
  · intro hfeas
    have hAx : A *ᵥ x ≤ b := fun i => by
      have hi := hfeas ⟨i.val, by omega⟩
      simpa [lorZeroMatrix, lorZeroRHS, Matrix.mulVec, dotProduct, i.isLt] using hi
    have hFx0 : F *ᵥ x + f₀ = 0 := funext fun i => by
      have h1 := hfeas ⟨m + i.val, by omega⟩
      have h2 := hfeas ⟨m + k + i.val, by omega⟩
      have h1' : (F *ᵥ x) i ≤ -f₀ i := by
        have hlt1 : ¬ (m + i.val < m) := by omega
        have hlt2 : m + i.val < m + k := by omega
        simpa [lorZeroMatrix, lorZeroRHS, Matrix.mulVec, dotProduct, hlt1, hlt2] using h1
      have h2' : -(F *ᵥ x) i ≤ f₀ i := by
        have hlt1 : ¬ (m + k + i.val < m) := by omega
        have hlt2 : ¬ (m + k + i.val < m + k) := by omega
        have hlt3 : m + k + i.val < m + (k + k) := by omega
        have hsub : m + k + i.val - (m + k) = i.val := by omega
        simpa [lorZeroMatrix, lorZeroRHS, Matrix.mulVec, dotProduct, hlt1, hlt2, hlt3, hsub,
          neg_mul, Finset.sum_neg_distrib] using h2
      change (F *ᵥ x) i + f₀ i = 0
      linarith
    have hh0 : h ⬝ᵥ x + h₀ = 0 := by
      have h1 := hfeas ⟨m + (k + k), by omega⟩
      have h2 := hfeas ⟨(m + (k + k)) + 1, by omega⟩
      have h1' : h ⬝ᵥ x ≤ -h₀ := by
        have ha : ¬ (m + (k + k) < m) := by omega
        have hb : ¬ (m + (k + k) < m + k) := by omega
        have hc : ¬ (m + (k + k) < m + (k + k)) := by omega
        have hd : m + (k + k) < (m + (k + k)) + 1 := by omega
        simpa [lorZeroMatrix, lorZeroRHS, Matrix.mulVec, dotProduct, ha, hb, hc, hd] using h1
      have h2' : -(h ⬝ᵥ x) ≤ h₀ := by
        have ha : ¬ ((m + (k + k)) + 1 < m) := by omega
        have hb : ¬ ((m + (k + k)) + 1 < m + k) := by omega
        have hc : ¬ ((m + (k + k)) + 1 < m + (k + k)) := by omega
        have hd : ¬ ((m + (k + k)) + 1 < (m + (k + k)) + 1) := by omega
        simpa [lorZeroMatrix, lorZeroRHS, Matrix.mulVec, dotProduct, ha, hb, hc, hd,
          neg_mul, Finset.sum_neg_distrib] using h2
      linarith
    exact ⟨(lorentz_zero_rhs_iff A b F f₀ h h₀ hh0).mpr ⟨hAx, hFx0⟩, hh0⟩
  · rintro ⟨hlor, hh0⟩
    obtain ⟨hAx, hFx0⟩ := (lorentz_zero_rhs_iff A b F f₀ h h₀ hh0).mp hlor
    intro r
    by_cases hr1 : r.val < m
    · simpa [lorZeroMatrix, lorZeroRHS, Matrix.mulVec, dotProduct, hr1] using hAx ⟨r.val, hr1⟩
    · by_cases hr2 : r.val < m + k
      · have hi := congrFun hFx0 ⟨r.val - m, by omega⟩
        simp only [Pi.add_apply, Pi.zero_apply] at hi
        change (lorZeroMatrix A F h *ᵥ x) r ≤ lorZeroRHS b f₀ h₀ r
        have hrow : (lorZeroMatrix A F h *ᵥ x) r = (F *ᵥ x) ⟨r.val - m, by omega⟩ := by
          simp [lorZeroMatrix, Matrix.mulVec, dotProduct, hr1, hr2]
        have hrhs : lorZeroRHS b f₀ h₀ r = -f₀ ⟨r.val - m, by omega⟩ := by
          simp [lorZeroRHS, hr1, hr2]
        rw [hrow, hrhs]; linarith
      · by_cases hr3 : r.val < m + (k + k)
        · have hi := congrFun hFx0 ⟨r.val - (m + k), by omega⟩
          simp only [Pi.add_apply, Pi.zero_apply] at hi
          change (lorZeroMatrix A F h *ᵥ x) r ≤ lorZeroRHS b f₀ h₀ r
          have hrow : (lorZeroMatrix A F h *ᵥ x) r = -(F *ᵥ x) ⟨r.val - (m + k), by omega⟩ := by
            simp [lorZeroMatrix, Matrix.mulVec, dotProduct, hr1, hr2, hr3,
              neg_mul, Finset.sum_neg_distrib]
          have hrhs : lorZeroRHS b f₀ h₀ r = f₀ ⟨r.val - (m + k), by omega⟩ := by
            simp [lorZeroRHS, hr1, hr2, hr3]
          rw [hrow, hrhs]; linarith
        · by_cases hr4 : r.val < (m + (k + k)) + 1
          · change (lorZeroMatrix A F h *ᵥ x) r ≤ lorZeroRHS b f₀ h₀ r
            have hrow : (lorZeroMatrix A F h *ᵥ x) r = h ⬝ᵥ x := by
              simp only [lorZeroMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
                hr1, hr2, hr3, hr4, ↓reduceDIte, ↓reduceIte]
            have hrhs : lorZeroRHS b f₀ h₀ r = -h₀ := by
              simp only [lorZeroRHS, hr1, hr2, hr3, hr4, ↓reduceDIte, ↓reduceIte]
            rw [hrow, hrhs]; linarith
          · change (lorZeroMatrix A F h *ᵥ x) r ≤ lorZeroRHS b f₀ h₀ r
            have hrow : (lorZeroMatrix A F h *ᵥ x) r = -(h ⬝ᵥ x) := by
              simp only [lorZeroMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply,
                hr1, hr2, hr3, hr4, ↓reduceDIte, ↓reduceIte, neg_mul,
                Finset.sum_neg_distrib]
            have hrhs : lorZeroRHS b f₀ h₀ r = h₀ := by
              simp only [lorZeroRHS, hr1, hr2, hr3, hr4, ↓reduceDIte, ↓reduceIte]
            rw [hrow, hrhs]; linarith

/-! ### Calls 1 & 2: Augmented Perspective Slice (`((m + 3) + (k + k)) × ((d + 1) + k)`) -/

/-- Extract `y : Fin d → K` from `w : Fin ((d + 1) + k) → K`. -/
def augY {K : Type*} {d k : Nat} (w : Fin ((d + 1) + k) → K) : Fin d → K :=
  fun j => w ⟨j.val, by omega⟩

/-- Extract `s : K` from `w : Fin ((d + 1) + k) → K`. -/
def augS {K : Type*} {d k : Nat} (w : Fin ((d + 1) + k) → K) : K :=
  w ⟨d, by omega⟩

/-- Extract `u : Fin k → K` from `w : Fin ((d + 1) + k) → K`. -/
def augU {K : Type*} {d k : Nat} (w : Fin ((d + 1) + k) → K) : Fin k → K :=
  fun i => w ⟨(d + 1) + i.val, by omega⟩

/-- Pack `(y, s, u)` into `Fin ((d + 1) + k) → K`. -/
def packAug {K : Type*} {d k : Nat} (y : Fin d → K) (s : K) (u : Fin k → K) :
    Fin ((d + 1) + k) → K :=
  fun c =>
    if hc1 : c.val < d then y ⟨c.val, hc1⟩
    else if _hc2 : c.val < d + 1 then s
    else u ⟨c.val - (d + 1), by omega⟩

@[simp] theorem augY_packAug {K : Type*} {d k : Nat} (y : Fin d → K) (s : K) (u : Fin k → K) :
    augY (packAug y s u) = y := by
  funext j; simp [augY, packAug, j.isLt]

@[simp] theorem augS_packAug {K : Type*} {d k : Nat} (y : Fin d → K) (s : K) (u : Fin k → K) :
    augS (packAug y s u) = s := by
  simp [augS, packAug]

@[simp] theorem augU_packAug {K : Type*} {d k : Nat} (y : Fin d → K) (s : K) (u : Fin k → K) :
    augU (packAug y s u) = u := by
  funext i
  have h1 : ¬ ((d + 1) + i.val < d) := by omega
  have h2 : ¬ ((d + 1) + i.val < d + 1) := by omega
  simp [augU, packAug, h1, h2]

theorem sum_fin_aug {K : Type*} [AddCommMonoid K] {d k : Nat}
    (g : Fin ((d + 1) + k) → K) :
    (∑ c : Fin ((d + 1) + k), g c) =
      (∑ j : Fin d, g ⟨j.val, by omega⟩) + g ⟨d, by omega⟩ +
        (∑ i : Fin k, g ⟨(d + 1) + i.val, by omega⟩) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_castSucc]
  rfl

/-- Augmented slice matrix on `w = (y, s, u) ∈ K^((d + 1) + k)`:
- `0 ≤ r < m`: `A y - s b ≤ 0`
- `r = m`: `hᵀ y + s h₀ ≤ 1`
- `r = m + 1`: `-hᵀ y - s h₀ ≤ -1`
- `r = m + 2`: `-s ≤ 0`
- `m + 3 ≤ r < m + 3 + k`: `F y + s f₀ - u ≤ 0`
- `m + 3 + k ≤ r < (m + 3) + (k + k)`: `-F y - s f₀ + u ≤ 0`. -/
def lorAugMatrix {K : Type*} [Zero K] [One K] [Neg K] {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K) :
    Matrix (Fin ((m + 3) + (k + k))) (Fin ((d + 1) + k)) K :=
  Matrix.of fun r c =>
    if hr1 : r.val < m then
      if hc1 : c.val < d then A ⟨r.val, hr1⟩ ⟨c.val, hc1⟩
      else if c.val < d + 1 then -b ⟨r.val, hr1⟩
      else 0
    else if r.val < m + 1 then
      if hc1 : c.val < d then h ⟨c.val, hc1⟩
      else if c.val < d + 1 then h₀
      else 0
    else if r.val < m + 2 then
      if hc1 : c.val < d then -h ⟨c.val, hc1⟩
      else if c.val < d + 1 then -h₀
      else 0
    else if _hr4 : r.val < m + 3 then
      if c.val < d then 0
      else if c.val < d + 1 then -1
      else 0
    else if hr5 : r.val < (m + 3) + k then
      if hc1 : c.val < d then F ⟨r.val - (m + 3), by omega⟩ ⟨c.val, hc1⟩
      else if c.val < d + 1 then f₀ ⟨r.val - (m + 3), by omega⟩
      else if c.val - (d + 1) = r.val - (m + 3) then -1
      else 0
    else
      if hc1 : c.val < d then -F ⟨r.val - ((m + 3) + k), by omega⟩ ⟨c.val, hc1⟩
      else if c.val < d + 1 then -f₀ ⟨r.val - ((m + 3) + k), by omega⟩
      else if c.val - (d + 1) = r.val - ((m + 3) + k) then 1
      else 0

/-- RHS of the augmented slice system (`1` at row `m`, `-1` at row `m + 1`, `0` elsewhere). -/
def lorAugRHS {K : Type*} [Zero K] [One K] [Neg K] (m k : Nat) :
    Fin ((m + 3) + (k + k)) → K :=
  fun r =>
    if r.val < m then 0
    else if r.val < m + 1 then 1
    else if r.val < m + 2 then -1
    else 0

/-- Objective vector `(0, ..., 0, 1, 0, ..., 0)` extracting `s = augS w`. -/
def lorAugObj {K : Type*} [Zero K] [One K] (d k : Nat) : Fin ((d + 1) + k) → K :=
  fun c =>
    if c.val < d then 0
    else if c.val < d + 1 then 1
    else 0

/-- Diagonal quadratic Hessian `diag(0_{d+1}, 2 I_k)` on `w = (y, s, u)`. -/
def lorDiagG {K : Type*} [OfNat K 2] [Zero K] (d k : Nat) :
    Matrix (Fin ((d + 1) + k)) (Fin ((d + 1) + k)) K :=
  Matrix.of fun r c =>
    if r.val < d + 1 then 0
    else if r.val = c.val then (2 : K)
    else 0

theorem lorAugObj_dot {K : Type*} [Semiring K] {d k : Nat} (w : Fin ((d + 1) + k) → K) :
    lorAugObj d k ⬝ᵥ w = augS w := by
  unfold dotProduct
  rw [sum_fin_aug]
  have h1 : (∑ j : Fin d, lorAugObj (K := K) d k ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp [lorAugObj, j.isLt]
  have h2 : lorAugObj (K := K) d k ⟨d, by omega⟩ * w ⟨d, by omega⟩ = augS w := by
    simp [lorAugObj, augS]
  have h3 : (∑ i : Fin k,
      lorAugObj (K := K) d k ⟨(d + 1) + i.val, by omega⟩ * w ⟨(d + 1) + i.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have ha : ¬ ((d + 1) + i.val < d) := by omega
    have hb : ¬ ((d + 1) + i.val < d + 1) := by omega
    simp [lorAugObj, ha, hb]
  rw [h1, h2, h3, zero_add, add_zero]

theorem lorAugMatrix_mulVec_row0 {K : Type*} [CommRing K] {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (w : Fin ((d + 1) + k) → K) {r : Nat} (hr : r < m) :
    (lorAugMatrix A b F f₀ h h₀ *ᵥ w) ⟨r, by omega⟩ =
      (A *ᵥ augY w) ⟨r, hr⟩ - augS w * b ⟨r, hr⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_aug]
  have h1 : (∑ j : Fin d,
      lorAugMatrix A b F f₀ h h₀ ⟨r, by omega⟩ ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩) =
      (A *ᵥ augY w) ⟨r, hr⟩ := by
    simp only [lorAugMatrix, Matrix.of_apply, hr, ↓reduceDIte, Matrix.mulVec, dotProduct, augY]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.isLt, ↓reduceDIte]
  have h2 : lorAugMatrix A b F f₀ h h₀ ⟨r, by omega⟩ ⟨d, by omega⟩ * w ⟨d, by omega⟩ =
      -(b ⟨r, hr⟩ * augS w) := by
    have hc1 : ¬ (d < d) := Nat.lt_irrefl d
    have hc2 : d < d + 1 := Nat.lt_succ_self d
    simp only [lorAugMatrix, Matrix.of_apply, hr, hc1, hc2, ↓reduceDIte, ↓reduceIte, augS,
      neg_mul]
  have h3 : (∑ i : Fin k,
      lorAugMatrix A b F f₀ h h₀ ⟨r, by omega⟩ ⟨(d + 1) + i.val, by omega⟩ *
        w ⟨(d + 1) + i.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have ha : ¬ ((d + 1) + i.val < d) := by omega
    have hb : ¬ ((d + 1) + i.val < d + 1) := by omega
    simp only [lorAugMatrix, Matrix.of_apply, hr, ha, hb, ↓reduceDIte, ↓reduceIte, zero_mul]
  rw [h1, h2, h3]
  dsimp [Matrix.mulVec, dotProduct]
  ring

theorem lorAugMatrix_mulVec_rowM {K : Type*} [CommRing K] {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (w : Fin ((d + 1) + k) → K) :
    (lorAugMatrix A b F f₀ h h₀ *ᵥ w) ⟨m, by omega⟩ = h ⬝ᵥ augY w + augS w * h₀ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_aug]
  have hr1 : ¬ (m < m) := Nat.lt_irrefl m
  have hr2 : m < m + 1 := Nat.lt_succ_self m
  have h1 : (∑ j : Fin d,
      lorAugMatrix A b F f₀ h h₀ ⟨m, by omega⟩ ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩) =
      h ⬝ᵥ augY w := by
    simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, ↓reduceDIte, ↓reduceIte, dotProduct, augY]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.isLt, ↓reduceDIte]
  have h2 : lorAugMatrix A b F f₀ h h₀ ⟨m, by omega⟩ ⟨d, by omega⟩ * w ⟨d, by omega⟩ =
      h₀ * augS w := by
    have hc1 : ¬ (d < d) := Nat.lt_irrefl d
    have hc2 : d < d + 1 := Nat.lt_succ_self d
    simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hc1, hc2, ↓reduceDIte, ↓reduceIte, augS]
  have h3 : (∑ i : Fin k,
      lorAugMatrix A b F f₀ h h₀ ⟨m, by omega⟩ ⟨(d + 1) + i.val, by omega⟩ *
        w ⟨(d + 1) + i.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have ha : ¬ ((d + 1) + i.val < d) := by omega
    have hb : ¬ ((d + 1) + i.val < d + 1) := by omega
    simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, ha, hb, ↓reduceDIte, ↓reduceIte, zero_mul]
  rw [h1, h2, h3]
  dsimp [Matrix.mulVec, dotProduct]
  ring

theorem lorAugMatrix_mulVec_rowM1 {K : Type*} [CommRing K] {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (w : Fin ((d + 1) + k) → K) :
    (lorAugMatrix A b F f₀ h h₀ *ᵥ w) ⟨m + 1, by omega⟩ = -(h ⬝ᵥ augY w + augS w * h₀) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_aug]
  have ha : ¬ (m + 1 < m) := by omega
  have hb : ¬ (m + 1 < m + 1) := by omega
  have hc : m + 1 < m + 2 := by omega
  have h1 : (∑ j : Fin d,
      lorAugMatrix A b F f₀ h h₀ ⟨m + 1, by omega⟩ ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩) =
      -(h ⬝ᵥ augY w) := by
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, ↓reduceDIte, ↓reduceIte, dotProduct,
      augY, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.isLt, ↓reduceDIte, neg_mul]
  have h2 : lorAugMatrix A b F f₀ h h₀ ⟨m + 1, by omega⟩ ⟨d, by omega⟩ * w ⟨d, by omega⟩ =
      -(h₀ * augS w) := by
    have hc1 : ¬ (d < d) := Nat.lt_irrefl d
    have hc2 : d < d + 1 := Nat.lt_succ_self d
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hc1, hc2, ↓reduceDIte, ↓reduceIte,
      augS, neg_mul]
  have h3 : (∑ i : Fin k,
      lorAugMatrix A b F f₀ h h₀ ⟨m + 1, by omega⟩ ⟨(d + 1) + i.val, by omega⟩ *
        w ⟨(d + 1) + i.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hd1 : ¬ ((d + 1) + i.val < d) := by omega
    have hd2 : ¬ ((d + 1) + i.val < d + 1) := by omega
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd1, hd2, ↓reduceDIte, ↓reduceIte,
      zero_mul]
  rw [h1, h2, h3]
  dsimp [Matrix.mulVec, dotProduct]
  ring

theorem lorAugMatrix_mulVec_rowM2 {K : Type*} [CommRing K] {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (w : Fin ((d + 1) + k) → K) :
    (lorAugMatrix A b F f₀ h h₀ *ᵥ w) ⟨m + 2, by omega⟩ = -augS w := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_aug]
  have ha : ¬ (m + 2 < m) := by omega
  have hb : ¬ (m + 2 < m + 1) := by omega
  have hc : ¬ (m + 2 < m + 2) := by omega
  have hd : m + 2 < m + 3 := by omega
  have h1 : (∑ j : Fin d,
      lorAugMatrix A b F f₀ h h₀ ⟨m + 2, by omega⟩ ⟨j.val, by omega⟩ * w ⟨j.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, j.isLt, ↓reduceDIte, ↓reduceIte,
      zero_mul]
  have h2 : lorAugMatrix A b F f₀ h h₀ ⟨m + 2, by omega⟩ ⟨d, by omega⟩ * w ⟨d, by omega⟩ =
      -augS w := by
    have hc1 : ¬ (d < d) := Nat.lt_irrefl d
    have hc2 : d < d + 1 := Nat.lt_succ_self d
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, hc1, hc2, ↓reduceDIte, ↓reduceIte,
      augS, neg_one_mul]
  have h3 : (∑ i : Fin k,
      lorAugMatrix A b F f₀ h h₀ ⟨m + 2, by omega⟩ ⟨(d + 1) + i.val, by omega⟩ *
        w ⟨(d + 1) + i.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hd1 : ¬ ((d + 1) + i.val < d) := by omega
    have hd2 : ¬ ((d + 1) + i.val < d + 1) := by omega
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, hd1, hd2, ↓reduceDIte, ↓reduceIte,
      zero_mul]
  rw [h1, h2, h3]
  ring

theorem lorAugMatrix_mulVec_rowFPos {K : Type*} [CommRing K] {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (w : Fin ((d + 1) + k) → K) {r : Nat} (hr : r < k) :
    (lorAugMatrix A b F f₀ h h₀ *ᵥ w) ⟨(m + 3) + r, by omega⟩ =
      (F *ᵥ augY w) ⟨r, hr⟩ + augS w * f₀ ⟨r, hr⟩ - augU w ⟨r, hr⟩ := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_aug]
  have ha : ¬ ((m + 3) + r < m) := by omega
  have hb : ¬ ((m + 3) + r < m + 1) := by omega
  have hc : ¬ ((m + 3) + r < m + 2) := by omega
  have hd : ¬ ((m + 3) + r < m + 3) := by omega
  have he : (m + 3) + r < (m + 3) + k := by omega
  have hsub : (m + 3) + r - (m + 3) = r := by omega
  have h1 : (∑ j : Fin d,
      lorAugMatrix A b F f₀ h h₀ ⟨(m + 3) + r, by omega⟩ ⟨j.val, by omega⟩ *
        w ⟨j.val, by omega⟩) = (F *ᵥ augY w) ⟨r, hr⟩ := by
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, he, hsub, ↓reduceDIte, ↓reduceIte,
      Matrix.mulVec, dotProduct, augY]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.isLt, ↓reduceDIte]
  have h2 : lorAugMatrix A b F f₀ h h₀ ⟨(m + 3) + r, by omega⟩ ⟨d, by omega⟩ * w ⟨d, by omega⟩ =
      f₀ ⟨r, hr⟩ * augS w := by
    have hc1 : ¬ (d < d) := Nat.lt_irrefl d
    have hc2 : d < d + 1 := Nat.lt_succ_self d
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, he, hsub, hc1, hc2, ↓reduceDIte,
      ↓reduceIte, augS]
  have h3 : (∑ i : Fin k,
      lorAugMatrix A b F f₀ h h₀ ⟨(m + 3) + r, by omega⟩ ⟨(d + 1) + i.val, by omega⟩ *
        w ⟨(d + 1) + i.val, by omega⟩) = -augU w ⟨r, hr⟩ := by
    have hterm : ∀ i : Fin k,
        lorAugMatrix A b F f₀ h h₀ ⟨(m + 3) + r, by omega⟩ ⟨(d + 1) + i.val, by omega⟩ *
          w ⟨(d + 1) + i.val, by omega⟩ =
          if i = ⟨r, hr⟩ then -augU w ⟨r, hr⟩ else 0 := fun i => by
      have hd1 : ¬ ((d + 1) + i.val < d) := by omega
      have hd2 : ¬ ((d + 1) + i.val < d + 1) := by omega
      have hcs : (d + 1) + i.val - (d + 1) = i.val := by omega
      by_cases hi : i.val = r
      · have hieq : i = ⟨r, hr⟩ := Fin.ext hi
        subst hieq
        simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, he, hsub, hd1, hd2, hcs,
          ↓reduceDIte, ↓reduceIte, augU, neg_one_mul]
      · have hine : i ≠ ⟨r, hr⟩ := fun h => hi (congrArg Fin.val h)
        simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, he, hsub, hd1, hd2, hcs,
          hi, hine, ↓reduceDIte, ↓reduceIte, zero_mul]
    simp [hterm]
  rw [h1, h2, h3]
  dsimp [Matrix.mulVec, dotProduct]
  ring

theorem lorAugMatrix_mulVec_rowFNeg {K : Type*} [CommRing K] {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (w : Fin ((d + 1) + k) → K) {r : Nat} (hr : r < k) :
    (lorAugMatrix A b F f₀ h h₀ *ᵥ w) ⟨((m + 3) + k) + r, by omega⟩ =
      -((F *ᵥ augY w) ⟨r, hr⟩ + augS w * f₀ ⟨r, hr⟩ - augU w ⟨r, hr⟩) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_fin_aug]
  have ha : ¬ (((m + 3) + k) + r < m) := by omega
  have hb : ¬ (((m + 3) + k) + r < m + 1) := by omega
  have hc : ¬ (((m + 3) + k) + r < m + 2) := by omega
  have hd : ¬ (((m + 3) + k) + r < m + 3) := by omega
  have he : ¬ (((m + 3) + k) + r < (m + 3) + k) := by omega
  have hsub : ((m + 3) + k) + r - ((m + 3) + k) = r := by omega
  have h1 : (∑ j : Fin d,
      lorAugMatrix A b F f₀ h h₀ ⟨((m + 3) + k) + r, by omega⟩ ⟨j.val, by omega⟩ *
        w ⟨j.val, by omega⟩) = -(F *ᵥ augY w) ⟨r, hr⟩ := by
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, he, hsub, ↓reduceDIte, ↓reduceIte,
      Matrix.mulVec, dotProduct, augY, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.isLt, ↓reduceDIte, neg_mul]
  have h2 :
      lorAugMatrix A b F f₀ h h₀ ⟨((m + 3) + k) + r, by omega⟩ ⟨d, by omega⟩ * w ⟨d, by omega⟩ =
        -(f₀ ⟨r, hr⟩ * augS w) := by
    have hc1 : ¬ (d < d) := Nat.lt_irrefl d
    have hc2 : d < d + 1 := Nat.lt_succ_self d
    simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, he, hsub, hc1, hc2, ↓reduceDIte,
      ↓reduceIte, augS, neg_mul]
  have h3 : (∑ i : Fin k,
      lorAugMatrix A b F f₀ h h₀ ⟨((m + 3) + k) + r, by omega⟩ ⟨(d + 1) + i.val, by omega⟩ *
        w ⟨(d + 1) + i.val, by omega⟩) = augU w ⟨r, hr⟩ := by
    have hterm : ∀ i : Fin k,
        lorAugMatrix A b F f₀ h h₀ ⟨((m + 3) + k) + r, by omega⟩ ⟨(d + 1) + i.val, by omega⟩ *
          w ⟨(d + 1) + i.val, by omega⟩ =
          if i = ⟨r, hr⟩ then augU w ⟨r, hr⟩ else 0 := fun i => by
      have hd1 : ¬ ((d + 1) + i.val < d) := by omega
      have hd2 : ¬ ((d + 1) + i.val < d + 1) := by omega
      have hcs : (d + 1) + i.val - (d + 1) = i.val := by omega
      by_cases hi : i.val = r
      · have hieq : i = ⟨r, hr⟩ := Fin.ext hi
        subst hieq
        simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, he, hsub, hd1, hd2, hcs,
          ↓reduceDIte, ↓reduceIte, augU, one_mul]
      · have hine : i ≠ ⟨r, hr⟩ := fun h => hi (congrArg Fin.val h)
        simp only [lorAugMatrix, Matrix.of_apply, ha, hb, hc, hd, he, hsub, hd1, hd2, hcs,
          hi, hine, ↓reduceDIte, ↓reduceIte, zero_mul]
    simp [hterm]
  rw [h1, h2, h3]
  dsimp [Matrix.mulVec, dotProduct]
  ring

theorem lorAug_feasible_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m k d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (w : Fin ((d + 1) + k) → K) :
    LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) w ↔
      (InClosedLorentzSlice A b h h₀ (augY w) (augS w) ∧
        augU w = F *ᵥ augY w + augS w • f₀) := by
  constructor
  · intro hfeas
    have hs : 0 ≤ augS w := by
      have hm2 := hfeas ⟨m + 2, by omega⟩
      rw [lorAugMatrix_mulVec_rowM2] at hm2
      have hrhs : lorAugRHS (K := K) m k ⟨m + 2, by omega⟩ = 0 := by
        have h1 : ¬ (m + 2 < m) := by omega
        have h2 : ¬ (m + 2 < m + 1) := by omega
        have h3 : ¬ (m + 2 < m + 2) := by omega
        simp only [lorAugRHS, h1, h2, h3, ↓reduceIte]
      rw [hrhs] at hm2; linarith
    have hAy : A *ᵥ augY w ≤ augS w • b := fun i => by
      have hi := hfeas ⟨i.val, by omega⟩
      rw [lorAugMatrix_mulVec_row0 A b F f₀ h h₀ w i.isLt] at hi
      have hrhs : lorAugRHS (K := K) m k ⟨i.val, by omega⟩ = 0 := by
        simp only [lorAugRHS, i.isLt, ↓reduceIte]
      rw [hrhs] at hi
      change (A *ᵥ augY w) i ≤ augS w * b i
      linarith
    have hh1 : h ⬝ᵥ augY w + augS w * h₀ = 1 := by
      have ha := hfeas ⟨m, by omega⟩
      have hb := hfeas ⟨m + 1, by omega⟩
      rw [lorAugMatrix_mulVec_rowM] at ha
      rw [lorAugMatrix_mulVec_rowM1] at hb
      have hra : lorAugRHS (K := K) m k ⟨m, by omega⟩ = 1 := by
        have h1 : ¬ (m < m) := Nat.lt_irrefl m
        have h2 : m < m + 1 := Nat.lt_succ_self m
        simp only [lorAugRHS, h1, h2, ↓reduceIte]
      have hrb : lorAugRHS (K := K) m k ⟨m + 1, by omega⟩ = -1 := by
        have h1 : ¬ (m + 1 < m) := by omega
        have h2 : ¬ (m + 1 < m + 1) := by omega
        have h3 : m + 1 < m + 2 := by omega
        simp only [lorAugRHS, h1, h2, h3, ↓reduceIte]
      rw [hra] at ha; rw [hrb] at hb; linarith
    have hu : augU w = F *ᵥ augY w + augS w • f₀ := funext fun i => by
      have ha := hfeas ⟨(m + 3) + i.val, by omega⟩
      have hb := hfeas ⟨((m + 3) + k) + i.val, by omega⟩
      rw [lorAugMatrix_mulVec_rowFPos A b F f₀ h h₀ w i.isLt] at ha
      rw [lorAugMatrix_mulVec_rowFNeg A b F f₀ h h₀ w i.isLt] at hb
      have hra : lorAugRHS (K := K) m k ⟨(m + 3) + i.val, by omega⟩ = 0 := by
        have h1 : ¬ ((m + 3) + i.val < m) := by omega
        have h2 : ¬ ((m + 3) + i.val < m + 1) := by omega
        have h3 : ¬ ((m + 3) + i.val < m + 2) := by omega
        simp only [lorAugRHS, h1, h2, h3, ↓reduceIte]
      have hrb : lorAugRHS (K := K) m k ⟨((m + 3) + k) + i.val, by omega⟩ = 0 := by
        have h1 : ¬ (((m + 3) + k) + i.val < m) := by omega
        have h2 : ¬ (((m + 3) + k) + i.val < m + 1) := by omega
        have h3 : ¬ (((m + 3) + k) + i.val < m + 2) := by omega
        simp only [lorAugRHS, h1, h2, h3, ↓reduceIte]
      rw [hra] at ha; rw [hrb] at hb
      change augU w i = (F *ᵥ augY w) i + augS w * f₀ i
      linarith
    exact ⟨⟨hs, hAy, hh1⟩, hu⟩
  · rintro ⟨⟨hs, hAy, hh1⟩, hu⟩
    intro r
    by_cases hr1 : r.val < m
    · have heq : r = ⟨r.val, r.isLt⟩ := rfl
      rw [heq, lorAugMatrix_mulVec_row0 A b F f₀ h h₀ w hr1]
      have hrhs : lorAugRHS (K := K) m k r = 0 := by simp only [lorAugRHS, hr1, ↓reduceIte]
      rw [hrhs]
      have hi := hAy ⟨r.val, hr1⟩
      change (A *ᵥ augY w) ⟨r.val, hr1⟩ ≤ augS w * b ⟨r.val, hr1⟩ at hi
      linarith
    · by_cases hr2 : r.val < m + 1
      · have hrm : r = ⟨m, by omega⟩ := Fin.ext (by simp; omega)
        rw [hrm, lorAugMatrix_mulVec_rowM]
        have hrhs : lorAugRHS (K := K) m k ⟨m, by omega⟩ = 1 := by
          have h1 : ¬ (m < m) := Nat.lt_irrefl m
          have h2 : m < m + 1 := Nat.lt_succ_self m
          simp only [lorAugRHS, h1, h2, ↓reduceIte]
        rw [hrhs]; linarith
      · by_cases hr3 : r.val < m + 2
        · have hrm : r = ⟨m + 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hrm, lorAugMatrix_mulVec_rowM1]
          have hrhs : lorAugRHS (K := K) m k ⟨m + 1, by omega⟩ = -1 := by
            have h1 : ¬ (m + 1 < m) := by omega
            have h2 : ¬ (m + 1 < m + 1) := by omega
            have h3 : m + 1 < m + 2 := by omega
            simp only [lorAugRHS, h1, h2, h3, ↓reduceIte]
          rw [hrhs]; linarith
        · by_cases hr4 : r.val < m + 3
          · have hrm : r = ⟨m + 2, by omega⟩ := Fin.ext (by simp; omega)
            rw [hrm, lorAugMatrix_mulVec_rowM2]
            have hrhs : lorAugRHS (K := K) m k ⟨m + 2, by omega⟩ = 0 := by
              have h1 : ¬ (m + 2 < m) := by omega
              have h2 : ¬ (m + 2 < m + 1) := by omega
              have h3 : ¬ (m + 2 < m + 2) := by omega
              simp only [lorAugRHS, h1, h2, h3, ↓reduceIte]
            rw [hrhs]; linarith
          · by_cases hr5 : r.val < (m + 3) + k
            · let i := r.val - (m + 3)
              have hi : i < k := by omega
              have hrm : r = ⟨(m + 3) + i, by omega⟩ := Fin.ext (by simp [i]; omega)
              rw [hrm, lorAugMatrix_mulVec_rowFPos A b F f₀ h h₀ w hi]
              have hrhs : lorAugRHS (K := K) m k ⟨(m + 3) + i, by omega⟩ = 0 := by
                have h1 : ¬ ((m + 3) + i < m) := by omega
                have h2 : ¬ ((m + 3) + i < m + 1) := by omega
                have h3 : ¬ ((m + 3) + i < m + 2) := by omega
                simp only [lorAugRHS, h1, h2, h3, ↓reduceIte]
              rw [hrhs]
              have hui := congrFun hu ⟨i, hi⟩
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hui
              linarith
            · let i := r.val - ((m + 3) + k)
              have hi : i < k := by omega
              have hrm : r = ⟨((m + 3) + k) + i, by omega⟩ := Fin.ext (by simp [i]; omega)
              rw [hrm, lorAugMatrix_mulVec_rowFNeg A b F f₀ h h₀ w hi]
              have hrhs : lorAugRHS (K := K) m k ⟨((m + 3) + k) + i, by omega⟩ = 0 := by
                have h1 : ¬ (((m + 3) + k) + i < m) := by omega
                have h2 : ¬ (((m + 3) + k) + i < m + 1) := by omega
                have h3 : ¬ (((m + 3) + k) + i < m + 2) := by omega
                simp only [lorAugRHS, h1, h2, h3, ↓reduceIte]
              rw [hrhs]
              have hui := congrFun hu ⟨i, hi⟩
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hui
              linarith

theorem lorAug_ray_step {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m k d : Nat} {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {w₀ v : Fin ((d + 1) + k) → K}
    (hw₀ : LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) w₀)
    (hAv : lorAugMatrix A b F f₀ h h₀ *ᵥ v ≤ 0)
    (hcv : lorAugObj d k ⬝ᵥ v = 1) :
    LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (w₀ + v) ∧
      0 < augS (w₀ + v) := by
  have hfeas : LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (w₀ + v) := by
    intro r
    rw [Matrix.mulVec_add]
    have h1 := hw₀ r
    have h2 := hAv r
    simp only [Pi.add_apply, Pi.zero_apply] at h2 ⊢
    linarith
  have hs0 : 0 ≤ augS w₀ := ((lorAug_feasible_iff A b F f₀ h h₀ w₀).mp hw₀).1.1
  have hsv : augS v = 1 := by rw [← lorAugObj_dot, hcv]
  have hs_sum : augS (w₀ + v) = augS w₀ + augS v := rfl
  exact ⟨hfeas, by linarith⟩

theorem lorDiagG_isSymm {K : Type*} [Ring K] (d k : Nat) :
    (lorDiagG (K := K) d k).IsSymm := by
  ext r c
  simp only [Matrix.transpose_apply, lorDiagG, Matrix.of_apply]
  by_cases heq : c.val = r.val
  · have hrc : r = c := Fin.ext heq.symm
    subst hrc; rfl
  · have hne : r.val ≠ c.val := fun h => heq h.symm
    simp [heq, hne]

theorem lorDiagG_quadForm {K : Type*} [CommRing K] (d k : Nat) (w : Fin ((d + 1) + k) → K) :
    w ⬝ᵥ (lorDiagG d k *ᵥ w) = (2 : K) * (augU w ⬝ᵥ augU w) := by
  unfold dotProduct
  rw [sum_fin_aug]
  have h1 : (∑ j : Fin d,
      w ⟨j.val, by omega⟩ * (lorDiagG d k *ᵥ w) ⟨j.val, by omega⟩) = 0 := by
    refine Finset.sum_eq_zero fun j _ => ?_
    have hj : (lorDiagG d k *ᵥ w) ⟨j.val, by omega⟩ = 0 := by
      have hlt : j.val < d + 1 := by omega
      simp only [Matrix.mulVec, dotProduct, lorDiagG, Matrix.of_apply, hlt, ↓reduceIte, zero_mul,
        Finset.sum_const_zero]
    rw [hj, mul_zero]
  have h2 : w ⟨d, by omega⟩ * (lorDiagG d k *ᵥ w) ⟨d, by omega⟩ = 0 := by
    have hd : (lorDiagG d k *ᵥ w) ⟨d, by omega⟩ = 0 := by
      have hlt : d < d + 1 := Nat.lt_succ_self d
      simp only [Matrix.mulVec, dotProduct, lorDiagG, Matrix.of_apply, hlt, ↓reduceIte, zero_mul,
        Finset.sum_const_zero]
    rw [hd, mul_zero]
  have h3 : (∑ i : Fin k,
      w ⟨(d + 1) + i.val, by omega⟩ * (lorDiagG d k *ᵥ w) ⟨(d + 1) + i.val, by omega⟩) =
      (2 : K) * ∑ i : Fin k, augU w i * augU w i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi_mul : (lorDiagG d k *ᵥ w) ⟨(d + 1) + i.val, by omega⟩ = (2 : K) * augU w i := by
      simp only [Matrix.mulVec, dotProduct]
      rw [sum_fin_aug]
      have ha : ¬ ((d + 1) + i.val < d + 1) := by omega
      have hs1 : (∑ j : Fin d,
          lorDiagG (K := K) d k ⟨(d + 1) + i.val, by omega⟩ ⟨j.val, by omega⟩ *
            w ⟨j.val, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hne : (d + 1) + i.val ≠ j.val := by omega
          simp only [lorDiagG, Matrix.of_apply, ha, hne, ↓reduceIte, zero_mul]
      have hs2 : lorDiagG (K := K) d k ⟨(d + 1) + i.val, by omega⟩ ⟨d, by omega⟩ *
          w ⟨d, by omega⟩ = 0 := by
        have hne : (d + 1) + i.val ≠ d := by omega
        simp only [lorDiagG, Matrix.of_apply, ha, hne, ↓reduceIte, zero_mul]
      have hs3 : (∑ l : Fin k,
          lorDiagG (K := K) d k ⟨(d + 1) + i.val, by omega⟩ ⟨(d + 1) + l.val, by omega⟩ *
            w ⟨(d + 1) + l.val, by omega⟩) = (2 : K) * augU w i := by
        have hterm : ∀ l : Fin k,
            lorDiagG (K := K) d k ⟨(d + 1) + i.val, by omega⟩ ⟨(d + 1) + l.val, by omega⟩ *
              w ⟨(d + 1) + l.val, by omega⟩ =
              if l = i then (2 : K) * augU w i else 0 := fun l => by
          by_cases hl : l = i
          · subst hl
            simp only [lorDiagG, Matrix.of_apply, ha, ↓reduceIte, augU]
          · have hne : (d + 1) + i.val ≠ (d + 1) + l.val := fun h =>
              hl (Fin.ext (by omega : l.val = i.val))
            simp only [lorDiagG, Matrix.of_apply, ha, hne, hl, ↓reduceIte, zero_mul]
        simp [hterm]
      rw [hs1, hs2, hs3, zero_add, zero_add]
    rw [hi_mul]
    change augU w i * (2 * augU w i) = 2 * (augU w i * augU w i)
    ring
  rw [h1, h2, h3, zero_add, zero_add]

theorem lorDiagG_isMonotone {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d k : Nat) : IsMonotoneMatrix (lorDiagG (K := K) d k) := by
  intro w
  rw [lorDiagG_quadForm]
  exact mul_nonneg zero_le_two (Finset.sum_nonneg fun i _ => mul_self_nonneg _)

theorem qpObjective_lorDiagG {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (d k : Nat) (w : Fin ((d + 1) + k) → K) :
    qpObjective (lorDiagG (K := K) d k) 0 w = augU w ⬝ᵥ augU w := by
  unfold qpObjective
  rw [lorDiagG_quadForm, zero_dotProduct, add_zero]
  have h2ne : (2 : K) ≠ 0 := two_ne_zero
  field_simp [h2ne]

theorem lorAug_avi_must_succeed {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m k d : Nat} {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {w₁ : Fin ((d + 1) + k) → K}
    (hw₁ : LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) w₁)
    {st : State K}
    (hout : AffineVIOutput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0 st) :
    st.output = some 0 ∧
      let wStar := readVector st 0 ((d + 1) + k)
      InClosedLorentzSlice A b h h₀ (augY wStar) (augS wStar) ∧
        augU wStar = F *ᵥ augY wStar + augS wStar • f₀ ∧
        (∀ y' s', InClosedLorentzSlice A b h h₀ y' s' →
          lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) ≤ lorentzSliceNormSq F f₀ y' s') := by
  have hno_ray : ¬ ∃ dir, IsQPRecessionRay (lorAugMatrix A b F f₀ h h₀) (lorDiagG d k) 0 dir := by
    rintro ⟨dir, _, _, hneg⟩
    rw [zero_dotProduct] at hneg
    exact lt_irrefl 0 hneg
  have hno_cert :=
    (aviBlockLCP_no_certificate_of_feasible_no_recessionRay
      (lorDiagG_isSymm d k) (lorDiagG_isMonotone d k) hw₁ hno_ray).1
  rcases hout with ⟨hout0, hkkt⟩ | ⟨_, hcert⟩
  · refine ⟨hout0, ?_⟩
    let wStar := readVector st 0 ((d + 1) + k)
    obtain ⟨hwStar_feas, hopt⟩ :=
      (convexQP_optimal_iff_exists_kkt
        (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k)
        (lorDiagG_isSymm d k) (lorDiagG_isMonotone d k) 0 wStar).mpr ⟨_, hkkt⟩
    obtain ⟨hStar_slice, hStar_u⟩ := (lorAug_feasible_iff A b F f₀ h h₀ wStar).mp hwStar_feas
    refine ⟨hStar_slice, hStar_u, fun y' s' hslice' => ?_⟩
    let w' := packAug y' s' (F *ᵥ y' + s' • f₀)
    have hw'_feas : LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) w' := by
      rw [lorAug_feasible_iff, augY_packAug, augS_packAug, augU_packAug]
      exact ⟨hslice', rfl⟩
    have hle := hopt w' hw'_feas
    rw [qpObjective_lorDiagG, qpObjective_lorDiagG, augU_packAug, hStar_u] at hle
    exact hle
  · exact False.elim (hno_cert ⟨_, hcert⟩)

/-! ### Call 3: Boundary Unique-Image System (`(((m + 3) + (k + k)) + (k + k)) × ((d + 1) + k)`) -/

/-- Matrix for Call 3: appends `u ≤ uStar` and `-u ≤ -uStar` (`2k` rows) to `lorAugMatrix`. -/
def lorBdryMatrix {K : Type*} [Zero K] [One K] [Neg K] {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K) :
    Matrix (Fin (((m + 3) + (k + k)) + (k + k))) (Fin ((d + 1) + k)) K :=
  Matrix.of fun r c =>
    if hr0 : r.val < (m + 3) + (k + k) then
      lorAugMatrix A b F f₀ h h₀ ⟨r.val, hr0⟩ c
    else if r.val < ((m + 3) + (k + k)) + k then
      if c.val < d + 1 then 0
      else if c.val - (d + 1) = r.val - ((m + 3) + (k + k)) then 1
      else 0
    else
      if c.val < d + 1 then 0
      else if c.val - (d + 1) = r.val - (((m + 3) + (k + k)) + k) then -1
      else 0

/-- RHS for Call 3: `lorAugRHS` followed by `uStar` and `-uStar`. -/
def lorBdryRHS {K : Type*} [Zero K] [One K] [Neg K] {m k : Nat} (uStar : Fin k → K) :
    Fin (((m + 3) + (k + k)) + (k + k)) → K :=
  fun r =>
    if hr0 : r.val < (m + 3) + (k + k) then
      lorAugRHS m k ⟨r.val, hr0⟩
    else if hr1 : r.val < ((m + 3) + (k + k)) + k then
      uStar ⟨r.val - ((m + 3) + (k + k)), by omega⟩
    else
      -uStar ⟨r.val - (((m + 3) + (k + k)) + k), by omega⟩

theorem lorBdry_feasible_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m k d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (uStar : Fin k → K) (w : Fin ((d + 1) + k) → K) :
    LPFeasible (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS uStar) w ↔
      (InClosedLorentzSlice A b h h₀ (augY w) (augS w) ∧
        augU w = F *ᵥ augY w + augS w • f₀ ∧
        augU w = uStar) := by
  let M_aug := (m + 3) + (k + k)
  have hrow_pos (i : Fin k) :
      (lorBdryMatrix A b F f₀ h h₀ *ᵥ w) ⟨M_aug + i.val, by omega⟩ = augU w i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_aug]
    have ha : ¬ (M_aug + i.val < M_aug) := by omega
    have hb : M_aug + i.val < M_aug + k := by omega
    have hsub : M_aug + i.val - M_aug = i.val := by omega
    have h1 : (∑ j : Fin d,
        lorBdryMatrix A b F f₀ h h₀ ⟨M_aug + i.val, by omega⟩ ⟨j.val, by omega⟩ *
          w ⟨j.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hj1 : j.val < d + 1 := by omega
        simp only [lorBdryMatrix, Matrix.of_apply, M_aug, ha, hb, hj1, ↓reduceDIte, ↓reduceIte,
          zero_mul]
    have h2 : lorBdryMatrix A b F f₀ h h₀ ⟨M_aug + i.val, by omega⟩ ⟨d, by omega⟩ *
        w ⟨d, by omega⟩ = 0 := by
      have hd_lt : d < d + 1 := Nat.lt_succ_self d
      simp only [lorBdryMatrix, Matrix.of_apply, M_aug, ha, hb, hd_lt, ↓reduceDIte, ↓reduceIte,
        zero_mul]
    have h3 : (∑ l : Fin k,
        lorBdryMatrix A b F f₀ h h₀ ⟨M_aug + i.val, by omega⟩ ⟨(d + 1) + l.val, by omega⟩ *
          w ⟨(d + 1) + l.val, by omega⟩) = augU w i := by
      have hterm : ∀ l : Fin k,
          lorBdryMatrix A b F f₀ h h₀ ⟨M_aug + i.val, by omega⟩ ⟨(d + 1) + l.val, by omega⟩ *
            w ⟨(d + 1) + l.val, by omega⟩ = if l = i then augU w i else 0 := fun l => by
        have hd1 : ¬ ((d + 1) + l.val < d + 1) := by omega
        have hcs : (d + 1) + l.val - (d + 1) = l.val := by omega
        by_cases hl : l = i
        · subst hl
          simp only [lorBdryMatrix, Matrix.of_apply, M_aug, ha, hb, hd1, hcs, hsub, ↓reduceDIte,
            ↓reduceIte, augU, one_mul]
        · have hne : l.val ≠ i.val := fun h => hl (Fin.ext h)
          simp only [lorBdryMatrix, Matrix.of_apply, M_aug, ha, hb, hd1, hcs, hsub, hne, hl,
            ↓reduceDIte, ↓reduceIte, zero_mul]
      simp [hterm]
    rw [h1, h2, h3, zero_add, zero_add]
  have hrow_neg (i : Fin k) :
      (lorBdryMatrix A b F f₀ h h₀ *ᵥ w) ⟨(M_aug + k) + i.val, by omega⟩ = -augU w i := by
    simp only [Matrix.mulVec, dotProduct]
    rw [sum_fin_aug]
    have ha : ¬ ((M_aug + k) + i.val < M_aug) := by omega
    have hb : ¬ ((M_aug + k) + i.val < M_aug + k) := by omega
    have hsub : (M_aug + k) + i.val - (M_aug + k) = i.val := by omega
    have h1 : (∑ j : Fin d,
        lorBdryMatrix A b F f₀ h h₀ ⟨(M_aug + k) + i.val, by omega⟩ ⟨j.val, by omega⟩ *
          w ⟨j.val, by omega⟩) = 0 :=
      Finset.sum_eq_zero fun j _ => by
        have hj1 : j.val < d + 1 := by omega
        simp only [lorBdryMatrix, Matrix.of_apply, M_aug, ha, hb, hj1, ↓reduceDIte, ↓reduceIte,
          zero_mul]
    have h2 : lorBdryMatrix A b F f₀ h h₀ ⟨(M_aug + k) + i.val, by omega⟩ ⟨d, by omega⟩ *
        w ⟨d, by omega⟩ = 0 := by
      have hd_lt : d < d + 1 := Nat.lt_succ_self d
      simp only [lorBdryMatrix, Matrix.of_apply, M_aug, ha, hb, hd_lt, ↓reduceDIte, ↓reduceIte,
        zero_mul]
    have h3 : (∑ l : Fin k,
        lorBdryMatrix A b F f₀ h h₀ ⟨(M_aug + k) + i.val, by omega⟩ ⟨(d + 1) + l.val, by omega⟩ *
          w ⟨(d + 1) + l.val, by omega⟩) = -augU w i := by
      have hterm : ∀ l : Fin k,
          lorBdryMatrix A b F f₀ h h₀ ⟨(M_aug + k) + i.val, by omega⟩
              ⟨(d + 1) + l.val, by omega⟩ *
            w ⟨(d + 1) + l.val, by omega⟩ = if l = i then -augU w i else 0 := fun l => by
        have hd1 : ¬ ((d + 1) + l.val < d + 1) := by omega
        have hcs : (d + 1) + l.val - (d + 1) = l.val := by omega
        by_cases hl : l = i
        · subst hl
          simp only [lorBdryMatrix, Matrix.of_apply, M_aug, ha, hb, hd1, hcs, hsub, ↓reduceDIte,
            ↓reduceIte, augU, neg_one_mul]
        · have hne : l.val ≠ i.val := fun h => hl (Fin.ext h)
          simp only [lorBdryMatrix, Matrix.of_apply, M_aug, ha, hb, hd1, hcs, hsub, hne, hl,
            ↓reduceDIte, ↓reduceIte, zero_mul]
      simp [hterm]
    rw [h1, h2, h3, zero_add, zero_add]
  constructor
  · intro hfeas
    have haug : LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) w := fun r => by
      have hr := hfeas ⟨r.val, by omega⟩
      simpa [lorBdryMatrix, lorBdryRHS, Matrix.mulVec, dotProduct, r.isLt] using hr
    obtain ⟨hslice, hu⟩ := (lorAug_feasible_iff A b F f₀ h h₀ w).mp haug
    have hustar : augU w = uStar := funext fun i => by
      have h1 := hfeas ⟨M_aug + i.val, by omega⟩
      have h2 := hfeas ⟨(M_aug + k) + i.val, by omega⟩
      rw [hrow_pos i] at h1
      rw [hrow_neg i] at h2
      have hr1 : lorBdryRHS (m := m) uStar ⟨M_aug + i.val, by omega⟩ = uStar i := by
        have ha : ¬ (M_aug + i.val < M_aug) := by omega
        have hb : M_aug + i.val < M_aug + k := by omega
        simp [lorBdryRHS, M_aug, ha, hb]
      have hr2 : lorBdryRHS (m := m) uStar ⟨(M_aug + k) + i.val, by omega⟩ = -uStar i := by
        have ha : ¬ ((M_aug + k) + i.val < M_aug) := by omega
        have hb : ¬ ((M_aug + k) + i.val < M_aug + k) := by omega
        simp [lorBdryRHS, M_aug, ha, hb]
      rw [hr1] at h1; rw [hr2] at h2; linarith
    exact ⟨hslice, hu, hustar⟩
  · rintro ⟨hslice, hu, hustar⟩
    have haug := (lorAug_feasible_iff A b F f₀ h h₀ w).mpr ⟨hslice, hu⟩
    intro r
    by_cases hr0 : r.val < M_aug
    · simpa [lorBdryMatrix, lorBdryRHS, M_aug, Matrix.mulVec, dotProduct, hr0] using
        haug ⟨r.val, hr0⟩
    · by_cases hr1 : r.val < M_aug + k
      · let i : Fin k := ⟨r.val - M_aug, by omega⟩
        have hreq : r = ⟨M_aug + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hreq, hrow_pos i]
        have hrr : lorBdryRHS (m := m) uStar ⟨M_aug + i.val, by omega⟩ = uStar i := by
          have ha : ¬ (M_aug + i.val < M_aug) := by omega
          have hb : M_aug + i.val < M_aug + k := by omega
          simp [lorBdryRHS, M_aug, ha, hb]
        rw [hrr, hustar]
      · let i : Fin k := ⟨r.val - (M_aug + k), by omega⟩
        have hreq : r = ⟨(M_aug + k) + i.val, by omega⟩ := Fin.ext (by dsimp [i]; omega)
        rw [hreq, hrow_neg i]
        have hrr : lorBdryRHS (m := m) uStar ⟨(M_aug + k) + i.val, by omega⟩ = -uStar i := by
          have ha : ¬ ((M_aug + k) + i.val < M_aug) := by omega
          have hb : ¬ ((M_aug + k) + i.val < M_aug + k) := by omega
          simp [lorBdryRHS, M_aug, ha, hb]
        rw [hrr, hustar]

theorem lorBdry_ray_step {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {m k d : Nat} {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {uStar : Fin k → K} {w₀ v : Fin ((d + 1) + k) → K}
    (hw₀ : LPFeasible (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS uStar) w₀)
    (hAv : lorBdryMatrix A b F f₀ h h₀ *ᵥ v ≤ 0)
    (hcv : lorAugObj d k ⬝ᵥ v = 1) :
    LPFeasible (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS uStar) (w₀ + v) ∧
      0 < augS (w₀ + v) := by
  have hfeas : LPFeasible (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS uStar) (w₀ + v) := by
    intro r
    rw [Matrix.mulVec_add]
    have h1 := hw₀ r
    have h2 := hAv r
    simp only [Pi.add_apply, Pi.zero_apply] at h2 ⊢
    linarith
  have hs0 : 0 ≤ augS w₀ := ((lorBdry_feasible_iff A b F f₀ h h₀ uStar w₀).mp hw₀).1.1
  have hsv : augS v = 1 := by rw [← lorAugObj_dot, hcv]
  have hs_sum : augS (w₀ + v) = augS w₀ + augS v := rfl
  exact ⟨hfeas, by linarith⟩

/-! ### Witness Construction & Infeasibility Soundness for the 4-Call Compiler -/

theorem lorentz_witness_of_pos_s_le_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {y : Fin d → K} {s : K}
    (hslice : InClosedLorentzSlice A b h h₀ y s)
    (hs_pos : 0 < s)
    (hle1 : lorentzSliceNormSq F f₀ y s ≤ 1) :
    SingleLorentzFeasible A b F f₀ h h₀ (fun j => y j / s) := by
  have hsinv_pos : 0 < s⁻¹ := inv_pos.mpr hs_pos
  have hx_eq : (fun j => y j / s) = s⁻¹ • y := by
    funext j; simp [div_eq_inv_mul]
  rw [hx_eq]
  rcases hslice with ⟨_, hAy, hh1⟩
  have hrhs : h ⬝ᵥ (s⁻¹ • y) + h₀ = s⁻¹ := by
    rw [dotProduct_smul, smul_eq_mul]
    have : h ⬝ᵥ y = 1 - s * h₀ := by linarith
    rw [this]
    field_simp [hs_pos.ne']
    ring
  refine ⟨?_, by rw [hrhs]; exact hsinv_pos.le, ?_⟩
  · intro i
    rw [Matrix.mulVec_smul]
    have hi := mul_le_mul_of_nonneg_left (hAy i) hsinv_pos.le
    change s⁻¹ * (A *ᵥ y) i ≤ b i
    have hb_eq : s⁻¹ * (s • b) i = b i := by
      simp only [Pi.smul_apply, smul_eq_mul]
      field_simp [hs_pos.ne']
    linarith
  · rw [hrhs]
    have hhom : F *ᵥ (s⁻¹ • y) + f₀ = s⁻¹ • (F *ᵥ y + s • f₀) := by
      rw [Matrix.mulVec_smul, smul_add, smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
    rw [hhom, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    unfold lorentzSliceNormSq at hle1
    have hmul := mul_le_mul_of_nonneg_left hle1 (sq_nonneg s⁻¹)
    nlinarith

theorem lorentz_witness_of_interpolate {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {yStar y₁ : Fin d → K} {sStar s₁ : K}
    (hStar : InClosedLorentzSlice A b h h₀ yStar sStar)
    (hlt1 : lorentzSliceNormSq F f₀ yStar sStar < 1)
    (h₁ : InClosedLorentzSlice A b h h₀ y₁ s₁)
    (hs₁ : 0 < s₁)
    (hv₁_gt : 1 < lorentzSliceNormSq F f₀ y₁ s₁) :
    let vStar := lorentzSliceNormSq F f₀ yStar sStar
    let v₁ := lorentzSliceNormSq F f₀ y₁ s₁
    let θ := (1 - vStar) / (v₁ - vStar)
    let α := 1 - θ
    let sθ := α * sStar + θ * s₁
    v₁ - vStar ≠ 0 ∧ sθ ≠ 0 ∧
      SingleLorentzFeasible A b F f₀ h h₀ (fun j => (α * yStar j + θ * y₁ j) / sθ) := by
  let vStar := lorentzSliceNormSq F f₀ yStar sStar
  let v₁ := lorentzSliceNormSq F f₀ y₁ s₁
  have hden_pos : 0 < v₁ - vStar := by dsimp [vStar, v₁]; linarith
  let θ : K := (1 - vStar) / (v₁ - vStar)
  have hθ_pos : 0 < θ := div_pos (by dsimp [vStar]; linarith) hden_pos
  have hθ_lt : θ < 1 := (div_lt_one hden_pos).mpr (by dsimp [v₁]; linarith)
  let α : K := 1 - θ
  have hα_pos : 0 < α := by dsimp [α]; linarith
  let sθ : K := α * sStar + θ * s₁
  have hsθ_pos : 0 < sθ :=
    add_pos_of_nonneg_of_pos (mul_nonneg hα_pos.le hStar.1) (mul_pos hθ_pos hs₁)
  refine ⟨hden_pos.ne', hsθ_pos.ne', ?_⟩
  let yθ : Fin d → K := α • yStar + θ • y₁
  have hsliceθ : InClosedLorentzSlice A b h h₀ yθ sθ := by
    rcases hStar with ⟨_, hAyS, hhS⟩
    rcases h₁ with ⟨_, hAy1, hh1⟩
    refine ⟨hsθ_pos.le, fun i => ?_, ?_⟩
    · dsimp [yθ, sθ]
      rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 := mul_le_mul_of_nonneg_left (hAyS i) hα_pos.le
      have h2 := mul_le_mul_of_nonneg_left (hAy1 i) hθ_pos.le
      simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
      linarith
    · dsimp [yθ, sθ]
      rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
      have hαθ : α + θ = 1 := by dsimp [α]; ring
      nlinarith
  have hnormθ : lorentzSliceNormSq F f₀ yθ sθ ≤ 1 := by
    unfold lorentzSliceNormSq
    let uStar := F *ᵥ yStar + sStar • f₀
    let u₁ := F *ᵥ y₁ + s₁ • f₀
    have hlin : F *ᵥ yθ + sθ • f₀ = α • uStar + θ • u₁ := by
      funext i
      simp only [yθ, sθ, uStar, u₁, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul]
      ring
    rw [hlin]
    have hdiff :
        α * (uStar ⬝ᵥ uStar) + θ * (u₁ ⬝ᵥ u₁) -
          (α • uStar + θ • u₁) ⬝ᵥ (α • uStar + θ • u₁) =
          α * θ * ((uStar - u₁) ⬝ᵥ (uStar - u₁)) := by
      have hθ' : θ = 1 - α := by dsimp [α]; ring
      rw [hθ']
      simp only [add_dotProduct, sub_dotProduct, dotProduct_add, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm u₁ uStar]
      ring
    have hsq0 : 0 ≤ (uStar - u₁) ⬝ᵥ (uStar - u₁) :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hprod0 : 0 ≤ α * θ * ((uStar - u₁) ⬝ᵥ (uStar - u₁)) :=
      mul_nonneg (mul_nonneg hα_pos.le hθ_pos.le) hsq0
    have hcomb : α * vStar + θ * v₁ = 1 := by
      dsimp [α, θ]
      field_simp [hden_pos.ne']
      ring
    change (α • uStar + θ • u₁) ⬝ᵥ (α • uStar + θ • u₁) ≤ 1
    have hvS : uStar ⬝ᵥ uStar = vStar := rfl
    have hv1 : u₁ ⬝ᵥ u₁ = v₁ := rfl
    rw [hvS, hv1] at hdiff
    linarith
  exact lorentz_witness_of_pos_s_le_one hsliceθ hsθ_pos hnormθ

theorem lorentz_infeasible_of_no_zero_no_pos_slice {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hno_zero : ¬ ∃ x, LPFeasible (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) x)
    (hno_pos : ∀ w, LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) w → augS w ≤ 0) :
    ¬ ∃ x, SingleLorentzFeasible A b F f₀ h h₀ x := by
  rintro ⟨x, hlor⟩
  rcases eq_or_lt_of_le hlor.2.1 with hh0 | hh_pos
  · exact hno_zero ⟨x, (lorZero_feasible_iff A b F f₀ h h₀ x).mpr ⟨hlor, hh0.symm⟩⟩
  · obtain ⟨y, s, hs_pos, hAy, hh1, _⟩ :=
      (lorentz_positive_perspective_iff A b F f₀ h h₀).mp ⟨x, hlor, hh_pos⟩
    let w := packAug y s (F *ᵥ y + s • f₀)
    have hw : LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) w := by
      rw [lorAug_feasible_iff, augY_packAug, augS_packAug, augU_packAug]
      exact ⟨⟨hs_pos.le, hAy, hh1⟩, rfl⟩
    have hle := hno_pos w hw
    rw [augS_packAug] at hle
    linarith

theorem lorentz_infeasible_of_no_zero_vStar_gt_one {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {yStar : Fin d → K} {sStar : K}
    (hno_zero : ¬ ∃ x, LPFeasible (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) x)
    (hmin : ∀ y' s', InClosedLorentzSlice A b h h₀ y' s' →
      lorentzSliceNormSq F f₀ yStar sStar ≤ lorentzSliceNormSq F f₀ y' s')
    (hgt1 : 1 < lorentzSliceNormSq F f₀ yStar sStar) :
    ¬ ∃ x, SingleLorentzFeasible A b F f₀ h h₀ x := by
  rintro ⟨x, hlor⟩
  rcases eq_or_lt_of_le hlor.2.1 with hh0 | hh_pos
  · exact hno_zero ⟨x, (lorZero_feasible_iff A b F f₀ h h₀ x).mpr ⟨hlor, hh0.symm⟩⟩
  · obtain ⟨y, s, hs_pos, hAy, hh1, hquad⟩ :=
      (lorentz_positive_perspective_iff A b F f₀ h h₀).mp ⟨x, hlor, hh_pos⟩
    have hle := hmin y s ⟨hs_pos.le, hAy, hh1⟩
    unfold lorentzSliceNormSq at hle hgt1
    linarith

theorem lorentz_infeasible_of_no_zero_vStar_eq_one_no_pos_bdry {K : Type*} [Field K]
    [LinearOrder K] [IsStrictOrderedRing K] {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {yStar : Fin d → K} {sStar : K}
    (hno_zero : ¬ ∃ x, LPFeasible (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) x)
    (hStar : InClosedLorentzSlice A b h h₀ yStar sStar)
    (hmin : ∀ y' s', InClosedLorentzSlice A b h h₀ y' s' →
      lorentzSliceNormSq F f₀ yStar sStar ≤ lorentzSliceNormSq F f₀ y' s')
    (heq1 : lorentzSliceNormSq F f₀ yStar sStar = 1)
    (hno_bdry : ∀ w,
      LPFeasible (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (F *ᵥ yStar + sStar • f₀)) w →
        augS w ≤ 0) :
    ¬ ∃ x, SingleLorentzFeasible A b F f₀ h h₀ x := by
  rintro ⟨x, hlor⟩
  rcases eq_or_lt_of_le hlor.2.1 with hh0 | hh_pos
  · exact hno_zero ⟨x, (lorZero_feasible_iff A b F f₀ h h₀ x).mpr ⟨hlor, hh0.symm⟩⟩
  · obtain ⟨y, s, hs_pos, hAy, hh1, hquad⟩ :=
      (lorentz_positive_perspective_iff A b F f₀ h h₀).mp ⟨x, hlor, hh_pos⟩
    have hy_slice : InClosedLorentzSlice A b h h₀ y s := ⟨hs_pos.le, hAy, hh1⟩
    have himg := lorentz_boundary_unique_image hStar hmin heq1 hy_slice hquad
    let w := packAug y s (F *ᵥ y + s • f₀)
    have hw : LPFeasible (lorBdryMatrix A b F f₀ h h₀)
        (lorBdryRHS (F *ᵥ yStar + sStar • f₀)) w := by
      rw [lorBdry_feasible_iff, augY_packAug, augS_packAug, augU_packAug]
      exact ⟨hy_slice, rfl, himg⟩
    have hle := hno_bdry w hw
    rw [augS_packAug] at hle
    linarith

/-! ### Rational Bit-Length Bounds for All 4 Auxiliary Tapes -/

private theorem totalBits_le_length_mul {xs : List ℚ} {B : Nat}
    (h : ∀ q ∈ xs, ratBits q ≤ B) :
    totalBits xs ≤ xs.length * B := by
  induction xs with
  | nil => simp [totalBits]
  | cons x rest ih =>
    have hx : ratBits x ≤ B := h x (by simp)
    have hr : totalBits rest ≤ rest.length * B := ih (fun q hq => h q (by simp [hq]))
    calc
      totalBits (x :: rest) = ratBits x + totalBits rest := by simp [totalBits]
      _ ≤ B + rest.length * B := Nat.add_le_add hx hr
      _ = (rest.length + 1) * B := by ring
      _ = (x :: rest).length * B := by simp

private theorem mem_matrixEntries_exists {K : Type*} {R C : Nat}
    {M : Matrix (Fin R) (Fin C) K} {q : K} (hq : q ∈ matrixEntries M) :
    ∃ (r : Fin R) (c : Fin C), M r c = q := by
  unfold matrixEntries at hq
  rw [List.mem_flatten] at hq
  obtain ⟨rowL, hrowL, hcolL⟩ := hq
  rw [List.mem_ofFn] at hrowL
  obtain ⟨r, rfl⟩ := hrowL
  rw [List.mem_ofFn] at hcolL
  obtain ⟨c, rfl⟩ := hcolL
  exact ⟨r, c, rfl⟩

private theorem singleLorentz_entry_bits_le {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ) :
    let T := totalBits (singleLorentzInput A b F f₀ h h₀)
    (∀ i j, ratBits (A i j) ≤ T) ∧
      (∀ i, ratBits (b i) ≤ T) ∧
      (∀ i j, ratBits (F i j) ≤ T) ∧
      (∀ i, ratBits (f₀ i) ≤ T) ∧
      (∀ j, ratBits (h j) ≤ T) ∧
      ratBits h₀ ≤ T := by
  refine ⟨fun i j => member_bits_le_totalBits (List.mem_of_getElem?
      (singleLorentzInput_getElem?_A A b F f₀ h h₀ i.isLt j.isLt)),
    fun i => member_bits_le_totalBits (List.mem_of_getElem?
      (singleLorentzInput_getElem?_b A b F f₀ h h₀ i.isLt)),
    fun i j => member_bits_le_totalBits (List.mem_of_getElem?
      (singleLorentzInput_getElem?_F A b F f₀ h h₀ i.isLt j.isLt)),
    fun i => member_bits_le_totalBits (List.mem_of_getElem?
      (singleLorentzInput_getElem?_f0 A b F f₀ h h₀ i.isLt)),
    fun j => member_bits_le_totalBits (List.mem_of_getElem?
      (singleLorentzInput_getElem?_h A b F f₀ h h₀ j.isLt)),
    member_bits_le_totalBits (List.mem_of_getElem?
      (singleLorentzInput_getElem?_h0 A b F f₀ h h₀))⟩

private theorem singleLorentz_dims_le_totalBits {m k d : Nat}
    (hm : 0 < m) (hk : 0 < k) (hd : 0 < d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ) :
    m + k + d + 1 ≤ totalBits (singleLorentzInput A b F f₀ h h₀) := by
  have hlen := entry_count_le_totalBits (singleLorentzInput A b F f₀ h h₀)
  rw [singleLorentzInput_length] at hlen
  have hmd : m ≤ m * d := Nat.le_mul_of_pos_right m hd
  have hkd : k ≤ k * d := Nat.le_mul_of_pos_right k hd
  omega

theorem totalBits_lorZero_le {m k d : Nat} (hm : 0 < m) (hk : 0 < k) (hd : 0 < d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ) :
    totalBits (lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀)) ≤
      polyBound 12 3 (totalBits (singleLorentzInput A b F f₀ h h₀)) := by
  let T := totalBits (singleLorentzInput A b F f₀ h h₀)
  obtain ⟨hA, hb, hF, hf0, hh, hh0⟩ := singleLorentz_entry_bits_le A b F f₀ h h₀
  have hdim := singleLorentz_dims_le_totalBits hm hk hd A b F f₀ h h₀
  have hmem : ∀ q ∈ lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀), ratBits q ≤ T := by
    intro q hq
    unfold lpInput at hq
    rcases List.mem_append.mp hq with hm_in | hv_in
    · obtain ⟨r, j, rfl⟩ := mem_matrixEntries_exists hm_in
      by_cases hr1 : r.val < m
      · simp only [lorZeroMatrix, Matrix.of_apply, hr1, ↓reduceDIte]; exact hA _ _
      · by_cases hr2 : r.val < m + k
        · simp only [lorZeroMatrix, Matrix.of_apply, hr1, hr2, ↓reduceDIte]; exact hF _ _
        · by_cases hr3 : r.val < m + (k + k)
          · simp only [lorZeroMatrix, Matrix.of_apply, hr1, hr2, hr3, ↓reduceDIte, ratBits_neg]
            exact hF _ _
          · by_cases hr4 : r.val < (m + (k + k)) + 1
            · simp only [lorZeroMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, ↓reduceDIte,
                ↓reduceIte]
              exact hh _
            · simp only [lorZeroMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, ↓reduceDIte,
                ↓reduceIte, ratBits_neg]
              exact hh _
    · rw [List.mem_ofFn] at hv_in
      obtain ⟨r, rfl⟩ := hv_in
      by_cases hr1 : r.val < m
      · simp only [lorZeroRHS, hr1, ↓reduceDIte]; exact hb _
      · by_cases hr2 : r.val < m + k
        · simp only [lorZeroRHS, hr1, hr2, ↓reduceDIte, ratBits_neg]; exact hf0 _
        · by_cases hr3 : r.val < m + (k + k)
          · simp only [lorZeroRHS, hr1, hr2, hr3, ↓reduceDIte]; exact hf0 _
          · by_cases hr4 : r.val < (m + (k + k)) + 1
            · simp only [lorZeroRHS, hr1, hr2, hr3, hr4, ↓reduceDIte, ↓reduceIte, ratBits_neg]
              exact hh0
            · simp only [lorZeroRHS, hr1, hr2, hr3, hr4, ↓reduceDIte, ↓reduceIte]; exact hh0
  have hlen : (lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀)).length ≤ 12 * (T + 1) ^ 2 := by
    simp only [lpInput, List.length_append, matrixEntries_length, List.length_ofFn]
    have hM0 : (m + (k + k)) + 2 ≤ 3 * (T + 1) := by omega
    have hd1 : d + 1 ≤ 2 * (T + 1) := by omega
    nlinarith
  calc
    totalBits (lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀))
      ≤ (lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀)).length * T :=
        totalBits_le_length_mul hmem
    _ ≤ (12 * (T + 1) ^ 2) * (T + 1) := Nat.mul_le_mul hlen (by omega)
    _ = polyBound 12 3 T := by unfold polyBound; ring

private theorem ratBits_small_consts :
    ratBits (0 : ℚ) = 3 ∧ ratBits (1 : ℚ) = 3 ∧
      ratBits (-1 : ℚ) = 3 ∧ ratBits (2 : ℚ) = 4 := by
  decide

private theorem lorAugRHS_entry_ratBits_le (m k : Nat) (r : Fin ((m + 3) + (k + k))) :
    ratBits (lorAugRHS (K := ℚ) m k r) ≤ 3 := by
  obtain ⟨hb0, hb1, hbm1, _⟩ := ratBits_small_consts
  by_cases hr1 : r.val < m
  · simp only [lorAugRHS, hr1, ↓reduceIte]; omega
  · by_cases hr2 : r.val < m + 1
    · simp only [lorAugRHS, hr1, hr2, ↓reduceIte]; omega
    · by_cases hr3 : r.val < m + 2
      · simp only [lorAugRHS, hr1, hr2, hr3, ↓reduceIte]; omega
      · simp only [lorAugRHS, hr1, hr2, hr3, ↓reduceIte]; omega

private theorem lorAugObj_entry_ratBits_le (d k : Nat) (c : Fin ((d + 1) + k)) :
    ratBits (lorAugObj (K := ℚ) d k c) ≤ 3 := by
  obtain ⟨hb0, hb1, _, _⟩ := ratBits_small_consts
  by_cases hc1 : c.val < d
  · simp only [lorAugObj, hc1, ↓reduceIte]; omega
  · by_cases hc2 : c.val < d + 1
    · simp only [lorAugObj, hc1, hc2, ↓reduceIte]; omega
    · simp only [lorAugObj, hc1, hc2, ↓reduceIte]; omega

private theorem lorDiagG_entry_ratBits_le (d k : Nat) (r c : Fin ((d + 1) + k)) :
    ratBits (lorDiagG (K := ℚ) d k r c) ≤ 4 := by
  obtain ⟨hb0, _, _, hb2⟩ := ratBits_small_consts
  by_cases hr1 : r.val < d + 1
  · simp only [lorDiagG, Matrix.of_apply, hr1, ↓reduceIte]; omega
  · simp only [lorDiagG, Matrix.of_apply, hr1, ↓reduceIte]
    by_cases hrc : r.val = c.val
    · simp only [hrc, ↓reduceIte]; omega
    · simp only [hrc, ↓reduceIte]; omega

private theorem lorAugMatrix_entry_ratBits_le {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ)
    (r : Fin ((m + 3) + (k + k))) (c : Fin ((d + 1) + k)) :
    ratBits (lorAugMatrix A b F f₀ h h₀ r c) ≤
      totalBits (singleLorentzInput A b F f₀ h h₀) + 3 := by
  let T := totalBits (singleLorentzInput A b F f₀ h h₀)
  obtain ⟨hA, hb, hF, hf0, hh, hh0⟩ := singleLorentz_entry_bits_le A b F f₀ h h₀
  obtain ⟨hb0, hb1, hbm1, _⟩ := ratBits_small_consts
  have h0 : ratBits (0 : ℚ) ≤ T + 3 := by omega
  have h1 : ratBits (1 : ℚ) ≤ T + 3 := by omega
  have hm1 : ratBits (-1 : ℚ) ≤ T + 3 := by omega
  by_cases hr1 : r.val < m
  · by_cases hc1 : c.val < d
    · simp only [lorAugMatrix, Matrix.of_apply, hr1, hc1, ↓reduceDIte]
      exact (hA _ _).trans (by omega)
    · by_cases hc2 : c.val < d + 1
      · simp only [lorAugMatrix, Matrix.of_apply, hr1, hc1, hc2, ↓reduceDIte, ↓reduceIte,
          ratBits_neg]
        exact (hb _).trans (by omega)
      · simp only [lorAugMatrix, Matrix.of_apply, hr1, hc1, hc2, ↓reduceDIte, ↓reduceIte]
        exact h0
  · by_cases hr2 : r.val < m + 1
    · by_cases hc1 : c.val < d
      · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hc1, ↓reduceDIte, ↓reduceIte]
        exact (hh _).trans (by omega)
      · by_cases hc2 : c.val < d + 1
        · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hc1, hc2, ↓reduceDIte, ↓reduceIte]
          exact hh0.trans (by omega)
        · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hc1, hc2, ↓reduceDIte, ↓reduceIte]
          exact h0
    · by_cases hr3 : r.val < m + 2
      · by_cases hc1 : c.val < d
        · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hc1, ↓reduceDIte, ↓reduceIte,
            ratBits_neg]
          exact (hh _).trans (by omega)
        · by_cases hc2 : c.val < d + 1
          · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hc1, hc2, ↓reduceDIte,
              ↓reduceIte, ratBits_neg]
            exact hh0.trans (by omega)
          · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hc1, hc2, ↓reduceDIte,
              ↓reduceIte]
            exact h0
      · by_cases hr4 : r.val < m + 3
        · by_cases hc1 : c.val < d
          · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hc1, ↓reduceDIte,
              ↓reduceIte]
            exact h0
          · by_cases hc2 : c.val < d + 1
            · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hc1, hc2, ↓reduceDIte,
                ↓reduceIte]
              exact hm1
            · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hc1, hc2, ↓reduceDIte,
                ↓reduceIte]
              exact h0
        · by_cases hr5 : r.val < (m + 3) + k
          · by_cases hc1 : c.val < d
            · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hr5, hc1, ↓reduceDIte,
                ↓reduceIte]
              exact (hF _ _).trans (by omega)
            · by_cases hc2 : c.val < d + 1
              · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hr5, hc1, hc2,
                  ↓reduceDIte, ↓reduceIte]
                exact (hf0 _).trans (by omega)
              · by_cases hcd : c.val - (d + 1) = r.val - (m + 3)
                · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hr5, hc1, hc2, hcd,
                    ↓reduceDIte, ↓reduceIte]
                  exact hm1
                · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hr5, hc1, hc2, hcd,
                    ↓reduceDIte, ↓reduceIte]
                  exact h0
          · by_cases hc1 : c.val < d
            · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hr5, hc1, ↓reduceDIte,
                ↓reduceIte, ratBits_neg]
              exact (hF _ _).trans (by omega)
            · by_cases hc2 : c.val < d + 1
              · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hr5, hc1, hc2,
                  ↓reduceDIte, ↓reduceIte, ratBits_neg]
                exact (hf0 _).trans (by omega)
              · by_cases hcd : c.val - (d + 1) = r.val - ((m + 3) + k)
                · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hr5, hc1, hc2, hcd,
                    ↓reduceDIte, ↓reduceIte]
                  exact h1
                · simp only [lorAugMatrix, Matrix.of_apply, hr1, hr2, hr3, hr4, hr5, hc1, hc2, hcd,
                    ↓reduceDIte, ↓reduceIte]
                  exact h0

theorem totalBits_lorAugOpt_le {m k d : Nat} (hm : 0 < m) (hk : 0 < k) (hd : 0 < d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ) :
    totalBits (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k)) ≤
      polyBound 48 3 (totalBits (singleLorentzInput A b F f₀ h h₀)) := by
  let T := totalBits (singleLorentzInput A b F f₀ h h₀)
  have hdim := singleLorentz_dims_le_totalBits hm hk hd A b F f₀ h h₀
  have hmem : ∀ q ∈ lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k),
      ratBits q ≤ T + 3 := by
    intro q hq
    unfold lpOptInput lpInput at hq
    rcases List.mem_append.mp hq with h1 | hc_in
    · rcases List.mem_append.mp h1 with hm_in | hv_in
      · obtain ⟨r, c, rfl⟩ := mem_matrixEntries_exists hm_in
        exact lorAugMatrix_entry_ratBits_le A b F f₀ h h₀ r c
      · rw [List.mem_ofFn] at hv_in
        obtain ⟨r, rfl⟩ := hv_in
        exact (lorAugRHS_entry_ratBits_le m k r).trans (by omega)
    · rw [List.mem_ofFn] at hc_in
      obtain ⟨c, rfl⟩ := hc_in
      exact (lorAugObj_entry_ratBits_le d k c).trans (by omega)
  have hlen :
      (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k)).length ≤
        12 * (T + 1) ^ 2 := by
    simp only [lpOptInput, lpInput, List.length_append, matrixEntries_length, List.length_ofFn]
    have hM : (m + 3) + (k + k) ≤ 3 * (T + 1) := by omega
    have hD : (d + 1) + k ≤ 2 * (T + 1) := by omega
    nlinarith
  calc
    totalBits (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k))
      ≤ (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k)).length *
          (T + 3) := totalBits_le_length_mul hmem
    _ ≤ (12 * (T + 1) ^ 2) * (4 * (T + 1)) := Nat.mul_le_mul hlen (by omega)
    _ = polyBound 48 3 T := by unfold polyBound; ring

theorem totalBits_lorAugQP_le {m k d : Nat} (hm : 0 < m) (hk : 0 < k) (hd : 0 < d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ) :
    totalBits (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0) ≤
      polyBound 80 3 (totalBits (singleLorentzInput A b F f₀ h h₀)) := by
  let T := totalBits (singleLorentzInput A b F f₀ h h₀)
  have hdim := singleLorentz_dims_le_totalBits hm hk hd A b F f₀ h h₀
  obtain ⟨hb0, _, _, _⟩ := ratBits_small_consts
  have hmem : ∀ q ∈ qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0,
      ratBits q ≤ T + 4 := by
    intro q hq
    unfold qpInput lpInput at hq
    rcases List.mem_append.mp hq with h1 | hc_in
    · rcases List.mem_append.mp h1 with h2 | hG_in
      · rcases List.mem_append.mp h2 with hm_in | hv_in
        · obtain ⟨r, c, rfl⟩ := mem_matrixEntries_exists hm_in
          exact (lorAugMatrix_entry_ratBits_le A b F f₀ h h₀ r c).trans (by omega)
        · rw [List.mem_ofFn] at hv_in
          obtain ⟨r, rfl⟩ := hv_in
          exact (lorAugRHS_entry_ratBits_le m k r).trans (by omega)
      · obtain ⟨r, c, rfl⟩ := mem_matrixEntries_exists hG_in
        exact (lorDiagG_entry_ratBits_le d k r c).trans (by omega)
    · rw [List.mem_ofFn] at hc_in
      obtain ⟨_, rfl⟩ := hc_in
      change ratBits (0 : ℚ) ≤ T + 4
      omega
  have hlen :
      (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0).length ≤
        16 * (T + 1) ^ 2 := by
    simp only [qpInput, lpInput, List.length_append, matrixEntries_length, List.length_ofFn]
    have hM : (m + 3) + (k + k) ≤ 3 * (T + 1) := by omega
    have hD : (d + 1) + k ≤ 2 * (T + 1) := by omega
    nlinarith
  calc
    totalBits (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0)
      ≤ (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0).length *
          (T + 4) := totalBits_le_length_mul hmem
    _ ≤ (16 * (T + 1) ^ 2) * (5 * (T + 1)) := Nat.mul_le_mul hlen (by omega)
    _ = polyBound 80 3 T := by unfold polyBound; ring

theorem totalBits_lorBdryOpt_le {m k d : Nat} (hm : 0 < m) (hk : 0 < k) (hd : 0 < d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ)
    (uStar : Fin k → ℚ) {B_u : Nat}
    (hT_le : totalBits (singleLorentzInput A b F f₀ h h₀) + 3 ≤ B_u)
    (hu : ∀ i, ratBits (uStar i) ≤ B_u) :
    totalBits (lpOptInput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS uStar) (lorAugObj d k)) ≤
      18 * (totalBits (singleLorentzInput A b F f₀ h h₀) + 1) ^ 2 * B_u := by
  let T := totalBits (singleLorentzInput A b F f₀ h h₀)
  have hdim := singleLorentz_dims_le_totalBits hm hk hd A b F f₀ h h₀
  obtain ⟨hb0, hb1, hbm1, _⟩ := ratBits_small_consts
  have hmem : ∀ q ∈ lpOptInput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS uStar) (lorAugObj d k),
      ratBits q ≤ B_u := by
    intro q hq
    unfold lpOptInput lpInput at hq
    rcases List.mem_append.mp hq with h1 | hc_in
    · rcases List.mem_append.mp h1 with hm_in | hv_in
      · obtain ⟨r, c, rfl⟩ := mem_matrixEntries_exists hm_in
        by_cases hr0 : r.val < (m + 3) + (k + k)
        · simp only [lorBdryMatrix, Matrix.of_apply, hr0, ↓reduceDIte]
          exact (lorAugMatrix_entry_ratBits_le A b F f₀ h h₀ ⟨r.val, hr0⟩ c).trans hT_le
        · by_cases hr1 : r.val < ((m + 3) + (k + k)) + k
          · by_cases hc1 : c.val < d + 1
            · simp only [lorBdryMatrix, Matrix.of_apply, hr0, hr1, hc1, ↓reduceDIte, ↓reduceIte]
              omega
            · by_cases hcd : c.val - (d + 1) = r.val - ((m + 3) + (k + k))
              · simp only [lorBdryMatrix, Matrix.of_apply, hr0, hr1, hc1, hcd, ↓reduceDIte,
                  ↓reduceIte]
                omega
              · simp only [lorBdryMatrix, Matrix.of_apply, hr0, hr1, hc1, hcd, ↓reduceDIte,
                  ↓reduceIte]
                omega
          · by_cases hc1 : c.val < d + 1
            · simp only [lorBdryMatrix, Matrix.of_apply, hr0, hr1, hc1, ↓reduceDIte, ↓reduceIte]
              omega
            · by_cases hcd : c.val - (d + 1) = r.val - (((m + 3) + (k + k)) + k)
              · simp only [lorBdryMatrix, Matrix.of_apply, hr0, hr1, hc1, hcd, ↓reduceDIte,
                  ↓reduceIte]
                omega
              · simp only [lorBdryMatrix, Matrix.of_apply, hr0, hr1, hc1, hcd, ↓reduceDIte,
                  ↓reduceIte]
                omega
      · rw [List.mem_ofFn] at hv_in
        obtain ⟨r, rfl⟩ := hv_in
        by_cases hr0 : r.val < (m + 3) + (k + k)
        · simp only [lorBdryRHS, hr0, ↓reduceDIte]
          exact (lorAugRHS_entry_ratBits_le m k ⟨r.val, hr0⟩).trans (by omega)
        · by_cases hr1 : r.val < ((m + 3) + (k + k)) + k
          · simp only [lorBdryRHS, hr0, hr1, ↓reduceDIte]
            exact hu _
          · simp only [lorBdryRHS, hr0, hr1, ↓reduceDIte, ratBits_neg]
            exact hu _
    · rw [List.mem_ofFn] at hc_in
      obtain ⟨c, rfl⟩ := hc_in
      exact (lorAugObj_entry_ratBits_le d k c).trans (by omega)
  have hlen :
      (lpOptInput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS uStar) (lorAugObj d k)).length ≤
        18 * (T + 1) ^ 2 := by
    simp only [lpOptInput, lpInput, List.length_append, matrixEntries_length, List.length_ofFn]
    have hM : ((m + 3) + (k + k)) + (k + k) ≤ 5 * (T + 1) := by omega
    have hD : (d + 1) + k ≤ 2 * (T + 1) := by omega
    nlinarith
  calc
    totalBits (lpOptInput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS uStar) (lorAugObj d k))
      ≤ (lpOptInput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS uStar) (lorAugObj d k)).length * B_u :=
        totalBits_le_length_mul hmem
    _ ≤ (18 * (T + 1) ^ 2) * B_u := Nat.mul_le_mul_right B_u hlen

end LorentzAuxiliarySystems

/-! ## Section 2: Odd-Bank Caller Frame, Even-Bank Reset, and Stream Assembly Combinators -/

section LorentzFrameAndStreams

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem step_addrCopy_lor {P : K → Prop} (dst src : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.addrCopy dst src)) s 1 t ∧
      t.data = s.data ∧ t.index dst = s.index src ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst (s.index src), Block.Eval.op_addrCopy s dst src hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_addrConst_lor {P : K → Prop} (dst val : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.addrConst dst val)) s 1 t ∧
      t.data = s.data ∧ t.index dst = val ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst val, Block.Eval.op_addrConst s dst val hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_incr_lor {P : K → Prop} (dst src : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.incr dst src)) s 1 t ∧
      t.data = s.data ∧ t.index dst = s.index src + 1 ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst (s.index src + 1), Block.Eval.op_incr s dst src hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_const_lor {P : K → Prop} (dst : Nat) (q : ℚ) (s : Memory K)
    (hs : s.AllData P) (hq : P (q : K)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.const dst q)) s 1 t ∧
      t.data = Function.update s.data dst (q : K) ∧ t.index = s.index :=
  ⟨s.putData dst (q : K), Block.Eval.op_const s dst q hs (hs.putData dst hq), rfl, rfl⟩

private theorem step_sub_lor {P : K → Prop} (dst a b : Nat) (s : Memory K)
    (hs : s.AllData P) (hres : P (s.data a - s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.sub dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a - s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a - s.data b), Block.Eval.op_sub s dst a b hs (hs.putData dst hres),
    rfl, rfl⟩

private theorem step_add_lor {P : K → Prop} (dst a b : Nat) (s : Memory K)
    (hs : s.AllData P) (hres : P (s.data a + s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.add dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a + s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a + s.data b), Block.Eval.op_add s dst a b hs (hs.putData dst hres),
    rfl, rfl⟩

private theorem step_mul_lor {P : K → Prop} (dst a b : Nat) (s : Memory K)
    (hs : s.AllData P) (hres : P (s.data a * s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.mul dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a * s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a * s.data b), Block.Eval.op_mul s dst a b hs (hs.putData dst hres),
    rfl, rfl⟩

private theorem step_div_lor {P : K → Prop} (dst a b : Nat) (s : Memory K)
    (hbnz : s.data b ≠ 0) (hs : s.AllData P) (hres : P (s.data a / s.data b)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.div dst a b)) s 1 t ∧
      t.data = Function.update s.data dst (s.data a / s.data b) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data a / s.data b),
    Block.Eval.op_div s dst a b hbnz hs (hs.putData dst hres), rfl, rfl⟩

private theorem step_load_lor {P : K → Prop} (dst addr : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.load dst addr)) s 1 t ∧
      t.data = Function.update s.data dst (s.data (s.index addr)) ∧ t.index = s.index :=
  ⟨s.putData dst (s.data (s.index addr)),
    Block.Eval.op_load s dst addr hs (hs.putData dst (hs (s.index addr))), rfl, rfl⟩

private theorem step_store_lor {P : K → Prop} (addr src : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.store addr src)) s 1 t ∧
      t.data = Function.update s.data (s.index addr) (s.data src) ∧ t.index = s.index :=
  ⟨s.putData (s.index addr) (s.data src),
    Block.Eval.op_store s addr src hs (hs.putData (s.index addr) (hs src)), rfl, rfl⟩

private theorem addConstBlock_lor_eval {P : K → Prop} (n dst : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (addConstBlock n dst) s n t ∧
      t.data = s.data ∧ t.index dst = s.index dst + n ∧
      ∀ r, r ≠ dst → t.index r = s.index r := by
  induction n generalizing s with
  | zero => exact ⟨s, .skip hs, rfl, by simp, fun _ _ => rfl⟩
  | succ n ih =>
    let s₁ := s.putIndex dst (s.index dst + 1)
    have h1 := Block.Eval.op_incr (safe := Memory.AllData P) s dst dst hs hs
    obtain ⟨t, hrest, hdat, hdst, hoth⟩ := ih s₁ hs
    refine ⟨t, by simpa [addConstBlock, Nat.add_comm 1 n] using h1.seq hrest,
      hdat, ?_, fun r hr => (hoth r hr).trans (by simp [s₁, hr])⟩
    rw [hdst]; simp [s₁]; omega

/-- Persistent odd-bank frame state for `compileSingleLorentz`.
Scratch odd scalar registers are `1, 5, 7, 9, 11, 13, 15, 17, 19` (`3` is zero);
scratch odd index registers are `5, 7, 9, 31, 33, 35, 37, 39` (`3` is zero, `79` is tag,
`81` is stage status). -/
structure LorFrameState {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (P : K → Prop) (t : Memory K) : Prop where
  allData : t.AllData P
  dataZero3 : t.data 3 = 0
  indexZero3 : t.index 3 = 0
  idxM : t.index 11 = m
  idxK : t.index 13 = k
  idxD : t.index 15 = d
  idx2K : t.index 17 = k + k
  idxD1 : t.index 19 = d + 1
  idxDAug : t.index 21 = (d + 1) + k
  idxMK : t.index 23 = m + k
  idxM2K : t.index 25 = m + (k + k)
  idxM2K1 : t.index 27 = (m + (k + k)) + 1
  idxM0 : t.index 29 = (m + (k + k)) + 2
  idxM1 : t.index 41 = m + 1
  idxM2 : t.index 43 = m + 2
  idxM3 : t.index 45 = m + 3
  idxM3K : t.index 47 = (m + 3) + k
  idxMAug : t.index 49 = (m + 3) + (k + k)
  idxMAugK : t.index 51 = ((m + 3) + (k + k)) + k
  idxMBdry : t.index 53 = ((m + 3) + (k + k)) + (k + k)
  idxOffB : t.index 55 = m * d
  idxOffF : t.index 57 = m * d + m
  idxOffF0 : t.index 59 = m * d + m + k * d
  idxOffH : t.index 61 = m * d + m + k * d + k
  idxOffH0 : t.index 63 = m * d + m + k * d + k + d
  idxL0 : t.index 65 = m * d + m + k * d + k + d + 1
  idxBaseOdd : t.index 67 = 2 * (m * d + m + k * d + k + d + 1) + 31
  idxW1Odd : t.index 69 =
    (2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * (m * d + m + k * d + k + d + 1) + 10
  idxWStarOdd : t.index 71 =
    ((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * (m * d + m + k * d + k + d + 1) + 10) +
      2 * ((d + 1) + k) + 10
  idxOutOdd : t.index 73 =
    (((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * (m * d + m + k * d + k + d + 1) + 10) +
      2 * ((d + 1) + k) + 10) + 2 * ((d + 1) + k) + 10
  idxS : t.index 75 = (m + k) + (d + 1)
  idx2DAug : t.index 77 = 2 * ((d + 1) + k)
  idxOne : t.index 83 = 1
  idxTwo : t.index 85 = 2
  idxU1Odd : t.index 87 =
    ((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * (m * d + m + k * d + k + d + 1) + 10) +
      2 * (d + 1)
  idxUStarOdd : t.index 89 =
    (((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * (m * d + m + k * d + k + d + 1) + 10) +
      2 * ((d + 1) + k) + 10) + 2 * (d + 1)
  idxS1Odd : t.index 91 =
    ((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * (m * d + m + k * d + k + d + 1) + 10) +
      2 * d
  idxSStarOdd : t.index 93 =
    (((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * (m * d + m + k * d + k + d + 1) + 10) +
      2 * ((d + 1) + k) + 10) + 2 * d
  idxEvenS : t.index 95 = 2 * d
  idxEvenRayS : t.index 97 = 2 * ((d + 1) + k) + 2 * d
  savedTape : ∀ j < m * d + m + k * d + k + d + 1,
    t.data ((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * j) =
      (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)).data j

abbrev IsLorScratchIdx (r : Nat) : Prop :=
  r ∈ ([5, 7, 9, 31, 33, 35, 37, 39, 79, 81] : List Nat)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LorFrameState.preserve {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {P Q : K → Prop} {s t : Memory K}
    (hs : LorFrameState A b F f₀ h h₀ P s) (hall : t.AllData Q)
    (hd3 : t.data 3 = 0)
    (hi3 : t.index 3 = 0)
    (htape : ∀ j < m * d + m + k * d + k + d + 1,
      t.data ((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * j) =
        s.data ((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * j))
    (hi : ∀ r, r % 2 = 1 → r ≠ 3 → ¬ IsLorScratchIdx r → t.index r = s.index r) :
    LorFrameState A b F f₀ h h₀ Q t :=
  { allData := hall
    dataZero3 := hd3
    indexZero3 := hi3
    idxM := (hi 11 (by decide) (by decide) (by decide)).trans hs.idxM
    idxK := (hi 13 (by decide) (by decide) (by decide)).trans hs.idxK
    idxD := (hi 15 (by decide) (by decide) (by decide)).trans hs.idxD
    idx2K := (hi 17 (by decide) (by decide) (by decide)).trans hs.idx2K
    idxD1 := (hi 19 (by decide) (by decide) (by decide)).trans hs.idxD1
    idxDAug := (hi 21 (by decide) (by decide) (by decide)).trans hs.idxDAug
    idxMK := (hi 23 (by decide) (by decide) (by decide)).trans hs.idxMK
    idxM2K := (hi 25 (by decide) (by decide) (by decide)).trans hs.idxM2K
    idxM2K1 := (hi 27 (by decide) (by decide) (by decide)).trans hs.idxM2K1
    idxM0 := (hi 29 (by decide) (by decide) (by decide)).trans hs.idxM0
    idxM1 := (hi 41 (by decide) (by decide) (by decide)).trans hs.idxM1
    idxM2 := (hi 43 (by decide) (by decide) (by decide)).trans hs.idxM2
    idxM3 := (hi 45 (by decide) (by decide) (by decide)).trans hs.idxM3
    idxM3K := (hi 47 (by decide) (by decide) (by decide)).trans hs.idxM3K
    idxMAug := (hi 49 (by decide) (by decide) (by decide)).trans hs.idxMAug
    idxMAugK := (hi 51 (by decide) (by decide) (by decide)).trans hs.idxMAugK
    idxMBdry := (hi 53 (by decide) (by decide) (by decide)).trans hs.idxMBdry
    idxOffB := (hi 55 (by decide) (by decide) (by decide)).trans hs.idxOffB
    idxOffF := (hi 57 (by decide) (by decide) (by decide)).trans hs.idxOffF
    idxOffF0 := (hi 59 (by decide) (by decide) (by decide)).trans hs.idxOffF0
    idxOffH := (hi 61 (by decide) (by decide) (by decide)).trans hs.idxOffH
    idxOffH0 := (hi 63 (by decide) (by decide) (by decide)).trans hs.idxOffH0
    idxL0 := (hi 65 (by decide) (by decide) (by decide)).trans hs.idxL0
    idxBaseOdd := (hi 67 (by decide) (by decide) (by decide)).trans hs.idxBaseOdd
    idxW1Odd := (hi 69 (by decide) (by decide) (by decide)).trans hs.idxW1Odd
    idxWStarOdd := (hi 71 (by decide) (by decide) (by decide)).trans hs.idxWStarOdd
    idxOutOdd := (hi 73 (by decide) (by decide) (by decide)).trans hs.idxOutOdd
    idxS := (hi 75 (by decide) (by decide) (by decide)).trans hs.idxS
    idx2DAug := (hi 77 (by decide) (by decide) (by decide)).trans hs.idx2DAug
    idxOne := (hi 83 (by decide) (by decide) (by decide)).trans hs.idxOne
    idxTwo := (hi 85 (by decide) (by decide) (by decide)).trans hs.idxTwo
    idxU1Odd := (hi 87 (by decide) (by decide) (by decide)).trans hs.idxU1Odd
    idxUStarOdd := (hi 89 (by decide) (by decide) (by decide)).trans hs.idxUStarOdd
    idxS1Odd := (hi 91 (by decide) (by decide) (by decide)).trans hs.idxS1Odd
    idxSStarOdd := (hi 93 (by decide) (by decide) (by decide)).trans hs.idxSStarOdd
    idxEvenS := (hi 95 (by decide) (by decide) (by decide)).trans hs.idxEvenS
    idxEvenRayS := (hi 97 (by decide) (by decide) (by decide)).trans hs.idxEvenRayS
    savedTape := fun j hj => (htape j hj).trans (hs.savedTape j hj) }

/-- Invariant recording that an augmented vector `w : Fin ((d + 1) + k) → K` is stored at
`s.index baseReg + 2 * c` (`baseReg = 69` for `w₁`, `71` for `wStar`). -/
def SavedAugVec {d k : Nat} (baseReg : Nat) (w : Fin ((d + 1) + k) → K) (s : Memory K) : Prop :=
  ∀ (c : Nat) (hc : c < (d + 1) + k), s.data (s.index baseReg + 2 * c) = w ⟨c, hc⟩

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LorFrameState.savedTape_A {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {P : K → Prop} {s : Memory K} (hs : LorFrameState A b F f₀ h h₀ P s)
    {r j : Nat} (hr : r < m) (hj : j < d) :
    s.data (s.index 67 + 2 * (s.index 3 + (r * d + j))) = A ⟨r, hr⟩ ⟨j, hj⟩ := by
  have hlt : r * d + j < m * d + m + k * d + k + d + 1 := by
    have : r * d + j < (r + 1) * d := by rw [Nat.succ_mul]; omega
    have : (r + 1) * d ≤ m * d := Nat.mul_le_mul_right d hr
    omega
  rw [hs.idxBaseOdd, hs.indexZero3, Nat.zero_add, hs.savedTape _ hlt]
  change ((singleLorentzInput A b F f₀ h h₀)[r * d + j]?).getD 0 = A ⟨r, hr⟩ ⟨j, hj⟩
  rw [singleLorentzInput_getElem?_A A b F f₀ h h₀ hr hj]; rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LorFrameState.savedTape_b {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {P : K → Prop} {s : Memory K} (hs : LorFrameState A b F f₀ h h₀ P s)
    {r : Nat} (hr : r < m) :
    s.data (s.index 67 + 2 * (s.index 55 + (0 * d + r))) = b ⟨r, hr⟩ := by
  rw [hs.idxBaseOdd, hs.idxOffB, Nat.zero_mul, Nat.zero_add,
    hs.savedTape (m * d + r) (by omega)]
  change ((singleLorentzInput A b F f₀ h h₀)[m * d + r]?).getD 0 = b ⟨r, hr⟩
  rw [singleLorentzInput_getElem?_b A b F f₀ h h₀ hr]; rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LorFrameState.savedTape_F {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {P : K → Prop} {s : Memory K} (hs : LorFrameState A b F f₀ h h₀ P s)
    {r j : Nat} (hr : r < k) (hj : j < d) :
    s.data (s.index 67 + 2 * (s.index 57 + (r * d + j))) = F ⟨r, hr⟩ ⟨j, hj⟩ := by
  have hlt : r * d + j < k * d := by
    have : r * d + j < (r + 1) * d := by rw [Nat.succ_mul]; omega
    have : (r + 1) * d ≤ k * d := Nat.mul_le_mul_right d hr
    omega
  rw [hs.idxBaseOdd, hs.idxOffF, hs.savedTape ((m * d + m) + (r * d + j)) (by omega)]
  change ((singleLorentzInput A b F f₀ h h₀)[(m * d + m) + (r * d + j)]?).getD 0 =
    F ⟨r, hr⟩ ⟨j, hj⟩
  rw [singleLorentzInput_getElem?_F A b F f₀ h h₀ hr hj]; rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LorFrameState.savedTape_f0 {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {P : K → Prop} {s : Memory K} (hs : LorFrameState A b F f₀ h h₀ P s)
    {r : Nat} (hr : r < k) :
    s.data (s.index 67 + 2 * (s.index 59 + (0 * d + r))) = f₀ ⟨r, hr⟩ := by
  rw [hs.idxBaseOdd, hs.idxOffF0, Nat.zero_mul, Nat.zero_add,
    hs.savedTape ((m * d + m + k * d) + r) (by omega)]
  change ((singleLorentzInput A b F f₀ h h₀)[(m * d + m + k * d) + r]?).getD 0 = f₀ ⟨r, hr⟩
  rw [singleLorentzInput_getElem?_f0 A b F f₀ h h₀ hr]; rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LorFrameState.savedTape_h {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {P : K → Prop} {s : Memory K} (hs : LorFrameState A b F f₀ h h₀ P s)
    {j : Nat} (hj : j < d) :
    s.data (s.index 67 + 2 * (s.index 61 + (0 * d + j))) = h ⟨j, hj⟩ := by
  rw [hs.idxBaseOdd, hs.idxOffH, Nat.zero_mul, Nat.zero_add,
    hs.savedTape ((m * d + m + k * d + k) + j) (by omega)]
  change ((singleLorentzInput A b F f₀ h h₀)[(m * d + m + k * d + k) + j]?).getD 0 = h ⟨j, hj⟩
  rw [singleLorentzInput_getElem?_h A b F f₀ h h₀ hj]; rfl

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem LorFrameState.savedTape_h0 {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {P : K → Prop} {s : Memory K} (hs : LorFrameState A b F f₀ h h₀ P s) :
    s.data (s.index 67 + 2 * (s.index 63 + (0 * d + 0))) = h₀ := by
  simp only [hs.idxBaseOdd, hs.idxOffH0, Nat.zero_mul, Nat.add_zero]
  rw [hs.savedTape (m * d + m + k * d + k + d) (by omega)]
  change ((singleLorentzInput A b F f₀ h h₀)[m * d + m + k * d + k + d]?).getD 0 = h₀
  rw [singleLorentzInput_getElem?_h0 A b F f₀ h h₀]; rfl

/-- Set `index[dst] := index[a] + index[b] + c` using scratch index register `5`
(requiring `dst ≠ 5`, `b ≠ 5`, `dst ≠ b`; `a = b` is allowed). -/
def addrAddConstSet (dst a b c : Nat) : Block :=
  .seq (.op (.addrCopy dst a))
    (.seq (Frame.addrAdd dst b 5) (addConstBlock c dst))

private theorem addrAddConstSet_correct {P : K → Prop} {dst a b c : Nat}
    (hdst5 : dst ≠ 5) (hb5 : b ≠ 5) (hdb : dst ≠ b)
    (s : Memory K) (hs : s.AllData P) :
    ∃ t steps, steps ≤ s.index b * 4 + c + 3 ∧
      Block.Eval (Memory.AllData P) (addrAddConstSet dst a b c) s steps t ∧
      t.data = s.data ∧
      t.index dst = s.index a + s.index b + c ∧
      ∀ r, r ≠ dst → r ≠ 5 → t.index r = s.index r := by
  obtain ⟨m1, e1, hd1, hi1, ho1⟩ := step_addrCopy_lor dst a s hs
  have hb1 : m1.index b = s.index b := ho1 b hdb.symm
  obtain ⟨m2, k2, hk2, e2, hd2, hi2, ho2⟩ :=
    Frame.addrAdd_correct (dst := dst) (addend := b) (tmp := 5)
      hdst5 hb5 hdb m1 e1.safe_end
  rw [hb1] at hk2
  rw [hi1, hb1] at hi2
  obtain ⟨t, e3, hd3, hi3, ho3⟩ := addConstBlock_lor_eval c dst m2 e2.safe_end
  rw [hi2] at hi3
  refine ⟨t, 1 + (k2 + c), by omega, e1.seq (e2.seq e3),
    hd3.trans (hd2.trans hd1), hi3,
    fun r hrd hr5 => (ho3 r hrd).trans ((ho2 r hrd hr5).trans (ho1 r hrd))⟩

def initLorDimsA : Block :=
  .seq (.op (.addrConst 3 0))
  (.seq (.op (.addrCopy 11 0))
  (.seq (.op (.addrCopy 13 1))
  (.seq (.op (.addrCopy 15 2))
  (.seq (addrAddConstSet 17 13 13 0)
  (.seq (.op (.incr 19 15))
  (.seq (addrAddConstSet 21 19 13 0)
  (.seq (addrAddConstSet 23 11 13 0)
  (.seq (addrAddConstSet 25 11 17 0)
  (.seq (.op (.incr 27 25))
    (.op (.incr 29 27)))))))))))

private theorem initLorDimsA_correct {P : K → Prop} {m k d : Nat}
    (s₀ : Memory K) (hm : s₀.index 0 = m) (hk : s₀.index 1 = k) (hd : s₀.index 2 = d)
    (hs₀ : s₀.AllData P) :
    ∃ sA kA, kA ≤ 32 * (m + k + d + 1) ∧
      Block.Eval (Memory.AllData P) initLorDimsA s₀ kA sA ∧
      sA.data = s₀.data ∧
      sA.index 3 = 0 ∧ sA.index 11 = m ∧ sA.index 13 = k ∧ sA.index 15 = d ∧
      sA.index 17 = k + k ∧ sA.index 19 = d + 1 ∧ sA.index 21 = (d + 1) + k ∧
      sA.index 23 = m + k ∧ sA.index 25 = m + (k + k) ∧
      sA.index 27 = (m + (k + k)) + 1 ∧ sA.index 29 = (m + (k + k)) + 2 ∧
      (∀ i, 2 ≤ i → sA.index (2 * i) = s₀.index (2 * i)) := by
  obtain ⟨s1, e1, hd1, hi1, ho1⟩ := step_addrConst_lor 3 0 s₀ hs₀
  obtain ⟨s2, e2, hd2, hi2, ho2⟩ := step_addrCopy_lor 11 0 s1 e1.safe_end
  rw [ho1 0 (by decide), hm] at hi2
  obtain ⟨s3, e3, hd3, hi3, ho3⟩ := step_addrCopy_lor 13 1 s2 e2.safe_end
  rw [ho2 1 (by decide), ho1 1 (by decide), hk] at hi3
  obtain ⟨s4, e4, hd4, hi4, ho4⟩ := step_addrCopy_lor 15 2 s3 e3.safe_end
  rw [ho3 2 (by decide), ho2 2 (by decide), ho1 2 (by decide), hd] at hi4
  have hs4_11 : s4.index 11 = m := (ho4 11 (by decide)).trans ((ho3 11 (by decide)).trans hi2)
  have hs4_13 : s4.index 13 = k := (ho4 13 (by decide)).trans hi3
  obtain ⟨s5, k5, hk5, e5, hd5, hi5, ho5⟩ :=
    addrAddConstSet_correct (dst := 17) (a := 13) (b := 13) (c := 0)
      (by decide) (by decide) (by decide) s4 e4.safe_end
  rw [hs4_13, Nat.add_zero] at hk5 hi5
  have hs5_15 : s5.index 15 = d := (ho5 15 (by decide) (by decide)).trans hi4
  obtain ⟨s6, e6, hd6, hi6, ho6⟩ := step_incr_lor 19 15 s5 e5.safe_end
  rw [hs5_15] at hi6
  have hs6_13 : s6.index 13 = k :=
    (ho6 13 (by decide)).trans ((ho5 13 (by decide) (by decide)).trans hs4_13)
  obtain ⟨s7, k7, hk7, e7, hd7, hi7, ho7⟩ :=
    addrAddConstSet_correct (dst := 21) (a := 19) (b := 13) (c := 0)
      (by decide) (by decide) (by decide) s6 e6.safe_end
  rw [hs6_13, Nat.add_zero] at hk7
  rw [hi6, hs6_13, Nat.add_zero] at hi7
  have hs7_11 : s7.index 11 = m :=
    (ho7 11 (by decide) (by decide)).trans
      ((ho6 11 (by decide)).trans ((ho5 11 (by decide) (by decide)).trans hs4_11))
  have hs7_13 : s7.index 13 = k := (ho7 13 (by decide) (by decide)).trans hs6_13
  obtain ⟨s8, k8, hk8, e8, hd8, hi8, ho8⟩ :=
    addrAddConstSet_correct (dst := 23) (a := 11) (b := 13) (c := 0)
      (by decide) (by decide) (by decide) s7 e7.safe_end
  rw [hs7_13, Nat.add_zero] at hk8
  rw [hs7_11, hs7_13, Nat.add_zero] at hi8
  have hs8_11 : s8.index 11 = m := (ho8 11 (by decide) (by decide)).trans hs7_11
  have hs8_17 : s8.index 17 = k + k :=
    (ho8 17 (by decide) (by decide)).trans
      ((ho7 17 (by decide) (by decide)).trans ((ho6 17 (by decide)).trans hi5))
  obtain ⟨s9, k9, hk9, e9, hd9, hi9, ho9⟩ :=
    addrAddConstSet_correct (dst := 25) (a := 11) (b := 17) (c := 0)
      (by decide) (by decide) (by decide) s8 e8.safe_end
  rw [hs8_17, Nat.add_zero] at hk9
  rw [hs8_11, hs8_17, Nat.add_zero] at hi9
  obtain ⟨s10, e10, hd10, hi10, ho10⟩ := step_incr_lor 27 25 s9 e9.safe_end
  rw [hi9] at hi10
  obtain ⟨s11, e11, hd11, hi11, ho11⟩ := step_incr_lor 29 27 s10 e10.safe_end
  rw [hi10] at hi11
  have hpres (r : Nat) (h3 : r ≠ 3) (h5 : r ≠ 5) (h11 : r ≠ 11) (h13 : r ≠ 13)
      (h15 : r ≠ 15) (h17 : r ≠ 17) (h19 : r ≠ 19) (h21 : r ≠ 21) (h23 : r ≠ 23)
      (h25 : r ≠ 25) (h27 : r ≠ 27) (h29 : r ≠ 29) : s11.index r = s₀.index r := by
    rw [ho11 r h29, ho10 r h27, ho9 r h25 h5, ho8 r h23 h5, ho7 r h21 h5, ho6 r h19,
      ho5 r h17 h5, ho4 r h15, ho3 r h13, ho2 r h11, ho1 r h3]
  refine ⟨s11, 1 + (1 + (1 + (1 + (k5 + (1 + (k7 + (k8 + (k9 + (1 + 1))))))))), by omega,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq e11))))))))),
    hd11.trans (hd10.trans (hd9.trans (hd8.trans (hd7.trans (hd6.trans
      (hd5.trans (hd4.trans (hd3.trans (hd2.trans hd1))))))))),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hi11,
    fun i _ => hpres (2 * i) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
  · rw [ho11 3 (by decide), ho10 3 (by decide), ho9 3 (by decide) (by decide),
      ho8 3 (by decide) (by decide), ho7 3 (by decide) (by decide), ho6 3 (by decide),
      ho5 3 (by decide) (by decide), ho4 3 (by decide), ho3 3 (by decide), ho2 3 (by decide), hi1]
  · rw [ho11 11 (by decide), ho10 11 (by decide), ho9 11 (by decide) (by decide), hs8_11]
  · rw [ho11 13 (by decide), ho10 13 (by decide), ho9 13 (by decide) (by decide),
      ho8 13 (by decide) (by decide), hs7_13]
  · rw [ho11 15 (by decide), ho10 15 (by decide), ho9 15 (by decide) (by decide),
      ho8 15 (by decide) (by decide), ho7 15 (by decide) (by decide), ho6 15 (by decide), hs5_15]
  · rw [ho11 17 (by decide), ho10 17 (by decide), ho9 17 (by decide) (by decide), hs8_17]
  · rw [ho11 19 (by decide), ho10 19 (by decide), ho9 19 (by decide) (by decide),
      ho8 19 (by decide) (by decide), ho7 19 (by decide) (by decide), hi6]
  · rw [ho11 21 (by decide), ho10 21 (by decide), ho9 21 (by decide) (by decide),
      ho8 21 (by decide) (by decide), hi7]
  · rw [ho11 23 (by decide), ho10 23 (by decide), ho9 23 (by decide) (by decide), hi8]
  · rw [ho11 25 (by decide), ho10 25 (by decide), hi9]
  · rw [ho11 27 (by decide), hi10]

def initLorDimsB1 : Block :=
  .seq (.op (.incr 41 11))
  (.seq (.op (.incr 43 41))
  (.seq (.op (.incr 45 43))
  (.seq (addrAddConstSet 47 45 13 0)
  (.seq (addrAddConstSet 49 45 17 0)
  (.seq (addrAddConstSet 51 49 13 0)
    (addrAddConstSet 53 49 17 0))))))

private theorem initLorDimsB1_correct {P : K → Prop} {m k d : Nat}
    (sA : Memory K) (hsA : sA.AllData P)
    (hi11 : sA.index 11 = m) (hi13 : sA.index 13 = k) (hi17 : sA.index 17 = k + k) :
    ∃ sB1 kB1, kB1 ≤ 28 * (m + k + d + 1) ∧
      Block.Eval (Memory.AllData P) initLorDimsB1 sA kB1 sB1 ∧
      sB1.data = sA.data ∧
      sB1.index 41 = m + 1 ∧ sB1.index 43 = m + 2 ∧ sB1.index 45 = m + 3 ∧
      sB1.index 47 = (m + 3) + k ∧ sB1.index 49 = (m + 3) + (k + k) ∧
      sB1.index 51 = ((m + 3) + (k + k)) + k ∧ sB1.index 53 = ((m + 3) + (k + k)) + (k + k) ∧
      (∀ r, r < 31 → r ≠ 5 → sB1.index r = sA.index r) ∧
      (∀ i, 2 ≤ i → sB1.index (2 * i) = sA.index (2 * i)) := by
  obtain ⟨s1, e1, hd1, hi1, ho1⟩ := step_incr_lor 41 11 sA hsA
  rw [hi11] at hi1
  obtain ⟨s2, e2, hd2, hi2, ho2⟩ := step_incr_lor 43 41 s1 e1.safe_end
  rw [hi1] at hi2
  obtain ⟨s3, e3, hd3, hi3, ho3⟩ := step_incr_lor 45 43 s2 e2.safe_end
  rw [hi2] at hi3
  have hlow3 (r : Nat) (hr : r < 31) : s3.index r = sA.index r := by
    rw [ho3 r (by omega), ho2 r (by omega), ho1 r (by omega)]
  obtain ⟨s4, k4, hk4, e4, hd4, hi4, ho4⟩ :=
    addrAddConstSet_correct (dst := 47) (a := 45) (b := 13) (c := 0)
      (by decide) (by decide) (by decide) s3 e3.safe_end
  rw [hlow3 13 (by decide), hi13, Nat.add_zero] at hk4
  rw [hi3, hlow3 13 (by decide), hi13, Nat.add_zero] at hi4
  have hlow4 (r : Nat) (hr : r < 31) (h5 : r ≠ 5) : s4.index r = sA.index r :=
    (ho4 r (by omega) h5).trans (hlow3 r hr)
  obtain ⟨s5, k5, hk5, e5, hd5, hi5, ho5⟩ :=
    addrAddConstSet_correct (dst := 49) (a := 45) (b := 17) (c := 0)
      (by decide) (by decide) (by decide) s4 e4.safe_end
  rw [hlow4 17 (by decide) (by decide), hi17, Nat.add_zero] at hk5
  rw [ho4 45 (by decide) (by decide), hi3, hlow4 17 (by decide) (by decide), hi17,
    Nat.add_zero] at hi5
  have hlow5 (r : Nat) (hr : r < 31) (h5 : r ≠ 5) : s5.index r = sA.index r :=
    (ho5 r (by omega) h5).trans (hlow4 r hr h5)
  obtain ⟨s6, k6, hk6, e6, hd6, hi6, ho6⟩ :=
    addrAddConstSet_correct (dst := 51) (a := 49) (b := 13) (c := 0)
      (by decide) (by decide) (by decide) s5 e5.safe_end
  rw [hlow5 13 (by decide) (by decide), hi13, Nat.add_zero] at hk6
  rw [hi5, hlow5 13 (by decide) (by decide), hi13, Nat.add_zero] at hi6
  have hlow6 (r : Nat) (hr : r < 31) (h5 : r ≠ 5) : s6.index r = sA.index r :=
    (ho6 r (by omega) h5).trans (hlow5 r hr h5)
  obtain ⟨s7, k7, hk7, e7, hd7, hi7, ho7⟩ :=
    addrAddConstSet_correct (dst := 53) (a := 49) (b := 17) (c := 0)
      (by decide) (by decide) (by decide) s6 e6.safe_end
  rw [hlow6 17 (by decide) (by decide), hi17, Nat.add_zero] at hk7
  rw [ho6 49 (by decide) (by decide), hi5, hlow6 17 (by decide) (by decide), hi17,
    Nat.add_zero] at hi7
  have hlow7 (r : Nat) (hr : r < 31) (h5 : r ≠ 5) : s7.index r = sA.index r :=
    (ho7 r (by omega) h5).trans (hlow6 r hr h5)
  have heven7 (i : Nat) (_ : 2 ≤ i) : s7.index (2 * i) = sA.index (2 * i) := by
    rw [ho7 (2 * i) (by omega) (by omega), ho6 (2 * i) (by omega) (by omega),
      ho5 (2 * i) (by omega) (by omega), ho4 (2 * i) (by omega) (by omega),
      ho3 (2 * i) (by omega), ho2 (2 * i) (by omega), ho1 (2 * i) (by omega)]
  refine ⟨s7, 1 + (1 + (1 + (k4 + (k5 + (k6 + k7))))), by omega,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7))))),
    hd7.trans (hd6.trans (hd5.trans (hd4.trans (hd3.trans (hd2.trans hd1))))),
    ?_, ?_, ?_, ?_, ?_, ?_, hi7, hlow7, heven7⟩
  · rw [ho7 41 (by decide) (by decide), ho6 41 (by decide) (by decide),
      ho5 41 (by decide) (by decide), ho4 41 (by decide) (by decide),
      ho3 41 (by decide), ho2 41 (by decide), hi1]
  · rw [ho7 43 (by decide) (by decide), ho6 43 (by decide) (by decide),
      ho5 43 (by decide) (by decide), ho4 43 (by decide) (by decide), ho3 43 (by decide), hi2]
  · rw [ho7 45 (by decide) (by decide), ho6 45 (by decide) (by decide),
      ho5 45 (by decide) (by decide), ho4 45 (by decide) (by decide), hi3]
  · rw [ho7 47 (by decide) (by decide), ho6 47 (by decide) (by decide),
      ho5 47 (by decide) (by decide), hi4]
  · rw [ho7 49 (by decide) (by decide), ho6 49 (by decide) (by decide), hi5]
  · rw [ho7 51 (by decide) (by decide), hi6]

def initLorDimsB2 : Block :=
  .seq (Frame.addrMul 55 11 15 5 7)
  (.seq (addrAddConstSet 57 55 11 0)
  (.seq (Frame.addrMul 37 13 15 5 7)
  (.seq (addrAddConstSet 59 57 37 0)
  (.seq (addrAddConstSet 61 59 13 0)
  (.seq (addrAddConstSet 63 61 15 0)
    (.op (.incr 65 63)))))))

private theorem initLorDimsB2_correct {P : K → Prop} {m k d : Nat}
    (s7 : Memory K) (hs7 : s7.AllData P)
    (hi11 : s7.index 11 = m) (hi13 : s7.index 13 = k) (hi15 : s7.index 15 = d) :
    ∃ sB kB2, kB2 ≤ 40 * (m + k + d + 1) ^ 2 ∧
      Block.Eval (Memory.AllData P) initLorDimsB2 s7 kB2 sB ∧
      sB.data = s7.data ∧
      sB.index 55 = m * d ∧ sB.index 57 = m * d + m ∧ sB.index 59 = m * d + m + k * d ∧
      sB.index 61 = m * d + m + k * d + k ∧ sB.index 63 = m * d + m + k * d + k + d ∧
      sB.index 65 = m * d + m + k * d + k + d + 1 ∧
      (∀ r, r < 55 → r ≠ 5 → r ≠ 7 → r ≠ 37 → sB.index r = s7.index r) ∧
      (∀ i, 2 ≤ i → sB.index (2 * i) = s7.index (2 * i)) := by
  obtain ⟨s8, k8, hk8, e8, hd8, hi8, ho8⟩ :=
    Frame.addrMul_correct (dst := 55) (a := 11) (b := 15) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) s7 hs7
  rw [hi11, hi15] at hk8 hi8
  have hlow8 (r : Nat) (hr : r < 55) (h5 : r ≠ 5) (h7 : r ≠ 7) : s8.index r = s7.index r :=
    ho8 r (by omega) h5 h7
  obtain ⟨s9, k9, hk9, e9, hd9, hi9, ho9⟩ :=
    addrAddConstSet_correct (dst := 57) (a := 55) (b := 11) (c := 0)
      (by decide) (by decide) (by decide) s8 e8.safe_end
  rw [hlow8 11 (by decide) (by decide) (by decide), hi11, Nat.add_zero] at hk9
  rw [hi8, hlow8 11 (by decide) (by decide) (by decide), hi11, Nat.add_zero] at hi9
  have hlow9 (r : Nat) (hr : r < 55) (h5 : r ≠ 5) (h7 : r ≠ 7) : s9.index r = s7.index r :=
    (ho9 r (by omega) h5).trans (hlow8 r hr h5 h7)
  obtain ⟨s10, k10, hk10, e10, hd10, hi10, ho10⟩ :=
    Frame.addrMul_correct (dst := 37) (a := 13) (b := 15) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) s9 e9.safe_end
  rw [hlow9 13 (by decide) (by decide) (by decide), hi13,
    hlow9 15 (by decide) (by decide) (by decide), hi15] at hk10 hi10
  have hlow10 (r : Nat) (hr : r < 55) (h5 : r ≠ 5) (h7 : r ≠ 7) (h37 : r ≠ 37) :
      s10.index r = s7.index r :=
    (ho10 r h37 h5 h7).trans (hlow9 r hr h5 h7)
  obtain ⟨s11, k11, hk11, e11, hd11, hi11_b, ho11⟩ :=
    addrAddConstSet_correct (dst := 59) (a := 57) (b := 37) (c := 0)
      (by decide) (by decide) (by decide) s10 e10.safe_end
  rw [hi10, Nat.add_zero] at hk11
  rw [ho10 57 (by decide) (by decide) (by decide), hi9, hi10, Nat.add_zero] at hi11_b
  have hlow11 (r : Nat) (hr : r < 55) (h5 : r ≠ 5) (h7 : r ≠ 7) (h37 : r ≠ 37) :
      s11.index r = s7.index r :=
    (ho11 r (by omega) h5).trans (hlow10 r hr h5 h7 h37)
  obtain ⟨s12, k12, hk12, e12, hd12, hi12, ho12⟩ :=
    addrAddConstSet_correct (dst := 61) (a := 59) (b := 13) (c := 0)
      (by decide) (by decide) (by decide) s11 e11.safe_end
  rw [hlow11 13 (by decide) (by decide) (by decide) (by decide), hi13, Nat.add_zero] at hk12
  rw [hi11_b, hlow11 13 (by decide) (by decide) (by decide) (by decide), hi13, Nat.add_zero] at hi12
  have hlow12 (r : Nat) (hr : r < 55) (h5 : r ≠ 5) (h7 : r ≠ 7) (h37 : r ≠ 37) :
      s12.index r = s7.index r :=
    (ho12 r (by omega) h5).trans (hlow11 r hr h5 h7 h37)
  obtain ⟨s13, k13, hk13, e13, hd13, hi13_b, ho13⟩ :=
    addrAddConstSet_correct (dst := 63) (a := 61) (b := 15) (c := 0)
      (by decide) (by decide) (by decide) s12 e12.safe_end
  rw [hlow12 15 (by decide) (by decide) (by decide) (by decide), hi15, Nat.add_zero] at hk13
  rw [hi12, hlow12 15 (by decide) (by decide) (by decide) (by decide), hi15, Nat.add_zero] at hi13_b
  obtain ⟨s14, e14, hd14, hi14, ho14⟩ := step_incr_lor 65 63 s13 e13.safe_end
  rw [hi13_b] at hi14
  have heven14 (i : Nat) (_ : 2 ≤ i) : s14.index (2 * i) = s7.index (2 * i) := by
    rw [ho14 (2 * i) (by omega), ho13 (2 * i) (by omega) (by omega),
      ho12 (2 * i) (by omega) (by omega), ho11 (2 * i) (by omega) (by omega),
      ho10 (2 * i) (by omega) (by omega) (by omega), ho9 (2 * i) (by omega) (by omega),
      ho8 (2 * i) (by omega) (by omega) (by omega)]
  have hS2 : m + k + d + 1 ≤ (m + k + d + 1) ^ 2 := by rw [pow_two]; nlinarith only
  have h1S2 : 1 ≤ (m + k + d + 1) ^ 2 := by omega
  have hkd2 : k * d ≤ (m + k + d + 1) ^ 2 := by rw [pow_two]; nlinarith only
  have hk8_2 : k8 ≤ 9 * (m + k + d + 1) ^ 2 := by rw [pow_two]; nlinarith only [hk8]
  have hk10_2 : k10 ≤ 9 * (m + k + d + 1) ^ 2 := by rw [pow_two]; nlinarith only [hk10]
  refine ⟨s14, k8 + (k9 + (k10 + (k11 + (k12 + (k13 + 1))))),
    by linarith only [hk8_2, hk9, hk10_2, hk11, hk12, hk13, hS2, h1S2, hkd2],
    e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq e14))))),
    hd14.trans (hd13.trans (hd12.trans (hd11.trans (hd10.trans (hd9.trans hd8))))),
    ?_, ?_, ?_, ?_, ?_, hi14,
    fun r hr h5 h7 h37 =>
      (ho14 r (by omega)).trans ((ho13 r (by omega) h5).trans (hlow12 r hr h5 h7 h37)),
    heven14⟩
  · rw [ho14 55 (by decide), ho13 55 (by decide) (by decide), ho12 55 (by decide) (by decide),
      ho11 55 (by decide) (by decide), ho10 55 (by decide) (by decide) (by decide),
      ho9 55 (by decide) (by decide), hi8]
  · rw [ho14 57 (by decide), ho13 57 (by decide) (by decide), ho12 57 (by decide) (by decide),
      ho11 57 (by decide) (by decide), ho10 57 (by decide) (by decide) (by decide), hi9]
  · rw [ho14 59 (by decide), ho13 59 (by decide) (by decide), ho12 59 (by decide) (by decide),
      hi11_b]
  · rw [ho14 61 (by decide), ho13 61 (by decide) (by decide), hi12]
  · rw [ho14 63 (by decide), hi13_b]

def initLorDimsB : Block := .seq initLorDimsB1 initLorDimsB2

private theorem initLorDimsB_correct {P : K → Prop} {m k d : Nat}
    (sA : Memory K) (hsA : sA.AllData P)
    (hi11 : sA.index 11 = m) (hi13 : sA.index 13 = k) (hi15 : sA.index 15 = d)
    (hi17 : sA.index 17 = k + k) :
    ∃ sB kB, kB ≤ 68 * (m + k + d + 1) ^ 2 ∧
      Block.Eval (Memory.AllData P) initLorDimsB sA kB sB ∧
      sB.data = sA.data ∧
      sB.index 41 = m + 1 ∧ sB.index 43 = m + 2 ∧ sB.index 45 = m + 3 ∧
      sB.index 47 = (m + 3) + k ∧ sB.index 49 = (m + 3) + (k + k) ∧
      sB.index 51 = ((m + 3) + (k + k)) + k ∧ sB.index 53 = ((m + 3) + (k + k)) + (k + k) ∧
      sB.index 55 = m * d ∧ sB.index 57 = m * d + m ∧ sB.index 59 = m * d + m + k * d ∧
      sB.index 61 = m * d + m + k * d + k ∧ sB.index 63 = m * d + m + k * d + k + d ∧
      sB.index 65 = m * d + m + k * d + k + d + 1 ∧
      (∀ r, r < 31 → r ≠ 5 → r ≠ 7 → sB.index r = sA.index r) ∧
      (∀ i, 2 ≤ i → sB.index (2 * i) = sA.index (2 * i)) := by
  obtain ⟨sB1, kB1, hkB1, eB1, hdB1, hi41, hi43, hi45, hi47, hi49, hi51, hi53, hlow1, hev1⟩ :=
    initLorDimsB1_correct (d := d) sA hsA hi11 hi13 hi17
  obtain ⟨sB, kB2, hkB2, eB2, hdB2, hi55, hi57, hi59, hi61, hi63, hi65, hlow2, hev2⟩ :=
    initLorDimsB2_correct sB1 eB1.safe_end
      ((hlow1 11 (by decide) (by decide)).trans hi11)
      ((hlow1 13 (by decide) (by decide)).trans hi13)
      ((hlow1 15 (by decide) (by decide)).trans hi15)
  have hS2 : m + k + d + 1 ≤ (m + k + d + 1) ^ 2 := by rw [pow_two]; nlinarith only
  refine ⟨sB, kB1 + kB2, by linarith only [hkB1, hkB2, hS2], eB1.seq eB2, hdB2.trans hdB1,
    (hlow2 41 (by decide) (by decide) (by decide) (by decide)).trans hi41,
    (hlow2 43 (by decide) (by decide) (by decide) (by decide)).trans hi43,
    (hlow2 45 (by decide) (by decide) (by decide) (by decide)).trans hi45,
    (hlow2 47 (by decide) (by decide) (by decide) (by decide)).trans hi47,
    (hlow2 49 (by decide) (by decide) (by decide) (by decide)).trans hi49,
    (hlow2 51 (by decide) (by decide) (by decide) (by decide)).trans hi51,
    (hlow2 53 (by decide) (by decide) (by decide) (by decide)).trans hi53,
    hi55, hi57, hi59, hi61, hi63, hi65,
    fun r hr h5 h7 => (hlow2 r (by omega) h5 h7 (by omega)).trans (hlow1 r hr h5),
    fun i hi => (hev2 i hi).trans (hev1 i hi)⟩

def initLorDimsC1 : Block :=
  .seq (addrAddConstSet 67 65 65 31)
  (.seq (addrAddConstSet 37 65 65 0)
  (.seq (addrAddConstSet 69 67 37 10)
  (.seq (addrAddConstSet 77 21 21 0)
  (.seq (addrAddConstSet 71 69 77 10)
  (.seq (addrAddConstSet 73 71 77 10)
  (.seq (addrAddConstSet 75 23 19 0)
    (.op (.addrConst 83 1))))))))

private theorem initLorDimsC1_correct {P : K → Prop} {m k d : Nat}
    (sB : Memory K) (hsB : sB.AllData P)
    (hi19 : sB.index 19 = d + 1) (hi21 : sB.index 21 = (d + 1) + k)
    (hi23 : sB.index 23 = m + k)
    (hi65 : sB.index 65 = m * d + m + k * d + k + d + 1) :
    let L0 := m * d + m + k * d + k + d + 1
    let D_aug := (d + 1) + k
    let baseOdd := 2 * L0 + 31
    let w1Odd := baseOdd + 2 * L0 + 10
    let wStarOdd := w1Odd + 2 * D_aug + 10
    let outOdd := wStarOdd + 2 * D_aug + 10
    ∃ sC1 kC1, kC1 ≤ 150 * (m + k + d + 1) ^ 2 ∧
      Block.Eval (Memory.AllData P) initLorDimsC1 sB kC1 sC1 ∧
      sC1.data = sB.data ∧
      sC1.index 67 = baseOdd ∧ sC1.index 69 = w1Odd ∧ sC1.index 71 = wStarOdd ∧
      sC1.index 73 = outOdd ∧ sC1.index 75 = (m + k) + (d + 1) ∧
      sC1.index 77 = 2 * D_aug ∧ sC1.index 83 = 1 ∧
      (∀ r, r < 67 → r ≠ 5 → r ≠ 37 → sC1.index r = sB.index r) ∧
      (∀ i, 2 ≤ i → sC1.index (2 * i) = sB.index (2 * i)) := by
  intro L0 D_aug baseOdd w1Odd wStarOdd outOdd
  have h65_L0 : sB.index 65 = L0 := hi65
  have h21_D : sB.index 21 = D_aug := hi21
  obtain ⟨s1, k1, hk1, e1, hd1, hi1, ho1⟩ :=
    addrAddConstSet_correct (dst := 67) (a := 65) (b := 65) (c := 31)
      (by decide) (by decide) (by decide) sB hsB
  rw [h65_L0] at hk1
  rw [h65_L0, ← Nat.two_mul] at hi1
  change s1.index 67 = baseOdd at hi1
  obtain ⟨s2, k2, hk2, e2, hd2, hi2, ho2⟩ :=
    addrAddConstSet_correct (dst := 37) (a := 65) (b := 65) (c := 0)
      (by decide) (by decide) (by decide) s1 e1.safe_end
  rw [ho1 65 (by decide) (by decide), h65_L0, Nat.add_zero] at hk2
  rw [ho1 65 (by decide) (by decide), h65_L0, Nat.add_zero, ← Nat.two_mul] at hi2
  obtain ⟨s3, k3, hk3, e3, hd3, hi3, ho3⟩ :=
    addrAddConstSet_correct (dst := 69) (a := 67) (b := 37) (c := 10)
      (by decide) (by decide) (by decide) s2 e2.safe_end
  rw [hi2] at hk3
  rw [ho2 67 (by decide) (by decide), hi1, hi2] at hi3
  change s3.index 69 = w1Odd at hi3
  have hlow3 (r : Nat) (hr : r < 67) (h5 : r ≠ 5) (h37 : r ≠ 37) : s3.index r = sB.index r := by
    rw [ho3 r (by omega) h5, ho2 r h37 h5, ho1 r (by omega) h5]
  obtain ⟨s4, k4, hk4, e4, hd4, hi4, ho4⟩ :=
    addrAddConstSet_correct (dst := 77) (a := 21) (b := 21) (c := 0)
      (by decide) (by decide) (by decide) s3 e3.safe_end
  rw [hlow3 21 (by decide) (by decide) (by decide), h21_D, Nat.add_zero] at hk4
  rw [hlow3 21 (by decide) (by decide) (by decide), h21_D, Nat.add_zero, ← Nat.two_mul] at hi4
  obtain ⟨s5, k5, hk5, e5, hd5, hi5, ho5⟩ :=
    addrAddConstSet_correct (dst := 71) (a := 69) (b := 77) (c := 10)
      (by decide) (by decide) (by decide) s4 e4.safe_end
  rw [hi4] at hk5
  rw [ho4 69 (by decide) (by decide), hi3, hi4] at hi5
  change s5.index 71 = wStarOdd at hi5
  obtain ⟨s6, k6, hk6, e6, hd6, hi6, ho6⟩ :=
    addrAddConstSet_correct (dst := 73) (a := 71) (b := 77) (c := 10)
      (by decide) (by decide) (by decide) s5 e5.safe_end
  rw [ho5 77 (by decide) (by decide), hi4] at hk6
  rw [hi5, ho5 77 (by decide) (by decide), hi4] at hi6
  change s6.index 73 = outOdd at hi6
  have hlow6 (r : Nat) (hr : r < 67) (h5 : r ≠ 5) (h37 : r ≠ 37) : s6.index r = sB.index r := by
    rw [ho6 r (by omega) h5, ho5 r (by omega) h5, ho4 r (by omega) h5, hlow3 r hr h5 h37]
  obtain ⟨s7, k7, hk7, e7, hd7, hi7, ho7⟩ :=
    addrAddConstSet_correct (dst := 75) (a := 23) (b := 19) (c := 0)
      (by decide) (by decide) (by decide) s6 e6.safe_end
  rw [hlow6 19 (by decide) (by decide) (by decide), hi19, Nat.add_zero] at hk7
  rw [hlow6 23 (by decide) (by decide) (by decide), hi23,
    hlow6 19 (by decide) (by decide) (by decide), hi19, Nat.add_zero] at hi7
  obtain ⟨s8, e8, hd8, hi8, ho8⟩ := step_addrConst_lor 83 1 s7 e7.safe_end
  have hL0_le : L0 ≤ 2 * (m + k + d + 1) ^ 2 := by dsimp [L0]; rw [pow_two]; nlinarith only
  have hS2 : m + k + d + 1 ≤ (m + k + d + 1) ^ 2 := by rw [pow_two]; nlinarith only
  have h1S2 : 1 ≤ (m + k + d + 1) ^ 2 := by omega
  have hD_le : D_aug ≤ (m + k + d + 1) ^ 2 := by dsimp [D_aug]; omega
  have hd1_le : d + 1 ≤ (m + k + d + 1) ^ 2 := by omega
  refine ⟨s8, k1 + (k2 + (k3 + (k4 + (k5 + (k6 + (k7 + 1)))))),
    by linarith only [hk1, hk2, hk3, hk4, hk5, hk6, hk7, hL0_le, hD_le, hd1_le, h1S2],
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq e8)))))),
    hd8.trans (hd7.trans (hd6.trans (hd5.trans (hd4.trans (hd3.trans (hd2.trans hd1)))))),
    ?_, ?_, ?_, ?_, ?_, ?_, hi8,
    fun r hr h5 h37 => (ho8 r (by omega)).trans ((ho7 r (by omega) h5).trans (hlow6 r hr h5 h37)),
    fun i _ => by
      rw [ho8 (2 * i) (by omega), ho7 (2 * i) (by omega) (by omega),
        ho6 (2 * i) (by omega) (by omega), ho5 (2 * i) (by omega) (by omega),
        ho4 (2 * i) (by omega) (by omega), ho3 (2 * i) (by omega) (by omega),
        ho2 (2 * i) (by omega) (by omega), ho1 (2 * i) (by omega) (by omega)]⟩
  · rw [ho8 67 (by decide), ho7 67 (by decide) (by decide), ho6 67 (by decide) (by decide),
      ho5 67 (by decide) (by decide), ho4 67 (by decide) (by decide),
      ho3 67 (by decide) (by decide), ho2 67 (by decide) (by decide), hi1]
  · rw [ho8 69 (by decide), ho7 69 (by decide) (by decide), ho6 69 (by decide) (by decide),
      ho5 69 (by decide) (by decide), ho4 69 (by decide) (by decide), hi3]
  · rw [ho8 71 (by decide), ho7 71 (by decide) (by decide), ho6 71 (by decide) (by decide), hi5]
  · rw [ho8 73 (by decide), ho7 73 (by decide) (by decide), hi6]
  · rw [ho8 75 (by decide), hi7]
  · rw [ho8 77 (by decide), ho7 77 (by decide) (by decide), ho6 77 (by decide) (by decide),
      ho5 77 (by decide) (by decide), hi4]

def initLorDimsC2 : Block :=
  .seq (.op (.addrConst 85 2))
  (.seq (addrAddConstSet 95 15 15 0)
  (.seq (addrAddConstSet 37 19 19 0)
  (.seq (addrAddConstSet 87 69 37 0)
  (.seq (addrAddConstSet 89 71 37 0)
  (.seq (addrAddConstSet 91 69 95 0)
  (.seq (addrAddConstSet 93 71 95 0)
    (addrAddConstSet 97 77 95 0)))))))

private theorem initLorDimsC2_correct {P : K → Prop} {m k d w1Odd wStarOdd D_aug : Nat}
    (s8 : Memory K) (hs8 : s8.AllData P)
    (hi15 : s8.index 15 = d) (hi19 : s8.index 19 = d + 1)
    (hi69 : s8.index 69 = w1Odd) (hi71 : s8.index 71 = wStarOdd)
    (hi77 : s8.index 77 = 2 * D_aug) :
    ∃ sC kC2, kC2 ≤ 60 * (m + k + d + 1) ∧
      Block.Eval (Memory.AllData P) initLorDimsC2 s8 kC2 sC ∧
      sC.data = s8.data ∧
      sC.index 85 = 2 ∧
      sC.index 87 = w1Odd + 2 * (d + 1) ∧ sC.index 89 = wStarOdd + 2 * (d + 1) ∧
      sC.index 91 = w1Odd + 2 * d ∧ sC.index 93 = wStarOdd + 2 * d ∧
      sC.index 95 = 2 * d ∧ sC.index 97 = 2 * D_aug + 2 * d ∧
      (∀ r, r < 85 → r ≠ 5 → r ≠ 37 → sC.index r = s8.index r) ∧
      (∀ i, 2 ≤ i → sC.index (2 * i) = s8.index (2 * i)) := by
  obtain ⟨s9, e9, hd9, hi9, ho9⟩ := step_addrConst_lor 85 2 s8 hs8
  obtain ⟨s10, k10, hk10, e10, hd10, hi10, ho10⟩ :=
    addrAddConstSet_correct (dst := 95) (a := 15) (b := 15) (c := 0)
      (by decide) (by decide) (by decide) s9 e9.safe_end
  rw [ho9 15 (by decide), hi15, Nat.add_zero] at hk10
  rw [ho9 15 (by decide), hi15, Nat.add_zero, ← Nat.two_mul] at hi10
  obtain ⟨s11, k11, hk11, e11, hd11, hi11, ho11⟩ :=
    addrAddConstSet_correct (dst := 37) (a := 19) (b := 19) (c := 0)
      (by decide) (by decide) (by decide) s10 e10.safe_end
  rw [ho10 19 (by decide) (by decide), ho9 19 (by decide), hi19, Nat.add_zero] at hk11
  rw [ho10 19 (by decide) (by decide), ho9 19 (by decide), hi19, Nat.add_zero, ← Nat.two_mul] at hi11
  have hlow11 (r : Nat) (hr : r < 85) (h5 : r ≠ 5) (h37 : r ≠ 37) : s11.index r = s8.index r := by
    rw [ho11 r h37 h5, ho10 r (by omega) h5, ho9 r (by omega)]
  have hs11_95 : s11.index 95 = 2 * d := (ho11 95 (by decide) (by decide)).trans hi10
  obtain ⟨s12, k12, hk12, e12, hd12, hi12, ho12⟩ :=
    addrAddConstSet_correct (dst := 87) (a := 69) (b := 37) (c := 0)
      (by decide) (by decide) (by decide) s11 e11.safe_end
  rw [hi11, Nat.add_zero] at hk12
  rw [hlow11 69 (by decide) (by decide) (by decide), hi69, hi11, Nat.add_zero] at hi12
  obtain ⟨s13, k13, hk13, e13, hd13, hi13, ho13⟩ :=
    addrAddConstSet_correct (dst := 89) (a := 71) (b := 37) (c := 0)
      (by decide) (by decide) (by decide) s12 e12.safe_end
  rw [ho12 37 (by decide) (by decide), hi11, Nat.add_zero] at hk13
  rw [ho12 71 (by decide) (by decide), hlow11 71 (by decide) (by decide) (by decide), hi71,
    ho12 37 (by decide) (by decide), hi11, Nat.add_zero] at hi13
  obtain ⟨s14, k14, hk14, e14, hd14, hi14, ho14⟩ :=
    addrAddConstSet_correct (dst := 91) (a := 69) (b := 95) (c := 0)
      (by decide) (by decide) (by decide) s13 e13.safe_end
  rw [ho13 95 (by decide) (by decide), ho12 95 (by decide) (by decide), hs11_95,
    Nat.add_zero] at hk14
  rw [ho13 69 (by decide) (by decide), ho12 69 (by decide) (by decide),
    hlow11 69 (by decide) (by decide) (by decide), hi69,
    ho13 95 (by decide) (by decide), ho12 95 (by decide) (by decide), hs11_95,
    Nat.add_zero] at hi14
  obtain ⟨s15, k15, hk15, e15, hd15, hi15_c, ho15⟩ :=
    addrAddConstSet_correct (dst := 93) (a := 71) (b := 95) (c := 0)
      (by decide) (by decide) (by decide) s14 e14.safe_end
  rw [ho14 95 (by decide) (by decide), ho13 95 (by decide) (by decide),
    ho12 95 (by decide) (by decide), hs11_95, Nat.add_zero] at hk15
  rw [ho14 71 (by decide) (by decide), ho13 71 (by decide) (by decide),
    ho12 71 (by decide) (by decide), hlow11 71 (by decide) (by decide) (by decide), hi71,
    ho14 95 (by decide) (by decide), ho13 95 (by decide) (by decide),
    ho12 95 (by decide) (by decide), hs11_95, Nat.add_zero] at hi15_c
  obtain ⟨s16, k16, hk16, e16, hd16, hi16, ho16⟩ :=
    addrAddConstSet_correct (dst := 97) (a := 77) (b := 95) (c := 0)
      (by decide) (by decide) (by decide) s15 e15.safe_end
  rw [ho15 95 (by decide) (by decide), ho14 95 (by decide) (by decide),
    ho13 95 (by decide) (by decide), ho12 95 (by decide) (by decide), hs11_95,
    Nat.add_zero] at hk16
  rw [ho15 77 (by decide) (by decide), ho14 77 (by decide) (by decide),
    ho13 77 (by decide) (by decide), ho12 77 (by decide) (by decide),
    hlow11 77 (by decide) (by decide) (by decide), hi77,
    ho15 95 (by decide) (by decide), ho14 95 (by decide) (by decide),
    ho13 95 (by decide) (by decide), ho12 95 (by decide) (by decide), hs11_95,
    Nat.add_zero] at hi16
  have htail (r : Nat) (hr : r < 87) (h5 : r ≠ 5) : s16.index r = s11.index r := by
    rw [ho16 r (by omega) h5, ho15 r (by omega) h5, ho14 r (by omega) h5,
      ho13 r (by omega) h5, ho12 r (by omega) h5]
  refine ⟨s16, 1 + (k10 + (k11 + (k12 + (k13 + (k14 + (k15 + k16)))))), by omega,
    e9.seq (e10.seq (e11.seq (e12.seq (e13.seq (e14.seq (e15.seq e16)))))),
    hd16.trans (hd15.trans (hd14.trans (hd13.trans (hd12.trans (hd11.trans (hd10.trans hd9)))))),
    ?_, ?_, ?_, ?_, ?_, ?_, hi16,
    fun r hr h5 h37 => (htail r (by omega) h5).trans (hlow11 r hr h5 h37),
    fun i _ => by
      rw [ho16 (2 * i) (by omega) (by omega), ho15 (2 * i) (by omega) (by omega),
        ho14 (2 * i) (by omega) (by omega), ho13 (2 * i) (by omega) (by omega),
        ho12 (2 * i) (by omega) (by omega), ho11 (2 * i) (by omega) (by omega),
        ho10 (2 * i) (by omega) (by omega), ho9 (2 * i) (by omega)]⟩
  · rw [htail 85 (by decide) (by decide), ho11 85 (by decide) (by decide),
      ho10 85 (by decide) (by decide), hi9]
  · rw [ho16 87 (by decide) (by decide), ho15 87 (by decide) (by decide),
      ho14 87 (by decide) (by decide), ho13 87 (by decide) (by decide), hi12]
  · rw [ho16 89 (by decide) (by decide), ho15 89 (by decide) (by decide),
      ho14 89 (by decide) (by decide), hi13]
  · rw [ho16 91 (by decide) (by decide), ho15 91 (by decide) (by decide), hi14]
  · rw [ho16 93 (by decide) (by decide), hi15_c]
  · rw [ho16 95 (by decide) (by decide), ho15 95 (by decide) (by decide),
      ho14 95 (by decide) (by decide), ho13 95 (by decide) (by decide),
      ho12 95 (by decide) (by decide), hs11_95]

def initLorDimsC : Block := .seq initLorDimsC1 initLorDimsC2

private theorem initLorDimsC_correct {P : K → Prop} {m k d : Nat}
    (sB : Memory K) (hsB : sB.AllData P)
    (hi15 : sB.index 15 = d) (hi19 : sB.index 19 = d + 1)
    (hi21 : sB.index 21 = (d + 1) + k) (hi23 : sB.index 23 = m + k)
    (hi65 : sB.index 65 = m * d + m + k * d + k + d + 1) :
    let L0 := m * d + m + k * d + k + d + 1
    let D_aug := (d + 1) + k
    let baseOdd := 2 * L0 + 31
    let w1Odd := baseOdd + 2 * L0 + 10
    let wStarOdd := w1Odd + 2 * D_aug + 10
    let outOdd := wStarOdd + 2 * D_aug + 10
    ∃ sC kC, kC ≤ 210 * (m + k + d + 1) ^ 2 ∧
      Block.Eval (Memory.AllData P) initLorDimsC sB kC sC ∧
      sC.data = sB.data ∧
      sC.index 67 = baseOdd ∧ sC.index 69 = w1Odd ∧ sC.index 71 = wStarOdd ∧
      sC.index 73 = outOdd ∧ sC.index 75 = (m + k) + (d + 1) ∧ sC.index 77 = 2 * D_aug ∧
      sC.index 83 = 1 ∧ sC.index 85 = 2 ∧
      sC.index 87 = w1Odd + 2 * (d + 1) ∧ sC.index 89 = wStarOdd + 2 * (d + 1) ∧
      sC.index 91 = w1Odd + 2 * d ∧ sC.index 93 = wStarOdd + 2 * d ∧
      sC.index 95 = 2 * d ∧ sC.index 97 = 2 * D_aug + 2 * d ∧
      (∀ r, r < 67 → r ≠ 5 → r ≠ 37 → sC.index r = sB.index r) ∧
      (∀ i, 2 ≤ i → sC.index (2 * i) = sB.index (2 * i)) := by
  intro L0 D_aug baseOdd w1Odd wStarOdd outOdd
  obtain ⟨sC1, kC1, hkC1, eC1, hdC1, hi67, hi69, hi71, hi73, hi75, hi77, hi83, hlow1, hev1⟩ :=
    initLorDimsC1_correct sB hsB hi19 hi21 hi23 hi65
  obtain ⟨sC, kC2, hkC2, eC2, hdC2, hi85, hi87, hi89, hi91, hi93, hi95, hi97, hlow2, hev2⟩ :=
    initLorDimsC2_correct (m := m) (k := k) sC1 eC1.safe_end
      ((hlow1 15 (by decide) (by decide) (by decide)).trans hi15)
      ((hlow1 19 (by decide) (by decide) (by decide)).trans hi19)
      hi69 hi71 hi77
  have hS2 : m + k + d + 1 ≤ (m + k + d + 1) ^ 2 := by rw [pow_two]; nlinarith only
  refine ⟨sC, kC1 + kC2, by linarith only [hkC1, hkC2, hS2], eC1.seq eC2, hdC2.trans hdC1,
    (hlow2 67 (by decide) (by decide) (by decide)).trans hi67,
    (hlow2 69 (by decide) (by decide) (by decide)).trans hi69,
    (hlow2 71 (by decide) (by decide) (by decide)).trans hi71,
    (hlow2 73 (by decide) (by decide) (by decide)).trans hi73,
    (hlow2 75 (by decide) (by decide) (by decide)).trans hi75,
    (hlow2 77 (by decide) (by decide) (by decide)).trans hi77,
    (hlow2 83 (by decide) (by decide) (by decide)).trans hi83,
    hi85, hi87, hi89, hi91, hi93, hi95, hi97,
    fun r hr h5 h37 => (hlow2 r (by omega) h5 h37).trans (hlow1 r hr h5 h37),
    fun i hi => (hev2 i hi).trans (hev1 i hi)⟩

private structure LorDimsABPost (m k d : Nat) (s₀ sB : Memory K) : Prop where
  hdata : sB.data = s₀.data
  hi11 : sB.index 11 = m
  hi13 : sB.index 13 = k
  hi15 : sB.index 15 = d
  hi17 : sB.index 17 = k + k
  hi19 : sB.index 19 = d + 1
  hi21 : sB.index 21 = (d + 1) + k
  hi23 : sB.index 23 = m + k
  hi25 : sB.index 25 = m + (k + k)
  hi27 : sB.index 27 = (m + (k + k)) + 1
  hi29 : sB.index 29 = (m + (k + k)) + 2
  hi41 : sB.index 41 = m + 1
  hi43 : sB.index 43 = m + 2
  hi45 : sB.index 45 = m + 3
  hi47 : sB.index 47 = (m + 3) + k
  hi49 : sB.index 49 = (m + 3) + (k + k)
  hi51 : sB.index 51 = ((m + 3) + (k + k)) + k
  hi53 : sB.index 53 = ((m + 3) + (k + k)) + (k + k)
  hi55 : sB.index 55 = m * d
  hi57 : sB.index 57 = m * d + m
  hi59 : sB.index 59 = m * d + m + k * d
  hi61 : sB.index 61 = m * d + m + k * d + k
  hi63 : sB.index 63 = m * d + m + k * d + k + d
  hi65 : sB.index 65 = m * d + m + k * d + k + d + 1
  heven : ∀ i, 2 ≤ i → sB.index (2 * i) = s₀.index (2 * i)

private theorem initLorDimsAB_correct {P : K → Prop} {m k d : Nat}
    (s₀ : Memory K) (hm : s₀.index 0 = m) (hk : s₀.index 1 = k) (hd : s₀.index 2 = d)
    (hs₀ : s₀.AllData P) :
    ∃ sB kAB, kAB ≤ 100 * (m + k + d + 1) ^ 2 ∧
      Block.Eval (Memory.AllData P) (.seq initLorDimsA initLorDimsB) s₀ kAB sB ∧
      LorDimsABPost m k d s₀ sB := by
  obtain ⟨sA, kA, hkA, eA, hdA, _, hi11, hi13, hi15, hi17, hi19, hi21, hi23, hi25, hi27, hi29,
    hevA⟩ := initLorDimsA_correct s₀ hm hk hd hs₀
  obtain ⟨sB, kB, hkB, eB, hdB, hi41, hi43, hi45, hi47, hi49, hi51, hi53, hi55, hi57, hi59,
    hi61, hi63, hi65, hlowB, hevB⟩ :=
    initLorDimsB_correct sA eA.safe_end hi11 hi13 hi15 hi17
  have hkeep (r : Nat) (hr : r < 31 ∧ r ≠ 5 ∧ r ≠ 7) : sB.index r = sA.index r :=
    hlowB r hr.1 hr.2.1 hr.2.2
  have hS2 : m + k + d + 1 ≤ (m + k + d + 1) ^ 2 := by rw [pow_two]; nlinarith only
  exact ⟨sB, kA + kB, by linarith only [hkA, hkB, hS2], eA.seq eB,
    { hdata := hdB.trans hdA
      hi11 := (hkeep 11 (by decide)).trans hi11
      hi13 := (hkeep 13 (by decide)).trans hi13
      hi15 := (hkeep 15 (by decide)).trans hi15
      hi17 := (hkeep 17 (by decide)).trans hi17
      hi19 := (hkeep 19 (by decide)).trans hi19
      hi21 := (hkeep 21 (by decide)).trans hi21
      hi23 := (hkeep 23 (by decide)).trans hi23
      hi25 := (hkeep 25 (by decide)).trans hi25
      hi27 := (hkeep 27 (by decide)).trans hi27
      hi29 := (hkeep 29 (by decide)).trans hi29
      hi41 := hi41, hi43 := hi43, hi45 := hi45, hi47 := hi47, hi49 := hi49
      hi51 := hi51, hi53 := hi53, hi55 := hi55, hi57 := hi57, hi59 := hi59
      hi61 := hi61, hi63 := hi63, hi65 := hi65
      heven := fun i hi => (hevB i hi).trans (hevA i hi) }⟩

private structure LorDimsPost (m k d : Nat) (s₀ sC : Memory K) : Prop where
  ab : LorDimsABPost m k d s₀ sC
  hi67 : sC.index 67 = 2 * (m * d + m + k * d + k + d + 1) + 31
  hi69 : sC.index 69 = (2 * (m * d + m + k * d + k + d + 1) + 31) +
    2 * (m * d + m + k * d + k + d + 1) + 10
  hi71 : sC.index 71 = ((2 * (m * d + m + k * d + k + d + 1) + 31) +
    2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10
  hi73 : sC.index 73 = (((2 * (m * d + m + k * d + k + d + 1) + 31) +
    2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) + 2 * ((d + 1) + k) + 10
  hi75 : sC.index 75 = (m + k) + (d + 1)
  hi77 : sC.index 77 = 2 * ((d + 1) + k)
  hi83 : sC.index 83 = 1
  hi85 : sC.index 85 = 2
  hi87 : sC.index 87 = ((2 * (m * d + m + k * d + k + d + 1) + 31) +
    2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * (d + 1)
  hi89 : sC.index 89 = (((2 * (m * d + m + k * d + k + d + 1) + 31) +
    2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) + 2 * (d + 1)
  hi91 : sC.index 91 = ((2 * (m * d + m + k * d + k + d + 1) + 31) +
    2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * d
  hi93 : sC.index 93 = (((2 * (m * d + m + k * d + k + d + 1) + 31) +
    2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) + 2 * d
  hi95 : sC.index 95 = 2 * d
  hi97 : sC.index 97 = 2 * ((d + 1) + k) + 2 * d

private theorem initLorDimsABC_correct {P : K → Prop} {m k d : Nat}
    (s₀ : Memory K) (hm : s₀.index 0 = m) (hk : s₀.index 1 = k) (hd : s₀.index 2 = d)
    (hs₀ : s₀.AllData P) :
    ∃ sC kABC, kABC ≤ 310 * (m + k + d + 1) ^ 2 ∧
      Block.Eval (Memory.AllData P)
        (.seq initLorDimsA (.seq initLorDimsB initLorDimsC)) s₀ kABC sC ∧
      LorDimsPost m k d s₀ sC := by
  obtain ⟨sB, kAB, hkAB, eAB, hAB⟩ := initLorDimsAB_correct s₀ hm hk hd hs₀
  obtain ⟨eA, eB⟩ : ∃ k1 k2 sA, kAB = k1 + k2 ∧
      Block.Eval (Memory.AllData P) initLorDimsA s₀ k1 sA ∧
      Block.Eval (Memory.AllData P) initLorDimsB sA k2 sB := by
    cases eAB with
    | seq h1 h2 => exact ⟨_, _, _, rfl, h1, h2⟩
  rcases eB with ⟨k2, sA, hk_eq, h1, h2⟩
  obtain ⟨sC, kC, hkC, eC, hdC, hi67, hi69, hi71, hi73, hi75, hi77, hi83, hi85,
    hi87, hi89, hi91, hi93, hi95, hi97, hlowC, hevC⟩ :=
    initLorDimsC_correct sB h2.safe_end hAB.hi15 hAB.hi19 hAB.hi21 hAB.hi23 hAB.hi65
  have hkeep (r : Nat) (hr : r < 67 ∧ r ≠ 5 ∧ r ≠ 37) : sC.index r = sB.index r :=
    hlowC r hr.1 hr.2.1 hr.2.2
  subst hk_eq
  exact ⟨sC, eA + (k2 + kC), by linarith only [hkAB, hkC], h1.seq (h2.seq eC),
    { ab :=
        { hdata := hdC.trans hAB.hdata
          hi11 := (hkeep 11 (by decide)).trans hAB.hi11
          hi13 := (hkeep 13 (by decide)).trans hAB.hi13
          hi15 := (hkeep 15 (by decide)).trans hAB.hi15
          hi17 := (hkeep 17 (by decide)).trans hAB.hi17
          hi19 := (hkeep 19 (by decide)).trans hAB.hi19
          hi21 := (hkeep 21 (by decide)).trans hAB.hi21
          hi23 := (hkeep 23 (by decide)).trans hAB.hi23
          hi25 := (hkeep 25 (by decide)).trans hAB.hi25
          hi27 := (hkeep 27 (by decide)).trans hAB.hi27
          hi29 := (hkeep 29 (by decide)).trans hAB.hi29
          hi41 := (hkeep 41 (by decide)).trans hAB.hi41
          hi43 := (hkeep 43 (by decide)).trans hAB.hi43
          hi45 := (hkeep 45 (by decide)).trans hAB.hi45
          hi47 := (hkeep 47 (by decide)).trans hAB.hi47
          hi49 := (hkeep 49 (by decide)).trans hAB.hi49
          hi51 := (hkeep 51 (by decide)).trans hAB.hi51
          hi53 := (hkeep 53 (by decide)).trans hAB.hi53
          hi55 := (hkeep 55 (by decide)).trans hAB.hi55
          hi57 := (hkeep 57 (by decide)).trans hAB.hi57
          hi59 := (hkeep 59 (by decide)).trans hAB.hi59
          hi61 := (hkeep 61 (by decide)).trans hAB.hi61
          hi63 := (hkeep 63 (by decide)).trans hAB.hi63
          hi65 := (hkeep 65 (by decide)).trans hAB.hi65
          heven := fun i hi => (hevC i hi).trans (hAB.heven i hi) }
      hi67 := hi67, hi69 := hi69, hi71 := hi71, hi73 := hi73, hi75 := hi75, hi77 := hi77
      hi83 := hi83, hi85 := hi85, hi87 := hi87, hi89 := hi89, hi91 := hi91, hi93 := hi93
      hi95 := hi95, hi97 := hi97 }⟩

/-- Initialize the odd-bank frame for `compileSingleLorentz`, save `singleLorentzInput` into
strided odd scalar registers, and clear the entire even scalar and address banks. -/
def initLorFrameBlock : Block :=
  .seq (.seq initLorDimsA (.seq initLorDimsB initLorDimsC))
    (.seq (Frame.saveTapeToOddBank 65 67)
      (.seq (.op (.addrCopy 39 69))
        (Frame.clearEvenBank 39)))

private structure LorInitPost (m k d : Nat) (P : K → Prop) (s₀ t : Memory K) : Prop where
  hall : t.AllData P
  hd3 : t.data 3 = 0
  hi3 : t.index 3 = 0
  dims : LorDimsPost m k d t t
  hsaved : ∀ j < m * d + m + k * d + k + d + 1,
    t.data ((2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * j) = s₀.data j
  heven_lt : ∀ i < (2 * (m * d + m + k * d + k + d + 1) + 31) +
      2 * (m * d + m + k * d + k + d + 1) + 10,
    t.data (2 * i) = 0 ∧ t.index (2 * i) = 0
  heven_ge : ∀ i ≥ (2 * (m * d + m + k * d + k + d + 1) + 31) +
      2 * (m * d + m + k * d + k + d + 1) + 10,
    t.data (2 * i) = s₀.data (2 * i) ∧ t.index (2 * i) = s₀.index (2 * i)

private theorem initLorFrameBlock_aux {P : K → Prop} {m k d : Nat}
    (s₀ : Memory K) (hm : s₀.index 0 = m) (hk : s₀.index 1 = k) (hd : s₀.index 2 = d)
    (hP0 : P 0) (hs₀ : s₀.AllData P) :
    ∃ t steps, steps ≤ polyBound 700 2 (m + k + d) ∧
      Block.Eval (Memory.AllData P) initLorFrameBlock s₀ steps t ∧
      LorInitPost m k d P s₀ t := by
  obtain ⟨sC, kABC, hkABC, eABC, hC⟩ := initLorDimsABC_correct s₀ hm hk hd hs₀
  obtain ⟨sD, kD, hkD, eD, _, hsavedD, hfarD, hoD⟩ :=
    Frame.saveTapeToOddBank_correct (lenReg := 65) (baseReg := 67)
      (by decide) (by decide) (by decide) (by decide)
      sC (by rw [hC.ab.hi65, hC.hi67]; omega) hP0 eABC.safe_end
  rw [hC.ab.hi65] at hkD
  rw [hC.ab.hi65, hC.hi67] at hsavedD hfarD
  obtain ⟨sE, eE, hdE, hi39_E, hoE⟩ := step_addrCopy_lor 39 69 sD eD.safe_end
  rw [hoD 69 (by decide) (by decide), hC.hi69] at hi39_E
  obtain ⟨t, kF, hkF, eF, hd3_t, hi3_t, heven_lt, heven_ge, hoddD_t, hoddI_t⟩ :=
    Frame.clearEvenBank_correct (countReg := 39)
      (by decide) (by decide) (by decide) (by decide) sE hP0 eE.safe_end
  rw [hi39_E] at hkF heven_lt heven_ge
  have hkeep (r : Nat) (hr : r % 2 = 1 ∧ r ≠ 3 ∧ r ≠ 5 ∧ r ≠ 7 ∧ r ≠ 39) :
      t.index r = sC.index r := by
    rw [hoddI_t r hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1, hoE r hr.2.2.2.2, hoD r hr.2.2.1 hr.2.2.2.1]
  have hL0_le : m * d + m + k * d + k + d + 1 ≤ 2 * (m + k + d + 1) ^ 2 := by
    rw [pow_two]; nlinarith only
  have h1S2 : 1 ≤ (m + k + d + 1) ^ 2 := by
    have : m + k + d + 1 ≤ (m + k + d + 1) ^ 2 := by rw [pow_two]; nlinarith only
    omega
  refine ⟨t, kABC + (kD + (1 + kF)),
    by unfold polyBound; linarith only [hkABC, hkD, hkF, hL0_le, h1S2],
    eABC.seq (eD.seq (eE.seq eF)),
    { hall := eF.safe_end
      hd3 := hd3_t
      hi3 := hi3_t
      dims :=
        { ab :=
            { hdata := rfl
              hi11 := (hkeep 11 (by decide)).trans hC.ab.hi11
              hi13 := (hkeep 13 (by decide)).trans hC.ab.hi13
              hi15 := (hkeep 15 (by decide)).trans hC.ab.hi15
              hi17 := (hkeep 17 (by decide)).trans hC.ab.hi17
              hi19 := (hkeep 19 (by decide)).trans hC.ab.hi19
              hi21 := (hkeep 21 (by decide)).trans hC.ab.hi21
              hi23 := (hkeep 23 (by decide)).trans hC.ab.hi23
              hi25 := (hkeep 25 (by decide)).trans hC.ab.hi25
              hi27 := (hkeep 27 (by decide)).trans hC.ab.hi27
              hi29 := (hkeep 29 (by decide)).trans hC.ab.hi29
              hi41 := (hkeep 41 (by decide)).trans hC.ab.hi41
              hi43 := (hkeep 43 (by decide)).trans hC.ab.hi43
              hi45 := (hkeep 45 (by decide)).trans hC.ab.hi45
              hi47 := (hkeep 47 (by decide)).trans hC.ab.hi47
              hi49 := (hkeep 49 (by decide)).trans hC.ab.hi49
              hi51 := (hkeep 51 (by decide)).trans hC.ab.hi51
              hi53 := (hkeep 53 (by decide)).trans hC.ab.hi53
              hi55 := (hkeep 55 (by decide)).trans hC.ab.hi55
              hi57 := (hkeep 57 (by decide)).trans hC.ab.hi57
              hi59 := (hkeep 59 (by decide)).trans hC.ab.hi59
              hi61 := (hkeep 61 (by decide)).trans hC.ab.hi61
              hi63 := (hkeep 63 (by decide)).trans hC.ab.hi63
              hi65 := (hkeep 65 (by decide)).trans hC.ab.hi65
              heven := fun _ _ => rfl }
          hi67 := (hkeep 67 (by decide)).trans hC.hi67
          hi69 := (hkeep 69 (by decide)).trans hC.hi69
          hi71 := (hkeep 71 (by decide)).trans hC.hi71
          hi73 := (hkeep 73 (by decide)).trans hC.hi73
          hi75 := (hkeep 75 (by decide)).trans hC.hi75
          hi77 := (hkeep 77 (by decide)).trans hC.hi77
          hi83 := (hkeep 83 (by decide)).trans hC.hi83
          hi85 := (hkeep 85 (by decide)).trans hC.hi85
          hi87 := (hkeep 87 (by decide)).trans hC.hi87
          hi89 := (hkeep 89 (by decide)).trans hC.hi89
          hi91 := (hkeep 91 (by decide)).trans hC.hi91
          hi93 := (hkeep 93 (by decide)).trans hC.hi93
          hi95 := (hkeep 95 (by decide)).trans hC.hi95
          hi97 := (hkeep 97 (by decide)).trans hC.hi97 }
      hsaved := fun j hj => by
        have hdecomp : (2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * j =
            2 * ((m * d + m + k * d + k + d + 1) + j + 15) + 1 := by omega
        rw [hdecomp, hoddD_t ((m * d + m + k * d + k + d + 1) + j + 15) (by omega),
          hdE, ← hdecomp, hsavedD j hj, hC.ab.hdata]
      heven_lt := heven_lt
      heven_ge := fun i hi => by
        obtain ⟨hd_eq, hi_eq⟩ := heven_ge i hi
        refine ⟨?_, ?_⟩
        · rw [hd_eq, hdE, hfarD (2 * i) (by omega), hC.ab.hdata]
        · have hi2 : 2 ≤ i := by omega
          rw [hi_eq, hoE (2 * i) (by omega), hoD (2 * i) (by omega) (by omega),
            hC.ab.heven i hi2] }⟩

theorem initLorFrameBlock_correct {P : K → Prop} {m k d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (hP0 : P 0)
    (hs₀ : (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)).memory.AllData P) :
    ∃ t steps, steps ≤ polyBound 700 2 (m + k + d) ∧
      Block.Eval (Memory.AllData P) initLorFrameBlock
        (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)).memory steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      (∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0) := by
  obtain ⟨t, steps, hsteps, heval, hp⟩ :=
    initLorFrameBlock_aux (m := m) (k := k) (d := d)
      (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)).memory rfl rfl rfl hP0 hs₀
  refine ⟨t, steps, hsteps, heval,
    { allData := hp.hall, dataZero3 := hp.hd3, indexZero3 := hp.hi3,
      idxM := hp.dims.ab.hi11, idxK := hp.dims.ab.hi13, idxD := hp.dims.ab.hi15,
      idx2K := hp.dims.ab.hi17, idxD1 := hp.dims.ab.hi19, idxDAug := hp.dims.ab.hi21,
      idxMK := hp.dims.ab.hi23, idxM2K := hp.dims.ab.hi25, idxM2K1 := hp.dims.ab.hi27,
      idxM0 := hp.dims.ab.hi29, idxM1 := hp.dims.ab.hi41, idxM2 := hp.dims.ab.hi43,
      idxM3 := hp.dims.ab.hi45, idxM3K := hp.dims.ab.hi47, idxMAug := hp.dims.ab.hi49,
      idxMAugK := hp.dims.ab.hi51, idxMBdry := hp.dims.ab.hi53, idxOffB := hp.dims.ab.hi55,
      idxOffF := hp.dims.ab.hi57, idxOffF0 := hp.dims.ab.hi59, idxOffH := hp.dims.ab.hi61,
      idxOffH0 := hp.dims.ab.hi63, idxL0 := hp.dims.ab.hi65, idxBaseOdd := hp.dims.hi67,
      idxW1Odd := hp.dims.hi69, idxWStarOdd := hp.dims.hi71, idxOutOdd := hp.dims.hi73,
      idxS := hp.dims.hi75, idx2DAug := hp.dims.hi77, idxOne := hp.dims.hi83,
      idxTwo := hp.dims.hi85, idxU1Odd := hp.dims.hi87, idxUStarOdd := hp.dims.hi89,
      idxS1Odd := hp.dims.hi91, idxSStarOdd := hp.dims.hi93, idxEvenS := hp.dims.hi95,
      idxEvenRayS := hp.dims.hi97,
      savedTape := fun j hj => (hp.hsaved j hj).trans rfl },
    fun i => ?_⟩
  by_cases hlt : i < (2 * (m * d + m + k * d + k + d + 1) + 31) +
      2 * (m * d + m + k * d + k + d + 1) + 10
  · exact hp.heven_lt i hlt
  · obtain ⟨hd_eq, hi_eq⟩ := hp.heven_ge i (Nat.le_of_not_lt hlt)
    refine ⟨hd_eq.trans ?_, hi_eq.trans ?_⟩
    · have hlen := singleLorentzInput_length A b F f₀ h h₀
      have hnone : (singleLorentzInput A b F f₀ h h₀)[2 * i]? = none :=
        List.getElem?_eq_none (by rw [hlen]; omega)
      exact (hnone ▸ rfl : ((singleLorentzInput A b F f₀ h h₀)[2 * i]?).getD 0 = 0)
    · have hnone : ([m, k, d] : List Nat)[2 * i]? = none :=
        List.getElem?_eq_none (by change 3 ≤ 2 * i; omega)
      exact (hnone ▸ rfl : (([m, k, d] : List Nat)[2 * i]?).getD 0 = 0)

/-- Compile-time exponent for post-subroutine even-bank reset in `compileSingleLorentz`. -/
def lorClearExp (eSub : Nat) : Nat := max eSub 2

/-- Compile-time coefficient for post-subroutine even-bank reset in `compileSingleLorentz`. -/
def lorClearCoef (pSub : Program) (cSub eSub : Nat) : Nat :=
  addressBudget pSub + cSub * 5 ^ lorClearExp eSub + 55

/-- Step-bound polynomial coefficient for `resetLorEvenBank pSub cSub eSub`. -/
def lorResetBoundCoef (pSub : Program) (cSub eSub : Nat) : Nat :=
  16 * lorClearCoef pSub cSub eSub +
    (lorClearExp eSub + 1) * (2 ^ (lorClearExp eSub + 1) * 9 + 5) + 12

/-- Every even address `2 * i` with
`i ≥ lorClearCoef pSub cSub eSub * ((m + k) + (d + 1)) ^ lorClearExp eSub` is provably zero after
simulating any `pSub` trace on `[M_dim, D_dim]` with `tape.length ≤ 50 * ((m + k) + (d + 1)) ^ 2`
and `M_dim + D_dim + 1 ≤ 5 * ((m + k) + (d + 1))`. -/
theorem lor_even_zero_above_clearBound {pSub : Program} {cSub eSub m k d M_dim D_dim k_sub : Nat}
    {tape : List K} {tr_sub : Fin (k_sub + 1) → State K}
    (htape : tape.length ≤ 50 * ((m + k) + (d + 1)) ^ 2)
    (hdim : M_dim + D_dim + 1 ≤ 5 * ((m + k) + (d + 1)))
    (htrace : Trace pSub (start [M_dim, D_dim] tape) k_sub tr_sub)
    (hk_sub : k_sub ≤ polyBound cSub eSub (M_dim + D_dim))
    (f : Memory K) {i : Nat}
    (hi : lorClearCoef pSub cSub eSub * ((m + k) + (d + 1)) ^ lorClearExp eSub ≤ i) :
    (Call.pack (tr_sub (Fin.last k_sub)).memory f).data (2 * i) = 0 ∧
      (Call.pack (tr_sub (Fin.last k_sub)).memory f).index (2 * i) = 0 := by
  let S := (m + k) + (d + 1)
  let S' := M_dim + D_dim + 1
  let E := lorClearExp eSub
  let B_init := addressBudget pSub + 50 * S ^ 2 + 2
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS'1 : 1 ≤ S' := by dsimp [S']; omega
  have hSE : 1 ≤ S ^ E := Nat.one_le_pow E S hS1
  have hS_le_50S2 : S' ≤ 50 * S ^ 2 := by
    have h1 : S ≤ S ^ 2 := by simpa using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2)
    have h2 : S' ≤ 5 * S := hdim
    omega
  have hinit_fp : Footprint B_init (start [M_dim, D_dim] tape) :=
    Footprint.initial [M_dim, D_dim] tape
      (htape.trans (by dsimp [B_init, S]; omega))
      (by dsimp [B_init]; omega)
      (fun a ha => by
        have haS' : a ≤ S' := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> (dsimp [S']; omega)
        dsimp [B_init]; omega)
  have hend_fp : Footprint (B_init + k_sub) (tr_sub (Fin.last k_sub)) := by
    simpa using
      trace_footprint (by dsimp [B_init]; omega : addressBudget pSub ≤ B_init)
        hinit_fp htrace (Fin.last k_sub)
  have h50S2_le : 50 * S ^ 2 ≤ 50 * S ^ E :=
    Nat.mul_le_mul_left 50 (Nat.pow_le_pow_right hS1 (le_max_right eSub 2))
  have hk_le : k_sub ≤ (cSub * 5 ^ E) * S ^ E := by
    have h1 : S' ^ eSub ≤ (5 * S) ^ E :=
      (Nat.pow_le_pow_left hdim eSub).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ 5 * S) (le_max_left eSub 2))
    calc
      k_sub ≤ cSub * S' ^ eSub := hk_sub
      _ ≤ cSub * (5 * S) ^ E := Nat.mul_le_mul_left cSub h1
      _ = (cSub * 5 ^ E) * S ^ E := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hbudget_le : addressBudget pSub + 3 ≤ (addressBudget pSub + 3) * S ^ E := by
    simpa using Nat.mul_le_mul_left (addressBudget pSub + 3) hSE
  have hlt_W : B_init + k_sub < lorClearCoef pSub cSub eSub * S ^ E := by
    have hsum : B_init + k_sub + 1 ≤ lorClearCoef pSub cSub eSub * S ^ E := by
      calc
        B_init + k_sub + 1 = (addressBudget pSub + 3) + 50 * S ^ 2 + k_sub := by
          dsimp [B_init]; omega
        _ ≤ (addressBudget pSub + 3) * S ^ E + 50 * S ^ E + (cSub * 5 ^ E) * S ^ E :=
          Nat.add_le_add (Nat.add_le_add hbudget_le h50S2_le) hk_le
        _ ≤ (addressBudget pSub + cSub * 5 ^ E + 55) * S ^ E := by ring_nf; omega
    exact Nat.lt_of_succ_le hsum
  have hlt_i : B_init + k_sub < i := lt_of_lt_of_le hlt_W hi
  refine ⟨?_, ?_⟩
  · rw [Call.data_even]
    exact hend_fp.data_zero i hlt_i
  · rw [Call.index_even]
    change 2 * (tr_sub (Fin.last k_sub)).index i = 0
    simp [hend_fp.index_zero i hlt_i]

/-- Reset the even register bank up to
`lorClearCoef pSub cSub eSub * ((m + k) + (d + 1)) ^ lorClearExp eSub` using `index[75] = S`. -/
def resetLorEvenBank (pSub : Program) (cSub eSub : Nat) : Block :=
  .seq (Frame.addrPowConst (lorClearExp eSub) 37 75 39 5 7)
  (.seq (.op (.addrConst 35 (lorClearCoef pSub cSub eSub)))
  (.seq (Frame.addrMul 39 35 37 5 7)
    (Frame.clearEvenBank 39)))

theorem resetLorEvenBank_correct {P : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (pSub : Program) (cSub eSub : Nat) (hP0 : P 0)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (hfar_zero : ∀ i, lorClearCoef pSub cSub eSub * ((m + k) + (d + 1)) ^ lorClearExp eSub ≤ i →
      s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t steps,
      steps ≤ polyBound (lorResetBoundCoef pSub cSub eSub) (lorClearExp eSub + 1) (m + k + d) ∧
      Block.Eval (Memory.AllData P) (resetLorEvenBank pSub cSub eSub) s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      (∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0) ∧
      (∀ j, 2 * j + 1 ≠ 3 → t.data (2 * j + 1) = s.data (2 * j + 1)) := by
  let S := (m + k) + (d + 1)
  let E := lorClearExp eSub
  let C := lorClearCoef pSub cSub eSub
  obtain ⟨m1, k1, hk1, e1, hd1, hi37_1, ho1⟩ :=
    Frame.addrPowConst_correct (e := E) (dst := 37) (base := 75) (acc := 39)
      (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) s hframe.allData
  rw [hframe.idxS] at hk1 hi37_1
  obtain ⟨m2, e2, hd2, hi35_2, ho2⟩ := step_addrConst_lor 35 C m1 e1.safe_end
  have hm2_37 : m2.index 37 = S ^ E := (ho2 37 (by decide)).trans hi37_1
  obtain ⟨m3, k3, hk3, e3, hd3, hi39_3, ho3⟩ :=
    Frame.addrMul_correct (dst := 39) (a := 35) (b := 37) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) m2 e2.safe_end
  rw [hi35_2, hm2_37] at hk3 hi39_3
  obtain ⟨t, k4, hk4, e4, hd3_t, hi3_t, heven_lt, heven_ge, hoddD_t, hoddI_t⟩ :=
    Frame.clearEvenBank_correct (countReg := 39)
      (by decide) (by decide) (by decide) (by decide) m3 hP0 e3.safe_end
  rw [hi39_3] at hk4 heven_lt heven_ge
  have hm3_data : m3.data = s.data := hd3.trans (hd2.trans hd1)
  have ht_oddD_no3 (j : Nat) (hj3 : 2 * j + 1 ≠ 3) : t.data (2 * j + 1) = s.data (2 * j + 1) :=
    (hoddD_t j hj3).trans (congrFun hm3_data (2 * j + 1))
  have ht_frame : LorFrameState A b F f₀ h h₀ P t :=
    LorFrameState.preserve hframe e4.safe_end hd3_t hi3_t
      (fun j _ => by
        have hdecomp :
            (2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * j =
              2 * ((m * d + m + k * d + k + d + 1) + j + 15) + 1 := by omega
        rw [hdecomp]
        exact ht_oddD_no3 _ (by omega))
      (fun r hodd hr3 hns => by
        have hr5 : r ≠ 5 := by rintro rfl; exact hns (by decide)
        have hr7 : r ≠ 7 := by rintro rfl; exact hns (by decide)
        have hr35 : r ≠ 35 := by rintro rfl; exact hns (by decide)
        have hr37 : r ≠ 37 := by rintro rfl; exact hns (by decide)
        have hr39 : r ≠ 39 := by rintro rfl; exact hns (by decide)
        rw [hoddI_t r hodd hr3 hr5 hr7, ho3 r hr39 hr5 hr7, ho2 r hr35,
          ho1 r hr37 hr39 hr5 hr7])
  have heven_all (i : Nat) : t.data (2 * i) = 0 ∧ t.index (2 * i) = 0 := by
    by_cases hlt : i < C * S ^ E
    · exact heven_lt i hlt
    · obtain ⟨hd_eq, hi_eq⟩ := heven_ge i (Nat.le_of_not_lt hlt)
      obtain ⟨hfd, hfi⟩ := hfar_zero i (Nat.le_of_not_lt hlt)
      refine ⟨?_, ?_⟩
      · rw [hd_eq, hm3_data, hfd]
      · rw [hi_eq, ho3 (2 * i) (by omega) (by omega) (by omega), ho2 (2 * i) (by omega),
          ho1 (2 * i) (by omega) (by omega) (by omega) (by omega), hfi]
  have hS_eq : S = m + k + d + 1 := by dsimp [S]; omega
  have hS1 : 1 ≤ S := by omega
  have hSE1 : 1 ≤ S ^ E := Nat.one_le_pow E S hS1
  have hSE_succ : S ^ E ≤ S ^ (E + 1) := Nat.pow_le_pow_right hS1 (Nat.le_succ E)
  have hSE1_pos : 1 ≤ S ^ (E + 1) := Nat.one_le_pow (E + 1) S hS1
  have hpow_S1 : (S + 1) ^ (E + 1) ≤ 2 ^ (E + 1) * S ^ (E + 1) := by
    calc
      (S + 1) ^ (E + 1) ≤ (2 * S) ^ (E + 1) := Nat.pow_le_pow_left (by omega) (E + 1)
      _ = 2 ^ (E + 1) * S ^ (E + 1) := Nat.mul_pow 2 S (E + 1)
  have hk1_bound : k1 ≤ ((E + 1) * (2 ^ (E + 1) * 9 + 5)) * S ^ (E + 1) := by
    have hinner : (S + 1) ^ (E + 1) * 9 + 5 ≤ (2 ^ (E + 1) * 9 + 5) * S ^ (E + 1) := by
      calc
        (S + 1) ^ (E + 1) * 9 + 5
          ≤ (2 ^ (E + 1) * S ^ (E + 1)) * 9 + 5 * S ^ (E + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right 9 hpow_S1) (by omega)
        _ = (2 ^ (E + 1) * 9 + 5) * S ^ (E + 1) := by ring
    calc
      k1 ≤ (E + 1) * ((S + 1) ^ (E + 1) * 9 + 5) := hk1
      _ ≤ (E + 1) * ((2 ^ (E + 1) * 9 + 5) * S ^ (E + 1)) := Nat.mul_le_mul_left (E + 1) hinner
      _ = ((E + 1) * (2 ^ (E + 1) * 9 + 5)) * S ^ (E + 1) := (Nat.mul_assoc _ _ _).symm
  have hk3_bound : k3 ≤ (9 * C + 3) * S ^ (E + 1) := by
    have hfac : S ^ E * 4 + 5 ≤ 9 * S ^ E := by omega
    calc
      k3 ≤ C * (S ^ E * 4 + 5) + 3 := hk3
      _ ≤ C * (9 * S ^ E) + 3 * S ^ E := Nat.add_le_add (Nat.mul_le_mul_left C hfac) (by omega)
      _ = (9 * C + 3) * S ^ E := by ring
      _ ≤ (9 * C + 3) * S ^ (E + 1) := Nat.mul_le_mul_left _ hSE_succ
  have hk4_bound : k4 ≤ (7 * C + 5) * S ^ (E + 1) := by
    calc
      k4 ≤ (C * S ^ E) * 7 + 5 := hk4
      _ ≤ (7 * C) * S ^ E + 5 * S ^ E := by
        refine Nat.add_le_add ?_ (by omega)
        rw [Nat.mul_comm (C * S ^ E) 7, ← Nat.mul_assoc]
      _ = (7 * C + 5) * S ^ E := by ring
      _ ≤ (7 * C + 5) * S ^ (E + 1) := Nat.mul_le_mul_left _ hSE_succ
  refine ⟨t, k1 + (1 + (k3 + k4)), ?_, e1.seq (e2.seq (e3.seq e4)),
    ht_frame, heven_all, ht_oddD_no3⟩
  unfold polyBound lorResetBoundCoef
  rw [← hS_eq]
  have hconst : 1 ≤ 4 * S ^ (E + 1) := by omega
  calc
    k1 + (1 + (k3 + k4)) = k1 + k3 + k4 + 1 := by omega
    _ ≤ ((E + 1) * (2 ^ (E + 1) * 9 + 5)) * S ^ (E + 1) + (9 * C + 3) * S ^ (E + 1) +
        (7 * C + 5) * S ^ (E + 1) + 4 * S ^ (E + 1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hk1_bound hk3_bound) hk4_bound) hconst
    _ = (16 * C + (E + 1) * (2 ^ (E + 1) * 9 + 5) + 12) * S ^ (E + 1) := by ring

/-! ### Sequential Even-Bank Stream Combinators (`EvenPrefix`) -/

/-- Invariant stating that `even[0 .. tape.length - 1]` contains `tape`, all higher even scalar
slots are `0`, all even index registers are `0`, and `index[39] = 2 * tape.length`. -/
def EvenPrefix (tape : List K) (s : Memory K) : Prop :=
  s.index 39 = 2 * tape.length ∧
    (∀ i, s.data (2 * i) = (tape[i]?).getD 0) ∧
    (∀ i, s.index (2 * i) = 0)

def startEvenStream : Block := .op (.addrConst 39 0)

theorem startEvenStream_correct {P : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t, Block.Eval (Memory.AllData P) startEvenStream s 1 t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      EvenPrefix ([] : List K) t ∧
      (∀ idx, idx % 2 = 1 → t.data idx = s.data idx) := by
  obtain ⟨t, e, hd, hi39, ho⟩ := step_addrConst_lor 39 0 s hframe.allData
  have hfr : LorFrameState A b F f₀ h h₀ P t :=
    LorFrameState.preserve hframe e.safe_end
      (by rw [hd, hframe.dataZero3])
      ((ho 3 (by decide)).trans hframe.indexZero3)
      (fun _ _ => by rw [hd])
      (fun r _ _ hns => ho r (by rintro rfl; exact hns (by decide)))
  refine ⟨t, e, hfr, ⟨by simp [hi39], fun i => by rw [hd, (heven i).1]; rfl,
    fun i => (ho (2 * i) (by omega)).trans (heven i).2⟩,
    fun idx _ => by rw [hd]⟩

def writeEvenStreamLoop (loopReg lenReg : Nat) (valBody : Block) : Block :=
  Block.forRange loopReg lenReg
    (.seq valBody (.seq (.op (.store 39 1))
      (.seq (.op (.incr 39 39)) (.op (.incr 39 39)))))

private theorem writeEvenStreamLoop_correct {P : K → Prop} {m k d R : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {loopReg lenReg B_step : Nat} {valBody : Block}
    (hloop_odd : loopReg = 31 ∨ loopReg = 33)
    (hlen_odd : lenReg % 2 = 1) (_hlen3 : lenReg ≠ 3) (hlen_ns : ¬ IsLorScratchIdx lenReg)
    (v : Fin R → K) (pref : List K)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (hR : s.index lenReg = R) (hpref : EvenPrefix pref s)
    (hbody : ∀ (j : Nat) (hj : j < R) (m_st : Memory K),
      LorFrameState A b F f₀ h h₀ P m_st →
      m_st.index loopReg = j →
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → m_st.data idx = s.data idx) →
      (∀ r, r % 2 = 1 → r ≠ loopReg → r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 35 → r ≠ 37 → r ≠ 39 →
        m_st.index r = s.index r) →
      ∃ m1 k1, k1 ≤ B_step ∧
        Block.Eval (Memory.AllData P) valBody m_st k1 m1 ∧
        m1.data 1 = v ⟨j, hj⟩ ∧
        (∀ idx, idx ≠ 1 → m1.data idx = m_st.data idx) ∧
        (∀ reg, reg ≠ 5 → reg ≠ 7 → reg ≠ 9 → reg ≠ 35 → reg ≠ 37 →
          m1.index reg = m_st.index reg)) :
    ∃ t steps, steps ≤ R * (B_step + 6) + 2 ∧
      Block.Eval (Memory.AllData P) (writeEvenStreamLoop loopReg lenReg valBody) s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      EvenPrefix (pref ++ List.ofFn v) t ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → t.data idx = s.data idx) ∧
      (∀ r, r % 2 = 1 → r ≠ loopReg → r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 35 → r ≠ 37 → r ≠ 39 →
        t.index r = s.index r) := by
  have hloop_ne_len : loopReg ≠ lenReg := by
    rintro rfl
    rcases hloop_odd with rfl | rfl <;> exact hlen_ns (by decide)
  let I : Nat → Memory K → Prop := fun j m_st =>
    LorFrameState A b F f₀ h h₀ P m_st ∧
      m_st.index loopReg = j ∧
      EvenPrefix (pref ++ (List.ofFn v).take j) m_st ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → m_st.data idx = s.data idx) ∧
      (∀ r, r % 2 = 1 → r ≠ loopReg → r ≠ 5 → r ≠ 7 → r ≠ 9 → r ≠ 35 → r ≠ 37 → r ≠ 39 →
        m_st.index r = s.index r)
  have hI0 : I 0 (s.putIndex loopReg 0) := by
    have hfr0 : LorFrameState A b F f₀ h h₀ P (s.putIndex loopReg 0) :=
      LorFrameState.preserve hframe hframe.allData hframe.dataZero3
        (by simp [Memory.putIndex, show (3 : Nat) ≠ loopReg by rcases hloop_odd with rfl | rfl <;> decide,
          hframe.indexZero3])
        (fun _ _ => rfl)
        (fun r _ _ hns => by
          have hr : r ≠ loopReg := by
            rintro rfl
            rcases hloop_odd with rfl | rfl <;> exact hns (by decide)
          simp [Memory.putIndex, hr])
    have hep0 : EvenPrefix (pref ++ (List.ofFn v).take 0) (s.putIndex loopReg 0) := by
      simp only [List.take_zero, List.append_nil]
      refine ⟨?_, hpref.2.1, fun i => ?_⟩
      · have h39 : (39 : Nat) ≠ loopReg := by rcases hloop_odd with rfl | rfl <;> decide
        simpa [Memory.putIndex, h39] using hpref.1
      · have hev : 2 * i ≠ loopReg := by rcases hloop_odd with rfl | rfl <;> omega
        simpa [Memory.putIndex, hev] using hpref.2.2 i
    exact ⟨hfr0, by simp, hep0, fun _ _ _ => rfl,
      fun r _ hrl _ _ _ _ _ _ => by simp [Memory.putIndex, hrl]⟩
  obtain ⟨t, steps, hsteps, erun, htI⟩ :=
    Block.Eval.forRange_invariant loopReg lenReg R (B_step + 3) I s hframe.allData hI0
      (fun j m_st ⟨hfr_j, hj_loop, _, _, hidx_j⟩ =>
        ⟨hfr_j.allData, hj_loop,
          (hidx_j lenReg hlen_odd hloop_ne_len.symm
            (by rintro rfl; exact hlen_ns (by decide))
            (by rintro rfl; exact hlen_ns (by decide))
            (by rintro rfl; exact hlen_ns (by decide))
            (by rintro rfl; exact hlen_ns (by decide))
            (by rintro rfl; exact hlen_ns (by decide))
            (by rintro rfl; exact hlen_ns (by decide))).trans hR⟩)
      (fun j hj m_st ⟨hfr_j, hj_loop, hep_j, hodd_j, hidx_j⟩ => by
        obtain ⟨m1, k1, hk1, e1, hd1_1, hrest1, ho1⟩ :=
          hbody j hj m_st hfr_j hj_loop hodd_j hidx_j
        have hlen_take_j : (pref ++ (List.ofFn v).take j).length = pref.length + j := by
          simp [Nat.le_of_lt hj]
        have hm1_39 : m1.index 39 = 2 * (pref.length + j) := by
          rw [ho1 39 (by decide) (by decide) (by decide) (by decide) (by decide), hep_j.1,
            hlen_take_j]
        obtain ⟨m2, e2, hd2, hi2⟩ := step_store_lor 39 1 m1 e1.safe_end
        obtain ⟨m3, e3, hd3, hi3_39, ho3⟩ := step_incr_lor 39 39 m2 e2.safe_end
        obtain ⟨m4, e4, hd4, hi4_39, ho4⟩ := step_incr_lor 39 39 m3 e3.safe_end
        have hm4_data :
            m4.data = Function.update m1.data (2 * (pref.length + j)) (v ⟨j, hj⟩) := by
          rw [hd4, hd3, hd2, hm1_39, hd1_1]
        have hm4_39 : m4.index 39 = 2 * (pref.length + (j + 1)) := by
          rw [hi4_39, hi3_39, hi2, hm1_39]; omega
        have hloop_ne39 : loopReg ≠ 39 := by rcases hloop_odd with rfl | rfl <;> decide
        have hm4_loop : m4.index loopReg = j := by
          rw [ho4 loopReg hloop_ne39, ho3 loopReg hloop_ne39, hi2,
            ho1 loopReg
              (by rcases hloop_odd with rfl | rfl <;> decide)
              (by rcases hloop_odd with rfl | rfl <;> decide)
              (by rcases hloop_odd with rfl | rfl <;> decide)
              (by rcases hloop_odd with rfl | rfl <;> decide)
              (by rcases hloop_odd with rfl | rfl <;> decide),
            hj_loop]
        have hkeep4 (r : Nat) (hr39 : r ≠ 39) (hr5 : r ≠ 5) (hr7 : r ≠ 7)
            (hr9 : r ≠ 9) (hr35 : r ≠ 35) (hr37 : r ≠ 37) : m4.index r = m_st.index r := by
          rw [ho4 r hr39, ho3 r hr39, hi2, ho1 r hr5 hr7 hr9 hr35 hr37]
        have hodd4 (idx : Nat) (hodd : idx % 2 = 1) (h1 : idx ≠ 1) :
            m4.data idx = s.data idx := by
          rw [hm4_data, Function.update_of_ne (by omega), hrest1 idx h1, hodd_j idx hodd h1]
        refine ⟨m4, k1 + (1 + (1 + 1)), by omega, e1.seq (e2.seq (e3.seq e4)), ?_⟩
        rw [hm4_loop]
        have h3_ne_loop : (3 : Nat) ≠ loopReg := by rcases hloop_odd with rfl | rfl <;> decide
        have hfr_next : LorFrameState A b F f₀ h h₀ P (m4.putIndex loopReg (j + 1)) :=
          LorFrameState.preserve hfr_j (e4.safe_end)
            (by
              simp only [Memory.putIndex]
              exact (hodd4 3 (by decide) (by decide)).trans
                ((hodd_j 3 (by decide) (by decide)).symm.trans hfr_j.dataZero3))
            (by
              simp only [Memory.putIndex, ne_eq, h3_ne_loop, not_false_eq_true,
                Function.update_of_ne]
              exact (hkeep4 3 (by decide) (by decide) (by decide) (by decide)
                (by decide) (by decide)).trans hfr_j.indexZero3)
            (fun u _ => by
              simp only [Memory.putIndex]
              rw [hm4_data, Function.update_of_ne (by omega), hrest1 _ (by omega)])
            (fun r _ _ hns => by
              have hrl : r ≠ loopReg := by
                rintro rfl
                rcases hloop_odd with rfl | rfl <;> exact hns (by decide)
              simp only [Memory.putIndex, ne_eq, hrl, not_false_eq_true, Function.update_of_ne]
              exact hkeep4 r
                (by rintro rfl; exact hns (by decide))
                (by rintro rfl; exact hns (by decide))
                (by rintro rfl; exact hns (by decide))
                (by rintro rfl; exact hns (by decide))
                (by rintro rfl; exact hns (by decide))
                (by rintro rfl; exact hns (by decide)))
        have hep_next : EvenPrefix (pref ++ (List.ofFn v).take (j + 1))
            (m4.putIndex loopReg (j + 1)) := by
          refine ⟨?_, ?_, ?_⟩
          · simp only [Memory.putIndex, ne_eq, hloop_ne39.symm, not_false_eq_true,
              Function.update_of_ne, hm4_39, List.length_append, List.length_take,
              List.length_ofFn, Nat.min_eq_left (Nat.succ_le_of_lt hj)]
          · intro i
            simp only [Memory.putIndex]
            rw [hm4_data]
            rcases lt_trichotomy i (pref.length + j) with hlt | rfl | hgt
            · rw [Function.update_of_ne (by omega), hrest1 (2 * i) (by omega), hep_j.2.1 i]
              by_cases hip : i < pref.length
              · rw [List.getElem?_append_left hip, List.getElem?_append_left hip]
              · have hge : pref.length ≤ i := Nat.le_of_not_lt hip
                rw [List.getElem?_append_right hge, List.getElem?_append_right hge,
                  List.getElem?_take_of_lt (by omega), List.getElem?_take_of_lt (by omega)]
            · rw [Function.update_self, List.getElem?_append_right (by omega),
                Nat.add_sub_cancel_left, List.getElem?_take_of_lt (Nat.lt_succ_self j)]
              simp [hj]
            · rw [Function.update_of_ne (by omega), hrest1 (2 * i) (by omega), hep_j.2.1 i]
              have hn1 : (pref ++ (List.ofFn v).take j)[i]? = none :=
                List.getElem?_eq_none (by rw [hlen_take_j]; omega)
              have hn2 : (pref ++ (List.ofFn v).take (j + 1))[i]? = none :=
                List.getElem?_eq_none (by simp [Nat.succ_le_of_lt hj]; omega)
              simp [hn1, hn2]
          · intro i
            have hev_ne : 2 * i ≠ loopReg := by rcases hloop_odd with rfl | rfl <;> omega
            simp only [Memory.putIndex, ne_eq, hev_ne, not_false_eq_true, Function.update_of_ne]
            rw [hkeep4 (2 * i) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hep_j.2.2 i
        refine ⟨hfr_next, by simp, hep_next,
          fun idx hodd h1 => by simpa [Memory.putIndex] using hodd4 idx hodd h1,
          fun r hodd hrl h5 h7 h9 h35 h37 h39 => by
            simp only [Memory.putIndex, ne_eq, hrl, not_false_eq_true, Function.update_of_ne]
            exact (hkeep4 r h39 h5 h7 h9 h35 h37).trans (hidx_j r hodd hrl h5 h7 h9 h35 h37 h39)⟩)
  rcases htI with ⟨hfr_t, _, hep_t, hodd_t, hidx_t⟩
  have htake_full : (List.ofFn v).take R = List.ofFn v := List.take_of_length_le (by simp)
  rw [htake_full] at hep_t
  exact ⟨t, steps, by omega, erun, hfr_t, hep_t, hodd_t, hidx_t⟩

def writeEvenVecStream (lenReg : Nat) (valBody : Block) : Block :=
  writeEvenStreamLoop 31 lenReg valBody

theorem writeEvenVecStream_correct {P : K → Prop} {m k d R : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {lenReg B_step : Nat} {valBody : Block}
    (hlen_odd : lenReg % 2 = 1) (hlen3 : lenReg ≠ 3) (hlen_ns : ¬ IsLorScratchIdx lenReg)
    (v : Fin R → K) (pref : List K)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (hR : s.index lenReg = R) (hpref : EvenPrefix pref s)
    (hbody : ∀ (r : Nat) (hr : r < R) (m_st : Memory K),
      LorFrameState A b F f₀ h h₀ P m_st →
      m_st.index 31 = r →
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → m_st.data idx = s.data idx) →
      ∃ m1 k1, k1 ≤ B_step ∧
        Block.Eval (Memory.AllData P) valBody m_st k1 m1 ∧
        m1.data 1 = v ⟨r, hr⟩ ∧
        (∀ idx, idx ≠ 1 → m1.data idx = m_st.data idx) ∧
        (∀ reg, reg ≠ 5 → reg ≠ 7 → reg ≠ 9 → reg ≠ 35 → reg ≠ 37 →
          m1.index reg = m_st.index reg)) :
    ∃ t steps, steps ≤ R * (B_step + 6) + 2 ∧
      Block.Eval (Memory.AllData P) (writeEvenVecStream lenReg valBody) s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      EvenPrefix (pref ++ List.ofFn v) t ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → t.data idx = s.data idx) := by
  obtain ⟨t, steps, hsteps, erun, hfr_t, hep_t, hodd_t, _⟩ :=
    writeEvenStreamLoop_correct (Or.inl rfl) hlen_odd hlen3 hlen_ns v pref s hframe hR hpref
      (fun r hr m_st hfr hr31 hodd _ => hbody r hr m_st hfr hr31 hodd)
  exact ⟨t, steps, hsteps, by simpa only [writeEvenVecStream] using erun, hfr_t, hep_t, hodd_t⟩

private theorem list_take_succ_of_getElem? {α : Type*} (xs : List α) {r : Nat} {x : α}
    (hx : xs[r]? = some x) : xs.take (r + 1) = xs.take r ++ [x] := by
  induction xs generalizing r with
  | nil => simp at hx
  | cons a rest ih =>
    cases r with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hx
      simp [hx]
    | succ r' =>
      simp only [List.take_succ_cons, List.cons_append]
      exact congrArg (a :: ·) (ih (by simpa using hx))

def writeEvenMatStream (rowsReg colsReg : Nat) (cellBody : Block) : Block :=
  Block.forRange 31 rowsReg (writeEvenStreamLoop 33 colsReg cellBody)

theorem writeEvenMatStream_correct {P : K → Prop} {m k d R C : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {rowsReg colsReg B_step : Nat} {cellBody : Block}
    (hrows_odd : rowsReg % 2 = 1) (_hrows3 : rowsReg ≠ 3) (hrows_ns : ¬ IsLorScratchIdx rowsReg)
    (hcols_odd : colsReg % 2 = 1) (hcols3 : colsReg ≠ 3) (hcols_ns : ¬ IsLorScratchIdx colsReg)
    (M : Matrix (Fin R) (Fin C) K) (pref : List K)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (hR : s.index rowsReg = R) (hC : s.index colsReg = C) (hpref : EvenPrefix pref s)
    (hcell : ∀ (r : Nat) (hr : r < R) (c : Nat) (hc : c < C) (m_st : Memory K),
      LorFrameState A b F f₀ h h₀ P m_st →
      m_st.index 31 = r →
      m_st.index 33 = c →
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → m_st.data idx = s.data idx) →
      ∃ m1 k1, k1 ≤ B_step ∧
        Block.Eval (Memory.AllData P) cellBody m_st k1 m1 ∧
        m1.data 1 = M ⟨r, hr⟩ ⟨c, hc⟩ ∧
        (∀ idx, idx ≠ 1 → m1.data idx = m_st.data idx) ∧
        (∀ reg, reg ≠ 5 → reg ≠ 7 → reg ≠ 9 → reg ≠ 35 → reg ≠ 37 →
          m1.index reg = m_st.index reg)) :
    ∃ t steps, steps ≤ R * (C * (B_step + 6) + 5) + 2 ∧
      Block.Eval (Memory.AllData P) (writeEvenMatStream rowsReg colsReg cellBody) s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      EvenPrefix (pref ++ matrixEntries M) t ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → t.data idx = s.data idx) := by
  let rowsList : List (List K) := List.ofFn fun r : Fin R => List.ofFn (M r)
  have h31_ne_rows : (31 : Nat) ≠ rowsReg := by
    rintro rfl; exact hrows_ns (by decide)
  let I : Nat → Memory K → Prop := fun r m_st =>
    LorFrameState A b F f₀ h h₀ P m_st ∧
      m_st.index 31 = r ∧
      m_st.index rowsReg = R ∧
      m_st.index colsReg = C ∧
      EvenPrefix (pref ++ (rowsList.take r).flatten) m_st ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → m_st.data idx = s.data idx)
  have hI0 : I 0 (s.putIndex 31 0) := by
    have hfr0 : LorFrameState A b F f₀ h h₀ P (s.putIndex 31 0) :=
      LorFrameState.preserve hframe hframe.allData hframe.dataZero3
        (by simp [Memory.putIndex, hframe.indexZero3])
        (fun _ _ => rfl)
        (fun r _ _ hns => by
          have hr31 : r ≠ 31 := by rintro rfl; exact hns (by decide)
          simp [Memory.putIndex, hr31])
    have h31_ne_cols : (31 : Nat) ≠ colsReg := by
      rintro rfl; exact hcols_ns (by decide)
    refine ⟨hfr0, by simp,
      by simpa [Memory.putIndex, h31_ne_rows.symm] using hR,
      by simpa [Memory.putIndex, h31_ne_cols.symm] using hC,
      ⟨by simpa [Memory.putIndex] using hpref.1,
        by simpa [Memory.putIndex] using hpref.2.1,
        fun i => by simpa [Memory.putIndex, show 2 * i ≠ 31 by omega] using hpref.2.2 i⟩,
      fun _ _ _ => rfl⟩
  obtain ⟨t, steps, hsteps, erun, htI⟩ :=
    Block.Eval.forRange_invariant 31 rowsReg R (C * (B_step + 6) + 2) I s hframe.allData hI0
      (fun r m_st ⟨hfr_r, hr31, hR_r, _⟩ => ⟨hfr_r.allData, hr31, hR_r⟩)
      (fun r hr m_st ⟨hfr_r, hr31, hR_r, hC_r, hep_r, hodd_r⟩ => by
        obtain ⟨m_row, k_row, hk_row, erow, hfr_row, hep_row, hodd_row, hidx_row⟩ :=
          writeEvenStreamLoop_correct (Or.inr rfl) hcols_odd hcols3 hcols_ns (M ⟨r, hr⟩)
            (pref ++ (rowsList.take r).flatten) m_st hfr_r hC_r hep_r
            (fun c hc mc hfr_c hc33 hodd_c hidx_c => by
              have hmc31 : mc.index 31 = r :=
                (hidx_c 31 (by decide) (by decide) (by decide) (by decide) (by decide)
                  (by decide) (by decide) (by decide)).trans hr31
              exact hcell r hr c hc mc hfr_c hmc31 hc33
                (fun idx hodd h1 => (hodd_c idx hodd h1).trans (hodd_r idx hodd h1)))
        have hrow_31 : m_row.index 31 = r :=
          (hidx_row 31 (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide)).trans hr31
        have h33_ne_rows : rowsReg ≠ 33 := by rintro rfl; exact hrows_ns (by decide)
        have h33_ne_cols : colsReg ≠ 33 := by rintro rfl; exact hcols_ns (by decide)
        have hrow_R : m_row.index rowsReg = R :=
          (hidx_row rowsReg hrows_odd h33_ne_rows
            (by rintro rfl; exact hrows_ns (by decide))
            (by rintro rfl; exact hrows_ns (by decide))
            (by rintro rfl; exact hrows_ns (by decide))
            (by rintro rfl; exact hrows_ns (by decide))
            (by rintro rfl; exact hrows_ns (by decide))
            (by rintro rfl; exact hrows_ns (by decide))).trans hR_r
        have hrow_C : m_row.index colsReg = C :=
          (hidx_row colsReg hcols_odd h33_ne_cols
            (by rintro rfl; exact hcols_ns (by decide))
            (by rintro rfl; exact hcols_ns (by decide))
            (by rintro rfl; exact hcols_ns (by decide))
            (by rintro rfl; exact hcols_ns (by decide))
            (by rintro rfl; exact hcols_ns (by decide))
            (by rintro rfl; exact hcols_ns (by decide))).trans hC_r
        have hflat_succ :
            pref ++ (rowsList.take (r + 1)).flatten =
              (pref ++ (rowsList.take r).flatten) ++ List.ofFn (M ⟨r, hr⟩) := by
          have hget : rowsList[r]? = some (List.ofFn (M ⟨r, hr⟩)) := by
            simp [rowsList, hr]
          rw [list_take_succ_of_getElem? rowsList hget, List.flatten_append,
            List.flatten_singleton, List.append_assoc]
        refine ⟨m_row, k_row, hk_row, erow, ?_⟩
        rw [hrow_31]
        have hfr_next : LorFrameState A b F f₀ h h₀ P (m_row.putIndex 31 (r + 1)) :=
          LorFrameState.preserve hfr_row erow.safe_end hfr_row.dataZero3
            (by simpa [Memory.putIndex] using hfr_row.indexZero3)
            (fun _ _ => rfl)
            (fun reg _ _ hns => by
              have hne : reg ≠ 31 := by rintro rfl; exact hns (by decide)
              simp [Memory.putIndex, hne])
        have h31_ne_cols : (31 : Nat) ≠ colsReg := by
          rintro rfl; exact hcols_ns (by decide)
        refine ⟨hfr_next, by simp,
          by simpa [Memory.putIndex, h31_ne_rows.symm] using hrow_R,
          by simpa [Memory.putIndex, h31_ne_cols.symm] using hrow_C,
          ?_,
          fun idx hodd h1 => by
            simp only [Memory.putIndex]
            exact (hodd_row idx hodd h1).trans (hodd_r idx hodd h1)⟩
        rw [hflat_succ]
        exact ⟨by simpa [Memory.putIndex] using hep_row.1,
          by simpa [Memory.putIndex] using hep_row.2.1,
          fun i => by simpa [Memory.putIndex, show 2 * i ≠ 31 by omega] using hep_row.2.2 i⟩)
  rcases htI with ⟨hfr_t, _, _, _, hep_t, hodd_t⟩
  have htake_full : rowsList.take R = rowsList := List.take_of_length_le (by simp [rowsList])
  rw [htake_full] at hep_t
  exact ⟨t, steps, by omega, by simpa only [writeEvenMatStream] using erun, hfr_t, hep_t, hodd_t⟩

def finishEvenDims2 (rowsReg colsReg : Nat) : Block :=
  .seq (Frame.addrDouble 0 rowsReg 5) (Frame.addrDouble 2 colsReg 5)

theorem finishEvenDims2_correct {P : K → Prop} {m k d R C : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {rowsReg colsReg : Nat} (tape : List K)
    (hrows_odd : rowsReg % 2 = 1) (hrows_ns : ¬ IsLorScratchIdx rowsReg)
    (hcols_odd : colsReg % 2 = 1) (hcols_ns : ¬ IsLorScratchIdx colsReg)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (hR : s.index rowsReg = R) (hC : s.index colsReg = C)
    (hpref : EvenPrefix tape s) :
    ∃ t steps, steps ≤ 5 * (R + C) + 6 ∧
      Block.Eval (Memory.AllData P) (finishEvenDims2 rowsReg colsReg) s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      Call.pack (start [R, C] tape).memory (Call.oddFrame t) = t ∧
      (∀ idx, idx % 2 = 1 → t.data idx = s.data idx) := by
  have hr5 : rowsReg ≠ 5 := by rintro rfl; exact hrows_ns (by decide)
  have hc5 : colsReg ≠ 5 := by rintro rfl; exact hcols_ns (by decide)
  obtain ⟨m1, k1, hk1, e1, hd1, hi0_1, ho1⟩ :=
    Frame.addrDouble_correct (dst := 0) (src := rowsReg) (tmp := 5)
      (by omega) (by decide) hr5 s hframe.allData
  rw [hR] at hk1 hi0_1
  have hm1_C : m1.index colsReg = C := (ho1 colsReg (by omega) hc5).trans hC
  obtain ⟨t, k2, hk2, e2, hd2, hi2_2, ho2⟩ :=
    Frame.addrDouble_correct (dst := 2) (src := colsReg) (tmp := 5)
      (by omega) (by decide) hc5 m1 e1.safe_end
  rw [hm1_C] at hk2 hi2_2
  have ht_data : t.data = s.data := hd2.trans hd1
  have ht_frame : LorFrameState A b F f₀ h h₀ P t :=
    LorFrameState.preserve hframe e2.safe_end
      (by rw [ht_data, hframe.dataZero3])
      ((ho2 3 (by decide) (by decide)).trans
        ((ho1 3 (by decide) (by decide)).trans hframe.indexZero3))
      (fun _ _ => by rw [ht_data])
      (fun r hodd _ hns => by
        have hr_ne5 : r ≠ 5 := by rintro rfl; exact hns (by decide)
        exact (ho2 r (by omega) hr_ne5).trans (ho1 r (by omega) hr_ne5))
  have hpack : Call.pack (start [R, C] tape).memory (Call.oddFrame t) = t := by
    apply Call.pack_oddFrame_eq
    · intro idx
      rw [ht_data, hpref.2.1 idx]
      rfl
    · intro idx
      rcases idx with _ | _ | idx'
      · rw [Nat.mul_zero, ho2 0 (by decide) (by decide), hi0_1]; rfl
      · rw [Nat.mul_one, hi2_2]; rfl
      · rw [ho2 (2 * (idx' + 2)) (by omega) (by omega),
          ho1 (2 * (idx' + 2)) (by omega) (by omega),
          hpref.2.2 (idx' + 2)]
        rfl
  exact ⟨t, k1 + k2, by omega, e1.seq e2, ht_frame, hpack, fun idx _ => by rw [ht_data]⟩

end LorentzFrameAndStreams

/-! ## Section 3: Read-Only Cell Bodies and Input-Tape Assembly for Calls 0–3 -/

section LorentzAssemblyBlocks

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Closure properties on a scalar invariant `P : K → Prop` ensuring that read-only tape assembly
for Calls 0–3 (which writes only `0, 1, -1, 2` and `±` saved entries) preserves `Memory.AllData P`
with zero intermediate bit growth. -/
structure LorTapeClosed (P : K → Prop) : Prop where
  zero : P 0
  one : P 1
  negOne : P (-1)
  two : P 2
  neg : ∀ x, P x → P (-x)

omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem lorTapeClosed_true : LorTapeClosed (fun _ : K => True) :=
  ⟨trivial, trivial, trivial, trivial, fun _ _ => trivial⟩

/-- Compute `index[dst] := index[srcReg] - index[subReg]` using loop counter `5`. -/
def subIdxBlock (dst srcReg subReg : Nat) : Block :=
  .seq (.op (.addrCopy dst srcReg))
    (Block.forRange 5 subReg (.op (.decr dst dst)))

theorem subIdxBlock_correct {P : K → Prop} (dst srcReg subReg : Nat)
    (hdst5 : dst ≠ 5) (hsub5 : subReg ≠ 5) (hdst_sub : dst ≠ subReg)
    (s : Memory K) (hs : s.AllData P) :
    ∃ t k, k ≤ 4 * s.index subReg + 3 ∧
      Block.Eval (Memory.AllData P) (subIdxBlock dst srcReg subReg) s k t ∧
      t.data = s.data ∧
      t.index dst = s.index srcReg - s.index subReg ∧
      (∀ r, r ≠ 5 → r ≠ dst → t.index r = s.index r) := by
  obtain ⟨m0, e0, hd0, hi0, ho0⟩ := step_addrCopy_lor dst srcReg s hs
  have hm0_sub : m0.index subReg = s.index subReg := ho0 subReg hdst_sub.symm
  let N := s.index subReg
  let I : Nat → Memory K → Prop := fun j ms =>
    ms.AllData P ∧ ms.data = s.data ∧ ms.index 5 = j ∧ ms.index subReg = N ∧
      ms.index dst = s.index srcReg - j ∧
      (∀ r, r ≠ 5 → r ≠ dst → ms.index r = s.index r)
  have hI0 : I 0 (m0.putIndex 5 0) :=
    ⟨e0.safe_end, hd0, by simp,
      by simpa [Memory.putIndex, hsub5] using hm0_sub,
      by simpa [Memory.putIndex, hdst5] using hi0,
      fun r hr5 hrd => by simpa [Memory.putIndex, hr5] using ho0 r hrd⟩
  obtain ⟨t, kl, hkl, el, htI⟩ :=
    Block.Eval.forRange_invariant 5 subReg N 1 I m0 e0.safe_end hI0
      (fun _ ms ⟨hall, _, h5, hN, _, _⟩ => ⟨hall, h5, hN⟩)
      (fun j _ ms ⟨hall, hdat, h5, hN, hdst_j, hoth⟩ => by
        have edec := Block.Eval.op_decr (safe := Memory.AllData P) ms dst dst hall hall
        refine ⟨ms.putIndex dst (ms.index dst - 1), 1, le_rfl, edec,
          hall, hdat, ?_, ?_, ?_, ?_⟩
        · simp [Memory.putIndex, hdst5.symm, h5]
        · simp [Memory.putIndex, hsub5, hdst_sub.symm, hN]
        · simp only [Memory.putIndex, ne_eq, hdst5, not_false_eq_true, Function.update_of_ne,
            Function.update_self, hdst_j]
          omega
        · intro r hr5 hrd
          simp only [Memory.putIndex, ne_eq, hr5, hrd, not_false_eq_true, Function.update_of_ne]
          exact hoth r hr5 hrd)
  rcases htI with ⟨_, htd, _, _, htdst, htoth⟩
  exact ⟨t, 1 + kl, by dsimp [N] at hkl; omega, e0.seq el, htd, htdst, htoth⟩

/-- Load constant `(q : K)` into `data[1]` when `index[regA] = index[regB]`, and `0` otherwise. -/
def eqIdxConstBlock (regA regB : Nat) (q : ℚ) : Block :=
  .branch (.addrLT regA regB) (.op (.const 1 0))
    (.branch (.addrLT regB regA) (.op (.const 1 0))
      (.op (.const 1 q)))

/-- Standard postcondition for read-only scalar cell/element bodies writing to `data[1]` while
using only scratch index registers `5, 7, 9, 35, 37`. -/
def CellEvalPost (P : K → Prop) (blk : Block) (s : Memory K) (B : Nat) (val : K) : Prop :=
  ∃ m1 k1, k1 ≤ B ∧
    Block.Eval (Memory.AllData P) blk s k1 m1 ∧
    m1.data 1 = val ∧
    (∀ idx, idx ≠ 1 → m1.data idx = s.data idx) ∧
    (∀ reg, reg ≠ 5 → reg ≠ 7 → reg ≠ 9 → reg ≠ 35 → reg ≠ 37 → m1.index reg = s.index reg)

private theorem CellEvalPost.mono {P : K → Prop} {blk : Block} {s : Memory K}
    {B B' : Nat} {val : K} (hB : B ≤ B') (h : CellEvalPost P blk s B val) :
    CellEvalPost P blk s B' val := by
  rcases h with ⟨m1, k1, hk1, e1, hv, hd, hi⟩
  exact ⟨m1, k1, le_trans hk1 hB, e1, hv, hd, hi⟩

private theorem CellEvalPost.const {P : K → Prop} (q : ℚ) {val : K} {B : Nat}
    (hB : 1 ≤ B) (s : Memory K) (hs : s.AllData P) (hqv : (q : K) = val) (hval : P val) :
    CellEvalPost P (.op (.const 1 q)) s B val := by
  obtain ⟨m1, e1, hd1, hi1⟩ := step_const_lor 1 q s hs (hqv.symm ▸ hval)
  exact ⟨m1, 1, hB, e1, by rw [hd1, Function.update_self, hqv],
    fun idx h1 => by rw [hd1, Function.update_of_ne h1],
    fun reg _ _ _ _ _ => by rw [hi1]⟩

private theorem CellEvalPost.const0 {P : K → Prop} {B : Nat} (hB : 1 ≤ B)
    (hP : LorTapeClosed P) (s : Memory K) (hs : s.AllData P) :
    CellEvalPost P (.op (.const 1 0)) s B (0 : K) :=
  CellEvalPost.const 0 hB s hs Rat.cast_zero hP.zero

private theorem CellEvalPost.const1 {P : K → Prop} {B : Nat} (hB : 1 ≤ B)
    (hP : LorTapeClosed P) (s : Memory K) (hs : s.AllData P) :
    CellEvalPost P (.op (.const 1 1)) s B (1 : K) :=
  CellEvalPost.const 1 hB s hs Rat.cast_one hP.one

private theorem CellEvalPost.constNeg1 {P : K → Prop} {B : Nat} (hB : 1 ≤ B)
    (hP : LorTapeClosed P) (s : Memory K) (hs : s.AllData P) :
    CellEvalPost P (.op (.const 1 (-1))) s B (-1 : K) :=
  CellEvalPost.const (-1) hB s hs (by push_cast; rfl) hP.negOne

private theorem CellEvalPost.const2 {P : K → Prop} {B : Nat} (hB : 1 ≤ B)
    (hP : LorTapeClosed P) (s : Memory K) (hs : s.AllData P) :
    CellEvalPost P (.op (.const 1 2)) s B (2 : K) :=
  CellEvalPost.const 2 hB s hs (Rat.cast_ofNat 2) hP.two

private theorem CellEvalPost.neg {P : K → Prop} {blk : Block} {s : Memory K}
    {B B' : Nat} {val : K} (hB : B' + 1 ≤ B) (h3 : s.data 3 = 0) (hP : LorTapeClosed P)
    (h : CellEvalPost P blk s B' val) :
    CellEvalPost P (.seq blk (.op (.sub 1 3 1))) s B (-val) := by
  rcases h with ⟨m1, k1, hk1, e1, hv1, hd1, hi1⟩
  have hm1_3 : m1.data 3 = 0 := (hd1 3 (by decide)).trans h3
  have hm1_sub : m1.data 3 - m1.data 1 = -val := by rw [hm1_3, hv1, zero_sub]
  have hPneg : P (m1.data 3 - m1.data 1) := by
    rw [hm1_sub, ← hv1]
    exact hP.neg _ (e1.safe_end 1)
  obtain ⟨m2, e2, hd2, hi2⟩ := step_sub_lor 1 3 1 m1 e1.safe_end hPneg
  refine ⟨m2, k1 + 1, by omega, e1.seq e2,
    by rw [hd2, Function.update_self, hm1_sub],
    fun idx h1 => by rw [hd2, Function.update_of_ne h1, hd1 idx h1],
    fun reg h5 h7 h9 h35 h37 => by rw [hi2, hi1 reg h5 h7 h9 h35 h37]⟩

private theorem CellEvalPost.branch_dite {P : K → Prop}
    {tBlk fBlk : Block} {s : Memory K} {B B' : Nat} {aReg bReg : Nat} {P_cond : Prop}
    [Decidable P_cond]
    {vt : P_cond → K} {vf : ¬ P_cond → K}
    (hiff : s.index aReg < s.index bReg ↔ P_cond)
    (hB : B' + 2 ≤ B)
    (ht : ∀ h : P_cond, CellEvalPost P tBlk s B' (vt h))
    (hf : ∀ h : ¬ P_cond, CellEvalPost P fBlk s B' (vf h)) :
    CellEvalPost P (.branch (.addrLT aReg bReg) tBlk fBlk) s B
      (if h : P_cond then vt h else vf h) := by
  by_cases hc : P_cond
  · have hlt : s.index aReg < s.index bReg := hiff.mpr hc
    rcases ht hc with ⟨m1, k1, hk1, e1, hv1, hd1, hi1⟩
    have hcond : (Cond.addrLT aReg bReg).test s = true := by simp [Cond.test, hlt]
    refine ⟨m1, 1 + k1 + 1, by omega, Block.Eval.branchTrue hcond e1, ?_, hd1, hi1⟩
    simp only [hc, ↓reduceDIte, hv1]
  · have hlt : ¬ s.index aReg < s.index bReg := fun h => hc (hiff.mp h)
    rcases hf hc with ⟨m1, k1, hk1, e1, hv1, hd1, hi1⟩
    have hcond : (Cond.addrLT aReg bReg).test s = false := by simp [Cond.test, hlt]
    refine ⟨m1, 1 + k1, by omega, Block.Eval.branchFalse hcond e1, ?_, hd1, hi1⟩
    simp only [hc, ↓reduceDIte, hv1]

private theorem CellEvalPost.branch_ite {P : K → Prop}
    {tBlk fBlk : Block} {s : Memory K} {B B' : Nat} {aReg bReg : Nat} {P_cond : Prop}
    [Decidable P_cond] {vt vf : K}
    (hiff : s.index aReg < s.index bReg ↔ P_cond)
    (hB : B' + 2 ≤ B)
    (ht : P_cond → CellEvalPost P tBlk s B' vt)
    (hf : ¬ P_cond → CellEvalPost P fBlk s B' vf) :
    CellEvalPost P (.branch (.addrLT aReg bReg) tBlk fBlk) s B
      (if P_cond then vt else vf) := by
  simpa only [dite_eq_ite] using
    CellEvalPost.branch_dite (vt := fun _ => vt) (vf := fun _ => vf) hiff hB ht hf

private theorem CellEvalPost.eqIdxConst {P : K → Prop} {s : Memory K}
    {regA regB B : Nat} {q : ℚ} {val : K} {P_eq : Prop} [Decidable P_eq]
    (hiff : s.index regA = s.index regB ↔ P_eq)
    (hB : 5 ≤ B)
    (hP : LorTapeClosed P) (hqv : (q : K) = val) (hval : P val)
    (hs : s.AllData P) :
    CellEvalPost P (eqIdxConstBlock regA regB q) s B
      (if P_eq then val else 0) := by
  have hstep :
      CellEvalPost P (eqIdxConstBlock regA regB q) s B
        (if s.index regA < s.index regB then (0 : K)
          else if s.index regB < s.index regA then (0 : K) else val) :=
    CellEvalPost.branch_ite (B' := 3) Iff.rfl hB
      (fun _ => CellEvalPost.const0 (by omega) hP s hs)
      (fun _ =>
        CellEvalPost.branch_ite (B' := 1) Iff.rfl (by omega)
          (fun _ => CellEvalPost.const0 le_rfl hP s hs)
          (fun _ => CellEvalPost.const q le_rfl s hs hqv hval))
  have hval_eq :
      (if s.index regA < s.index regB then (0 : K)
        else if s.index regB < s.index regA then (0 : K) else val) =
        (if P_eq then val else 0) := by
    rcases lt_trichotomy (s.index regA) (s.index regB) with hlt | heq | hgt
    · have hnp : ¬ P_eq := fun hp => Nat.ne_of_lt hlt (hiff.mpr hp)
      simp only [hlt, hnp, ↓reduceIte]
    · have hp : P_eq := hiff.mp heq
      simp only [heq, lt_irrefl, hp, ↓reduceIte]
    · have h1 : ¬ s.index regA < s.index regB := Nat.not_lt.mpr (Nat.le_of_lt hgt)
      have hnp : ¬ P_eq := fun hp => Nat.ne_of_gt hgt (hiff.mpr hp)
      simp only [h1, hgt, hnp, ↓reduceIte]
  rwa [hval_eq] at hstep

private theorem CellEvalPost.subIdx_goal {P : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {dst srcReg subReg B B' : Nat} {nextBlk : Block} {s : Memory K} {val : K}
    (hdst_scr : dst = 9 ∨ dst = 35)
    (hsub5 : subReg ≠ 5) (hdst_sub : dst ≠ subReg)
    (hfr : LorFrameState A b F f₀ h h₀ P s)
    (hB : 4 * s.index subReg + 3 + B' ≤ B)
    (hnext : ∀ m0, LorFrameState A b F f₀ h h₀ P m0 →
      m0.data = s.data →
      m0.index dst = s.index srcReg - s.index subReg →
      (∀ reg, reg ≠ 5 → reg ≠ dst → m0.index reg = s.index reg) →
      CellEvalPost P nextBlk m0 B' val) :
    CellEvalPost P (.seq (subIdxBlock dst srcReg subReg) nextBlk) s B val := by
  have hdst5 : dst ≠ 5 := by rcases hdst_scr with rfl | rfl <;> decide
  obtain ⟨m0, k0, hk0, e0, hd0, hi0, ho0⟩ :=
    subIdxBlock_correct dst srcReg subReg hdst5 hsub5 hdst_sub s hfr.allData
  have hfr0 : LorFrameState A b F f₀ h h₀ P m0 :=
    LorFrameState.preserve hfr e0.safe_end
      (by rw [hd0, hfr.dataZero3])
      ((ho0 3 (by decide) (by rcases hdst_scr with rfl | rfl <;> decide)).trans hfr.indexZero3)
      (fun _ _ => by rw [hd0])
      (fun r _ _ hns =>
        ho0 r (by rintro rfl; exact hns (by decide))
          (by rintro rfl; rcases hdst_scr with rfl | rfl <;> exact hns (by decide)))
  rcases hnext m0 hfr0 hd0 hi0 ho0 with ⟨m1, k1, hk1, e1, hv1, hd1, hi1⟩
  refine ⟨m1, k0 + k1, by omega, e0.seq e1, hv1,
    fun idx h1 => (hd1 idx h1).trans (by rw [hd0]),
    fun reg h5 h7 h9 h35 h37 =>
      (hi1 reg h5 h7 h9 h35 h37).trans
        (ho0 reg h5 (by rcases hdst_scr with rfl | rfl; exact h9; exact h35))⟩

private theorem lor_loadSaved_bound (m k d row col off base : Nat)
    (hrow : row ≤ (m + k) + (d + 1))
    (hcol : col ≤ (m + k) + (d + 1))
    (hoff : off ≤ m * d + m + k * d + k + d + 1)
    (hbase : base ≤ (((2 * (m * d + m + k * d + k + d + 1) + 31) +
      2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) + 2 * (d + 1)) :
    (row + 1) * (d + 1) * 16 + (col + off + base + 1) * 14 + 20 ≤
      1050 * ((m + k) + (d + 1)) ^ 2 := by
  let S := (m + k) + (d + 1)
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS_le_S2 : S ≤ S ^ 2 := by rw [pow_two]; nlinarith only [hS1]
  have h1_le_S2 : 1 ≤ S ^ 2 := le_trans hS1 hS_le_S2
  have hL0_le : m * d + m + k * d + k + d + 1 ≤ 2 * S ^ 2 := by
    dsimp [S]; rw [pow_two]; nlinarith only
  have hd1_le : d + 1 ≤ S := by dsimp [S]; omega
  have hDAug_le : (d + 1) + k ≤ S := by dsimp [S]; omega
  have hprod : (row + 1) * (d + 1) * 16 ≤ 64 * S ^ 2 := by
    have hr1 : row + 1 ≤ 2 * S := by change row ≤ S at hrow; omega
    have hd2 : d + 1 ≤ 2 * S := by omega
    have hmul : (row + 1) * (d + 1) ≤ (2 * S) * (2 * S) := Nat.mul_le_mul hr1 hd2
    rw [pow_two]
    nlinarith only [hmul]
  have hbase_le : base ≤ 63 * S ^ 2 := by
    linarith only [hbase, hL0_le, hDAug_le, hd1_le, hS_le_S2, h1_le_S2]
  change (row + 1) * (d + 1) * 16 + (col + off + base + 1) * 14 + 20 ≤ 1050 * S ^ 2
  change col ≤ S at hcol
  linarith only [hprod, hcol, hoff, hL0_le, hbase_le, hS_le_S2, h1_le_S2]

private theorem cell_load_A {P : K → Prop} {m k d r j B : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {rowReg colReg : Nat}
    (hB : 1050 * ((m + k) + (d + 1)) ^ 2 ≤ B)
    (hrow : rowReg ≠ 5 ∧ rowReg ≠ 7 ∧ rowReg ≠ 35 ∧ rowReg ≠ 37)
    (hcol : colReg ≠ 5 ∧ colReg ≠ 7 ∧ colReg ≠ 35 ∧ colReg ≠ 37)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hr_eq : ms.index rowReg = r) (hr : r < m)
    (hj_eq : ms.index colReg = j) (hj : j < d) :
    CellEvalPost P (loadSavedEntry 3 rowReg colReg 15 67 1) ms B (A ⟨r, hr⟩ ⟨j, hj⟩) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi1⟩ :=
    loadSavedEntry_correct (offBaseReg := 3) (rowReg := rowReg) (colReg := colReg)
      (colsReg := 15) (baseOddReg := 67) (dstScalarReg := 1)
      (by decide) hrow hcol (by decide) (by decide) ms hfr.allData
  have hval : ms.data (ms.index 67 +
      2 * (ms.index 3 + (ms.index rowReg * ms.index 15 + ms.index colReg))) =
      A ⟨r, hr⟩ ⟨j, hj⟩ := by
    rw [hr_eq, hj_eq, hfr.idxD]
    exact hfr.savedTape_A hr hj
  have hk_bound : k1 ≤ B := by
    rw [hr_eq, hj_eq, hfr.idxD, hfr.indexZero3, hfr.idxBaseOdd] at hk1
    exact le_trans (le_trans hk1
      (lor_loadSaved_bound m k d r j 0 _ (by omega) (by omega) (by omega) (by omega))) hB
  exact ⟨m1, k1, hk_bound, e1, by rw [hd1, Function.update_self, hval],
    fun idx h1 => by rw [hd1, Function.update_of_ne h1],
    fun reg h5 h7 _ h35 h37 => hi1 reg h5 h7 h35 h37⟩

private theorem cell_load_b {P : K → Prop} {m k d r B : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {rowReg : Nat}
    (hB : 1050 * ((m + k) + (d + 1)) ^ 2 ≤ B)
    (hrow : rowReg ≠ 5 ∧ rowReg ≠ 7 ∧ rowReg ≠ 35 ∧ rowReg ≠ 37)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hr_eq : ms.index rowReg = r) (hr : r < m) :
    CellEvalPost P (loadSavedEntry 55 3 rowReg 15 67 1) ms B (b ⟨r, hr⟩) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi1⟩ :=
    loadSavedEntry_correct (offBaseReg := 55) (rowReg := 3) (colReg := rowReg)
      (colsReg := 15) (baseOddReg := 67) (dstScalarReg := 1)
      (by decide) (by decide) hrow (by decide) (by decide) ms hfr.allData
  have hval : ms.data (ms.index 67 +
      2 * (ms.index 55 + (ms.index 3 * ms.index 15 + ms.index rowReg))) = b ⟨r, hr⟩ := by
    rw [hfr.indexZero3, hfr.idxD, hr_eq]
    exact hfr.savedTape_b hr
  have hk_bound : k1 ≤ B := by
    rw [hfr.indexZero3, hfr.idxD, hr_eq, hfr.idxOffB, hfr.idxBaseOdd] at hk1
    exact le_trans (le_trans hk1 (lor_loadSaved_bound m k d 0 r (m * d) _
      (by omega) (by omega) (by omega) (by omega))) hB
  exact ⟨m1, k1, hk_bound, e1, by rw [hd1, Function.update_self, hval],
    fun idx h1 => by rw [hd1, Function.update_of_ne h1],
    fun reg h5 h7 _ h35 h37 => hi1 reg h5 h7 h35 h37⟩

private theorem cell_load_F {P : K → Prop} {m k d i j B : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {rowReg colReg : Nat}
    (hB : 1050 * ((m + k) + (d + 1)) ^ 2 ≤ B)
    (hrow : rowReg ≠ 5 ∧ rowReg ≠ 7 ∧ rowReg ≠ 35 ∧ rowReg ≠ 37)
    (hcol : colReg ≠ 5 ∧ colReg ≠ 7 ∧ colReg ≠ 35 ∧ colReg ≠ 37)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hi_eq : ms.index rowReg = i) (hi : i < k)
    (hj_eq : ms.index colReg = j) (hj : j < d) :
    CellEvalPost P (loadSavedEntry 57 rowReg colReg 15 67 1) ms B (F ⟨i, hi⟩ ⟨j, hj⟩) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi1⟩ :=
    loadSavedEntry_correct (offBaseReg := 57) (rowReg := rowReg) (colReg := colReg)
      (colsReg := 15) (baseOddReg := 67) (dstScalarReg := 1)
      (by decide) hrow hcol (by decide) (by decide) ms hfr.allData
  have hval : ms.data (ms.index 67 +
      2 * (ms.index 57 + (ms.index rowReg * ms.index 15 + ms.index colReg))) =
      F ⟨i, hi⟩ ⟨j, hj⟩ := by
    rw [hi_eq, hj_eq, hfr.idxD]
    exact hfr.savedTape_F hi hj
  have hk_bound : k1 ≤ B := by
    rw [hi_eq, hj_eq, hfr.idxD, hfr.idxOffF, hfr.idxBaseOdd] at hk1
    exact le_trans (le_trans hk1 (lor_loadSaved_bound m k d i j (m * d + m) _
      (by omega) (by omega) (by omega) (by omega))) hB
  exact ⟨m1, k1, hk_bound, e1, by rw [hd1, Function.update_self, hval],
    fun idx h1 => by rw [hd1, Function.update_of_ne h1],
    fun reg h5 h7 _ h35 h37 => hi1 reg h5 h7 h35 h37⟩

private theorem cell_load_f0 {P : K → Prop} {m k d i B : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {rowReg : Nat}
    (hB : 1050 * ((m + k) + (d + 1)) ^ 2 ≤ B)
    (hrow : rowReg ≠ 5 ∧ rowReg ≠ 7 ∧ rowReg ≠ 35 ∧ rowReg ≠ 37)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hi_eq : ms.index rowReg = i) (hi : i < k) :
    CellEvalPost P (loadSavedEntry 59 3 rowReg 15 67 1) ms B (f₀ ⟨i, hi⟩) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi1⟩ :=
    loadSavedEntry_correct (offBaseReg := 59) (rowReg := 3) (colReg := rowReg)
      (colsReg := 15) (baseOddReg := 67) (dstScalarReg := 1)
      (by decide) (by decide) hrow (by decide) (by decide) ms hfr.allData
  have hval : ms.data (ms.index 67 +
      2 * (ms.index 59 + (ms.index 3 * ms.index 15 + ms.index rowReg))) = f₀ ⟨i, hi⟩ := by
    rw [hfr.indexZero3, hfr.idxD, hi_eq]
    exact hfr.savedTape_f0 hi
  have hk_bound : k1 ≤ B := by
    rw [hfr.indexZero3, hfr.idxD, hi_eq, hfr.idxOffF0, hfr.idxBaseOdd] at hk1
    exact le_trans (le_trans hk1 (lor_loadSaved_bound m k d 0 i (m * d + m + k * d) _
      (by omega) (by omega) (by omega) (by omega))) hB
  exact ⟨m1, k1, hk_bound, e1, by rw [hd1, Function.update_self, hval],
    fun idx h1 => by rw [hd1, Function.update_of_ne h1],
    fun reg h5 h7 _ h35 h37 => hi1 reg h5 h7 h35 h37⟩

private theorem cell_load_h {P : K → Prop} {m k d j B : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {colReg : Nat}
    (hB : 1050 * ((m + k) + (d + 1)) ^ 2 ≤ B)
    (hcol : colReg ≠ 5 ∧ colReg ≠ 7 ∧ colReg ≠ 35 ∧ colReg ≠ 37)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hj_eq : ms.index colReg = j) (hj : j < d) :
    CellEvalPost P (loadSavedEntry 61 3 colReg 15 67 1) ms B (h ⟨j, hj⟩) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi1⟩ :=
    loadSavedEntry_correct (offBaseReg := 61) (rowReg := 3) (colReg := colReg)
      (colsReg := 15) (baseOddReg := 67) (dstScalarReg := 1)
      (by decide) (by decide) hcol (by decide) (by decide) ms hfr.allData
  have hval : ms.data (ms.index 67 +
      2 * (ms.index 61 + (ms.index 3 * ms.index 15 + ms.index colReg))) = h ⟨j, hj⟩ := by
    rw [hfr.indexZero3, hfr.idxD, hj_eq]
    exact hfr.savedTape_h hj
  have hk_bound : k1 ≤ B := by
    rw [hfr.indexZero3, hfr.idxD, hj_eq, hfr.idxOffH, hfr.idxBaseOdd] at hk1
    exact le_trans (le_trans hk1 (lor_loadSaved_bound m k d 0 j (m * d + m + k * d + k) _
      (by omega) (by omega) (by omega) (by omega))) hB
  exact ⟨m1, k1, hk_bound, e1, by rw [hd1, Function.update_self, hval],
    fun idx h1 => by rw [hd1, Function.update_of_ne h1],
    fun reg h5 h7 _ h35 h37 => hi1 reg h5 h7 h35 h37⟩

private theorem cell_load_h0 {P : K → Prop} {m k d B : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hB : 1050 * ((m + k) + (d + 1)) ^ 2 ≤ B)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms) :
    CellEvalPost P (loadSavedEntry 63 3 3 15 67 1) ms B h₀ := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi1⟩ :=
    loadSavedEntry_correct (offBaseReg := 63) (rowReg := 3) (colReg := 3)
      (colsReg := 15) (baseOddReg := 67) (dstScalarReg := 1)
      (by decide) (by decide) (by decide) (by decide) (by decide) ms hfr.allData
  have hval : ms.data (ms.index 67 +
      2 * (ms.index 63 + (ms.index 3 * ms.index 15 + ms.index 3))) = h₀ := by
    rw [hfr.indexZero3, hfr.idxD]
    exact hfr.savedTape_h0
  have hk_bound : k1 ≤ B := by
    rw [hfr.indexZero3, hfr.idxD, hfr.idxOffH0, hfr.idxBaseOdd] at hk1
    exact le_trans (le_trans hk1 (lor_loadSaved_bound m k d 0 0 (m * d + m + k * d + k + d) _
      (by omega) (by omega) (by omega) (by omega))) hB
  exact ⟨m1, k1, hk_bound, e1, by rw [hd1, Function.update_self, hval],
    fun idx h1 => by rw [hd1, Function.update_of_ne h1],
    fun reg h5 h7 _ h35 h37 => hi1 reg h5 h7 h35 h37⟩

private theorem cell_load_uStar {P : K → Prop} {m k d i B : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {wStar : Fin ((d + 1) + k) → K} {rowReg : Nat}
    (hB : 1050 * ((m + k) + (d + 1)) ^ 2 ≤ B)
    (hrow : rowReg ≠ 5 ∧ rowReg ≠ 7 ∧ rowReg ≠ 35 ∧ rowReg ≠ 37)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hsaved : SavedAugVec 71 wStar ms)
    (hi_eq : ms.index rowReg = i) (hi : i < k) :
    CellEvalPost P (loadSavedEntry 3 3 rowReg 15 89 1) ms B (augU wStar ⟨i, hi⟩) := by
  obtain ⟨m1, k1, hk1, e1, hd1, hi1⟩ :=
    loadSavedEntry_correct (offBaseReg := 3) (rowReg := 3) (colReg := rowReg)
      (colsReg := 15) (baseOddReg := 89) (dstScalarReg := 1)
      (by decide) (by decide) hrow (by decide) (by decide) ms hfr.allData
  have hval : ms.data (ms.index 89 +
      2 * (ms.index 3 + (ms.index 3 * ms.index 15 + ms.index rowReg))) = augU wStar ⟨i, hi⟩ := by
    rw [hfr.indexZero3, hfr.idxD, hi_eq, Nat.zero_mul, Nat.zero_add, Nat.zero_add,
      hfr.idxUStarOdd]
    have haddr :
        (((2 * (m * d + m + k * d + k + d + 1) + 31) +
          2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) +
          2 * (d + 1) + 2 * i =
        ms.index 71 + 2 * ((d + 1) + i) := by
      rw [hfr.idxWStarOdd]; omega
    rw [haddr, hsaved ((d + 1) + i) (by omega)]
    rfl
  have hk_bound : k1 ≤ B := by
    rw [hfr.indexZero3, hfr.idxD, hi_eq, hfr.idxUStarOdd] at hk1
    exact le_trans (le_trans hk1 (lor_loadSaved_bound m k d 0 i 0 _
      (by omega) (by omega) (by omega) (by omega))) hB
  exact ⟨m1, k1, hk_bound, e1, by rw [hd1, Function.update_self, hval],
    fun idx h1 => by rw [hd1, Function.update_of_ne h1],
    fun reg h5 h7 _ h35 h37 => hi1 reg h5 h7 h35 h37⟩

/-! ### Cell and Element Bodies for Calls 0–3 -/

private theorem lor_one_le_S2 (m k d : Nat) : 1 ≤ ((m + k) + (d + 1)) ^ 2 :=
  Nat.one_le_pow 2 _ (by omega)

private theorem lor_S_le_S2 (m k d : Nat) : (m + k) + (d + 1) ≤ ((m + k) + (d + 1)) ^ 2 := by
  rw [pow_two]; nlinarith only

/-- Read-only matrix cell body for `lorZeroMatrix A F h` (`r` in `31`, `c` in `33`). -/
def lorZeroMatCell : Block :=
  .branch (.addrLT 31 11)
    (loadSavedEntry 3 31 33 15 67 1)
    (.branch (.addrLT 31 23)
      (.seq (subIdxBlock 9 31 11) (loadSavedEntry 57 9 33 15 67 1))
      (.branch (.addrLT 31 25)
        (.seq (subIdxBlock 9 31 23)
          (.seq (loadSavedEntry 57 9 33 15 67 1) (.op (.sub 1 3 1))))
        (.branch (.addrLT 31 27)
          (loadSavedEntry 61 3 33 15 67 1)
          (.seq (loadSavedEntry 61 3 33 15 67 1) (.op (.sub 1 3 1))))))

private theorem lorZeroMatCell_correct {P : K → Prop} {m k d r c : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (hr : r < (m + (k + k)) + 2) (hc : c < d)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hr31 : ms.index 31 = r) (hc33 : ms.index 33 = c) :
    CellEvalPost P lorZeroMatCell ms (1150 * ((m + k) + (d + 1)) ^ 2)
      (lorZeroMatrix A F h ⟨r, hr⟩ ⟨c, hc⟩) := by
  have h1S2 := lor_one_le_S2 m k d
  have hS2 := lor_S_le_S2 m k d
  unfold lorZeroMatCell lorZeroMatrix
  simp only [Matrix.of_apply]
  refine CellEvalPost.branch_dite (B' := 1140 * ((m + k) + (d + 1)) ^ 2)
    (by rw [hr31, hfr.idxM]) (by omega) (fun hr1 => ?_) (fun hge1 => ?_)
  · exact cell_load_A (by omega) (by decide) (by decide) ms hfr hr31 hr1 hc33 hc
  · refine CellEvalPost.branch_dite (B' := 1130 * ((m + k) + (d + 1)) ^ 2)
      (by rw [hr31, hfr.idxMK]) (by omega) (fun hr2 => ?_) (fun hge2 => ?_)
    · refine CellEvalPost.subIdx_goal (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
        (Or.inl rfl) (by decide) (by decide) hfr
        (by rw [hfr.idxM]; linarith only [hS2, h1S2])
        (fun m0 hfr0 _ hi9 ho0 => ?_)
      rw [hr31, hfr.idxM] at hi9
      exact cell_load_F (by omega) (by decide) (by decide) m0 hfr0 hi9 (by omega)
        ((ho0 33 (by decide) (by decide)).trans hc33) hc
    · refine CellEvalPost.branch_dite (B' := 1120 * ((m + k) + (d + 1)) ^ 2)
        (by rw [hr31, hfr.idxM2K]) (by omega) (fun hr3 => ?_) (fun _ => ?_)
      · refine CellEvalPost.subIdx_goal (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
          (Or.inl rfl) (by decide) (by decide) hfr
          (by rw [hfr.idxMK]; linarith only [hS2, h1S2])
          (fun m0 hfr0 _ hi9 ho0 => ?_)
        rw [hr31, hfr.idxMK] at hi9
        exact CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2) (by omega) hfr0.dataZero3 hP
          (cell_load_F le_rfl (by decide) (by decide) m0 hfr0 hi9 (by omega)
            ((ho0 33 (by decide) (by decide)).trans hc33) hc)
      · refine CellEvalPost.branch_ite (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
          (by rw [hr31, hfr.idxM2K1]) (by omega)
          (fun _ => cell_load_h (by omega) (by decide) ms hfr hc33 hc)
          (fun _ => CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2)
            (by omega) hfr.dataZero3 hP (cell_load_h le_rfl (by decide) ms hfr hc33 hc))

/-- Read-only vector element body for `lorZeroRHS b f₀ h₀` (`r` in `31`). -/
def lorZeroRHSCell : Block :=
  .branch (.addrLT 31 11)
    (loadSavedEntry 55 3 31 15 67 1)
    (.branch (.addrLT 31 23)
      (.seq (subIdxBlock 9 31 11)
        (.seq (loadSavedEntry 59 3 9 15 67 1) (.op (.sub 1 3 1))))
      (.branch (.addrLT 31 25)
        (.seq (subIdxBlock 9 31 23) (loadSavedEntry 59 3 9 15 67 1))
        (.branch (.addrLT 31 27)
          (.seq (loadSavedEntry 63 3 3 15 67 1) (.op (.sub 1 3 1)))
          (loadSavedEntry 63 3 3 15 67 1))))

private theorem lorZeroRHSCell_correct {P : K → Prop} {m k d r : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (hr : r < (m + (k + k)) + 2)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hr31 : ms.index 31 = r) :
    CellEvalPost P lorZeroRHSCell ms (1150 * ((m + k) + (d + 1)) ^ 2)
      (lorZeroRHS b f₀ h₀ ⟨r, hr⟩) := by
  have h1S2 := lor_one_le_S2 m k d
  have hS2 := lor_S_le_S2 m k d
  unfold lorZeroRHSCell lorZeroRHS
  dsimp only
  refine CellEvalPost.branch_dite (B' := 1140 * ((m + k) + (d + 1)) ^ 2)
    (by rw [hr31, hfr.idxM]) (by omega) (fun hr1 => ?_) (fun hge1 => ?_)
  · exact cell_load_b (by omega) (by decide) ms hfr hr31 hr1
  · refine CellEvalPost.branch_dite (B' := 1130 * ((m + k) + (d + 1)) ^ 2)
      (by rw [hr31, hfr.idxMK]) (by omega) (fun hr2 => ?_) (fun hge2 => ?_)
    · refine CellEvalPost.subIdx_goal (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
        (Or.inl rfl) (by decide) (by decide) hfr
        (by rw [hfr.idxM]; linarith only [hS2, h1S2])
        (fun m0 hfr0 _ hi9 _ => ?_)
      rw [hr31, hfr.idxM] at hi9
      exact CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2) (by omega) hfr0.dataZero3 hP
        (cell_load_f0 le_rfl (by decide) m0 hfr0 hi9 (by omega))
    · refine CellEvalPost.branch_dite (B' := 1120 * ((m + k) + (d + 1)) ^ 2)
        (by rw [hr31, hfr.idxM2K]) (by omega) (fun hr3 => ?_) (fun _ => ?_)
      · refine CellEvalPost.subIdx_goal (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
          (Or.inl rfl) (by decide) (by decide) hfr
          (by rw [hfr.idxMK]; linarith only [hS2, h1S2])
          (fun m0 hfr0 _ hi9 _ => ?_)
        rw [hr31, hfr.idxMK] at hi9
        exact cell_load_f0 (by omega) (by decide) m0 hfr0 hi9 (by omega)
      · refine CellEvalPost.branch_ite (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
          (by rw [hr31, hfr.idxM2K1]) (by omega)
          (fun _ => CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2)
            (by omega) hfr.dataZero3 hP (cell_load_h0 le_rfl ms hfr))
          (fun _ => cell_load_h0 (by omega) ms hfr)

/-- Read-only matrix cell body for `lorAugMatrix A b F f₀ h h₀` (`r` in `31`, `c` in `33`). -/
def lorAugMatCell : Block :=
  .branch (.addrLT 31 11)
    (.branch (.addrLT 33 15)
      (loadSavedEntry 3 31 33 15 67 1)
      (.branch (.addrLT 33 19)
        (.seq (loadSavedEntry 55 3 31 15 67 1) (.op (.sub 1 3 1)))
        (.op (.const 1 0))))
    (.branch (.addrLT 31 41)
      (.branch (.addrLT 33 15)
        (loadSavedEntry 61 3 33 15 67 1)
        (.branch (.addrLT 33 19)
          (loadSavedEntry 63 3 3 15 67 1)
          (.op (.const 1 0))))
      (.branch (.addrLT 31 43)
        (.branch (.addrLT 33 15)
          (.seq (loadSavedEntry 61 3 33 15 67 1) (.op (.sub 1 3 1)))
          (.branch (.addrLT 33 19)
            (.seq (loadSavedEntry 63 3 3 15 67 1) (.op (.sub 1 3 1)))
            (.op (.const 1 0))))
        (.branch (.addrLT 31 45)
          (.branch (.addrLT 33 15)
            (.op (.const 1 0))
            (.branch (.addrLT 33 19)
              (.op (.const 1 (-1)))
              (.op (.const 1 0))))
          (.branch (.addrLT 31 47)
            (.seq (subIdxBlock 9 31 45)
              (.branch (.addrLT 33 15)
                (loadSavedEntry 57 9 33 15 67 1)
                (.branch (.addrLT 33 19)
                  (loadSavedEntry 59 3 9 15 67 1)
                  (.seq (subIdxBlock 35 33 19) (eqIdxConstBlock 35 9 (-1))))))
            (.seq (subIdxBlock 9 31 47)
              (.branch (.addrLT 33 15)
                (.seq (loadSavedEntry 57 9 33 15 67 1) (.op (.sub 1 3 1)))
                (.branch (.addrLT 33 19)
                  (.seq (loadSavedEntry 59 3 9 15 67 1) (.op (.sub 1 3 1)))
                  (.seq (subIdxBlock 35 33 19) (eqIdxConstBlock 35 9 1)))))))))

private theorem lorAugMatCell_correct {P : K → Prop} {m k d r c : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (hr : r < (m + 3) + (k + k)) (hc : c < (d + 1) + k)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hr31 : ms.index 31 = r) (hc33 : ms.index 33 = c) :
    CellEvalPost P lorAugMatCell ms (1150 * ((m + k) + (d + 1)) ^ 2)
      (lorAugMatrix A b F f₀ h h₀ ⟨r, hr⟩ ⟨c, hc⟩) := by
  have h1S2 := lor_one_le_S2 m k d
  have hS2 := lor_S_le_S2 m k d
  unfold lorAugMatCell lorAugMatrix
  simp only [Matrix.of_apply]
  refine CellEvalPost.branch_dite (B' := 1140 * ((m + k) + (d + 1)) ^ 2)
    (by rw [hr31, hfr.idxM]) (by omega) (fun hr1 => ?_) (fun _ => ?_)
  · refine CellEvalPost.branch_dite (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
      (by rw [hc33, hfr.idxD]) (by omega)
      (fun hc1 => cell_load_A (by omega) (by decide) (by decide) ms hfr hr31 hr1 hc33 hc1)
      (fun _ => CellEvalPost.branch_ite (B' := 1055 * ((m + k) + (d + 1)) ^ 2)
        (by rw [hc33, hfr.idxD1]) (by omega)
        (fun _ => CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2)
          (by omega) hfr.dataZero3 hP (cell_load_b le_rfl (by decide) ms hfr hr31 hr1))
        (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData))
  · refine CellEvalPost.branch_ite (B' := 1130 * ((m + k) + (d + 1)) ^ 2)
      (by rw [hr31, hfr.idxM1]) (by omega) (fun _ => ?_) (fun _ => ?_)
    · refine CellEvalPost.branch_dite (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
        (by rw [hc33, hfr.idxD]) (by omega)
        (fun hc1 => cell_load_h (by omega) (by decide) ms hfr hc33 hc1)
        (fun _ => CellEvalPost.branch_ite (B' := 1055 * ((m + k) + (d + 1)) ^ 2)
          (by rw [hc33, hfr.idxD1]) (by omega)
          (fun _ => cell_load_h0 (by omega) ms hfr)
          (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData))
    · refine CellEvalPost.branch_ite (B' := 1120 * ((m + k) + (d + 1)) ^ 2)
        (by rw [hr31, hfr.idxM2]) (by omega) (fun _ => ?_) (fun _ => ?_)
      · refine CellEvalPost.branch_dite (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
          (by rw [hc33, hfr.idxD]) (by omega)
          (fun hc1 => CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2)
            (by omega) hfr.dataZero3 hP (cell_load_h le_rfl (by decide) ms hfr hc33 hc1))
          (fun _ => CellEvalPost.branch_ite (B' := 1055 * ((m + k) + (d + 1)) ^ 2)
            (by rw [hc33, hfr.idxD1]) (by omega)
            (fun _ => CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2)
              (by omega) hfr.dataZero3 hP (cell_load_h0 le_rfl ms hfr))
            (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData))
      · refine CellEvalPost.branch_dite (B' := 1110 * ((m + k) + (d + 1)) ^ 2)
          (by rw [hr31, hfr.idxM3]) (by omega) (fun _ => ?_) (fun hge4 => ?_)
        · refine CellEvalPost.branch_ite (B' := 10)
            (by rw [hc33, hfr.idxD]) (by omega)
            (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData)
            (fun _ => CellEvalPost.branch_ite (B' := 5)
              (by rw [hc33, hfr.idxD1]) (by omega)
              (fun _ => CellEvalPost.constNeg1 (by omega) hP ms hfr.allData)
              (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData))
        · refine CellEvalPost.branch_dite (B' := 1100 * ((m + k) + (d + 1)) ^ 2)
            (by rw [hr31, hfr.idxM3K]) (by omega) (fun hr5 => ?_) (fun hge5 => ?_)
          · refine CellEvalPost.subIdx_goal (B' := 1070 * ((m + k) + (d + 1)) ^ 2)
              (Or.inl rfl) (by decide) (by decide) hfr
              (by rw [hfr.idxM3]; linarith only [hS2, h1S2])
              (fun m0 hfr0 _ hi9 ho0 => ?_)
            rw [hr31, hfr.idxM3] at hi9
            have hm0_33 : m0.index 33 = c := (ho0 33 (by decide) (by decide)).trans hc33
            refine CellEvalPost.branch_dite (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
              (by rw [hm0_33, hfr0.idxD]) (by omega)
              (fun hc1 => cell_load_F (by omega) (by decide) (by decide) m0 hfr0
                hi9 (by omega) hm0_33 hc1)
              (fun _ => CellEvalPost.branch_ite (B' := 1055 * ((m + k) + (d + 1)) ^ 2)
                (by rw [hm0_33, hfr0.idxD1]) (by omega)
                (fun _ => cell_load_f0 (by omega) (by decide) m0 hfr0 hi9 (by omega))
                (fun _ => ?_))
            refine CellEvalPost.subIdx_goal (B' := 5)
              (Or.inr rfl) (by decide) (by decide) hfr0
              (by rw [hfr0.idxD1]; linarith only [hS2, h1S2])
              (fun m1 hfr1 _ hi35 ho1 => ?_)
            rw [hm0_33, hfr0.idxD1] at hi35
            have hm1_9 : m1.index 9 = r - (m + 3) := (ho1 9 (by decide) (by decide)).trans hi9
            exact CellEvalPost.eqIdxConst (by rw [hi35, hm1_9]) le_rfl hP
              (by push_cast; rfl) hP.negOne hfr1.allData
          · refine CellEvalPost.subIdx_goal (B' := 1070 * ((m + k) + (d + 1)) ^ 2)
              (Or.inl rfl) (by decide) (by decide) hfr
              (by rw [hfr.idxM3K]; linarith only [hS2, h1S2])
              (fun m0 hfr0 _ hi9 ho0 => ?_)
            rw [hr31, hfr.idxM3K] at hi9
            have hm0_33 : m0.index 33 = c := (ho0 33 (by decide) (by decide)).trans hc33
            refine CellEvalPost.branch_dite (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
              (by rw [hm0_33, hfr0.idxD]) (by omega)
              (fun hc1 => CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2)
                (by omega) hfr0.dataZero3 hP
                (cell_load_F le_rfl (by decide) (by decide) m0 hfr0 hi9 (by omega) hm0_33 hc1))
              (fun _ => CellEvalPost.branch_ite (B' := 1055 * ((m + k) + (d + 1)) ^ 2)
                (by rw [hm0_33, hfr0.idxD1]) (by omega)
                (fun _ => CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2)
                  (by omega) hfr0.dataZero3 hP
                  (cell_load_f0 le_rfl (by decide) m0 hfr0 hi9 (by omega)))
                (fun _ => ?_))
            refine CellEvalPost.subIdx_goal (B' := 5)
              (Or.inr rfl) (by decide) (by decide) hfr0
              (by rw [hfr0.idxD1]; linarith only [hS2, h1S2])
              (fun m1 hfr1 _ hi35 ho1 => ?_)
            rw [hm0_33, hfr0.idxD1] at hi35
            have hm1_9 : m1.index 9 = r - ((m + 3) + k) :=
              (ho1 9 (by decide) (by decide)).trans hi9
            exact CellEvalPost.eqIdxConst (by rw [hi35, hm1_9]) le_rfl hP
              Rat.cast_one hP.one hfr1.allData

/-- Read-only RHS element body for `lorAugRHS m k` (`r` in `31`). -/
def lorAugRHSCell : Block :=
  .branch (.addrLT 31 11) (.op (.const 1 0))
    (.branch (.addrLT 31 41) (.op (.const 1 1))
      (.branch (.addrLT 31 43) (.op (.const 1 (-1)))
        (.op (.const 1 0))))

private theorem lorAugRHSCell_correct {P : K → Prop} {m k d r : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (hr : r < (m + 3) + (k + k))
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hr31 : ms.index 31 = r) :
    CellEvalPost P lorAugRHSCell ms 10 (lorAugRHS m k ⟨r, hr⟩) := by
  unfold lorAugRHSCell lorAugRHS
  refine CellEvalPost.branch_ite (B' := 8) (by rw [hr31, hfr.idxM]) (by omega)
    (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData)
    (fun _ => CellEvalPost.branch_ite (B' := 5) (by rw [hr31, hfr.idxM1]) (by omega)
      (fun _ => CellEvalPost.const1 (by omega) hP ms hfr.allData)
      (fun _ => CellEvalPost.branch_ite (B' := 1) (by rw [hr31, hfr.idxM2]) (by omega)
        (fun _ => CellEvalPost.constNeg1 le_rfl hP ms hfr.allData)
        (fun _ => CellEvalPost.const0 le_rfl hP ms hfr.allData)))

/-- Read-only objective element body for `lorAugObj d k` (`c` in `31` during `writeEvenVecStream`). -/
def lorAugObjCell : Block :=
  .branch (.addrLT 31 15) (.op (.const 1 0))
    (.branch (.addrLT 31 19) (.op (.const 1 1))
      (.op (.const 1 0)))

private theorem lorAugObjCell_correct {P : K → Prop} {m k d c : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (hc : c < (d + 1) + k)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hc31 : ms.index 31 = c) :
    CellEvalPost P lorAugObjCell ms 10 (lorAugObj d k ⟨c, hc⟩) := by
  unfold lorAugObjCell lorAugObj
  refine CellEvalPost.branch_ite (B' := 5) (by rw [hc31, hfr.idxD]) (by omega)
    (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData)
    (fun _ => CellEvalPost.branch_ite (B' := 1) (by rw [hc31, hfr.idxD1]) (by omega)
      (fun _ => CellEvalPost.const1 le_rfl hP ms hfr.allData)
      (fun _ => CellEvalPost.const0 le_rfl hP ms hfr.allData))

/-- Read-only matrix cell body for `lorDiagG d k` (`r` in `31`, `c` in `33`). -/
def lorDiagGCell : Block :=
  .branch (.addrLT 31 19) (.op (.const 1 0))
    (eqIdxConstBlock 31 33 2)

private theorem lorDiagGCell_correct {P : K → Prop} {m k d r c : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (hr : r < (d + 1) + k) (hc : c < (d + 1) + k)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hr31 : ms.index 31 = r) (hc33 : ms.index 33 = c) :
    CellEvalPost P lorDiagGCell ms 10 (lorDiagG d k ⟨r, hr⟩ ⟨c, hc⟩) := by
  unfold lorDiagGCell lorDiagG
  simp only [Matrix.of_apply]
  refine CellEvalPost.branch_ite (B' := 5) (by rw [hr31, hfr.idxD1]) (by omega)
    (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData)
    (fun _ => CellEvalPost.eqIdxConst (by rw [hr31, hc33]) le_rfl hP
      (Rat.cast_ofNat 2) hP.two hfr.allData)

/-- Zero vector element body for Call 2's linear objective `0`. -/
def zeroValCell : Block := .op (.const 1 0)

private theorem zeroValCell_correct {P : K → Prop} (hP : LorTapeClosed P)
    (ms : Memory K) (hs : ms.AllData P) :
    CellEvalPost P zeroValCell ms 1 (0 : K) :=
  CellEvalPost.const0 le_rfl hP ms hs

/-- Read-only matrix cell body for `lorBdryMatrix A b F f₀ h h₀` (`r` in `31`, `c` in `33`). -/
def lorBdryMatCell : Block :=
  .branch (.addrLT 31 49)
    lorAugMatCell
    (.branch (.addrLT 31 51)
      (.branch (.addrLT 33 19)
        (.op (.const 1 0))
        (.seq (subIdxBlock 9 31 49)
          (.seq (subIdxBlock 35 33 19) (eqIdxConstBlock 35 9 1))))
      (.branch (.addrLT 33 19)
        (.op (.const 1 0))
        (.seq (subIdxBlock 9 31 51)
          (.seq (subIdxBlock 35 33 19) (eqIdxConstBlock 35 9 (-1))))))

private theorem lorBdryMatCell_correct {P : K → Prop} {m k d r c : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (hr : r < ((m + 3) + (k + k)) + (k + k)) (hc : c < (d + 1) + k)
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hr31 : ms.index 31 = r) (hc33 : ms.index 33 = c) :
    CellEvalPost P lorBdryMatCell ms (1200 * ((m + k) + (d + 1)) ^ 2)
      (lorBdryMatrix A b F f₀ h h₀ ⟨r, hr⟩ ⟨c, hc⟩) := by
  have h1S2 := lor_one_le_S2 m k d
  have hS2 := lor_S_le_S2 m k d
  unfold lorBdryMatCell lorBdryMatrix
  simp only [Matrix.of_apply]
  refine CellEvalPost.branch_dite (B' := 1150 * ((m + k) + (d + 1)) ^ 2)
    (by rw [hr31, hfr.idxMAug]) (by omega)
    (fun hr0 => lorAugMatCell_correct hP hr0 hc ms hfr hr31 hc33)
    (fun _ => ?_)
  refine CellEvalPost.branch_ite (B' := 50 * ((m + k) + (d + 1)) ^ 2)
    (by rw [hr31, hfr.idxMAugK]) (by omega) (fun _ => ?_) (fun _ => ?_)
  · refine CellEvalPost.branch_ite (B' := 40 * ((m + k) + (d + 1)) ^ 2)
      (by rw [hc33, hfr.idxD1]) (by omega)
      (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData)
      (fun _ => ?_)
    refine CellEvalPost.subIdx_goal (B' := 15 * ((m + k) + (d + 1)) ^ 2)
      (Or.inl rfl) (by decide) (by decide) hfr
      (by rw [hfr.idxMAug]; linarith only [hS2, h1S2])
      (fun m0 hfr0 _ hi9 ho0 => ?_)
    rw [hr31, hfr.idxMAug] at hi9
    have hm0_33 : m0.index 33 = c := (ho0 33 (by decide) (by decide)).trans hc33
    refine CellEvalPost.subIdx_goal (B' := 5)
      (Or.inr rfl) (by decide) (by decide) hfr0
      (by rw [hfr0.idxD1]; linarith only [hS2, h1S2])
      (fun m1 hfr1 _ hi35 ho1 => ?_)
    rw [hm0_33, hfr0.idxD1] at hi35
    have hm1_9 : m1.index 9 = r - ((m + 3) + (k + k)) := (ho1 9 (by decide) (by decide)).trans hi9
    exact CellEvalPost.eqIdxConst (by rw [hi35, hm1_9]) le_rfl hP Rat.cast_one hP.one hfr1.allData
  · refine CellEvalPost.branch_ite (B' := 40 * ((m + k) + (d + 1)) ^ 2)
      (by rw [hc33, hfr.idxD1]) (by omega)
      (fun _ => CellEvalPost.const0 (by omega) hP ms hfr.allData)
      (fun _ => ?_)
    refine CellEvalPost.subIdx_goal (B' := 15 * ((m + k) + (d + 1)) ^ 2)
      (Or.inl rfl) (by decide) (by decide) hfr
      (by rw [hfr.idxMAugK]; linarith only [hS2, h1S2])
      (fun m0 hfr0 _ hi9 ho0 => ?_)
    rw [hr31, hfr.idxMAugK] at hi9
    have hm0_33 : m0.index 33 = c := (ho0 33 (by decide) (by decide)).trans hc33
    refine CellEvalPost.subIdx_goal (B' := 5)
      (Or.inr rfl) (by decide) (by decide) hfr0
      (by rw [hfr0.idxD1]; linarith only [hS2, h1S2])
      (fun m1 hfr1 _ hi35 ho1 => ?_)
    rw [hm0_33, hfr0.idxD1] at hi35
    have hm1_9 : m1.index 9 = r - (((m + 3) + (k + k)) + k) :=
      (ho1 9 (by decide) (by decide)).trans hi9
    exact CellEvalPost.eqIdxConst (by rw [hi35, hm1_9]) le_rfl hP
      (by push_cast; rfl) hP.negOne hfr1.allData

/-- Read-only RHS element body for `lorBdryRHS (augU wStar)` (`r` in `31`, with `wStar` saved at
`wStarOdd` (`71`) so `uStar` begins at `uStarOdd` (`89`)). -/
def lorBdryRHSCell : Block :=
  .branch (.addrLT 31 49)
    lorAugRHSCell
    (.branch (.addrLT 31 51)
      (.seq (subIdxBlock 9 31 49) (loadSavedEntry 3 3 9 15 89 1))
      (.seq (subIdxBlock 9 31 51)
        (.seq (loadSavedEntry 3 3 9 15 89 1) (.op (.sub 1 3 1)))))

private theorem lorBdryRHSCell_correct {P : K → Prop} {m k d r : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {wStar : Fin ((d + 1) + k) → K}
    (hP : LorTapeClosed P)
    (hr : r < ((m + 3) + (k + k)) + (k + k))
    (ms : Memory K) (hfr : LorFrameState A b F f₀ h h₀ P ms)
    (hsaved : SavedAugVec 71 wStar ms)
    (hr31 : ms.index 31 = r) :
    CellEvalPost P lorBdryRHSCell ms (1200 * ((m + k) + (d + 1)) ^ 2)
      (lorBdryRHS (augU wStar) ⟨r, hr⟩) := by
  have h1S2 := lor_one_le_S2 m k d
  have hS2 := lor_S_le_S2 m k d
  unfold lorBdryRHSCell lorBdryRHS
  dsimp only
  refine CellEvalPost.branch_dite (B' := 1150 * ((m + k) + (d + 1)) ^ 2)
    (by rw [hr31, hfr.idxMAug]) (by omega)
    (fun hr0 => CellEvalPost.mono (by omega) (lorAugRHSCell_correct hP hr0 ms hfr hr31))
    (fun hge0 => ?_)
  refine CellEvalPost.branch_dite (B' := 1100 * ((m + k) + (d + 1)) ^ 2)
    (by rw [hr31, hfr.idxMAugK]) (by omega) (fun hr1 => ?_) (fun hge1 => ?_)
  · refine CellEvalPost.subIdx_goal (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
      (Or.inl rfl) (by decide) (by decide) hfr
      (by rw [hfr.idxMAug]; linarith only [hS2, h1S2])
      (fun m0 hfr0 hd0 hi9 ho0 => ?_)
    rw [hr31, hfr.idxMAug] at hi9
    have hsaved0 : SavedAugVec 71 wStar m0 := fun c hc => by
      rw [hd0, ho0 71 (by decide) (by decide)]; exact hsaved c hc
    exact cell_load_uStar (by omega) (by decide) m0 hfr0 hsaved0 hi9 (by omega)
  · refine CellEvalPost.subIdx_goal (B' := 1060 * ((m + k) + (d + 1)) ^ 2)
      (Or.inl rfl) (by decide) (by decide) hfr
      (by rw [hfr.idxMAugK]; linarith only [hS2, h1S2])
      (fun m0 hfr0 hd0 hi9 ho0 => ?_)
    rw [hr31, hfr.idxMAugK] at hi9
    have hsaved0 : SavedAugVec 71 wStar m0 := fun c hc => by
      rw [hd0, ho0 71 (by decide) (by decide)]; exact hsaved c hc
    exact CellEvalPost.neg (B' := 1050 * ((m + k) + (d + 1)) ^ 2) (by omega) hfr0.dataZero3 hP
      (cell_load_uStar le_rfl (by decide) m0 hfr0 hsaved0 hi9 (by omega))

/-! ### Full Input-Tape Assembly Blocks (`assembleLorCall0..3`) -/

private theorem lor_assemble_step_bound (m k d R C kMat kVec1 kVec2 kFin : Nat)
    (hR : R ≤ 5 * ((m + k) + (d + 1)))
    (hC : C ≤ (m + k) + (d + 1))
    (hkMat : kMat ≤ R * (C * (1200 * ((m + k) + (d + 1)) ^ 2 + 6) + 5) + 2)
    (hkVec1 : kVec1 ≤ R * (1200 * ((m + k) + (d + 1)) ^ 2 + 6) + 2)
    (hkVec2 : kVec2 ≤ C * (1200 * ((m + k) + (d + 1)) ^ 2 + 6) + 2)
    (hkFin : kFin ≤ 5 * (R + C) + 6) :
    1 + (kMat + (kVec1 + (kVec2 + kFin))) ≤ polyBound 25000 4 (m + k + d) := by
  let S := (m + k) + (d + 1)
  have hS_eq : S = (m + k + d) + 1 := by dsimp [S]; omega
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS2 : S ≤ S ^ 2 := by rw [pow_two]; nlinarith only [hS1]
  have hS3 : S ^ 2 ≤ S ^ 3 := Nat.pow_le_pow_right hS1 (by decide)
  have hS4 : S ^ 3 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
  have h1S2 : 1 ≤ S ^ 2 := le_trans hS1 hS2
  have h1S4 : 1 ≤ S ^ 4 := le_trans h1S2 (le_trans hS3 hS4)
  have hB : 1200 * S ^ 2 + 6 ≤ 1206 * S ^ 2 := by omega
  have hCB : C * (1200 * S ^ 2 + 6) + 5 ≤ 1211 * S ^ 3 := by
    calc
      C * (1200 * S ^ 2 + 6) + 5 ≤ S * (1206 * S ^ 2) + 5 * S ^ 3 :=
        Nat.add_le_add (Nat.mul_le_mul hC hB) (by nlinarith only [h1S2, hS3])
      _ = 1211 * S ^ 3 := by ring
  have hkMat_b : kMat ≤ 6057 * S ^ 4 := by
    calc
      kMat ≤ R * (C * (1200 * S ^ 2 + 6) + 5) + 2 := hkMat
      _ ≤ (5 * S) * (1211 * S ^ 3) + 2 * S ^ 4 :=
        Nat.add_le_add (Nat.mul_le_mul hR hCB) (by omega)
      _ = 6057 * S ^ 4 := by ring
  have hkVec1_b : kVec1 ≤ 6032 * S ^ 4 := by
    have h1 : R * (1200 * S ^ 2 + 6) ≤ 6030 * S ^ 3 := by
      calc
        R * (1200 * S ^ 2 + 6) ≤ (5 * S) * (1206 * S ^ 2) := Nat.mul_le_mul hR hB
        _ = 6030 * S ^ 3 := by ring
    calc
      kVec1 ≤ R * (1200 * S ^ 2 + 6) + 2 := hkVec1
      _ ≤ 6030 * S ^ 3 + 2 * S ^ 4 := Nat.add_le_add h1 (by omega)
      _ ≤ 6030 * S ^ 4 + 2 * S ^ 4 := Nat.add_le_add_right (Nat.mul_le_mul_left 6030 hS4) _
      _ = 6032 * S ^ 4 := by ring
  have hkVec2_b : kVec2 ≤ 1208 * S ^ 4 := by
    have h1 : C * (1200 * S ^ 2 + 6) ≤ 1206 * S ^ 3 := by
      calc
        C * (1200 * S ^ 2 + 6) ≤ S * (1206 * S ^ 2) := Nat.mul_le_mul hC hB
        _ = 1206 * S ^ 3 := by ring
    calc
      kVec2 ≤ C * (1200 * S ^ 2 + 6) + 2 := hkVec2
      _ ≤ 1206 * S ^ 3 + 2 * S ^ 4 := Nat.add_le_add h1 (by omega)
      _ ≤ 1206 * S ^ 4 + 2 * S ^ 4 := Nat.add_le_add_right (Nat.mul_le_mul_left 1206 hS4) _
      _ = 1208 * S ^ 4 := by ring
  have hkFin_b : kFin ≤ 36 * S ^ 4 := by
    have hRC : 5 * (R + C) + 6 ≤ 36 * S := by
      change R ≤ 5 * S at hR; change C ≤ S at hC; omega
    calc
      kFin ≤ 36 * S := le_trans hkFin hRC
      _ ≤ 36 * S ^ 4 := Nat.mul_le_mul_left 36 (le_trans hS2 (le_trans hS3 hS4))
  unfold polyBound
  rw [← hS_eq]
  linarith only [hkMat_b, hkVec1_b, hkVec2_b, hkFin_b, h1S4]

/-- Assemble Call 0 (`[M0, d]`, `lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀)`) in the
clean even bank. -/
def assembleLorCall0 : Block :=
  .seq startEvenStream
    (.seq (writeEvenMatStream 29 15 lorZeroMatCell)
      (.seq (writeEvenVecStream 29 lorZeroRHSCell)
        (finishEvenDims2 29 15)))

theorem assembleLorCall0_correct {P : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t steps, steps ≤ polyBound 25000 4 (m + k + d) ∧
      Block.Eval (Memory.AllData P) assembleLorCall0 s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      Call.pack
        (start [(m + (k + k)) + 2, d]
          (lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀))).memory
        (Call.oddFrame t) = t ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → t.data idx = s.data idx) := by
  obtain ⟨m1, e1, hfr1, hep1, hodd1⟩ := startEvenStream_correct s hframe heven
  obtain ⟨m2, k2, hk2, e2, hfr2, hep2, hodd2⟩ :=
    writeEvenMatStream_correct (rowsReg := 29) (colsReg := 15)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lorZeroMatrix A F h) [] m1 hfr1 hfr1.idxM0 hfr1.idxD hep1
      (fun r hr c hc ms hfr_s hr31 hc33 _ =>
        CellEvalPost.mono (by omega) (lorZeroMatCell_correct hP hr hc ms hfr_s hr31 hc33))
  rw [List.nil_append] at hep2
  obtain ⟨m3, k3, hk3, e3, hfr3, hep3, hodd3⟩ :=
    writeEvenVecStream_correct (lenReg := 29)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide)
      (lorZeroRHS b f₀ h₀) (matrixEntries (lorZeroMatrix A F h))
      m2 hfr2 hfr2.idxM0 hep2
      (fun r hr ms hfr_s hr31 _ =>
        CellEvalPost.mono (by omega) (lorZeroRHSCell_correct hP hr ms hfr_s hr31))
  obtain ⟨t, k4, hk4, e4, hfr4, hpack, hodd4⟩ :=
    finishEvenDims2_correct (rowsReg := 29) (colsReg := 15)
      (lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀))
      (by decide) (by decide) (by decide) (by decide)
      m3 hfr3 hfr3.idxM0 hfr3.idxD (by simpa only [lpInput] using hep3)
  have hsteps : 1 + (k2 + (k3 + k4)) ≤ polyBound 25000 4 (m + k + d) := by
    have h0 := lor_assemble_step_bound m k d ((m + (k + k)) + 2) d k2 k3 0 k4
      (by omega) (by omega) hk2 hk3 (by omega) hk4
    omega
  exact ⟨t, 1 + (k2 + (k3 + k4)), hsteps, e1.seq (e2.seq (e3.seq e4)), hfr4, hpack,
    fun idx hodd h1 =>
      (hodd4 idx hodd).trans ((hodd3 idx hodd h1).trans ((hodd2 idx hodd h1).trans (hodd1 idx hodd)))⟩

/-- Assemble Call 1 (`[M_aug, D_aug]`,
`lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k)`) in the clean even bank. -/
def assembleLorCall1 : Block :=
  .seq startEvenStream
    (.seq (writeEvenMatStream 49 21 lorAugMatCell)
      (.seq (writeEvenVecStream 49 lorAugRHSCell)
        (.seq (writeEvenVecStream 21 lorAugObjCell)
          (finishEvenDims2 49 21))))

theorem assembleLorCall1_correct {P : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t steps, steps ≤ polyBound 25000 4 (m + k + d) ∧
      Block.Eval (Memory.AllData P) assembleLorCall1 s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      Call.pack
        (start [(m + 3) + (k + k), (d + 1) + k]
          (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k))).memory
        (Call.oddFrame t) = t ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → t.data idx = s.data idx) := by
  have h1S2 := lor_one_le_S2 m k d
  obtain ⟨m1, e1, hfr1, hep1, hodd1⟩ := startEvenStream_correct s hframe heven
  obtain ⟨m2, k2, hk2, e2, hfr2, hep2, hodd2⟩ :=
    writeEvenMatStream_correct (rowsReg := 49) (colsReg := 21)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lorAugMatrix A b F f₀ h h₀) [] m1 hfr1 hfr1.idxMAug hfr1.idxDAug hep1
      (fun r hr c hc ms hfr_s hr31 hc33 _ =>
        CellEvalPost.mono (by omega) (lorAugMatCell_correct hP hr hc ms hfr_s hr31 hc33))
  rw [List.nil_append] at hep2
  obtain ⟨m3, k3, hk3, e3, hfr3, hep3, hodd3⟩ :=
    writeEvenVecStream_correct (lenReg := 49)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide)
      (lorAugRHS (K := K) m k) (matrixEntries (lorAugMatrix A b F f₀ h h₀))
      m2 hfr2 hfr2.idxMAug hep2
      (fun r hr ms hfr_s hr31 _ =>
        CellEvalPost.mono (by omega) (lorAugRHSCell_correct hP hr ms hfr_s hr31))
  obtain ⟨m4, k4, hk4, e4, hfr4, hep4, hodd4⟩ :=
    writeEvenVecStream_correct (lenReg := 21)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide)
      (lorAugObj (K := K) d k) (lpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k))
      m3 hfr3 hfr3.idxDAug (by simpa only [lpInput] using hep3)
      (fun c hc ms hfr_s hc31 _ =>
        CellEvalPost.mono (by omega) (lorAugObjCell_correct hP hc ms hfr_s hc31))
  obtain ⟨t, k5, hk5, e5, hfr5, hpack, hodd5⟩ :=
    finishEvenDims2_correct (rowsReg := 49) (colsReg := 21)
      (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k))
      (by decide) (by decide) (by decide) (by decide)
      m4 hfr4 hfr4.idxMAug hfr4.idxDAug (by simpa only [lpOptInput] using hep4)
  have hsteps : 1 + (k2 + (k3 + (k4 + k5))) ≤ polyBound 25000 4 (m + k + d) :=
    lor_assemble_step_bound m k d ((m + 3) + (k + k)) ((d + 1) + k) k2 k3 k4 k5
      (by omega) (by omega) hk2 hk3 hk4 hk5
  exact ⟨t, 1 + (k2 + (k3 + (k4 + k5))), hsteps, e1.seq (e2.seq (e3.seq (e4.seq e5))),
    hfr5, hpack,
    fun idx hodd h1 =>
      (hodd5 idx hodd).trans ((hodd4 idx hodd h1).trans
        ((hodd3 idx hodd h1).trans ((hodd2 idx hodd h1).trans (hodd1 idx hodd))))⟩

/-- Assemble Call 2 (`[M_aug, D_aug]`,
`qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0`) in the clean even bank. -/
def assembleLorCall2 : Block :=
  .seq startEvenStream
    (.seq (writeEvenMatStream 49 21 lorAugMatCell)
      (.seq (writeEvenVecStream 49 lorAugRHSCell)
        (.seq (writeEvenMatStream 21 21 lorDiagGCell)
          (.seq (writeEvenVecStream 21 zeroValCell)
            (finishEvenDims2 49 21)))))

theorem assembleLorCall2_correct {P : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (hP : LorTapeClosed P)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t steps, steps ≤ polyBound 30000 4 (m + k + d) ∧
      Block.Eval (Memory.AllData P) assembleLorCall2 s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      Call.pack
        (start [(m + 3) + (k + k), (d + 1) + k]
          (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0)).memory
        (Call.oddFrame t) = t ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → t.data idx = s.data idx) := by
  have h1S2 := lor_one_le_S2 m k d
  obtain ⟨m1, e1, hfr1, hep1, hodd1⟩ := startEvenStream_correct s hframe heven
  obtain ⟨m2, k2, hk2, e2, hfr2, hep2, hodd2⟩ :=
    writeEvenMatStream_correct (rowsReg := 49) (colsReg := 21)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lorAugMatrix A b F f₀ h h₀) [] m1 hfr1 hfr1.idxMAug hfr1.idxDAug hep1
      (fun r hr c hc ms hfr_s hr31 hc33 _ =>
        CellEvalPost.mono (by omega) (lorAugMatCell_correct hP hr hc ms hfr_s hr31 hc33))
  rw [List.nil_append] at hep2
  obtain ⟨m3, k3, hk3, e3, hfr3, hep3, hodd3⟩ :=
    writeEvenVecStream_correct (lenReg := 49)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide)
      (lorAugRHS (K := K) m k) (matrixEntries (lorAugMatrix A b F f₀ h h₀))
      m2 hfr2 hfr2.idxMAug hep2
      (fun r hr ms hfr_s hr31 _ =>
        CellEvalPost.mono (by omega) (lorAugRHSCell_correct hP hr ms hfr_s hr31))
  obtain ⟨m4, k4, hk4, e4, hfr4, hep4, hodd4⟩ :=
    writeEvenMatStream_correct (rowsReg := 21) (colsReg := 21)
      (B_step := 10)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lorDiagG (K := K) d k) (lpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k))
      m3 hfr3 hfr3.idxDAug hfr3.idxDAug (by simpa only [lpInput] using hep3)
      (fun r hr c hc ms hfr_s hr31 hc33 _ => lorDiagGCell_correct hP hr hc ms hfr_s hr31 hc33)
  obtain ⟨m5, k5, hk5, e5, hfr5, hep5, hodd5⟩ :=
    writeEvenVecStream_correct (lenReg := 21)
      (B_step := 1)
      (by decide) (by decide) (by decide)
      (0 : Fin ((d + 1) + k) → K)
      (lpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) ++ matrixEntries (lorDiagG d k))
      m4 hfr4 hfr4.idxDAug hep4
      (fun _ _ ms hfr_s _ _ => zeroValCell_correct hP ms hfr_s.allData)
  obtain ⟨t, k6, hk6, e6, hfr6, hpack, hodd6⟩ :=
    finishEvenDims2_correct (rowsReg := 49) (colsReg := 21)
      (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0)
      (by decide) (by decide) (by decide) (by decide)
      m5 hfr5 hfr5.idxMAug hfr5.idxDAug (by simpa only [qpInput] using hep5)
  have hpart := lor_assemble_step_bound m k d ((m + 3) + (k + k)) ((d + 1) + k) k2 k3 k5 k6
    (by omega) (by omega) hk2 hk3
    (le_trans hk5 (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) 2)) hk6
  have hk4_b : k4 ≤ 50 * ((m + k + d) + 1) ^ 4 := by
    let S := (m + k + d) + 1
    have hD : (d + 1) + k ≤ S := by dsimp [S]; omega
    have hS1 : 1 ≤ S := by dsimp [S]; omega
    have hS2 : S ≤ S ^ 2 := by rw [pow_two]; nlinarith only [hS1]
    have hS4 : S ^ 2 ≤ S ^ 4 := Nat.pow_le_pow_right hS1 (by decide)
    have h1S4 : 1 ≤ S ^ 4 := le_trans hS1 (le_trans hS2 hS4)
    have hinner : ((d + 1) + k) * (10 + 6) + 5 ≤ 21 * S := by omega
    have hmul : ((d + 1) + k) * (((d + 1) + k) * (10 + 6) + 5) + 2 ≤ 21 * S ^ 2 + 2 := by
      have hm := Nat.mul_le_mul hD hinner
      rw [pow_two]; linarith only [hm]
    calc
      k4 ≤ 21 * S ^ 2 + 2 := le_trans hk4 hmul
      _ ≤ 21 * S ^ 4 + 2 * S ^ 4 := Nat.add_le_add (Nat.mul_le_mul_left 21 hS4) (by omega)
      _ ≤ 50 * S ^ 4 := by omega
  have hsteps : 1 + (k2 + (k3 + (k4 + (k5 + k6)))) ≤ polyBound 30000 4 (m + k + d) := by
    unfold polyBound at hpart ⊢
    linarith only [hpart, hk4_b]
  exact ⟨t, 1 + (k2 + (k3 + (k4 + (k5 + k6)))), hsteps,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))), hfr6, hpack,
    fun idx hodd h1 =>
      (hodd6 idx hodd).trans ((hodd5 idx hodd h1).trans ((hodd4 idx hodd h1).trans
        ((hodd3 idx hodd h1).trans ((hodd2 idx hodd h1).trans (hodd1 idx hodd)))))⟩

/-- Assemble Call 3 (`[M_bdry, D_aug]`,
`lpOptInput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (augU wStar)) (lorAugObj d k)`) in the clean
even bank, reading `uStar = augU wStar` from `wStarOdd` (`71`, `uStarOdd = 89`). -/
def assembleLorCall3 : Block :=
  .seq startEvenStream
    (.seq (writeEvenMatStream 53 21 lorBdryMatCell)
      (.seq (writeEvenVecStream 53 lorBdryRHSCell)
        (.seq (writeEvenVecStream 21 lorAugObjCell)
          (finishEvenDims2 53 21))))

theorem assembleLorCall3_correct {P : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {wStar : Fin ((d + 1) + k) → K}
    (hP : LorTapeClosed P)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (hsaved : SavedAugVec 71 wStar s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t steps, steps ≤ polyBound 25000 4 (m + k + d) ∧
      Block.Eval (Memory.AllData P) assembleLorCall3 s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      Call.pack
        (start [((m + 3) + (k + k)) + (k + k), (d + 1) + k]
          (lpOptInput (lorBdryMatrix A b F f₀ h h₀)
            (lorBdryRHS (augU wStar)) (lorAugObj d k))).memory
        (Call.oddFrame t) = t ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → t.data idx = s.data idx) := by
  have h1S2 := lor_one_le_S2 m k d
  obtain ⟨m1, e1, hfr1, hep1, hodd1⟩ := startEvenStream_correct s hframe heven
  obtain ⟨m2, k2, hk2, e2, hfr2, hep2, hodd2⟩ :=
    writeEvenMatStream_correct (rowsReg := 53) (colsReg := 21)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (lorBdryMatrix A b F f₀ h h₀) [] m1 hfr1 hfr1.idxMBdry hfr1.idxDAug hep1
      (fun r hr c hc ms hfr_s hr31 hc33 _ =>
        lorBdryMatCell_correct hP hr hc ms hfr_s hr31 hc33)
  rw [List.nil_append] at hep2
  have hsaved2 : SavedAugVec 71 wStar m2 := fun c hc => by
    rw [hfr2.idxWStarOdd]
    have hodd_idx : ((2 * (m * d + m + k * d + k + d + 1) + 31) +
        2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10 + 2 * c =
        s.index 71 + 2 * c := by rw [hframe.idxWStarOdd]
    have hm_odd : (s.index 71 + 2 * c) % 2 = 1 := by rw [hframe.idxWStarOdd]; omega
    have hm_ne1 : s.index 71 + 2 * c ≠ 1 := by rw [hframe.idxWStarOdd]; omega
    rw [hodd_idx, hodd2 _ hm_odd hm_ne1, hodd1 _ hm_odd]
    exact hsaved c hc
  obtain ⟨m3, k3, hk3, e3, hfr3, hep3, hodd3⟩ :=
    writeEvenVecStream_correct (lenReg := 53)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide)
      (lorBdryRHS (augU wStar)) (matrixEntries (lorBdryMatrix A b F f₀ h h₀))
      m2 hfr2 hfr2.idxMBdry hep2
      (fun r hr ms hfr_s hr31 hodd_ms => by
        have hsaved_ms : SavedAugVec 71 wStar ms := fun c hc => by
          rw [hfr_s.idxWStarOdd, ← hfr2.idxWStarOdd]
          have hm_odd : (m2.index 71 + 2 * c) % 2 = 1 := by rw [hfr2.idxWStarOdd]; omega
          have hm_ne1 : m2.index 71 + 2 * c ≠ 1 := by rw [hfr2.idxWStarOdd]; omega
          rw [hodd_ms _ hm_odd hm_ne1]
          exact hsaved2 c hc
        exact lorBdryRHSCell_correct hP hr ms hfr_s hsaved_ms hr31)
  obtain ⟨m4, k4, hk4, e4, hfr4, hep4, hodd4⟩ :=
    writeEvenVecStream_correct (lenReg := 21)
      (B_step := 1200 * ((m + k) + (d + 1)) ^ 2)
      (by decide) (by decide) (by decide)
      (lorAugObj (K := K) d k)
      (lpInput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (augU wStar)))
      m3 hfr3 hfr3.idxDAug (by simpa only [lpInput] using hep3)
      (fun c hc ms hfr_s hc31 _ =>
        CellEvalPost.mono (by omega) (lorAugObjCell_correct hP hc ms hfr_s hc31))
  obtain ⟨t, k5, hk5, e5, hfr5, hpack, hodd5⟩ :=
    finishEvenDims2_correct (rowsReg := 53) (colsReg := 21)
      (lpOptInput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (augU wStar)) (lorAugObj d k))
      (by decide) (by decide) (by decide) (by decide)
      m4 hfr4 hfr4.idxMBdry hfr4.idxDAug (by simpa only [lpOptInput] using hep4)
  have hsteps : 1 + (k2 + (k3 + (k4 + k5))) ≤ polyBound 25000 4 (m + k + d) :=
    lor_assemble_step_bound m k d (((m + 3) + (k + k)) + (k + k)) ((d + 1) + k) k2 k3 k4 k5
      (by omega) (by omega) hk2 hk3 hk4 hk5
  exact ⟨t, 1 + (k2 + (k3 + (k4 + k5))), hsteps, e1.seq (e2.seq (e3.seq (e4.seq e5))),
    hfr5, hpack,
    fun idx hodd h1 =>
      (hodd5 idx hodd).trans ((hodd4 idx hodd h1).trans
        ((hodd3 idx hodd h1).trans ((hodd2 idx hodd h1).trans (hodd1 idx hodd))))⟩

end LorentzAssemblyBlocks

/-! ## Section 4: Post-Subroutine Stage Transitions and Witness Reconstruction (`postCall0..3`) -/

section LorentzPostCallStages

variable {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- Advance scratch odd address pointers `33, 35, 37` each by `+ 2`. -/
def bump3PtrsBy2 : Block :=
  .seq (.op (.incr 33 33))
    (.seq (.op (.incr 33 33))
      (.seq (.op (.incr 35 35))
        (.seq (.op (.incr 35 35))
          (.seq (.op (.incr 37 37)) (.op (.incr 37 37))))))

private theorem bump3PtrsBy2_correct {P : K → Prop} (s : Memory K) (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) bump3PtrsBy2 s 6 t ∧
      t.data = s.data ∧
      t.index 33 = s.index 33 + 2 ∧
      t.index 35 = s.index 35 + 2 ∧
      t.index 37 = s.index 37 + 2 ∧
      (∀ r, r ≠ 33 → r ≠ 35 → r ≠ 37 → t.index r = s.index r) := by
  obtain ⟨s1, e1, hd1, hi1, ho1⟩ := step_incr_lor 33 33 s hs
  obtain ⟨s2, e2, hd2, hi2, ho2⟩ := step_incr_lor 33 33 s1 e1.safe_end
  obtain ⟨s3, e3, hd3, hi3, ho3⟩ := step_incr_lor 35 35 s2 e2.safe_end
  obtain ⟨s4, e4, hd4, hi4, ho4⟩ := step_incr_lor 35 35 s3 e3.safe_end
  obtain ⟨s5, e5, hd5, hi5, ho5⟩ := step_incr_lor 37 37 s4 e4.safe_end
  obtain ⟨s6, e6, hd6, hi6, ho6⟩ := step_incr_lor 37 37 s5 e5.safe_end
  refine ⟨s6, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))),
    hd6.trans (hd5.trans (hd4.trans (hd3.trans (hd2.trans hd1)))), ?_, ?_, ?_, ?_⟩
  · rw [ho6 33 (by decide), ho5 33 (by decide), ho4 33 (by decide), ho3 33 (by decide), hi2, hi1]
  · rw [ho6 35 (by decide), ho5 35 (by decide), hi4, hi3, ho2 35 (by decide), ho1 35 (by decide)]
  · rw [hi6, hi5, ho4 37 (by decide), ho3 37 (by decide), ho2 37 (by decide), ho1 37 (by decide)]
  · intro r h33 h35 h37
    rw [ho6 r h37, ho5 r h37, ho4 r h35, ho3 r h35, ho2 r h33, ho1 r h33]

/-- Write `even[c] + even[D_aug + c]` (`data[2 * c] + data[index[77] + 2 * c]`) into
`w1Odd + 2 * c` (`index[69] + 2 * c`) for `0 ≤ c < index[countReg]`. -/
def addEvenRayToOddBlock (countReg : Nat) : Block :=
  .seq (.op (.addrConst 33 0))
    (.seq (.op (.addrCopy 35 77))
      (.seq (.op (.addrCopy 37 69))
        (Block.forRange 31 countReg
          (.seq (.op (.load 1 33))
            (.seq (.op (.load 5 35))
              (.seq (.op (.add 1 1 5))
                (.seq (.op (.store 37 1)) bump3PtrsBy2)))))))

private theorem addEvenRayToOddBlock_correct {P : K → Prop} {m k d count : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {countReg : Nat} (hcnt : countReg = 15 ∨ countReg = 21)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (hcnt_eq : s.index countReg = count) (_hcnt_le : count ≤ (d + 1) + k)
    (haddP : ∀ c < count, P (s.data (2 * c) + s.data (2 * ((d + 1) + k) + 2 * c))) :
    ∃ t steps, steps ≤ 15 * count + 10 ∧
      Block.Eval (Memory.AllData P) (addEvenRayToOddBlock countReg) s steps t ∧
      LorFrameState A b F f₀ h h₀ P t ∧
      (∀ c < count,
        t.data (t.index 69 + 2 * c) = s.data (2 * c) + s.data (2 * ((d + 1) + k) + 2 * c)) ∧
      (∀ idx, idx ≠ 1 → idx ≠ 5 → (∀ c < count, idx ≠ s.index 69 + 2 * c) →
        t.data idx = s.data idx) ∧
      (∀ i, t.data (2 * i) = s.data (2 * i) ∧ t.index (2 * i) = s.index (2 * i)) := by
  let w1Base := s.index 69
  have hw1_val : w1Base =
      (2 * (m * d + m + k * d + k + d + 1) + 31) +
        2 * (m * d + m + k * d + k + d + 1) + 10 := hframe.idxW1Odd
  obtain ⟨s1, e1, hd1, hi33_1, ho1⟩ := step_addrConst_lor 33 0 s hframe.allData
  obtain ⟨s2, e2, hd2, hi35_2, ho2⟩ := step_addrCopy_lor 35 77 s1 e1.safe_end
  rw [ho1 77 (by decide), hframe.idx2DAug] at hi35_2
  obtain ⟨s3, e3, hd3, hi37_3, ho3⟩ := step_addrCopy_lor 37 69 s2 e2.safe_end
  rw [ho2 69 (by decide), ho1 69 (by decide)] at hi37_3
  have hs3_data : s3.data = s.data := hd3.trans (hd2.trans hd1)
  have hcnt_not_scr : countReg ≠ 31 ∧ countReg ≠ 33 ∧ countReg ≠ 35 ∧ countReg ≠ 37 := by
    rcases hcnt with rfl | rfl <;> decide
  let I : Nat → Memory K → Prop := fun j ms =>
    ms.AllData P ∧
      ms.index 31 = j ∧
      ms.index 33 = 2 * j ∧
      ms.index 35 = 2 * ((d + 1) + k) + 2 * j ∧
      ms.index 37 = w1Base + 2 * j ∧
      ms.index countReg = count ∧
      (∀ r, r ≠ 31 → r ≠ 33 → r ≠ 35 → r ≠ 37 → ms.index r = s.index r) ∧
      (∀ c < j, ms.data (w1Base + 2 * c) =
        s.data (2 * c) + s.data (2 * ((d + 1) + k) + 2 * c)) ∧
      (∀ idx, idx ≠ 1 → idx ≠ 5 → (∀ c < j, idx ≠ w1Base + 2 * c) →
        ms.data idx = s.data idx)
  have hI0 : I 0 (s3.putIndex 31 0) := by
    refine ⟨e3.safe_end, by simp,
      by simpa [Memory.putIndex] using ((ho3 33 (by decide)).trans
        ((ho2 33 (by decide)).trans hi33_1)),
      by simpa [Memory.putIndex] using ((ho3 35 (by decide)).trans hi35_2),
      by simpa [Memory.putIndex] using hi37_3,
      by simpa [Memory.putIndex, hcnt_not_scr.1] using
        ((ho3 countReg hcnt_not_scr.2.2.2).trans
          ((ho2 countReg hcnt_not_scr.2.2.1).trans
            ((ho1 countReg hcnt_not_scr.2.1).trans hcnt_eq))),
      fun r h31 h33 h35 h37 => by
        simp only [Memory.putIndex, ne_eq, h31, not_false_eq_true, Function.update_of_ne]
        exact (ho3 r h37).trans ((ho2 r h35).trans (ho1 r h33)),
      fun _ hc => False.elim (Nat.not_lt_zero _ hc),
      fun idx _ _ _ => by simp [Memory.putIndex, hs3_data]⟩
  obtain ⟨t, kl, hkl, el, htI⟩ :=
    Block.Eval.forRange_invariant 31 countReg count 10 I s3 e3.safe_end hI0
      (fun _ ms ⟨hall, h31, _, _, _, hN, _⟩ => ⟨hall, h31, hN⟩)
      (fun j hj ms ⟨hall, h31, h33, h35, h37, hN, hothI, hdone, hrest⟩ => by
        have hev1 : ms.data (2 * j) = s.data (2 * j) :=
          hrest (2 * j) (by omega) (by omega) (fun c _ => by omega)
        have hev2 : ms.data (2 * ((d + 1) + k) + 2 * j) =
            s.data (2 * ((d + 1) + k) + 2 * j) :=
          hrest _ (by omega) (by omega) (fun c _ => by omega)
        obtain ⟨m1, el1, hd_m1, hi_m1⟩ := step_load_lor 1 33 ms hall
        rw [h33, hev1] at hd_m1
        have hm1_35 : m1.index 35 = 2 * ((d + 1) + k) + 2 * j := by rw [hi_m1, h35]
        have hm1_ev2 : m1.data (2 * ((d + 1) + k) + 2 * j) =
            s.data (2 * ((d + 1) + k) + 2 * j) := by
          rw [hd_m1, Function.update_of_ne (by omega), hev2]
        obtain ⟨m2, el2, hd_m2, hi_m2⟩ := step_load_lor 5 35 m1 el1.safe_end
        rw [hm1_35, hm1_ev2] at hd_m2
        have hm2_1 : m2.data 1 = s.data (2 * j) := by
          rw [hd_m2, Function.update_of_ne (by decide), hd_m1, Function.update_self]
        have hm2_5 : m2.data 5 = s.data (2 * ((d + 1) + k) + 2 * j) := by
          rw [hd_m2, Function.update_self]
        obtain ⟨m3, el3, hd_m3, hi_m3⟩ :=
          step_add_lor 1 1 5 m2 el2.safe_end (by rw [hm2_1, hm2_5]; exact haddP j hj)
        rw [hm2_1, hm2_5] at hd_m3
        have hm3_37 : m3.index 37 = w1Base + 2 * j := by rw [hi_m3, hi_m2, hi_m1, h37]
        have hm3_1 : m3.data 1 = s.data (2 * j) + s.data (2 * ((d + 1) + k) + 2 * j) := by
          rw [hd_m3, Function.update_self]
        obtain ⟨m4, el4, hd_m4, hi_m4⟩ := step_store_lor 37 1 m3 el3.safe_end
        rw [hm3_37, hm3_1] at hd_m4
        obtain ⟨m5, el5, hd_m5, hi33_5, hi35_5, hi37_5, ho_m5⟩ :=
          bump3PtrsBy2_correct m4 el4.safe_end
        have hm4_idx : m4.index = ms.index := hi_m4.trans (hi_m3.trans (hi_m2.trans hi_m1))
        rw [hm4_idx] at hi33_5 hi35_5 hi37_5
        have hm5_31 : m5.index 31 = j :=
          (ho_m5 31 (by decide) (by decide) (by decide)).trans (by rw [hm4_idx, h31])
        refine ⟨m5, 1 + (1 + (1 + (1 + 6))), by omega,
          el1.seq (el2.seq (el3.seq (el4.seq el5))), ?_⟩
        rw [hm5_31]
        refine ⟨el5.safe_end, by simp,
          by simp only [Memory.putIndex, show (33 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne, hi33_5, h33]; omega,
          by simp only [Memory.putIndex, show (35 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne, hi35_5, h35]; omega,
          by simp only [Memory.putIndex, show (37 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne, hi37_5, h37]; omega,
          by simpa [Memory.putIndex, hcnt_not_scr.1] using
            ((ho_m5 countReg hcnt_not_scr.2.1 hcnt_not_scr.2.2.1 hcnt_not_scr.2.2.2).trans
              (by rw [hm4_idx, hN])),
          fun r hr31 hr33 hr35 hr37 => by
            simp only [Memory.putIndex, ne_eq, hr31, not_false_eq_true, Function.update_of_ne]
            exact (ho_m5 r hr33 hr35 hr37).trans (by rw [hm4_idx]; exact hothI r hr31 hr33 hr35 hr37),
          fun c hc => by
            simp only [Memory.putIndex]
            rw [hd_m5, hd_m4]
            rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
            · rw [Function.update_of_ne (by omega), hd_m3, Function.update_of_ne (by omega),
                hd_m2, Function.update_of_ne (by omega), hd_m1, Function.update_of_ne (by omega)]
              exact hdone c hlt
            · rw [Function.update_self]
          ,
          fun idx h1 h5 hne => by
            simp only [Memory.putIndex]
            rw [hd_m5, hd_m4, Function.update_of_ne (hne j (Nat.lt_succ_self j)),
              hd_m3, Function.update_of_ne h1, hd_m2, Function.update_of_ne h5,
              hd_m1, Function.update_of_ne h1]
            exact hrest idx h1 h5 (fun c hc => hne c (Nat.lt_succ_of_lt hc))⟩)
  rcases htI with ⟨hall_t, _, _, _, _, _, hothI_t, hdone_t, hrest_t⟩
  have ht_69 : t.index 69 = w1Base := hothI_t 69 (by decide) (by decide) (by decide) (by decide)
  have ht_frame : LorFrameState A b F f₀ h h₀ P t :=
    LorFrameState.preserve hframe hall_t
      ((hrest_t 3 (by decide) (by decide) (fun c _ => by omega)).trans hframe.dataZero3)
      ((hothI_t 3 (by decide) (by decide) (by decide) (by decide)).trans hframe.indexZero3)
      (fun j hj => hrest_t _ (by omega) (by omega) (fun c _ => by omega))
      (fun r _ _ hns => hothI_t r
        (by rintro rfl; exact hns (by decide))
        (by rintro rfl; exact hns (by decide))
        (by rintro rfl; exact hns (by decide))
        (by rintro rfl; exact hns (by decide)))
  refine ⟨t, 1 + (1 + (1 + kl)), by omega, e1.seq (e2.seq (e3.seq el)), ht_frame,
    fun c hc => by rw [ht_69]; exact hdone_t c hc,
    hrest_t,
    fun i => ⟨hrest_t (2 * i) (by omega) (by omega) (fun c _ => by omega),
      hothI_t (2 * i) (by omega) (by omega) (by omega) (by omega)⟩⟩

/-- Compute `data[dstScalar] := ∑ i : Fin k, u_i * u_i` from `index[uBaseReg] + 2 * i`
(`uBaseReg ∈ {87, 89}`, `dstScalar ∈ {5, 9}`). -/
def normSqOddBlock (uBaseReg dstScalar : Nat) : Block :=
  .seq (.op (.const dstScalar 0))
    (.seq (.op (.addrCopy 33 uBaseReg))
      (Block.forRange 31 13
        (.seq (.op (.load 1 33))
          (.seq (.op (.mul 1 1 1))
            (.seq (.op (.add dstScalar dstScalar 1))
              (.seq (.op (.incr 33 33)) (.op (.incr 33 33))))))))

private theorem normSqOddBlock_correct {P_run : K → Prop} {k : Nat}
    {uBaseReg dstScalar : Nat}
    (_huBase : uBaseReg = 87 ∨ uBaseReg = 89)
    (hdst : dstScalar = 5 ∨ dstScalar = 9)
    (u : Fin k → K)
    (s : Memory K) (hs : s.AllData P_run) (hP0 : P_run 0)
    (hi13 : s.index 13 = k)
    (hu_ge : 21 ≤ s.index uBaseReg)
    (hu_data : ∀ (i : Nat) (hi : i < k), s.data (s.index uBaseReg + 2 * i) = u ⟨i, hi⟩)
    (hsq : ∀ i : Fin k, P_run (u i * u i))
    (hpart : ∀ (j : Nat) (hj : j ≤ k),
      P_run (∑ t : Fin j,
        u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩)) :
    ∃ t steps, steps ≤ 10 * k + 6 ∧
      Block.Eval (Memory.AllData P_run) (normSqOddBlock uBaseReg dstScalar) s steps t ∧
      t.data dstScalar = u ⬝ᵥ u ∧
      (∀ idx, idx ≠ 1 → idx ≠ dstScalar → t.data idx = s.data idx) ∧
      (∀ reg, reg ≠ 31 → reg ≠ 33 → t.index reg = s.index reg) := by
  have hdst_ne1 : dstScalar ≠ 1 := by rcases hdst with rfl | rfl <;> decide
  let uBase := s.index uBaseReg
  obtain ⟨s1, e1, hd1, hi1⟩ := step_const_lor dstScalar 0 s hs (by simpa using hP0)
  rw [Rat.cast_zero] at hd1
  obtain ⟨s2, e2, hd2, hi33_2, ho2⟩ := step_addrCopy_lor 33 uBaseReg s1 e1.safe_end
  rw [hi1] at hi33_2
  let partSum (j : Nat) (hj : j ≤ k) : K :=
    ∑ t : Fin j,
      u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩
  let I : Nat → Memory K → Prop := fun j ms =>
    ∃ hj : j ≤ k,
      ms.AllData P_run ∧
        ms.index 31 = j ∧
        ms.index 33 = uBase + 2 * j ∧
        ms.index 13 = k ∧
        ms.data dstScalar = partSum j hj ∧
        (∀ idx, idx ≠ 1 → idx ≠ dstScalar → ms.data idx = s.data idx) ∧
        (∀ reg, reg ≠ 31 → reg ≠ 33 → ms.index reg = s.index reg)
  have hI0 : I 0 (s2.putIndex 31 0) := by
    refine ⟨Nat.zero_le k, e2.safe_end, by simp,
      by simpa [Memory.putIndex] using hi33_2,
      by simpa [Memory.putIndex] using ((ho2 13 (by decide)).trans (by rw [hi1, hi13])),
      ?_,
      fun idx _ hne => by simp [Memory.putIndex, hd2, hd1, Function.update_of_ne hne],
      fun reg h31 h33 => by
        simp only [Memory.putIndex, ne_eq, h31, not_false_eq_true, Function.update_of_ne]
        exact (ho2 reg h33).trans (by rw [hi1])⟩
    simp [Memory.putIndex, hd2, hd1, partSum]
  obtain ⟨t, kl, hkl, el, htI⟩ :=
    Block.Eval.forRange_invariant 31 13 k 5 I s2 e2.safe_end hI0
      (fun _ ms ⟨_, hall, h31, _, hk13, _⟩ => ⟨hall, h31, hk13⟩)
      (fun j hj ms ⟨_, hall, h31, h33, hk13, hacc, hrestD, hrestI⟩ => by
        have haddr_ne1 : uBase + 2 * j ≠ 1 := by omega
        have haddr_ned : uBase + 2 * j ≠ dstScalar := by
          rcases hdst with rfl | rfl <;> omega
        have huj : ms.data (uBase + 2 * j) = u ⟨j, hj⟩ :=
          (hrestD _ haddr_ne1 haddr_ned).trans (hu_data j hj)
        obtain ⟨m1, el1, hd_m1, hi_m1⟩ := step_load_lor 1 33 ms hall
        rw [h33, huj] at hd_m1
        have hm1_1 : m1.data 1 = u ⟨j, hj⟩ := by rw [hd_m1, Function.update_self]
        obtain ⟨m2, el2, hd_m2, hi_m2⟩ :=
          step_mul_lor 1 1 1 m1 el1.safe_end (by rw [hm1_1]; exact hsq ⟨j, hj⟩)
        rw [hm1_1] at hd_m2
        have hm2_1 : m2.data 1 = u ⟨j, hj⟩ * u ⟨j, hj⟩ := by rw [hd_m2, Function.update_self]
        have hm2_dst : m2.data dstScalar = partSum j (Nat.le_of_lt hj) := by
          rw [hd_m2, Function.update_of_ne hdst_ne1, hd_m1, Function.update_of_ne hdst_ne1, hacc]
        have hsum_succ :
            partSum j (Nat.le_of_lt hj) + u ⟨j, hj⟩ * u ⟨j, hj⟩ =
              partSum (j + 1) (Nat.succ_le_of_lt hj) := by
          dsimp [partSum]
          rw [Fin.sum_univ_castSucc]
          rfl
        obtain ⟨m3, el3, hd_m3, hi_m3⟩ :=
          step_add_lor dstScalar dstScalar 1 m2 el2.safe_end
            (by rw [hm2_dst, hm2_1, hsum_succ]; exact hpart (j + 1) (Nat.succ_le_of_lt hj))
        rw [hm2_dst, hm2_1, hsum_succ] at hd_m3
        obtain ⟨m4, el4, hd_m4, hi_m4, ho_m4⟩ := step_incr_lor 33 33 m3 el3.safe_end
        obtain ⟨m5, el5, hd_m5, hi_m5, ho_m5⟩ := step_incr_lor 33 33 m4 el4.safe_end
        have hm3_idx : m3.index = ms.index := hi_m3.trans (hi_m2.trans hi_m1)
        have hm5_31 : m5.index 31 = j :=
          (ho_m5 31 (by decide)).trans ((ho_m4 31 (by decide)).trans (by rw [hm3_idx, h31]))
        refine ⟨m5, 1 + (1 + (1 + (1 + 1))), le_rfl,
          el1.seq (el2.seq (el3.seq (el4.seq el5))), ?_⟩
        rw [hm5_31]
        refine ⟨Nat.succ_le_of_lt hj, el5.safe_end, by simp, ?_, ?_, ?_, ?_, ?_⟩
        · simp only [Memory.putIndex, show (33 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne, hi_m5, hi_m4, hm3_idx, h33]
          omega
        · simp only [Memory.putIndex, show (13 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne]
          rw [ho_m5 13 (by decide), ho_m4 13 (by decide), hm3_idx, hk13]
        · simp only [Memory.putIndex, hd_m5, hd_m4, hd_m3, Function.update_self]
        · intro idx h1 hne
          simp only [Memory.putIndex]
          rw [hd_m5, hd_m4, hd_m3, Function.update_of_ne hne,
            hd_m2, Function.update_of_ne h1, hd_m1, Function.update_of_ne h1]
          exact hrestD idx h1 hne
        · intro reg h31' h33'
          simp only [Memory.putIndex, ne_eq, h31', not_false_eq_true, Function.update_of_ne]
          rw [ho_m5 reg h33', ho_m4 reg h33', hm3_idx]
          exact hrestI reg h31' h33')
  rcases htI with ⟨_, _, _, _, _, hacc_t, hrestD_t, hrestI_t⟩
  have hfull : partSum k le_rfl = u ⬝ᵥ u := rfl
  rw [hfull] at hacc_t
  exact ⟨t, 1 + (1 + kl), by omega, e1.seq (e2.seq el), hacc_t, hrestD_t, hrestI_t⟩

/-- Export `(y j / data[sScalarReg])` (`j < d`) from `index[yBaseReg] + 2 * j` directly to
`data[0 .. d - 1]` via `outOdd` (`index[73]`) and mark `index[81] := 0`. -/
def exportScaledOddAndMark0 (yBaseReg sScalarReg : Nat) : Block :=
  .seq (.op (.addrCopy 33 yBaseReg))
    (.seq (.op (.addrCopy 35 73))
      (.seq
        (Block.forRange 31 15
          (.seq (.op (.load 1 33))
            (.seq (.op (.div 1 1 sScalarReg))
              (.seq (.op (.store 35 1))
                (.seq (.op (.incr 33 33))
                  (.seq (.op (.incr 33 33))
                    (.seq (.op (.incr 35 35)) (.op (.incr 35 35)))))))))
        (.seq (Frame.exportOddToDirect 73 15)
          (.op (.addrConst 81 0)))))

private theorem exportScaledOddAndMark0_correct {P_run : K → Prop} {d : Nat}
    {yBaseReg : Nat} (_hyBase : yBaseReg = 69 ∨ yBaseReg = 71)
    (y : Fin d → K) (s_val : K)
    (s : Memory K) (hs : s.AllData P_run)
    (hi15 : s.index 15 = d)
    (hy_ge : 21 ≤ s.index yBaseReg)
    (_hout_odd : s.index 73 % 2 = 1)
    (hy_out_disj : s.index yBaseReg + 2 * d < s.index 73)
    (hout_gap : d + 4 ≤ s.index 73)
    (hy_data : ∀ (j : Nat) (hj : j < d), s.data (s.index yBaseReg + 2 * j) = y ⟨j, hj⟩)
    (hs13 : s.data 13 = s_val) (hsnz : s_val ≠ 0)
    (hdivP : ∀ j : Fin d, P_run (y j / s_val)) :
    ∃ t steps, steps ≤ 25 * d + 25 ∧
      Block.Eval (Memory.AllData P_run) (exportScaledOddAndMark0 yBaseReg 13) s steps t ∧
      t.index 81 = 0 ∧
      (fun j : Fin d => t.data j.val) = fun j => y j / s_val := by
  let yBase := s.index yBaseReg
  let outBase := s.index 73
  have hy21 : 21 ≤ yBase := hy_ge
  have hydisj : yBase + 2 * d < outBase := hy_out_disj
  obtain ⟨s1, e1, hd1, hi33_1, ho1⟩ := step_addrCopy_lor 33 yBaseReg s hs
  obtain ⟨s2, e2, hd2, hi35_2, ho2⟩ := step_addrCopy_lor 35 73 s1 e1.safe_end
  rw [ho1 73 (by decide)] at hi35_2
  have hs2_data : s2.data = s.data := hd2.trans hd1
  let I : Nat → Memory K → Prop := fun j ms =>
    ms.AllData P_run ∧
      ms.index 31 = j ∧
      ms.index 33 = yBase + 2 * j ∧
      ms.index 35 = outBase + 2 * j ∧
      ms.index 15 = d ∧
      ms.index 73 = outBase ∧
      (∀ (a : Nat) (ha : a < d), a < j → ms.data (outBase + 2 * a) = y ⟨a, ha⟩ / s_val) ∧
      (∀ idx, idx ≠ 1 → (∀ a < j, idx ≠ outBase + 2 * a) → ms.data idx = s.data idx)
  have hI0 : I 0 (s2.putIndex 31 0) :=
    ⟨e2.safe_end, by simp,
      by simpa [Memory.putIndex] using ((ho2 33 (by decide)).trans hi33_1),
      by simpa [Memory.putIndex] using hi35_2,
      by simpa [Memory.putIndex] using ((ho2 15 (by decide)).trans ((ho1 15 (by decide)).trans hi15)),
      by simpa [Memory.putIndex] using ((ho2 73 (by decide)).trans (ho1 73 (by decide))),
      fun _ _ ha => False.elim (Nat.not_lt_zero _ ha),
      fun idx _ _ => by simp [Memory.putIndex, hs2_data]⟩
  obtain ⟨mL, kl, hkl, el, hmL⟩ :=
    Block.Eval.forRange_invariant 31 15 d 7 I s2 e2.safe_end hI0
      (fun _ ms ⟨hall, h31, _, _, hd15, _⟩ => ⟨hall, h31, hd15⟩)
      (fun j hj ms ⟨hall, h31, h33, h35, hd15, hout73, hdone, hrest⟩ => by
        have hy_j : ms.data (yBase + 2 * j) = y ⟨j, hj⟩ :=
          (hrest _ (by omega) (fun a _ => by omega)).trans (hy_data j hj)
        have hs_13 : ms.data 13 = s_val :=
          (hrest 13 (by decide) (fun a _ => by omega)).trans hs13
        obtain ⟨m1, el1, hd_m1, hi_m1⟩ := step_load_lor 1 33 ms hall
        rw [h33, hy_j] at hd_m1
        have hm1_1 : m1.data 1 = y ⟨j, hj⟩ := by rw [hd_m1, Function.update_self]
        have hm1_13 : m1.data 13 = s_val := by
          rw [hd_m1, Function.update_of_ne (by decide), hs_13]
        obtain ⟨m2, el2, hd_m2, hi_m2⟩ :=
          step_div_lor 1 1 13 m1 (by rw [hm1_13]; exact hsnz) el1.safe_end
            (by rw [hm1_1, hm1_13]; exact hdivP ⟨j, hj⟩)
        rw [hm1_1, hm1_13] at hd_m2
        have hm2_1 : m2.data 1 = y ⟨j, hj⟩ / s_val := by rw [hd_m2, Function.update_self]
        have hm2_35 : m2.index 35 = outBase + 2 * j := by rw [hi_m2, hi_m1, h35]
        obtain ⟨m3, el3, hd_m3, hi_m3⟩ := step_store_lor 35 1 m2 el2.safe_end
        rw [hm2_35, hm2_1] at hd_m3
        obtain ⟨m4, el4, hd_m4, hi_m4, ho_m4⟩ := step_incr_lor 33 33 m3 el3.safe_end
        obtain ⟨m5, el5, hd_m5, hi_m5, ho_m5⟩ := step_incr_lor 33 33 m4 el4.safe_end
        obtain ⟨m6, el6, hd_m6, hi_m6, ho_m6⟩ := step_incr_lor 35 35 m5 el5.safe_end
        obtain ⟨m7, el7, hd_m7, hi_m7, ho_m7⟩ := step_incr_lor 35 35 m6 el6.safe_end
        have hm3_idx : m3.index = ms.index := hi_m3.trans (hi_m2.trans hi_m1)
        have hm7_data : m7.data = m3.data := hd_m7.trans (hd_m6.trans (hd_m5.trans hd_m4))
        have hm7_keep (r : Nat) (h33' : r ≠ 33) (h35' : r ≠ 35) : m7.index r = ms.index r := by
          rw [ho_m7 r h35', ho_m6 r h35', ho_m5 r h33', ho_m4 r h33', hm3_idx]
        have hm7_31 : m7.index 31 = j := (hm7_keep 31 (by decide) (by decide)).trans h31
        refine ⟨m7, 1 + (1 + (1 + (1 + (1 + (1 + 1))))), le_rfl,
          el1.seq (el2.seq (el3.seq (el4.seq (el5.seq (el6.seq el7))))), ?_⟩
        rw [hm7_31]
        refine ⟨el7.safe_end, by simp,
          by simp only [Memory.putIndex, show (33 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne, ho_m7 33 (by decide), ho_m6 33 (by decide),
            hi_m5, hi_m4, hm3_idx, h33]; omega,
          by simp only [Memory.putIndex, show (35 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne, hi_m7, hi_m6, ho_m5 35 (by decide), ho_m4 35 (by decide),
            hm3_idx, h35]; omega,
          by simpa [Memory.putIndex] using ((hm7_keep 15 (by decide) (by decide)).trans hd15),
          by simpa [Memory.putIndex] using ((hm7_keep 73 (by decide) (by decide)).trans hout73),
          fun a had ha => by
            simp only [Memory.putIndex]
            rw [hm7_data, hd_m3]
            rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
            · rw [Function.update_of_ne (by omega), hd_m2, Function.update_of_ne (by omega),
                hd_m1, Function.update_of_ne (by omega)]
              exact hdone a had hlt
            · rw [Function.update_self],
          fun idx h1 hne => by
            simp only [Memory.putIndex]
            rw [hm7_data, hd_m3, Function.update_of_ne (hne j (Nat.lt_succ_self j)),
              hd_m2, Function.update_of_ne h1, hd_m1, Function.update_of_ne h1]
            exact hrest idx h1 (fun a ha => hne a (Nat.lt_succ_of_lt ha))⟩)
  rcases hmL with ⟨hall_L, _, _, _, hd15_L, hout73_L, hdone_L, _⟩
  obtain ⟨mExp, kExp, hkExp, eExp, hexp⟩ :=
    Frame.exportOddToDirect_correct (srcOddReg := 73) (countReg := 15)
      (by decide) (by decide) mL (by rw [hd15_L, hout73_L]; exact hout_gap) hall_L
  rw [hd15_L] at hkExp
  rw [hd15_L, hout73_L] at hexp
  obtain ⟨t, eEnd, hdEnd, hi81, _⟩ := step_addrConst_lor 81 0 mExp eExp.safe_end
  refine ⟨t, 1 + (1 + (kl + (kExp + 1))), by omega,
    e1.seq (e2.seq (el.seq (eExp.seq eEnd))), hi81, ?_⟩
  funext j
  rw [hdEnd, hexp j.val j.isLt, hdone_L j.val j.isLt j.isLt]

/-- Compute interpolation weights `θ = (1 - vStar) / (v₁ - vStar)` (`15`), `α = 1 - θ` (`17`),
and `sθ = α * sStar + θ * s₁` (`19`) from `data[5] = vStar`, `data[7] = 1`, `data[9] = v₁`,
`sStar` at `index[93]`, and `s₁` at `index[91]`. -/
def computeInterpScalarsBlock : Block :=
  .seq (.op (.sub 11 7 5))
    (.seq (.op (.sub 13 9 5))
      (.seq (.op (.div 15 11 13))
        (.seq (.op (.sub 17 7 15))
          (.seq (.op (.load 1 93))
            (.seq (.op (.mul 1 17 1))
              (.seq (.op (.load 11 91))
                (.seq (.op (.mul 11 15 11))
                  (.op (.add 19 1 11)))))))))

/-- Closure bundle for the scalar arithmetic performed by `exportInterpOddAndMark0`. -/
structure InterpScalarClosed (P_run : K → Prop) {d : Nat}
    (yStar y₁ : Fin d → K) (sStar s₁ vStar v₁ : K) : Prop where
  sub1vS : P_run (1 - vStar)
  subv1vS : P_run (v₁ - vStar)
  theta : P_run ((1 - vStar) / (v₁ - vStar))
  alpha : P_run (1 - (1 - vStar) / (v₁ - vStar))
  mulAlphaS : P_run ((1 - (1 - vStar) / (v₁ - vStar)) * sStar)
  mulThetaS : P_run (((1 - vStar) / (v₁ - vStar)) * s₁)
  sTheta : P_run ((1 - (1 - vStar) / (v₁ - vStar)) * sStar + ((1 - vStar) / (v₁ - vStar)) * s₁)
  mulAlphaY : ∀ j : Fin d, P_run ((1 - (1 - vStar) / (v₁ - vStar)) * yStar j)
  mulThetaY : ∀ j : Fin d, P_run (((1 - vStar) / (v₁ - vStar)) * y₁ j)
  addY : ∀ j : Fin d,
    P_run ((1 - (1 - vStar) / (v₁ - vStar)) * yStar j + ((1 - vStar) / (v₁ - vStar)) * y₁ j)
  divY : ∀ j : Fin d,
    P_run (((1 - (1 - vStar) / (v₁ - vStar)) * yStar j + ((1 - vStar) / (v₁ - vStar)) * y₁ j) /
      ((1 - (1 - vStar) / (v₁ - vStar)) * sStar + ((1 - vStar) / (v₁ - vStar)) * s₁))

private theorem computeInterpScalarsBlock_correct {P_run : K → Prop} {d : Nat}
    (yStar y₁ : Fin d → K) (sStar s₁ vStar v₁ : K)
    (hden_nz : v₁ - vStar ≠ 0)
    (hcl : InterpScalarClosed P_run yStar y₁ sStar s₁ vStar v₁)
    (s : Memory K) (hs : s.AllData P_run)
    (hd5 : s.data 5 = vStar) (hd7 : s.data 7 = 1) (hd9 : s.data 9 = v₁)
    (h91_ge : 21 ≤ s.index 91) (h93_ge : 21 ≤ s.index 93)
    (hs1 : s.data (s.index 91) = s₁) (hsStar : s.data (s.index 93) = sStar) :
    let θ := (1 - vStar) / (v₁ - vStar)
    let α := 1 - θ
    let sθ := α * sStar + θ * s₁
    ∃ t, Block.Eval (Memory.AllData P_run) computeInterpScalarsBlock s 9 t ∧
      t.index = s.index ∧
      t.data 15 = θ ∧ t.data 17 = α ∧ t.data 19 = sθ ∧
      (∀ idx, 21 ≤ idx → t.data idx = s.data idx) := by
  intro θ α sθ
  obtain ⟨s1, e1, hd_1, hi_1⟩ :=
    step_sub_lor 11 7 5 s hs (by rw [hd7, hd5]; exact hcl.sub1vS)
  have hs1_9 : s1.data 9 = v₁ := by rw [hd_1, Function.update_of_ne (by decide), hd9]
  have hs1_5 : s1.data 5 = vStar := by rw [hd_1, Function.update_of_ne (by decide), hd5]
  obtain ⟨s2, e2, hd_2, hi_2⟩ :=
    step_sub_lor 13 9 5 s1 e1.safe_end (by rw [hs1_9, hs1_5]; exact hcl.subv1vS)
  have hs2_11 : s2.data 11 = 1 - vStar := by
    rw [hd_2, Function.update_of_ne (by decide), hd_1, Function.update_self, hd7, hd5]
  have hs2_13 : s2.data 13 = v₁ - vStar := by
    rw [hd_2, Function.update_self, hs1_9, hs1_5]
  obtain ⟨s3, e3, hd_3, hi_3⟩ :=
    step_div_lor 15 11 13 s2 (by rw [hs2_13]; exact hden_nz) e2.safe_end
      (by rw [hs2_11, hs2_13]; exact hcl.theta)
  have hs3_7 : s3.data 7 = 1 := by
    rw [hd_3, Function.update_of_ne (by decide), hd_2, Function.update_of_ne (by decide),
      hd_1, Function.update_of_ne (by decide), hd7]
  have hs3_15 : s3.data 15 = θ := by rw [hd_3, Function.update_self, hs2_11, hs2_13]
  obtain ⟨s4, e4, hd_4, hi_4⟩ :=
    step_sub_lor 17 7 15 s3 e3.safe_end (by rw [hs3_7, hs3_15]; exact hcl.alpha)
  have hs4_17 : s4.data 17 = α := by rw [hd_4, Function.update_self, hs3_7, hs3_15]
  have hs4_idx : s4.index = s.index := hi_4.trans (hi_3.trans (hi_2.trans hi_1))
  have hs4_high (idx : Nat) (hge : 21 ≤ idx) : s4.data idx = s.data idx := by
    rw [hd_4, Function.update_of_ne (by omega), hd_3, Function.update_of_ne (by omega),
      hd_2, Function.update_of_ne (by omega), hd_1, Function.update_of_ne (by omega)]
  obtain ⟨s5, e5, hd_5, hi_5⟩ := step_load_lor 1 93 s4 e4.safe_end
  have hs5_1 : s5.data 1 = sStar := by
    rw [hd_5, Function.update_self, hs4_idx, hs4_high _ h93_ge, hsStar]
  have hs5_17 : s5.data 17 = α := by rw [hd_5, Function.update_of_ne (by decide), hs4_17]
  obtain ⟨s6, e6, hd_6, hi_6⟩ :=
    step_mul_lor 1 17 1 s5 e5.safe_end (by rw [hs5_17, hs5_1]; exact hcl.mulAlphaS)
  have hs6_1 : s6.data 1 = α * sStar := by rw [hd_6, Function.update_self, hs5_17, hs5_1]
  have hs6_idx : s6.index = s.index := hi_6.trans (hi_5.trans hs4_idx)
  have hs6_91 : s6.data (s6.index 91) = s₁ := by
    rw [hs6_idx, hd_6, Function.update_of_ne (by omega), hd_5, Function.update_of_ne (by omega),
      hs4_high _ h91_ge, hs1]
  obtain ⟨s7, e7, hd_7, hi_7⟩ := step_load_lor 11 91 s6 e6.safe_end
  have hs7_11 : s7.data 11 = s₁ := by rw [hd_7, Function.update_self, hs6_91]
  have hs7_15 : s7.data 15 = θ := by
    rw [hd_7, Function.update_of_ne (by decide), hd_6, Function.update_of_ne (by decide),
      hd_5, Function.update_of_ne (by decide), hd_4, Function.update_of_ne (by decide), hs3_15]
  obtain ⟨s8, e8, hd_8, hi_8⟩ :=
    step_mul_lor 11 15 11 s7 e7.safe_end (by rw [hs7_15, hs7_11]; exact hcl.mulThetaS)
  have hs8_11 : s8.data 11 = θ * s₁ := by rw [hd_8, Function.update_self, hs7_15, hs7_11]
  have hs8_1 : s8.data 1 = α * sStar := by
    rw [hd_8, Function.update_of_ne (by decide), hd_7, Function.update_of_ne (by decide), hs6_1]
  obtain ⟨s9, e9, hd_9, hi_9⟩ :=
    step_add_lor 19 1 11 s8 e8.safe_end (by rw [hs8_1, hs8_11]; exact hcl.sTheta)
  refine ⟨s9, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9))))))),
    hi_9.trans (hi_8.trans (hi_7.trans hs6_idx)),
    by rw [hd_9, Function.update_of_ne (by decide), hd_8, Function.update_of_ne (by decide), hs7_15],
    by rw [hd_9, Function.update_of_ne (by decide), hd_8, Function.update_of_ne (by decide),
      hd_7, Function.update_of_ne (by decide), hd_6, Function.update_of_ne (by decide), hs5_17],
    by rw [hd_9, Function.update_self, hs8_1, hs8_11],
    fun idx hge => by
      rw [hd_9, Function.update_of_ne (by omega), hd_8, Function.update_of_ne (by omega),
        hd_7, Function.update_of_ne (by omega), hd_6, Function.update_of_ne (by omega),
        hd_5, Function.update_of_ne (by omega), hs4_high idx hge]⟩

/-- Interpolate `(α * yStar j + θ * y₁ j) / sθ` (`j < d`) into `data[0 .. d - 1]` and mark
`index[81] := 0`. -/
def exportInterpOddAndMark0 : Block :=
  .seq computeInterpScalarsBlock
    (.seq (.op (.addrCopy 33 71))
      (.seq (.op (.addrCopy 35 69))
        (.seq (.op (.addrCopy 37 73))
          (.seq
            (Block.forRange 31 15
              (.seq (.op (.load 1 33))
                (.seq (.op (.mul 1 17 1))
                  (.seq (.op (.load 11 35))
                    (.seq (.op (.mul 11 15 11))
                      (.seq (.op (.add 1 1 11))
                        (.seq (.op (.div 1 1 19))
                          (.seq (.op (.store 37 1)) bump3PtrsBy2))))))))
            (.seq (Frame.exportOddToDirect 73 15)
              (.op (.addrConst 81 0)))))))

private theorem exportInterpOddAndMark0_correct {P_run : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {P_base : K → Prop}
    {wStar w₁ : Fin ((d + 1) + k) → K} {vStar v₁ : K}
    (hden_nz : v₁ - vStar ≠ 0)
    (hsθ_nz : (1 - (1 - vStar) / (v₁ - vStar)) * augS wStar +
      ((1 - vStar) / (v₁ - vStar)) * augS w₁ ≠ 0)
    (hcl : InterpScalarClosed P_run (augY wStar) (augY w₁) (augS wStar) (augS w₁) vStar v₁)
    (s : Memory K) (hs_run : s.AllData P_run)
    (hfr : LorFrameState A b F f₀ h h₀ P_base s)
    (hsaved1 : SavedAugVec 69 w₁ s) (hsavedS : SavedAugVec 71 wStar s)
    (hd5 : s.data 5 = vStar) (hd7 : s.data 7 = 1) (hd9 : s.data 9 = v₁) :
    let θ := (1 - vStar) / (v₁ - vStar)
    let α := 1 - θ
    let sθ := α * augS wStar + θ * augS w₁
    ∃ t steps, steps ≤ 30 * d + 40 ∧
      Block.Eval (Memory.AllData P_run) exportInterpOddAndMark0 s steps t ∧
      t.index 81 = 0 ∧
      (fun j : Fin d => t.data j.val) = fun j => (α * augY wStar j + θ * augY w₁ j) / sθ := by
  intro θ α sθ
  have hs1_at : s.data (s.index 91) = augS w₁ := by
    rw [hfr.idxS1Odd]
    have haddr : ((2 * (m * d + m + k * d + k + d + 1) + 31) +
        2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * d = s.index 69 + 2 * d := by
      rw [hfr.idxW1Odd]
    rw [haddr, hsaved1 d (by omega)]; rfl
  have hsStar_at : s.data (s.index 93) = augS wStar := by
    rw [hfr.idxSStarOdd]
    have haddr : (((2 * (m * d + m + k * d + k + d + 1) + 31) +
        2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) + 2 * d =
        s.index 71 + 2 * d := by
      rw [hfr.idxWStarOdd]
    rw [haddr, hsavedS d (by omega)]; rfl
  obtain ⟨sc, ec, hic, hd15_c, hd17_c, hd19_c, hhigh_c⟩ :=
    computeInterpScalarsBlock_correct (augY wStar) (augY w₁) (augS wStar) (augS w₁) vStar v₁
      hden_nz hcl s hs_run hd5 hd7 hd9
      (by rw [hfr.idxS1Odd]; omega) (by rw [hfr.idxSStarOdd]; omega) hs1_at hsStar_at
  let ySBase := s.index 71
  let y1Base := s.index 69
  let outBase := s.index 73
  have hyS_val := hfr.idxWStarOdd
  have hy1_val := hfr.idxW1Odd
  have hout_val := hfr.idxOutOdd
  obtain ⟨p1, ep1, hdp1, hi33_p1, hop1⟩ := step_addrCopy_lor 33 71 sc ec.safe_end
  rw [hic] at hi33_p1
  obtain ⟨p2, ep2, hdp2, hi35_p2, hop2⟩ := step_addrCopy_lor 35 69 p1 ep1.safe_end
  rw [hop1 69 (by decide), hic] at hi35_p2
  obtain ⟨p3, ep3, hdp3, hi37_p3, hop3⟩ := step_addrCopy_lor 37 73 p2 ep2.safe_end
  rw [hop2 73 (by decide), hop1 73 (by decide), hic] at hi37_p3
  have hp3_data : p3.data = sc.data := hdp3.trans (hdp2.trans hdp1)
  let I : Nat → Memory K → Prop := fun j ms =>
    ms.AllData P_run ∧
      ms.index 31 = j ∧
      ms.index 33 = ySBase + 2 * j ∧
      ms.index 35 = y1Base + 2 * j ∧
      ms.index 37 = outBase + 2 * j ∧
      ms.index 15 = d ∧
      ms.index 73 = outBase ∧
      ms.data 15 = θ ∧ ms.data 17 = α ∧ ms.data 19 = sθ ∧
      (∀ (a : Nat) (ha : a < d), a < j → ms.data (outBase + 2 * a) =
        (α * augY wStar ⟨a, ha⟩ + θ * augY w₁ ⟨a, ha⟩) / sθ) ∧
      (∀ idx, 21 ≤ idx → (∀ a < j, idx ≠ outBase + 2 * a) → ms.data idx = s.data idx)
  have hI0 : I 0 (p3.putIndex 31 0) :=
    ⟨ep3.safe_end, by simp,
      by simpa [Memory.putIndex] using ((hop3 33 (by decide)).trans ((hop2 33 (by decide)).trans hi33_p1)),
      by simpa [Memory.putIndex] using ((hop3 35 (by decide)).trans hi35_p2),
      by simpa [Memory.putIndex] using hi37_p3,
      by simpa [Memory.putIndex] using
        ((hop3 15 (by decide)).trans ((hop2 15 (by decide)).trans ((hop1 15 (by decide)).trans
          (by rw [hic, hfr.idxD])))),
      by simpa [Memory.putIndex] using
        ((hop3 73 (by decide)).trans ((hop2 73 (by decide)).trans ((hop1 73 (by decide)).trans
          (by rw [hic])))),
      by simpa [Memory.putIndex, hp3_data] using hd15_c,
      by simpa [Memory.putIndex, hp3_data] using hd17_c,
      by simpa [Memory.putIndex, hp3_data] using hd19_c,
      fun _ _ ha => False.elim (Nat.not_lt_zero _ ha),
      fun idx hge _ => by simp [Memory.putIndex, hp3_data, hhigh_c idx hge]⟩
  obtain ⟨mL, kl, hkl, el, hmL⟩ :=
    Block.Eval.forRange_invariant 31 15 d 13 I p3 ep3.safe_end hI0
      (fun _ ms ⟨hall, h31, _, _, _, hd15, _⟩ => ⟨hall, h31, hd15⟩)
      (fun j hj ms ⟨hall, h31, h33, h35, h37, hd15, hout73, hθ, hα, hsθ_d, hdone, hhigh⟩ => by
        have hyS_j : ms.data (ySBase + 2 * j) = augY wStar ⟨j, hj⟩ := by
          rw [hhigh _ (by dsimp [ySBase]; rw [hyS_val]; omega)
            (fun a _ => by dsimp [ySBase, outBase]; rw [hyS_val, hout_val]; omega)]
          exact hsavedS j (by omega)
        have hy1_j : ms.data (y1Base + 2 * j) = augY w₁ ⟨j, hj⟩ := by
          rw [hhigh _ (by dsimp [y1Base]; rw [hy1_val]; omega)
            (fun a _ => by dsimp [y1Base, outBase]; rw [hy1_val, hout_val]; omega)]
          exact hsaved1 j (by omega)
        obtain ⟨m1, el1, hd_m1, hi_m1⟩ := step_load_lor 1 33 ms hall
        rw [h33, hyS_j] at hd_m1
        have hm1_1 : m1.data 1 = augY wStar ⟨j, hj⟩ := by rw [hd_m1, Function.update_self]
        have hm1_17 : m1.data 17 = α := by rw [hd_m1, Function.update_of_ne (by decide), hα]
        obtain ⟨m2, el2, hd_m2, hi_m2⟩ :=
          step_mul_lor 1 17 1 m1 el1.safe_end (by rw [hm1_17, hm1_1]; exact hcl.mulAlphaY ⟨j, hj⟩)
        have hm2_1 : m2.data 1 = α * augY wStar ⟨j, hj⟩ := by
          rw [hd_m2, Function.update_self, hm1_17, hm1_1]
        have hm2_35 : m2.index 35 = y1Base + 2 * j := by rw [hi_m2, hi_m1, h35]
        have hm2_y1 : m2.data (y1Base + 2 * j) = augY w₁ ⟨j, hj⟩ := by
          rw [hd_m2, Function.update_of_ne (by dsimp [y1Base]; rw [hy1_val]; omega),
            hd_m1, Function.update_of_ne (by dsimp [y1Base]; rw [hy1_val]; omega), hy1_j]
        obtain ⟨m3, el3, hd_m3, hi_m3⟩ := step_load_lor 11 35 m2 el2.safe_end
        rw [hm2_35, hm2_y1] at hd_m3
        have hm3_11 : m3.data 11 = augY w₁ ⟨j, hj⟩ := by rw [hd_m3, Function.update_self]
        have hm3_15 : m3.data 15 = θ := by
          rw [hd_m3, Function.update_of_ne (by decide), hd_m2, Function.update_of_ne (by decide),
            hd_m1, Function.update_of_ne (by decide), hθ]
        obtain ⟨m4, el4, hd_m4, hi_m4⟩ :=
          step_mul_lor 11 15 11 m3 el3.safe_end (by rw [hm3_15, hm3_11]; exact hcl.mulThetaY ⟨j, hj⟩)
        have hm4_11 : m4.data 11 = θ * augY w₁ ⟨j, hj⟩ := by
          rw [hd_m4, Function.update_self, hm3_15, hm3_11]
        have hm4_1 : m4.data 1 = α * augY wStar ⟨j, hj⟩ := by
          rw [hd_m4, Function.update_of_ne (by decide), hd_m3, Function.update_of_ne (by decide), hm2_1]
        obtain ⟨m5, el5, hd_m5, hi_m5⟩ :=
          step_add_lor 1 1 11 m4 el4.safe_end (by rw [hm4_1, hm4_11]; exact hcl.addY ⟨j, hj⟩)
        have hm5_1 : m5.data 1 = α * augY wStar ⟨j, hj⟩ + θ * augY w₁ ⟨j, hj⟩ := by
          rw [hd_m5, Function.update_self, hm4_1, hm4_11]
        have hm5_19 : m5.data 19 = sθ := by
          rw [hd_m5, Function.update_of_ne (by decide), hd_m4, Function.update_of_ne (by decide),
            hd_m3, Function.update_of_ne (by decide), hd_m2, Function.update_of_ne (by decide),
            hd_m1, Function.update_of_ne (by decide), hsθ_d]
        obtain ⟨m6, el6, hd_m6, hi_m6⟩ :=
          step_div_lor 1 1 19 m5 (by rw [hm5_19]; exact hsθ_nz) el5.safe_end
            (by rw [hm5_1, hm5_19]; exact hcl.divY ⟨j, hj⟩)
        have hm6_1 : m6.data 1 = (α * augY wStar ⟨j, hj⟩ + θ * augY w₁ ⟨j, hj⟩) / sθ := by
          rw [hd_m6, Function.update_self, hm5_1, hm5_19]
        have hm6_idx : m6.index = ms.index :=
          hi_m6.trans (hi_m5.trans (hi_m4.trans (hi_m3.trans (hi_m2.trans hi_m1))))
        have hm6_37 : m6.index 37 = outBase + 2 * j := by rw [hm6_idx, h37]
        obtain ⟨m7, el7, hd_m7, hi_m7⟩ := step_store_lor 37 1 m6 el6.safe_end
        rw [hm6_37, hm6_1] at hd_m7
        obtain ⟨m8, el8, hd_m8, hi33_8, hi35_8, hi37_8, ho_m8⟩ :=
          bump3PtrsBy2_correct m7 el7.safe_end
        have hm7_idx : m7.index = ms.index := hi_m7.trans hm6_idx
        rw [hm7_idx] at hi33_8 hi35_8 hi37_8
        have hm8_31 : m8.index 31 = j :=
          (ho_m8 31 (by decide) (by decide) (by decide)).trans (by rw [hm7_idx, h31])
        have hkeep_low (r : Nat) (hr1 : r ≠ 1) (hr11 : r ≠ 11) (hrlt : r < 21) :
            m8.data r = ms.data r := by
          rw [hd_m8, hd_m7, Function.update_of_ne (by dsimp [outBase]; rw [hout_val]; omega),
            hd_m6, Function.update_of_ne hr1, hd_m5, Function.update_of_ne hr1,
            hd_m4, Function.update_of_ne hr11, hd_m3, Function.update_of_ne hr11,
            hd_m2, Function.update_of_ne hr1, hd_m1, Function.update_of_ne hr1]
        refine ⟨m8, 1 + (1 + (1 + (1 + (1 + (1 + (1 + 6)))))), le_rfl,
          el1.seq (el2.seq (el3.seq (el4.seq (el5.seq (el6.seq (el7.seq el8)))))), ?_⟩
        rw [hm8_31]
        refine ⟨el8.safe_end, by simp,
          by simp only [Memory.putIndex, show (33 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne, hi33_8, h33]; omega,
          by simp only [Memory.putIndex, show (35 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne, hi35_8, h35]; omega,
          by simp only [Memory.putIndex, show (37 : Nat) ≠ 31 by decide, ne_eq, not_false_eq_true,
            Function.update_of_ne, hi37_8, h37]; omega,
          by simpa [Memory.putIndex] using
            ((ho_m8 15 (by decide) (by decide) (by decide)).trans (by rw [hm7_idx, hd15])),
          by simpa [Memory.putIndex] using
            ((ho_m8 73 (by decide) (by decide) (by decide)).trans (by rw [hm7_idx, hout73])),
          by simpa [Memory.putIndex] using ((hkeep_low 15 (by decide) (by decide) (by decide)).trans hθ),
          by simpa [Memory.putIndex] using ((hkeep_low 17 (by decide) (by decide) (by decide)).trans hα),
          by simpa [Memory.putIndex] using ((hkeep_low 19 (by decide) (by decide) (by decide)).trans hsθ_d),
          fun a had ha => by
            simp only [Memory.putIndex]
            rw [hd_m8, hd_m7]
            rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
            · rw [Function.update_of_ne (by omega), hd_m6,
                Function.update_of_ne (by dsimp [outBase]; rw [hout_val]; omega),
                hd_m5, Function.update_of_ne (by dsimp [outBase]; rw [hout_val]; omega),
                hd_m4, Function.update_of_ne (by dsimp [outBase]; rw [hout_val]; omega),
                hd_m3, Function.update_of_ne (by dsimp [outBase]; rw [hout_val]; omega),
                hd_m2, Function.update_of_ne (by dsimp [outBase]; rw [hout_val]; omega),
                hd_m1, Function.update_of_ne (by dsimp [outBase]; rw [hout_val]; omega)]
              exact hdone a had hlt
            · rw [Function.update_self],
          fun idx hge hne => by
            simp only [Memory.putIndex]
            rw [hd_m8, hd_m7, Function.update_of_ne (hne j (Nat.lt_succ_self j)),
              hd_m6, Function.update_of_ne (by omega), hd_m5, Function.update_of_ne (by omega),
              hd_m4, Function.update_of_ne (by omega), hd_m3, Function.update_of_ne (by omega),
              hd_m2, Function.update_of_ne (by omega), hd_m1, Function.update_of_ne (by omega)]
            exact hhigh idx hge (fun a ha => hne a (Nat.lt_succ_of_lt ha))⟩)
  rcases hmL with ⟨hall_L, _, _, _, _, hd15_L, hout73_L, _, _, _, hdone_L, _⟩
  obtain ⟨mExp, kExp, hkExp, eExp, hexp⟩ :=
    Frame.exportOddToDirect_correct (srcOddReg := 73) (countReg := 15)
      (by decide) (by decide) mL (by rw [hd15_L, hout73_L]; dsimp [outBase]; rw [hout_val]; omega) hall_L
  rw [hd15_L] at hkExp
  rw [hd15_L, hout73_L] at hexp
  obtain ⟨t, eEnd, hdEnd, hi81, _⟩ := step_addrConst_lor 81 0 mExp eExp.safe_end
  refine ⟨t, 9 + (1 + (1 + (1 + (kl + (kExp + 1))))), by omega,
    ec.seq (ep1.seq (ep2.seq (ep3.seq (el.seq (eExp.seq eEnd))))), hi81, ?_⟩
  funext j
  rw [hdEnd, hexp j.val j.isLt, hdone_L j.val j.isLt j.isLt]

/-! ### Stage-Transition Blocks `postCall0..3` -/

private theorem lpOpt_no_pos_augS_of_tag0 {m' d k : Nat}
    {M : Matrix (Fin m') (Fin ((d + 1) + k)) K} {rhs : Fin m' → K}
    {y : Fin m' → K} (hy : LPCertificate M rhs y) :
    ∀ w, LPFeasible M rhs w → augS w ≤ 0 := fun w hw =>
  False.elim (lpCertificate_excludes_feasible M rhs hy ⟨w, hw⟩)

private theorem lpOpt_no_pos_augS_of_tag1 {m' d k : Nat}
    {M : Matrix (Fin m') (Fin ((d + 1) + k)) K} {rhs : Fin m' → K}
    {x : Fin ((d + 1) + k) → K} {y : Fin m' → K} {value : K}
    (hy0 : 0 ≤ y) (hMy : M.transpose *ᵥ y = lorAugObj d k)
    (hcx : lorAugObj d k ⬝ᵥ x = value) (hby : rhs ⬝ᵥ y = value)
    (hs_nonpos : ¬ 0 < augS x) :
    ∀ w, LPFeasible M rhs w → augS w ≤ 0 := by
  intro w hw
  have hle := lpOptimizationOutput_tag1_optimal (_x := x) hMy hy0 hby hw
  rw [← hcx, lorAugObj_dot, lorAugObj_dot] at hle
  linarith [not_lt.mp hs_nonpos]

/-- Post-Call-0 block: on `tag = 0` exports the feasible witness `x` from `even[0 .. d - 1]` and
sets `status = 0`; on `tag = 1` resets the even bank, assembles Call 1 (`lorAugOpt`), and sets
`status = 2`. -/
def postCall0 (pLP : Program) (cLP eLP : Nat) : Block :=
  .branch (.addrLT 79 83)
    (.seq (exportEvenVector 15 73) (.op (.addrConst 81 0)))
    (.seq (resetLorEvenBank pLP cLP eLP)
      (.seq assembleLorCall1 (.op (.addrConst 81 2))))

theorem postCall0_correct {P : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (pLP : Program) (cLP eLP : Nat) (hP : LorTapeClosed P)
    (s_end : State K)
    (hout : LPFeasibilityOutput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) s_end)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P s)
    (heven_data : ∀ i, s.data (2 * i) = s_end.data i)
    (hfar_zero : ∀ i, lorClearCoef pLP cLP eLP * ((m + k) + (d + 1)) ^ lorClearExp eLP ≤ i →
      s.data (2 * i) = 0 ∧ s.index (2 * i) = 0)
    (htag : ∃ tag, s_end.output = some tag ∧ s.index 79 = tag) :
    ∃ t steps,
      steps ≤ polyBound (lorResetBoundCoef pLP cLP eLP + 25100)
        (max (lorClearExp eLP + 1) 4) (m + k + d) ∧
      Block.Eval (Memory.AllData P) (postCall0 pLP cLP eLP) s steps t ∧
      ((t.index 81 = 0 ∧ SingleLorentzFeasible A b F f₀ h h₀ (fun j : Fin d => t.data j.val)) ∨
        (t.index 81 = 2 ∧
          LorFrameState A b F f₀ h h₀ P t ∧
          Call.pack
            (start [(m + 3) + (k + k), (d + 1) + k]
              (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k))).memory
            (Call.oddFrame t) = t ∧
          ¬ ∃ x, LPFeasible (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) x)) := by
  let S := (m + k + d) + 1
  let E := max (lorClearExp eLP + 1) 4
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE1 : 1 ≤ S ^ E := Nat.one_le_pow E S hS1
  rcases htag with ⟨tag, htag_out, h79⟩
  rcases hout with ⟨hout0, hfeas0⟩ | ⟨hout1, hcert0⟩
  · have htag0 : tag = 0 := Option.some.inj (htag_out.symm.trans hout0)
    subst htag0
    have hcond : (Cond.addrLT 79 83).test s = true := by
      simp [Cond.test, h79, hframe.idxOne]
    obtain ⟨mExp, kExp, hkExp, eExp, hexp⟩ :=
      exportEvenVector_correct (countReg := 15) (outOddReg := 73)
        (by decide) (by decide) s
        (by rw [hframe.idxOutOdd]; omega)
        (by rw [hframe.idxD, hframe.idxOutOdd]; omega) hframe.allData
    rw [hframe.idxD] at hkExp hexp
    obtain ⟨t, eEnd, hdEnd, hi81, _⟩ := step_addrConst_lor 81 0 mExp eExp.safe_end
    have hsteps : 1 + (kExp + 1) + 1 ≤
        polyBound (lorResetBoundCoef pLP cLP eLP + 25100) E (m + k + d) := by
      have hd_S : d ≤ S := by dsimp [S]; omega
      have h1 : 1 + (kExp + 1) + 1 ≤ 40 * S := by omega
      have h2 : 40 * S ≤ 40 * S ^ E := by
        have hp : S ^ 1 ≤ S ^ E :=
          Nat.pow_le_pow_right hS1 (le_trans (by decide : 1 ≤ 4) (le_max_right _ 4))
        rw [pow_one] at hp
        exact Nat.mul_le_mul_left 40 hp
      unfold polyBound
      exact le_trans (le_trans h1 h2) (Nat.mul_le_mul_right _ (by omega))
    refine ⟨t, 1 + (kExp + 1) + 1, hsteps, Block.Eval.branchTrue hcond (eExp.seq eEnd),
      Or.inl ⟨hi81, ?_⟩⟩
    have hx_eq : (fun j : Fin d => t.data j.val) = readVector s_end 0 d := by
      funext j
      simp only [readVector, Nat.zero_add]
      rw [hdEnd, hexp j.val j.isLt, heven_data j.val]
    rw [hx_eq]
    exact ((lorZero_feasible_iff A b F f₀ h h₀ _).mp hfeas0).1
  · have htag1 : tag = 1 := Option.some.inj (htag_out.symm.trans hout1)
    subst htag1
    have hcond : (Cond.addrLT 79 83).test s = false := by
      simp [Cond.test, h79, hframe.idxOne]
    obtain ⟨mRst, kRst, hkRst, eRst, hfrRst, hevRst, _⟩ :=
      resetLorEvenBank_correct pLP cLP eLP hP.zero s hframe hfar_zero
    obtain ⟨mAsm, kAsm, hkAsm, eAsm, hfrAsm, hpackAsm, _⟩ :=
      assembleLorCall1_correct hP mRst hfrRst hevRst
    obtain ⟨t, eEnd, hdEnd, hi81, hoEnd⟩ := step_addrConst_lor 81 2 mAsm eAsm.safe_end
    have ht_fr : LorFrameState A b F f₀ h h₀ P t :=
      LorFrameState.preserve hfrAsm eEnd.safe_end
        (by rw [hdEnd, hfrAsm.dataZero3])
        ((hoEnd 3 (by decide)).trans hfrAsm.indexZero3)
        (fun _ _ => by rw [hdEnd])
        (fun r _ _ hns => hoEnd r (by rintro rfl; exact hns (by decide)))
    have ht_pack :
        Call.pack
          (start [(m + 3) + (k + k), (d + 1) + k]
            (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k))).memory
          (Call.oddFrame t) = t := by
      apply Call.pack_oddFrame_eq
      · intro i
        rw [hdEnd, ← hpackAsm, Call.data_even]
      · intro i
        rw [hoEnd (2 * i) (by omega), ← hpackAsm, Call.index_even]
    have hsteps : 1 + (kRst + (kAsm + 1)) ≤
        polyBound (lorResetBoundCoef pLP cLP eLP + 25100) E (m + k + d) := by
      have hrst' : kRst ≤ lorResetBoundCoef pLP cLP eLP * S ^ E :=
        hkRst.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left _ 4)))
      have hasm' : kAsm ≤ 25000 * S ^ E :=
        hkAsm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_right _ 4)))
      unfold polyBound
      change 1 + (kRst + (kAsm + 1)) ≤ (lorResetBoundCoef pLP cLP eLP + 25100) * S ^ E
      have hsum : 1 + (kRst + (kAsm + 1)) ≤
          lorResetBoundCoef pLP cLP eLP * S ^ E + 25000 * S ^ E + 100 * S ^ E := by
        linarith only [hrst', hasm', hSE1]
      exact hsum.trans (by ring_nf; omega)
    exact ⟨t, 1 + (kRst + (kAsm + 1)), hsteps,
      Block.Eval.branchFalse hcond (eRst.seq (eAsm.seq eEnd)),
      Or.inr ⟨hi81, ht_fr, ht_pack,
        lpCertificate_excludes_feasible (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) hcert0⟩⟩

/-- Post-Call-1 block: inspects `LPOptimizationOutput` on `lorAugOpt`, setting `status = 1` when
no strictly positive `s > 0` slice point exists, or saving a feasible `w₁` (`s₁ > 0`) into
`w1Odd` (`69`), resetting the even bank, assembling Call 2 (`lorAugQP`), and setting `status = 2`. -/
def postCall1 (pOpt : Program) (cOpt eOpt : Nat) : Block :=
  .branch (.addrLT 79 83)
    (.op (.addrConst 81 1))
    (.branch (.addrLT 79 85)
      (.seq (.op (.load 5 95))
        (.branch (.scalarLT 3 5)
          (.seq (.op (.addrConst 39 0))
            (.seq (Frame.copyStrided2 39 69 21 false)
              (.seq (.op (.const 5 0))
                (.seq (resetLorEvenBank pOpt cOpt eOpt)
                  (.seq assembleLorCall2 (.op (.addrConst 81 2)))))))
          (.op (.addrConst 81 1))))
      (.seq (addEvenRayToOddBlock 21)
        (.seq (.op (.const 5 0))
          (.seq (resetLorEvenBank pOpt cOpt eOpt)
            (.seq assembleLorCall2 (.op (.addrConst 81 2)))))))

theorem postCall1_correct {P_w1 : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (pOpt : Program) (cOpt eOpt : Nat) (hP : LorTapeClosed P_w1)
    (hno_zero : ¬ ∃ x, LPFeasible (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) x)
    (s_end : State K)
    (hout : LPOptimizationOutput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k) s_end)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P_w1 s)
    (heven_data : ∀ i, s.data (2 * i) = s_end.data i)
    (hfar_zero : ∀ i, lorClearCoef pOpt cOpt eOpt * ((m + k) + (d + 1)) ^ lorClearExp eOpt ≤ i →
      s.data (2 * i) = 0 ∧ s.index (2 * i) = 0)
    (hadd_ray : ∀ c < (d + 1) + k,
      P_w1 (s.data (2 * c) + s.data (2 * ((d + 1) + k) + 2 * c)))
    (htag : ∃ tag, s_end.output = some tag ∧ s.index 79 = tag) :
    ∃ t steps,
      steps ≤ polyBound (lorResetBoundCoef pOpt cOpt eOpt + 30200)
        (max (lorClearExp eOpt + 1) 4) (m + k + d) ∧
      Block.Eval (Memory.AllData P_w1) (postCall1 pOpt cOpt eOpt) s steps t ∧
      ((t.index 81 = 1 ∧ ¬ ∃ x, SingleLorentzFeasible A b F f₀ h h₀ x) ∨
        (t.index 81 = 2 ∧
          LorFrameState A b F f₀ h h₀ P_w1 t ∧
          Call.pack
            (start [(m + 3) + (k + k), (d + 1) + k]
              (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0)).memory
            (Call.oddFrame t) = t ∧
          ∃ w₁, SavedAugVec 69 w₁ t ∧
            LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) w₁ ∧ 0 < augS w₁)) := by
  let S := (m + k + d) + 1
  let E := max (lorClearExp eOpt + 1) 4
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE1 : 1 ≤ S ^ E := Nat.one_le_pow E S hS1
  have hS_pow1 : S ≤ S ^ E := by
    have hp : S ^ 1 ≤ S ^ E :=
      Nat.pow_le_pow_right hS1 (le_trans (by decide : 1 ≤ 4) (le_max_right _ 4))
    rwa [pow_one] at hp
  rcases htag with ⟨tag, htag_out, h79⟩
  rcases hout with ⟨hout0, hcert1⟩ | ⟨hout1, hfeas1, hy0, hMy, hcx, hby⟩ |
      ⟨hout2, hfeas2, hAv2, hcv2⟩
  · -- tag = 0: infeasible augmented slice
    have htag0 : tag = 0 := Option.some.inj (htag_out.symm.trans hout0)
    subst htag0
    have hcond0 : (Cond.addrLT 79 83).test s = true := by
      simp [Cond.test, h79, hframe.idxOne]
    obtain ⟨t, eEnd, _, hi81, _⟩ := step_addrConst_lor 81 1 s hframe.allData
    refine ⟨t, 1 + 1 + 1, ?_, Block.Eval.branchTrue hcond0 eEnd,
      Or.inl ⟨hi81, lorentz_infeasible_of_no_zero_no_pos_slice hno_zero
        (lpOpt_no_pos_augS_of_tag0 hcert1)⟩⟩
    unfold polyBound
    exact le_trans (by omega : 3 ≤ 100 * S ^ E) (Nat.mul_le_mul_right _ (by omega))
  · -- tag = 1: optimal w_max on augmented slice
    have htag1 : tag = 1 := Option.some.inj (htag_out.symm.trans hout1)
    subst htag1
    have hcond0 : (Cond.addrLT 79 83).test s = false := by
      simp [Cond.test, h79, hframe.idxOne]
    have hcond1 : (Cond.addrLT 79 85).test s = true := by
      simp [Cond.test, h79, hframe.idxTwo]
    let w_max := readVector s_end 0 ((d + 1) + k)
    obtain ⟨sL, eL, hdL, hiL⟩ := step_load_lor 5 95 s hframe.allData
    have hs_max_eq : s.data (s.index 95) = augS w_max := by
      rw [hframe.idxEvenS, heven_data d]
      simp [w_max, augS, readVector]
    have hsL_5 : sL.data 5 = augS w_max := by rw [hdL, Function.update_self, hs_max_eq]
    have hsL_3 : sL.data 3 = 0 := by rw [hdL, Function.update_of_ne (by decide), hframe.dataZero3]
    by_cases hs_pos : 0 < augS w_max
    · have hcondS : (Cond.scalarLT 3 5).test sL = true := by
        simp [Cond.test, hsL_3, hsL_5, hs_pos]
      obtain ⟨sA, eA, hdA, hi39_A, hoA⟩ := step_addrConst_lor 39 0 sL eL.safe_end
      have hsA_69 : sA.index 69 = s.index 69 := by rw [hoA 69 (by decide), hiL]
      have hsA_21 : sA.index 21 = (d + 1) + k := by rw [hoA 21 (by decide), hiL, hframe.idxDAug]
      obtain ⟨sCp, kCp, hkCp, eCp, hcp, hrestCp, hoCp⟩ :=
        copyStrided2_false_disjoint_correct (srcReg := 39) (dstReg := 69) (countReg := 21)
          (by decide) (by decide) (by decide) sA
          (fun a _ b _ => by rw [hi39_A, hsA_69, hframe.idxW1Odd]; omega)
          (fun a _ => by rw [hi39_A]; omega)
          (fun a _ => by rw [hsA_69, hframe.idxW1Odd]; omega) eA.safe_end
      rw [hsA_21] at hkCp
      rw [hi39_A] at hcp
      rw [hsA_69, hsA_21] at hcp hrestCp
      obtain ⟨sZ, eZ, hdZ, hiZ⟩ :=
        step_const_lor 5 0 sCp eCp.safe_end (by simpa using hP.zero)
      rw [Rat.cast_zero] at hdZ
      have hsZ_fr : LorFrameState A b F f₀ h h₀ P_w1 sZ :=
        LorFrameState.preserve hframe eZ.safe_end
          (by
            rw [hdZ, Function.update_of_ne (by decide),
              hrestCp 3 (by decide) (fun j _ => by rw [hframe.idxW1Odd]; omega),
              hdA, hsL_3])
          (by rw [hiZ, hoCp 3 (by decide) (by decide) (by decide),
            hoA 3 (by decide), hiL, hframe.indexZero3])
          (fun j _ => by
            rw [hdZ, Function.update_of_ne (by omega),
              hrestCp _ (by omega) (fun c _ => by rw [hframe.idxW1Odd]; omega),
              hdA, hdL, Function.update_of_ne (by omega)])
          (fun r _ _ hns => by
            rw [hiZ,
              hoCp r (by rintro rfl; exact hns (by decide))
                (by rintro rfl; exact hns (by decide))
                (by rintro rfl; exact hns (by decide)),
              hoA r (by rintro rfl; exact hns (by decide)), hiL])
      have hsZ_far :
          ∀ i, lorClearCoef pOpt cOpt eOpt * ((m + k) + (d + 1)) ^ lorClearExp eOpt ≤ i →
            sZ.data (2 * i) = 0 ∧ sZ.index (2 * i) = 0 := fun i hi => by
        obtain ⟨hfd, hfi⟩ := hfar_zero i hi
        refine ⟨?_, ?_⟩
        · rw [hdZ, Function.update_of_ne (by omega),
            hrestCp (2 * i) (by omega) (fun c _ => by rw [hframe.idxW1Odd]; omega),
            hdA, hdL, Function.update_of_ne (by omega), hfd]
        · rw [hiZ, hoCp (2 * i) (by omega) (by omega) (by omega),
            hoA (2 * i) (by omega), hiL, hfi]
      have hsZ_w1 : SavedAugVec 69 w_max sZ := fun c hc => by
        rw [hsZ_fr.idxW1Odd, ← hframe.idxW1Odd, hdZ,
          Function.update_of_ne (by rw [hframe.idxW1Odd]; omega), hcp c hc,
          Nat.zero_add, hdA, hdL, Function.update_of_ne (by omega), heven_data c]
        simp [w_max, readVector]
      obtain ⟨mRst, kRst, hkRst, eRst, hfrRst, hevRst, hoddRst⟩ :=
        resetLorEvenBank_correct pOpt cOpt eOpt hP.zero sZ hsZ_fr hsZ_far
      obtain ⟨mAsm, kAsm, hkAsm, eAsm, hfrAsm, hpackAsm, hoddAsm⟩ :=
        assembleLorCall2_correct hP mRst hfrRst hevRst
      obtain ⟨t, eEnd, hdEnd, hi81, hoEnd⟩ := step_addrConst_lor 81 2 mAsm eAsm.safe_end
      have ht_fr : LorFrameState A b F f₀ h h₀ P_w1 t :=
        LorFrameState.preserve hfrAsm eEnd.safe_end
          (by rw [hdEnd, hfrAsm.dataZero3])
          ((hoEnd 3 (by decide)).trans hfrAsm.indexZero3)
          (fun _ _ => by rw [hdEnd])
          (fun r _ _ hns => hoEnd r (by rintro rfl; exact hns (by decide)))
      have ht_pack :
          Call.pack
            (start [(m + 3) + (k + k), (d + 1) + k]
              (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0)).memory
            (Call.oddFrame t) = t := by
        apply Call.pack_oddFrame_eq
        · intro i; rw [hdEnd, ← hpackAsm, Call.data_even]
        · intro i; rw [hoEnd (2 * i) (by omega), ← hpackAsm, Call.index_even]
      have ht_w1 : SavedAugVec 69 w_max t := fun c hc => by
        rw [hdEnd, ht_fr.idxW1Odd]
        let u := (m * d + m + k * d + k + d + 1) + (m * d + m + k * d + k + d + 1) + 20 + c
        have hdecomp :
            (2 * (m * d + m + k * d + k + d + 1) + 31) +
              2 * (m * d + m + k * d + k + d + 1) + 10 + 2 * c = 2 * u + 1 := by
          dsimp [u]; omega
        rw [hdecomp, hoddAsm (2 * u + 1) (by omega) (by dsimp [u]; omega),
          hoddRst u (by dsimp [u]; omega), ← hdecomp, ← hsZ_fr.idxW1Odd]
        exact hsZ_w1 c hc
      have heval : Block.Eval (Memory.AllData P_w1) (postCall1 pOpt cOpt eOpt) s _ t :=
        Block.Eval.branchFalse hcond0 (Block.Eval.branchTrue hcond1
          (eL.seq (Block.Eval.branchTrue hcondS
            (eA.seq (eCp.seq (eZ.seq (eRst.seq (eAsm.seq eEnd))))))))
      have hsteps :
          1 + (1 + (1 + (1 + (1 + (kCp + (1 + (kRst + (kAsm + 1))))) + 1)) + 1) ≤
            polyBound (lorResetBoundCoef pOpt cOpt eOpt + 30200) E (m + k + d) := by
        have hD_S : (d + 1) + k ≤ S := by dsimp [S]; omega
        have hkCp' : kCp ≤ 20 * S ^ E := by
          have h1 : kCp ≤ 20 * S := by omega
          exact h1.trans (Nat.mul_le_mul_left 20 hS_pow1)
        have hrst' : kRst ≤ lorResetBoundCoef pOpt cOpt eOpt * S ^ E :=
          hkRst.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left _ 4)))
        have hasm' : kAsm ≤ 30000 * S ^ E :=
          hkAsm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_right _ 4)))
        unfold polyBound
        change 1 + (1 + (1 + (1 + (1 + (kCp + (1 + (kRst + (kAsm + 1))))) + 1)) + 1) ≤
          (lorResetBoundCoef pOpt cOpt eOpt + 30200) * S ^ E
        have hsum :
            1 + (1 + (1 + (1 + (1 + (kCp + (1 + (kRst + (kAsm + 1))))) + 1)) + 1) ≤
              lorResetBoundCoef pOpt cOpt eOpt * S ^ E + 30000 * S ^ E + 200 * S ^ E := by
          linarith only [hkCp', hrst', hasm', hSE1]
        exact hsum.trans (by ring_nf; omega)
      exact ⟨t, _, hsteps, heval, Or.inr ⟨hi81, ht_fr, ht_pack, w_max, ht_w1, hfeas1, hs_pos⟩⟩
    · have hcondS : (Cond.scalarLT 3 5).test sL = false := by
        simp [Cond.test, hsL_3, hsL_5, hs_pos]
      obtain ⟨t, eEnd, _, hi81, _⟩ := step_addrConst_lor 81 1 sL eL.safe_end
      have heval : Block.Eval (Memory.AllData P_w1) (postCall1 pOpt cOpt eOpt) s _ t :=
        Block.Eval.branchFalse hcond0
          (Block.Eval.branchTrue hcond1 (eL.seq (Block.Eval.branchFalse hcondS eEnd)))
      refine ⟨t, 1 + (1 + (1 + (1 + 1)) + 1), ?_, heval,
        Or.inl ⟨hi81, lorentz_infeasible_of_no_zero_no_pos_slice hno_zero
          (lpOpt_no_pos_augS_of_tag1 hy0 hMy hcx hby hs_pos)⟩⟩
      unfold polyBound
      exact le_trans (by omega : 6 ≤ 100 * S ^ E) (Nat.mul_le_mul_right _ (by omega))
  · -- tag = 2: unbounded s on augmented slice -> w₁ = w₀ + v has s₁ > 0
    have htag2 : tag = 2 := Option.some.inj (htag_out.symm.trans hout2)
    subst htag2
    have hcond0 : (Cond.addrLT 79 83).test s = false := by
      simp [Cond.test, h79, hframe.idxOne]
    have hcond1 : (Cond.addrLT 79 85).test s = false := by
      simp [Cond.test, h79, hframe.idxTwo]
    let w₀ := readVector s_end 0 ((d + 1) + k)
    let v := readVector s_end ((d + 1) + k) ((d + 1) + k)
    obtain ⟨hw1_feas, hw1_pos⟩ := lorAug_ray_step hfeas2 hAv2 hcv2
    obtain ⟨sAdd, kAdd, hkAdd, eAdd, hfrAdd, hsavedAdd, _, hevAdd⟩ :=
      addEvenRayToOddBlock_correct (Or.inr rfl) s hframe hframe.idxDAug le_rfl hadd_ray
    obtain ⟨sZ, eZ, hdZ, hiZ⟩ :=
      step_const_lor 5 0 sAdd eAdd.safe_end (by simpa using hP.zero)
    rw [Rat.cast_zero] at hdZ
    have hsZ_fr : LorFrameState A b F f₀ h h₀ P_w1 sZ :=
      LorFrameState.preserve hfrAdd eZ.safe_end
        (by rw [hdZ, Function.update_of_ne (by decide), hfrAdd.dataZero3])
        (by rw [hiZ, hfrAdd.indexZero3])
        (fun _ _ => by rw [hdZ, Function.update_of_ne (by omega)])
        (fun _ _ _ _ => by rw [hiZ])
    have hsZ_far :
        ∀ i, lorClearCoef pOpt cOpt eOpt * ((m + k) + (d + 1)) ^ lorClearExp eOpt ≤ i →
          sZ.data (2 * i) = 0 ∧ sZ.index (2 * i) = 0 := fun i hi => by
      obtain ⟨hfd, hfi⟩ := hfar_zero i hi
      exact ⟨by rw [hdZ, Function.update_of_ne (by omega), (hevAdd i).1, hfd],
        by rw [hiZ, (hevAdd i).2, hfi]⟩
    have hsZ_w1 : SavedAugVec 69 (w₀ + v) sZ := fun c hc => by
      rw [hiZ, hdZ, Function.update_of_ne (by rw [hfrAdd.idxW1Odd]; omega), hsavedAdd c hc,
        heven_data c]
      have hidx : 2 * ((d + 1) + k) + 2 * c = 2 * (((d + 1) + k) + c) := by omega
      rw [hidx, heven_data (((d + 1) + k) + c)]
      simp [w₀, v, readVector]
    obtain ⟨mRst, kRst, hkRst, eRst, hfrRst, hevRst, hoddRst⟩ :=
      resetLorEvenBank_correct pOpt cOpt eOpt hP.zero sZ hsZ_fr hsZ_far
    obtain ⟨mAsm, kAsm, hkAsm, eAsm, hfrAsm, hpackAsm, hoddAsm⟩ :=
      assembleLorCall2_correct hP mRst hfrRst hevRst
    obtain ⟨t, eEnd, hdEnd, hi81, hoEnd⟩ := step_addrConst_lor 81 2 mAsm eAsm.safe_end
    have ht_fr : LorFrameState A b F f₀ h h₀ P_w1 t :=
      LorFrameState.preserve hfrAsm eEnd.safe_end
        (by rw [hdEnd, hfrAsm.dataZero3])
        ((hoEnd 3 (by decide)).trans hfrAsm.indexZero3)
        (fun _ _ => by rw [hdEnd])
        (fun r _ _ hns => hoEnd r (by rintro rfl; exact hns (by decide)))
    have ht_pack :
        Call.pack
          (start [(m + 3) + (k + k), (d + 1) + k]
            (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0)).memory
          (Call.oddFrame t) = t := by
      apply Call.pack_oddFrame_eq
      · intro i; rw [hdEnd, ← hpackAsm, Call.data_even]
      · intro i; rw [hoEnd (2 * i) (by omega), ← hpackAsm, Call.index_even]
    have ht_w1 : SavedAugVec 69 (w₀ + v) t := fun c hc => by
      rw [hdEnd, ht_fr.idxW1Odd]
      let u := (m * d + m + k * d + k + d + 1) + (m * d + m + k * d + k + d + 1) + 20 + c
      have hdecomp :
          (2 * (m * d + m + k * d + k + d + 1) + 31) +
            2 * (m * d + m + k * d + k + d + 1) + 10 + 2 * c = 2 * u + 1 := by
        dsimp [u]; omega
      rw [hdecomp, hoddAsm (2 * u + 1) (by omega) (by dsimp [u]; omega),
        hoddRst u (by dsimp [u]; omega), ← hdecomp, ← hsZ_fr.idxW1Odd]
      exact hsZ_w1 c hc
    have heval : Block.Eval (Memory.AllData P_w1) (postCall1 pOpt cOpt eOpt) s _ t :=
      Block.Eval.branchFalse hcond0
        (Block.Eval.branchFalse hcond1 (eAdd.seq (eZ.seq (eRst.seq (eAsm.seq eEnd)))))
    have hsteps :
        1 + (1 + (kAdd + (1 + (kRst + (kAsm + 1))))) ≤
          polyBound (lorResetBoundCoef pOpt cOpt eOpt + 30200) E (m + k + d) := by
      have hD_S : (d + 1) + k ≤ S := by dsimp [S]; omega
      have hkAdd' : kAdd ≤ 30 * S ^ E := by
        have h1 : kAdd ≤ 30 * S := by omega
        exact h1.trans (Nat.mul_le_mul_left 30 hS_pow1)
      have hrst' : kRst ≤ lorResetBoundCoef pOpt cOpt eOpt * S ^ E :=
        hkRst.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left _ 4)))
      have hasm' : kAsm ≤ 30000 * S ^ E :=
        hkAsm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_right _ 4)))
      unfold polyBound
      change 1 + (1 + (kAdd + (1 + (kRst + (kAsm + 1))))) ≤
        (lorResetBoundCoef pOpt cOpt eOpt + 30200) * S ^ E
      have hsum :
          1 + (1 + (kAdd + (1 + (kRst + (kAsm + 1))))) ≤
            lorResetBoundCoef pOpt cOpt eOpt * S ^ E + 30000 * S ^ E + 200 * S ^ E := by
        linarith only [hkAdd', hrst', hasm', hSE1]
      exact hsum.trans (by ring_nf; omega)
    exact ⟨t, _, hsteps, heval, Or.inr ⟨hi81, ht_fr, ht_pack, w₀ + v, ht_w1, hw1_feas, hw1_pos⟩⟩

/-- Clear scratch odd scalar registers `1, 5, 7, 13` before transitioning from `postCall2` to
Stage 3 so `Memory.AllData P_w1` is restored cleanly. -/
def clearPost2Scratch : Block :=
  .seq (.op (.const 1 0))
    (.seq (.op (.const 5 0))
      (.seq (.op (.const 7 0))
        (.op (.const 13 0))))

private theorem clearPost2Scratch_correct {P_out : K → Prop} (hP0 : P_out 0)
    (s : Memory K) (hs : s.AllData P_out) :
    ∃ t, Block.Eval (Memory.AllData P_out) clearPost2Scratch s 4 t ∧
      t.index = s.index ∧
      t.data 1 = 0 ∧ t.data 5 = 0 ∧ t.data 7 = 0 ∧ t.data 13 = 0 ∧
      (∀ idx, idx ≠ 1 → idx ≠ 5 → idx ≠ 7 → idx ≠ 13 → t.data idx = s.data idx) := by
  obtain ⟨s1, e1, hd1, hi1⟩ := step_const_lor 1 0 s hs (by simpa using hP0)
  obtain ⟨s2, e2, hd2, hi2⟩ := step_const_lor 5 0 s1 e1.safe_end (by simpa using hP0)
  obtain ⟨s3, e3, hd3, hi3⟩ := step_const_lor 7 0 s2 e2.safe_end (by simpa using hP0)
  obtain ⟨s4, e4, hd4, hi4⟩ := step_const_lor 13 0 s3 e3.safe_end (by simpa using hP0)
  rw [Rat.cast_zero] at hd1 hd2 hd3 hd4
  refine ⟨s4, e1.seq (e2.seq (e3.seq e4)),
    hi4.trans (hi3.trans (hi2.trans hi1)),
    by rw [hd4, Function.update_of_ne (by decide), hd3, Function.update_of_ne (by decide),
      hd2, Function.update_of_ne (by decide), hd1, Function.update_self],
    by rw [hd4, Function.update_of_ne (by decide), hd3, Function.update_of_ne (by decide),
      hd2, Function.update_self],
    by rw [hd4, Function.update_of_ne (by decide), hd3, Function.update_self],
    by rw [hd4, Function.update_self],
    fun idx h1 h5 h7 h13 => by
      rw [hd4, Function.update_of_ne h13, hd3, Function.update_of_ne h7,
        hd2, Function.update_of_ne h5, hd1, Function.update_of_ne h1]⟩

/-- Post-Call-2 block: saves `wStar`, evaluates `vStar = ‖uStar‖²` against `1`, and either halts
with `status = 1` (`vStar > 1`), reconstructs a witness by convex interpolation or perspective
scaling (`status = 0`), or resets the even bank and assembles Call 3 (`lorBdryOpt`, `status = 2`)
when `vStar = 1` and `sStar = 0`. -/
def postCall2 (pAVI : Program) (cAVI eAVI : Nat) : Block :=
  .seq (.op (.addrConst 39 0))
    (.seq (Frame.copyStrided2 39 71 21 false)
      (.seq (normSqOddBlock 89 5)
        (.seq (.op (.const 7 1))
          (.branch (.scalarLT 7 5)
            (.op (.addrConst 81 1))
            (.branch (.scalarLT 5 7)
              (.seq (normSqOddBlock 87 9)
                (.branch (.scalarLT 7 9)
                  exportInterpOddAndMark0
                  (.seq (.op (.load 13 91))
                    (exportScaledOddAndMark0 69 13))))
              (.seq (.op (.load 13 93))
                (.branch (.scalarLT 3 13)
                  (exportScaledOddAndMark0 71 13)
                  (.seq clearPost2Scratch
                    (.seq (resetLorEvenBank pAVI cAVI eAVI)
                      (.seq assembleLorCall3 (.op (.addrConst 81 2))))))))))))

theorem postCall2_correct {P_w1 P_out : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    (pAVI : Program) (cAVI eAVI : Nat)
    (hPw1 : LorTapeClosed P_w1) (hw1_out : ∀ x, P_w1 x → P_out x)
    (hno_zero : ¬ ∃ x, LPFeasible (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) x)
    {w₁ : Fin ((d + 1) + k) → K}
    (hw₁_feas : LPFeasible (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) w₁)
    (hs₁_pos : 0 < augS w₁)
    (s_end : State K)
    (hout : AffineVIOutput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0 s_end)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P_w1 s)
    (hsaved1 : SavedAugVec 69 w₁ s)
    (heven_data : ∀ i, s.data (2 * i) = s_end.data i)
    (hfar_zero : ∀ i, lorClearCoef pAVI cAVI eAVI * ((m + k) + (d + 1)) ^ lorClearExp eAVI ≤ i →
      s.data (2 * i) = 0 ∧ s.index (2 * i) = 0)
    (hsq_out : ∀ x, P_w1 x → P_out (x * x))
    (hpart_norm_out : ∀ (u : Fin k → K), (∀ i, P_w1 (u i)) →
      ∀ (j : Nat) (hj : j ≤ k),
        P_out (∑ t : Fin j,
          u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩))
    (hdiv_w1_out : ∀ x y, P_w1 x → P_w1 y → P_out (x / y))
    (hinterp_out : ∀ (wS : Fin ((d + 1) + k) → K),
      (∀ c, P_w1 (wS c)) →
      InterpScalarClosed P_out (augY wS) (augY w₁) (augS wS) (augS w₁)
        (augU wS ⬝ᵥ augU wS) (augU w₁ ⬝ᵥ augU w₁)) :
    ∃ t steps,
      steps ≤ polyBound (lorResetBoundCoef pAVI cAVI eAVI + 25300)
        (max (lorClearExp eAVI + 1) 4) (m + k + d) ∧
      Block.Eval (Memory.AllData P_out) (postCall2 pAVI cAVI eAVI) s steps t ∧
      ((t.index 81 = 0 ∧ SingleLorentzFeasible A b F f₀ h h₀ (fun j : Fin d => t.data j.val)) ∨
        (t.index 81 = 1 ∧ ¬ ∃ x, SingleLorentzFeasible A b F f₀ h h₀ x) ∨
        (t.index 81 = 2 ∧
          LorFrameState A b F f₀ h h₀ P_w1 t ∧
          ∃ wStar,
            SavedAugVec 71 wStar t ∧
            InClosedLorentzSlice A b h h₀ (augY wStar) (augS wStar) ∧
            augU wStar = F *ᵥ augY wStar + augS wStar • f₀ ∧
            lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) = 1 ∧
            (∀ y' s', InClosedLorentzSlice A b h h₀ y' s' →
              lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) ≤ lorentzSliceNormSq F f₀ y' s') ∧
            Call.pack
              (start [((m + 3) + (k + k)) + (k + k), (d + 1) + k]
                (lpOptInput (lorBdryMatrix A b F f₀ h h₀)
                  (lorBdryRHS (augU wStar)) (lorAugObj d k))).memory
              (Call.oddFrame t) = t)) := by
  let S := (m + k + d) + 1
  let E := max (lorClearExp eAVI + 1) 4
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE1 : 1 ≤ S ^ E := Nat.one_le_pow E S hS1
  have hS_pow1 : S ≤ S ^ E := by
    have hp : S ^ 1 ≤ S ^ E :=
      Nat.pow_le_pow_right hS1 (le_trans (by decide : 1 ≤ 4) (le_max_right _ 4))
    rwa [pow_one] at hp
  have hP0_out : P_out 0 := hw1_out 0 hPw1.zero
  have hP1_out : P_out 1 := hw1_out 1 hPw1.one
  obtain ⟨_, hStar_slice, hStar_u, hStar_min⟩ := lorAug_avi_must_succeed hw₁_feas hout
  obtain ⟨hw1_slice, hw1_u⟩ := (lorAug_feasible_iff A b F f₀ h h₀ w₁).mp hw₁_feas
  let wStar := readVector s_end 0 ((d + 1) + k)
  change InClosedLorentzSlice A b h h₀ (augY wStar) (augS wStar) at hStar_slice
  change augU wStar = F *ᵥ augY wStar + augS wStar • f₀ at hStar_u
  have hwStar_P (c : Fin ((d + 1) + k)) : P_w1 (wStar c) := by
    change P_w1 (s_end.data (0 + c.val))
    rw [Nat.zero_add, ← heven_data c.val]
    exact hframe.allData (2 * c.val)
  have hw1_P (c : Fin ((d + 1) + k)) : P_w1 (w₁ c) := by
    rw [← hsaved1 c.val c.isLt]
    exact hframe.allData _
  -- Step 1: copy wStar to wStarOdd (71) under P_w1 (then weaken to P_out)
  obtain ⟨sA, eA_w1, hdA, hi39_A, hoA⟩ := step_addrConst_lor 39 0 s hframe.allData
  have hsA_71 : sA.index 71 = s.index 71 := hoA 71 (by decide)
  have hsA_21 : sA.index 21 = (d + 1) + k := (hoA 21 (by decide)).trans hframe.idxDAug
  obtain ⟨sCp, kCp, hkCp, eCp_w1, hcp, hrestCp, hoCp⟩ :=
    copyStrided2_false_disjoint_correct (srcReg := 39) (dstReg := 71) (countReg := 21)
      (by decide) (by decide) (by decide) sA
      (fun a _ b _ => by rw [hi39_A, hsA_71, hframe.idxWStarOdd]; omega)
      (fun a _ => by rw [hi39_A]; omega)
      (fun a _ => by rw [hsA_71, hframe.idxWStarOdd]; omega) eA_w1.safe_end
  rw [hsA_21] at hkCp
  rw [hi39_A] at hcp
  rw [hsA_71, hsA_21] at hcp hrestCp
  have hsCp_fr : LorFrameState A b F f₀ h h₀ P_w1 sCp :=
    LorFrameState.preserve hframe eCp_w1.safe_end
      (by rw [hrestCp 3 (by decide) (fun c _ => by rw [hframe.idxWStarOdd]; omega),
        hdA, hframe.dataZero3])
      (by rw [hoCp 3 (by decide) (by decide) (by decide), hoA 3 (by decide), hframe.indexZero3])
      (fun j hj => by
        rw [hrestCp _ (by omega) (fun c _ => by rw [hframe.idxWStarOdd]; omega), hdA])
      (fun r _ _ hns => by
        rw [hoCp r (by rintro rfl; exact hns (by decide))
          (by rintro rfl; exact hns (by decide))
          (by rintro rfl; exact hns (by decide)),
          hoA r (by rintro rfl; exact hns (by decide))])
  have hsCp_wStar : SavedAugVec 71 wStar sCp := fun c hc => by
    rw [hsCp_fr.idxWStarOdd, ← hframe.idxWStarOdd, hcp c hc, Nat.zero_add, hdA, heven_data c]
    simp [wStar, readVector]
  have hsCp_w1 : SavedAugVec 69 w₁ sCp := fun c hc => by
    rw [hsCp_fr.idxW1Odd, ← hframe.idxW1Odd,
      hrestCp _ (by rw [hframe.idxW1Odd]; omega)
        (fun j _ => by rw [hframe.idxW1Odd, hframe.idxWStarOdd]; omega),
      hdA]
    exact hsaved1 c hc
  have hsCp_out : sCp.AllData P_out := fun idx => hw1_out _ (eCp_w1.safe_end idx)
  have eA := eA_w1.weaken (fun _ h idx => hw1_out _ (h idx))
  have eCp := eCp_w1.weaken (fun _ h idx => hw1_out _ (h idx))
  -- Step 2: compute vStar = augU wStar ⬝ᵥ augU wStar in data[5], and set data[7] := 1
  have huStar_at (i : Nat) (hi : i < k) :
      sCp.data (sCp.index 89 + 2 * i) = augU wStar ⟨i, hi⟩ := by
    rw [hsCp_fr.idxUStarOdd]
    have haddr :
        (((2 * (m * d + m + k * d + k + d + 1) + 31) +
          2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) +
          2 * (d + 1) + 2 * i = sCp.index 71 + 2 * ((d + 1) + i) := by
      rw [hsCp_fr.idxWStarOdd]; omega
    rw [haddr, hsCp_wStar ((d + 1) + i) (by omega)]; rfl
  obtain ⟨sN, kN, hkN, eN, hvStar_5, hrestN_D, hrestN_I⟩ :=
    normSqOddBlock_correct (Or.inr rfl) (Or.inl rfl) (augU wStar) sCp hsCp_out hP0_out
      hsCp_fr.idxK (by rw [hsCp_fr.idxUStarOdd]; omega) huStar_at
      (fun i => hsq_out _ (hwStar_P _))
      (hpart_norm_out (augU wStar) (fun i => hwStar_P _))
  obtain ⟨sC7, eC7, hdC7, hiC7⟩ :=
    step_const_lor 7 1 sN eN.safe_end (by simpa using hP1_out)
  rw [Rat.cast_one] at hdC7
  have hvStar_norm : augU wStar ⬝ᵥ augU wStar = lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) := by
    unfold lorentzSliceNormSq; rw [← hStar_u]
  have hsC7_5 : sC7.data 5 = lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) := by
    rw [hdC7, Function.update_of_ne (by decide), hvStar_5, hvStar_norm]
  have hsC7_7 : sC7.data 7 = 1 := by rw [hdC7, Function.update_self]
  have hsC7_keepD (idx : Nat) (h1 : idx ≠ 1) (h5 : idx ≠ 5) (h7 : idx ≠ 7) :
      sC7.data idx = sCp.data idx := by
    rw [hdC7, Function.update_of_ne h7, hrestN_D idx h1 h5]
  have hsC7_fr : LorFrameState A b F f₀ h h₀ P_out sC7 :=
    LorFrameState.preserve
      (LorFrameState.preserve hsCp_fr hsCp_out hsCp_fr.dataZero3 hsCp_fr.indexZero3
        (fun _ _ => rfl) (fun _ _ _ _ => rfl))
      eC7.safe_end
      ((hsC7_keepD 3 (by decide) (by decide) (by decide)).trans hsCp_fr.dataZero3)
      (by rw [hiC7, hrestN_I 3 (by decide) (by decide), hsCp_fr.indexZero3])
      (fun j _ => hsC7_keepD _ (by omega) (by omega) (by omega))
      (fun r _ _ hns => by
        rw [hiC7, hrestN_I r (by rintro rfl; exact hns (by decide))
          (by rintro rfl; exact hns (by decide))])
  have hsC7_wStar : SavedAugVec 71 wStar sC7 := fun c hc => by
    rw [hsC7_fr.idxWStarOdd, ← hsCp_fr.idxWStarOdd,
      hsC7_keepD _ (by rw [hsCp_fr.idxWStarOdd]; omega)
        (by rw [hsCp_fr.idxWStarOdd]; omega) (by rw [hsCp_fr.idxWStarOdd]; omega)]
    exact hsCp_wStar c hc
  have hsC7_w1 : SavedAugVec 69 w₁ sC7 := fun c hc => by
    rw [hsC7_fr.idxW1Odd, ← hsCp_fr.idxW1Odd,
      hsC7_keepD _ (by rw [hsCp_fr.idxW1Odd]; omega)
        (by rw [hsCp_fr.idxW1Odd]; omega) (by rw [hsCp_fr.idxW1Odd]; omega)]
    exact hsCp_w1 c hc
  -- Step 3: three-way comparison of vStar against 1
  by_cases hgt1 : (1 : K) < lorentzSliceNormSq F f₀ (augY wStar) (augS wStar)
  · -- Branch A: 1 < vStar -> status = 1 (infeasible)
    have hcondA : (Cond.scalarLT 7 5).test sC7 = true := by
      simp [Cond.test, hsC7_7, hsC7_5, hgt1]
    obtain ⟨t, eEnd, _, hi81, _⟩ := step_addrConst_lor 81 1 sC7 eC7.safe_end
    have heval : Block.Eval (Memory.AllData P_out) (postCall2 pAVI cAVI eAVI) s _ t :=
      eA.seq (eCp.seq (eN.seq (eC7.seq (Block.Eval.branchTrue hcondA eEnd))))
    have hsteps :
        1 + (kCp + (kN + (1 + (1 + 1 + 1)))) ≤
          polyBound (lorResetBoundCoef pAVI cAVI eAVI + 25300) E (m + k + d) := by
      have hD_S : (d + 1) + k ≤ S := by dsimp [S]; omega
      have hk_S : k ≤ S := by dsimp [S]; omega
      have h1 : 1 + (kCp + (kN + (1 + (1 + 1 + 1)))) ≤ 40 * S := by omega
      unfold polyBound
      exact le_trans (h1.trans (Nat.mul_le_mul_left 40 hS_pow1))
        (Nat.mul_le_mul_right _ (by omega))
    exact ⟨t, _, hsteps, heval, Or.inr (Or.inl ⟨hi81,
      lorentz_infeasible_of_no_zero_vStar_gt_one hno_zero hStar_min hgt1⟩)⟩
  · have hcondA : (Cond.scalarLT 7 5).test sC7 = false := by
      simp [Cond.test, hsC7_7, hsC7_5, hgt1]
    by_cases hlt1 : lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) < 1
    · -- Branch B: vStar < 1 -> compute v₁ = augU w₁ ⬝ᵥ augU w₁ in data[9]
      have hcondB : (Cond.scalarLT 5 7).test sC7 = true := by
        simp [Cond.test, hsC7_5, hsC7_7, hlt1]
      have hu1_at (i : Nat) (hi : i < k) :
          sC7.data (sC7.index 87 + 2 * i) = augU w₁ ⟨i, hi⟩ := by
        rw [hsC7_fr.idxU1Odd]
        have haddr :
            ((2 * (m * d + m + k * d + k + d + 1) + 31) +
              2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * (d + 1) + 2 * i =
              sC7.index 69 + 2 * ((d + 1) + i) := by
          rw [hsC7_fr.idxW1Odd]; omega
        rw [haddr, hsC7_w1 ((d + 1) + i) (by omega)]; rfl
      obtain ⟨sN1, kN1, hkN1, eN1, hv1_9, hrestN1_D, hrestN1_I⟩ :=
        normSqOddBlock_correct (Or.inl rfl) (Or.inr rfl) (augU w₁) sC7 eC7.safe_end hP0_out
          hsC7_fr.idxK (by rw [hsC7_fr.idxU1Odd]; omega) hu1_at
          (fun i => hsq_out _ (hw1_P _))
          (hpart_norm_out (augU w₁) (fun i => hw1_P _))
      have hv1_norm : augU w₁ ⬝ᵥ augU w₁ = lorentzSliceNormSq F f₀ (augY w₁) (augS w₁) := by
        unfold lorentzSliceNormSq; rw [← hw1_u]
      have hsN1_5 : sN1.data 5 = lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) :=
        (hrestN1_D 5 (by decide) (by decide)).trans hsC7_5
      have hsN1_7 : sN1.data 7 = 1 :=
        (hrestN1_D 7 (by decide) (by decide)).trans hsC7_7
      have hsN1_9 : sN1.data 9 = lorentzSliceNormSq F f₀ (augY w₁) (augS w₁) := by
        rw [hv1_9, hv1_norm]
      have hsN1_fr : LorFrameState A b F f₀ h h₀ P_out sN1 :=
        LorFrameState.preserve hsC7_fr eN1.safe_end
          ((hrestN1_D 3 (by decide) (by decide)).trans hsC7_fr.dataZero3)
          ((hrestN1_I 3 (by decide) (by decide)).trans hsC7_fr.indexZero3)
          (fun j _ => hrestN1_D _ (by omega) (by omega))
          (fun r _ _ hns => hrestN1_I r
            (by rintro rfl; exact hns (by decide))
            (by rintro rfl; exact hns (by decide)))
      have hsN1_wStar : SavedAugVec 71 wStar sN1 := fun c hc => by
        rw [hsN1_fr.idxWStarOdd, ← hsC7_fr.idxWStarOdd,
          hrestN1_D _ (by rw [hsC7_fr.idxWStarOdd]; omega) (by rw [hsC7_fr.idxWStarOdd]; omega)]
        exact hsC7_wStar c hc
      have hsN1_w1 : SavedAugVec 69 w₁ sN1 := fun c hc => by
        rw [hsN1_fr.idxW1Odd, ← hsC7_fr.idxW1Odd,
          hrestN1_D _ (by rw [hsC7_fr.idxW1Odd]; omega) (by rw [hsC7_fr.idxW1Odd]; omega)]
        exact hsC7_w1 c hc
      by_cases hv1_gt1 : (1 : K) < lorentzSliceNormSq F f₀ (augY w₁) (augS w₁)
      · -- Subbranch B1: vStar < 1 < v₁ -> convex interpolation witness!
        have hcondV1 : (Cond.scalarLT 7 9).test sN1 = true := by
          simp [Cond.test, hsN1_7, hsN1_9, hv1_gt1]
        obtain ⟨hden_nz, hsθ_nz, hwit_interp⟩ :=
          lorentz_witness_of_interpolate hStar_slice hlt1 hw1_slice hs₁_pos hv1_gt1
        have hcl_raw := hinterp_out wStar hwStar_P
        rw [hvStar_norm, hv1_norm] at hcl_raw
        obtain ⟨t, kInt, hkInt, eInt, hi81, hvecInt⟩ :=
          exportInterpOddAndMark0_correct hden_nz hsθ_nz hcl_raw sN1 eN1.safe_end
            hsN1_fr hsN1_w1 hsN1_wStar hsN1_5 hsN1_7 hsN1_9
        have heval : Block.Eval (Memory.AllData P_out) (postCall2 pAVI cAVI eAVI) s _ t :=
          eA.seq (eCp.seq (eN.seq (eC7.seq
            (Block.Eval.branchFalse hcondA
              (Block.Eval.branchTrue hcondB
                (eN1.seq (Block.Eval.branchTrue hcondV1 eInt)))))))
        have hsteps :
            1 + (kCp + (kN + (1 + (1 + (1 + (kN1 + (1 + kInt + 1)) + 1))))) ≤
              polyBound (lorResetBoundCoef pAVI cAVI eAVI + 25300) E (m + k + d) := by
          have hD_S : (d + 1) + k ≤ S := by dsimp [S]; omega
          have hk_S : k ≤ S := by dsimp [S]; omega
          have hd_S : d ≤ S := by dsimp [S]; omega
          have h1 : 1 + (kCp + (kN + (1 + (1 + (1 + (kN1 + (1 + kInt + 1)) + 1))))) ≤
              120 * S := by omega
          unfold polyBound
          exact le_trans (h1.trans (Nat.mul_le_mul_left 120 hS_pow1))
            (Nat.mul_le_mul_right _ (by omega))
        refine ⟨t, _, hsteps, heval, Or.inl ⟨hi81, ?_⟩⟩
        rw [hvecInt]
        exact hwit_interp
      · -- Subbranch B2: v₁ ≤ 1 and s₁ > 0 -> y₁ / s₁ is already feasible!
        have hcondV1 : (Cond.scalarLT 7 9).test sN1 = false := by
          simp [Cond.test, hsN1_7, hsN1_9, hv1_gt1]
        obtain ⟨sL13, eL13, hdL13, hiL13⟩ := step_load_lor 13 91 sN1 eN1.safe_end
        have hs1_at : sN1.data (sN1.index 91) = augS w₁ := by
          rw [hsN1_fr.idxS1Odd]
          have haddr :
              ((2 * (m * d + m + k * d + k + d + 1) + 31) +
                2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * d =
                sN1.index 69 + 2 * d := by
            rw [hsN1_fr.idxW1Odd]
          rw [haddr, hsN1_w1 d (by omega)]; rfl
        have hsL13_13 : sL13.data 13 = augS w₁ := by
          rw [hdL13, Function.update_self, hs1_at]
        obtain ⟨t, kSc, hkSc, eSc, hi81, hvecSc⟩ :=
          exportScaledOddAndMark0_correct (Or.inl rfl) (augY w₁) (augS w₁) sL13 eL13.safe_end
            (by rw [hiL13, hsN1_fr.idxD])
            (by rw [hiL13, hsN1_fr.idxW1Odd]; omega)
            (by rw [hiL13, hsN1_fr.idxOutOdd]; omega)
            (by rw [hiL13, hsN1_fr.idxW1Odd, hsN1_fr.idxOutOdd]; omega)
            (by rw [hiL13, hsN1_fr.idxOutOdd]; omega)
            (fun j hj => by
              rw [hiL13, hdL13, Function.update_of_ne (by rw [hsN1_fr.idxW1Odd]; omega)]
              exact hsN1_w1 j (by omega))
            hsL13_13 hs₁_pos.ne'
            (fun j => hdiv_w1_out _ _ (hw1_P _) (hw1_P _))
        have heval : Block.Eval (Memory.AllData P_out) (postCall2 pAVI cAVI eAVI) s _ t :=
          eA.seq (eCp.seq (eN.seq (eC7.seq
            (Block.Eval.branchFalse hcondA
              (Block.Eval.branchTrue hcondB
                (eN1.seq (Block.Eval.branchFalse hcondV1 (eL13.seq eSc))))))))
        have hsteps :
            1 + (kCp + (kN + (1 + (1 + (1 + (kN1 + (1 + (1 + kSc))) + 1))))) ≤
              polyBound (lorResetBoundCoef pAVI cAVI eAVI + 25300) E (m + k + d) := by
          have hD_S : (d + 1) + k ≤ S := by dsimp [S]; omega
          have hk_S : k ≤ S := by dsimp [S]; omega
          have hd_S : d ≤ S := by dsimp [S]; omega
          have h1 : 1 + (kCp + (kN + (1 + (1 + (1 + (kN1 + (1 + (1 + kSc))) + 1))))) ≤
              120 * S := by omega
          unfold polyBound
          exact le_trans (h1.trans (Nat.mul_le_mul_left 120 hS_pow1))
            (Nat.mul_le_mul_right _ (by omega))
        refine ⟨t, _, hsteps, heval, Or.inl ⟨hi81, ?_⟩⟩
        rw [hvecSc]
        exact lorentz_witness_of_pos_s_le_one hw1_slice hs₁_pos (not_lt.mp hv1_gt1)
    · -- Branch C: vStar = 1 -> check sStar > 0 vs sStar = 0 (proceed to Call 3)
      have heq1 : lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) = 1 :=
        le_antisymm (not_lt.mp hgt1) (not_lt.mp hlt1)
      have hcondB : (Cond.scalarLT 5 7).test sC7 = false := by
        simp [Cond.test, hsC7_5, hsC7_7, hlt1]
      obtain ⟨sL13, eL13, hdL13, hiL13⟩ := step_load_lor 13 93 sC7 eC7.safe_end
      have hsStar_at : sC7.data (sC7.index 93) = augS wStar := by
        rw [hsC7_fr.idxSStarOdd]
        have haddr :
            (((2 * (m * d + m + k * d + k + d + 1) + 31) +
              2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) + 2 * d =
              sC7.index 71 + 2 * d := by
          rw [hsC7_fr.idxWStarOdd]
        rw [haddr, hsC7_wStar d (by omega)]; rfl
      have hsL13_13 : sL13.data 13 = augS wStar := by
        rw [hdL13, Function.update_self, hsStar_at]
      have hsL13_3 : sL13.data 3 = 0 := by
        rw [hdL13, Function.update_of_ne (by decide), hsC7_fr.dataZero3]
      by_cases hsS_pos : 0 < augS wStar
      · -- Subbranch C1: vStar = 1 and sStar > 0 -> yStar / sStar is feasible!
        have hcondS : (Cond.scalarLT 3 13).test sL13 = true := by
          simp [Cond.test, hsL13_3, hsL13_13, hsS_pos]
        obtain ⟨t, kSc, hkSc, eSc, hi81, hvecSc⟩ :=
          exportScaledOddAndMark0_correct (Or.inr rfl) (augY wStar) (augS wStar) sL13 eL13.safe_end
            (by rw [hiL13, hsC7_fr.idxD])
            (by rw [hiL13, hsC7_fr.idxWStarOdd]; omega)
            (by rw [hiL13, hsC7_fr.idxOutOdd]; omega)
            (by rw [hiL13, hsC7_fr.idxWStarOdd, hsC7_fr.idxOutOdd]; omega)
            (by rw [hiL13, hsC7_fr.idxOutOdd]; omega)
            (fun j hj => by
              rw [hiL13, hdL13, Function.update_of_ne (by rw [hsC7_fr.idxWStarOdd]; omega)]
              exact hsC7_wStar j (by omega))
            hsL13_13 hsS_pos.ne'
            (fun j => hdiv_w1_out _ _ (hwStar_P _) (hwStar_P _))
        have heval : Block.Eval (Memory.AllData P_out) (postCall2 pAVI cAVI eAVI) s _ t :=
          eA.seq (eCp.seq (eN.seq (eC7.seq
            (Block.Eval.branchFalse hcondA
              (Block.Eval.branchFalse hcondB
                (eL13.seq (Block.Eval.branchTrue hcondS eSc)))))))
        have hsteps :
            1 + (kCp + (kN + (1 + (1 + (1 + (1 + (1 + kSc + 1))))))) ≤
              polyBound (lorResetBoundCoef pAVI cAVI eAVI + 25300) E (m + k + d) := by
          have hD_S : (d + 1) + k ≤ S := by dsimp [S]; omega
          have hk_S : k ≤ S := by dsimp [S]; omega
          have hd_S : d ≤ S := by dsimp [S]; omega
          have h1 : 1 + (kCp + (kN + (1 + (1 + (1 + (1 + (1 + kSc + 1))))))) ≤ 90 * S := by omega
          unfold polyBound
          exact le_trans (h1.trans (Nat.mul_le_mul_left 90 hS_pow1))
            (Nat.mul_le_mul_right _ (by omega))
        refine ⟨t, _, hsteps, heval, Or.inl ⟨hi81, ?_⟩⟩
        rw [hvecSc]
        exact lorentz_witness_of_pos_s_le_one hStar_slice hsS_pos (le_of_eq heq1)
      · -- Subbranch C2: vStar = 1 and sStar ≤ 0 -> clear scratch, reset even, assemble Call 3!
        have hcondS : (Cond.scalarLT 3 13).test sL13 = false := by
          simp [Cond.test, hsL13_3, hsL13_13, hsS_pos]
        obtain ⟨sClr, eClr, hiClr, hc1, hc5, hc7, hc13, hrestClr⟩ :=
          clearPost2Scratch_correct hP0_out sL13 eL13.safe_end
        have hsClr_all_w1 : sClr.AllData P_w1 := fun idx => by
          by_cases h1 : idx = 1
          · subst h1; rw [hc1]; exact hPw1.zero
          · by_cases h5 : idx = 5
            · subst h5; rw [hc5]; exact hPw1.zero
            · by_cases h7 : idx = 7
              · subst h7; rw [hc7]; exact hPw1.zero
              · by_cases h13 : idx = 13
                · subst h13; rw [hc13]; exact hPw1.zero
                · rw [hrestClr idx h1 h5 h7 h13, hdL13, Function.update_of_ne h13,
                    hsC7_keepD idx h1 h5 h7]
                  exact eCp_w1.safe_end idx
        have hsClr_fr : LorFrameState A b F f₀ h h₀ P_w1 sClr :=
          LorFrameState.preserve hsCp_fr hsClr_all_w1
            (by rw [hrestClr 3 (by decide) (by decide) (by decide) (by decide), hsL13_3])
            (by rw [hiClr, hiL13, hsC7_fr.indexZero3])
            (fun j _ => by
              rw [hrestClr _ (by omega) (by omega) (by omega) (by omega),
                hdL13, Function.update_of_ne (by omega),
                hsC7_keepD _ (by omega) (by omega) (by omega)])
            (fun r _ _ hns => by
              rw [hiClr, hiL13, hiC7, hrestN_I r
                (by rintro rfl; exact hns (by decide))
                (by rintro rfl; exact hns (by decide))])
        have hsClr_wStar : SavedAugVec 71 wStar sClr := fun c hc => by
          rw [hsClr_fr.idxWStarOdd, ← hsC7_fr.idxWStarOdd,
            hrestClr _ (by rw [hsC7_fr.idxWStarOdd]; omega) (by rw [hsC7_fr.idxWStarOdd]; omega)
              (by rw [hsC7_fr.idxWStarOdd]; omega) (by rw [hsC7_fr.idxWStarOdd]; omega),
            hdL13, Function.update_of_ne (by rw [hsC7_fr.idxWStarOdd]; omega)]
          exact hsC7_wStar c hc
        have hsClr_far :
            ∀ i, lorClearCoef pAVI cAVI eAVI * ((m + k) + (d + 1)) ^ lorClearExp eAVI ≤ i →
              sClr.data (2 * i) = 0 ∧ sClr.index (2 * i) = 0 := fun i hi => by
          obtain ⟨hfd, hfi⟩ := hfar_zero i hi
          refine ⟨?_, ?_⟩
          · rw [hrestClr (2 * i) (by omega) (by omega) (by omega) (by omega),
              hdL13, Function.update_of_ne (by omega),
              hsC7_keepD (2 * i) (by omega) (by omega) (by omega),
              hrestCp (2 * i) (by omega) (fun c _ => by rw [hframe.idxWStarOdd]; omega),
              hdA, hfd]
          · rw [hiClr, hiL13, hiC7, hrestN_I (2 * i) (by omega) (by omega),
              hoCp (2 * i) (by omega) (by omega) (by omega), hoA (2 * i) (by omega), hfi]
        obtain ⟨mRst, kRst, hkRst, eRst_w1, hfrRst, hevRst, hoddRst⟩ :=
          resetLorEvenBank_correct pAVI cAVI eAVI hPw1.zero sClr hsClr_fr hsClr_far
        have hmRst_wStar : SavedAugVec 71 wStar mRst := fun c hc => by
          rw [hfrRst.idxWStarOdd]
          let u := (m * d + m + k * d + k + d + 1) + (m * d + m + k * d + k + d + 1) + 25 +
            ((d + 1) + k) + c
          have hdecomp :
              (((2 * (m * d + m + k * d + k + d + 1) + 31) +
                2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) + 2 * c =
                2 * u + 1 := by
            dsimp [u]; omega
          rw [hdecomp, hoddRst u (by dsimp [u]; omega), ← hdecomp, ← hsClr_fr.idxWStarOdd]
          exact hsClr_wStar c hc
        obtain ⟨mAsm, kAsm, hkAsm, eAsm_w1, hfrAsm, hpackAsm, hoddAsm⟩ :=
          assembleLorCall3_correct hPw1 mRst hfrRst hmRst_wStar hevRst
        obtain ⟨t, eEnd_w1, hdEnd, hi81, hoEnd⟩ := step_addrConst_lor 81 2 mAsm eAsm_w1.safe_end
        have ht_fr : LorFrameState A b F f₀ h h₀ P_w1 t :=
          LorFrameState.preserve hfrAsm eEnd_w1.safe_end
            (by rw [hdEnd, hfrAsm.dataZero3])
            ((hoEnd 3 (by decide)).trans hfrAsm.indexZero3)
            (fun _ _ => by rw [hdEnd])
            (fun r _ _ hns => hoEnd r (by rintro rfl; exact hns (by decide)))
        have ht_wStar : SavedAugVec 71 wStar t := fun c hc => by
          rw [hdEnd, ht_fr.idxWStarOdd]
          let u := (m * d + m + k * d + k + d + 1) + (m * d + m + k * d + k + d + 1) + 25 +
            ((d + 1) + k) + c
          have hdecomp :
              (((2 * (m * d + m + k * d + k + d + 1) + 31) +
                2 * (m * d + m + k * d + k + d + 1) + 10) + 2 * ((d + 1) + k) + 10) + 2 * c =
                2 * u + 1 := by
            dsimp [u]; omega
          rw [hdecomp, hoddAsm (2 * u + 1) (by omega) (by dsimp [u]; omega), ← hdecomp,
            ← hfrRst.idxWStarOdd]
          exact hmRst_wStar c hc
        have ht_pack :
            Call.pack
              (start [((m + 3) + (k + k)) + (k + k), (d + 1) + k]
                (lpOptInput (lorBdryMatrix A b F f₀ h h₀)
                  (lorBdryRHS (augU wStar)) (lorAugObj d k))).memory
              (Call.oddFrame t) = t := by
          apply Call.pack_oddFrame_eq
          · intro i; rw [hdEnd, ← hpackAsm, Call.data_even]
          · intro i; rw [hoEnd (2 * i) (by omega), ← hpackAsm, Call.index_even]
        have eTail := (eRst_w1.seq (eAsm_w1.seq eEnd_w1)).weaken (fun _ h idx => hw1_out _ (h idx))
        have heval : Block.Eval (Memory.AllData P_out) (postCall2 pAVI cAVI eAVI) s _ t :=
          eA.seq (eCp.seq (eN.seq (eC7.seq
            (Block.Eval.branchFalse hcondA
              (Block.Eval.branchFalse hcondB
                (eL13.seq (Block.Eval.branchFalse hcondS (eClr.seq eTail))))))))
        have hsteps :
            1 + (kCp + (kN + (1 + (1 + (1 + (1 + (1 + (4 + (kRst + (kAsm + 1)))))))))) ≤
              polyBound (lorResetBoundCoef pAVI cAVI eAVI + 25300) E (m + k + d) := by
          have hD_S : (d + 1) + k ≤ S := by dsimp [S]; omega
          have hk_S : k ≤ S := by dsimp [S]; omega
          have hpre : kCp + kN ≤ 30 * S ^ E := by
            have h1 : kCp + kN ≤ 30 * S := by omega
            exact h1.trans (Nat.mul_le_mul_left 30 hS_pow1)
          have hrst' : kRst ≤ lorResetBoundCoef pAVI cAVI eAVI * S ^ E :=
            hkRst.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_left _ 4)))
          have hasm' : kAsm ≤ 25000 * S ^ E :=
            hkAsm.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 (le_max_right _ 4)))
          unfold polyBound
          change 1 + (kCp + (kN + (1 + (1 + (1 + (1 + (1 + (4 + (kRst + (kAsm + 1)))))))))) ≤
            (lorResetBoundCoef pAVI cAVI eAVI + 25300) * S ^ E
          have hsum :
              1 + (kCp + (kN + (1 + (1 + (1 + (1 + (1 + (4 + (kRst + (kAsm + 1)))))))))) ≤
                lorResetBoundCoef pAVI cAVI eAVI * S ^ E + 25000 * S ^ E + 300 * S ^ E := by
            linarith only [hpre, hrst', hasm', hSE1]
          exact hsum.trans (by ring_nf; omega)
        exact ⟨t, _, hsteps, heval,
          Or.inr (Or.inr ⟨hi81, ht_fr, wStar, ht_wStar, hStar_slice, hStar_u, heq1,
            hStar_min, ht_pack⟩)⟩

/-- Post-Call-3 block: inspects `LPOptimizationOutput` on `lorBdryOpt` (`vStar = 1`, unique
boundary image `uStar`), exporting `(y₂ / s₂)` (`status = 0`) whenever a feasible boundary slice
point with `s₂ > 0` exists, and setting `status = 1` otherwise. -/
def postCall3 : Block :=
  .branch (.addrLT 79 83)
    (.op (.addrConst 81 1))
    (.branch (.addrLT 79 85)
      (.seq (.op (.load 13 95))
        (.branch (.scalarLT 3 13)
          (.seq (.op (.addrConst 39 0))
            (.seq (Frame.copyStrided2 39 69 15 false)
              (exportScaledOddAndMark0 69 13)))
          (.op (.addrConst 81 1))))
      (.seq (addEvenRayToOddBlock 15)
        (.seq (.op (.load 13 95))
          (.seq (.op (.load 15 97))
            (.seq (.op (.add 13 13 15))
              (exportScaledOddAndMark0 69 13))))))

theorem postCall3_correct {P_call3 P_out : K → Prop} {m k d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {wStar : Fin ((d + 1) + k) → K}
    (hcall3_out : ∀ x, P_call3 x → P_out x)
    (hadd3_out : ∀ x y, P_call3 x → P_call3 y → P_out (x + y))
    (hdiv3_out : ∀ x y, P_call3 x → P_call3 y → P_out (x / y))
    (hadd_div3_out : ∀ x₁ x₂ y₁ y₂,
      P_call3 x₁ → P_call3 x₂ → P_call3 y₁ → P_call3 y₂ → P_out ((x₁ + x₂) / (y₁ + y₂)))
    (hno_zero : ¬ ∃ x, LPFeasible (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) x)
    (hStar_slice : InClosedLorentzSlice A b h h₀ (augY wStar) (augS wStar))
    (hStar_u : augU wStar = F *ᵥ augY wStar + augS wStar • f₀)
    (heq1 : lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) = 1)
    (hStar_min : ∀ y' s', InClosedLorentzSlice A b h h₀ y' s' →
      lorentzSliceNormSq F f₀ (augY wStar) (augS wStar) ≤ lorentzSliceNormSq F f₀ y' s')
    (s_end : State K)
    (hout : LPOptimizationOutput
      (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (augU wStar)) (lorAugObj d k) s_end)
    (s : Memory K) (hframe : LorFrameState A b F f₀ h h₀ P_call3 s)
    (heven_data : ∀ i, s.data (2 * i) = s_end.data i)
    (htag : ∃ tag, s_end.output = some tag ∧ s.index 79 = tag) :
    ∃ t steps,
      steps ≤ polyBound 120 1 (m + k + d) ∧
      Block.Eval (Memory.AllData P_out) postCall3 s steps t ∧
      ((t.index 81 = 0 ∧ SingleLorentzFeasible A b F f₀ h h₀ (fun j : Fin d => t.data j.val)) ∨
        (t.index 81 = 1 ∧ ¬ ∃ x, SingleLorentzFeasible A b F f₀ h h₀ x)) := by
  have hs_out : s.AllData P_out := fun idx => hcall3_out _ (hframe.allData idx)
  have hfr_out : LorFrameState A b F f₀ h h₀ P_out s :=
    LorFrameState.preserve hframe hs_out hframe.dataZero3 hframe.indexZero3
      (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  rcases htag with ⟨tag, htag_out, h79⟩
  rcases hout with ⟨hout0, hcert3⟩ | ⟨hout1, hfeas1, hy0, hMy, hcx, hby⟩ |
      ⟨hout2, hfeas2, hAv2, hcv2⟩
  · -- tag = 0: infeasible boundary system
    have htag0 : tag = 0 := Option.some.inj (htag_out.symm.trans hout0)
    subst htag0
    have hcond0 : (Cond.addrLT 79 83).test s = true := by
      simp [Cond.test, h79, hframe.idxOne]
    obtain ⟨t, eEnd, _, hi81, _⟩ := step_addrConst_lor 81 1 s hs_out
    have hno_bdry :
        ∀ w, LPFeasible (lorBdryMatrix A b F f₀ h h₀)
          (lorBdryRHS (F *ᵥ augY wStar + augS wStar • f₀)) w → augS w ≤ 0 := by
      rw [← hStar_u]
      exact lpOpt_no_pos_augS_of_tag0 hcert3
    refine ⟨t, 1 + 1 + 1, by unfold polyBound; rw [pow_one]; omega,
      Block.Eval.branchTrue hcond0 eEnd,
      Or.inr ⟨hi81, lorentz_infeasible_of_no_zero_vStar_eq_one_no_pos_bdry
        hno_zero hStar_slice hStar_min heq1 hno_bdry⟩⟩
  · -- tag = 1: optimal w₂ on boundary system
    have htag1 : tag = 1 := Option.some.inj (htag_out.symm.trans hout1)
    subst htag1
    have hcond0 : (Cond.addrLT 79 83).test s = false := by
      simp [Cond.test, h79, hframe.idxOne]
    have hcond1 : (Cond.addrLT 79 85).test s = true := by
      simp [Cond.test, h79, hframe.idxTwo]
    let w₂ := readVector s_end 0 ((d + 1) + k)
    obtain ⟨sL, eL, hdL, hiL⟩ := step_load_lor 13 95 s hs_out
    have hs2_eq : s.data (s.index 95) = augS w₂ := by
      rw [hframe.idxEvenS, heven_data d]; simp [w₂, augS, readVector]
    have hsL_13 : sL.data 13 = augS w₂ := by rw [hdL, Function.update_self, hs2_eq]
    have hsL_3 : sL.data 3 = 0 := by rw [hdL, Function.update_of_ne (by decide), hframe.dataZero3]
    by_cases hs2_pos : 0 < augS w₂
    · have hcondS : (Cond.scalarLT 3 13).test sL = true := by
        simp [Cond.test, hsL_3, hsL_13, hs2_pos]
      obtain ⟨sA, eA, hdA, hi39_A, hoA⟩ := step_addrConst_lor 39 0 sL eL.safe_end
      have hsA_69 : sA.index 69 = s.index 69 := by rw [hoA 69 (by decide), hiL]
      have hsA_15 : sA.index 15 = d := by rw [hoA 15 (by decide), hiL, hframe.idxD]
      obtain ⟨sCp, kCp, hkCp, eCp, hcp, hrestCp, hoCp⟩ :=
        copyStrided2_false_disjoint_correct (srcReg := 39) (dstReg := 69) (countReg := 15)
          (by decide) (by decide) (by decide) sA
          (fun a _ b _ => by rw [hi39_A, hsA_69, hframe.idxW1Odd]; omega)
          (fun a _ => by rw [hi39_A]; omega)
          (fun a _ => by rw [hsA_69, hframe.idxW1Odd]; omega) eA.safe_end
      rw [hsA_15] at hkCp
      rw [hi39_A] at hcp
      rw [hsA_69, hsA_15] at hcp hrestCp
      have hw2_P (c : Fin ((d + 1) + k)) : P_call3 (w₂ c) := by
        change P_call3 (s_end.data (0 + c.val))
        rw [Nat.zero_add, ← heven_data c.val]
        exact hframe.allData (2 * c.val)
      obtain ⟨t, kSc, hkSc, eSc, hi81, hvecSc⟩ :=
        exportScaledOddAndMark0_correct (Or.inl rfl) (augY w₂) (augS w₂) sCp eCp.safe_end
          (by rw [hoCp 15 (by decide) (by decide) (by decide), hsA_15])
          (by rw [hoCp 69 (by decide) (by decide) (by decide), hsA_69, hframe.idxW1Odd]; omega)
          (by rw [hoCp 73 (by decide) (by decide) (by decide), hoA 73 (by decide), hiL,
            hframe.idxOutOdd]; omega)
          (by rw [hoCp 69 (by decide) (by decide) (by decide),
            hoCp 73 (by decide) (by decide) (by decide), hsA_69, hoA 73 (by decide), hiL,
            hframe.idxW1Odd, hframe.idxOutOdd]; omega)
          (by rw [hoCp 73 (by decide) (by decide) (by decide), hoA 73 (by decide), hiL,
            hframe.idxOutOdd]; omega)
          (fun j hj => by
            rw [hoCp 69 (by decide) (by decide) (by decide), hsA_69, hcp j hj,
              Nat.zero_add, hdA, hdL, Function.update_of_ne (by omega), heven_data j]
            simp [w₂, augY, readVector])
          (by rw [hrestCp 13 (by decide) (fun j _ => by rw [hframe.idxW1Odd]; omega), hdA, hsL_13])
          hs2_pos.ne'
          (fun j => hdiv3_out _ _ (hw2_P _) (hw2_P _))
      have heval : Block.Eval (Memory.AllData P_out) postCall3 s _ t :=
        Block.Eval.branchFalse hcond0
          (Block.Eval.branchTrue hcond1 (eL.seq (Block.Eval.branchTrue hcondS (eA.seq (eCp.seq eSc)))))
      obtain ⟨hw2_slice, hw2_u, hw2_eqS⟩ := (lorBdry_feasible_iff A b F f₀ h h₀ (augU wStar) w₂).mp hfeas1
      have hnorm2 : lorentzSliceNormSq F f₀ (augY w₂) (augS w₂) ≤ 1 := by
        unfold lorentzSliceNormSq
        rw [← hw2_u, hw2_eqS, hStar_u]
        exact le_of_eq heq1
      refine ⟨t, _, by unfold polyBound; rw [pow_one]; omega, heval, Or.inl ⟨hi81, ?_⟩⟩
      rw [hvecSc]
      exact lorentz_witness_of_pos_s_le_one hw2_slice hs2_pos hnorm2
    · have hcondS : (Cond.scalarLT 3 13).test sL = false := by
        simp [Cond.test, hsL_3, hsL_13, hs2_pos]
      obtain ⟨t, eEnd, _, hi81, _⟩ := step_addrConst_lor 81 1 sL eL.safe_end
      have heval : Block.Eval (Memory.AllData P_out) postCall3 s _ t :=
        Block.Eval.branchFalse hcond0
          (Block.Eval.branchTrue hcond1 (eL.seq (Block.Eval.branchFalse hcondS eEnd)))
      have hno_bdry :
          ∀ w, LPFeasible (lorBdryMatrix A b F f₀ h h₀)
            (lorBdryRHS (F *ᵥ augY wStar + augS wStar • f₀)) w → augS w ≤ 0 := by
        rw [← hStar_u]
        exact lpOpt_no_pos_augS_of_tag1 hy0 hMy hcx hby hs2_pos
      exact ⟨t, _, by unfold polyBound; rw [pow_one]; omega, heval,
        Or.inr ⟨hi81, lorentz_infeasible_of_no_zero_vStar_eq_one_no_pos_bdry
          hno_zero hStar_slice hStar_min heq1 hno_bdry⟩⟩
  · -- tag = 2: unbounded s on boundary system -> w₂ = w₀ + v has s₂ > 0
    have htag2 : tag = 2 := Option.some.inj (htag_out.symm.trans hout2)
    subst htag2
    have hcond0 : (Cond.addrLT 79 83).test s = false := by
      simp [Cond.test, h79, hframe.idxOne]
    have hcond1 : (Cond.addrLT 79 85).test s = false := by
      simp [Cond.test, h79, hframe.idxTwo]
    let w₀ := readVector s_end 0 ((d + 1) + k)
    let v := readVector s_end ((d + 1) + k) ((d + 1) + k)
    obtain ⟨hw2_feas, hs2_pos⟩ := lorBdry_ray_step hfeas2 hAv2 hcv2
    obtain ⟨sAdd, kAdd, hkAdd, eAdd, hfrAdd, hsavedY, _, hevAdd⟩ :=
      addEvenRayToOddBlock_correct (Or.inl rfl) s hfr_out hfr_out.idxD (by omega)
        (fun c _ => hadd3_out _ _ (hframe.allData (2 * c))
          (hframe.allData (2 * ((d + 1) + k) + 2 * c)))
    obtain ⟨sL1, eL1, hdL1, hiL1⟩ := step_load_lor 13 95 sAdd eAdd.safe_end
    have hsAdd_95 : sAdd.data (sAdd.index 95) = s.data (2 * d) := by
      rw [hfrAdd.idxEvenS, (hevAdd d).1]
    have hsL1_13 : sL1.data 13 = s.data (2 * d) := by
      rw [hdL1, Function.update_self, hsAdd_95]
    obtain ⟨sL2, eL2, hdL2, hiL2⟩ := step_load_lor 15 97 sL1 eL1.safe_end
    have hsL1_97 : sL1.data (sL1.index 97) = s.data (2 * ((d + 1) + k) + 2 * d) := by
      rw [hiL1, hfrAdd.idxEvenRayS, hdL1, Function.update_of_ne (by omega)]
      have hidx : 2 * ((d + 1) + k) + 2 * d = 2 * (((d + 1) + k) + d) := by omega
      rw [hidx, (hevAdd (((d + 1) + k) + d)).1]
    have hsL2_15 : sL2.data 15 = s.data (2 * ((d + 1) + k) + 2 * d) := by
      rw [hdL2, Function.update_self, hsL1_97]
    have hsL2_13 : sL2.data 13 = s.data (2 * d) := by
      rw [hdL2, Function.update_of_ne (by decide), hsL1_13]
    obtain ⟨sSum, eSum, hdSum, hiSum⟩ :=
      step_add_lor 13 13 15 sL2 eL2.safe_end
        (by rw [hsL2_13, hsL2_15]; exact hadd3_out _ _ (hframe.allData _) (hframe.allData _))
    have hsSum_idx : sSum.index = sAdd.index := hiSum.trans (hiL2.trans hiL1)
    have hsSum_13 : sSum.data 13 = augS (w₀ + v) := by
      rw [hdSum, Function.update_self, hsL2_13, hsL2_15, heven_data d]
      have hidx : 2 * ((d + 1) + k) + 2 * d = 2 * (((d + 1) + k) + d) := by omega
      rw [hidx, heven_data (((d + 1) + k) + d)]
      simp [w₀, v, augS, readVector]
    obtain ⟨t, kSc, hkSc, eSc, hi81, hvecSc⟩ :=
      exportScaledOddAndMark0_correct (Or.inl rfl) (augY (w₀ + v)) (augS (w₀ + v))
        sSum eSum.safe_end
        (by rw [hsSum_idx, hfrAdd.idxD])
        (by rw [hsSum_idx, hfrAdd.idxW1Odd]; omega)
        (by rw [hsSum_idx, hfrAdd.idxOutOdd]; omega)
        (by rw [hsSum_idx, hfrAdd.idxW1Odd, hfrAdd.idxOutOdd]; omega)
        (by rw [hsSum_idx, hfrAdd.idxOutOdd]; omega)
        (fun j hj => by
          rw [hsSum_idx, hdSum, Function.update_of_ne (by rw [hfrAdd.idxW1Odd]; omega),
            hdL2, Function.update_of_ne (by rw [hfrAdd.idxW1Odd]; omega),
            hdL1, Function.update_of_ne (by rw [hfrAdd.idxW1Odd]; omega),
            hsavedY j hj, heven_data j]
          have hidx : 2 * ((d + 1) + k) + 2 * j = 2 * (((d + 1) + k) + j) := by omega
          rw [hidx, heven_data (((d + 1) + k) + j)]
          simp [w₀, v, augY, readVector])
        hsSum_13 hs2_pos.ne'
        (fun j => by
          have hnum_eq : augY (w₀ + v) j =
              s_end.data j.val + s_end.data (((d + 1) + k) + j.val) := by
            simp [w₀, v, augY, readVector]
          have hden_eq : augS (w₀ + v) =
              s_end.data d + s_end.data (((d + 1) + k) + d) := by
            simp [w₀, v, augS, readVector]
          rw [hnum_eq, hden_eq]
          rw [← heven_data j.val, ← heven_data (((d + 1) + k) + j.val),
            ← heven_data d, ← heven_data (((d + 1) + k) + d)]
          exact hadd_div3_out _ _ _ _ (hframe.allData _) (hframe.allData _)
            (hframe.allData _) (hframe.allData _))
    have heval : Block.Eval (Memory.AllData P_out) postCall3 s _ t :=
      Block.Eval.branchFalse hcond0
        (Block.Eval.branchFalse hcond1 (eAdd.seq (eL1.seq (eL2.seq (eSum.seq eSc)))))
    obtain ⟨hw2_slice, hw2_u, hw2_eqS⟩ :=
      (lorBdry_feasible_iff A b F f₀ h h₀ (augU wStar) (w₀ + v)).mp hw2_feas
    have hnorm2 : lorentzSliceNormSq F f₀ (augY (w₀ + v)) (augS (w₀ + v)) ≤ 1 := by
      unfold lorentzSliceNormSq
      rw [← hw2_u, hw2_eqS, hStar_u]
      exact le_of_eq heq1
    refine ⟨t, _, by unfold polyBound; rw [pow_one]; omega, heval, Or.inl ⟨hi81, ?_⟩⟩
    rw [hvecSc]
    exact lorentz_witness_of_pos_s_le_one hw2_slice hs2_pos hnorm2

end LorentzPostCallStages

/-! ## Section 5: Complete 4-Call Single-Lorentz Compiler and Corollary 6.3 (`K`, `ℝ`, `ℚ`) -/

section SingleLorentzCompiler

/-- Three-way subroutine return dispatch table (`0 ↦ pc0`, `1 ↦ pc1`, `_ ↦ pc2`). -/
def ret3 (pc0 pc1 pc2 : Nat) : Nat → Nat
  | 0 => pc0
  | 1 => pc1
  | _ => pc2

/-- Five-instruction stub capturing a 3-way subroutine halt tag (`0, 1, 2`) into `index[79]` and
landing at `pcT0 + 5`. -/
def tagCaptureStub (pcT0 : Nat) : Program :=
  [.addrConst 79 0, .jump (pcT0 + 5),
   .addrConst 79 1, .jump (pcT0 + 5),
   .addrConst 79 2]

/-- Six-instruction stage exit/continuation stub reading `index[81]` (`0 ↦ halt 0`, `1 ↦ halt 1`,
`2 ↦ fall through to pcDisp + 6`). -/
def statusExitStub (pcDisp : Nat) : Program :=
  [.addrConst 83 1,
   .branchAddrLT 81 83 (pcDisp + 2) (pcDisp + 3),
   .halt 0,
   .addrConst 85 2,
   .branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6),
   .halt 1]

/-- Complete stage segment: inlined subroutine `pSub`, tag capture into `index[79]`, stage block
`postBlk`, and status dispatch (`0 = halt 0`, `1 = halt 1`, `2 = next stage`). -/
def stageSegment (pSub : Program) (postBlk : Block) (pcCall : Nat) : Program :=
  let subLen := (pSub.map Call.width).sum
  let pcT0 := pcCall + subLen
  let pcPost := pcT0 + 5
  let pcDisp := pcPost + postBlk.size
  Call.subroutine pSub pcCall (ret3 pcT0 (pcT0 + 2) (pcT0 + 4)) ++
    (tagCaptureStub pcT0 ++ (postBlk.compile pcPost ++ statusExitStub pcDisp))

@[simp] theorem stageSegment_length (pSub : Program) (postBlk : Block) (pcCall : Nat) :
    (stageSegment pSub postBlk pcCall).length =
      (pSub.map Call.width).sum + 5 + postBlk.size + 6 := by
  simp [stageSegment, tagCaptureStub, statusExitStub, Call.subroutine_length]
  omega

private theorem codeAt_stageSegment {prog pSub : Program} {postBlk : Block} {pcCall : Nat}
    (h : CodeAt prog pcCall (stageSegment pSub postBlk pcCall)) :
    let subLen := (pSub.map Call.width).sum
    let pcT0 := pcCall + subLen
    let pcPost := pcT0 + 5
    let pcDisp := pcPost + postBlk.size
    CodeAt prog pcCall (Call.subroutine pSub pcCall (ret3 pcT0 (pcT0 + 2) (pcT0 + 4))) ∧
      CodeAt prog pcT0 (tagCaptureStub pcT0) ∧
      CodeAt prog pcPost (postBlk.compile pcPost) ∧
      CodeAt prog pcDisp (statusExitStub pcDisp) := by
  intro subLen pcT0 pcPost pcDisp
  unfold stageSegment at h
  have h1 := h.right
  rw [Call.subroutine_length] at h1
  have h2 := h1.right
  have hlen_tag : (tagCaptureStub pcT0).length = 5 := rfl
  rw [hlen_tag] at h2
  have h3 := h2.right
  rw [Block.length_compile] at h3
  exact ⟨h.left, h1.left, h2.left, h3⟩

private theorem tagCaptureStub_exec {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P_out : K → Prop} {prog : Program} {pcT0 tag : Nat}
    (hcode : CodeAt prog pcT0 (tagCaptureStub pcT0))
    (htag : tag = 0 ∨ tag = 1 ∨ tag = 2)
    (m : Memory K) (hs : m.AllData P_out) :
    ∃ k_tag, k_tag ≤ 2 ∧
      Execution prog (fun st => st.memory.AllData P_out)
        (m.atPC (ret3 pcT0 (pcT0 + 2) (pcT0 + 4) tag)) k_tag
        ((m.putIndex 79 tag).atPC (pcT0 + 5)) := by
  unfold tagCaptureStub at hcode
  have c1 : CodeAt prog (pcT0 + 1)
      ([.jump (pcT0 + 5), .addrConst 79 1, .jump (pcT0 + 5), .addrConst 79 2]) :=
    CodeAt.right (a := [.addrConst 79 0]) hcode
  have c2 : CodeAt prog (pcT0 + 2)
      ([.addrConst 79 1, .jump (pcT0 + 5), .addrConst 79 2]) := by
    simpa [Nat.add_assoc] using CodeAt.right (a := [.jump (pcT0 + 5)]) c1
  have c3 : CodeAt prog (pcT0 + 3) ([.jump (pcT0 + 5), .addrConst 79 2]) := by
    simpa [Nat.add_assoc] using CodeAt.right (a := [.addrConst 79 1]) c2
  have c4 : CodeAt prog (pcT0 + 4) ([.addrConst 79 2]) := by
    simpa [Nat.add_assoc] using CodeAt.right (a := [.jump (pcT0 + 5)]) c3
  have i0 := hcode.head
  have i1 := c1.head
  have i2 := c2.head
  have i3 := c3.head
  have i4 := c4.head
  rcases htag with rfl | rfl | rfl
  · have e1 : Execution prog (fun st => st.memory.AllData P_out)
        (m.atPC pcT0) 1 ((m.putIndex 79 0).atPC (pcT0 + 1)) :=
      Execution.one hs (by simp [step, Memory.atPC, State.putIndex, Memory.putIndex, i0, execInstr]) hs
    have e2 : Execution prog (fun st => st.memory.AllData P_out)
        ((m.putIndex 79 0).atPC (pcT0 + 1)) 1 ((m.putIndex 79 0).atPC (pcT0 + 5)) :=
      Execution.one hs (by simp [step, Memory.atPC, i1, execInstr]) hs
    exact ⟨2, le_rfl, e1.append e2⟩
  · have e1 : Execution prog (fun st => st.memory.AllData P_out)
        (m.atPC (pcT0 + 2)) 1 ((m.putIndex 79 1).atPC (pcT0 + 3)) :=
      Execution.one hs (by simp [step, Memory.atPC, State.putIndex, Memory.putIndex, i2, execInstr]) hs
    have e2 : Execution prog (fun st => st.memory.AllData P_out)
        ((m.putIndex 79 1).atPC (pcT0 + 3)) 1 ((m.putIndex 79 1).atPC (pcT0 + 5)) :=
      Execution.one hs (by simp [step, Memory.atPC, i3, execInstr]) hs
    exact ⟨2, le_rfl, e1.append e2⟩
  · have e1 : Execution prog (fun st => st.memory.AllData P_out)
        (m.atPC (pcT0 + 4)) 1 ((m.putIndex 79 2).atPC (pcT0 + 5)) :=
      Execution.one hs (by simp [step, Memory.atPC, State.putIndex, Memory.putIndex, i4, execInstr]) hs
    exact ⟨1, by decide, e1⟩

private theorem mem_putIndex_self {K : Type} (m : Memory K) (r v : Nat) (h : m.index r = v) :
    m.putIndex r v = m := by
  cases m
  simp only [Memory.putIndex, Memory.mk.injEq, true_and]
  funext x
  by_cases hx : x = r
  · subst hx; simpa [Function.update_self] using h.symm
  · simp [Function.update_of_ne hx]

private theorem statusExitStub_halt0 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P_out : K → Prop} {prog : Program} {pcDisp : Nat}
    (hcode : CodeAt prog pcDisp (statusExitStub pcDisp))
    (m : Memory K) (hs : m.AllData P_out) (h81 : m.index 81 = 0) :
    ∃ st_final : State K,
      Execution prog (fun st => st.memory.AllData P_out) (m.atPC pcDisp) 3 st_final ∧
      st_final.output = some 0 ∧ st_final.data = m.data := by
  unfold statusExitStub at hcode
  have c1 : CodeAt prog (pcDisp + 1)
      ([.branchAddrLT 81 83 (pcDisp + 2) (pcDisp + 3), .halt 0,
        .addrConst 85 2, .branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) :=
    CodeAt.right (a := [.addrConst 83 1]) hcode
  have c2 : CodeAt prog (pcDisp + 2)
      ([.halt 0, .addrConst 85 2, .branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) := by
    simpa [Nat.add_assoc] using
      CodeAt.right (a := [.branchAddrLT 81 83 (pcDisp + 2) (pcDisp + 3)]) c1
  have i0 := hcode.head
  have i1 := c1.head
  have i2 := c2.head
  let m1 := m.putIndex 83 1
  have e1 : Execution prog (fun st => st.memory.AllData P_out)
      (m.atPC pcDisp) 1 (m1.atPC (pcDisp + 1)) :=
    Execution.one hs (by simp [step, Memory.atPC, State.putIndex, Memory.putIndex, i0, execInstr, m1]) hs
  have hlt : m1.index 81 < m1.index 83 := by
    simp [m1, Memory.putIndex, h81]
  have e2 : Execution prog (fun st => st.memory.AllData P_out)
      (m1.atPC (pcDisp + 1)) 1 (m1.atPC (pcDisp + 2)) :=
    Execution.one hs (by simp [step, Memory.atPC, i1, execInstr, hlt]) hs
  have e3 : Execution prog (fun st => st.memory.AllData P_out)
      (m1.atPC (pcDisp + 2)) 1 ⟨pcDisp + 2, m1.data, m1.index, some 0⟩ :=
    Execution.halt_at i2 hs hs
  exact ⟨⟨pcDisp + 2, m1.data, m1.index, some 0⟩, (e1.append e2).append e3, rfl, rfl⟩

private theorem statusExitStub_halt1 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P_out : K → Prop} {prog : Program} {pcDisp : Nat}
    (hcode : CodeAt prog pcDisp (statusExitStub pcDisp))
    (m : Memory K) (hs : m.AllData P_out) (h81 : m.index 81 = 1) :
    ∃ st_final : State K,
      Execution prog (fun st => st.memory.AllData P_out) (m.atPC pcDisp) 5 st_final ∧
      st_final.output = some 1 ∧ st_final.data = m.data := by
  unfold statusExitStub at hcode
  have c1 : CodeAt prog (pcDisp + 1)
      ([.branchAddrLT 81 83 (pcDisp + 2) (pcDisp + 3), .halt 0,
        .addrConst 85 2, .branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) :=
    CodeAt.right (a := [.addrConst 83 1]) hcode
  have c2 : CodeAt prog (pcDisp + 2)
      ([.halt 0, .addrConst 85 2, .branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) := by
    simpa [Nat.add_assoc] using
      CodeAt.right (a := [.branchAddrLT 81 83 (pcDisp + 2) (pcDisp + 3)]) c1
  have c3 : CodeAt prog (pcDisp + 3)
      ([.addrConst 85 2, .branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) := by
    simpa [Nat.add_assoc] using CodeAt.right (a := [.halt 0]) c2
  have c4 : CodeAt prog (pcDisp + 4)
      ([.branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) := by
    simpa [Nat.add_assoc] using CodeAt.right (a := [.addrConst 85 2]) c3
  have c5 : CodeAt prog (pcDisp + 5) ([.halt 1]) := by
    simpa [Nat.add_assoc] using
      CodeAt.right (a := [.branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6)]) c4
  have i0 := hcode.head
  have i1 := c1.head
  have i3 := c3.head
  have i4 := c4.head
  have i5 := c5.head
  let m1 := m.putIndex 83 1
  let m2 := m1.putIndex 85 2
  have e1 : Execution prog (fun st => st.memory.AllData P_out)
      (m.atPC pcDisp) 1 (m1.atPC (pcDisp + 1)) :=
    Execution.one hs (by simp [step, Memory.atPC, State.putIndex, Memory.putIndex, i0, execInstr, m1]) hs
  have hnlt1 : ¬ m1.index 81 < m1.index 83 := by
    simp [m1, Memory.putIndex, h81]
  have e2 : Execution prog (fun st => st.memory.AllData P_out)
      (m1.atPC (pcDisp + 1)) 1 (m1.atPC (pcDisp + 3)) :=
    Execution.one hs (by simp [step, Memory.atPC, i1, execInstr, hnlt1]) hs
  have e3 : Execution prog (fun st => st.memory.AllData P_out)
      (m1.atPC (pcDisp + 3)) 1 (m2.atPC (pcDisp + 4)) :=
    Execution.one hs (by simp [step, Memory.atPC, State.putIndex, Memory.putIndex, i3, execInstr, m2]) hs
  have hlt2 : m2.index 81 < m2.index 85 := by
    simp [m2, m1, Memory.putIndex, h81]
  have e4 : Execution prog (fun st => st.memory.AllData P_out)
      (m2.atPC (pcDisp + 4)) 1 (m2.atPC (pcDisp + 5)) :=
    Execution.one hs (by simp [step, Memory.atPC, i4, execInstr, hlt2]) hs
  have e5 : Execution prog (fun st => st.memory.AllData P_out)
      (m2.atPC (pcDisp + 5)) 1 ⟨pcDisp + 5, m2.data, m2.index, some 1⟩ :=
    Execution.halt_at i5 hs hs
  exact ⟨⟨pcDisp + 5, m2.data, m2.index, some 1⟩,
    (((e1.append e2).append e3).append e4).append e5, rfl, rfl⟩

private theorem statusExitStub_cont2 {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P_out : K → Prop} {prog : Program} {pcDisp : Nat}
    (hcode : CodeAt prog pcDisp (statusExitStub pcDisp))
    (m : Memory K) (hs : m.AllData P_out)
    (h81 : m.index 81 = 2) (h83 : m.index 83 = 1) (h85 : m.index 85 = 2) :
    Execution prog (fun st => st.memory.AllData P_out) (m.atPC pcDisp) 4 (m.atPC (pcDisp + 6)) := by
  unfold statusExitStub at hcode
  have c1 : CodeAt prog (pcDisp + 1)
      ([.branchAddrLT 81 83 (pcDisp + 2) (pcDisp + 3), .halt 0,
        .addrConst 85 2, .branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) :=
    CodeAt.right (a := [.addrConst 83 1]) hcode
  have c2 : CodeAt prog (pcDisp + 2)
      ([.halt 0, .addrConst 85 2, .branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) := by
    simpa [Nat.add_assoc] using
      CodeAt.right (a := [.branchAddrLT 81 83 (pcDisp + 2) (pcDisp + 3)]) c1
  have c3 : CodeAt prog (pcDisp + 3)
      ([.addrConst 85 2, .branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) := by
    simpa [Nat.add_assoc] using CodeAt.right (a := [.halt 0]) c2
  have c4 : CodeAt prog (pcDisp + 4)
      ([.branchAddrLT 81 85 (pcDisp + 5) (pcDisp + 6), .halt 1]) := by
    simpa [Nat.add_assoc] using CodeAt.right (a := [.addrConst 85 2]) c3
  have i0 := hcode.head
  have i1 := c1.head
  have i3 := c3.head
  have i4 := c4.head
  have hm83 : m.putIndex 83 1 = m := mem_putIndex_self m 83 1 h83
  have hm85 : m.putIndex 85 2 = m := mem_putIndex_self m 85 2 h85
  have e1 : Execution prog (fun st => st.memory.AllData P_out)
      (m.atPC pcDisp) 1 (m.atPC (pcDisp + 1)) := by
    have hstep : step prog (m.atPC pcDisp) = some ((m.putIndex 83 1).atPC (pcDisp + 1)) := by
      simp [step, Memory.atPC, State.putIndex, Memory.putIndex, i0, execInstr]
    rw [hm83] at hstep
    exact Execution.one hs hstep hs
  have hnlt1 : ¬ m.index 81 < m.index 83 := by omega
  have e2 : Execution prog (fun st => st.memory.AllData P_out)
      (m.atPC (pcDisp + 1)) 1 (m.atPC (pcDisp + 3)) :=
    Execution.one hs (by simp [step, Memory.atPC, i1, execInstr, hnlt1]) hs
  have e3 : Execution prog (fun st => st.memory.AllData P_out)
      (m.atPC (pcDisp + 3)) 1 (m.atPC (pcDisp + 4)) := by
    have hstep : step prog (m.atPC (pcDisp + 3)) = some ((m.putIndex 85 2).atPC (pcDisp + 4)) := by
      simp [step, Memory.atPC, State.putIndex, Memory.putIndex, i3, execInstr]
    rw [hm85] at hstep
    exact Execution.one hs hstep hs
  have hnlt2 : ¬ m.index 81 < m.index 85 := by omega
  have e4 : Execution prog (fun st => st.memory.AllData P_out)
      (m.atPC (pcDisp + 4)) 1 (m.atPC (pcDisp + 6)) :=
    Execution.one hs (by simp [step, Memory.atPC, i4, execInstr, hnlt2]) hs
  exact ((e1.append e2).append e3).append e4

/-- Generic subroutine simulation + tag capture for one `stageSegment` in `compileSingleLorentz`. -/
private theorem stageSegment_call_and_tag {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {P_frame P_sub P_out : K → Prop}
    {m k d M_dim D_dim pcCall cSub eSub k_sub : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {F : Matrix (Fin k) (Fin d) K} {f₀ : Fin k → K} {h : Fin d → K} {h₀ : K}
    {prog pSub : Program} {postBlk : Block}
    {tape : List K} {tr_sub : Fin (k_sub + 1) → State K}
    (hframe_sub : ∀ x, P_frame x → P_sub x)
    (hsub_out : ∀ x, P_sub x → P_out x)
    (hcode : CodeAt prog pcCall (stageSegment pSub postBlk pcCall))
    (htape : tape.length ≤ 50 * ((m + k) + (d + 1)) ^ 2)
    (hdim : M_dim + D_dim + 1 ≤ 5 * ((m + k) + (d + 1)))
    (htrace : Trace pSub (start [M_dim, D_dim] tape) k_sub tr_sub)
    (hk_sub : k_sub ≤ polyBound cSub eSub (M_dim + D_dim))
    (hbits_sub : ∀ i, (tr_sub i).memory.AllData P_sub)
    {tag : Nat} (htag_out : (tr_sub (Fin.last k_sub)).output = some tag)
    (htag_val : tag = 0 ∨ tag = 1 ∨ tag = 2)
    (t_call : Memory K) (hfr_call : LorFrameState A b F f₀ h h₀ P_frame t_call)
    (hpack_call : Call.pack (start [M_dim, D_dim] tape).memory (Call.oddFrame t_call) = t_call) :
    let subLen := (pSub.map Call.width).sum
    let pcT0 := pcCall + subLen
    let pcPost := pcT0 + 5
    let pcDisp := pcPost + postBlk.size
    let s_end := tr_sub (Fin.last k_sub)
    ∃ m_tagged l_call,
      l_call ≤ 2 * k_sub + 2 ∧
      Execution prog (fun st => st.memory.AllData P_out)
        (t_call.atPC pcCall) l_call (m_tagged.atPC pcPost) ∧
      CodeAt prog pcPost (postBlk.compile pcPost) ∧
      CodeAt prog pcDisp (statusExitStub pcDisp) ∧
      LorFrameState A b F f₀ h h₀ P_sub m_tagged ∧
      (∀ i, m_tagged.data (2 * i) = s_end.data i) ∧
      (∀ u, m_tagged.data (2 * u + 1) = t_call.data (2 * u + 1)) ∧
      (∀ i, lorClearCoef pSub cSub eSub * ((m + k) + (d + 1)) ^ lorClearExp eSub ≤ i →
        m_tagged.data (2 * i) = 0 ∧ m_tagged.index (2 * i) = 0) ∧
      m_tagged.index 79 = tag := by
  intro subLen pcT0 pcPost pcDisp s_end
  obtain ⟨hcode_sub, hcode_tag, hcode_post, hcode_disp⟩ := codeAt_stageSegment hcode
  let f := Call.oddFrame t_call
  have hf_sub : f.AllData P_sub := fun j => hframe_sub _ (hfr_call.allData (2 * j + 1))
  have hexec_virt : Execution pSub
      (fun st => (fun d_fn => ∀ j, P_sub (d_fn j)) (Call.pack st.memory f).data)
      (start [M_dim, D_dim] tape) k_sub s_end :=
    Execution.of_trace htrace (fun i => Call.pack_allData _ f (hbits_sub i) hf_sub)
  obtain ⟨l_sub, hl_sub, hexec_sub_raw⟩ :=
    Call.simulate_execution (good := fun d_fn => ∀ j, P_sub (d_fn j)) hcode_sub hexec_virt
  have himg_start :
      Call.image f (ret3 pcT0 (pcT0 + 2) (pcT0 + 4)) (Layout.addr pSub Call.width pcCall)
        (start [M_dim, D_dim] tape) = t_call.atPC pcCall := by
    change (Call.pack (start [M_dim, D_dim] tape).memory f).atPC
      (Layout.addr pSub Call.width pcCall 0) = t_call.atPC pcCall
    rw [Layout.addr_zero, hpack_call]
  rw [himg_start] at hexec_sub_raw
  let m_ret := Call.pack s_end.memory f
  have himg_end :
      Call.image f (ret3 pcT0 (pcT0 + 2) (pcT0 + 4)) (Layout.addr pSub Call.width pcCall) s_end =
        m_ret.atPC (ret3 pcT0 (pcT0 + 2) (pcT0 + 4) tag) := by
    simp [Call.image, Call.position, s_end, htag_out, m_ret]
  rw [himg_end] at hexec_sub_raw
  have hexec_sub : Execution prog (fun st => st.memory.AllData P_out)
      (t_call.atPC pcCall) l_sub (m_ret.atPC (ret3 pcT0 (pcT0 + 2) (pcT0 + 4) tag)) :=
    hexec_sub_raw.weaken (fun _ h j => hsub_out _ (h j))
  have hm_ret_sub : m_ret.AllData P_sub :=
    Call.pack_allData s_end.memory f (hbits_sub (Fin.last k_sub)) hf_sub
  have hm_ret_out : m_ret.AllData P_out := fun j => hsub_out _ (hm_ret_sub j)
  obtain ⟨k_tag, hk_tag, hexec_tag⟩ := tagCaptureStub_exec hcode_tag htag_val m_ret hm_ret_out
  let m_tagged := m_ret.putIndex 79 tag
  have hfr_sub_call : LorFrameState A b F f₀ h h₀ P_sub t_call :=
    LorFrameState.preserve hfr_call (fun j => hframe_sub _ (hfr_call.allData j))
      hfr_call.dataZero3 hfr_call.indexZero3 (fun _ _ => rfl) (fun _ _ _ _ => rfl)
  have hfr_tagged : LorFrameState A b F f₀ h h₀ P_sub m_tagged :=
    LorFrameState.preserve hfr_sub_call hm_ret_sub
      (by
        change (Call.pack s_end.memory f).data (2 * 1 + 1) = 0
        rw [Call.data_odd]; exact hfr_call.dataZero3)
      (by
        simp only [m_tagged, Memory.putIndex, show (3 : Nat) ≠ 79 by decide, ne_eq,
          not_false_eq_true, Function.update_of_ne]
        change (Call.pack s_end.memory f).index (2 * 1 + 1) = 0
        rw [Call.index_odd]; exact hfr_call.indexZero3)
      (fun j _ => by
        let u := (m * d + m + k * d + k + d + 1) + 15 + j
        have hdecomp : (2 * (m * d + m + k * d + k + d + 1) + 31) + 2 * j = 2 * u + 1 := by
          dsimp [u]; omega
        rw [hdecomp]
        change (Call.pack s_end.memory f).data (2 * u + 1) = t_call.data (2 * u + 1)
        rw [Call.data_odd]; rfl)
      (fun r hodd _ hns => by
        have hr79 : r ≠ 79 := by rintro rfl; exact hns (by decide)
        simp only [m_tagged, Memory.putIndex, ne_eq, hr79, not_false_eq_true,
          Function.update_of_ne]
        have hdecomp : 2 * (r / 2) + 1 = r := by omega
        rw [← hdecomp]
        change (Call.pack s_end.memory f).index (2 * (r / 2) + 1) = t_call.index (2 * (r / 2) + 1)
        rw [Call.index_odd]; rfl)
  have hfar := fun (i : Nat)
      (hi : lorClearCoef pSub cSub eSub * ((m + k) + (d + 1)) ^ lorClearExp eSub ≤ i) =>
    lor_even_zero_above_clearBound htape hdim htrace hk_sub f (i := i) hi
  refine ⟨m_tagged, l_sub + k_tag, by omega, hexec_sub.append hexec_tag,
    hcode_post, hcode_disp, hfr_tagged,
    fun i => by change (Call.pack s_end.memory f).data (2 * i) = s_end.data i; rw [Call.data_even]; rfl,
    fun u => by
      change (Call.pack s_end.memory f).data (2 * u + 1) = t_call.data (2 * u + 1)
      rw [Call.data_odd]; rfl,
    fun i hi => by
      obtain ⟨hfd, hfi⟩ := hfar i hi
      exact ⟨hfd, by
        simp only [m_tagged, Memory.putIndex, show 2 * i ≠ 79 by omega, ne_eq,
          not_false_eq_true, Function.update_of_ne]
        exact hfi⟩,
    by simp [m_tagged]⟩

/-- Uniform Single-Lorentz / Second-Order Cone Feasibility RAM Compiler (`Corollary 6.3`):
inlines 1 call to `pLP` (`lorZero`), 1 call to `pOpt` (`lorAugOpt`), 1 call to `pAVI` (`lorAugQP`),
and 1 call to `pOpt` (`lorBdryOpt`). -/
def compileSingleLorentz
    (pLP : Program) (cLP eLP : Nat)
    (pOpt : Program) (cOpt eOpt : Nat)
    (pAVI : Program) (cAVI eAVI : Nat) : Program :=
  let pre0 := Block.seq initLorFrameBlock assembleLorCall0
  let p0 := postCall0 pLP cLP eLP
  let p1 := postCall1 pOpt cOpt eOpt
  let p2 := postCall2 pAVI cAVI eAVI
  let p3 := postCall3
  let pcCall0 := pre0.size
  let seg0 := stageSegment pLP p0 pcCall0
  let pcCall1 := pcCall0 + seg0.length
  let seg1 := stageSegment pOpt p1 pcCall1
  let pcCall2 := pcCall1 + seg1.length
  let seg2 := stageSegment pAVI p2 pcCall2
  let pcCall3 := pcCall2 + seg2.length
  let seg3 := stageSegment pOpt p3 pcCall3
  pre0.compile 0 ++ (seg0 ++ (seg1 ++ (seg2 ++ (seg3 ++ [.halt 1]))))

/-- Total step-bound polynomial exponent for `compileSingleLorentz`. -/
def singleLorStepExp (eLP eOpt eAVI : Nat) : Nat :=
  max (max (lorClearExp eLP + 1) (lorClearExp eOpt + 1))
    (max (lorClearExp eAVI + 1) 4)

/-- Total step-bound polynomial coefficient for `compileSingleLorentz`. -/
def singleLorStepCoef
    (pLP : Program) (cLP eLP : Nat)
    (pOpt : Program) (cOpt eOpt : Nat)
    (pAVI : Program) (cAVI eAVI : Nat) : Nat :=
  2 * (cLP * 5 ^ eLP) + 4 * (cOpt * 5 ^ eOpt) + 2 * (cAVI * 5 ^ eAVI) +
    lorResetBoundCoef pLP cLP eLP + lorResetBoundCoef pOpt cOpt eOpt +
    lorResetBoundCoef pAVI cAVI eAVI + 110000

private theorem mul_pow_le_singleLorStepExp {c S eLP eOpt eAVI p : Nat} (hS : 1 ≤ S)
    (hp : p ≤ singleLorStepExp eLP eOpt eAVI) :
    c * S ^ p ≤ c * S ^ singleLorStepExp eLP eOpt eAVI :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right hS hp)

private theorem singleLorStepCoef_expand
    (pLP : Program) (cLP eLP : Nat)
    (pOpt : Program) (cOpt eOpt : Nat)
    (pAVI : Program) (cAVI eAVI : Nat) (m k d : Nat) :
    polyBound (singleLorStepCoef pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI)
      (singleLorStepExp eLP eOpt eAVI) (m + k + d) =
      (2 * (cLP * 5 ^ eLP)) * ((m + k + d) + 1) ^ singleLorStepExp eLP eOpt eAVI +
      (2 * (cOpt * 5 ^ eOpt)) * ((m + k + d) + 1) ^ singleLorStepExp eLP eOpt eAVI +
      (2 * (cOpt * 5 ^ eOpt)) * ((m + k + d) + 1) ^ singleLorStepExp eLP eOpt eAVI +
      (2 * (cAVI * 5 ^ eAVI)) * ((m + k + d) + 1) ^ singleLorStepExp eLP eOpt eAVI +
      lorResetBoundCoef pLP cLP eLP * ((m + k + d) + 1) ^ singleLorStepExp eLP eOpt eAVI +
      lorResetBoundCoef pOpt cOpt eOpt * ((m + k + d) + 1) ^ singleLorStepExp eLP eOpt eAVI +
      lorResetBoundCoef pAVI cAVI eAVI * ((m + k + d) + 1) ^ singleLorStepExp eLP eOpt eAVI +
      110000 * ((m + k + d) + 1) ^ singleLorStepExp eLP eOpt eAVI := by
  unfold polyBound singleLorStepCoef
  ring

private theorem sub_steps_le_singleLor {cSub eSub M_dim D_dim S E_tot k_sub : Nat}
    (hS1 : 1 ≤ S) (hdim : M_dim + D_dim + 1 ≤ 5 * S)
    (he : eSub ≤ E_tot) (hk : k_sub ≤ polyBound cSub eSub (M_dim + D_dim)) :
    2 * k_sub ≤ (2 * (cSub * 5 ^ eSub)) * S ^ E_tot := by
  have h1 : k_sub ≤ (cSub * 5 ^ eSub) * S ^ eSub := by
    calc
      k_sub ≤ cSub * (M_dim + D_dim + 1) ^ eSub := hk
      _ ≤ cSub * (5 * S) ^ eSub := Nat.mul_le_mul_left cSub (Nat.pow_le_pow_left hdim eSub)
      _ = (cSub * 5 ^ eSub) * S ^ eSub := by rw [Nat.mul_pow, Nat.mul_assoc]
  have h2 : (cSub * 5 ^ eSub) * S ^ eSub ≤ (cSub * 5 ^ eSub) * S ^ E_tot :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hS1 he)
  calc
    2 * k_sub ≤ 2 * ((cSub * 5 ^ eSub) * S ^ E_tot) := Nat.mul_le_mul_left 2 (h1.trans h2)
    _ = (2 * (cSub * 5 ^ eSub)) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm

private theorem tag_of_lpFeasibilityOutput {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m' d' : Nat}
    {M : Matrix (Fin m') (Fin d') K} {rhs : Fin m' → K} {st : State K}
    (h : LPFeasibilityOutput M rhs st) :
    ∃ tag, st.output = some tag ∧ (tag = 0 ∨ tag = 1 ∨ tag = 2) := by
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩
  · exact ⟨0, h0, Or.inl rfl⟩
  · exact ⟨1, h1, Or.inr (Or.inl rfl)⟩

private theorem tag_of_lpOptimizationOutput {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m' d' : Nat}
    {M : Matrix (Fin m') (Fin d') K} {rhs : Fin m' → K} {obj : Fin d' → K} {st : State K}
    (h : LPOptimizationOutput M rhs obj st) :
    ∃ tag, st.output = some tag ∧ (tag = 0 ∨ tag = 1 ∨ tag = 2) := by
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
  · exact ⟨0, h0, Or.inl rfl⟩
  · exact ⟨1, h1, Or.inr (Or.inl rfl)⟩
  · exact ⟨2, h2, Or.inr (Or.inr rfl)⟩

private theorem tag_of_affineVIOutput {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m' d' : Nat}
    {M : Matrix (Fin m') (Fin d') K} {rhs : Fin m' → K}
    {G : Matrix (Fin d') (Fin d') K} {c : Fin d' → K} {st : State K}
    (h : AffineVIOutput M rhs G c st) :
    ∃ tag, st.output = some tag ∧ (tag = 0 ∨ tag = 1 ∨ tag = 2) := by
  rcases h with ⟨h0, _⟩ | ⟨h1, _⟩
  · exact ⟨0, h0, Or.inl rfl⟩
  · exact ⟨1, h1, Or.inr (Or.inl rfl)⟩

/-- Parametric end-to-end execution trace theorem for `compileSingleLorentz` over any ordered field
`K` with two-tier intermediate scalar bounds `P_012 ⊆ P_w1 ⊆ P_call3 ⊆ P_out`. -/
theorem compileSingleLorentz_trace {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P_012 P_w1 P_call3 P_out : K → Prop} {m k d : Nat}
    (pLP : Program) (cLP eLP : Nat)
    (pOpt : Program) (cOpt eOpt : Nat)
    (pAVI : Program) (cAVI eAVI : Nat)
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K)
    (hP012 : LorTapeClosed P_012)
    (hPw1 : LorTapeClosed P_w1)
    (hs₀ : (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)).memory.AllData P_012)
    (h012_w1 : ∀ x, P_012 x → P_w1 x)
    (hw1_call3 : ∀ x, P_w1 x → P_call3 x)
    (hcall3_out : ∀ x, P_call3 x → P_out x)
    (hadd012_w1 : ∀ x y, P_012 x → P_012 y → P_w1 (x + y))
    (hsq_w1_out : ∀ x, P_w1 x → P_out (x * x))
    (hpart_norm_out : ∀ (u : Fin k → K), (∀ i, P_w1 (u i)) →
      ∀ (j : Nat) (hj : j ≤ k),
        P_out (∑ t : Fin j,
          u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩))
    (hdiv_w1_out : ∀ x y, P_w1 x → P_w1 y → P_out (x / y))
    (hinterp_out : ∀ (wS w₁ : Fin ((d + 1) + k) → K),
      (∀ c, P_w1 (wS c)) → (∀ c, P_w1 (w₁ c)) →
      InterpScalarClosed P_out (augY wS) (augY w₁) (augS wS) (augS w₁)
        (augU wS ⬝ᵥ augU wS) (augU w₁ ⬝ᵥ augU w₁))
    (hadd3_out : ∀ x y, P_call3 x → P_call3 y → P_out (x + y))
    (hdiv3_out : ∀ x y, P_call3 x → P_call3 y → P_out (x / y))
    (hadd_div3_out : ∀ x₁ x₂ y₁ y₂,
      P_call3 x₁ → P_call3 x₂ → P_call3 y₁ → P_call3 y₂ → P_out ((x₁ + x₂) / (y₁ + y₂)))
    (hCall0 : ∃ (k₀ : Nat) (tr₀ : Fin (k₀ + 1) → State K),
      Trace pLP (start [(m + (k + k)) + 2, d]
        (lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀))) k₀ tr₀ ∧
      k₀ ≤ polyBound cLP eLP (((m + (k + k)) + 2) + d) ∧
      (∀ i, (tr₀ i).memory.AllData P_012) ∧
      LPFeasibilityOutput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀) (tr₀ (Fin.last k₀)))
    (hCall1 : ∃ (k₁ : Nat) (tr₁ : Fin (k₁ + 1) → State K),
      Trace pOpt (start [(m + 3) + (k + k), (d + 1) + k]
        (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k))) k₁ tr₁ ∧
      k₁ ≤ polyBound cOpt eOpt (((m + 3) + (k + k)) + ((d + 1) + k)) ∧
      (∀ i, (tr₁ i).memory.AllData P_012) ∧
      LPOptimizationOutput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k)
        (tr₁ (Fin.last k₁)))
    (hCall2 : ∃ (k₂ : Nat) (tr₂ : Fin (k₂ + 1) → State K),
      Trace pAVI (start [(m + 3) + (k + k), (d + 1) + k]
        (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0)) k₂ tr₂ ∧
      k₂ ≤ polyBound cAVI eAVI (((m + 3) + (k + k)) + ((d + 1) + k)) ∧
      (∀ i, (tr₂ i).memory.AllData P_w1) ∧
      AffineVIOutput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0
        (tr₂ (Fin.last k₂)))
    (hCall3 : ∀ (wStar : Fin ((d + 1) + k) → K),
      (∀ c, P_w1 (wStar c)) →
      ∃ (k₃ : Nat) (tr₃ : Fin (k₃ + 1) → State K),
        Trace pOpt (start [((m + 3) + (k + k)) + (k + k), (d + 1) + k]
          (lpOptInput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (augU wStar)) (lorAugObj d k)))
          k₃ tr₃ ∧
        k₃ ≤ polyBound cOpt eOpt ((((m + 3) + (k + k)) + (k + k)) + ((d + 1) + k)) ∧
        (∀ i, (tr₃ i).memory.AllData P_call3) ∧
        LPOptimizationOutput (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (augU wStar))
          (lorAugObj d k) (tr₃ (Fin.last k₃))) :
    ∃ (k_tot : Nat) (trace_tot : Fin (k_tot + 1) → State K),
      Trace (compileSingleLorentz pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI)
        (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)) k_tot trace_tot ∧
      k_tot ≤ polyBound
        (singleLorStepCoef pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI)
        (singleLorStepExp eLP eOpt eAVI) (m + k + d) ∧
      (∀ i, (trace_tot i).memory.AllData P_out) ∧
      SingleLorentzDecisionOutput A b F f₀ h h₀ (trace_tot (Fin.last k_tot)) := by
  have hw1_out : ∀ x, P_w1 x → P_out x := fun x hx => hcall3_out x (hw1_call3 x hx)
  have h012_out : ∀ x, P_012 x → P_out x := fun x hx => hw1_out x (h012_w1 x hx)
  let prog := compileSingleLorentz pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI
  let pre0 := Block.seq initLorFrameBlock assembleLorCall0
  let p0 := postCall0 pLP cLP eLP
  let p1 := postCall1 pOpt cOpt eOpt
  let p2 := postCall2 pAVI cAVI eAVI
  let p3 := postCall3
  let pcCall0 := pre0.size
  let seg0 := stageSegment pLP p0 pcCall0
  let pcCall1 := pcCall0 + seg0.length
  let seg1 := stageSegment pOpt p1 pcCall1
  let pcCall2 := pcCall1 + seg1.length
  let seg2 := stageSegment pAVI p2 pcCall2
  let pcCall3 := pcCall2 + seg2.length
  let seg3 := stageSegment pOpt p3 pcCall3
  let S := (m + k + d) + 1
  let E_tot := singleLorStepExp eLP eOpt eAVI
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS2 : S ≤ S ^ 2 := by rw [pow_two]; nlinarith only [hS1]
  have hSE_pos : 1 ≤ S ^ E_tot := Nat.one_le_pow E_tot S hS1
  have he1 : 1 ≤ E_tot :=
    le_trans (by decide : 1 ≤ 4) (le_trans (le_max_right _ 4) (le_max_right _ _))
  have he2 : 2 ≤ E_tot :=
    le_trans (by decide : 2 ≤ 4) (le_trans (le_max_right _ 4) (le_max_right _ _))
  have he4 : 4 ≤ E_tot := le_trans (le_max_right _ 4) (le_max_right _ _)
  have heRst0 : max (lorClearExp eLP + 1) 4 ≤ E_tot :=
    max_le (le_trans (le_max_left _ _) (le_max_left _ _)) he4
  have heRst1 : max (lorClearExp eOpt + 1) 4 ≤ E_tot :=
    max_le (le_trans (le_max_right _ _) (le_max_left _ _)) he4
  have heRst2 : max (lorClearExp eAVI + 1) 4 ≤ E_tot :=
    max_le (le_trans (le_max_left _ 4) (le_max_right _ _)) he4
  have heLP : eLP ≤ E_tot :=
    le_trans (le_max_left eLP 2) (le_trans (Nat.le_succ _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have heOpt : eOpt ≤ E_tot :=
    le_trans (le_max_left eOpt 2) (le_trans (Nat.le_succ _) (le_trans (le_max_right _ _) (le_max_left _ _)))
  have heAVI : eAVI ≤ E_tot :=
    le_trans (le_max_left eAVI 2) (le_trans (Nat.le_succ _) (le_trans (le_max_left _ 4) (le_max_right _ _)))
  -- Split CodeAt prog into pre0, seg0, seg1, seg2, seg3
  have hwhole : CodeAt prog 0
      (pre0.compile 0 ++ (seg0 ++ (seg1 ++ (seg2 ++ (seg3 ++ [.halt 1]))))) :=
    CodeAt.whole prog
  have hcode_pre0 : CodeAt prog 0 (pre0.compile 0) := hwhole.left
  have hr0 := hwhole.right
  rw [Nat.zero_add, Block.length_compile] at hr0
  have hcode_seg0 : CodeAt prog pcCall0 seg0 := hr0.left
  have hr1 := hr0.right
  have hcode_seg1 : CodeAt prog pcCall1 seg1 := hr1.left
  have hr2 := hr1.right
  have hcode_seg2 : CodeAt prog pcCall2 seg2 := hr2.left
  have hr3 := hr2.right
  have hcode_seg3 : CodeAt prog pcCall3 seg3 := hr3.left
  -- Stage 0 preamble: initLorFrameBlock + assembleLorCall0
  obtain ⟨t_init, k_init, hk_init, e_init, hfr_init, hev_init⟩ :=
    initLorFrameBlock_correct A b F f₀ h h₀ hP012.zero hs₀
  obtain ⟨t_call0, k_asm0, hk_asm0, e_asm0, hfr_call0, hpack_call0, _⟩ :=
    assembleLorCall0_correct hP012 t_init hfr_init hev_init
  have hexec_pre0 : Execution prog (fun st => st.memory.AllData P_out)
      (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)) (k_init + k_asm0)
      (t_call0.atPC pcCall0) := by
    have h0 : (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)).memory.atPC 0 =
        start [m, k, d] (singleLorentzInput A b F f₀ h h₀) := rfl
    have hc := (e_init.seq e_asm0).compile_correct hcode_pre0
    rw [h0, Nat.zero_add] at hc
    exact hc.weaken (fun _ h j => h012_out _ (h j))
  have hk_pre0_b : k_init + k_asm0 ≤ 25700 * S ^ E_tot := by
    have h1 : k_init ≤ 700 * S ^ E_tot := (hk_init : k_init ≤ 700 * S ^ 2).trans
      (mul_pow_le_singleLorStepExp hS1 he2)
    have h2 : k_asm0 ≤ 25000 * S ^ E_tot := (hk_asm0 : k_asm0 ≤ 25000 * S ^ 4).trans
      (mul_pow_le_singleLorStepExp hS1 he4)
    linarith only [h1, h2]
  -- Stage 0 subroutine (Call 0) + postCall0
  obtain ⟨k_sub0, tr_sub0, htr_sub0, hk_sub0, hbits_sub0, hout_sub0⟩ := hCall0
  obtain ⟨tag0, htag0_out, htag0_val⟩ := tag_of_lpFeasibilityOutput hout_sub0
  have htape0 :
      (lpInput (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀)).length ≤ 50 * ((m + k) + (d + 1)) ^ 2 := by
    simp only [lpInput, List.length_append, matrixEntries_length, List.length_ofFn]
    have hM0 : (m + (k + k)) + 2 ≤ 3 * S := by dsimp [S]; omega
    have hd_S : d ≤ S := by dsimp [S]; omega
    have hmul : ((m + (k + k)) + 2) * d ≤ (3 * S) * S := Nat.mul_le_mul hM0 hd_S
    have hS_eq : (m + k) + (d + 1) = S := by dsimp [S]; omega
    rw [hS_eq, pow_two]
    nlinarith only [hmul, hM0, hS1]
  obtain ⟨m_tag0, l_call0, hl_call0, hexec_call0, hcode_post0, hcode_disp0, hfr_tag0,
      heven0, _, hfar0, h79_0⟩ :=
    stageSegment_call_and_tag (fun _ hx => hx) h012_out hcode_seg0 htape0
      (by omega) htr_sub0 hk_sub0 hbits_sub0 htag0_out htag0_val t_call0 hfr_call0 hpack_call0
  have hl_call0_b : l_call0 ≤ (2 * (cLP * 5 ^ eLP)) * S ^ E_tot + 2 := by
    have hs := sub_steps_le_singleLor hS1 (by dsimp [S]; omega) heLP hk_sub0
    omega
  obtain ⟨t_post0, k_post0, hk_post0, e_post0, hres0⟩ :=
    postCall0_correct pLP cLP eLP hP012 (tr_sub0 (Fin.last k_sub0)) hout_sub0
      m_tag0 hfr_tag0 heven0 hfar0 ⟨tag0, htag0_out, h79_0⟩
  have hexec_post0 :=
    (e_post0.compile_correct hcode_post0).weaken (fun _ h j => h012_out _ (h j))
  have hk_post0_b : k_post0 ≤ (lorResetBoundCoef pLP cLP eLP + 25100) * S ^ E_tot :=
    hk_post0.trans (mul_pow_le_singleLorStepExp hS1 heRst0)
  have ht_post0_out : t_post0.AllData P_out := fun j => h012_out _ (e_post0.safe_end j)
  rcases hres0 with ⟨h81_0, hfeas_lor0⟩ | ⟨h81_2, hfr_call1, hpack_call1, hno_zero⟩
  · -- Stage 0 halted with status = 0 (feasible witness on hᵀ x + h₀ = 0)
    obtain ⟨st_final, hexec_disp0, hout_f, hdata_f⟩ :=
      statusExitStub_halt0 hcode_disp0 t_post0 ht_post0_out h81_0
    have hexec_all := ((hexec_pre0.append hexec_call0).append hexec_post0).append hexec_disp0
    obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
    refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
    · have hsum : (k_init + k_asm0) + l_call0 + k_post0 + 3 ≤
          (2 * (cLP * 5 ^ eLP)) * S ^ E_tot + lorResetBoundCoef pLP cLP eLP * S ^ E_tot +
            110000 * S ^ E_tot := by
        linarith only [hk_pre0_b, hl_call0_b, hk_post0_b, hSE_pos]
      rw [singleLorStepCoef_expand]
      dsimp only [S, E_tot] at hsum
      omega
    · rw [hend_tot]
      refine Or.inl ⟨hout_f, ?_⟩
      have hv_eq : readVector st_final 0 d = fun j : Fin d => t_post0.data j.val := by
        funext j; simp [readVector, hdata_f]
      rwa [hv_eq]
  · -- Stage 0 continued (status = 2) to Stage 1 (Call 1: lorAugOpt)
    have hexec_cont0 : Execution prog (fun st => st.memory.AllData P_out)
        (t_post0.atPC (pcCall0 + (pLP.map Call.width).sum + 5 + p0.size)) 4
        (t_post0.atPC pcCall1) := by
      have hpc1 : pcCall0 + (pLP.map Call.width).sum + 5 + p0.size + 6 = pcCall1 := by
        dsimp [pcCall1, seg0]; rw [stageSegment_length]; omega
      rw [← hpc1]
      exact statusExitStub_cont2 hcode_disp0 t_post0 ht_post0_out
        h81_2 hfr_call1.idxOne hfr_call1.idxTwo
    have hexec_to1 := ((hexec_pre0.append hexec_call0).append hexec_post0).append hexec_cont0
    obtain ⟨k_sub1, tr_sub1, htr_sub1, hk_sub1, hbits_sub1, hout_sub1⟩ := hCall1
    obtain ⟨tag1, htag1_out, htag1_val⟩ := tag_of_lpOptimizationOutput hout_sub1
    have htape1 :
        (lpOptInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k)).length ≤
          50 * ((m + k) + (d + 1)) ^ 2 := by
      simp only [lpOptInput, lpInput, List.length_append, matrixEntries_length, List.length_ofFn]
      have hM : (m + 3) + (k + k) ≤ 3 * S := by dsimp [S]; omega
      have hD : (d + 1) + k ≤ S := by dsimp [S]; omega
      have hmul : ((m + 3) + (k + k)) * ((d + 1) + k) ≤ (3 * S) * S := Nat.mul_le_mul hM hD
      have hS_eq : (m + k) + (d + 1) = S := by dsimp [S]; omega
      rw [hS_eq, pow_two]
      nlinarith only [hmul, hM, hD, hS1]
    obtain ⟨m_tag1, l_call1, hl_call1, hexec_call1, hcode_post1, hcode_disp1, hfr_tag1_012,
        heven1, _, hfar1, h79_1⟩ :=
      stageSegment_call_and_tag (fun _ hx => hx) h012_out hcode_seg1 htape1
        (by omega) htr_sub1 hk_sub1 hbits_sub1 htag1_out htag1_val t_post0 hfr_call1 hpack_call1
    have hl_call1_b : l_call1 ≤ (2 * (cOpt * 5 ^ eOpt)) * S ^ E_tot + 2 := by
      have hs := sub_steps_le_singleLor hS1 (by dsimp [S]; omega) heOpt hk_sub1
      omega
    have hfr_tag1_w1 : LorFrameState A b F f₀ h h₀ P_w1 m_tag1 :=
      LorFrameState.preserve hfr_tag1_012 (fun j => h012_w1 _ (hfr_tag1_012.allData j))
        hfr_tag1_012.dataZero3 hfr_tag1_012.indexZero3 (fun _ _ => rfl) (fun _ _ _ _ => rfl)
    obtain ⟨t_post1, k_post1, hk_post1, e_post1, hres1⟩ :=
      postCall1_correct pOpt cOpt eOpt hPw1 hno_zero (tr_sub1 (Fin.last k_sub1)) hout_sub1
        m_tag1 hfr_tag1_w1 heven1 hfar1
        (fun c _ => hadd012_w1 _ _ (hfr_tag1_012.allData _) (hfr_tag1_012.allData _))
        ⟨tag1, htag1_out, h79_1⟩
    have hexec_post1 :=
      (e_post1.compile_correct hcode_post1).weaken (fun _ h j => hw1_out _ (h j))
    have hk_post1_b : k_post1 ≤ (lorResetBoundCoef pOpt cOpt eOpt + 30200) * S ^ E_tot :=
      hk_post1.trans (mul_pow_le_singleLorStepExp hS1 heRst1)
    have ht_post1_out : t_post1.AllData P_out := fun j => hw1_out _ (e_post1.safe_end j)
    rcases hres1 with ⟨h81_1, hinfeas1⟩ |
        ⟨h81_2_1, hfr_call2, hpack_call2, w₁, hsaved_w1, hw1_feas, hs1_pos⟩
    · -- Stage 1 halted with status = 1 (infeasible)
      obtain ⟨st_final, hexec_disp1, hout_f, _⟩ :=
        statusExitStub_halt1 hcode_disp1 t_post1 ht_post1_out h81_1
      have hexec_all := ((hexec_to1.append hexec_call1).append hexec_post1).append hexec_disp1
      obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
      refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
      · have hsum :
            ((k_init + k_asm0) + l_call0 + k_post0 + 4) + l_call1 + k_post1 + 5 ≤
              (2 * (cLP * 5 ^ eLP)) * S ^ E_tot + (2 * (cOpt * 5 ^ eOpt)) * S ^ E_tot +
                lorResetBoundCoef pLP cLP eLP * S ^ E_tot +
                lorResetBoundCoef pOpt cOpt eOpt * S ^ E_tot + 110000 * S ^ E_tot := by
          linarith only [hk_pre0_b, hl_call0_b, hk_post0_b, hl_call1_b, hk_post1_b, hSE_pos]
        rw [singleLorStepCoef_expand]
        dsimp only [S, E_tot] at hsum
        omega
      · rw [hend_tot]; exact Or.inr ⟨hout_f, hinfeas1⟩
    · -- Stage 1 continued (status = 2) to Stage 2 (Call 2: lorAugQP via pAVI)
      have hexec_cont1 : Execution prog (fun st => st.memory.AllData P_out)
          (t_post1.atPC (pcCall1 + (pOpt.map Call.width).sum + 5 + p1.size)) 4
          (t_post1.atPC pcCall2) := by
        have hpc2 : pcCall1 + (pOpt.map Call.width).sum + 5 + p1.size + 6 = pcCall2 := by
          dsimp [pcCall2, seg1]; rw [stageSegment_length]; omega
        rw [← hpc2]
        exact statusExitStub_cont2 hcode_disp1 t_post1 ht_post1_out
          h81_2_1 hfr_call2.idxOne hfr_call2.idxTwo
      have hexec_to2 := ((hexec_to1.append hexec_call1).append hexec_post1).append hexec_cont1
      obtain ⟨k_sub2, tr_sub2, htr_sub2, hk_sub2, hbits_sub2, hout_sub2⟩ := hCall2
      obtain ⟨tag2, htag2_out, htag2_val⟩ := tag_of_affineVIOutput hout_sub2
      have htape2 :
          (qpInput (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0).length ≤
            50 * ((m + k) + (d + 1)) ^ 2 := by
        simp only [qpInput, lpInput, List.length_append, matrixEntries_length, List.length_ofFn]
        have hM : (m + 3) + (k + k) ≤ 3 * S := by dsimp [S]; omega
        have hD : (d + 1) + k ≤ S := by dsimp [S]; omega
        have hmul1 : ((m + 3) + (k + k)) * ((d + 1) + k) ≤ (3 * S) * S := Nat.mul_le_mul hM hD
        have hmul2 : ((d + 1) + k) * ((d + 1) + k) ≤ S * S := Nat.mul_le_mul hD hD
        have hS_eq : (m + k) + (d + 1) = S := by dsimp [S]; omega
        rw [hS_eq, pow_two]
        nlinarith only [hmul1, hmul2, hM, hD, hS1]
      obtain ⟨m_tag2, l_call2, hl_call2, hexec_call2, hcode_post2, hcode_disp2, hfr_tag2,
          heven2, hodd2, hfar2, h79_2⟩ :=
        stageSegment_call_and_tag (fun _ hx => hx) hw1_out hcode_seg2 htape2
          (by omega) htr_sub2 hk_sub2 hbits_sub2 htag2_out htag2_val t_post1 hfr_call2 hpack_call2
      have hl_call2_b : l_call2 ≤ (2 * (cAVI * 5 ^ eAVI)) * S ^ E_tot + 2 := by
        have hs := sub_steps_le_singleLor hS1 (by dsimp [S]; omega) heAVI hk_sub2
        omega
      have hsaved_w1_tag2 : SavedAugVec 69 w₁ m_tag2 := fun c hc => by
        rw [hfr_tag2.idxW1Odd]
        let u := (m * d + m + k * d + k + d + 1) + (m * d + m + k * d + k + d + 1) + 20 + c
        have hdecomp :
            (2 * (m * d + m + k * d + k + d + 1) + 31) +
              2 * (m * d + m + k * d + k + d + 1) + 10 + 2 * c = 2 * u + 1 := by
          dsimp [u]; omega
        rw [hdecomp, hodd2 u, ← hdecomp, ← hfr_call2.idxW1Odd]
        exact hsaved_w1 c hc
      have hw1_P (c : Fin ((d + 1) + k)) : P_w1 (w₁ c) := by
        rw [← hsaved_w1_tag2 c.val c.isLt]
        exact hfr_tag2.allData _
      obtain ⟨t_post2, k_post2, hk_post2, e_post2, hres2⟩ :=
        postCall2_correct pAVI cAVI eAVI hPw1 hw1_out hno_zero hw1_feas hs1_pos
          (tr_sub2 (Fin.last k_sub2)) hout_sub2 m_tag2 hfr_tag2 hsaved_w1_tag2
          heven2 hfar2 hsq_w1_out hpart_norm_out hdiv_w1_out
          (fun wS hwS => hinterp_out wS w₁ hwS hw1_P)
      have hexec_post2 := e_post2.compile_correct hcode_post2
      have hk_post2_b : k_post2 ≤ (lorResetBoundCoef pAVI cAVI eAVI + 25300) * S ^ E_tot :=
        hk_post2.trans (mul_pow_le_singleLorStepExp hS1 heRst2)
      rcases hres2 with ⟨h81_0_2, hfeas_lor2⟩ | ⟨h81_1_2, hinfeas2⟩ |
          ⟨h81_2_2, hfr_call3_w1, wStar, hsaved_wStar, hStar_slice, hStar_u, heq1,
            hStar_min, hpack_call3⟩
      · -- Stage 2 halted with status = 0 (feasible witness)
        obtain ⟨st_final, hexec_disp2, hout_f, hdata_f⟩ :=
          statusExitStub_halt0 hcode_disp2 t_post2 e_post2.safe_end h81_0_2
        have hexec_all := ((hexec_to2.append hexec_call2).append hexec_post2).append hexec_disp2
        obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
        refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
        · have hsum :
              (((k_init + k_asm0) + l_call0 + k_post0 + 4) + l_call1 + k_post1 + 4) +
                l_call2 + k_post2 + 3 ≤
                (2 * (cLP * 5 ^ eLP)) * S ^ E_tot + (2 * (cOpt * 5 ^ eOpt)) * S ^ E_tot +
                  (2 * (cAVI * 5 ^ eAVI)) * S ^ E_tot +
                  lorResetBoundCoef pLP cLP eLP * S ^ E_tot +
                  lorResetBoundCoef pOpt cOpt eOpt * S ^ E_tot +
                  lorResetBoundCoef pAVI cAVI eAVI * S ^ E_tot + 110000 * S ^ E_tot := by
            linarith only [hk_pre0_b, hl_call0_b, hk_post0_b, hl_call1_b, hk_post1_b,
              hl_call2_b, hk_post2_b, hSE_pos]
          rw [singleLorStepCoef_expand]
          dsimp only [S, E_tot] at hsum
          omega
        · rw [hend_tot]
          refine Or.inl ⟨hout_f, ?_⟩
          have hv_eq : readVector st_final 0 d = fun j : Fin d => t_post2.data j.val := by
            funext j; simp [readVector, hdata_f]
          rwa [hv_eq]
      · -- Stage 2 halted with status = 1 (infeasible: vStar > 1)
        obtain ⟨st_final, hexec_disp2, hout_f, _⟩ :=
          statusExitStub_halt1 hcode_disp2 t_post2 e_post2.safe_end h81_1_2
        have hexec_all := ((hexec_to2.append hexec_call2).append hexec_post2).append hexec_disp2
        obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
        refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
        · have hsum :
              (((k_init + k_asm0) + l_call0 + k_post0 + 4) + l_call1 + k_post1 + 4) +
                l_call2 + k_post2 + 5 ≤
                (2 * (cLP * 5 ^ eLP)) * S ^ E_tot + (2 * (cOpt * 5 ^ eOpt)) * S ^ E_tot +
                  (2 * (cAVI * 5 ^ eAVI)) * S ^ E_tot +
                  lorResetBoundCoef pLP cLP eLP * S ^ E_tot +
                  lorResetBoundCoef pOpt cOpt eOpt * S ^ E_tot +
                  lorResetBoundCoef pAVI cAVI eAVI * S ^ E_tot + 110000 * S ^ E_tot := by
            linarith only [hk_pre0_b, hl_call0_b, hk_post0_b, hl_call1_b, hk_post1_b,
              hl_call2_b, hk_post2_b, hSE_pos]
          rw [singleLorStepCoef_expand]
          dsimp only [S, E_tot] at hsum
          omega
        · rw [hend_tot]; exact Or.inr ⟨hout_f, hinfeas2⟩
      · -- Stage 2 continued (status = 2: vStar = 1, sStar = 0) to Stage 3 (Call 3: lorBdryOpt)
        have hexec_cont2 : Execution prog (fun st => st.memory.AllData P_out)
            (t_post2.atPC (pcCall2 + (pAVI.map Call.width).sum + 5 + p2.size)) 4
            (t_post2.atPC pcCall3) := by
          have hpc3 : pcCall2 + (pAVI.map Call.width).sum + 5 + p2.size + 6 = pcCall3 := by
            dsimp [pcCall3, seg2]; rw [stageSegment_length]; omega
          rw [← hpc3]
          exact statusExitStub_cont2 hcode_disp2 t_post2 e_post2.safe_end
            h81_2_2 hfr_call3_w1.idxOne hfr_call3_w1.idxTwo
        have hexec_to3 := ((hexec_to2.append hexec_call2).append hexec_post2).append hexec_cont2
        have hwStar_P (c : Fin ((d + 1) + k)) : P_w1 (wStar c) := by
          rw [← hsaved_wStar c.val c.isLt]
          exact hfr_call3_w1.allData _
        obtain ⟨k_sub3, tr_sub3, htr_sub3, hk_sub3, hbits_sub3, hout_sub3⟩ :=
          hCall3 wStar hwStar_P
        obtain ⟨tag3, htag3_out, htag3_val⟩ := tag_of_lpOptimizationOutput hout_sub3
        have htape3 :
            (lpOptInput (lorBdryMatrix A b F f₀ h h₀)
              (lorBdryRHS (augU wStar)) (lorAugObj d k)).length ≤
              50 * ((m + k) + (d + 1)) ^ 2 := by
          simp only [lpOptInput, lpInput, List.length_append, matrixEntries_length,
            List.length_ofFn]
          have hM : ((m + 3) + (k + k)) + (k + k) ≤ 5 * S := by dsimp [S]; omega
          have hD : (d + 1) + k ≤ S := by dsimp [S]; omega
          have hmul : (((m + 3) + (k + k)) + (k + k)) * ((d + 1) + k) ≤ (5 * S) * S :=
            Nat.mul_le_mul hM hD
          have hS_eq : (m + k) + (d + 1) = S := by dsimp [S]; omega
          rw [hS_eq, pow_two]
          nlinarith only [hmul, hM, hD, hS1]
        obtain ⟨m_tag3, l_call3, hl_call3, hexec_call3, hcode_post3, hcode_disp3, hfr_tag3,
            heven3, _, _, h79_3⟩ :=
          stageSegment_call_and_tag hw1_call3 hcall3_out hcode_seg3 htape3
            (by omega) htr_sub3 hk_sub3 hbits_sub3 htag3_out htag3_val
            t_post2 hfr_call3_w1 hpack_call3
        have hl_call3_b : l_call3 ≤ (2 * (cOpt * 5 ^ eOpt)) * S ^ E_tot + 2 := by
          have hs := sub_steps_le_singleLor hS1 (by dsimp [S]; omega) heOpt hk_sub3
          omega
        obtain ⟨t_post3, k_post3, hk_post3, e_post3, hres3⟩ :=
          postCall3_correct hcall3_out hadd3_out hdiv3_out hadd_div3_out
            hno_zero hStar_slice hStar_u heq1 hStar_min
            (tr_sub3 (Fin.last k_sub3)) hout_sub3 m_tag3 hfr_tag3 heven3
            ⟨tag3, htag3_out, h79_3⟩
        have hexec_post3 := e_post3.compile_correct hcode_post3
        have hk_post3_b : k_post3 ≤ 120 * S ^ E_tot :=
          (hk_post3 : k_post3 ≤ 120 * S ^ 1).trans (mul_pow_le_singleLorStepExp hS1 he1)
        rcases hres3 with ⟨h81_0_3, hfeas_lor3⟩ | ⟨h81_1_3, hinfeas3⟩
        · obtain ⟨st_final, hexec_disp3, hout_f, hdata_f⟩ :=
            statusExitStub_halt0 hcode_disp3 t_post3 e_post3.safe_end h81_0_3
          have hexec_all :=
            ((hexec_to3.append hexec_call3).append hexec_post3).append hexec_disp3
          obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
          refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
          · have hsum :
                ((((k_init + k_asm0) + l_call0 + k_post0 + 4) + l_call1 + k_post1 + 4) +
                  l_call2 + k_post2 + 4) + l_call3 + k_post3 + 3 ≤
                  (2 * (cLP * 5 ^ eLP)) * S ^ E_tot + (2 * (cOpt * 5 ^ eOpt)) * S ^ E_tot +
                    (2 * (cOpt * 5 ^ eOpt)) * S ^ E_tot +
                    (2 * (cAVI * 5 ^ eAVI)) * S ^ E_tot +
                    lorResetBoundCoef pLP cLP eLP * S ^ E_tot +
                    lorResetBoundCoef pOpt cOpt eOpt * S ^ E_tot +
                    lorResetBoundCoef pAVI cAVI eAVI * S ^ E_tot + 110000 * S ^ E_tot := by
              linarith only [hk_pre0_b, hl_call0_b, hk_post0_b, hl_call1_b, hk_post1_b,
                hl_call2_b, hk_post2_b, hl_call3_b, hk_post3_b, hSE_pos]
            rw [singleLorStepCoef_expand]
            dsimp only [S, E_tot] at hsum
            exact hsum
          · rw [hend_tot]
            refine Or.inl ⟨hout_f, ?_⟩
            have hv_eq : readVector st_final 0 d = fun j : Fin d => t_post3.data j.val := by
              funext j; simp [readVector, hdata_f]
            rwa [hv_eq]
        · obtain ⟨st_final, hexec_disp3, hout_f, _⟩ :=
            statusExitStub_halt1 hcode_disp3 t_post3 e_post3.safe_end h81_1_3
          have hexec_all :=
            ((hexec_to3.append hexec_call3).append hexec_post3).append hexec_disp3
          obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
          refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
          · have hsum :
                ((((k_init + k_asm0) + l_call0 + k_post0 + 4) + l_call1 + k_post1 + 4) +
                  l_call2 + k_post2 + 4) + l_call3 + k_post3 + 5 ≤
                  (2 * (cLP * 5 ^ eLP)) * S ^ E_tot + (2 * (cOpt * 5 ^ eOpt)) * S ^ E_tot +
                    (2 * (cOpt * 5 ^ eOpt)) * S ^ E_tot +
                    (2 * (cAVI * 5 ^ eAVI)) * S ^ E_tot +
                    lorResetBoundCoef pLP cLP eLP * S ^ E_tot +
                    lorResetBoundCoef pOpt cOpt eOpt * S ^ E_tot +
                    lorResetBoundCoef pAVI cAVI eAVI * S ^ E_tot + 110000 * S ^ E_tot := by
              linarith only [hk_pre0_b, hl_call0_b, hk_post0_b, hl_call1_b, hk_post1_b,
                hl_call2_b, hk_post2_b, hl_call3_b, hk_post3_b, hSE_pos]
            rw [singleLorStepCoef_expand]
            dsimp only [S, E_tot] at hsum
            exact hsum
          · rw [hend_tot]; exact Or.inr ⟨hout_f, hinfeas3⟩

/-- Uniform ordered-field specification for a concrete Single-Lorentz decision `Program` `p` with
step-bound parameters `(c, e)`. -/
def OrderedFieldSingleLorentzSolver (p : Program) (c e : Nat) : Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    ∀ (m k d : Nat), 0 < m → 0 < k → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
        (F : Matrix (Fin k) (Fin d) K) (f₀ : Fin k → K) (h : Fin d → K) (h₀ : K),
        ∃ (steps : Nat) (t : Fin (steps + 1) → State K),
          Trace p (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)) steps t ∧
          steps ≤ polyBound c e (m + k + d) ∧
          SingleLorentzDecisionOutput A b F f₀ h h₀ (t (Fin.last steps))

/-- **Uniform Ordered-Field RAM Compiler: LP Feasibility + Monotone LCP ⇒ Single-Lorentz
Feasibility (`Corollary 6.3` over every ordered field `K : Type`)**. -/
theorem compileSingleLorentz_orderedField
    (pLP : Program) (cLP eLP : Nat)
    (pOpt : Program) (cOpt eOpt : Nat)
    (pAVI : Program) (cAVI eAVI : Nat)
    (hpLP : OrderedFieldLPFeasibilitySolver pLP cLP eLP)
    (hpOpt : OrderedFieldLPOptimizationSolver pOpt cOpt eOpt)
    (hpAVI : OrderedFieldAffineVISolver pAVI cAVI eAVI) :
    OrderedFieldSingleLorentzSolver
      (compileSingleLorentz pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI)
      (singleLorStepCoef pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI)
      (singleLorStepExp eLP eOpt eAVI) := by
  intro K _ _ _ m k d _ _ hd A b F f₀ h h₀
  obtain ⟨k₀, tr₀, htr₀, hk₀, hout₀⟩ :=
    hpLP K ((m + (k + k)) + 2) d (by omega) hd (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀)
  obtain ⟨k₁, tr₁, htr₁, hk₁, hout₁⟩ :=
    hpOpt K ((m + 3) + (k + k)) ((d + 1) + k) (by omega) (by omega)
      (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k)
  obtain ⟨k₂, tr₂, htr₂, hk₂, hout₂⟩ :=
    hpAVI K ((m + 3) + (k + k)) ((d + 1) + k) (by omega) (by omega)
      (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0 (lorDiagG_isMonotone d k)
  have htriv_interp (wS w₁ : Fin ((d + 1) + k) → K) :
      InterpScalarClosed (fun _ : K => True)
        (augY wS) (augY w₁) (augS wS) (augS w₁) (augU wS ⬝ᵥ augU wS) (augU w₁ ⬝ᵥ augU w₁) :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  obtain ⟨steps, tr, htr, hsteps, _, hout⟩ :=
    compileSingleLorentz_trace
      (P_012 := fun _ => True) (P_w1 := fun _ => True)
      (P_call3 := fun _ => True) (P_out := fun _ => True)
      pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI A b F f₀ h h₀
      lorTapeClosed_true lorTapeClosed_true (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial) (fun wS w₁ _ _ => htriv_interp wS w₁)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
      ⟨k₀, tr₀, htr₀, hk₀, fun _ _ => trivial,
        normalizedLPFeasibilityOutput_to_plain _ _ hout₀⟩
      ⟨k₁, tr₁, htr₁, hk₁, fun _ _ => trivial, hout₁⟩
      ⟨k₂, tr₂, htr₂, hk₂, fun _ _ => trivial, hout₂⟩
      (fun wStar _ => by
        obtain ⟨k₃, tr₃, htr₃, hk₃, hout₃⟩ :=
          hpOpt K (((m + 3) + (k + k)) + (k + k)) ((d + 1) + k) (by omega) (by omega)
            (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (augU wStar)) (lorAugObj d k)
        exact ⟨k₃, tr₃, htr₃, hk₃, fun _ _ => trivial, hout₃⟩)
  exact ⟨steps, tr, htr, hsteps, hout⟩

theorem stronglyPolynomialOrderedFieldSingleLorentzFeasibility_of_lp_and_monotoneLCP
    (hLP : StronglyPolynomialOrderedFieldLPFeasibility)
    (hLCP : StronglyPolynomialOrderedFieldMonotoneLCP) :
    StronglyPolynomialOrderedFieldSingleLorentzFeasibility := by
  obtain ⟨pOpt, cOpt, eOpt, hpOpt⟩ :=
    stronglyPolynomialOrderedFieldLPOptimization_of_feasibility hLP
  obtain ⟨pAVI, cAVI, eAVI, hpAVI⟩ :=
    stronglyPolynomialOrderedFieldAffineVI_of_monotoneLCP hLCP
  obtain ⟨pLP, cLP, eLP, hpLP⟩ := hLP
  exact ⟨compileSingleLorentz pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI,
    singleLorStepCoef pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI,
    singleLorStepExp eLP eOpt eAVI,
    compileSingleLorentz_orderedField pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI hpLP hpOpt hpAVI⟩

/-- **Uniform Real RAM Compiler: Real LP Feasibility + Real Monotone LCP ⇒ Real Single-Lorentz
Feasibility (`Corollary 6.3` over `ℝ`)**. -/
theorem stronglyPolynomialRealSingleLorentzFeasibility_of_lp_and_monotoneLCP
    (hLP : StronglyPolynomialRealLPFeasibility)
    (hLCP : StronglyPolynomialRealMonotoneLCP) :
    StronglyPolynomialRealSingleLorentzFeasibility := by
  obtain ⟨pOpt, cOpt, eOpt, hpOpt⟩ :=
    stronglyPolynomialRealLPOptimization_of_feasibility hLP
  obtain ⟨pAVI, cAVI, eAVI, hpAVI⟩ :=
    stronglyPolynomialRealAffineVI_of_monotoneLCP hLCP
  obtain ⟨pLP, cLP, eLP, hpLP⟩ := hLP
  refine ⟨compileSingleLorentz pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI,
    singleLorStepCoef pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI,
    singleLorStepExp eLP eOpt eAVI, ?_⟩
  intro m k d _ _ hd A b F f₀ h h₀
  obtain ⟨k₀, tr₀, htr₀, hk₀, hout₀⟩ :=
    hpLP ((m + (k + k)) + 2) d (by omega) hd (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀)
  obtain ⟨k₁, tr₁, htr₁, hk₁, hout₁⟩ :=
    hpOpt ((m + 3) + (k + k)) ((d + 1) + k) (by omega) (by omega)
      (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k)
  obtain ⟨k₂, tr₂, htr₂, hk₂, hout₂⟩ :=
    hpAVI ((m + 3) + (k + k)) ((d + 1) + k) (by omega) (by omega)
      (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0 (lorDiagG_isMonotone d k)
  have htriv_interp (wS w₁ : Fin ((d + 1) + k) → ℝ) :
      InterpScalarClosed (fun _ : ℝ => True)
        (augY wS) (augY w₁) (augS wS) (augS w₁) (augU wS ⬝ᵥ augU wS) (augU w₁ ⬝ᵥ augU w₁) :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial,
      fun _ => trivial, fun _ => trivial, fun _ => trivial, fun _ => trivial⟩
  obtain ⟨steps, tr, htr, hsteps, _, hout⟩ :=
    compileSingleLorentz_trace
      (P_012 := fun _ => True) (P_w1 := fun _ => True)
      (P_call3 := fun _ => True) (P_out := fun _ => True)
      pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI A b F f₀ h h₀
      lorTapeClosed_true lorTapeClosed_true (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ _ _ _ => trivial) (fun _ _ => trivial) (fun _ _ _ _ => trivial)
      (fun _ _ _ _ => trivial) (fun wS w₁ _ _ => htriv_interp wS w₁)
      (fun _ _ _ _ => trivial) (fun _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ _ => trivial)
      ⟨k₀, tr₀, htr₀, hk₀, fun _ _ => trivial,
        normalizedLPFeasibilityOutput_to_plain _ _ hout₀⟩
      ⟨k₁, tr₁, htr₁, hk₁, fun _ _ => trivial, hout₁⟩
      ⟨k₂, tr₂, htr₂, hk₂, fun _ _ => trivial, hout₂⟩
      (fun wStar _ => by
        obtain ⟨k₃, tr₃, htr₃, hk₃, hout₃⟩ :=
          hpOpt (((m + 3) + (k + k)) + (k + k)) ((d + 1) + k) (by omega) (by omega)
            (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (augU wStar)) (lorAugObj d k)
        exact ⟨k₃, tr₃, htr₃, hk₃, fun _ _ => trivial, hout₃⟩)
  exact ⟨steps, tr, htr, hsteps, hout⟩

private theorem lorTapeClosed_ratBits {B : Nat} (hB : 4 ≤ B) :
    LorTapeClosed (fun q : ℚ => ratBits q ≤ B) := by
  obtain ⟨hb0, hb1, hbm1, hb2⟩ := ratBits_small_consts
  exact ⟨by omega, by omega, by omega, by omega, fun x hx => by simpa [ratBits_neg] using hx⟩

private theorem ratBits_normSq_partial_le {k B : Nat} (u : Fin k → ℚ)
    (hu : ∀ i, ratBits (u i) ≤ B) {j : Nat} (hj : j ≤ k) :
    ratBits (∑ t : Fin j,
      u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) ≤
      3 + 2 * (k * (2 * B + 1)) := by
  have hp := ratBits_partial_dot_le Finset.univ
    (fun t : Fin j => u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩)
    (fun t : Fin j => u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩)
  have hterm : ∀ t : Fin j,
      ratBits (u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) +
        ratBits (u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) + 1 ≤ 2 * B + 1 := fun t => by
    have h1 := hu ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩
    omega
  have hsum : (∑ t : Fin j,
      (ratBits (u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) +
        ratBits (u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) + 1)) ≤ k * (2 * B + 1) := by
    calc
      _ ≤ ∑ _t : Fin j, (2 * B + 1) := Finset.sum_le_sum (fun t _ => hterm t)
      _ = j * (2 * B + 1) := by simp
      _ ≤ k * (2 * B + 1) := Nat.mul_le_mul_right _ hj
  omega

private theorem interpScalarClosed_ratBits_aux {d M : Nat} (hM : 4 ≤ M)
    (yS y₁ : Fin d → ℚ) (sS s₁ vS v1 : ℚ)
    (hyS : ∀ j, ratBits (yS j) ≤ M) (hy₁ : ∀ j, ratBits (y₁ j) ≤ M)
    (hsS : ratBits sS ≤ M) (hs1 : ratBits s₁ ≤ M)
    (hvS : ratBits vS ≤ 7 * M) (hv1 : ratBits v1 ≤ 7 * M) :
    InterpScalarClosed (fun q : ℚ => ratBits q ≤ 25000 * M) yS y₁ sS s₁ vS v1 := by
  obtain ⟨_, hb1, _, _⟩ := ratBits_small_consts
  have h1vS : ratBits (1 - vS) ≤ 32 * M := (ratBits_sub_le 1 vS).trans (by omega)
  have hv1vS : ratBits (v1 - vS) ≤ 32 * M := (ratBits_sub_le v1 vS).trans (by omega)
  have hθ : ratBits ((1 - vS) / (v1 - vS)) ≤ 195 * M :=
    (ratBits_div_le (1 - vS) (v1 - vS)).trans (by omega)
  have hα : ratBits (1 - (1 - vS) / (v1 - vS)) ≤ 400 * M :=
    (ratBits_sub_le 1 ((1 - vS) / (v1 - vS))).trans (by omega)
  have hαsS : ratBits ((1 - (1 - vS) / (v1 - vS)) * sS) ≤ 805 * M :=
    (ratBits_mul_le (1 - (1 - vS) / (v1 - vS)) sS).trans (by omega)
  have hθs1 : ratBits (((1 - vS) / (v1 - vS)) * s₁) ≤ 805 * M :=
    (ratBits_mul_le ((1 - vS) / (v1 - vS)) s₁).trans (by omega)
  have hsθ : ratBits ((1 - (1 - vS) / (v1 - vS)) * sS + ((1 - vS) / (v1 - vS)) * s₁) ≤ 3225 * M :=
    (ratBits_add_le _ _).trans (by omega)
  have hαy (j : Fin d) : ratBits ((1 - (1 - vS) / (v1 - vS)) * yS j) ≤ 805 * M := by
    have hy := hyS j
    exact (ratBits_mul_le _ (yS j)).trans (by omega)
  have hθy (j : Fin d) : ratBits (((1 - vS) / (v1 - vS)) * y₁ j) ≤ 805 * M := by
    have hy := hy₁ j
    exact (ratBits_mul_le _ (y₁ j)).trans (by omega)
  have hnum (j : Fin d) :
      ratBits ((1 - (1 - vS) / (v1 - vS)) * yS j + ((1 - vS) / (v1 - vS)) * y₁ j) ≤ 3225 * M := by
    have h1 := hαy j; have h2 := hθy j
    exact (ratBits_add_le _ _).trans (by omega)
  have hdiv (j : Fin d) :
      ratBits
        (((1 - (1 - vS) / (v1 - vS)) * yS j + ((1 - vS) / (v1 - vS)) * y₁ j) /
          ((1 - (1 - vS) / (v1 - vS)) * sS + ((1 - vS) / (v1 - vS)) * s₁)) ≤ 25000 * M := by
    have h1 := hnum j
    exact (ratBits_div_le _ _).trans (by omega)
  exact ⟨h1vS.trans (by omega), hv1vS.trans (by omega), hθ.trans (by omega),
    hα.trans (by omega), hαsS.trans (by omega), hθs1.trans (by omega),
    hsθ.trans (by omega), fun j => (hαy j).trans (by omega),
    fun j => (hθy j).trans (by omega), fun j => (hnum j).trans (by omega), hdiv⟩

private theorem interpScalarClosed_ratBits {d k M B_out : Nat}
    (hM : 4 ≤ M) (hM_out : 25000 * M ≤ B_out)
    (wS w₁ : Fin ((d + 1) + k) → ℚ)
    (hwS : ∀ c, ratBits (wS c) ≤ M) (hw₁ : ∀ c, ratBits (w₁ c) ≤ M)
    (hvS : ratBits (augU wS ⬝ᵥ augU wS) ≤ 7 * M)
    (hv₁ : ratBits (augU w₁ ⬝ᵥ augU w₁) ≤ 7 * M) :
    InterpScalarClosed (fun q : ℚ => ratBits q ≤ B_out)
      (augY wS) (augY w₁) (augS wS) (augS w₁)
      (augU wS ⬝ᵥ augU wS) (augU w₁ ⬝ᵥ augU w₁) := by
  have hcl := interpScalarClosed_ratBits_aux hM (augY wS) (augY w₁) (augS wS) (augS w₁)
    (augU wS ⬝ᵥ augU wS) (augU w₁ ⬝ᵥ augU w₁)
    (fun j => hwS ⟨j.val, by omega⟩)
    (fun j => hw₁ ⟨j.val, by omega⟩)
    (hwS ⟨d, by omega⟩) (hw₁ ⟨d, by omega⟩) hvS hv₁
  exact
    { sub1vS := hcl.sub1vS.trans hM_out
      subv1vS := hcl.subv1vS.trans hM_out
      theta := hcl.theta.trans hM_out
      alpha := hcl.alpha.trans hM_out
      mulAlphaS := hcl.mulAlphaS.trans hM_out
      mulThetaS := hcl.mulThetaS.trans hM_out
      sTheta := hcl.sTheta.trans hM_out
      mulAlphaY := fun j => (hcl.mulAlphaY j).trans hM_out
      mulThetaY := fun j => (hcl.mulThetaY j).trans hM_out
      addY := fun j => (hcl.addY j).trans hM_out
      divY := fun j => (hcl.divY j).trans hM_out }

private theorem three_add_two_mul_le_seven (T B : Nat) :
    3 + 2 * (T * (2 * B + 1)) ≤ 7 * ((T + 1) * (B + 1)) := by
  nlinarith

private theorem ratBits_normSq_partial_le_7M {k T B_w1 B_call3 : Nat}
    (hk_T : k ≤ T) (hw1_3 : B_w1 ≤ B_call3)
    (u : Fin k → ℚ) (hu : ∀ i, ratBits (u i) ≤ B_w1)
    (j : Nat) (hj : j ≤ k) :
    ratBits (∑ t : Fin j,
      u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩ * u ⟨t.val, Nat.lt_of_lt_of_le t.isLt hj⟩) ≤
      7 * ((T + 1) * (B_call3 + 1)) := by
  have hp := ratBits_normSq_partial_le u hu hj
  have hprod : k * (2 * B_w1 + 1) ≤ T * (2 * B_call3 + 1) :=
    Nat.mul_le_mul hk_T (by omega)
  have h1 : 3 + 2 * (k * (2 * B_w1 + 1)) ≤ 3 + 2 * (T * (2 * B_call3 + 1)) := by omega
  exact hp.trans (h1.trans (three_add_two_mul_le_seven T B_call3))

private theorem ratBits_add_tier_le {B1 B2 : Nat} (h : 3 + 4 * B1 ≤ B2)
    (x y : ℚ) (hx : ratBits x ≤ B1) (hy : ratBits y ≤ B1) :
    ratBits (x + y) ≤ B2 :=
  (ratBits_add_le x y).trans (by omega)

private theorem ratBits_sq_out_le {B M B_out : Nat} (hBM : B ≤ M) (h4 : 4 ≤ M)
    (hOut : 25000 * M ≤ B_out) (x : ℚ) (hx : ratBits x ≤ B) :
    ratBits (x * x) ≤ B_out :=
  ((ratBits_mul_le x x).trans (by omega : 1 + 2 * (ratBits x + ratBits x) ≤ 5 * M)).trans
    ((by omega : 5 * M ≤ 25000 * M).trans hOut)

private theorem ratBits_div_out_le {B M B_out : Nat} (hBM : B ≤ M) (h4 : 4 ≤ M)
    (hOut : 25000 * M ≤ B_out) (x y : ℚ) (hx : ratBits x ≤ B) (hy : ratBits y ≤ B) :
    ratBits (x / y) ≤ B_out :=
  ((ratBits_div_le x y).trans (by omega : 3 + 2 * ratBits x + 4 * ratBits y ≤ 7 * M)).trans
    ((by omega : 7 * M ≤ 25000 * M).trans hOut)

private theorem ratBits_add_out_le {B M B_out : Nat} (hBM : B ≤ M) (h4 : 4 ≤ M)
    (hOut : 25000 * M ≤ B_out) (x y : ℚ) (hx : ratBits x ≤ B) (hy : ratBits y ≤ B) :
    ratBits (x + y) ≤ B_out :=
  ((ratBits_add_le x y).trans (by omega : 3 + 2 * (ratBits x + ratBits y) ≤ 7 * M)).trans
    ((by omega : 7 * M ≤ 25000 * M).trans hOut)

private theorem ratBits_add_div_out_le {B M B_out : Nat} (hBM : B ≤ M) (h4 : 4 ≤ M)
    (hOut : 25000 * M ≤ B_out) (x₁ x₂ y₁ y₂ : ℚ)
    (hx₁ : ratBits x₁ ≤ B) (hx₂ : ratBits x₂ ≤ B)
    (hy₁ : ratBits y₁ ≤ B) (hy₂ : ratBits y₂ ≤ B) :
    ratBits ((x₁ + x₂) / (y₁ + y₂)) ≤ B_out := by
  have hn : ratBits (x₁ + x₂) ≤ 7 * M := (ratBits_add_le x₁ x₂).trans (by omega)
  have hd : ratBits (y₁ + y₂) ≤ 7 * M := (ratBits_add_le y₁ y₂).trans (by omega)
  have hq : ratBits ((x₁ + x₂) / (y₁ + y₂)) ≤ 45 * M := (ratBits_div_le _ _).trans (by omega)
  exact hq.trans ((by omega : 45 * M ≤ 25000 * M).trans hOut)

private def singleLorRatC012 (bCLP bELP bCOpt bEOpt bCAVI bEAVI : Nat) : Nat :=
  bCLP * 65 ^ bELP + bCOpt * 65 ^ bEOpt + bCAVI * 81 ^ bEAVI + 5

private def singleLorRatE012 (bELP bEOpt bEAVI : Nat) : Nat :=
  max (max (bELP * 3) (bEOpt * 3)) (max (bEAVI * 3) 1)

private def singleLorRatCW1 (bCLP bELP bCOpt bEOpt bCAVI bEAVI : Nat) : Nat :=
  4 * singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI + 4

private def singleLorRatC3 (bCLP bELP bCOpt bEOpt bCAVI bEAVI : Nat) : Nat :=
  let cW1 := singleLorRatCW1 bCLP bELP bCOpt bEOpt bCAVI bEAVI
  bCOpt * (18 * cW1 + 1) ^ bEOpt + cW1 + 4

private def singleLorRatE3 (bELP bEOpt bEAVI : Nat) : Nat :=
  let eW1 := singleLorRatE012 bELP bEOpt bEAVI
  max (bEOpt * (eW1 + 2)) eW1

private def singleLorRatOutBC (bCLP bELP bCOpt bEOpt bCAVI bEAVI : Nat) : Nat :=
  25000 * (singleLorRatC3 bCLP bELP bCOpt bEOpt bCAVI bEAVI + 1)

private def singleLorRatOutBE (bELP bEOpt bEAVI : Nat) : Nat :=
  singleLorRatE3 bELP bEOpt bEAVI + 1

private theorem singleLorRat_T4_le_B012 (bCLP bELP bCOpt bEOpt bCAVI bEAVI T : Nat) :
    T + 4 ≤ polyBound (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
      (singleLorRatE012 bELP bEOpt bEAVI) T := by
  have h1 : T + 4 ≤ 5 * (T + 1) ^ 1 := by rw [pow_one]; omega
  have h2 : 5 * (T + 1) ^ 1 ≤ 5 * (T + 1) ^ singleLorRatE012 bELP bEOpt bEAVI :=
    Nat.mul_le_mul_left 5 (Nat.pow_le_pow_right (Nat.succ_pos T)
      (le_trans (le_max_right _ 1) (le_max_right _ _)))
  have h3 : 5 * (T + 1) ^ singleLorRatE012 bELP bEOpt bEAVI ≤
      polyBound (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI) T := by
    unfold polyBound singleLorRatC012
    exact Nat.mul_le_mul_right _ (by omega)
  exact h1.trans (h2.trans h3)

private theorem singleLorRat_012_w1_le (bCLP bELP bCOpt bEOpt bCAVI bEAVI T : Nat) :
    3 + 4 * polyBound (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
      (singleLorRatE012 bELP bEOpt bEAVI) T ≤
    polyBound (singleLorRatCW1 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
      (singleLorRatE012 bELP bEOpt bEAVI) T := by
  have hp : 1 ≤ (T + 1) ^ singleLorRatE012 bELP bEOpt bEAVI :=
    Nat.one_le_pow _ (T + 1) (Nat.succ_pos T)
  unfold polyBound singleLorRatCW1
  calc
    3 + 4 * (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI *
        (T + 1) ^ singleLorRatE012 bELP bEOpt bEAVI)
      ≤ 4 * (T + 1) ^ singleLorRatE012 bELP bEOpt bEAVI +
        4 * (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI *
          (T + 1) ^ singleLorRatE012 bELP bEOpt bEAVI) := by omega
    _ = (4 * singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI + 4) *
        (T + 1) ^ singleLorRatE012 bELP bEOpt bEAVI := by ring

private theorem singleLorRat_w1_call3_le (bCLP bELP bCOpt bEOpt bCAVI bEAVI T : Nat) :
    polyBound (singleLorRatCW1 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
      (singleLorRatE012 bELP bEOpt bEAVI) T ≤
    polyBound (singleLorRatC3 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
      (singleLorRatE3 bELP bEOpt bEAVI) T := by
  unfold polyBound
  apply Nat.mul_le_mul
  · unfold singleLorRatC3; dsimp only; omega
  · exact Nat.pow_le_pow_right (Nat.succ_pos T) (by unfold singleLorRatE3; exact le_max_right _ _)

private theorem singleLorRat_M_out_le (bCLP bELP bCOpt bEOpt bCAVI bEAVI T : Nat) :
    25000 * ((T + 1) *
      (polyBound (singleLorRatC3 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE3 bELP bEOpt bEAVI) T + 1)) ≤
    polyBound (singleLorRatOutBC bCLP bELP bCOpt bEOpt bCAVI bEAVI)
      (singleLorRatOutBE bELP bEOpt bEAVI) T := by
  let c3 := singleLorRatC3 bCLP bELP bCOpt bEOpt bCAVI bEAVI
  let e3 := singleLorRatE3 bELP bEOpt bEAVI
  have hp3 : 1 ≤ (T + 1) ^ e3 := Nat.one_le_pow e3 (T + 1) (Nat.succ_pos T)
  have hBc1 : polyBound c3 e3 T + 1 ≤ (c3 + 1) * (T + 1) ^ e3 := by
    unfold polyBound
    calc
      c3 * (T + 1) ^ e3 + 1 ≤ c3 * (T + 1) ^ e3 + 1 * (T + 1) ^ e3 := by omega
      _ = (c3 + 1) * (T + 1) ^ e3 := by ring
  calc
    25000 * ((T + 1) * (polyBound c3 e3 T + 1))
      ≤ 25000 * ((T + 1) * ((c3 + 1) * (T + 1) ^ e3)) :=
        Nat.mul_le_mul_left 25000 (Nat.mul_le_mul_left (T + 1) hBc1)
    _ = (25000 * (c3 + 1)) * (T + 1) ^ (e3 + 1) := by rw [pow_succ]; ring
    _ = polyBound (singleLorRatOutBC bCLP bELP bCOpt bEOpt bCAVI bEAVI)
          (singleLorRatOutBE bELP bEOpt bEAVI) T := rfl

private theorem singleLorRat_B0_le (bCLP bELP bCOpt bEOpt bCAVI bEAVI T T0 : Nat)
    (hT0 : T0 ≤ polyBound 12 3 T) :
    polyBound bCLP bELP T0 ≤
      polyBound (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI) T := by
  have h1 : polyBound bCLP bELP T0 ≤ polyBound (bCLP * 65 ^ bELP) (bELP * 3) T :=
    (polyBound_mono (c := bCLP) (e := bELP) (hT0.trans
      (Nat.mul_le_mul_right _ (by decide : 12 ≤ 64)))).trans
      (polyBound_comp_le bCLP bELP 64 3 T)
  unfold polyBound at h1 ⊢
  refine h1.trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (Nat.succ_pos T) ?_))
  · unfold singleLorRatC012; omega
  · unfold singleLorRatE012; exact le_trans (le_max_left _ _) (le_max_left _ _)

private theorem singleLorRat_B1_le (bCLP bELP bCOpt bEOpt bCAVI bEAVI T T1 : Nat)
    (hT1 : T1 ≤ polyBound 48 3 T) :
    polyBound bCOpt bEOpt T1 ≤
      polyBound (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI) T := by
  have h1 : polyBound bCOpt bEOpt T1 ≤ polyBound (bCOpt * 65 ^ bEOpt) (bEOpt * 3) T :=
    (polyBound_mono (c := bCOpt) (e := bEOpt) (hT1.trans
      (Nat.mul_le_mul_right _ (by decide : 48 ≤ 64)))).trans
      (polyBound_comp_le bCOpt bEOpt 64 3 T)
  unfold polyBound at h1 ⊢
  refine h1.trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (Nat.succ_pos T) ?_))
  · unfold singleLorRatC012; omega
  · unfold singleLorRatE012; exact le_trans (le_max_right _ _) (le_max_left _ _)

private theorem singleLorRat_B2_le (bCLP bELP bCOpt bEOpt bCAVI bEAVI T T2 : Nat)
    (hT2 : T2 ≤ polyBound 80 3 T) :
    polyBound bCAVI bEAVI T2 ≤
      polyBound (singleLorRatCW1 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI) T := by
  have h1 : polyBound bCAVI bEAVI T2 ≤ polyBound (bCAVI * 81 ^ bEAVI) (bEAVI * 3) T :=
    (polyBound_mono (c := bCAVI) (e := bEAVI) hT2).trans
      (polyBound_comp_le bCAVI bEAVI 80 3 T)
  have h2 : polyBound (bCAVI * 81 ^ bEAVI) (bEAVI * 3) T ≤
      polyBound (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI) T := by
    unfold polyBound
    refine Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (Nat.succ_pos T) ?_)
    · unfold singleLorRatC012; omega
    · unfold singleLorRatE012; exact le_trans (le_max_left _ 1) (le_max_right _ _)
  have h3 := singleLorRat_012_w1_le bCLP bELP bCOpt bEOpt bCAVI bEAVI T
  exact h1.trans (h2.trans (by omega))

private theorem singleLorRat_B3_le (bCLP bELP bCOpt bEOpt bCAVI bEAVI T T3 : Nat)
    (hT3 : T3 ≤ 18 * (T + 1) ^ 2 *
      polyBound (singleLorRatCW1 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI) T) :
    polyBound bCOpt bEOpt T3 ≤
      polyBound (singleLorRatC3 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE3 bELP bEOpt bEAVI) T := by
  let cW1 := singleLorRatCW1 bCLP bELP bCOpt bEOpt bCAVI bEAVI
  let eW1 := singleLorRatE012 bELP bEOpt bEAVI
  have hT3' : T3 ≤ polyBound (18 * cW1) (eW1 + 2) T := by
    calc
      T3 ≤ 18 * (T + 1) ^ 2 * (cW1 * (T + 1) ^ eW1) := hT3
      _ = (18 * cW1) * (T + 1) ^ (eW1 + 2) := by rw [Nat.pow_add]; ring
  have h1 := (polyBound_mono (c := bCOpt) (e := bEOpt) hT3').trans
    (polyBound_comp_le bCOpt bEOpt (18 * cW1) (eW1 + 2) T)
  unfold polyBound at h1 ⊢
  refine h1.trans (Nat.mul_le_mul ?_ (Nat.pow_le_pow_right (Nat.succ_pos T) ?_))
  · unfold singleLorRatC3; dsimp only [cW1]; omega
  · unfold singleLorRatE3; dsimp only [eW1]; exact le_max_left _ _

/-- **Uniform Rational RAM Compiler with Polynomial Intermediate Bit-Size Bounds:
Rational LP Feasibility + Rational Monotone LCP ⇒ Rational Single-Lorentz Feasibility
(`Corollary 6.3` over `ℚ`)**. -/
theorem compileSingleLorentz_rational
    (pLP : Program) (cLP eLP bCLP bELP : Nat)
    (pOpt : Program) (cOpt eOpt bCOpt bEOpt : Nat)
    (pAVI : Program) (cAVI eAVI bCAVI bEAVI : Nat)
    (hpLP : ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pLP (start [m, d] (lpInput A b)) k t ∧
          k ≤ polyBound cLP eLP (m + d) ∧
          (∀ i, scalarBound (polyBound bCLP bELP (totalBits (lpInput A b))) (t i)) ∧
          LPFeasibilityOutput A b (t (Fin.last k)))
    (hpOpt : ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ) (c : Fin d → ℚ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pOpt (start [m, d] (lpOptInput A b c)) k t ∧
          k ≤ polyBound cOpt eOpt (m + d) ∧
          (∀ i, scalarBound (polyBound bCOpt bEOpt (totalBits (lpOptInput A b c))) (t i)) ∧
          LPOptimizationOutput A b c (t (Fin.last k)))
    (hpAVI : ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
        (G : Matrix (Fin d) (Fin d) ℚ) (cVec : Fin d → ℚ),
        IsMonotoneMatrix G →
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pAVI (start [m, d] (qpInput A b G cVec)) k t ∧
          k ≤ polyBound cAVI eAVI (m + d) ∧
          (∀ i, scalarBound (polyBound bCAVI bEAVI (totalBits (qpInput A b G cVec))) (t i)) ∧
          AffineVIOutput A b G cVec (t (Fin.last k))) :
    ∃ (outBC outBE : Nat),
      ∀ (m k d : Nat), 0 < m → 0 < k → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
          (F : Matrix (Fin k) (Fin d) ℚ) (f₀ : Fin k → ℚ) (h : Fin d → ℚ) (h₀ : ℚ),
          ∃ (steps : Nat) (t : Fin (steps + 1) → State ℚ),
            Trace (compileSingleLorentz pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI)
              (start [m, k, d] (singleLorentzInput A b F f₀ h h₀)) steps t ∧
            steps ≤ polyBound
              (singleLorStepCoef pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI)
              (singleLorStepExp eLP eOpt eAVI) (m + k + d) ∧
            (∀ i, scalarBound
              (polyBound outBC outBE (totalBits (singleLorentzInput A b F f₀ h h₀))) (t i)) ∧
            SingleLorentzDecisionOutput A b F f₀ h h₀ (t (Fin.last steps)) := by
  refine ⟨singleLorRatOutBC bCLP bELP bCOpt bEOpt bCAVI bEAVI,
    singleLorRatOutBE bELP bEOpt bEAVI, ?_⟩
  intro m k d hm hk hd A b F f₀ h h₀
  have hdim_T := singleLorentz_dims_le_totalBits hm hk hd A b F f₀ h h₀
  have hT4_012 := singleLorRat_T4_le_B012 bCLP bELP bCOpt bEOpt bCAVI bEAVI
    (totalBits (singleLorentzInput A b F f₀ h h₀))
  have h012_w1 := singleLorRat_012_w1_le bCLP bELP bCOpt bEOpt bCAVI bEAVI
    (totalBits (singleLorentzInput A b F f₀ h h₀))
  have hw1_call3 := singleLorRat_w1_call3_le bCLP bELP bCOpt bEOpt bCAVI bEAVI
    (totalBits (singleLorentzInput A b F f₀ h h₀))
  have hM_out := singleLorRat_M_out_le bCLP bELP bCOpt bEOpt bCAVI bEAVI
    (totalBits (singleLorentzInput A b F f₀ h h₀))
  have h4_012 : 4 ≤ polyBound (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
      (singleLorRatE012 bELP bEOpt bEAVI)
      (totalBits (singleLorentzInput A b F f₀ h h₀)) :=
    (Nat.le_add_left 4 _).trans hT4_012
  have h012_le_w1 :
      polyBound (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI)
        (totalBits (singleLorentzInput A b F f₀ h h₀)) ≤
      polyBound (singleLorRatCW1 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI)
        (totalBits (singleLorentzInput A b F f₀ h h₀)) := by omega
  have hcall3_M :
      polyBound (singleLorRatC3 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE3 bELP bEOpt bEAVI)
        (totalBits (singleLorentzInput A b F f₀ h h₀)) ≤
      (totalBits (singleLorentzInput A b F f₀ h h₀) + 1) *
        (polyBound (singleLorRatC3 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
          (singleLorRatE3 bELP bEOpt bEAVI)
          (totalBits (singleLorentzInput A b F f₀ h h₀)) + 1) :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hw1_M := hw1_call3.trans hcall3_M
  have h4_M := (h4_012.trans h012_le_w1).trans hw1_M
  obtain ⟨k₀, tr₀, htr₀, hk₀, hbits₀, hout₀⟩ :=
    hpLP ((m + (k + k)) + 2) d (by omega) hd (lorZeroMatrix A F h) (lorZeroRHS b f₀ h₀)
  have hB0_le := singleLorRat_B0_le bCLP bELP bCOpt bEOpt bCAVI bEAVI _ _
    (totalBits_lorZero_le hm hk hd A b F f₀ h h₀)
  obtain ⟨k₁, tr₁, htr₁, hk₁, hbits₁, hout₁⟩ :=
    hpOpt ((m + 3) + (k + k)) ((d + 1) + k) (by omega) (by omega)
      (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorAugObj d k)
  have hB1_le := singleLorRat_B1_le bCLP bELP bCOpt bEOpt bCAVI bEAVI _ _
    (totalBits_lorAugOpt_le hm hk hd A b F f₀ h h₀)
  obtain ⟨k₂, tr₂, htr₂, hk₂, hbits₂, hout₂⟩ :=
    hpAVI ((m + 3) + (k + k)) ((d + 1) + k) (by omega) (by omega)
      (lorAugMatrix A b F f₀ h h₀) (lorAugRHS m k) (lorDiagG d k) 0 (lorDiagG_isMonotone d k)
  have hB2_le := singleLorRat_B2_le bCLP bELP bCOpt bEOpt bCAVI bEAVI _ _
    (totalBits_lorAugQP_le hm hk hd A b F f₀ h h₀)
  have hk_T : k ≤ totalBits (singleLorentzInput A b F f₀ h h₀) := by omega
  exact compileSingleLorentz_trace
    (P_012 := fun q => ratBits q ≤
      polyBound (singleLorRatC012 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI)
        (totalBits (singleLorentzInput A b F f₀ h h₀)))
    (P_w1 := fun q => ratBits q ≤
      polyBound (singleLorRatCW1 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE012 bELP bEOpt bEAVI)
        (totalBits (singleLorentzInput A b F f₀ h h₀)))
    (P_call3 := fun q => ratBits q ≤
      polyBound (singleLorRatC3 bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatE3 bELP bEOpt bEAVI)
        (totalBits (singleLorentzInput A b F f₀ h h₀)))
    (P_out := fun q => ratBits q ≤
      polyBound (singleLorRatOutBC bCLP bELP bCOpt bEOpt bCAVI bEAVI)
        (singleLorRatOutBE bELP bEOpt bEAVI)
        (totalBits (singleLorentzInput A b F f₀ h h₀)))
    pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI A b F f₀ h h₀
    (lorTapeClosed_ratBits h4_012)
    (lorTapeClosed_ratBits (h4_012.trans h012_le_w1))
    (start_allData_ratBits (le_trans (by decide : 3 ≤ 4) h4_012)
      ((Nat.le_add_right _ 4).trans hT4_012))
    (fun _ hx => le_trans hx h012_le_w1)
    (fun _ hx => le_trans hx hw1_call3)
    (fun _ hx => le_trans hx (hcall3_M.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 25000)).trans hM_out)))
    (ratBits_add_tier_le h012_w1)
    (ratBits_sq_out_le hw1_M h4_M hM_out)
    (fun u hu j hj =>
      (ratBits_normSq_partial_le_7M hk_T hw1_call3 u hu j hj).trans
        ((Nat.mul_le_mul_right _ (by decide : 7 ≤ 25000)).trans hM_out))
    (ratBits_div_out_le hw1_M h4_M hM_out)
    (fun wS w₁ hwS hw₁ =>
      interpScalarClosed_ratBits h4_M hM_out wS w₁
        (fun c => (hwS c).trans hw1_M)
        (fun c => (hw₁ c).trans hw1_M)
        (by simpa [dotProduct] using
          ratBits_normSq_partial_le_7M hk_T hw1_call3 (augU wS) (fun i => hwS _) k le_rfl)
        (by simpa [dotProduct] using
          ratBits_normSq_partial_le_7M hk_T hw1_call3 (augU w₁) (fun i => hw₁ _) k le_rfl))
    (ratBits_add_out_le hcall3_M h4_M hM_out)
    (ratBits_div_out_le hcall3_M h4_M hM_out)
    (ratBits_add_div_out_le hcall3_M h4_M hM_out)
    ⟨k₀, tr₀, htr₀, hk₀, fun i j => (hbits₀ i j).trans hB0_le, hout₀⟩
    ⟨k₁, tr₁, htr₁, hk₁, fun i j => (hbits₁ i j).trans hB1_le, hout₁⟩
    ⟨k₂, tr₂, htr₂, hk₂, fun i j => (hbits₂ i j).trans hB2_le, hout₂⟩
    (fun wStar hwStar => by
      obtain ⟨k₃, tr₃, htr₃, hk₃, hbits₃, hout₃⟩ :=
        hpOpt (((m + 3) + (k + k)) + (k + k)) ((d + 1) + k) (by omega) (by omega)
          (lorBdryMatrix A b F f₀ h h₀) (lorBdryRHS (augU wStar)) (lorAugObj d k)
      have hT3 := totalBits_lorBdryOpt_le hm hk hd A b F f₀ h h₀ (augU wStar)
        (((Nat.add_le_add_left (by decide : 3 ≤ 4) _).trans hT4_012).trans h012_le_w1)
        (fun i => hwStar _)
      have hB3_le := singleLorRat_B3_le bCLP bELP bCOpt bEOpt bCAVI bEAVI _ _ hT3
      exact ⟨k₃, tr₃, htr₃, hk₃, fun i j => (hbits₃ i j).trans hB3_le, hout₃⟩)

theorem stronglyPolynomialRationalSingleLorentzFeasibility_of_lp_and_monotoneLCP
    (hLP : StronglyPolynomialRationalLPFeasibility)
    (hLCP : StronglyPolynomialRationalMonotoneLCP) :
    StronglyPolynomialRationalSingleLorentzFeasibility := by
  obtain ⟨pOpt, cOpt, eOpt, bCOpt, bEOpt, hpOpt⟩ :=
    stronglyPolynomialRationalLPOptimization_of_feasibility hLP
  obtain ⟨pAVI, cAVI, eAVI, bCAVI, bEAVI, hpAVI⟩ :=
    stronglyPolynomialRationalAffineVI_of_monotoneLCP hLCP
  obtain ⟨pLP, cLP, eLP, bCLP, bELP, hpLP⟩ := hLP
  obtain ⟨outBC, outBE, hout⟩ :=
    compileSingleLorentz_rational pLP cLP eLP bCLP bELP pOpt cOpt eOpt bCOpt bEOpt
      pAVI cAVI eAVI bCAVI bEAVI hpLP hpOpt hpAVI
  exact ⟨compileSingleLorentz pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI,
    singleLorStepCoef pLP cLP eLP pOpt cOpt eOpt pAVI cAVI eAVI,
    singleLorStepExp eLP eOpt eAVI, outBC, outBE, hout⟩

end SingleLorentzCompiler

end TruthMines.StronglyPolynomialConvexOptimization
