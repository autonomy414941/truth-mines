module

public import TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier.ConcatShorBridge

/-!
# Compositional CSS Code Concatenation and Macroscopic `[[3^L · 9^L, 1, 3^L]]` Shor Codes

Constructs a general binary Calderbank–Shor–Steane (CSS) concatenation combinator `concatCSS`
preserving `CSSOneLogicalCode`, `HasDualOneLogical`, multiplicative asymmetric quantum distances
`(d_X, d_Z) ↦ (d_{X,1} · d_{X,2}, d_{Z,1} · d_{Z,2})`, stabilizer cardinality
`|CXperp| = |CXperp₁| · |CXperp₂|^{n₁}`, and logical basis factorization (`cssLogicalZero`,
`cssLogicalOne`, `cssLogicalPhase`).

From the two `3`-qubit base repetition codes `innerGHZ3` (`(d_X, d_Z) = (3, 1)`) and
`outerPhase3` (`(d_X, d_Z) = (1, 3)`), iterating `concatCSS` yields:
1. `shor9CSSCode : CSSOneLogicalCode 9` with `HasTwoSidedCSSDistance shor9CSSCode 3`;
2. `concatShorCode L : CSSOneLogicalCode (9 ^ L)` with
   `HasTwoSidedCSSDistance (concatShorCode L) (3 ^ L)`, matching `IsConcatShorCZ L` and
   `concatShorSign L` (`D_{concatShorSign L} |+_L⟩ = |-_L⟩`, `∑ i, c i = concatShorSign L c` for
   `c ∈ C_Z`); and
3. `macroShorCode L : CSSOneLogicalCode (3 ^ L * 9 ^ L)` (`OuterRep(3^L) ∘ C_B^{⊗ L}`) with
   `HasTwoSidedCSSDistance (macroShorCode L) (3 ^ L)` and `3^L`-fold product logical phase states.
-/

@[expose] public section

set_option autoImplicit false

open scoped BigOperators Matrix ComplexOrder

namespace TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier

noncomputable section

open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-! ## 1. Asymmetric Distance, Dual Completeness, and Index Transport for `CSSOneLogicalCode` -/

/-- Asymmetric CSS distance predicate: `X`-distance `≥ dX` and `Z`-distance `≥ dZ`. -/
def HasAsymCSSDistance {m : ℕ} (C : CSSOneLogicalCode m) (dX dZ : ℕ) : Prop :=
  (∀ c : Qubits (Fin m),
    (∀ v ∈ C.CZperp, mod2Dot c v = 0) → c ∉ C.CXperp → dX ≤ hammingWeight c) ∧
  (∀ w : Qubits (Fin m),
    (∀ u ∈ C.CXperp, mod2Dot u w = 0) → w ∉ C.CZperp → dZ ≤ hammingWeight w)

theorem hasTwoSidedCSSDistance_of_asym {m d dX dZ : ℕ} {C : CSSOneLogicalCode m}
    (h : HasAsymCSSDistance C dX dZ) (hX : d ≤ dX) (hZ : d ≤ dZ) :
    HasTwoSidedCSSDistance C d :=
  ⟨fun c hc1 hc2 => le_trans hX (h.1 c hc1 hc2),
   fun w hw1 hw2 => le_trans hZ (h.2 w hw1 hw2)⟩

/-- Dual `1`-logical-qubit completeness `C_X = C_Z^⊥ ⊔ (C_Z^⊥ + z̄_L)`. -/
def HasDualOneLogical {m : ℕ} (C : CSSOneLogicalCode m) : Prop :=
  ∀ w : Qubits (Fin m),
    (∀ u ∈ C.CXperp, mod2Dot u w = 0) → w ∈ C.CZperp ∨ w + C.zBar ∈ C.CZperp

@[simp] theorem mod2Dot_zero_left {m : ℕ} (y : Qubits (Fin m)) :
    mod2Dot (0 : Qubits (Fin m)) y = 0 := by
  simp [mod2Dot]

@[simp] theorem mod2Dot_zero_right {m : ℕ} (x : Qubits (Fin m)) :
    mod2Dot x (0 : Qubits (Fin m)) = 0 := by
  simp [mod2Dot]

theorem mod2Dot_comm {m : ℕ} (x y : Qubits (Fin m)) :
    mod2Dot x y = mod2Dot y x := by
  unfold mod2Dot
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem mod2Dot_add_left {m : ℕ} (x₁ x₂ y : Qubits (Fin m)) :
    mod2Dot (x₁ + x₂) y = mod2Dot x₁ y + mod2Dot x₂ y := by
  unfold mod2Dot
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact add_mul (x₁ i) (x₂ i) (y i)

theorem mod2Dot_add_right {m : ℕ} (x y₁ y₂ : Qubits (Fin m)) :
    mod2Dot x (y₁ + y₂) = mod2Dot x y₁ + mod2Dot x y₂ := by
  rw [mod2Dot_comm, mod2Dot_add_left, mod2Dot_comm y₁ x, mod2Dot_comm y₂ x]

theorem fin2_add_self (a : Fin 2) : a + a = 0 := by
  fin_cases a <;> decide

private theorem fin2_eq_one_of_add_one_eq_zero {a : Fin 2} (h : a + 1 = 0) : a = 1 := by
  fin_cases a <;> revert h <;> decide

private theorem fin2_eq_zero_of_ne_one {a : Fin 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl h

theorem qubits_add_self {ι : Type*} (x : Qubits ι) : x + x = 0 := by
  funext i; exact fin2_add_self (x i)

theorem qubits_add_cancel_right {ι : Type*} (x y : Qubits ι) : (x + y) + y = x := by
  rw [add_assoc, qubits_add_self, add_zero]

theorem css_mem_cxperp_iff_zBar {m : ℕ} (C : CSSOneLogicalCode m) {c : Qubits (Fin m)}
    (hc : ∀ v ∈ C.CZperp, mod2Dot c v = 0) :
    (c ∈ C.CXperp ↔ mod2Dot c C.zBar = 0) ∧
    (c + C.xBar ∈ C.CXperp ↔ mod2Dot c C.zBar = 1) := by
  rcases C.hOneLogical c hc with h0 | h1
  · have hz : mod2Dot c C.zBar = 0 := C.hzBar_in_CX c h0
    have hnot : c + C.xBar ∉ C.CXperp := by
      intro hcx
      have hx := C.hAddX _ h0 _ hcx
      have heq : c + (c + C.xBar) = C.xBar := by
        rw [← add_assoc, qubits_add_self, zero_add]
      rw [heq] at hx
      exact C.hxBar_not_CXperp hx
    exact ⟨⟨fun _ => hz, fun _ => h0⟩, ⟨fun h => absurd h hnot, fun h => by rw [hz] at h; cases h⟩⟩
  · have hz0 : mod2Dot (c + C.xBar) C.zBar = 0 := C.hzBar_in_CX _ h1
    rw [mod2Dot_add_left, C.hAnticomm] at hz0
    have hz : mod2Dot c C.zBar = 1 := fin2_eq_one_of_add_one_eq_zero hz0
    have hnot : c ∉ C.CXperp := by
      intro h0
      have h0z := C.hzBar_in_CX c h0
      rw [hz] at h0z; cases h0z
    exact ⟨⟨fun h => absurd h hnot, fun h => by rw [hz] at h; cases h⟩,
           ⟨fun _ => hz, fun _ => h1⟩⟩

theorem css_decomp_of_ortho_czperp {m : ℕ} (C : CSSOneLogicalCode m) {c : Qubits (Fin m)}
    (hc : ∀ v ∈ C.CZperp, mod2Dot c v = 0) :
    c + (if mod2Dot c C.zBar = 1 then C.xBar else 0) ∈ C.CXperp := by
  have hiff := css_mem_cxperp_iff_zBar C hc
  by_cases h1 : mod2Dot c C.zBar = 1
  · simp only [h1, ↓reduceIte]; exact hiff.2.2 h1
  · simp only [h1, ↓reduceIte, add_zero]
    exact hiff.1.2 (fin2_eq_zero_of_ne_one h1)

theorem css_mem_czperp_iff_xBar {m : ℕ} (C : CSSOneLogicalCode m)
    (hDual : HasDualOneLogical C) {w : Qubits (Fin m)}
    (hw : ∀ u ∈ C.CXperp, mod2Dot u w = 0) :
    (w ∈ C.CZperp ↔ mod2Dot C.xBar w = 0) ∧
    (w + C.zBar ∈ C.CZperp ↔ mod2Dot C.xBar w = 1) := by
  rcases hDual w hw with h0 | h1
  · have hx : mod2Dot C.xBar w = 0 := C.hxBar_in_CZ w h0
    have hnot : w + C.zBar ∉ C.CZperp := by
      intro hcz
      have hz := C.hAddZ _ h0 _ hcz
      have heq : w + (w + C.zBar) = C.zBar := by
        rw [← add_assoc, qubits_add_self, zero_add]
      rw [heq] at hz
      exact C.hzBar_not_CZperp hz
    exact ⟨⟨fun _ => hx, fun _ => h0⟩, ⟨fun h => absurd h hnot, fun h => by rw [hx] at h; cases h⟩⟩
  · have hx0 : mod2Dot C.xBar (w + C.zBar) = 0 := C.hxBar_in_CZ _ h1
    rw [mod2Dot_add_right, C.hAnticomm] at hx0
    have hx : mod2Dot C.xBar w = 1 := fin2_eq_one_of_add_one_eq_zero hx0
    have hnot : w ∉ C.CZperp := by
      intro h0
      have h0x := C.hxBar_in_CZ w h0
      rw [hx] at h0x; cases h0x
    exact ⟨⟨fun h => absurd h hnot, fun h => by rw [hx] at h; cases h⟩,
           ⟨fun _ => hx, fun _ => h1⟩⟩

theorem css_decomp_of_ortho_cxperp {m : ℕ} (C : CSSOneLogicalCode m)
    (hDual : HasDualOneLogical C) {w : Qubits (Fin m)}
    (hw : ∀ u ∈ C.CXperp, mod2Dot u w = 0) :
    w + (if mod2Dot C.xBar w = 1 then C.zBar else 0) ∈ C.CZperp := by
  have hiff := css_mem_czperp_iff_xBar C hDual hw
  by_cases h1 : mod2Dot C.xBar w = 1
  · simp only [h1, ↓reduceIte]; exact hiff.2.2 h1
  · simp only [h1, ↓reduceIte, add_zero]
    exact hiff.1.2 (fin2_eq_zero_of_ne_one h1)

/-- Transport a binary word along `e : Fin m' ≃ Fin m`. -/
def pullQubits {m m' : ℕ} (e : Fin m' ≃ Fin m) (x : Qubits (Fin m)) : Qubits (Fin m') :=
  fun i => x (e i)

@[simp] theorem pullQubits_symm_apply {m m' : ℕ} (e : Fin m' ≃ Fin m) (x : Qubits (Fin m)) :
    pullQubits e.symm (pullQubits e x) = x := by
  funext i; simp [pullQubits]

@[simp] theorem pullQubits_apply_symm {m m' : ℕ} (e : Fin m' ≃ Fin m) (x : Qubits (Fin m')) :
    pullQubits e (pullQubits e.symm x) = x := by
  funext i; simp [pullQubits]

@[simp] theorem pullQubits_zero {m m' : ℕ} (e : Fin m' ≃ Fin m) :
    pullQubits e (0 : Qubits (Fin m)) = 0 := rfl

@[simp] theorem pullQubits_add {m m' : ℕ} (e : Fin m' ≃ Fin m) (x y : Qubits (Fin m)) :
    pullQubits e (x + y) = pullQubits e x + pullQubits e y := rfl

theorem mod2Dot_pullQubits {m m' : ℕ} (e : Fin m' ≃ Fin m) (x y : Qubits (Fin m)) :
    mod2Dot (pullQubits e x) (pullQubits e y) = mod2Dot x y := by
  unfold mod2Dot pullQubits
  exact Equiv.sum_comp e fun i => x i * y i

theorem hammingWeight_pullQubits {m m' : ℕ} (e : Fin m' ≃ Fin m) (x : Qubits (Fin m)) :
    hammingWeight (pullQubits e x) = hammingWeight x := by
  have h1 : ∀ {k : ℕ} (z : Qubits (Fin k)),
      hammingWeight z = ∑ i : Fin k, if z i ≠ 0 then 1 else 0 := by
    intro k z; unfold hammingWeight; rw [Finset.card_filter]
  rw [h1, h1]
  exact Equiv.sum_comp e fun i => if x i ≠ 0 then 1 else 0

/-- Transport a `CSSOneLogicalCode m` along `e : Fin m' ≃ Fin m`. -/
def reindexCSSCode {m m' : ℕ} (e : Fin m' ≃ Fin m) (C : CSSOneLogicalCode m) :
    CSSOneLogicalCode m' where
  CXperp := Finset.univ.filter fun u => pullQubits e.symm u ∈ C.CXperp
  CZperp := Finset.univ.filter fun v => pullQubits e.symm v ∈ C.CZperp
  hZeroX := by simp [C.hZeroX]
  hAddX u hu v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pullQubits_add] at hu hv ⊢
    exact C.hAddX _ hu _ hv
  hZeroZ := by simp [C.hZeroZ]
  hAddZ u hu v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pullQubits_add] at hu hv ⊢
    exact C.hAddZ _ hu _ hv
  hOrtho u hu v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
    rw [← mod2Dot_pullQubits e.symm u v]
    exact C.hOrtho _ hu _ hv
  xBar := pullQubits e C.xBar
  zBar := pullQubits e C.zBar
  hxBar_in_CZ v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [← mod2Dot_pullQubits e.symm (pullQubits e C.xBar) v, pullQubits_symm_apply]
    exact C.hxBar_in_CZ _ hv
  hxBar_not_CXperp := by
    simp [C.hxBar_not_CXperp]
  hzBar_in_CX u hu := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [← mod2Dot_pullQubits e.symm u (pullQubits e C.zBar), pullQubits_symm_apply]
    exact C.hzBar_in_CX _ hu
  hzBar_not_CZperp := by
    simp [C.hzBar_not_CZperp]
  hAnticomm := by
    rw [mod2Dot_pullQubits]; exact C.hAnticomm
  hOneLogical c hc := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, pullQubits_add, pullQubits_symm_apply]
    apply C.hOneLogical
    intro v hv
    have hmem : pullQubits e v ∈ Finset.univ.filter (fun w => pullQubits e.symm w ∈ C.CZperp) := by
      simp [hv]
    have hdot := hc (pullQubits e v) hmem
    rwa [← mod2Dot_pullQubits e.symm c (pullQubits e v), pullQubits_symm_apply] at hdot

theorem hasDualOneLogical_reindexCSSCode {m m' : ℕ} (e : Fin m' ≃ Fin m)
    {C : CSSOneLogicalCode m} (hDual : HasDualOneLogical C) :
    HasDualOneLogical (reindexCSSCode e C) := by
  intro w hw
  simp only [reindexCSSCode, Finset.mem_filter, Finset.mem_univ, true_and, pullQubits_add,
    pullQubits_symm_apply]
  apply hDual
  intro u hu
  have hmem : pullQubits e u ∈ (reindexCSSCode e C).CXperp := by
    simp [reindexCSSCode, hu]
  have hdot := hw (pullQubits e u) hmem
  rwa [← mod2Dot_pullQubits e.symm (pullQubits e u) w, pullQubits_symm_apply] at hdot

theorem hasAsymCSSDistance_reindexCSSCode {m m' dX dZ : ℕ} (e : Fin m' ≃ Fin m)
    {C : CSSOneLogicalCode m} (hd : HasAsymCSSDistance C dX dZ) :
    HasAsymCSSDistance (reindexCSSCode e C) dX dZ := by
  constructor
  · intro c hc hnot
    rw [← hammingWeight_pullQubits e.symm c]
    apply hd.1
    · intro v hv
      have hmem : pullQubits e v ∈ (reindexCSSCode e C).CZperp := by simp [reindexCSSCode, hv]
      have hdot := hc (pullQubits e v) hmem
      rwa [← mod2Dot_pullQubits e.symm c (pullQubits e v), pullQubits_symm_apply] at hdot
    · intro hcx
      apply hnot; simp [reindexCSSCode, hcx]
  · intro w hw hnot
    rw [← hammingWeight_pullQubits e.symm w]
    apply hd.2
    · intro u hu
      have hmem : pullQubits e u ∈ (reindexCSSCode e C).CXperp := by simp [reindexCSSCode, hu]
      have hdot := hw (pullQubits e u) hmem
      rwa [← mod2Dot_pullQubits e.symm (pullQubits e u) w, pullQubits_symm_apply] at hdot
    · intro hcz
      apply hnot; simp [reindexCSSCode, hcz]

/-! ## 2. General CSS Concatenation Combinator `concatCSS` -/

/-- Slice `i : Fin n₁` of an `(n₁ * n₂)`-bit word via `finProdFinEquiv`. -/
def cssBlockSlice {n₁ n₂ : ℕ} (x : Qubits (Fin (n₁ * n₂))) (i : Fin n₁) : Qubits (Fin n₂) :=
  fun j => x (finProdFinEquiv (i, j))

/-- Assemble an `(n₁ * n₂)`-bit word from `n₁` blocks of length `n₂`. -/
def cssOfBlocks {n₁ n₂ : ℕ} (B : Fin n₁ → Qubits (Fin n₂)) : Qubits (Fin (n₁ * n₂)) :=
  fun k => B (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

@[simp] theorem cssBlockSlice_ofBlocks {n₁ n₂ : ℕ} (B : Fin n₁ → Qubits (Fin n₂)) (i : Fin n₁) :
    cssBlockSlice (cssOfBlocks B) i = B i := by
  funext j; simp [cssBlockSlice, cssOfBlocks]

@[simp] theorem cssOfBlocks_blockSlice {n₁ n₂ : ℕ} (x : Qubits (Fin (n₁ * n₂))) :
    cssOfBlocks (cssBlockSlice x) = x := by
  funext k; dsimp [cssOfBlocks, cssBlockSlice]; rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply]

@[simp] theorem cssBlockSlice_zero (n₁ n₂ : ℕ) (i : Fin n₁) :
    cssBlockSlice (0 : Qubits (Fin (n₁ * n₂))) i = 0 := rfl

@[simp] theorem cssBlockSlice_add {n₁ n₂ : ℕ} (x y : Qubits (Fin (n₁ * n₂))) (i : Fin n₁) :
    cssBlockSlice (x + y) i = cssBlockSlice x i + cssBlockSlice y i := rfl

theorem mod2Dot_eq_sum_cssBlockSlice {n₁ n₂ : ℕ} (x y : Qubits (Fin (n₁ * n₂))) :
    mod2Dot x y = ∑ i : Fin n₁, mod2Dot (cssBlockSlice x i) (cssBlockSlice y i) := by
  unfold mod2Dot cssBlockSlice
  rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]

theorem hammingWeight_eq_sum_cssBlockSlice {n₁ n₂ : ℕ} (x : Qubits (Fin (n₁ * n₂))) :
    hammingWeight x = ∑ i : Fin n₁, hammingWeight (cssBlockSlice x i) := by
  have h1 : ∀ {k : ℕ} (z : Qubits (Fin k)),
      hammingWeight z = ∑ i : Fin k, if z i ≠ 0 then 1 else 0 := by
    intro k z; unfold hammingWeight; rw [Finset.card_filter]
  rw [h1 x, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h1 (cssBlockSlice x i)]; rfl

/-- Single-block embedding placing `v` in block `i₀` and `0` in all other blocks. -/
def cssSingleBlock {n₁ n₂ : ℕ} (i₀ : Fin n₁) (v : Qubits (Fin n₂)) : Qubits (Fin (n₁ * n₂)) :=
  cssOfBlocks fun i => if i = i₀ then v else 0

/-- Outer-code lifted vector `α ⊗ w₀` placing `w₀` on every block `i` where `α i = 1`. -/
def cssLiftOuter {n₁ n₂ : ℕ} (α : Qubits (Fin n₁)) (w₀ : Qubits (Fin n₂)) :
    Qubits (Fin (n₁ * n₂)) :=
  cssOfBlocks fun i => if α i = 1 then w₀ else 0

theorem mod2Dot_bit_ite {m : ℕ} (b : Fin 2) (u v : Qubits (Fin m)) :
    mod2Dot (if b = 1 then u else 0) v = b * mod2Dot u v := by
  fin_cases b <;> simp

theorem mod2Dot_ite_bit {m : ℕ} (u : Qubits (Fin m)) (b : Fin 2) (v : Qubits (Fin m)) :
    mod2Dot u (if b = 1 then v else 0) = mod2Dot u v * b := by
  fin_cases b <;> simp

/-- Concatenated `[[n₁ · n₂, 1]]` CSS code `C₁ ∘ C₂`. -/
def concatCSS {n₁ n₂ : ℕ} (C₁ : CSSOneLogicalCode n₁) (C₂ : CSSOneLogicalCode n₂) :
    CSSOneLogicalCode (n₁ * n₂) where
  CXperp := Finset.univ.filter fun u =>
    (∀ i : Fin n₁, ∀ v ∈ C₂.CZperp, mod2Dot (cssBlockSlice u i) v = 0) ∧
    (fun i : Fin n₁ => mod2Dot (cssBlockSlice u i) C₂.zBar) ∈ C₁.CXperp
  CZperp := Finset.univ.filter fun w =>
    (∀ i : Fin n₁, ∀ u ∈ C₂.CXperp, mod2Dot u (cssBlockSlice w i) = 0) ∧
    (fun i : Fin n₁ => mod2Dot C₂.xBar (cssBlockSlice w i)) ∈ C₁.CZperp
  hZeroX := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cssBlockSlice_zero, mod2Dot_zero_left,
      implies_true]
    exact C₁.hZeroX
  hAddX u hu v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cssBlockSlice_add] at hu hv ⊢
    refine ⟨fun i w hw => by rw [mod2Dot_add_left, hu.1 i w hw, hv.1 i w hw, add_zero], ?_⟩
    have hfun : (fun i : Fin n₁ => mod2Dot (cssBlockSlice u i + cssBlockSlice v i) C₂.zBar) =
        (fun i => mod2Dot (cssBlockSlice u i) C₂.zBar) +
          (fun i => mod2Dot (cssBlockSlice v i) C₂.zBar) := by
      funext i; exact mod2Dot_add_left _ _ _
    rw [hfun]; exact C₁.hAddX _ hu.2 _ hv.2
  hZeroZ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cssBlockSlice_zero,
      mod2Dot_zero_right, implies_true]
    exact C₁.hZeroZ
  hAddZ u hu v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, cssBlockSlice_add] at hu hv ⊢
    refine ⟨fun i w hw => by rw [mod2Dot_add_right, hu.1 i w hw, hv.1 i w hw, add_zero], ?_⟩
    have hfun : (fun i : Fin n₁ => mod2Dot C₂.xBar (cssBlockSlice u i + cssBlockSlice v i)) =
        (fun i => mod2Dot C₂.xBar (cssBlockSlice u i)) +
          (fun i => mod2Dot C₂.xBar (cssBlockSlice v i)) := by
      funext i; exact mod2Dot_add_right _ _ _
    rw [hfun]; exact C₁.hAddZ _ hu.2 _ hv.2
  hOrtho u hu w hw := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    rw [mod2Dot_eq_sum_cssBlockSlice]
    have hblk : ∀ i : Fin n₁,
        mod2Dot (cssBlockSlice u i) (cssBlockSlice w i) =
          mod2Dot (cssBlockSlice u i) C₂.zBar * mod2Dot C₂.xBar (cssBlockSlice w i) := by
      intro i
      have hdec := css_decomp_of_ortho_czperp C₂ (hu.1 i)
      have h0 := hw.1 i _ hdec
      rw [mod2Dot_add_left, mod2Dot_bit_ite] at h0
      have hcancel : ∀ a b : Fin 2, a + b = 0 → a = b := by
        intro a b h; fin_cases a <;> fin_cases b <;> revert h <;> decide
      exact hcancel _ _ h0
    simp_rw [hblk]
    exact C₁.hOrtho _ hu.2 _ hw.2
  xBar := cssLiftOuter C₁.xBar C₂.xBar
  zBar := cssLiftOuter C₁.zBar C₂.zBar
  hxBar_in_CZ w hw := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
    rw [mod2Dot_eq_sum_cssBlockSlice]
    have hpt : ∀ i : Fin n₁,
        mod2Dot (cssBlockSlice (cssLiftOuter C₁.xBar C₂.xBar) i) (cssBlockSlice w i) =
          C₁.xBar i * mod2Dot C₂.xBar (cssBlockSlice w i) := by
      intro i; simp [cssLiftOuter, mod2Dot_bit_ite]
    simp_rw [hpt]
    exact C₁.hxBar_in_CZ _ hw.2
  hxBar_not_CXperp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _
    have hfun : (fun i : Fin n₁ =>
        mod2Dot (cssBlockSlice (cssLiftOuter C₁.xBar C₂.xBar) i) C₂.zBar) = C₁.xBar := by
      funext i
      simp [cssLiftOuter, mod2Dot_bit_ite, C₂.hAnticomm]
    rw [hfun]; exact C₁.hxBar_not_CXperp
  hzBar_in_CX u hu := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    rw [mod2Dot_eq_sum_cssBlockSlice]
    have hpt : ∀ i : Fin n₁,
        mod2Dot (cssBlockSlice u i) (cssBlockSlice (cssLiftOuter C₁.zBar C₂.zBar) i) =
          mod2Dot (cssBlockSlice u i) C₂.zBar * C₁.zBar i := by
      intro i; simp [cssLiftOuter, mod2Dot_ite_bit]
    simp_rw [hpt]
    exact C₁.hzBar_in_CX _ hu.2
  hzBar_not_CZperp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and]
    intro _
    have hfun : (fun i : Fin n₁ =>
        mod2Dot C₂.xBar (cssBlockSlice (cssLiftOuter C₁.zBar C₂.zBar) i)) = C₁.zBar := by
      funext i
      simp [cssLiftOuter, mod2Dot_ite_bit, C₂.hAnticomm]
    rw [hfun]; exact C₁.hzBar_not_CZperp
  hAnticomm := by
    rw [mod2Dot_eq_sum_cssBlockSlice]
    have hpt : ∀ i : Fin n₁,
        mod2Dot (cssBlockSlice (cssLiftOuter C₁.xBar C₂.xBar) i)
          (cssBlockSlice (cssLiftOuter C₁.zBar C₂.zBar) i) =
          C₁.xBar i * C₁.zBar i := by
      intro i
      simp [cssLiftOuter, mod2Dot_bit_ite, mod2Dot_ite_bit, C₂.hAnticomm]
    simp_rw [hpt]
    exact C₁.hAnticomm
  hOneLogical c hc := by
    have hblk_cz : ∀ (i₀ : Fin n₁), ∀ v ∈ C₂.CZperp, mod2Dot (cssBlockSlice c i₀) v = 0 := by
      intro i₀ v hv
      have hmem : cssSingleBlock i₀ v ∈
          Finset.univ.filter (fun w : Qubits (Fin (n₁ * n₂)) =>
            (∀ i : Fin n₁, ∀ u ∈ C₂.CXperp, mod2Dot u (cssBlockSlice w i) = 0) ∧
            (fun i : Fin n₁ => mod2Dot C₂.xBar (cssBlockSlice w i)) ∈ C₁.CZperp) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cssSingleBlock,
          cssBlockSlice_ofBlocks]
        refine ⟨fun i u hu => ?_, ?_⟩
        · split_ifs
          · exact C₂.hOrtho u hu v hv
          · simp
        · have hzero : (fun i : Fin n₁ => mod2Dot C₂.xBar (if i = i₀ then v else 0)) = 0 := by
            funext i
            split_ifs
            · exact C₂.hxBar_in_CZ v hv
            · simp
          rw [hzero]; exact C₁.hZeroZ
      have hdot := hc _ hmem
      rw [mod2Dot_eq_sum_cssBlockSlice, Finset.sum_eq_single i₀] at hdot
      · simpa [cssSingleBlock] using hdot
      · intro i _ hne; simp [cssSingleBlock, hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    let α : Qubits (Fin n₁) := fun i => mod2Dot (cssBlockSlice c i) C₂.zBar
    have hα_cz : ∀ γ ∈ C₁.CZperp, mod2Dot α γ = 0 := by
      intro γ hγ
      have hmem : cssLiftOuter γ C₂.zBar ∈
          Finset.univ.filter (fun w : Qubits (Fin (n₁ * n₂)) =>
            (∀ i : Fin n₁, ∀ u ∈ C₂.CXperp, mod2Dot u (cssBlockSlice w i) = 0) ∧
            (fun i : Fin n₁ => mod2Dot C₂.xBar (cssBlockSlice w i)) ∈ C₁.CZperp) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, cssLiftOuter,
          cssBlockSlice_ofBlocks]
        refine ⟨fun i u hu => ?_, ?_⟩
        · rw [mod2Dot_ite_bit, C₂.hzBar_in_CX u hu, zero_mul]
        · have hfun : (fun i : Fin n₁ => mod2Dot C₂.xBar (if γ i = 1 then C₂.zBar else 0)) = γ := by
            funext i; simp [mod2Dot_ite_bit, C₂.hAnticomm]
          rw [hfun]; exact hγ
      have hdot := hc _ hmem
      rw [mod2Dot_eq_sum_cssBlockSlice] at hdot
      have hpt : ∀ i : Fin n₁,
          mod2Dot (cssBlockSlice c i) (cssBlockSlice (cssLiftOuter γ C₂.zBar) i) = α i * γ i := by
        intro i; simp [cssLiftOuter, mod2Dot_ite_bit, α]
      simp_rw [hpt] at hdot
      exact hdot
    rcases C₁.hOneLogical α hα_cz with h0 | h1
    · left
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hblk_cz, h0⟩
    · right
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cssBlockSlice_add]
      refine ⟨fun i v hv => ?_, ?_⟩
      · rw [mod2Dot_add_left, hblk_cz i v hv, zero_add]
        simp [cssLiftOuter, mod2Dot_bit_ite, C₂.hxBar_in_CZ v hv]
      · have hfun : (fun i : Fin n₁ =>
            mod2Dot (cssBlockSlice c i + cssBlockSlice (cssLiftOuter C₁.xBar C₂.xBar) i) C₂.zBar) =
            α + C₁.xBar := by
          funext i
          rw [mod2Dot_add_left]
          simp [cssLiftOuter, mod2Dot_bit_ite, C₂.hAnticomm, α]
        rw [hfun]; exact h1

theorem hasDualOneLogical_concatCSS {n₁ n₂ : ℕ}
    {C₁ : CSSOneLogicalCode n₁} {C₂ : CSSOneLogicalCode n₂}
    (hDual₁ : HasDualOneLogical C₁) :
    HasDualOneLogical (concatCSS C₁ C₂) := by
  intro w hw
  have hblk_cx : ∀ (i₀ : Fin n₁), ∀ u ∈ C₂.CXperp, mod2Dot u (cssBlockSlice w i₀) = 0 := by
    intro i₀ u hu
    have hmem : cssSingleBlock i₀ u ∈ (concatCSS C₁ C₂).CXperp := by
      simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, cssSingleBlock,
        cssBlockSlice_ofBlocks]
      refine ⟨fun i v hv => ?_, ?_⟩
      · split_ifs
        · exact C₂.hOrtho u hu v hv
        · simp
      · have hzero : (fun i : Fin n₁ => mod2Dot (if i = i₀ then u else 0) C₂.zBar) = 0 := by
          funext i
          split_ifs
          · exact C₂.hzBar_in_CX u hu
          · simp
        rw [hzero]; exact C₁.hZeroX
    have hdot := hw _ hmem
    rw [mod2Dot_eq_sum_cssBlockSlice, Finset.sum_eq_single i₀] at hdot
    · simpa [cssSingleBlock] using hdot
    · intro i _ hne; simp [cssSingleBlock, hne]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  let β : Qubits (Fin n₁) := fun i => mod2Dot C₂.xBar (cssBlockSlice w i)
  have hβ_cx : ∀ α ∈ C₁.CXperp, mod2Dot α β = 0 := by
    intro α hα
    have hmem : cssLiftOuter α C₂.xBar ∈ (concatCSS C₁ C₂).CXperp := by
      simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, cssLiftOuter,
        cssBlockSlice_ofBlocks]
      refine ⟨fun i v hv => ?_, ?_⟩
      · rw [mod2Dot_bit_ite, C₂.hxBar_in_CZ v hv, mul_zero]
      · have hfun : (fun i : Fin n₁ => mod2Dot (if α i = 1 then C₂.xBar else 0) C₂.zBar) = α := by
          funext i; simp [mod2Dot_bit_ite, C₂.hAnticomm]
        rw [hfun]; exact hα
    have hdot := hw _ hmem
    rw [mod2Dot_eq_sum_cssBlockSlice] at hdot
    have hpt : ∀ i : Fin n₁,
        mod2Dot (cssBlockSlice (cssLiftOuter α C₂.xBar) i) (cssBlockSlice w i) = α i * β i := by
      intro i; simp [cssLiftOuter, mod2Dot_bit_ite, β]
    simp_rw [hpt] at hdot
    exact hdot
  rcases hDual₁ β hβ_cx with h0 | h1
  · left
    simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hblk_cx, h0⟩
  · right
    simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, cssBlockSlice_add]
    refine ⟨fun i u hu => ?_, ?_⟩
    · rw [mod2Dot_add_right, hblk_cx i u hu, zero_add]
      simp [cssLiftOuter, mod2Dot_ite_bit, C₂.hzBar_in_CX u hu]
    · have hfun : (fun i : Fin n₁ =>
          mod2Dot C₂.xBar (cssBlockSlice w i + cssBlockSlice (cssLiftOuter C₁.zBar C₂.zBar) i)) =
          β + C₁.zBar := by
        funext i
        rw [mod2Dot_add_right]
        simp [cssLiftOuter, mod2Dot_ite_bit, C₂.hAnticomm, β]
      rw [hfun]; exact h1

/-- **Multiplicative Quantum Distance Theorem for CSS Concatenation:**
`(d_X(C₁ ∘ C₂), d_Z(C₁ ∘ C₂)) ≥ (d_{X,1} · d_{X,2}, d_{Z,1} · d_{Z,2})`. -/
theorem hasAsymCSSDistance_concatCSS {n₁ n₂ dX₁ dZ₁ dX₂ dZ₂ : ℕ}
    {C₁ : CSSOneLogicalCode n₁} {C₂ : CSSOneLogicalCode n₂}
    (h₁ : HasAsymCSSDistance C₁ dX₁ dZ₁) (h₂ : HasAsymCSSDistance C₂ dX₂ dZ₂) :
    HasAsymCSSDistance (concatCSS C₁ C₂) (dX₁ * dX₂) (dZ₁ * dZ₂) := by
  constructor
  · intro c hc hnot
    have hblk_cz : ∀ (i₀ : Fin n₁), ∀ v ∈ C₂.CZperp, mod2Dot (cssBlockSlice c i₀) v = 0 := by
      intro i₀ v hv
      have hmem : cssSingleBlock i₀ v ∈ (concatCSS C₁ C₂).CZperp := by
        simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, cssSingleBlock,
          cssBlockSlice_ofBlocks]
        refine ⟨fun i u hu => ?_, ?_⟩
        · split_ifs
          · exact C₂.hOrtho u hu v hv
          · simp
        · have hzero : (fun i : Fin n₁ => mod2Dot C₂.xBar (if i = i₀ then v else 0)) = 0 := by
            funext i; split_ifs; exact C₂.hxBar_in_CZ v hv; simp
          rw [hzero]; exact C₁.hZeroZ
      have hdot := hc _ hmem
      rw [mod2Dot_eq_sum_cssBlockSlice, Finset.sum_eq_single i₀] at hdot
      · simpa [cssSingleBlock] using hdot
      · intro i _ hne; simp [cssSingleBlock, hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    let α : Qubits (Fin n₁) := fun i => mod2Dot (cssBlockSlice c i) C₂.zBar
    have hα_cz : ∀ γ ∈ C₁.CZperp, mod2Dot α γ = 0 := by
      intro γ hγ
      have hmem : cssLiftOuter γ C₂.zBar ∈ (concatCSS C₁ C₂).CZperp := by
        simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, cssLiftOuter,
          cssBlockSlice_ofBlocks]
        refine ⟨fun i u hu => ?_, ?_⟩
        · rw [mod2Dot_ite_bit, C₂.hzBar_in_CX u hu, zero_mul]
        · have hfun : (fun i : Fin n₁ => mod2Dot C₂.xBar (if γ i = 1 then C₂.zBar else 0)) = γ := by
            funext i; simp [mod2Dot_ite_bit, C₂.hAnticomm]
          rw [hfun]; exact hγ
      have hdot := hc _ hmem
      rw [mod2Dot_eq_sum_cssBlockSlice] at hdot
      have hpt : ∀ i : Fin n₁,
          mod2Dot (cssBlockSlice c i) (cssBlockSlice (cssLiftOuter γ C₂.zBar) i) = α i * γ i := by
        intro i; simp [cssLiftOuter, mod2Dot_ite_bit, α]
      simp_rw [hpt] at hdot
      exact hdot
    have hα_not : α ∉ C₁.CXperp := by
      intro hα_in
      apply hnot
      simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hblk_cz, hα_in⟩
    have hd1 : dX₁ ≤ hammingWeight α := h₁.1 α hα_cz hα_not
    rw [hammingWeight_eq_sum_cssBlockSlice]
    let S := Finset.univ.filter fun i : Fin n₁ => α i ≠ 0
    calc
      dX₁ * dX₂ ≤ S.card * dX₂ := Nat.mul_le_mul_right dX₂ hd1
      _ = ∑ _i ∈ S, dX₂ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ S, hammingWeight (cssBlockSlice c i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          apply h₂.1 (cssBlockSlice c i) (hblk_cz i)
          intro hcx
          exact hi (C₂.hzBar_in_CX _ hcx)
      _ ≤ ∑ i : Fin n₁, hammingWeight (cssBlockSlice c i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  · intro w hw hnot
    have hblk_cx : ∀ (i₀ : Fin n₁), ∀ u ∈ C₂.CXperp, mod2Dot u (cssBlockSlice w i₀) = 0 := by
      intro i₀ u hu
      have hmem : cssSingleBlock i₀ u ∈ (concatCSS C₁ C₂).CXperp := by
        simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, cssSingleBlock,
          cssBlockSlice_ofBlocks]
        refine ⟨fun i v hv => ?_, ?_⟩
        · split_ifs; exact C₂.hOrtho u hu v hv; simp
        · have hzero : (fun i : Fin n₁ => mod2Dot (if i = i₀ then u else 0) C₂.zBar) = 0 := by
            funext i; split_ifs; exact C₂.hzBar_in_CX u hu; simp
          rw [hzero]; exact C₁.hZeroX
      have hdot := hw _ hmem
      rw [mod2Dot_eq_sum_cssBlockSlice, Finset.sum_eq_single i₀] at hdot
      · simpa [cssSingleBlock] using hdot
      · intro i _ hne; simp [cssSingleBlock, hne]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    let β : Qubits (Fin n₁) := fun i => mod2Dot C₂.xBar (cssBlockSlice w i)
    have hβ_cx : ∀ α ∈ C₁.CXperp, mod2Dot α β = 0 := by
      intro α hα
      have hmem : cssLiftOuter α C₂.xBar ∈ (concatCSS C₁ C₂).CXperp := by
        simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, cssLiftOuter,
          cssBlockSlice_ofBlocks]
        refine ⟨fun i v hv => ?_, ?_⟩
        · rw [mod2Dot_bit_ite, C₂.hxBar_in_CZ v hv, mul_zero]
        · have hfun : (fun i : Fin n₁ => mod2Dot (if α i = 1 then C₂.xBar else 0) C₂.zBar) = α := by
            funext i; simp [mod2Dot_bit_ite, C₂.hAnticomm]
          rw [hfun]; exact hα
      have hdot := hw _ hmem
      rw [mod2Dot_eq_sum_cssBlockSlice] at hdot
      have hpt : ∀ i : Fin n₁,
          mod2Dot (cssBlockSlice (cssLiftOuter α C₂.xBar) i) (cssBlockSlice w i) = α i * β i := by
        intro i; simp [cssLiftOuter, mod2Dot_bit_ite, β]
      simp_rw [hpt] at hdot
      exact hdot
    have hβ_not : β ∉ C₁.CZperp := by
      intro hβ_in
      apply hnot
      simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨hblk_cx, hβ_in⟩
    have hd1 : dZ₁ ≤ hammingWeight β := h₁.2 β hβ_cx hβ_not
    rw [hammingWeight_eq_sum_cssBlockSlice]
    let S := Finset.univ.filter fun i : Fin n₁ => β i ≠ 0
    calc
      dZ₁ * dZ₂ ≤ S.card * dZ₂ := Nat.mul_le_mul_right dZ₂ hd1
      _ = ∑ _i ∈ S, dZ₂ := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ i ∈ S, hammingWeight (cssBlockSlice w i) := by
          refine Finset.sum_le_sum fun i hi => ?_
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hi
          apply h₂.2 (cssBlockSlice w i) (hblk_cx i)
          intro hcz
          exact hi (C₂.hxBar_in_CZ _ hcz)
      _ ≤ ∑ i : Fin n₁, hammingWeight (cssBlockSlice w i) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-! ## 3. Base `1`-Qubit and `3`-Qubit Repetition Codes, `[[9, 1, 3]]` Shor, and `macroShorCode` -/

/-- Trivial `[[1, 1, 1]]` CSS code (`CXperp = {0}`, `CZperp = {0}`, `xBar = 1`, `zBar = 1`). -/
def trivialCSSCode : CSSOneLogicalCode 1 where
  CXperp := Finset.univ.filter fun u => u = 0
  CZperp := Finset.univ.filter fun v => v = 0
  hZeroX := by decide
  hAddX := by decide
  hZeroZ := by decide
  hAddZ := by decide
  hOrtho := by decide
  xBar := fun _ => 1
  zBar := fun _ => 1
  hxBar_in_CZ := by decide
  hxBar_not_CXperp := by decide
  hzBar_in_CX := by decide
  hzBar_not_CZperp := by decide
  hAnticomm := by decide
  hOneLogical := by decide

theorem hasDualOneLogical_trivialCSSCode : HasDualOneLogical trivialCSSCode := by
  unfold HasDualOneLogical trivialCSSCode; decide

theorem hasAsymCSSDistance_trivialCSSCode : HasAsymCSSDistance trivialCSSCode 1 1 := by
  unfold HasAsymCSSDistance trivialCSSCode; decide

/-- Inner `3`-qubit GHZ repetition CSS code (`(d_X, d_Z) = (3, 1)`, `|0_L⟩ = |000⟩`,
`|1_L⟩ = |111⟩`). -/
def innerGHZ3 : CSSOneLogicalCode 3 where
  CXperp := Finset.univ.filter fun u => u = 0
  CZperp := Finset.univ.filter fun v => (∑ i : Fin 3, v i) = 0
  hZeroX := by decide
  hAddX := by decide
  hZeroZ := by decide
  hAddZ := by decide
  hOrtho := by decide
  xBar := fun _ => 1
  zBar := fun i => if i.1 = 0 then 1 else 0
  hxBar_in_CZ := by decide
  hxBar_not_CXperp := by decide
  hzBar_in_CX := by decide
  hzBar_not_CZperp := by decide
  hAnticomm := by decide
  hOneLogical := by decide

theorem hasDualOneLogical_innerGHZ3 : HasDualOneLogical innerGHZ3 := by
  unfold HasDualOneLogical innerGHZ3; decide

theorem hasAsymCSSDistance_innerGHZ3 : HasAsymCSSDistance innerGHZ3 3 1 := by
  unfold HasAsymCSSDistance innerGHZ3; decide

/-- Outer `3`-qubit phase-repetition CSS code (`(d_X, d_Z) = (1, 3)`, `|+_L⟩ = |+++⟩`,
`|-_L⟩ = |---⟩`). -/
def outerPhase3 : CSSOneLogicalCode 3 where
  CXperp := Finset.univ.filter fun u => (∑ i : Fin 3, u i) = 0
  CZperp := Finset.univ.filter fun v => v = 0
  hZeroX := by decide
  hAddX := by decide
  hZeroZ := by decide
  hAddZ := by decide
  hOrtho := by decide
  xBar := fun _ => 1
  zBar := fun _ => 1
  hxBar_in_CZ := by decide
  hxBar_not_CXperp := by decide
  hzBar_in_CX := by decide
  hzBar_not_CZperp := by decide
  hAnticomm := by decide
  hOneLogical := by decide

theorem hasDualOneLogical_outerPhase3 : HasDualOneLogical outerPhase3 := by
  unfold HasDualOneLogical outerPhase3; decide

theorem hasAsymCSSDistance_outerPhase3 : HasAsymCSSDistance outerPhase3 1 3 := by
  unfold HasAsymCSSDistance outerPhase3; decide

/-- Canonical equivalence `Fin 9 ≃ Fin (3 * 3)`. -/
def fin9Equiv : Fin 9 ≃ Fin (3 * 3) := finCongr rfl

/-- Base `[[9, 1, 3]]` Shor CSS code `outerPhase3 ∘ innerGHZ3`. -/
def shor9CSSCode : CSSOneLogicalCode 9 :=
  reindexCSSCode fin9Equiv (concatCSS outerPhase3 innerGHZ3)

theorem hasDualOneLogical_shor9CSSCode : HasDualOneLogical shor9CSSCode :=
  hasDualOneLogical_reindexCSSCode fin9Equiv
    (hasDualOneLogical_concatCSS hasDualOneLogical_outerPhase3)

theorem hasAsymCSSDistance_shor9CSSCode : HasAsymCSSDistance shor9CSSCode 3 3 := by
  unfold shor9CSSCode
  have hmul := hasAsymCSSDistance_concatCSS hasAsymCSSDistance_outerPhase3
    hasAsymCSSDistance_innerGHZ3
  have hre := hasAsymCSSDistance_reindexCSSCode fin9Equiv hmul
  simpa using hre

theorem hasTwoSidedCSSDistance_shor9CSSCode : HasTwoSidedCSSDistance shor9CSSCode 3 :=
  hasTwoSidedCSSDistance_of_asym hasAsymCSSDistance_shor9CSSCode le_rfl le_rfl

/-- Arithmetic index equivalence `Fin (9 ^ (r + 1)) ≃ Fin (9 * 9 ^ r)`. -/
def finNinePowSuccEquiv (r : ℕ) : Fin (9 ^ (r + 1)) ≃ Fin (9 * 9 ^ r) :=
  finCongr (by rw [Nat.pow_succ, Nat.mul_comm])

/-- Arithmetic index equivalence `Fin (3 ^ (r + 1)) ≃ Fin (3 * 3 ^ r)`. -/
def finThreePowSuccEquiv (r : ℕ) : Fin (3 ^ (r + 1)) ≃ Fin (3 * 3 ^ r) :=
  finCongr (by rw [Nat.pow_succ, Nat.mul_comm])

/-- Recursive concatenated `[[9^L, 1, 3^L]]` Shor CSS code `C_B^{⊗ L}`. -/
def concatShorCode : ∀ L : ℕ, CSSOneLogicalCode (9 ^ L)
  | 0 => trivialCSSCode
  | r + 1 => reindexCSSCode (finNinePowSuccEquiv r) (concatCSS shor9CSSCode (concatShorCode r))

theorem hasAsymCSSDistance_concatShorCode :
    ∀ L : ℕ, HasAsymCSSDistance (concatShorCode L) (3 ^ L) (3 ^ L)
  | 0 => hasAsymCSSDistance_trivialCSSCode
  | r + 1 => by
      have ih := hasAsymCSSDistance_concatShorCode r
      have hmul := hasAsymCSSDistance_concatCSS hasAsymCSSDistance_shor9CSSCode ih
      have hre := hasAsymCSSDistance_reindexCSSCode (finNinePowSuccEquiv r) hmul
      have hpow : 3 * 3 ^ r = 3 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      unfold concatShorCode
      simpa only [hpow] using hre

theorem hasTwoSidedCSSDistance_concatShorCode (L : ℕ) :
    HasTwoSidedCSSDistance (concatShorCode L) (3 ^ L) :=
  hasTwoSidedCSSDistance_of_asym (hasAsymCSSDistance_concatShorCode L) le_rfl le_rfl

/-- Recursive `3^L`-qubit outer phase-repetition CSS code (`(d_X, d_Z) = (1, 3^L)`). -/
def outerPhaseRepCode : ∀ L : ℕ, CSSOneLogicalCode (3 ^ L)
  | 0 => trivialCSSCode
  | r + 1 => reindexCSSCode (finThreePowSuccEquiv r) (concatCSS outerPhase3 (outerPhaseRepCode r))

theorem hasAsymCSSDistance_outerPhaseRepCode :
    ∀ L : ℕ, HasAsymCSSDistance (outerPhaseRepCode L) 1 (3 ^ L)
  | 0 => hasAsymCSSDistance_trivialCSSCode
  | r + 1 => by
      have ih := hasAsymCSSDistance_outerPhaseRepCode r
      have hmul := hasAsymCSSDistance_concatCSS hasAsymCSSDistance_outerPhase3 ih
      have hre := hasAsymCSSDistance_reindexCSSCode (finThreePowSuccEquiv r) hmul
      have hpow : 3 * 3 ^ r = 3 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      unfold outerPhaseRepCode
      simpa only [Nat.one_mul, hpow] using hre

private theorem sum_three_pow_one_fin2 :
    ∀ L : ℕ, (∑ _a : Fin (3 ^ L), (1 : Fin 2)) = 1
  | 0 => rfl
  | r + 1 => by
      rw [← Equiv.sum_comp (finThreePowSuccEquiv r).symm,
        ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
      have ih := sum_three_pow_one_fin2 r
      rw [Finset.sum_congr rfl (fun (_ : Fin 3) _ => ih)]
      rfl

/-- Flat `(3^L)`-qubit phase-repetition CSS code (`CXperp = {α | ∑ α = 0}`, `CZperp = {0}`,
`(d_X, d_Z) = (1, 3^L)`), simplifying outer-repetition state factorization to `rfl`. -/
def flatPhaseRepCode (L : ℕ) : CSSOneLogicalCode (3 ^ L) where
  CXperp := Finset.univ.filter fun u : Qubits (Fin (3 ^ L)) => (∑ a : Fin (3 ^ L), u a) = 0
  CZperp := Finset.univ.filter fun v : Qubits (Fin (3 ^ L)) => v = 0
  hZeroX := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Finset.sum_const_zero
  hAddX u hu v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    change (∑ a : Fin (3 ^ L), (u a + v a)) = 0
    rw [Finset.sum_add_distrib, hu, hv, add_zero]
  hZeroZ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  hAddZ u hu v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu hv ⊢
    rw [hu, hv, add_zero]
  hOrtho u _ v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [hv, mod2Dot_zero_right]
  xBar := fun _ => 1
  zBar := fun _ => 1
  hxBar_in_CZ v hv := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
    rw [hv, mod2Dot_zero_right]
  hxBar_not_CXperp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [sum_three_pow_one_fin2 L]; decide
  hzBar_in_CX u hu := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    unfold mod2Dot
    simpa using hu
  hzBar_not_CZperp := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro h
    have h0 := congrFun h ⟨0, Nat.pos_of_ne_zero (pow_ne_zero L (by decide))⟩
    cases h0
  hAnticomm := by
    unfold mod2Dot
    simp only [mul_one]
    exact sum_three_pow_one_fin2 L
  hOneLogical c _ := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h0 : (∑ a : Fin (3 ^ L), c a) = 0
    · exact Or.inl h0
    · right
      have h1 : (∑ a : Fin (3 ^ L), c a) = 1 := by
        rcases fin2_eq_zero_or_one (∑ a : Fin (3 ^ L), c a) with hz | ho
        · exact absurd hz h0
        · exact ho
      change (∑ a : Fin (3 ^ L), (c a + 1)) = 0
      rw [Finset.sum_add_distrib, h1, sum_three_pow_one_fin2 L]
      rfl

theorem hasAsymCSSDistance_flatPhaseRepCode (L : ℕ) :
    HasAsymCSSDistance (flatPhaseRepCode L) 1 (3 ^ L) := by
  constructor
  · intro c _ hnot
    have hne : ∃ a : Fin (3 ^ L), c a ≠ 0 := by
      by_contra hall
      push Not at hall
      have hc0 : c = 0 := funext hall
      exact hnot (hc0 ▸ (flatPhaseRepCode L).hZeroX)
    rcases hne with ⟨a₀, ha₀⟩
    unfold hammingWeight
    exact Finset.card_pos.2 ⟨a₀, Finset.mem_filter.2 ⟨Finset.mem_univ a₀, ha₀⟩⟩
  · intro w hw hnot
    simp only [flatPhaseRepCode, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    have hex : ∃ a₀ : Fin (3 ^ L), w a₀ = 1 := by
      by_contra hall
      apply hnot
      funext a
      rcases fin2_eq_zero_or_one (w a) with h0 | h1
      · exact h0
      · exfalso; exact hall ⟨a, h1⟩
    rcases hex with ⟨a₀, ha₀⟩
    have hall1 : ∀ a : Fin (3 ^ L), w a = 1 := by
      intro a
      by_cases ha : a = a₀
      · subst ha; exact ha₀
      · let pair : Qubits (Fin (3 ^ L)) := fun x => if x = a ∨ x = a₀ then 1 else 0
        have hpair : pair ∈ (flatPhaseRepCode L).CXperp := by
          simp only [flatPhaseRepCode, Finset.mem_filter, Finset.mem_univ, true_and, pair]
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
          have hset : (Finset.univ.filter fun x : Fin (3 ^ L) => x = a ∨ x = a₀) = {a, a₀} := by
            ext x; simp
          rw [hset, Finset.sum_pair ha]; decide
        have hdot := hw pair hpair
        unfold mod2Dot at hdot
        have hsplit : (∑ i : Fin (3 ^ L), pair i * w i) = w a + w a₀ := by
          have hterm : ∀ i : Fin (3 ^ L), pair i * w i =
              (if i = a then w a else 0) + (if i = a₀ then w a₀ else 0) := by
            intro i
            by_cases hia : i = a
            · subst hia; simp [pair, ha]
            · by_cases hia0 : i = a₀
              · subst hia0; simp [pair, Ne.symm ha]
              · simp [pair, hia, hia0]
          simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_eq']
          simp
        rw [hsplit, ha₀] at hdot
        exact fin2_eq_one_of_add_one_eq_zero hdot
    unfold hammingWeight
    have huniv : (Finset.univ.filter fun a : Fin (3 ^ L) => w a ≠ 0) = Finset.univ := by
      ext a; simp [hall1 a]
    rw [huniv, Finset.card_univ, Fintype.card_fin]

/-- Macroscopic `[[3^L · 9^L, 1, 3^L]]` outer-repeated concatenated Shor CSS code
`OuterRep(3^L) ∘ C_B^{⊗ L}`. -/
def macroShorCode (L : ℕ) : CSSOneLogicalCode (3 ^ L * 9 ^ L) :=
  concatCSS (flatPhaseRepCode L) (concatShorCode L)

theorem hasTwoSidedCSSDistance_macroShorCode (L : ℕ) :
    HasTwoSidedCSSDistance (macroShorCode L) (3 ^ L) := by
  have hmul := hasAsymCSSDistance_concatCSS
    (hasAsymCSSDistance_flatPhaseRepCode L) (hasAsymCSSDistance_concatShorCode L)
  refine hasTwoSidedCSSDistance_of_asym hmul (by simp) ?_
  have hpos : 1 ≤ 3 ^ L := Nat.one_le_pow L 3 (by decide)
  exact Nat.le_mul_of_pos_left (3 ^ L) hpos

/-- Minimum-weight logical-`X` representative predicate `c + C.xBar ∈ C.CXperp` with
exact Hamming weight `dX`. -/
def HasExactLogicalXRep {m : ℕ} (C : CSSOneLogicalCode m) (dX : ℕ) : Prop :=
  ∃ c : Qubits (Fin m), c + C.xBar ∈ C.CXperp ∧ hammingWeight c = dX

theorem hasExactLogicalXRep_to_witness {m dX : ℕ} {C : CSSOneLogicalCode m}
    (h : HasExactLogicalXRep C dX) :
    ∃ xMin : Qubits (Fin m),
      (∀ v ∈ C.CZperp, mod2Dot xMin v = 0) ∧ xMin ∉ C.CXperp ∧ hammingWeight xMin = dX := by
  rcases h with ⟨c, hcx, hwt⟩
  refine ⟨c, ?_, ?_, hwt⟩
  · intro v hv
    have hsum : c = (c + C.xBar) + C.xBar := (qubits_add_cancel_right c C.xBar).symm
    rw [hsum, mod2Dot_add_left, C.hOrtho _ hcx _ hv, C.hxBar_in_CZ _ hv, add_zero]
  · intro hc
    have hx : C.xBar = c + (c + C.xBar) := by
      rw [← add_assoc, qubits_add_self, zero_add]
    exact C.hxBar_not_CXperp (hx ▸ C.hAddX _ hc _ hcx)

theorem hasExactLogicalXRep_reindexCSSCode {m m' dX : ℕ} (e : Fin m' ≃ Fin m)
    {C : CSSOneLogicalCode m} (h : HasExactLogicalXRep C dX) :
    HasExactLogicalXRep (reindexCSSCode e C) dX := by
  rcases h with ⟨c, hcx, hwt⟩
  refine ⟨pullQubits e c, ?_, ?_⟩
  · simp [reindexCSSCode, pullQubits_add, pullQubits_symm_apply, hcx]
  · rw [← hwt]; exact (hammingWeight_pullQubits e c)

theorem hasExactLogicalXRep_concatCSS {n₁ n₂ d₁ d₂ : ℕ}
    {C₁ : CSSOneLogicalCode n₁} {C₂ : CSSOneLogicalCode n₂}
    (h₁ : HasExactLogicalXRep C₁ d₁) (h₂ : HasExactLogicalXRep C₂ d₂) :
    HasExactLogicalXRep (concatCSS C₁ C₂) (d₁ * d₂) := by
  rcases h₁ with ⟨α, hα, hwt₁⟩
  rcases h₂ with ⟨c₂, hc₂, hwt₂⟩
  have hc₂_cz : ∀ v ∈ C₂.CZperp, mod2Dot c₂ v = 0 := by
    intro v hv
    have hsum : c₂ = (c₂ + C₂.xBar) + C₂.xBar := (qubits_add_cancel_right c₂ C₂.xBar).symm
    rw [hsum, mod2Dot_add_left, C₂.hOrtho _ hc₂ _ hv, C₂.hxBar_in_CZ _ hv, add_zero]
  have hc₂_zbar : mod2Dot c₂ C₂.zBar = 1 := by
    have hsum : c₂ = (c₂ + C₂.xBar) + C₂.xBar := (qubits_add_cancel_right c₂ C₂.xBar).symm
    rw [hsum, mod2Dot_add_left, C₂.hzBar_in_CX _ hc₂, zero_add, C₂.hAnticomm]
  refine ⟨cssLiftOuter α c₂, ?_, ?_⟩
  · simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, cssBlockSlice_add,
      cssLiftOuter, cssBlockSlice_ofBlocks]
    refine ⟨fun i v hv => ?_, ?_⟩
    · rw [mod2Dot_add_left, mod2Dot_bit_ite, hc₂_cz v hv, mul_zero, zero_add,
        mod2Dot_bit_ite, C₂.hxBar_in_CZ v hv, mul_zero]
    · have hfun : (fun i : Fin n₁ =>
          mod2Dot ((if α i = 1 then c₂ else 0) + (if C₁.xBar i = 1 then C₂.xBar else 0))
            C₂.zBar) = α + C₁.xBar := by
        funext i
        rw [mod2Dot_add_left, mod2Dot_bit_ite, hc₂_zbar, mul_one,
          mod2Dot_bit_ite, C₂.hAnticomm, mul_one]
        rfl
      rw [hfun]; exact hα
  · rw [hammingWeight_eq_sum_cssBlockSlice]
    have hblk : ∀ i : Fin n₁,
        hammingWeight (cssBlockSlice (cssLiftOuter α c₂) i) =
          (if α i ≠ 0 then 1 else 0) * d₂ := by
      intro i
      simp only [cssLiftOuter, cssBlockSlice_ofBlocks]
      rcases fin2_eq_zero_or_one (α i) with h0 | h1
      · simp [h0, hammingWeight]
      · simp [h1, hwt₂]
    simp_rw [hblk, ← Finset.sum_mul]
    have hcard : (∑ i : Fin n₁, if α i ≠ 0 then 1 else 0) = hammingWeight α := by
      unfold hammingWeight; rw [Finset.card_filter]
    rw [hcard, hwt₁]

theorem hasExactLogicalXRep_shor9CSSCode : HasExactLogicalXRep shor9CSSCode 3 := by
  unfold shor9CSSCode
  have hOut : HasExactLogicalXRep outerPhase3 1 :=
    ⟨fun i => if i.1 = 0 then 1 else 0, by decide, by decide⟩
  have hIn : HasExactLogicalXRep innerGHZ3 3 :=
    ⟨fun _ => 1, by decide, by decide⟩
  simpa using hasExactLogicalXRep_reindexCSSCode fin9Equiv
    (hasExactLogicalXRep_concatCSS hOut hIn)

theorem hasExactLogicalXRep_concatShorCode :
    ∀ L : ℕ, HasExactLogicalXRep (concatShorCode L) (3 ^ L)
  | 0 => ⟨fun _ => 1, by decide, by decide⟩
  | r + 1 => by
      have hmul := hasExactLogicalXRep_concatCSS hasExactLogicalXRep_shor9CSSCode
        (hasExactLogicalXRep_concatShorCode r)
      have hpow : 3 * 3 ^ r = 3 ^ (r + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      unfold concatShorCode
      simpa only [hpow] using hasExactLogicalXRep_reindexCSSCode (finNinePowSuccEquiv r) hmul

theorem hasExactLogicalXRep_flatPhaseRepCode (L : ℕ) :
    HasExactLogicalXRep (flatPhaseRepCode L) 1 := by
  let i₀ : Fin (3 ^ L) := ⟨0, Nat.pos_of_ne_zero (pow_ne_zero L (by decide))⟩
  refine ⟨fun i => if i = i₀ then 1 else 0, ?_, ?_⟩
  · simp only [flatPhaseRepCode, Finset.mem_filter, Finset.mem_univ, true_and]
    change (∑ a : Fin (3 ^ L), ((if a = i₀ then (1 : Fin 2) else 0) + 1)) = 0
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, sum_three_pow_one_fin2 L]
    rfl
  · unfold hammingWeight
    have hset : (Finset.univ.filter fun i : Fin (3 ^ L) =>
        (if i = i₀ then (1 : Fin 2) else 0) ≠ 0) = {i₀} := by
      ext i; by_cases hi : i = i₀ <;> simp [hi]
    rw [hset, Finset.card_singleton]

theorem exists_minWeight_logicalX_macroShorCode (L : ℕ) :
    ∃ xMin : Qubits (Fin (3 ^ L * 9 ^ L)),
      (∀ v ∈ (macroShorCode L).CZperp, mod2Dot xMin v = 0) ∧
      xMin ∉ (macroShorCode L).CXperp ∧
      hammingWeight xMin = 3 ^ L := by
  apply hasExactLogicalXRep_to_witness
  have hmul := hasExactLogicalXRep_concatCSS
    (hasExactLogicalXRep_flatPhaseRepCode L) (hasExactLogicalXRep_concatShorCode L)
  simpa [macroShorCode] using hmul

/-! ## 4. Logical State Factorization, `IsConcatShorCZ` Characterization, and Bit-Sum Parity -/

theorem card_cxperp_reindexCSSCode {m m' : ℕ} (e : Fin m' ≃ Fin m) (C : CSSOneLogicalCode m) :
    (reindexCSSCode e C).CXperp.card = C.CXperp.card := by
  unfold reindexCSSCode; dsimp only
  refine Finset.card_bij (fun u _ => pullQubits e.symm u) ?_ ?_ ?_
  · intro u hu; simpa using hu
  · intro u₁ _ u₂ _ h
    have := congrArg (pullQubits e) h
    simpa using this
  · intro v hv
    refine ⟨pullQubits e v, by simpa using hv, by simp⟩

theorem cssLogicalZero_reindexCSSCode {m m' : ℕ} (e : Fin m' ≃ Fin m) (C : CSSOneLogicalCode m)
    (y : Qubits (Fin m')) :
    cssLogicalZero (reindexCSSCode e C) y = cssLogicalZero C (pullQubits e.symm y) := by
  unfold cssLogicalZero
  rw [card_cxperp_reindexCSSCode]
  have hmem : (y ∈ (reindexCSSCode e C).CXperp) ↔ (pullQubits e.symm y ∈ C.CXperp) := by
    simp [reindexCSSCode]
  by_cases h : pullQubits e.symm y ∈ C.CXperp
  · have h' : y ∈ (reindexCSSCode e C).CXperp := hmem.2 h
    simp [h, h']
  · have h' : y ∉ (reindexCSSCode e C).CXperp := fun hy => h (hmem.1 hy)
    simp [h, h']

theorem cssLogicalOne_reindexCSSCode {m m' : ℕ} (e : Fin m' ≃ Fin m) (C : CSSOneLogicalCode m)
    (y : Qubits (Fin m')) :
    cssLogicalOne (reindexCSSCode e C) y = cssLogicalOne C (pullQubits e.symm y) := by
  unfold cssLogicalOne
  rw [card_cxperp_reindexCSSCode]
  have hmem : (y + (reindexCSSCode e C).xBar ∈ (reindexCSSCode e C).CXperp) ↔
      (pullQubits e.symm y + C.xBar ∈ C.CXperp) := by
    simp [reindexCSSCode]
  by_cases h : pullQubits e.symm y + C.xBar ∈ C.CXperp
  · have h' : y + (reindexCSSCode e C).xBar ∈ (reindexCSSCode e C).CXperp := hmem.2 h
    simp [h, h']
  · have h' : y + (reindexCSSCode e C).xBar ∉ (reindexCSSCode e C).CXperp := fun hy => h (hmem.1 hy)
    simp [h, h']

theorem cssLogicalPhase_reindexCSSCode {m m' : ℕ} (e : Fin m' ≃ Fin m) (C : CSSOneLogicalCode m)
    (b : Fin 2) (y : Qubits (Fin m')) :
    cssLogicalPhase (reindexCSSCode e C) b y = cssLogicalPhase C b (pullQubits e.symm y) := by
  unfold cssLogicalPhase
  rw [cssLogicalZero_reindexCSSCode, cssLogicalOne_reindexCSSCode]

theorem cxperp_pos {m : ℕ} (C : CSSOneLogicalCode m) : 0 < C.CXperp.card :=
  Finset.card_pos.2 ⟨0, C.hZeroX⟩

/-- Stabilizer cardinality multiplication `|(C₁ ∘ C₂).CXperp| = |C₁.CXperp| · |C₂.CXperp|^{n₁}`. -/
theorem card_cxperp_concatCSS {n₁ n₂ : ℕ}
    (C₁ : CSSOneLogicalCode n₁) (C₂ : CSSOneLogicalCode n₂) :
    (concatCSS C₁ C₂).CXperp.card = C₁.CXperp.card * (C₂.CXperp.card) ^ n₁ := by
  let F : C₁.CXperp × (Fin n₁ → C₂.CXperp) → Qubits (Fin (n₁ * n₂)) :=
    fun p => cssOfBlocks fun i => (p.2 i).1 + (if p.1.1 i = 1 then C₂.xBar else 0)
  have hcard_prod : Fintype.card (C₁.CXperp × (Fin n₁ → C₂.CXperp)) =
      C₁.CXperp.card * (C₂.CXperp.card) ^ n₁ := by
    rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin]
  rw [← hcard_prod, ← Finset.card_univ]
  symm
  refine Finset.card_bij (fun p _ => F p) ?_ ?_ ?_
  · intro p _
    simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, F, cssBlockSlice_ofBlocks]
    refine ⟨fun i v hv => ?_, ?_⟩
    · rw [mod2Dot_add_left, C₂.hOrtho _ (p.2 i).2 _ hv, zero_add,
        mod2Dot_bit_ite, C₂.hxBar_in_CZ v hv, mul_zero]
    · have hfun : (fun i : Fin n₁ =>
          mod2Dot ((p.2 i).1 + (if p.1.1 i = 1 then C₂.xBar else 0)) C₂.zBar) = p.1.1 := by
        funext i
        rw [mod2Dot_add_left, C₂.hzBar_in_CX _ (p.2 i).2, zero_add,
          mod2Dot_bit_ite, C₂.hAnticomm, mul_one]
      rw [hfun]; exact p.1.2
  · intro p₁ _ p₂ _ heq
    have hα : p₁.1.1 = p₂.1.1 := by
      funext i
      have hblk := congrArg (fun u => mod2Dot (cssBlockSlice u i) C₂.zBar) heq
      simp only [F, cssBlockSlice_ofBlocks, mod2Dot_add_left, C₂.hzBar_in_CX _ (p₁.2 i).2,
        C₂.hzBar_in_CX _ (p₂.2 i).2, zero_add, mod2Dot_bit_ite, C₂.hAnticomm, mul_one] at hblk
      exact hblk
    have hp1 : p₁.1 = p₂.1 := Subtype.ext hα
    refine Prod.ext hp1 (funext fun i => Subtype.ext ?_)
    have hblk := congrArg (fun u => cssBlockSlice u i) heq
    simp only [F, cssBlockSlice_ofBlocks, hα] at hblk
    have hadd := congrArg (· + (if p₂.1.1 i = 1 then C₂.xBar else 0)) hblk
    simpa [qubits_add_cancel_right] using hadd
  · intro u hu
    simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let α : Qubits (Fin n₁) := fun i => mod2Dot (cssBlockSlice u i) C₂.zBar
    refine ⟨(⟨α, hu.2⟩, fun i =>
        ⟨cssBlockSlice u i + (if α i = 1 then C₂.xBar else 0),
         css_decomp_of_ortho_czperp C₂ (hu.1 i)⟩),
      Finset.mem_univ _, ?_⟩
    dsimp only [F]
    have hblk : (fun i : Fin n₁ =>
        (cssBlockSlice u i + (if α i = 1 then C₂.xBar else 0)) +
          (if α i = 1 then C₂.xBar else 0)) = cssBlockSlice u := by
      funext i; exact qubits_add_cancel_right _ _
    rw [hblk, cssOfBlocks_blockSlice]

theorem mem_concatCSS_cxperp_iff {n₁ n₂ : ℕ}
    (C₁ : CSSOneLogicalCode n₁) (C₂ : CSSOneLogicalCode n₂) (u : Qubits (Fin (n₁ * n₂))) :
    u ∈ (concatCSS C₁ C₂).CXperp ↔
      ∃ α ∈ C₁.CXperp, ∀ i : Fin n₁,
        (if α i = 0 then cssBlockSlice u i ∈ C₂.CXperp
         else cssBlockSlice u i + C₂.xBar ∈ C₂.CXperp) := by
  constructor
  · intro hu
    simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    let α : Qubits (Fin n₁) := fun i => mod2Dot (cssBlockSlice u i) C₂.zBar
    refine ⟨α, hu.2, fun i => ?_⟩
    have hiff := css_mem_cxperp_iff_zBar C₂ (hu.1 i)
    rcases fin2_eq_zero_or_one (α i) with h0 | h1
    · simp only [h0, ↓reduceIte]; exact hiff.1.2 h0
    · simp only [h1, one_ne_zero, ↓reduceIte]; exact hiff.2.2 h1
  · rintro ⟨α, hα, hblk⟩
    simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and]
    have hcz : ∀ (i : Fin n₁), ∀ v ∈ C₂.CZperp, mod2Dot (cssBlockSlice u i) v = 0 := by
      intro i v hv
      have hi := hblk i
      rcases fin2_eq_zero_or_one (α i) with h0 | h1
      · simp only [h0, ↓reduceIte] at hi
        exact C₂.hOrtho _ hi _ hv
      · simp only [h1, one_ne_zero, ↓reduceIte] at hi
        have hdot := C₂.hOrtho _ hi _ hv
        rw [mod2Dot_add_left, C₂.hxBar_in_CZ v hv, add_zero] at hdot
        exact hdot
    refine ⟨hcz, ?_⟩
    have heq : (fun i : Fin n₁ => mod2Dot (cssBlockSlice u i) C₂.zBar) = α := by
      funext i
      have hiff := css_mem_cxperp_iff_zBar C₂ (hcz i)
      have hi := hblk i
      rcases fin2_eq_zero_or_one (α i) with h0 | h1
      · simp only [h0, ↓reduceIte] at hi
        rw [hiff.1.1 hi, h0]
      · simp only [h1, one_ne_zero, ↓reduceIte] at hi
        rw [hiff.2.1 hi, h1]
    rw [heq]; exact hα

theorem cssLogical_inner_disjoint {m : ℕ} (C : CSSOneLogicalCode m) (v : Qubits (Fin m)) :
    ¬ (v ∈ C.CXperp ∧ v + C.xBar ∈ C.CXperp) := by
  rintro ⟨h0, h1⟩
  have hx := C.hAddX _ h0 _ h1
  have heq : v + (v + C.xBar) = C.xBar := by rw [← add_assoc, qubits_add_self, zero_add]
  rw [heq] at hx
  exact C.hxBar_not_CXperp hx

private theorem real_sqrt_pow {x : ℝ} (hx : 0 ≤ x) :
    ∀ n : ℕ, Real.sqrt (x ^ n) = (Real.sqrt x) ^ n
  | 0 => by simp
  | n + 1 => by
      rw [pow_succ, Real.sqrt_mul (pow_nonneg hx n), real_sqrt_pow hx n, pow_succ]

/-- Logical `|0_L⟩` factorization across `concatCSS C₁ C₂`. -/
theorem cssLogicalZero_concatCSS {n₁ n₂ : ℕ}
    (C₁ : CSSOneLogicalCode n₁) (C₂ : CSSOneLogicalCode n₂) (u : Qubits (Fin (n₁ * n₂))) :
    cssLogicalZero (concatCSS C₁ C₂) u =
      ∑ α : Qubits (Fin n₁),
        cssLogicalZero C₁ α *
          ∏ i : Fin n₁,
            (if α i = 0 then cssLogicalZero C₂ (cssBlockSlice u i)
             else cssLogicalOne C₂ (cssBlockSlice u i)) := by
  have hnorm :
      (((Real.sqrt ((concatCSS C₁ C₂).CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt (C₁.CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) *
        ∏ _i : Fin n₁, (((Real.sqrt (C₂.CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) := by
    rw [card_cxperp_concatCSS, Nat.cast_mul, Nat.cast_pow,
      Real.sqrt_mul (Nat.cast_nonneg _), real_sqrt_pow (Nat.cast_nonneg _) n₁,
      mul_inv, ← inv_pow, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast; rfl
  by_cases hu : u ∈ (concatCSS C₁ C₂).CXperp
  · rcases (mem_concatCSS_cxperp_iff C₁ C₂ u).1 hu with ⟨α₀, hα₀, hblk₀⟩
    unfold cssLogicalZero
    simp only [hu, ↓reduceIte]
    rw [Finset.sum_eq_single α₀]
    · simp only [hα₀, ↓reduceIte, hnorm]
      congr 1
      refine Finset.prod_congr rfl fun i _ => ?_
      have hi := hblk₀ i
      rcases fin2_eq_zero_or_one (α₀ i) with h0 | h1
      · simp [h0] at hi ⊢; simp [hi]
      · simp [h1, cssLogicalOne] at hi ⊢; simp [hi]
    · intro α _ hne
      have hex : ∃ i : Fin n₁, α i ≠ α₀ i := by
        by_contra hall; apply hne; funext i; by_contra h; exact hall ⟨i, h⟩
      rcases hex with ⟨i₀, hi₀⟩
      have hzero_i : (if α i₀ = 0 then
          (if cssBlockSlice u i₀ ∈ C₂.CXperp then
            (((Real.sqrt (C₂.CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) else 0)
        else cssLogicalOne C₂ (cssBlockSlice u i₀)) = 0 := by
        have hi := hblk₀ i₀
        rcases fin2_eq_zero_or_one (α₀ i₀) with h0 | h1
        · have ha1 : α i₀ = 1 := by
            rcases fin2_eq_zero_or_one (α i₀) with hz | ho
            · exact absurd (hz.trans h0.symm) hi₀
            · exact ho
          simp only [h0, ↓reduceIte] at hi
          have hnot : cssBlockSlice u i₀ + C₂.xBar ∉ C₂.CXperp :=
            fun h1' => cssLogical_inner_disjoint C₂ _ ⟨hi, h1'⟩
          simp [ha1, cssLogicalOne, hnot]
        · have ha0 : α i₀ = 0 := by
            rcases fin2_eq_zero_or_one (α i₀) with hz | ho
            · exact hz
            · exact absurd (ho.trans h1.symm) hi₀
          simp only [h1, one_ne_zero, ↓reduceIte] at hi
          have hnot : cssBlockSlice u i₀ ∉ C₂.CXperp :=
            fun h0' => cssLogical_inner_disjoint C₂ _ ⟨h0', hi⟩
          simp [ha0, hnot]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_i, mul_zero]
    · intro h; exact absurd (Finset.mem_univ α₀) h
  · unfold cssLogicalZero
    simp only [hu, ↓reduceIte]
    symm
    refine Finset.sum_eq_zero fun α _ => ?_
    by_cases hα : α ∈ C₁.CXperp
    · simp only [hα, ↓reduceIte]
      have hnot_all : ¬ ∀ i : Fin n₁,
          (if α i = 0 then cssBlockSlice u i ∈ C₂.CXperp
           else cssBlockSlice u i + C₂.xBar ∈ C₂.CXperp) :=
        fun hall => hu ((mem_concatCSS_cxperp_iff C₁ C₂ u).2 ⟨α, hα, hall⟩)
      push Not at hnot_all
      rcases hnot_all with ⟨i₀, hi₀⟩
      have hzero_i : (if α i₀ = 0 then
          (if cssBlockSlice u i₀ ∈ C₂.CXperp then
            (((Real.sqrt (C₂.CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) else 0)
        else cssLogicalOne C₂ (cssBlockSlice u i₀)) = 0 := by
        rcases fin2_eq_zero_or_one (α i₀) with h0 | h1
        · simp [h0] at hi₀ ⊢; simp [hi₀]
        · simp [h1, cssLogicalOne] at hi₀ ⊢; simp [hi₀]
      rw [Finset.prod_eq_zero (Finset.mem_univ i₀) hzero_i, mul_zero]
    · simp [hα]

/-- Logical `|1_L⟩` factorization across `concatCSS C₁ C₂`. -/
theorem cssLogicalOne_concatCSS {n₁ n₂ : ℕ}
    (C₁ : CSSOneLogicalCode n₁) (C₂ : CSSOneLogicalCode n₂) (u : Qubits (Fin (n₁ * n₂))) :
    cssLogicalOne (concatCSS C₁ C₂) u =
      ∑ α : Qubits (Fin n₁),
        cssLogicalOne C₁ α *
          ∏ i : Fin n₁,
            (if α i = 0 then cssLogicalZero C₂ (cssBlockSlice u i)
             else cssLogicalOne C₂ (cssBlockSlice u i)) := by
  have hdef : cssLogicalOne (concatCSS C₁ C₂) u =
      cssLogicalZero (concatCSS C₁ C₂) (u + (concatCSS C₁ C₂).xBar) := rfl
  rw [hdef, cssLogicalZero_concatCSS]
  rw [← Equiv.sum_comp (Equiv.addRight C₁.xBar)]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hadd_eq : Equiv.addRight C₁.xBar α = α + C₁.xBar := rfl
  rw [hadd_eq]
  have h1 : cssLogicalZero C₁ (α + C₁.xBar) = cssLogicalOne C₁ α := rfl
  rw [h1]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have hsl : cssBlockSlice (u + (concatCSS C₁ C₂).xBar) i =
      cssBlockSlice u i + (if C₁.xBar i = 1 then C₂.xBar else 0) := by
    simp [concatCSS, cssLiftOuter]
  rw [hsl]
  change (if α i + C₁.xBar i = 0 then
      cssLogicalZero C₂ (cssBlockSlice u i + if C₁.xBar i = 1 then C₂.xBar else 0)
    else cssLogicalOne C₂ (cssBlockSlice u i + if C₁.xBar i = 1 then C₂.xBar else 0)) = _
  rcases fin2_eq_zero_or_one (C₁.xBar i) with hx0 | hx1
  · simp [hx0]
  · rcases fin2_eq_zero_or_one (α i) with ha0 | ha1
    · have hsum : (0 : Fin 2) + 1 = 1 := rfl
      simp only [hx1, ha0, hsum, one_ne_zero, ↓reduceIte]
      unfold cssLogicalOne cssLogicalZero
      rw [qubits_add_cancel_right]
    · have hsum : (1 : Fin 2) + 1 = 0 := rfl
      simp only [hx1, ha1, hsum, one_ne_zero, ↓reduceIte]
      rfl

theorem cssLogicalPhase_concatCSS {n₁ n₂ : ℕ}
    (C₁ : CSSOneLogicalCode n₁) (C₂ : CSSOneLogicalCode n₂) (b : Fin 2)
    (u : Qubits (Fin (n₁ * n₂))) :
    cssLogicalPhase (concatCSS C₁ C₂) b u =
      ∑ α : Qubits (Fin n₁),
        cssLogicalPhase C₁ b α *
          ∏ i : Fin n₁,
            (if α i = 0 then cssLogicalZero C₂ (cssBlockSlice u i)
             else cssLogicalOne C₂ (cssBlockSlice u i)) := by
  unfold cssLogicalPhase
  rw [cssLogicalZero_concatCSS, cssLogicalOne_concatCSS, mul_add,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

theorem card_cxperp_flatPhaseRepCode (L : ℕ) :
    (flatPhaseRepCode L).CXperp.card = 2 ^ (3 ^ L - 1) := by
  have hpos : 0 < 3 ^ L := Nat.pos_of_ne_zero (pow_ne_zero L (by decide))
  let i₀ : Fin (3 ^ L) := ⟨0, hpos⟩
  let S1 := Finset.univ.filter fun u : Qubits (Fin (3 ^ L)) => (∑ a : Fin (3 ^ L), u a) = 1
  have hbij : (flatPhaseRepCode L).CXperp.card = S1.card := by
    refine Finset.card_bij (fun u _ => Function.update u i₀ (u i₀ + 1)) ?_ ?_ ?_
    · intro u hu
      simp only [flatPhaseRepCode, Finset.mem_filter, Finset.mem_univ, true_and] at hu
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and]
      have hdiff : (∑ a : Fin (3 ^ L), Function.update u i₀ (u i₀ + 1) a) =
          (∑ a : Fin (3 ^ L), u a) + 1 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
          ← Finset.add_sum_erase _ u (Finset.mem_univ i₀)]
        simp only [Function.update_self]
        have herase : ∑ x ∈ Finset.univ.erase i₀, Function.update u i₀ (u i₀ + 1) x =
            ∑ x ∈ Finset.univ.erase i₀, u x :=
          Finset.sum_congr rfl fun x hx =>
            Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
        rw [herase]
        abel
      rw [hdiff, hu, zero_add]
    · intro u₁ _ u₂ _ heq
      funext a
      by_cases ha : a = i₀
      · subst ha
        have h0 := congrFun heq i₀
        simp only [Function.update_self] at h0
        have := congrArg (· + 1) h0
        simpa [add_assoc] using this
      · have h := congrFun heq a
        simpa [Function.update_of_ne ha] using h
    · intro v hv
      simp only [S1, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨Function.update v i₀ (v i₀ + 1), ?_, ?_⟩
      · simp only [flatPhaseRepCode, Finset.mem_filter, Finset.mem_univ, true_and]
        have hdiff : (∑ a : Fin (3 ^ L), Function.update v i₀ (v i₀ + 1) a) =
            (∑ a : Fin (3 ^ L), v a) + 1 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
            ← Finset.add_sum_erase _ v (Finset.mem_univ i₀)]
          simp only [Function.update_self]
          have herase : ∑ x ∈ Finset.univ.erase i₀, Function.update v i₀ (v i₀ + 1) x =
              ∑ x ∈ Finset.univ.erase i₀, v x :=
            Finset.sum_congr rfl fun x hx =>
              Function.update_of_ne (Finset.ne_of_mem_erase hx) _ _
          rw [herase]
          abel
        rw [hdiff, hv]; decide
      · funext a
        by_cases ha : a = i₀
        · subst ha; simp [add_assoc]
        · simp [Function.update_of_ne ha]
  have hdisj : Disjoint (flatPhaseRepCode L).CXperp S1 := by
    rw [Finset.disjoint_left]
    intro u hu0 hu1
    simp only [flatPhaseRepCode, S1, Finset.mem_filter, Finset.mem_univ, true_and] at hu0 hu1
    rw [hu0] at hu1; cases hu1
  have hunion : (flatPhaseRepCode L).CXperp ∪ S1 = Finset.univ := by
    ext u
    simp only [Finset.mem_union, flatPhaseRepCode, S1, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    exact fin2_eq_zero_or_one (∑ a : Fin (3 ^ L), u a)
  have hcard_u := Finset.card_union_of_disjoint hdisj
  rw [hunion, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← hbij]
    at hcard_u
  have hpow : 2 ^ (3 ^ L) = 2 * 2 ^ (3 ^ L - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, Nat.pow_succ, Nat.mul_comm]
  omega

theorem bitSign_sum_fin2 {ι : Type*} [Fintype ι] (α : Qubits ι) :
    (∏ i : ι, (if α i = 0 then (1 : ℂ) else -1)) =
      if (∑ i : ι, α i) = 0 then (1 : ℂ) else -1 := by
  classical
  have hgen : ∀ (S : Finset ι),
      (∏ i ∈ S, (if α i = 0 then (1 : ℂ) else -1)) =
        if (∑ i ∈ S, α i) = 0 then (1 : ℂ) else -1 := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
        rcases fin2_eq_zero_or_one (α a) with ha0 | ha1 <;>
          rcases fin2_eq_zero_or_one (∑ i ∈ s, α i) with hs0 | hs1
        · simp [ha0, hs0]
        · simp [ha0, hs1]
        · have : (1 : Fin 2) + 0 = 1 := rfl
          simp [ha1, hs0, this]
        · have : (1 : Fin 2) + 1 = 0 := rfl
          simp [ha1, hs1, this]
  exact hgen Finset.univ

theorem cssLogicalPhase_flatPhaseRepCode (L : ℕ) (b : Fin 2) (α : Qubits (Fin (3 ^ L))) :
    cssLogicalPhase (flatPhaseRepCode L) b α =
      ∏ a : Fin (3 ^ L),
        (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
          (if b = 0 then 1 else (if α a = 0 then 1 else -1)) := by
  have hpos : 0 < 3 ^ L := Nat.pos_of_ne_zero (pow_ne_zero L (by decide))
  have hnorm :
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) *
        (((Real.sqrt ((flatPhaseRepCode L).CXperp.card : ℝ))⁻¹ : ℝ) : ℂ) =
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ (3 ^ L) := by
    rw [card_cxperp_flatPhaseRepCode, Nat.cast_pow, Nat.cast_ofNat,
      real_sqrt_pow (by norm_num) (3 ^ L - 1), ← inv_pow]
    push_cast
    conv_rhs => rw [← Nat.sub_add_cancel hpos, pow_succ, mul_comm]
  have hones : (∑ _a : Fin (3 ^ L), (1 : Fin 2)) = 1 := sum_three_pow_one_fin2 L
  have hxmem : (α + (flatPhaseRepCode L).xBar ∈ (flatPhaseRepCode L).CXperp) ↔
      (∑ a : Fin (3 ^ L), α a) = 1 := by
    simp only [flatPhaseRepCode, Finset.mem_filter, Finset.mem_univ, true_and]
    change (∑ a : Fin (3 ^ L), (α a + 1)) = 0 ↔ _
    rw [Finset.sum_add_distrib, hones]
    rcases fin2_eq_zero_or_one (∑ a : Fin (3 ^ L), α a) with h0 | h1
    · rw [h0]; decide
    · rw [h1]; decide
  have h0mem : (α ∈ (flatPhaseRepCode L).CXperp) ↔ (∑ a : Fin (3 ^ L), α a) = 0 := by
    simp [flatPhaseRepCode]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  unfold cssLogicalPhase cssLogicalZero cssLogicalOne
  rcases fin2_eq_zero_or_one b with hb0 | hb1
  · subst hb0
    simp only [↓reduceIte, Finset.prod_const_one, mul_one]
    rcases fin2_eq_zero_or_one (∑ a : Fin (3 ^ L), α a) with hs0 | hs1
    · have hm0 : α ∈ (flatPhaseRepCode L).CXperp := h0mem.2 hs0
      have hm1 : α + (flatPhaseRepCode L).xBar ∉ (flatPhaseRepCode L).CXperp := by
        rw [hxmem, hs0]; decide
      simp only [hm0, hm1, ↓reduceIte, mul_zero, add_zero]; exact hnorm
    · have hm0 : α ∉ (flatPhaseRepCode L).CXperp := by rw [h0mem, hs1]; decide
      have hm1 : α + (flatPhaseRepCode L).xBar ∈ (flatPhaseRepCode L).CXperp := hxmem.2 hs1
      simp only [hm0, hm1, ↓reduceIte, one_mul, zero_add]; exact hnorm
  · subst hb1
    simp only [one_ne_zero, ↓reduceIte]
    rw [bitSign_sum_fin2]
    rcases fin2_eq_zero_or_one (∑ a : Fin (3 ^ L), α a) with hs0 | hs1
    · have hm0 : α ∈ (flatPhaseRepCode L).CXperp := h0mem.2 hs0
      have hm1 : α + (flatPhaseRepCode L).xBar ∉ (flatPhaseRepCode L).CXperp := by
        rw [hxmem, hs0]; decide
      simp only [hm0, hm1, hs0, ↓reduceIte, mul_zero, add_zero, mul_one]; exact hnorm
    · have hm0 : α ∉ (flatPhaseRepCode L).CXperp := by rw [h0mem, hs1]; decide
      have hm1 : α + (flatPhaseRepCode L).xBar ∈ (flatPhaseRepCode L).CXperp := hxmem.2 hs1
      simp only [hm0, hm1, hs1, one_ne_zero, ↓reduceIte, zero_add]
      linear_combination -hnorm

/-- **Exact `3^L`-Branch Product Factorization of `cssLogicalPhase (macroShorCode L)`:**
`|±_L(macroShorCode L)⟩ = ⨂_{a : Fin (3^L)} |±_L(concatShorCode L)⟩`. -/
theorem cssLogicalPhase_macroShorCode (L : ℕ) (b : Fin 2)
    (u : Qubits (Fin (3 ^ L * 9 ^ L))) :
    cssLogicalPhase (macroShorCode L) b u =
      ∏ a : Fin (3 ^ L), cssLogicalPhase (concatShorCode L) b (cssBlockSlice u a) := by
  unfold macroShorCode
  rw [cssLogicalPhase_concatCSS]
  simp_rw [cssLogicalPhase_flatPhaseRepCode, ← Finset.prod_mul_distrib]
  let g : Fin (3 ^ L) → Fin 2 → ℂ := fun a bit =>
    ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (if b = 0 then 1 else if bit = 0 then 1 else -1)) *
      (if bit = 0 then cssLogicalZero (concatShorCode L) (cssBlockSlice u a)
       else cssLogicalOne (concatShorCode L) (cssBlockSlice u a))
  change (∑ x : Qubits (Fin (3 ^ L)), ∏ a : Fin (3 ^ L), g a (x a)) = _
  rw [← Fintype.prod_sum g]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Fin.sum_univ_two]
  dsimp only [g]
  rcases fin2_eq_zero_or_one b with hb0 | hb1
  · subst hb0; simp [cssLogicalPhase]; ring
  · subst hb1; simp [cssLogicalPhase]; ring

theorem cssBlockSlice_pullQubits_ninePow {r : ℕ} (c : Qubits (Fin (9 ^ (r + 1))))
    (a b : Fin 3) :
    cssBlockSlice (pullQubits (finNinePowSuccEquiv r).symm c)
      (fin9Equiv.symm (finProdFinEquiv (a, b))) = concatSubBlock c a b := by
  funext i
  unfold cssBlockSlice pullQubits concatSubBlock finNinePowSuccEquiv fin9Equiv
  congr 1
  ext
  simp [finProdFinEquiv]
  ring

private theorem ortho_innerGHZ3_czperp_iff (w : Qubits (Fin 3)) :
    (∀ v ∈ innerGHZ3.CZperp, mod2Dot w v = 0) ↔ (∀ b : Fin 3, w b = w 0) := by
  revert w; decide

theorem ortho_shor9CSSCode_czperp_iff (u : Qubits (Fin 9)) :
    (∀ v ∈ shor9CSSCode.CZperp, mod2Dot u v = 0) ↔
      (∀ a b : Fin 3,
        u (fin9Equiv.symm (finProdFinEquiv (a, b))) =
          u (fin9Equiv.symm (finProdFinEquiv (a, 0)))) := by
  let u' := pullQubits fin9Equiv.symm u
  have hre : (∀ v ∈ shor9CSSCode.CZperp, mod2Dot u v = 0) ↔
      (∀ w ∈ (concatCSS outerPhase3 innerGHZ3).CZperp, mod2Dot u' w = 0) := by
    constructor
    · intro hu w hw
      have hmem : pullQubits fin9Equiv w ∈ shor9CSSCode.CZperp := by
        simp [shor9CSSCode, reindexCSSCode, hw]
      have hd := hu _ hmem
      rwa [← mod2Dot_pullQubits fin9Equiv.symm u (pullQubits fin9Equiv w),
        pullQubits_symm_apply] at hd
    · intro hu' v hv
      simp only [shor9CSSCode, reindexCSSCode, Finset.mem_filter, Finset.mem_univ,
        true_and] at hv
      rw [← mod2Dot_pullQubits fin9Equiv.symm u v]
      exact hu' _ hv
  rw [hre]
  have hslice : ∀ a b : Fin 3, cssBlockSlice u' a b =
      u (fin9Equiv.symm (finProdFinEquiv (a, b))) := fun _ _ => rfl
  constructor
  · intro hu' a
    have ha : ∀ v ∈ innerGHZ3.CZperp, mod2Dot (cssBlockSlice u' a) v = 0 := by
      intro v hv
      have hmem : cssSingleBlock a v ∈ (concatCSS outerPhase3 innerGHZ3).CZperp := by
        simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and, cssSingleBlock,
          cssBlockSlice_ofBlocks]
        refine ⟨fun i x hx => ?_, ?_⟩
        · split_ifs; exact innerGHZ3.hOrtho x hx v hv; simp
        · have hz : (fun i : Fin 3 => mod2Dot innerGHZ3.xBar (if i = a then v else 0)) = 0 := by
            funext i; split_ifs; exact innerGHZ3.hxBar_in_CZ v hv; simp
          rw [hz]; exact outerPhase3.hZeroZ
      have hd := hu' _ hmem
      rw [mod2Dot_eq_sum_cssBlockSlice, Finset.sum_eq_single a] at hd
      · simpa [cssSingleBlock] using hd
      · intro i _ hne; simp [cssSingleBlock, hne]
      · intro h; exact absurd (Finset.mem_univ a) h
    simpa only [hslice] using (ortho_innerGHZ3_czperp_iff (cssBlockSlice u' a)).1 ha
  · intro hconst w hw
    simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    have hw0 : (fun i : Fin 3 => mod2Dot innerGHZ3.xBar (cssBlockSlice w i)) = 0 := by
      have := hw.2
      simp only [outerPhase3, Finset.mem_filter, Finset.mem_univ, true_and] at this
      exact this
    rw [mod2Dot_eq_sum_cssBlockSlice]
    refine Finset.sum_eq_zero fun a _ => ?_
    have ha : ∀ v ∈ innerGHZ3.CZperp, mod2Dot (cssBlockSlice u' a) v = 0 :=
      (ortho_innerGHZ3_czperp_iff (cssBlockSlice u' a)).2 (fun b => hconst a b)
    have hdec := css_decomp_of_ortho_czperp innerGHZ3 ha
    have h0 := hw.1 a _ hdec
    rw [mod2Dot_add_left, mod2Dot_bit_ite] at h0
    have hw0a : mod2Dot innerGHZ3.xBar (cssBlockSlice w a) = 0 := congrFun hw0 a
    rwa [hw0a, mul_zero, add_zero] at h0

theorem mod2Dot_shor9CSSCode_zBar (u : Qubits (Fin 9)) :
    mod2Dot u shor9CSSCode.zBar =
      ∑ a : Fin 3, u (fin9Equiv.symm (finProdFinEquiv (a, 0))) := by
  unfold shor9CSSCode
  change mod2Dot u (pullQubits fin9Equiv (concatCSS outerPhase3 innerGHZ3).zBar) = _
  rw [← mod2Dot_pullQubits fin9Equiv.symm, pullQubits_symm_apply]
  change mod2Dot (pullQubits fin9Equiv.symm u)
    (cssLiftOuter outerPhase3.zBar innerGHZ3.zBar) = _
  rw [mod2Dot_eq_sum_cssBlockSlice]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hz1 : outerPhase3.zBar a = 1 := rfl
  simp only [cssLiftOuter, cssBlockSlice_ofBlocks, hz1, ↓reduceIte]
  unfold mod2Dot innerGHZ3 cssBlockSlice pullQubits
  rw [Fin.sum_univ_three]
  dsimp only
  simp

/-- Exact identification `(C_Z^⊥(concatShorCode L))^⊥ = IsConcatShorCZ L` and
`mod2Dot c (concatShorCode L).zBar = concatShorSign L c`. -/
theorem ortho_concatShorCode_czperp_and_zBar :
    ∀ (L : ℕ) (c : Qubits (Fin (9 ^ L))),
      ((∀ v ∈ (concatShorCode L).CZperp, mod2Dot c v = 0) ↔ IsConcatShorCZ L c) ∧
      (IsConcatShorCZ L c → mod2Dot c (concatShorCode L).zBar = concatShorSign L c)
  | 0, c => by
      constructor
      · simp [concatShorCode, trivialCSSCode, IsConcatShorCZ]
      · intro _
        change (∑ i : Fin 1, c i * (1 : Fin 2)) = c ⟨0, Nat.one_pos⟩
        rw [Fin.sum_univ_one, mul_one]
        rfl
  | r + 1, c => by
      let c' := pullQubits (finNinePowSuccEquiv r).symm c
      have hortho_re :
          (∀ v ∈ (concatShorCode (r + 1)).CZperp, mod2Dot c v = 0) ↔
            (∀ w ∈ (concatCSS shor9CSSCode (concatShorCode r)).CZperp, mod2Dot c' w = 0) := by
        constructor
        · intro hc w hw
          have hmem : pullQubits (finNinePowSuccEquiv r) w ∈ (concatShorCode (r + 1)).CZperp := by
            simp [concatShorCode, reindexCSSCode, hw]
          have hdot := hc _ hmem
          rwa [← mod2Dot_pullQubits (finNinePowSuccEquiv r).symm c
            (pullQubits (finNinePowSuccEquiv r) w), pullQubits_symm_apply] at hdot
        · intro hc' v hv
          simp only [concatShorCode, reindexCSSCode, Finset.mem_filter, Finset.mem_univ,
            true_and] at hv
          rw [← mod2Dot_pullQubits (finNinePowSuccEquiv r).symm c v]
          exact hc' _ hv
      have hortho_concat :
          (∀ w ∈ (concatCSS shor9CSSCode (concatShorCode r)).CZperp, mod2Dot c' w = 0) ↔
            (∀ k : Fin 9, ∀ v ∈ (concatShorCode r).CZperp,
              mod2Dot (cssBlockSlice c' k) v = 0) ∧
            (∀ γ ∈ shor9CSSCode.CZperp,
              mod2Dot (fun k : Fin 9 => mod2Dot (cssBlockSlice c' k) (concatShorCode r).zBar) γ =
                0) := by
        constructor
        · intro hc'
          rcases (concatCSS shor9CSSCode (concatShorCode r)).hOneLogical c' hc' with h0 | h1
          · simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and] at h0
            exact ⟨h0.1, fun γ hγ => shor9CSSCode.hOrtho _ h0.2 _ hγ⟩
          · simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and,
              cssBlockSlice_add] at h1
            have h1_blk : ∀ (k : Fin 9), ∀ v ∈ (concatShorCode r).CZperp,
                mod2Dot (cssBlockSlice c' k) v = 0 := by
              intro k v hv
              have h0k := h1.1 k v hv
              rw [mod2Dot_add_left] at h0k
              have hxb : mod2Dot
                  (cssBlockSlice (cssLiftOuter shor9CSSCode.xBar (concatShorCode r).xBar) k) v =
                    0 := by
                simp [cssLiftOuter, mod2Dot_bit_ite, (concatShorCode r).hxBar_in_CZ v hv]
              rwa [hxb, add_zero] at h0k
            refine ⟨h1_blk, fun γ hγ => ?_⟩
            have hd := shor9CSSCode.hOrtho _ h1.2 _ hγ
            have hfun : (fun k : Fin 9 =>
                mod2Dot (cssBlockSlice c' k +
                  cssBlockSlice (cssLiftOuter shor9CSSCode.xBar (concatShorCode r).xBar) k)
                  (concatShorCode r).zBar) =
                (fun k => mod2Dot (cssBlockSlice c' k) (concatShorCode r).zBar) +
                  shor9CSSCode.xBar := by
              funext k
              rw [mod2Dot_add_left]
              simp [cssLiftOuter, mod2Dot_bit_ite, (concatShorCode r).hAnticomm]
            rw [hfun, mod2Dot_add_left, shor9CSSCode.hxBar_in_CZ γ hγ, add_zero] at hd
            exact hd
        · rintro ⟨hblk, hα⟩ w hw
          simp only [concatCSS, Finset.mem_filter, Finset.mem_univ, true_and] at hw
          rw [mod2Dot_eq_sum_cssBlockSlice]
          have hpt : ∀ k : Fin 9,
              mod2Dot (cssBlockSlice c' k) (cssBlockSlice w k) =
                mod2Dot (cssBlockSlice c' k) (concatShorCode r).zBar *
                  mod2Dot (concatShorCode r).xBar (cssBlockSlice w k) := by
            intro k
            have hdec := css_decomp_of_ortho_czperp (concatShorCode r) (hblk k)
            have h0 := hw.1 k _ hdec
            rw [mod2Dot_add_left, mod2Dot_bit_ite] at h0
            exact fin2_eq_of_add_eq_zero h0
          simp_rw [hpt]
          exact hα _ hw.2
      have hiff : (∀ v ∈ (concatShorCode (r + 1)).CZperp, mod2Dot c v = 0) ↔
          IsConcatShorCZ (r + 1) c := by
        rw [hortho_re, hortho_concat, ortho_shor9CSSCode_czperp_iff]
        unfold IsConcatShorCZ
        constructor
        · rintro ⟨hblk, hrep⟩
          have hsub : ∀ a b : Fin 3, IsConcatShorCZ r (concatSubBlock c a b) := by
            intro a b
            rw [← cssBlockSlice_pullQubits_ninePow c a b]
            exact (ortho_concatShorCode_czperp_and_zBar r _).1.1 (hblk _)
          refine ⟨hsub, fun a b => ?_⟩
          have hzb0 := (ortho_concatShorCode_czperp_and_zBar r _).2 (hsub a 0)
          have hzbb := (ortho_concatShorCode_czperp_and_zBar r _).2 (hsub a b)
          have heq0 := cssBlockSlice_pullQubits_ninePow c a 0
          have heqb := cssBlockSlice_pullQubits_ninePow c a b
          dsimp only [c'] at hrep
          rw [← hzb0, ← hzbb, ← heqb, ← heq0]
          exact hrep a b
        · rintro ⟨hsub, hrep⟩
          have hblk : ∀ k : Fin 9, ∀ v ∈ (concatShorCode r).CZperp,
              mod2Dot (cssBlockSlice c' k) v = 0 := by
            intro k
            let ab := finProdFinEquiv.symm (fin9Equiv k)
            have hk : k = fin9Equiv.symm (finProdFinEquiv ab) := by
              dsimp only [ab]
              rw [finProdFinEquiv.apply_symm_apply, fin9Equiv.symm_apply_apply]
            rw [hk, cssBlockSlice_pullQubits_ninePow c ab.1 ab.2]
            exact (ortho_concatShorCode_czperp_and_zBar r _).1.2 (hsub ab.1 ab.2)
          refine ⟨hblk, fun a b => ?_⟩
          dsimp only [c']
          rw [cssBlockSlice_pullQubits_ninePow c a b, cssBlockSlice_pullQubits_ninePow c a 0,
            (ortho_concatShorCode_czperp_and_zBar r _).2 (hsub a b),
            (ortho_concatShorCode_czperp_and_zBar r _).2 (hsub a 0)]
          exact hrep a b
      refine ⟨hiff, fun hcz => ?_⟩
      unfold concatShorCode
      change mod2Dot c (pullQubits (finNinePowSuccEquiv r)
        (concatCSS shor9CSSCode (concatShorCode r)).zBar) = concatShorSign (r + 1) c
      rw [← mod2Dot_pullQubits (finNinePowSuccEquiv r).symm, pullQubits_symm_apply]
      change mod2Dot c' (cssLiftOuter shor9CSSCode.zBar (concatShorCode r).zBar) = _
      rw [mod2Dot_eq_sum_cssBlockSlice]
      have hpt : ∀ k : Fin 9,
          mod2Dot (cssBlockSlice c' k)
            (cssBlockSlice (cssLiftOuter shor9CSSCode.zBar (concatShorCode r).zBar) k) =
          mod2Dot (cssBlockSlice c' k) (concatShorCode r).zBar * shor9CSSCode.zBar k := by
        intro k; simp [cssLiftOuter, mod2Dot_ite_bit]
      simp_rw [hpt]
      change mod2Dot (fun k : Fin 9 => mod2Dot (cssBlockSlice c' k) (concatShorCode r).zBar)
        shor9CSSCode.zBar = _
      rw [mod2Dot_shor9CSSCode_zBar]
      unfold concatShorSign
      refine Finset.sum_congr rfl fun a _ => ?_
      rcases hcz with ⟨hsub, hrep⟩
      dsimp only [c']
      rw [cssBlockSlice_pullQubits_ninePow c a 0,
        (ortho_concatShorCode_czperp_and_zBar r _).2 (hsub a 0),
        hrep a 1, hrep a 2, maj3_const]

/-- **Bit-Sum Parity Equals `concatShorSign` on `C_Z`:**
For every `c` satisfying `IsConcatShorCZ L c`, `(∑ i : Fin (9 ^ L), c i) = concatShorSign L c`. -/
theorem sum_bits_eq_concatShorSign :
    ∀ (L : ℕ) {c : Qubits (Fin (9 ^ L))},
      IsConcatShorCZ L c → (∑ i : Fin (9 ^ L), c i) = concatShorSign L c
  | 0, c, _ => by
      unfold concatShorSign
      exact Fin.sum_univ_one c
  | r + 1, c, ⟨hsub, hrep⟩ => by
      rw [← Equiv.sum_comp (finNinePowSuccEquiv r).symm,
        ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type,
        ← Equiv.sum_comp fin9Equiv.symm, ← Equiv.sum_comp finProdFinEquiv,
        Fintype.sum_prod_type]
      unfold concatShorSign
      refine Finset.sum_congr rfl fun a _ => ?_
      have hterm : ∀ b : Fin 3,
          (∑ j : Fin (9 ^ r),
            c ((finNinePowSuccEquiv r).symm
              (finProdFinEquiv (fin9Equiv.symm (finProdFinEquiv (a, b)), j)))) =
          concatShorSign r (concatSubBlock c a 0) := by
        intro b
        have heq : (fun j : Fin (9 ^ r) =>
            c ((finNinePowSuccEquiv r).symm
              (finProdFinEquiv (fin9Equiv.symm (finProdFinEquiv (a, b)), j)))) =
            concatSubBlock c a b := cssBlockSlice_pullQubits_ninePow c a b
        rw [heq, sum_bits_eq_concatShorSign r (hsub a b), hrep a b]
      simp_rw [hterm]
      rw [Fin.sum_univ_three, hrep a 1, hrep a 2, maj3_const]
      rcases fin2_eq_zero_or_one (concatShorSign r (concatSubBlock c a 0)) with h0 | h1
      · rw [h0]; decide
      · rw [h1]; decide

theorem mem_concatShorCode_cxperp_iff (L : ℕ) (c : Qubits (Fin (9 ^ L))) :
    (c ∈ (concatShorCode L).CXperp ↔ IsConcatShorCZ L c ∧ concatShorSign L c = 0) ∧
    (c + (concatShorCode L).xBar ∈ (concatShorCode L).CXperp ↔
      IsConcatShorCZ L c ∧ concatShorSign L c = 1) := by
  by_cases hcz : IsConcatShorCZ L c
  · have hortho := (ortho_concatShorCode_czperp_and_zBar L c).1.2 hcz
    have hzb := (ortho_concatShorCode_czperp_and_zBar L c).2 hcz
    have hiff := css_mem_cxperp_iff_zBar (concatShorCode L) hortho
    rw [hzb] at hiff
    exact ⟨⟨fun h => ⟨hcz, hiff.1.1 h⟩, fun h => hiff.1.2 h.2⟩,
           ⟨fun h => ⟨hcz, hiff.2.1 h⟩, fun h => hiff.2.2 h.2⟩⟩
  · have hnot0 : c ∉ (concatShorCode L).CXperp := by
      intro h0
      apply hcz
      exact (ortho_concatShorCode_czperp_and_zBar L c).1.1 fun v hv =>
        (concatShorCode L).hOrtho c h0 v hv
    have hnot1 : c + (concatShorCode L).xBar ∉ (concatShorCode L).CXperp := by
      intro h1
      apply hcz
      refine (ortho_concatShorCode_czperp_and_zBar L c).1.1 fun v hv => ?_
      have hd := (concatShorCode L).hOrtho _ h1 v hv
      rw [mod2Dot_add_left, (concatShorCode L).hxBar_in_CZ v hv, add_zero] at hd
      exact hd
    simp [hcz, hnot0, hnot1]

/-- **Mid-Circuit Cut-Sign Flip Identity:** `(-1)^{concatShorSign L c} · |+_L⟩(c) = |-_L⟩(c)`. -/
theorem concatShorSign_mul_cssLogicalPhase_zero (L : ℕ) (c : Qubits (Fin (9 ^ L))) :
    (if concatShorSign L c = 0 then (1 : ℂ) else -1) *
      cssLogicalPhase (concatShorCode L) 0 c =
    cssLogicalPhase (concatShorCode L) 1 c := by
  rcases mem_concatShorCode_cxperp_iff L c with ⟨h0iff, h1iff⟩
  unfold cssLogicalPhase cssLogicalZero cssLogicalOne
  by_cases hcz : IsConcatShorCZ L c
  · rcases fin2_eq_zero_or_one (concatShorSign L c) with hs0 | hs1
    · have hm0 : c ∈ (concatShorCode L).CXperp := h0iff.2 ⟨hcz, hs0⟩
      have hm1 : c + (concatShorCode L).xBar ∉ (concatShorCode L).CXperp := by
        rw [h1iff]; rintro ⟨_, h1⟩; rw [hs0] at h1; cases h1
      simp [hs0, hm0, hm1]
    · have hm0 : c ∉ (concatShorCode L).CXperp := by
        rw [h0iff]; rintro ⟨_, h0⟩; rw [hs1] at h0; cases h0
      have hm1 : c + (concatShorCode L).xBar ∈ (concatShorCode L).CXperp := h1iff.2 ⟨hcz, hs1⟩
      simp [hs1, hm0, hm1]
  · have hm0 : c ∉ (concatShorCode L).CXperp := fun h => hcz (h0iff.1 h).1
    have hm1 : c + (concatShorCode L).xBar ∉ (concatShorCode L).CXperp := fun h => hcz (h1iff.1 h).1
    simp [hm0, hm1]

/-- **Transversal Magic-Witness Flip Identity:** `(∏ᵢ (-1)^{cᵢ}) · |+_L⟩(c) = |-_L⟩(c)`. -/
theorem prod_bitSign_mul_cssLogicalPhase_zero (L : ℕ) (c : Qubits (Fin (9 ^ L))) :
    (∏ i : Fin (9 ^ L), (if c i = 0 then (1 : ℂ) else -1)) *
      cssLogicalPhase (concatShorCode L) 0 c =
    cssLogicalPhase (concatShorCode L) 1 c := by
  rw [bitSign_sum_fin2]
  by_cases hcz : IsConcatShorCZ L c
  · rw [sum_bits_eq_concatShorSign L hcz]
    exact concatShorSign_mul_cssLogicalPhase_zero L c
  · rcases mem_concatShorCode_cxperp_iff L c with ⟨h0iff, h1iff⟩
    have hm0 : c ∉ (concatShorCode L).CXperp := fun h => hcz (h0iff.1 h).1
    have hm1 : c + (concatShorCode L).xBar ∉ (concatShorCode L).CXperp := fun h => hcz (h1iff.1 h).1
    unfold cssLogicalPhase cssLogicalZero cssLogicalOne
    simp [hm0, hm1]

end

end TruthMines.Results.ConcatenatedFaultTolerantVerifierBarrier
