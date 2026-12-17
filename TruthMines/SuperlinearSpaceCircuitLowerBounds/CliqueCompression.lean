import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import TruthMines.SuperlinearSpaceCircuitLowerBounds.CrossingWireSlices
import TruthMines.SuperlinearSpaceCircuitLowerBounds.MartingaleDerandomization

/-!
# Multi-Slice Clique Compression and `d`-Round Iterated Contraction

This module combines the `(w + 1)`-slice `+2` polynomial crossing-wire decomposition
(`CrossingWireSlices.lean`) with the exact natural-number multiplicative Doob martingale
derandomization (`MartingaleDerandomization.lean`) to compress an `N = g²`-site clique (`g = k b`,
`b = 176 q² bitLen k`) down to a `k`-site clique at any rational compression ratio
`ρ = p / q > 2 - (3 / 4) log₂ 3 = H₂(1 / 4) ≈ 0.811278`, and iterates this contraction across
`d` rounds (`J = k_d → ⋯ → k_0 = R`).
-/

namespace TruthMines.SuperlinearSpaceCircuitLowerBounds

open scoped BigOperators

/-! ## Section 1: Capped `(w + 1)`-Slice Cut Functions and Vector Equality Cuts -/

/-- Equality indicator `[x = y]` in `ZMod 2` for `w`-bit vectors. -/
def boolVecEqZ2 {w : ℕ} (x y : Fin w → Bool) : ZMod 2 :=
  if x = y then 1 else 0

lemma boolVecEqZ2_comm {w : ℕ} (x y : Fin w → Bool) :
    boolVecEqZ2 x y = boolVecEqZ2 y x := by
  unfold boolVecEqZ2
  by_cases h : x = y
  · subst h; rfl
  · have h' : y ≠ x := fun hyx => h hyx.symm
    rw [ite_eq_right h, ite_eq_right h']

lemma boolVecEqZ2_eq_prod {w : ℕ} (x y : Fin w → Bool) :
    boolVecEqZ2 x y = ∏ i : Fin w, boolEqZ2 (x i) (y i) := by
  unfold boolVecEqZ2
  by_cases h : x = y
  · subst h
    rw [ite_eq_left rfl]
    symm
    refine Finset.prod_eq_one fun i _ => ?_
    cases x i <;> rfl
  · rw [ite_eq_right h]
    have hex : ∃ i : Fin w, x i ≠ y i := by
      by_contra hall
      apply h
      funext i
      by_contra hne
      exact hall ⟨i, hne⟩
    rcases hex with ⟨i₀, hi₀⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
    cases hx : x i₀ <;> cases hy : y i₀ <;> simp_all [boolEqZ2]

lemma crossingWire_eq_mul_boolVecEqZ2 (w : ℕ) (x y u v : Fin w → Bool) :
    boolVecEqZ2 x v * boolVecEqZ2 y u = crossingWire w x y u v := by
  rw [crossingWire_eq_prod, boolVecEqZ2_eq_prod, boolVecEqZ2_eq_prod, ← Finset.prod_mul_distrib]

/-- Standard `w`-bit cut of a straight equality test `[x = y] = ∑_{z ∈ {0,1}^w} [x = z][y = z]`. -/
lemma boolVecEqZ2_eq_sum_cut {w : ℕ} (x y : Fin w → Bool) :
    boolVecEqZ2 x y = ∑ z : Fin w → Bool, boolVecEqZ2 x z * boolVecEqZ2 y z := by
  have hterm : ∀ z : Fin w → Bool,
      boolVecEqZ2 x z * boolVecEqZ2 y z = if z = x then boolVecEqZ2 y x else 0 := by
    intro z
    unfold boolVecEqZ2
    by_cases hzx : z = x
    · subst hzx; simp
    · have hxz : x ≠ z := fun h => hzx h.symm
      rw [ite_eq_right hxz, ite_eq_right hzx, zero_mul]
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, boolVecEqZ2_comm x y]

/-- `crossingWire w x y u v` expanded over `Fin (w + 1)` slices. -/
lemma crossingWire_eq_sum_fin_slices (w : ℕ) (x y u v : Fin w → Bool) :
    crossingWire w x y u v = ∑ θ : Fin (w + 1), crossingSlice w θ.val x y u v := by
  rw [crossingWire_eq_sum_slices, ← Fin.sum_univ_eq_sum_range]

/-- Capped slice cut width `min (2 * w) (cutWidth A B m₀ w θ) ≤ 2 * w`. -/
def cappedCutWidth (A B m₀ w θ : ℕ) : ℕ :=
  min (2 * w) (cutWidth A B m₀ w θ)

lemma cappedCutWidth_le_two_mul (A B m₀ w θ : ℕ) :
    cappedCutWidth A B m₀ w θ ≤ 2 * w :=
  min_le_left _ _

lemma cappedCutWidth_le_cutWidth (A B m₀ w θ : ℕ) :
    cappedCutWidth A B m₀ w θ ≤ cutWidth A B m₀ w θ :=
  min_le_right _ _

/-- Symmetric rectangle width upper bound `B * (L(θ) + L(w - θ)) ≤ rectSymmBound A B m₀ w`. -/
def rectSymmBound (A B m₀ w : ℕ) : ℕ :=
  (8 * B - 3 * A) * w + 2 * B * (w / m₀) + 2 * B + 2 * B * cutHeaderLen m₀ w

lemma cappedCutWidth_symm_sum_le {A B m₀ w θ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hθ : θ ≤ w) :
    B * (cappedCutWidth A B m₀ w θ + cappedCutWidth A B m₀ w (w - θ)) ≤
      rectSymmBound A B m₀ w := by
  calc
    B * (cappedCutWidth A B m₀ w θ + cappedCutWidth A B m₀ w (w - θ)) ≤
        B * (cutWidth A B m₀ w θ + cutWidth A B m₀ w (w - θ)) :=
      Nat.mul_le_mul_left B (Nat.add_le_add (cappedCutWidth_le_cutWidth _ _ _ _ _)
        (cappedCutWidth_le_cutWidth _ _ _ _ _))
    _ ≤ rectSymmBound A B m₀ w := cutWidth_symm_sum_le hAB hB hθ

/-- Equivalence `(Fin w → Bool) × (Fin w → Bool) ≃ (Fin (2 * w) → Bool)`. -/
def pairBitsEquiv (w : ℕ) : ((Fin w → Bool) × (Fin w → Bool)) ≃ (Fin (2 * w) → Bool) where
  toFun p j :=
    if hj : j.val < w then
      p.1 ⟨j.val, hj⟩
    else
      p.2 ⟨j.val - w, by have := j.isLt; omega⟩
  invFun z :=
    (fun i => z ⟨i.val, by have := i.isLt; omega⟩,
     fun i => z ⟨w + i.val, by have := i.isLt; omega⟩)
  left_inv p := by
    rcases p with ⟨u, v⟩
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
    · dsimp
      rw [dite_eq_left i.isLt]
    · dsimp
      have hnot : ¬(w + i.val < w) := by omega
      rw [dite_eq_right hnot]
      congr 1
      apply Fin.ext; dsimp; omega
  right_inv z := by
    funext j
    dsimp
    split_ifs with hj
    · rfl
    · congr 1
      apply Fin.ext; dsimp; omega

/-- Computable evaluation of `crossingSlice w θ x y u v` via subset sum over `Fin w → Bool`
(matching `∏_{i < w} (F_i + X G_i)` degree-`θ` coefficient). -/
def crossingSliceExec (w θ : ℕ) (x y u v : Fin w → Bool) : ZMod 2 :=
  ∑ S ∈ (Finset.univ : Finset (Fin w → Bool)).filter (fun S => bitVecWeight S = θ),
    ∏ i : Fin w,
      if S i then atomG (x i) (y i) (u i) (v i) else atomF (x i) (y i) (u i) (v i)

lemma crossingSlice_eq_exec (w θ : ℕ) (x y u v : Fin w → Bool) :
    crossingSlice w θ x y u v = crossingSliceExec w θ x y u v := by
  unfold crossingSlice crossingPoly crossingSliceExec
  -- expand ∏ i : Fin w, (C (atomF ...) + X * C (atomG ...)) over S : Fin w → Bool
  have hprod :
      (∏ i : Fin w,
          (Polynomial.C (atomF (x i) (y i) (u i) (v i)) +
            Polynomial.X * Polynomial.C (atomG (x i) (y i) (u i) (v i)))) =
        ∑ S : Fin w → Bool,
          Polynomial.C (∏ i : Fin w,
            if S i then atomG (x i) (y i) (u i) (v i) else atomF (x i) (y i) (u i) (v i)) *
            Polynomial.X ^ (bitVecWeight S) := by
    let term (i : Fin w) (b : Bool) : Polynomial (ZMod 2) :=
      if b then Polynomial.X * Polynomial.C (atomG (x i) (y i) (u i) (v i))
      else Polynomial.C (atomF (x i) (y i) (u i) (v i))
    have h1 : ∀ i : Fin w,
        Polynomial.C (atomF (x i) (y i) (u i) (v i)) +
          Polynomial.X * Polynomial.C (atomG (x i) (y i) (u i) (v i)) =
        ∑ b : Bool, term i b := by
      intro i
      simp [term, add_comm]
    simp_rw [h1]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    have hfactor : ∀ i : Fin w,
        term i (S i) =
          Polynomial.C (if S i then atomG (x i) (y i) (u i) (v i)
            else atomF (x i) (y i) (u i) (v i)) *
            Polynomial.X ^ (bitToNat (S i)) := by
      intro i
      cases S i <;> simp [term, bitToNat]
    simp_rw [hfactor]
    rw [Finset.prod_mul_distrib, ← map_prod Polynomial.C, Finset.prod_pow_eq_pow_sum]
    rfl
  rw [hprod, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases h : θ = bitVecWeight S
  · subst h; simp
  · have h' : bitVecWeight S ≠ θ := Ne.symm h
    rw [ite_eq_right h, ite_eq_right h']

/-- Capped row-cut top factor on `z : Fin (cappedCutWidth A B m₀ w θ) → Bool` (computable). -/
def cappedRowTop (A B m₀ w θ : ℕ) (hm₀ : 1 ≤ m₀)
    (x y : Fin w → Bool) (z : Fin (cappedCutWidth A B m₀ w θ) → Bool) : ZMod 2 :=
  if hle : cutWidth A B m₀ w θ ≤ 2 * w then
    sliceCutTop A B m₀ w θ hm₀ x y
      (fun i => z ⟨i.val, by
        have hmin : cappedCutWidth A B m₀ w θ = cutWidth A B m₀ w θ := min_eq_right hle
        have := i.isLt; omega⟩)
  else
    let z2 : Fin (2 * w) → Bool := fun i => z ⟨i.val, by
      have hmin : cappedCutWidth A B m₀ w θ = 2 * w := min_eq_left (le_of_not_ge hle)
      have := i.isLt; omega⟩
    let p := (pairBitsEquiv w).symm z2
    boolVecEqZ2 x p.1 * boolVecEqZ2 y p.2

/-- Capped row-cut bottom factor on `z : Fin (cappedCutWidth A B m₀ w θ) → Bool` (computable). -/
def cappedRowBot (A B m₀ w θ : ℕ) (hm₀ : 1 ≤ m₀)
    (u v : Fin w → Bool) (z : Fin (cappedCutWidth A B m₀ w θ) → Bool) : ZMod 2 :=
  if hle : cutWidth A B m₀ w θ ≤ 2 * w then
    sliceCutBot A B m₀ w θ hm₀ u v
      (fun i => z ⟨i.val, by
        have hmin : cappedCutWidth A B m₀ w θ = cutWidth A B m₀ w θ := min_eq_right hle
        have := i.isLt; omega⟩)
  else
    let z2 : Fin (2 * w) → Bool := fun i => z ⟨i.val, by
      have hmin : cappedCutWidth A B m₀ w θ = 2 * w := min_eq_left (le_of_not_ge hle)
      have := i.isLt; omega⟩
    let p := (pairBitsEquiv w).symm z2
    crossingSliceExec w θ p.1 p.2 u v

/-- Helper equivalence `(Fin L₁ → Bool) ≃ (Fin L₂ → Bool)` when `L₁ = L₂`. -/
def castBitVecEquiv {L₁ L₂ : ℕ} (h : L₁ = L₂) : (Fin L₁ → Bool) ≃ (Fin L₂ → Bool) where
  toFun z i := z ⟨i.val, by rw [h]; exact i.isLt⟩
  invFun z i := z ⟨i.val, by rw [← h]; exact i.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem crossingSlice_eq_sum_cappedRow {A B m₀ w θ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hm₀ : 1 ≤ m₀) (hθ : θ ≤ w)
    (x y u v : Fin w → Bool) :
    crossingSlice w θ x y u v =
      ∑ z : Fin (cappedCutWidth A B m₀ w θ) → Bool,
        cappedRowTop A B m₀ w θ hm₀ x y z * cappedRowBot A B m₀ w θ hm₀ u v z := by
  by_cases hle : cutWidth A B m₀ w θ ≤ 2 * w
  · have hmin : cappedCutWidth A B m₀ w θ = cutWidth A B m₀ w θ := min_eq_right hle
    rw [← Equiv.sum_comp (castBitVecEquiv hmin.symm)]
    have hterm : ∀ z : Fin (cutWidth A B m₀ w θ) → Bool,
        cappedRowTop A B m₀ w θ hm₀ x y (castBitVecEquiv hmin.symm z) *
          cappedRowBot A B m₀ w θ hm₀ u v (castBitVecEquiv hmin.symm z) =
        sliceCutTop A B m₀ w θ hm₀ x y z * sliceCutBot A B m₀ w θ hm₀ u v z := by
      intro z
      unfold cappedRowTop cappedRowBot
      rw [dite_eq_left hle, dite_eq_left hle]
      rfl
    simp only [hterm]
    exact crossingSlice_eq_sum_cutStrings hAB hB hm₀ hθ x y u v
  · have hmin : cappedCutWidth A B m₀ w θ = 2 * w := min_eq_left (le_of_not_ge hle)
    let e := (pairBitsEquiv w).trans (castBitVecEquiv hmin.symm)
    rw [← Equiv.sum_comp e]
    have hterm : ∀ p : (Fin w → Bool) × (Fin w → Bool),
        cappedRowTop A B m₀ w θ hm₀ x y (e p) * cappedRowBot A B m₀ w θ hm₀ u v (e p) =
          (boolVecEqZ2 x p.1 * boolVecEqZ2 y p.2) * crossingSlice w θ p.1 p.2 u v := by
      intro p
      unfold cappedRowTop cappedRowBot
      rw [dite_eq_right hle, dite_eq_right hle]
      have hz2 : (fun i : Fin (2 * w) => (e p) ⟨i.val, by rw [hmin]; exact i.isLt⟩) =
          pairBitsEquiv w p := rfl
      dsimp only
      rw [hz2, Equiv.symm_apply_apply, ← crossingSlice_eq_exec]
    simp only [hterm]
    rw [Fintype.sum_prod_type]
    have hsum : ∀ p₁ : Fin w → Bool,
        (∑ p₂ : Fin w → Bool,
            (boolVecEqZ2 x p₁ * boolVecEqZ2 y p₂) * crossingSlice w θ p₁ p₂ u v) =
          if p₁ = x then crossingSlice w θ x y u v else 0 := by
      intro p₁
      unfold boolVecEqZ2
      by_cases hp₁ : p₁ = x
      · subst hp₁
        rw [ite_eq_left rfl]
        have hinner : ∀ p₂ : Fin w → Bool,
            ((1 : ZMod 2) * if y = p₂ then 1 else 0) * crossingSlice w θ p₁ p₂ u v =
              if p₂ = y then crossingSlice w θ p₁ y u v else 0 := by
          intro p₂
          by_cases hp₂ : p₂ = y
          · subst hp₂; simp
          · have hyp₂ : y ≠ p₂ := fun h => hp₂ h.symm
            rw [ite_eq_right hyp₂, ite_eq_right hp₂]; ring
        simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · have hxp₁ : x ≠ p₁ := fun h => hp₁ h.symm
        rw [ite_eq_right hxp₁, ite_eq_right hp₁]
        refine Finset.sum_eq_zero fun p₂ _ => by ring
    simp only [hsum, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- Capped column-cut left factor (reading `x, u` from the left column) of width
`cappedCutWidth A B m₀ w (w - θ)`. -/
def cappedColLeft (A B m₀ w θ : ℕ) (hm₀ : 1 ≤ m₀)
    (x u : Fin w → Bool) (z : Fin (cappedCutWidth A B m₀ w (w - θ)) → Bool) : ZMod 2 :=
  cappedRowTop A B m₀ w (w - θ) hm₀ x (fun i => !(u i)) z

/-- Capped column-cut right factor (reading `y, v` from the right column) of width
`cappedCutWidth A B m₀ w (w - θ)`. -/
def cappedColRight (A B m₀ w θ : ℕ) (hm₀ : 1 ≤ m₀)
    (y v : Fin w → Bool) (z : Fin (cappedCutWidth A B m₀ w (w - θ)) → Bool) : ZMod 2 :=
  cappedRowBot A B m₀ w (w - θ) hm₀ (fun i => !(y i)) v z

theorem crossingSlice_eq_sum_cappedCol {A B m₀ w θ : ℕ}
    (hAB : 2 ^ A ≤ 3 ^ B) (hB : 1 ≤ B) (hm₀ : 1 ≤ m₀) (hθ : θ ≤ w)
    (x y u v : Fin w → Bool) :
    crossingSlice w θ x y u v =
      ∑ z : Fin (cappedCutWidth A B m₀ w (w - θ)) → Bool,
        cappedColLeft A B m₀ w θ hm₀ x u z * cappedColRight A B m₀ w θ hm₀ y v z := by
  have hflip := crossingSlice_colFlip w (w - θ) (Nat.sub_le w θ) x y u v
  rw [Nat.sub_sub_self hθ] at hflip
  rw [← hflip]
  exact crossingSlice_eq_sum_cappedRow hAB hB hm₀ (Nat.sub_le w θ)
    x (fun i => !(u i)) (fun i => !(y i)) v

/-! ## Section 2: `Clique N w` and the Private-Variable Decoupling Identity -/

/-- Unordered pairs of distinct sites `{ p : Fin N × Fin N // p.1 < p.2 }`. -/
abbrev UpperPair (N : ℕ) := { p : Fin N × Fin N // p.1 < p.2 }

/-- Construct an `UpperPair N` from any two distinct indices `i ≠ j : Fin N`. -/
def ordUpperPair {N : ℕ} {i j : Fin N} (hij : i ≠ j) : UpperPair N :=
  if hlt : i < j then
    ⟨(i, j), hlt⟩
  else
    ⟨(j, i), lt_of_le_of_ne (le_of_not_gt hlt) hij.symm⟩

/-- Symmetric pairwise `w`-bit label assignment on an `N`-clique. -/
abbrev LabelAssign (N w : ℕ) := UpperPair N → Fin w → Bool

/-- Incident label view at site `i` from a global symmetric `L : LabelAssign N w`
(setting the unused self-loop `j = i` to `false`). -/
def incidentLabel {N w : ℕ} (L : LabelAssign N w) (i j : Fin N) : Fin w → Bool :=
  if hlt : i < j then
    L ⟨(i, j), hlt⟩
  else if hgt : j < i then
    L ⟨(j, i), hgt⟩
  else
    fun _ => false

lemma incidentLabel_lt {N w : ℕ} (L : LabelAssign N w) {i j : Fin N} (h : i < j) :
    incidentLabel L i j = L ⟨(i, j), h⟩ := by
  unfold incidentLabel
  rw [dite_eq_left h]

lemma incidentLabel_gt {N w : ℕ} (L : LabelAssign N w) {i j : Fin N} (h : j < i) :
    incidentLabel L i j = L ⟨(j, i), h⟩ := by
  unfold incidentLabel
  have hnot : ¬(i < j) := lt_asymm h
  rw [dite_eq_right hnot, dite_eq_left h]

lemma incidentLabel_self {N w : ℕ} (L : LabelAssign N w) (i : Fin N) :
    incidentLabel L i i = fun _ => false := by
  unfold incidentLabel
  have hnot : ¬(i < i) := lt_irrefl i
  rw [dite_eq_right hnot, dite_eq_right hnot]

/-- An `N`-site communication clique of wire width `w` over `ZMod 2` (Williams Definition 2.1). -/
structure Clique (N w : ℕ) where
  site : Fin N → (Fin N → Fin w → Bool) → ZMod 2

/-- Parity value `∑_L ∏_i K.site i (incidentLabel L i) ∈ ZMod 2` of a `Clique N w`. -/
def Clique.value {N w : ℕ} (K : Clique N w) : ZMod 2 :=
  ∑ L : LabelAssign N w, ∏ i : Fin N, K.site i (incidentLabel L i)

/-- Decomposition of a full `N × N` private variable array into upper triangle, diagonal, and
lower triangle. -/
def matrixTriEquiv (N w : ℕ) :
    (Fin N → Fin N → Fin w → Bool) ≃
      LabelAssign N w × (Fin N → Fin w → Bool) × LabelAssign N w where
  toFun ε :=
    (fun p => ε p.1.1 p.1.2,
     fun i => ε i i,
     fun p => ε p.1.2 p.1.1)
  invFun t i j :=
    if hlt : i < j then
      t.1 ⟨(i, j), hlt⟩
    else if hgt : j < i then
      t.2.2 ⟨(j, i), hgt⟩
    else
      t.2.1 i
  left_inv ε := by
    funext i j
    dsimp
    split_ifs with hlt hgt
    · rfl
    · rfl
    · have hij : i = j := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      rw [hij]
  right_inv t := by
    rcases t with ⟨Lup, diag, Llow⟩
    refine Prod.ext (funext fun p => ?_) (Prod.ext (funext fun i => ?_) (funext fun p => ?_))
    · dsimp
      rw [dite_eq_left p.2]
    · dsimp
      have hnot : ¬(i < i) := lt_irrefl i
      rw [dite_eq_right hnot, dite_eq_right hnot]
    · dsimp
      have hnot : ¬(p.1.2 < p.1.1) := lt_asymm p.2
      rw [dite_eq_right hnot, dite_eq_left p.2]

lemma prod_boolVecEqZ2_family {ι : Type} [Fintype ι] [DecidableEq ι] {w : ℕ}
    (a b : ι → Fin w → Bool) :
    (∏ idx : ι, boolVecEqZ2 (a idx) (b idx)) = if b = a then 1 else 0 := by
  by_cases h : b = a
  · subst h
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun idx _ => ?_
    unfold boolVecEqZ2; simp
  · rw [ite_eq_right h]
    have hex : ∃ idx : ι, a idx ≠ b idx := by
      by_contra hall
      apply h
      funext idx
      by_contra hne
      exact hall ⟨idx, Ne.symm hne⟩
    rcases hex with ⟨idx₀, hne₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ idx₀) ?_
    unfold boolVecEqZ2
    rw [ite_eq_right hne₀]

/-- **Step 1 Decoupling Identity**: `K.value` equals the sum over private per-site edge copies
`ε : Fin N → Fin N → Fin w → Bool` with diagonal pins `[ε i i = 0]` and edge equalities
`∏_{i < j} [ε i j = ε j i]`. -/
theorem Clique.value_eq_decoupled {N w : ℕ} (K : Clique N w) :
    K.value =
      ∑ ε : Fin N → Fin N → Fin w → Bool,
        (∏ i : Fin N, K.site i (ε i) * boolVecEqZ2 (ε i i) (fun _ => false)) *
          (∏ p : UpperPair N, boolVecEqZ2 (ε p.1.1 p.1.2) (ε p.1.2 p.1.1)) := by
  rw [← Equiv.sum_comp (matrixTriEquiv N w).symm]
  rw [Fintype.sum_prod_type]
  unfold Clique.value
  refine Finset.sum_congr rfl fun Lup _ => ?_
  rw [Fintype.sum_prod_type]
  have hinner : ∀ diag : Fin N → Fin w → Bool,
      (∑ Llow : LabelAssign N w,
        (∏ i : Fin N,
          K.site i ((matrixTriEquiv N w).symm (Lup, diag, Llow) i) *
            boolVecEqZ2 ((matrixTriEquiv N w).symm (Lup, diag, Llow) i i) (fun _ => false)) *
          (∏ p : UpperPair N,
            boolVecEqZ2 ((matrixTriEquiv N w).symm (Lup, diag, Llow) p.1.1 p.1.2)
              ((matrixTriEquiv N w).symm (Lup, diag, Llow) p.1.2 p.1.1))) =
      if diag = (fun _ _ => false) then ∏ i : Fin N, K.site i (incidentLabel Lup i) else 0 := by
    intro diag
    have hlow : ∀ Llow : LabelAssign N w,
        (∏ p : UpperPair N,
          boolVecEqZ2 ((matrixTriEquiv N w).symm (Lup, diag, Llow) p.1.1 p.1.2)
            ((matrixTriEquiv N w).symm (Lup, diag, Llow) p.1.2 p.1.1)) =
        if Llow = Lup then 1 else 0 := by
      intro Llow
      have h1 : (fun p : UpperPair N => (matrixTriEquiv N w).symm (Lup, diag, Llow) p.1.1 p.1.2) =
          Lup := (congrArg Prod.fst ((matrixTriEquiv N w).apply_symm_apply (Lup, diag, Llow)))
      have h2 : (fun p : UpperPair N => (matrixTriEquiv N w).symm (Lup, diag, Llow) p.1.2 p.1.1) =
          Llow := (congrArg (Prod.snd ∘ Prod.snd)
            ((matrixTriEquiv N w).apply_symm_apply (Lup, diag, Llow)))
      change (∏ p : UpperPair N,
          boolVecEqZ2 ((fun q : UpperPair N => (matrixTriEquiv N w).symm (Lup, diag, Llow) q.1.1 q.1.2) p)
            ((fun q : UpperPair N => (matrixTriEquiv N w).symm (Lup, diag, Llow) q.1.2 q.1.1) p)) = _
      rw [h1, h2]
      exact prod_boolVecEqZ2_family Lup Llow
    simp only [hlow, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [Finset.prod_mul_distrib]
    have hdiag_eq : (fun i : Fin N => (matrixTriEquiv N w).symm (Lup, diag, Lup) i i) = diag :=
      congrArg (Prod.fst ∘ Prod.snd) ((matrixTriEquiv N w).apply_symm_apply (Lup, diag, Lup))
    have hdiag_prod :
        (∏ i : Fin N, boolVecEqZ2 ((matrixTriEquiv N w).symm (Lup, diag, Lup) i i)
          (fun _ => false)) =
        if diag = (fun _ _ => false) then 1 else 0 := by
      have hcomm : ∀ i : Fin N,
          boolVecEqZ2 ((matrixTriEquiv N w).symm (Lup, diag, Lup) i i) (fun _ => false) =
            boolVecEqZ2 (fun _ => false) (diag i) := by
        intro i
        have hi : (matrixTriEquiv N w).symm (Lup, diag, Lup) i i = diag i :=
          congrFun hdiag_eq i
        rw [hi, boolVecEqZ2_comm]
      simp only [hcomm]
      exact prod_boolVecEqZ2_family (fun _ _ => false) diag
    rw [hdiag_prod]
    by_cases hd : diag = (fun _ _ => false)
    · subst hd
      rw [ite_eq_left rfl, ite_eq_left rfl, mul_one]
      rfl
    · rw [ite_eq_right hd, ite_eq_right hd, mul_zero]
  simp only [hinner, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ## Section 3: Variable-Width Bit-Slice Packing and Generic Factor-Graph Contraction -/

/-- Equivalence splitting a `P`-bit vector at `L ≤ P` into `takeBits` and `dropBits`. -/
def splitBitsAtEquiv {P L : ℕ} (hL : L ≤ P) :
    (Fin P → Bool) ≃ (Fin L → Bool) × (Fin (P - L) → Bool) where
  toFun z := (takeBits L hL z, dropBits L hL z)
  invFun p := padBits L hL p.1 p.2
  left_inv z := padBits_take_drop hL z
  right_inv p := Prod.ext (takeBits_padBits hL p.1 p.2) (dropBits_padBits hL p.1 p.2)

/-- Recursive equivalence packing `M` variable-width bitstrings `∀ f : Fin M, Fin (len f) → Bool`
together with a `(W - ∑ f, len f)`-bit trailing pad into a single `W`-bit vector `Fin W → Bool`. -/
def packSlicesEquiv :
    ∀ (M : ℕ) (len : Fin M → ℕ) (W : ℕ),
      (∑ f : Fin M, len f) ≤ W →
      (Fin W → Bool) ≃
        ((f : Fin M) → Fin (len f) → Bool) × (Fin (W - ∑ f : Fin M, len f) → Bool)
  | 0, len, W, _ =>
      { toFun := fun z => (fun f => Fin.elim0 f, fun i => z ⟨i.val, by have := i.isLt; simp at this; exact this⟩)
        invFun := fun p i => p.2 ⟨i.val, by simp⟩
        left_inv := fun _ => rfl
        right_inv := fun p => by
          rcases p with ⟨emp, pad⟩
          refine Prod.ext (funext fun f => Fin.elim0 f) rfl }
  | M + 1, len, W, hsum =>
      let hsum' : len 0 + ∑ j : Fin M, len j.succ ≤ W := by
        simpa [Fin.sum_univ_succ] using hsum
      let hL₀ : len 0 ≤ W := le_trans (Nat.le_add_right _ _) hsum'
      let hrem : (∑ j : Fin M, len j.succ) ≤ W - len 0 := by omega
      let eTail := packSlicesEquiv M (fun j => len j.succ) (W - len 0) hrem
      let hpad_eq : (W - len 0) - (∑ j : Fin M, len j.succ) = W - ∑ f : Fin (M + 1), len f := by
        rw [Fin.sum_univ_succ]; omega
      (splitBitsAtEquiv hL₀).trans
        ((Equiv.prodCongr (Equiv.refl _) eTail).trans
          { toFun := fun p =>
              (fun f => Fin.cases p.1 (fun j => p.2.1 j) f,
               castBitVecEquiv hpad_eq p.2.2)
            invFun := fun q =>
              (q.1 0,
               (fun j => q.1 j.succ,
                (castBitVecEquiv hpad_eq).symm q.2))
            left_inv := fun p => by
              rcases p with ⟨head, tailSlices, pad⟩
              dsimp
              simp only [Equiv.symm_apply_apply]
            right_inv := fun q => by
              rcases q with ⟨allSlices, pad⟩
              refine Prod.ext (funext fun f => ?_) (Equiv.apply_symm_apply _ _)
              cases f using Fin.cases <;> rfl })

/-- Local variable tuple owned by site `s : Fin k` under partition `owner : V → Fin k`. -/
abbrev LocalVars {V : Type} {k : ℕ} (owner : V → Fin k) (α : V → Type) (s : Fin k) : Type :=
  (v : { v : V // owner v = s }) → α v.val

/-- Restrict a global assignment `ε : ∀ v : V, α v` to the fiber owned by `s : Fin k`. -/
def restrictVars {V : Type} {k : ℕ} {α : V → Type}
    (owner : V → Fin k) (ε : (v : V) → α v) (s : Fin k) : LocalVars owner α s :=
  fun v => ε v.val

/-- Equivalence partitioning a global assignment `(v : V) → α v` across ownership fibers. -/
def splitByOwnerEquiv {V : Type} {k : ℕ} (owner : V → Fin k) (α : V → Type) :
    ((v : V) → α v) ≃ ((s : Fin k) → LocalVars owner α s) where
  toFun ε := restrictVars owner ε
  invFun loc v := loc (owner v) ⟨v, rfl⟩
  left_inv _ := rfl
  right_inv loc := by
    funext s ⟨v, hv⟩
    subst hv
    rfl

/-- Transport `LocalVars owner α s` along an equality `h : s = s'`. -/
def castLocalVars {V : Type} {k : ℕ} {owner : V → Fin k} {α : V → Type}
    {s s' : Fin k} (h : s = s') (loc : LocalVars owner α s) : LocalVars owner α s' :=
  fun v => loc ⟨v.val, v.2.trans h.symm⟩

@[simp]
lemma castLocalVars_restrictVars {V : Type} {k : ℕ} {owner : V → Fin k} {α : V → Type}
    {s s' : Fin k} (h : s = s') (ε : (v : V) → α v) :
    castLocalVars h (restrictVars owner ε s) = restrictVars owner ε s' := rfl

/-- Abstract binary cut-factor graph over partitioned variable blocks `owner : V → Fin k`. -/
structure BinaryFactorGraph (V : Type) (α : V → Type) (k w' M : ℕ) where
  owner : V → Fin k
  internalFn : (s : Fin k) → LocalVars owner α s → ZMod 2
  end1 : Fin M → Fin k
  end2 : Fin M → Fin k
  fWidth : Fin M → ℕ
  half1 : (f : Fin M) → LocalVars owner α (end1 f) → (Fin (fWidth f) → Bool) → ZMod 2
  half2 : (f : Fin M) → LocalVars owner α (end2 f) → (Fin (fWidth f) → Bool) → ZMod 2

namespace BinaryFactorGraph

variable {V : Type} {α : V → Type} {k w' M : ℕ}

/-- Full value of binary factor `f` on global assignment `ε`. -/
def factorVal (G : BinaryFactorGraph V α k w' M) (f : Fin M) (ε : (v : V) → α v) : ZMod 2 :=
  ∑ z : Fin (G.fWidth f) → Bool,
    G.half1 f (restrictVars G.owner ε (G.end1 f)) z *
      G.half2 f (restrictVars G.owner ε (G.end2 f)) z

/-- Whether factor `f` crosses between unordered pair `{s, t}` (`s < t`). -/
def crossesPair (G : BinaryFactorGraph V α k w' M) (f : Fin M) (s t : Fin k) : Prop :=
  (G.end1 f = s ∧ G.end2 f = t) ∨ (G.end1 f = t ∧ G.end2 f = s)

instance (G : BinaryFactorGraph V α k w' M) (f : Fin M) (s t : Fin k) :
    Decidable (G.crossesPair f s t) := by
  unfold crossesPair
  infer_instance

/-- Active label width consumed by factor `f` on pair `{s, t}` (`s < t`). -/
def activeWidth (G : BinaryFactorGraph V α k w' M) (f : Fin M) (s t : Fin k) : ℕ :=
  if G.crossesPair f s t then G.fWidth f else 0

lemma crossesPair_ordUpperPair (G : BinaryFactorGraph V α k w' M) (f : Fin M)
    (hne : G.end1 f ≠ G.end2 f) :
    G.crossesPair f (ordUpperPair hne).1.1 (ordUpperPair hne).1.2 := by
  unfold ordUpperPair crossesPair
  split_ifs with hlt
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr ⟨rfl, rfl⟩

lemma activeWidth_eq_fWidth (G : BinaryFactorGraph V α k w' M) {f : Fin M} {s t : Fin k}
    (hc : G.crossesPair f s t) :
    G.activeWidth f s t = G.fWidth f := by
  unfold activeWidth
  exact ite_eq_left hc

/-- Unpack the `w'`-bit label on unordered pair `p : UpperPair k` into per-factor slices and pad. -/
def unpackPairLabel (G : BinaryFactorGraph V α k w' M)
    (hBudget : ∀ p : UpperPair k, (∑ f : Fin M, G.activeWidth f p.1.1 p.1.2) ≤ w')
    (p : UpperPair k) (lbl : Fin w' → Bool) :
    ((f : Fin M) → Fin (G.activeWidth f p.1.1 p.1.2) → Bool) ×
      (Fin (w' - ∑ f : Fin M, G.activeWidth f p.1.1 p.1.2) → Bool) :=
  packSlicesEquiv M (fun f => G.activeWidth f p.1.1 p.1.2) w' (hBudget p) lbl

/-- Per-site evaluation of factor `f` at site `s` given `loc_s` and incident labels `inc`. -/
def siteFactorEval (G : BinaryFactorGraph V α k w' M)
    (hBudget : ∀ p : UpperPair k, (∑ f : Fin M, G.activeWidth f p.1.1 p.1.2) ≤ w')
    (s : Fin k) (loc : LocalVars G.owner α s) (inc : Fin k → Fin w' → Bool) (f : Fin M) :
    ZMod 2 :=
  if heq : G.end1 f = G.end2 f then
    if h1 : G.end1 f = s then
      let h2 : G.end2 f = s := heq.symm.trans h1
      ∑ z : Fin (G.fWidth f) → Bool,
        G.half1 f (castLocalVars h1.symm loc) z * G.half2 f (castLocalVars h2.symm loc) z
    else
      1
  else
    let p := ordUpperPair heq
    let hc : G.crossesPair f p.1.1 p.1.2 := G.crossesPair_ordUpperPair f heq
    let hw : G.activeWidth f p.1.1 p.1.2 = G.fWidth f := G.activeWidth_eq_fWidth hc
    if h1 : G.end1 f = s then
      let zf := castBitVecEquiv hw ((G.unpackPairLabel hBudget p (inc (G.end2 f))).1 f)
      G.half1 f (castLocalVars h1.symm loc) zf
    else if h2 : G.end2 f = s then
      let zf := castBitVecEquiv hw ((G.unpackPairLabel hBudget p (inc (G.end1 f))).1 f)
      G.half2 f (castLocalVars h2.symm loc) zf
    else
      1

/-- Per-site padding check at site `s`: verifies trailing pad bits are `false` on all `{s, t}`
with `s < t`. -/
def sitePadCheck (G : BinaryFactorGraph V α k w' M)
    (hBudget : ∀ p : UpperPair k, (∑ f : Fin M, G.activeWidth f p.1.1 p.1.2) ≤ w')
    (s : Fin k) (inc : Fin k → Fin w' → Bool) : ZMod 2 :=
  ∏ t : Fin k,
    if hst : s < t then
      boolVecEqZ2 (G.unpackPairLabel hBudget ⟨(s, t), hst⟩ (inc t)).2 (fun _ => false)
    else
      1

/-- Contracted `k`-site clique of width `w'` associated with `G`. -/
def contract [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)] (G : BinaryFactorGraph V α k w' M)
    (hBudget : ∀ p : UpperPair k, (∑ f : Fin M, G.activeWidth f p.1.1 p.1.2) ≤ w') :
    Clique k w' where
  site s inc :=
    ∑ loc : LocalVars G.owner α s,
      G.internalFn s loc *
        (∏ f : Fin M, G.siteFactorEval hBudget s loc inc f) *
        G.sitePadCheck hBudget s inc

lemma incidentLabel_ordUpperPair_right {w : ℕ} (L : LabelAssign k w) {a b : Fin k} (hab : a ≠ b) :
    incidentLabel L a b = L (ordUpperPair hab) := by
  unfold ordUpperPair
  split_ifs with hlt
  · exact incidentLabel_lt L hlt
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
    exact incidentLabel_gt L hgt

lemma incidentLabel_ordUpperPair_left {w : ℕ} (L : LabelAssign k w) {a b : Fin k} (hab : a ≠ b) :
    incidentLabel L b a = L (ordUpperPair hab) := by
  unfold ordUpperPair
  split_ifs with hlt
  · exact incidentLabel_gt L hlt
  · have hgt : b < a := lt_of_le_of_ne (le_of_not_gt hlt) hab.symm
    exact incidentLabel_lt L hgt

lemma prod_siteFactorEval_eq (G : BinaryFactorGraph V α k w' M)
    (hBudget : ∀ p : UpperPair k, (∑ f : Fin M, G.activeWidth f p.1.1 p.1.2) ≤ w')
    (ε : (v : V) → α v) (L : LabelAssign k w') (f : Fin M) :
    (∏ s : Fin k,
        G.siteFactorEval hBudget s (restrictVars G.owner ε s) (incidentLabel L s) f) =
      if heq : G.end1 f = G.end2 f then
        G.factorVal f ε
      else
        let p := ordUpperPair heq
        let hw : G.activeWidth f p.1.1 p.1.2 = G.fWidth f :=
          G.activeWidth_eq_fWidth (G.crossesPair_ordUpperPair f heq)
        let zf := castBitVecEquiv hw ((G.unpackPairLabel hBudget p (L p)).1 f)
        G.half1 f (restrictVars G.owner ε (G.end1 f)) zf *
          G.half2 f (restrictVars G.owner ε (G.end2 f)) zf := by
  by_cases heq : G.end1 f = G.end2 f
  · rw [dite_eq_left heq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (G.end1 f))]
    have hself : G.siteFactorEval hBudget (G.end1 f) (restrictVars G.owner ε (G.end1 f))
        (incidentLabel L (G.end1 f)) f = G.factorVal f ε := by
      unfold siteFactorEval factorVal
      rw [dite_eq_left heq, dite_eq_left rfl]
      rfl
    have hother : ∀ s ∈ (Finset.univ : Finset (Fin k)).erase (G.end1 f),
        G.siteFactorEval hBudget s (restrictVars G.owner ε s) (incidentLabel L s) f = 1 := by
      intro s hs
      have hne : G.end1 f ≠ s := (Finset.mem_erase.mp hs).1.symm
      unfold siteFactorEval
      rw [dite_eq_left heq, dite_eq_right hne]
    rw [hself, Finset.prod_eq_one hother, mul_one]
  · rw [dite_eq_right heq]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (G.end1 f))]
    have hmem2 : G.end2 f ∈ (Finset.univ : Finset (Fin k)).erase (G.end1 f) :=
      Finset.mem_erase.mpr ⟨Ne.symm heq, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ hmem2]
    have hs1 : G.siteFactorEval hBudget (G.end1 f) (restrictVars G.owner ε (G.end1 f))
        (incidentLabel L (G.end1 f)) f =
        G.half1 f (restrictVars G.owner ε (G.end1 f))
          (castBitVecEquiv (G.activeWidth_eq_fWidth (G.crossesPair_ordUpperPair f heq))
            ((G.unpackPairLabel hBudget (ordUpperPair heq) (L (ordUpperPair heq))).1 f)) := by
      unfold siteFactorEval
      rw [dite_eq_right heq, dite_eq_left rfl]
      dsimp only
      rw [incidentLabel_ordUpperPair_right L heq]
      rfl
    have hs2 : G.siteFactorEval hBudget (G.end2 f) (restrictVars G.owner ε (G.end2 f))
        (incidentLabel L (G.end2 f)) f =
        G.half2 f (restrictVars G.owner ε (G.end2 f))
          (castBitVecEquiv (G.activeWidth_eq_fWidth (G.crossesPair_ordUpperPair f heq))
            ((G.unpackPairLabel hBudget (ordUpperPair heq) (L (ordUpperPair heq))).1 f)) := by
      unfold siteFactorEval
      rw [dite_eq_right heq, dite_eq_right heq, dite_eq_left rfl]
      dsimp only
      rw [incidentLabel_ordUpperPair_left L heq]
      rfl
    have hrest : ∀ s ∈ ((Finset.univ : Finset (Fin k)).erase (G.end1 f)).erase (G.end2 f),
        G.siteFactorEval hBudget s (restrictVars G.owner ε s) (incidentLabel L s) f = 1 := by
      intro s hs
      have hne2 : G.end2 f ≠ s := (Finset.mem_erase.mp hs).1.symm
      have hne1 : G.end1 f ≠ s := (Finset.mem_erase.mp (Finset.mem_erase.mp hs).2).1.symm
      unfold siteFactorEval
      rw [dite_eq_right heq, dite_eq_right hne1, dite_eq_right hne2]
    rw [hs1, hs2, Finset.prod_eq_one hrest, mul_one]

lemma ordUpperPair_eq_iff {a b : Fin k} (hab : a ≠ b) (p : UpperPair k) :
    ordUpperPair hab = p ↔ ((a = p.1.1 ∧ b = p.1.2) ∨ (a = p.1.2 ∧ b = p.1.1)) := by
  constructor
  · intro h
    subst h
    unfold ordUpperPair
    split_ifs with hlt
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · intro h
    rcases p with ⟨⟨s, t⟩, hst⟩
    dsimp at h
    unfold ordUpperPair
    rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · cases ha; cases hb
      rw [dite_eq_left hst]
    · cases ha; cases hb
      rw [dite_eq_right (lt_asymm hst)]

/-- **Generic Binary Factor-Graph Contraction Theorem**:
Contracting `G` into a `k`-site clique of width `w'` preserves the exact mod-2 partition function
`∑_ε (∏_s internalFn s (ε|_s)) * (∏_f factorVal f ε)`. -/
theorem contract_value [Fintype V] [DecidableEq V] [∀ v, Fintype (α v)]
    (G : BinaryFactorGraph V α k w' M)
    (hBudget : ∀ p : UpperPair k, (∑ f : Fin M, G.activeWidth f p.1.1 p.1.2) ≤ w') :
    (G.contract hBudget).value =
      ∑ ε : (v : V) → α v,
        (∏ s : Fin k, G.internalFn s (restrictVars G.owner ε s)) *
          (∏ f : Fin M, G.factorVal f ε) := by
  unfold Clique.value contract
  dsimp only
  -- Pull `∑ loc : ∀ s, LocalVars` outside `∏ s` and swap with `∑ L`
  have hpull_loc : ∀ L : LabelAssign k w',
      (∏ s : Fin k,
        ∑ loc : LocalVars G.owner α s,
          G.internalFn s loc *
            (∏ f : Fin M, G.siteFactorEval hBudget s loc (incidentLabel L s) f) *
            G.sitePadCheck hBudget s (incidentLabel L s)) =
      ∑ ε : (v : V) → α v,
        (∏ s : Fin k, G.internalFn s (restrictVars G.owner ε s)) *
          (∏ f : Fin M, ∏ s : Fin k,
            G.siteFactorEval hBudget s (restrictVars G.owner ε s) (incidentLabel L s) f) *
          (∏ s : Fin k, G.sitePadCheck hBudget s (incidentLabel L s)) := by
    intro L
    rw [Fintype.prod_sum, ← Equiv.sum_comp (splitByOwnerEquiv G.owner α)]
    refine Finset.sum_congr rfl fun ε _ => ?_
    change (∏ s : Fin k,
        (G.internalFn s (restrictVars G.owner ε s) *
          (∏ f : Fin M, G.siteFactorEval hBudget s (restrictVars G.owner ε s) (incidentLabel L s) f)) *
          G.sitePadCheck hBudget s (incidentLabel L s)) = _
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_comm (s := Finset.univ) (t := Finset.univ)]
  simp only [hpull_loc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ε _ => ?_
  simp_rw [G.prod_siteFactorEval_eq hBudget ε]
  -- Rewrite `∏ s, sitePadCheck` as `∏ p : UpperPair k, padCheck p (L p)`
  have hpad_prod : ∀ L : LabelAssign k w',
      (∏ s : Fin k, G.sitePadCheck hBudget s (incidentLabel L s)) =
        ∏ p : UpperPair k,
          boolVecEqZ2 (G.unpackPairLabel hBudget p (L p)).2 (fun _ => false) := by
    intro L
    unfold sitePadCheck
    -- Reindex UpperPair k via Finset.filter (fun st : Fin k × Fin k => st.1 < st.2) Finset.univ
    rw [← Fintype.prod_prod_type' (fun s t =>
      if hst : s < t then
        boolVecEqZ2 (G.unpackPairLabel hBudget ⟨(s, t), hst⟩ (incidentLabel L s t)).2 (fun _ => false)
      else 1)]
    have hinc : ∀ st : Fin k × Fin k,
        (if hst : st.1 < st.2 then
          boolVecEqZ2 (G.unpackPairLabel hBudget ⟨(st.1, st.2), hst⟩ (incidentLabel L st.1 st.2)).2
            (fun _ => false)
        else 1) =
        if hst : st.1 < st.2 then
          boolVecEqZ2 (G.unpackPairLabel hBudget ⟨st, hst⟩ (L ⟨st, hst⟩)).2 (fun _ => false)
        else 1 := by
      intro ⟨s, t⟩
      dsimp
      split_ifs with hst
      · rw [incidentLabel_lt L hst]
      · rfl
    simp only [hinc]
    let gPad : Fin k × Fin k → ZMod 2 := fun st =>
      if hst : st.1 < st.2 then
        boolVecEqZ2 (G.unpackPairLabel hBudget ⟨st, hst⟩ (L ⟨st, hst⟩)).2 (fun _ => false)
      else 1
    change (∏ st : Fin k × Fin k, gPad st) = _
    have hfilt : (∏ st : Fin k × Fin k, gPad st) =
        ∏ st ∈ Finset.univ.filter (fun st : Fin k × Fin k => st.1 < st.2), gPad st := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun st _ => ?_
      dsimp [gPad]
      split_ifs with hst <;> rfl
    rw [hfilt]
    rw [Finset.prod_subtype (p := fun st : Fin k × Fin k => st.1 < st.2)
      (Finset.univ.filter (fun st : Fin k × Fin k => st.1 < st.2))
      (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
      gPad]
    refine Finset.prod_congr rfl fun p _ => ?_
    dsimp [gPad]
    rw [dite_eq_left p.2]
  simp only [hpad_prod]
  -- Split `∏ f : Fin M` into internal factors (`end1 f = end2 f`) and per-pair crossing factors
  let pairFactor (p : UpperPair k) (lbl : Fin w' → Bool) (f : Fin M) : ZMod 2 :=
    if hc : G.crossesPair f p.1.1 p.1.2 then
      let hw : G.activeWidth f p.1.1 p.1.2 = G.fWidth f := G.activeWidth_eq_fWidth hc
      let zf := castBitVecEquiv hw ((G.unpackPairLabel hBudget p lbl).1 f)
      G.half1 f (restrictVars G.owner ε (G.end1 f)) zf *
        G.half2 f (restrictVars G.owner ε (G.end2 f)) zf
    else
      1
  have hfactor_split : ∀ L : LabelAssign k w',
      (∏ f : Fin M,
        if heq : G.end1 f = G.end2 f then
          G.factorVal f ε
        else
          let p := ordUpperPair heq
          let hw : G.activeWidth f p.1.1 p.1.2 = G.fWidth f :=
            G.activeWidth_eq_fWidth (G.crossesPair_ordUpperPair f heq)
          let zf := castBitVecEquiv hw ((G.unpackPairLabel hBudget p (L p)).1 f)
          G.half1 f (restrictVars G.owner ε (G.end1 f)) zf *
            G.half2 f (restrictVars G.owner ε (G.end2 f)) zf) =
      (∏ f : Fin M, if G.end1 f = G.end2 f then G.factorVal f ε else 1) *
        (∏ p : UpperPair k, ∏ f : Fin M, pairFactor p (L p) f) := by
    intro L
    rw [Finset.prod_comm (s := (Finset.univ : Finset (UpperPair k))), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun f _ => ?_
    by_cases heq : G.end1 f = G.end2 f
    · rw [dite_eq_left heq, ite_eq_left heq]
      have hnone : ∀ p ∈ (Finset.univ : Finset (UpperPair k)), pairFactor p (L p) f = 1 := by
        intro p _
        have hnc : ¬G.crossesPair f p.1.1 p.1.2 := by
          unfold crossesPair
          rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact (ne_of_lt p.2) (h1.symm.trans (heq.trans h2))
          · exact (ne_of_lt p.2) (h2.symm.trans (heq.symm.trans h1))
        dsimp [pairFactor]
        rw [dite_eq_right hnc]
      rw [Finset.prod_eq_one hnone, mul_one]
    · rw [dite_eq_right heq, ite_eq_right heq, one_mul]
      let p₀ := ordUpperPair heq
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀)]
      have hp₀ : pairFactor p₀ (L p₀) f =
          G.half1 f (restrictVars G.owner ε (G.end1 f))
            (castBitVecEquiv (G.activeWidth_eq_fWidth (G.crossesPair_ordUpperPair f heq))
              ((G.unpackPairLabel hBudget p₀ (L p₀)).1 f)) *
          G.half2 f (restrictVars G.owner ε (G.end2 f))
            (castBitVecEquiv (G.activeWidth_eq_fWidth (G.crossesPair_ordUpperPair f heq))
              ((G.unpackPairLabel hBudget p₀ (L p₀)).1 f)) := by
        dsimp [pairFactor]
        rw [dite_eq_left (G.crossesPair_ordUpperPair f heq)]
      have hother : ∀ p ∈ (Finset.univ : Finset (UpperPair k)).erase p₀,
          pairFactor p (L p) f = 1 := by
        intro p hp
        have hp_ne : p₀ ≠ p := (Finset.mem_erase.mp hp).1.symm
        have hnc : ¬G.crossesPair f p.1.1 p.1.2 := by
          intro hc
          exact hp_ne ((ordUpperPair_eq_iff heq p).mpr hc)
        dsimp [pairFactor]
        rw [dite_eq_right hnc]
      rw [hp₀, Finset.prod_eq_one hother, mul_one]
  simp only [hfactor_split]
  have hregroup : ∀ L : LabelAssign k w',
      (∏ s : Fin k, G.internalFn s (restrictVars G.owner ε s)) *
        ((∏ f : Fin M, if G.end1 f = G.end2 f then G.factorVal f ε else 1) *
          ∏ p : UpperPair k, ∏ f : Fin M, pairFactor p (L p) f) *
        (∏ p : UpperPair k, boolVecEqZ2 (G.unpackPairLabel hBudget p (L p)).2 (fun _ => false)) =
      ((∏ s : Fin k, G.internalFn s (restrictVars G.owner ε s)) *
        (∏ f : Fin M, if G.end1 f = G.end2 f then G.factorVal f ε else 1)) *
        (∏ p : UpperPair k,
          (∏ f : Fin M, pairFactor p (L p) f) *
            boolVecEqZ2 (G.unpackPairLabel hBudget p (L p)).2 (fun _ => false)) := by
    intro L
    rw [Finset.prod_mul_distrib]
    ring
  simp only [hregroup, ← Finset.mul_sum]
  -- Evaluate `∑ L : LabelAssign k w', ∏ p : UpperPair k, ...` via `(Fintype.prod_sum).symm`
  rw [← Fintype.prod_sum (fun p (lbl : Fin w' → Bool) =>
    (∏ f : Fin M, pairFactor p lbl f) *
      boolVecEqZ2 (G.unpackPairLabel hBudget p lbl).2 (fun _ => false))]
  have hpair_eval : ∀ p : UpperPair k,
      (∑ lbl : Fin w' → Bool,
        (∏ f : Fin M, pairFactor p lbl f) *
          boolVecEqZ2 (G.unpackPairLabel hBudget p lbl).2 (fun _ => false)) =
      ∏ f : Fin M, if G.crossesPair f p.1.1 p.1.2 then G.factorVal f ε else 1 := by
    intro p
    let e := packSlicesEquiv M (fun f => G.activeWidth f p.1.1 p.1.2) w' (hBudget p)
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    have hterm_sp : ∀ (slices : (f : Fin M) → Fin (G.activeWidth f p.1.1 p.1.2) → Bool),
        (∑ pad : Fin (w' - ∑ f : Fin M, G.activeWidth f p.1.1 p.1.2) → Bool,
          (∏ f : Fin M, pairFactor p (e.symm (slices, pad)) f) *
            boolVecEqZ2 (G.unpackPairLabel hBudget p (e.symm (slices, pad))).2 (fun _ => false)) =
        ∏ f : Fin M,
          if hc : G.crossesPair f p.1.1 p.1.2 then
            let zf := castBitVecEquiv (G.activeWidth_eq_fWidth hc) (slices f)
            G.half1 f (restrictVars G.owner ε (G.end1 f)) zf *
              G.half2 f (restrictVars G.owner ε (G.end2 f)) zf
          else 1 := by
      intro slices
      have hunp : ∀ pad, G.unpackPairLabel hBudget p (e.symm (slices, pad)) = (slices, pad) :=
        fun pad => e.apply_symm_apply (slices, pad)
      have hpf : ∀ pad (f : Fin M),
          pairFactor p (e.symm (slices, pad)) f =
            if hc : G.crossesPair f p.1.1 p.1.2 then
              let zf := castBitVecEquiv (G.activeWidth_eq_fWidth hc) (slices f)
              G.half1 f (restrictVars G.owner ε (G.end1 f)) zf *
                G.half2 f (restrictVars G.owner ε (G.end2 f)) zf
            else 1 := by
        intro pad f
        dsimp [pairFactor]
        rw [hunp pad]
      have hpad_eq : ∀ pad,
          boolVecEqZ2 (G.unpackPairLabel hBudget p (e.symm (slices, pad))).2 (fun _ => false) =
            if pad = (fun _ => false) then 1 else 0 := by
        intro pad
        rw [hunp pad]
        rfl
      simp only [hpf, hpad_eq, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte]
    simp only [hterm_sp]
    rw [← Fintype.prod_sum (fun (f : Fin M)
        (zf_raw : Fin (G.activeWidth f p.1.1 p.1.2) → Bool) =>
      if hc : G.crossesPair f p.1.1 p.1.2 then
        let zf := castBitVecEquiv (G.activeWidth_eq_fWidth hc) zf_raw
        G.half1 f (restrictVars G.owner ε (G.end1 f)) zf *
          G.half2 f (restrictVars G.owner ε (G.end2 f)) zf
      else 1)]
    refine Finset.prod_congr rfl fun f _ => ?_
    by_cases hc : G.crossesPair f p.1.1 p.1.2
    · rw [ite_eq_left hc]
      simp only [dite_eq_left hc]
      let hw := G.activeWidth_eq_fWidth hc
      rw [← Equiv.sum_comp (castBitVecEquiv hw).symm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [(castBitVecEquiv hw).apply_symm_apply]
    · rw [ite_eq_right hc]
      simp only [dite_eq_right hc]
      have h0 : G.activeWidth f p.1.1 p.1.2 = 0 := by
        unfold activeWidth; rw [ite_eq_right hc]
      rw [← Equiv.sum_comp (castBitVecEquiv h0).symm]
      simp
  simp only [hpair_eval]
  rw [mul_assoc]
  congr 1
  rw [Finset.prod_comm (s := (Finset.univ : Finset (UpperPair k))), ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun f _ => ?_
  by_cases heq : G.end1 f = G.end2 f
  · rw [ite_eq_left heq]
    have hnone : ∀ p ∈ (Finset.univ : Finset (UpperPair k)),
        (if G.crossesPair f p.1.1 p.1.2 then G.factorVal f ε else 1) = 1 := by
      intro p _
      have hnc : ¬G.crossesPair f p.1.1 p.1.2 := by
        unfold crossesPair
        rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact (ne_of_lt p.2) (h1.symm.trans (heq.trans h2))
        · exact (ne_of_lt p.2) (h2.symm.trans (heq.symm.trans h1))
      rw [ite_eq_right hnc]
    rw [Finset.prod_eq_one hnone, mul_one]
  · rw [ite_eq_right heq, one_mul]
    let p₀ := ordUpperPair heq
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p₀),
      ite_eq_left (G.crossesPair_ordUpperPair f heq)]
    have hother : ∀ p ∈ (Finset.univ : Finset (UpperPair k)).erase p₀,
        (if G.crossesPair f p.1.1 p.1.2 then G.factorVal f ε else 1) = 1 := by
      intro p hp
      have hp_ne : p₀ ≠ p := (Finset.mem_erase.mp hp).1.symm
      have hnc : ¬G.crossesPair f p.1.1 p.1.2 := fun hc =>
        hp_ne ((ordUpperPair_eq_iff heq p).mpr hc)
      rw [ite_eq_right hnc]
    rw [Finset.prod_eq_one hother, mul_one]

end BinaryFactorGraph

/-! ## Section 4: Grid Indexing, Crossing-Cost Matrices, and Single-Round Clique Compression -/

/-- Direct computable equivalence `Fin M × Fin N ≃ Fin (M * N)` (`(i, j) ↦ i * N + j`). -/
def prodFinEquiv (M N : ℕ) : Fin M × Fin N ≃ Fin (M * N) where
  toFun p := ⟨p.1.val * N + p.2.val, by
    have h1 : (p.1.val + 1) * N ≤ M * N := Nat.mul_le_mul_right N (Nat.succ_le_of_lt p.1.isLt)
    have h2 := p.2.isLt
    nlinarith⟩
  invFun idx :=
    have hN : 0 < N := by
      cases N with
      | zero =>
          exfalso
          have hlt : idx.val < 0 := by simpa using idx.isLt
          omega
      | succ n => exact Nat.succ_pos n
    (⟨idx.val / N, (Nat.div_lt_iff_lt_mul hN).mpr idx.isLt⟩,
     ⟨idx.val % N, Nat.mod_lt _ hN⟩)
  left_inv p := by
    rcases p with ⟨i, j⟩
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le _) j.isLt
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · dsimp
      rw [Nat.mul_comm i.val N, Nat.mul_add_div hN, Nat.div_eq_of_lt j.isLt, add_zero]
    · dsimp
      rw [Nat.mul_comm i.val N, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  right_inv idx := by
    have hN : 0 < N := by
      cases N with
      | zero =>
          exfalso
          have hlt : idx.val < 0 := by simpa using idx.isLt
          omega
      | succ n => exact Nat.succ_pos n
    apply Fin.ext
    dsimp
    have hdm := Nat.div_add_mod idx.val N
    nlinarith

/-- Direct computable equivalence `Fin M₁ ⊕ Fin M₂ ≃ Fin (M₁ + M₂)`. -/
def sumFinEquiv (M₁ M₂ : ℕ) : Fin M₁ ⊕ Fin M₂ ≃ Fin (M₁ + M₂) where
  toFun s :=
    match s with
    | Sum.inl i => ⟨i.val, by have := i.isLt; omega⟩
    | Sum.inr j => ⟨M₁ + j.val, by have := j.isLt; omega⟩
  invFun idx :=
    if h : idx.val < M₁ then
      Sum.inl ⟨idx.val, h⟩
    else
      Sum.inr ⟨idx.val - M₁, by have := idx.isLt; omega⟩
  left_inv s := by
    cases s with
    | inl i =>
        dsimp
        rw [dite_eq_left i.isLt]
    | inr j =>
        dsimp
        have hnot : ¬(M₁ + j.val < M₁) := by omega
        rw [dite_eq_right hnot]
        congr 1
        apply Fin.ext; dsimp; omega
  right_inv idx := by
    dsimp
    split_ifs with h
    · rfl
    · apply Fin.ext; dsimp; omega

/-- Computable inverse of a bijection `π : Fin g → Fin g`. -/
def invFinMap {g : ℕ} (π : Fin g → Fin g) (hπ : Function.Bijective π) (y : Fin g) : Fin g :=
  ((Finset.univ : Finset (Fin g)).filter (fun x => π x = y)).min' (by
    rcases hπ.2 y with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩)

lemma apply_invFinMap {g : ℕ} (π : Fin g → Fin g) (hπ : Function.Bijective π) (y : Fin g) :
    π (invFinMap π hπ y) = y := by
  have hne : ((Finset.univ : Finset (Fin g)).filter (fun x => π x = y)).Nonempty := by
    rcases hπ.2 y with ⟨x, hx⟩
    exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩⟩
  exact (Finset.mem_filter.mp
    (Finset.min'_mem ((Finset.univ : Finset (Fin g)).filter (fun x => π x = y)) hne)).2

lemma invFinMap_apply {g : ℕ} (π : Fin g → Fin g) (hπ : Function.Bijective π) (x : Fin g) :
    invFinMap π hπ (π x) = x :=
  hπ.1 (apply_invFinMap π hπ (π x))

/-- Computable `Equiv` from a bijective map `π : Fin g → Fin g`. -/
def finBijEquiv {g : ℕ} (π : Fin g → Fin g) (hπ : Function.Bijective π) : Fin g ≃ Fin g where
  toFun := π
  invFun := invFinMap π hπ
  left_inv := invFinMap_apply π hπ
  right_inv := apply_invFinMap π hπ

/-- Bucket-and-slot decomposition `Fin k × Fin b ≃ Fin (k * b)` along `π`. -/
def bucketDecompEquiv {k b : ℕ} (π : Fin (k * b) → Fin (k * b)) (hπ : Function.Bijective π) :
    Fin k × Fin b ≃ Fin (k * b) :=
  (prodFinEquiv k b).trans (finBijEquiv π hπ)

@[simp]
lemma bucketDecompEquiv_apply {k b : ℕ} (π : Fin (k * b) → Fin (k * b))
    (hπ : Function.Bijective π) (s : Fin k) (i : Fin b) :
    bucketDecompEquiv π hπ (s, i) = π (bucketSlot k b s i) := rfl

/-- Bucket index `s : Fin k` owning grid coordinate `u : Fin (k * b)` under `π`. -/
def axisBucket {k b : ℕ} (π : Fin (k * b) → Fin (k * b)) (hπ : Function.Bijective π)
    (u : Fin (k * b)) : Fin k :=
  ((bucketDecompEquiv π hπ).symm u).1

@[simp]
lemma axisBucket_bucketSlot {k b : ℕ} (π : Fin (k * b) → Fin (k * b))
    (hπ : Function.Bijective π) (s : Fin k) (i : Fin b) :
    axisBucket π hπ (π (bucketSlot k b s i)) = s := by
  unfold axisBucket
  have h := (bucketDecompEquiv π hπ).symm_apply_apply (s, i)
  exact congrArg Prod.fst h

/-- Grid rectangles `Rect g = UpperPair g × UpperPair g` (`(r₁ < r₂, c₁ < c₂)`). -/
abbrev Rect (g : ℕ) := UpperPair g × UpperPair g

/-- Grid site `(r, c) ↦ r * g + c` in `Fin (g * g)`. -/
abbrev gridSite (g : ℕ) (r c : Fin g) : Fin (g * g) :=
  prodFinEquiv g g (r, c)

lemma gridSite_lt_of_row_lt {g : ℕ} {r₁ r₂ : Fin g} (hr : r₁ < r₂) (c₁ c₂ : Fin g) :
    gridSite g r₁ c₁ < gridSite g r₂ c₂ := by
  change r₁.val * g + c₁.val < r₂.val * g + c₂.val
  have hr1 : (r₁.val + 1) * g ≤ r₂.val * g :=
    Nat.mul_le_mul_right g (Nat.succ_le_of_lt hr)
  have hc1 := c₁.isLt
  nlinarith

lemma gridSite_lt_of_col_lt {g : ℕ} (r : Fin g) {c₁ c₂ : Fin g} (hc : c₁ < c₂) :
    gridSite g r c₁ < gridSite g r c₂ := by
  change r.val * g + c₁.val < r.val * g + c₂.val
  have : c₁.val < c₂.val := hc
  omega

/-- Same-row unordered pair `(r, c₁) < (r, c₂)`. -/
def sameRowEdge {g : ℕ} (rp : Fin g × UpperPair g) : UpperPair (g * g) :=
  ⟨(gridSite g rp.1 rp.2.1.1, gridSite g rp.1 rp.2.1.2),
    gridSite_lt_of_col_lt rp.1 rp.2.2⟩

/-- Same-column unordered pair `(r₁, c) < (r₂, c)`. -/
def sameColEdge {g : ℕ} (cp : UpperPair g × Fin g) : UpperPair (g * g) :=
  ⟨(gridSite g cp.1.1.1 cp.2, gridSite g cp.1.1.2 cp.2),
    gridSite_lt_of_row_lt cp.1.2 cp.2 cp.2⟩

/-- Main-diagonal unordered pair `(r₁, c₁) < (r₂, c₂)` of a rectangle. -/
def mainDiagEdge {g : ℕ} (rect : Rect g) : UpperPair (g * g) :=
  ⟨(gridSite g rect.1.1.1 rect.2.1.1, gridSite g rect.1.1.2 rect.2.1.2),
    gridSite_lt_of_row_lt rect.1.2 rect.2.1.1 rect.2.1.2⟩

/-- Anti-diagonal unordered pair `(r₁, c₂) < (r₂, c₁)` of a rectangle. -/
def antiDiagEdge {g : ℕ} (rect : Rect g) : UpperPair (g * g) :=
  ⟨(gridSite g rect.1.1.1 rect.2.1.2, gridSite g rect.1.1.2 rect.2.1.1),
    gridSite_lt_of_row_lt rect.1.2 rect.2.1.2 rect.2.1.1⟩

/-- Partition of `UpperPair (g * g)` into same-row pairs, same-column pairs, main diagonals, and
anti-diagonals of `Rect g`. -/
def upperPairGridEquiv (g : ℕ) :
    ((Fin g × UpperPair g) ⊕ (UpperPair g × Fin g) ⊕ Rect g ⊕ Rect g) ≃
      UpperPair (g * g) where
  toFun s :=
    match s with
    | Sum.inl rp => sameRowEdge rp
    | Sum.inr (Sum.inl cp) => sameColEdge cp
    | Sum.inr (Sum.inr (Sum.inl rect)) => mainDiagEdge rect
    | Sum.inr (Sum.inr (Sum.inr rect)) => antiDiagEdge rect
  invFun p :=
    let rc₁ := (prodFinEquiv g g).symm p.1.1
    let rc₂ := (prodFinEquiv g g).symm p.1.2
    have hlt_grid : rc₁.1.val * g + rc₁.2.val < rc₂.1.val * g + rc₂.2.val := by
      have h1 := (prodFinEquiv g g).apply_symm_apply p.1.1
      have h2 := (prodFinEquiv g g).apply_symm_apply p.1.2
      have hp : p.1.1.val < p.1.2.val := p.2
      have hv1 : rc₁.1.val * g + rc₁.2.val = p.1.1.val := congrArg Fin.val h1
      have hv2 : rc₂.1.val * g + rc₂.2.val = p.1.2.val := congrArg Fin.val h2
      omega
    if hrow : rc₁.1 = rc₂.1 then
      have hcol : rc₁.2 < rc₂.2 := by
        change rc₁.2.val < rc₂.2.val
        have hr_eq : rc₁.1.val = rc₂.1.val := congrArg Fin.val hrow
        rw [hr_eq] at hlt_grid
        omega
      Sum.inl (rc₁.1, ⟨(rc₁.2, rc₂.2), hcol⟩)
    else
      have hrow_lt : rc₁.1 < rc₂.1 := by
        change rc₁.1.val < rc₂.1.val
        by_contra hnot
        have hge : rc₂.1.val + 1 ≤ rc₁.1.val := by
          have hne : rc₁.1.val ≠ rc₂.1.val := fun h => hrow (Fin.ext h)
          omega
        have hmul : (rc₂.1.val + 1) * g ≤ rc₁.1.val * g := Nat.mul_le_mul_right g hge
        have hc2 := rc₂.2.isLt
        nlinarith
      if hcol_eq : rc₁.2 = rc₂.2 then
        Sum.inr (Sum.inl (⟨(rc₁.1, rc₂.1), hrow_lt⟩, rc₁.2))
      else if hcol_lt : rc₁.2 < rc₂.2 then
        Sum.inr (Sum.inr (Sum.inl (⟨(rc₁.1, rc₂.1), hrow_lt⟩, ⟨(rc₁.2, rc₂.2), hcol_lt⟩)))
      else
        have hcol_gt : rc₂.2 < rc₁.2 :=
          lt_of_le_of_ne (le_of_not_gt hcol_lt) (Ne.symm hcol_eq)
        Sum.inr (Sum.inr (Sum.inr (⟨(rc₁.1, rc₂.1), hrow_lt⟩, ⟨(rc₂.2, rc₁.2), hcol_gt⟩)))
  left_inv s := by
    rcases s with rp | cp | rect | rect
    · rcases rp with ⟨r, ⟨⟨c₁, c₂⟩, hc⟩⟩
      dsimp [sameRowEdge]
      simp [Equiv.symm_apply_apply]
    · rcases cp with ⟨⟨⟨r₁, r₂⟩, hr⟩, c⟩
      dsimp [sameColEdge]
      simp [Equiv.symm_apply_apply, ne_of_lt hr]
    · rcases rect with ⟨⟨⟨r₁, r₂⟩, hr⟩, ⟨⟨c₁, c₂⟩, hc⟩⟩
      dsimp [mainDiagEdge]
      simp only [Equiv.symm_apply_apply, dite_eq_right (ne_of_lt hr),
        dite_eq_right (ne_of_lt hc), dite_eq_left hc]
    · rcases rect with ⟨⟨⟨r₁, r₂⟩, hr⟩, ⟨⟨c₁, c₂⟩, hc⟩⟩
      dsimp [antiDiagEdge]
      have hne_c : c₂ ≠ c₁ := ne_of_gt hc
      have hnot_lt : ¬(c₂ < c₁) := lt_asymm hc
      simp only [Equiv.symm_apply_apply, dite_eq_right (ne_of_lt hr),
        dite_eq_right hne_c, dite_eq_right hnot_lt]
  right_inv p := by
    rcases p with ⟨⟨o₁, o₂⟩, ho⟩
    dsimp
    split_ifs with hrow hcol_eq hcol_lt
    · apply Subtype.ext
      refine Prod.ext ((prodFinEquiv g g).apply_symm_apply o₁) ?_
      change gridSite g ((prodFinEquiv g g).symm o₁).1 ((prodFinEquiv g g).symm o₂).2 = o₂
      rw [hrow]
      exact (prodFinEquiv g g).apply_symm_apply o₂
    · apply Subtype.ext
      refine Prod.ext ((prodFinEquiv g g).apply_symm_apply o₁) ?_
      change gridSite g ((prodFinEquiv g g).symm o₂).1 ((prodFinEquiv g g).symm o₁).2 = o₂
      rw [hcol_eq]
      exact (prodFinEquiv g g).apply_symm_apply o₂
    · apply Subtype.ext
      exact Prod.ext ((prodFinEquiv g g).apply_symm_apply o₁)
        ((prodFinEquiv g g).apply_symm_apply o₂)
    · apply Subtype.ext
      exact Prod.ext ((prodFinEquiv g g).apply_symm_apply o₁)
        ((prodFinEquiv g g).apply_symm_apply o₂)

/-- Tri-partition `Fin g × Fin g ≃ Fin g ⊕ UpperPair g ⊕ UpperPair g` (`u = v`, `u < v`, `v < u`),
giving `2 * Fintype.card (UpperPair g) = g * (g - 1)` and off-diagonal double sums. -/
def finProdTriEquiv (g : ℕ) :
    (Fin g ⊕ UpperPair g ⊕ UpperPair g) ≃ (Fin g × Fin g) where
  toFun s :=
    match s with
    | Sum.inl u => (u, u)
    | Sum.inr (Sum.inl p) => p.1
    | Sum.inr (Sum.inr p) => (p.1.2, p.1.1)
  invFun uv :=
    if heq : uv.1 = uv.2 then
      Sum.inl uv.1
    else if hlt : uv.1 < uv.2 then
      Sum.inr (Sum.inl ⟨uv, hlt⟩)
    else
      Sum.inr (Sum.inr ⟨(uv.2, uv.1), lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)⟩)
  left_inv s := by
    rcases s with u | p | p
    · dsimp; rw [dite_eq_left rfl]
    · rcases p with ⟨⟨u, v⟩, huv⟩
      dsimp
      rw [dite_eq_right (ne_of_lt huv), dite_eq_left huv]
    · rcases p with ⟨⟨u, v⟩, huv⟩
      dsimp
      rw [dite_eq_right (ne_of_gt huv), dite_eq_right (lt_asymm huv)]
  right_inv uv := by
    rcases uv with ⟨u, v⟩
    dsimp
    split_ifs with heq hlt
    · rw [heq]
    · rfl
    · rfl

lemma two_mul_card_upperPair (g : ℕ) :
    2 * Fintype.card (UpperPair g) = g * (g - 1) := by
  have hc := Fintype.card_congr (finProdTriEquiv g)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hc
  cases g with
  | zero => simp at hc ⊢
  | succ n =>
      simp only [Nat.add_sub_cancel]
      nlinarith

/-- Symmetric axis crossing-cost matrix on `Fin g`: `0` on the diagonal, and `g * w` plus the sum
of `rectW (ordUpperPair huv) q` over `q : UpperPair g` off the diagonal. -/
def axisCostMatrix {g : ℕ} (w : ℕ) (rectW : UpperPair g → UpperPair g → ℕ)
    (u v : Fin g) : ℕ :=
  if huv : u ≠ v then
    g * w + ∑ q : UpperPair g, rectW (ordUpperPair huv) q
  else
    0

lemma axisCostMatrix_diag {g : ℕ} (w : ℕ) (rectW : UpperPair g → UpperPair g → ℕ) (u : Fin g) :
    axisCostMatrix w rectW u u = 0 := by
  unfold axisCostMatrix
  simp

lemma axisCostMatrix_le_H {g : ℕ} (w : ℕ) (rectW : UpperPair g → UpperPair g → ℕ)
    (hrect : ∀ p q, rectW p q ≤ 2 * w) (u v : Fin g) :
    axisCostMatrix w rectW u v ≤ g * g * w := by
  have hg : 1 ≤ g := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) u.isLt)
  unfold axisCostMatrix
  split_ifs with huv
  · have hsum : (∑ q : UpperPair g, rectW (ordUpperPair huv) q) ≤
        Fintype.card (UpperPair g) * (2 * w) := by
      calc
        (∑ q : UpperPair g, rectW (ordUpperPair huv) q) ≤
            ∑ _q : UpperPair g, (2 * w) := Finset.sum_le_sum fun q _ => hrect _ q
        _ = Fintype.card (UpperPair g) * (2 * w) := by simp
    have h2 := two_mul_card_upperPair g
    have hmul2 : Fintype.card (UpperPair g) * (2 * w) =
        (2 * Fintype.card (UpperPair g)) * w := by ring
    rw [hmul2, h2] at hsum
    have hgg : g + g * (g - 1) = g * g := by
      cases g with
      | zero => omega
      | succ n => simp; ring
    have htot : g * w + g * (g - 1) * w = g * g * w := by
      calc
        g * w + g * (g - 1) * w = (g + g * (g - 1)) * w := by ring
        _ = g * g * w := by rw [hgg]
    omega
  · exact Nat.zero_le _

lemma matrixTotal_axisCostMatrix {g : ℕ} (w : ℕ) (rectW : UpperPair g → UpperPair g → ℕ) :
    matrixTotal (axisCostMatrix w rectW) =
      g * (g - 1) * (g * w) +
        2 * ∑ p : UpperPair g, ∑ q : UpperPair g, rectW p q := by
  unfold matrixTotal
  rw [← Fintype.sum_prod_type' (axisCostMatrix w rectW)]
  rw [← Equiv.sum_comp (finProdTriEquiv g)]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hdiag : (∑ u : Fin g, axisCostMatrix w rectW ((finProdTriEquiv g) (Sum.inl u)).1
      ((finProdTriEquiv g) (Sum.inl u)).2) = 0 := by
    refine Finset.sum_eq_zero fun u _ => axisCostMatrix_diag w rectW u
  have hup : ∀ p : UpperPair g,
      axisCostMatrix w rectW ((finProdTriEquiv g) (Sum.inr (Sum.inl p))).1
        ((finProdTriEquiv g) (Sum.inr (Sum.inl p))).2 =
      g * w + ∑ q : UpperPair g, rectW p q := by
    intro ⟨⟨u, v⟩, huv⟩
    dsimp [finProdTriEquiv, axisCostMatrix]
    rw [dite_eq_left (ne_of_lt huv)]
    have hord : ordUpperPair (ne_of_lt huv) = ⟨(u, v), huv⟩ := by
      unfold ordUpperPair; rw [dite_eq_left huv]
    rw [hord]
  have hlow : ∀ p : UpperPair g,
      axisCostMatrix w rectW ((finProdTriEquiv g) (Sum.inr (Sum.inr p))).1
        ((finProdTriEquiv g) (Sum.inr (Sum.inr p))).2 =
      g * w + ∑ q : UpperPair g, rectW p q := by
    intro ⟨⟨u, v⟩, huv⟩
    dsimp [finProdTriEquiv, axisCostMatrix]
    have hne : v ≠ u := ne_of_gt huv
    rw [dite_eq_left hne]
    have hord : ordUpperPair hne = ⟨(u, v), huv⟩ := by
      unfold ordUpperPair; rw [dite_eq_right (lt_asymm huv)]
    rw [hord]
  simp only [hdiag, zero_add, hup, hlow, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  have h2 := two_mul_card_upperPair g
  calc
    (Fintype.card (UpperPair g) * (g * w) + ∑ p : UpperPair g, ∑ q : UpperPair g, rectW p q) +
        (Fintype.card (UpperPair g) * (g * w) + ∑ p : UpperPair g, ∑ q : UpperPair g, rectW p q) =
      (2 * Fintype.card (UpperPair g)) * (g * w) +
        2 * ∑ p : UpperPair g, ∑ q : UpperPair g, rectW p q := by ring
    _ = g * (g - 1) * (g * w) +
        2 * ∑ p : UpperPair g, ∑ q : UpperPair g, rectW p q := by rw [h2]

/-- Parameters `(A, B, m₀, p, q)` governing multi-slice clique compression at ratio `ρ = p / q`. -/
structure RoundParams where
  A : ℕ
  B : ℕ
  m₀ : ℕ
  p : ℕ
  q : ℕ
  hAB : 2 ^ A ≤ 3 ^ B
  hB : 1 ≤ B
  hm₀ : 1 ≤ m₀
  hp : 2 ≤ p
  hq : 1 ≤ q

/-- Arithmetic validity condition for compressing `(k * b)²` sites of width `w` down to `k` sites
at ratio `p / q` (`b = balancedBucketSize q k = 176 q² bitLen k`). -/
def RoundParams.ValidAt (P : RoundParams) (k w : ℕ) : Prop :=
  let g := k * balancedBucketSize P.q k
  2 ≤ k ∧ 1 ≤ w ∧
    P.q * (4 * P.B * w + g * rectSymmBound P.A P.B P.m₀ w) ≤
      4 * P.B * (P.p - 1) * g * w

/-- Exact integer compressed wire width `w' = (p / q) * b² * (g² * w)`. -/
def compressedWidth (p q k w : ℕ) : ℕ :=
  let b := balancedBucketSize q k
  let g := k * b
  p * (176 * q * bitLen k) * b * (g * g * w)

lemma q_mul_compressedWidth (p q k w : ℕ) :
    q * compressedWidth p q k w =
      p * (balancedBucketSize q k) ^ 2 * ((k * balancedBucketSize q k) ^ 2 * w) := by
  unfold compressedWidth balancedBucketSize
  ring

/-- Row crossing-cost matrix for a slice assignment `χ : Rect g → Fin (w + 1)`. -/
def rowCostMatrix (P : RoundParams) {g w : ℕ} (χ : Rect g → Fin (w + 1)) :
    Fin g → Fin g → ℕ :=
  axisCostMatrix w (fun pr pc => cappedCutWidth P.A P.B P.m₀ w (χ (pr, pc)).val)

/-- Column crossing-cost matrix for a slice assignment `χ : Rect g → Fin (w + 1)`. -/
def colCostMatrix (P : RoundParams) {g w : ℕ} (χ : Rect g → Fin (w + 1)) :
    Fin g → Fin g → ℕ :=
  axisCostMatrix w (fun pc pr => cappedCutWidth P.A P.B P.m₀ w (w - (χ (pr, pc)).val))

/-- Chosen orientation (`true` = merge rows, `false` = merge columns) minimizing total cost. -/
def chooseRowOrientation (P : RoundParams) {g w : ℕ} (χ : Rect g → Fin (w + 1)) : Bool :=
  decide (matrixTotal (rowCostMatrix P χ) ≤ matrixTotal (colCostMatrix P χ))

/-- Chosen crossing-cost matrix `κ` (`rowCostMatrix` or `colCostMatrix`). -/
def chosenCostMatrix (P : RoundParams) {g w : ℕ} (χ : Rect g → Fin (w + 1)) :
    Fin g → Fin g → ℕ :=
  if chooseRowOrientation P χ then rowCostMatrix P χ else colCostMatrix P χ

/-- Chosen canonical balanced permutation `π* : Fin g → Fin g` for `(P, k, w, χ)`. -/
def chosenBalancedMap (P : RoundParams) {k w : ℕ}
    (χ : Rect (k * balancedBucketSize P.q k) → Fin (w + 1)) :
    Fin (k * balancedBucketSize P.q k) → Fin (k * balancedBucketSize P.q k) :=
  let g := k * balancedBucketSize P.q k
  canonicalBalancedMap (chosenCostMatrix P χ) P.q (g * g * w)

lemma chosenBalancedMap_bijective (P : RoundParams) {k w : ℕ}
    (χ : Rect (k * balancedBucketSize P.q k) → Fin (w + 1)) :
    Function.Bijective (chosenBalancedMap P χ) :=
  canonicalBalancedMap_bijective _ _ _

/-- **Budget Theorem for Single-Round Multi-Slice Compression**:
Whenever `P.ValidAt k w` holds, for every slice assignment `χ : Rect g → Fin (w + 1)` and every
unordered pair of distinct buckets `s < t : Fin k`, the canonical balanced permutation `π*`
achieves `bucketCrossingCost κ π* s t ≤ compressedWidth P.p P.q k w`. -/
theorem chosenBalancedMap_crossing_le (P : RoundParams) {k w : ℕ}
    (hV : P.ValidAt k w)
    (χ : Rect (k * balancedBucketSize P.q k) → Fin (w + 1))
    {s t : Fin k} (hst : s < t) :
    bucketCrossingCost (chosenCostMatrix P χ) (chosenBalancedMap P χ) s t ≤
      compressedWidth P.p P.q k w := by
  rcases hV with ⟨hk, hw, hineq⟩
  let b := balancedBucketSize P.q k
  let g := k * b
  let H := g * g * w
  have hb : 1 ≤ b := balancedBucketSize_pos P.hq k
  have hg2 : 2 ≤ g := by dsimp [g]; nlinarith
  have hH : 1 ≤ H := by dsimp [H]; exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hw
  let κ := chosenCostMatrix P χ
  have hdiag : ∀ v : Fin g, κ v v = 0 := by
    intro v
    dsimp [κ, chosenCostMatrix]
    split_ifs
    · exact axisCostMatrix_diag _ _ v
    · exact axisCostMatrix_diag _ _ v
  have hbound : ∀ v u : Fin g, κ v u ≤ H := by
    intro v u
    dsimp [κ, chosenCostMatrix]
    split_ifs
    · exact axisCostMatrix_le_H w _ (fun _ _ => cappedCutWidth_le_two_mul _ _ _ _ _) v u
    · exact axisCostMatrix_le_H w _ (fun _ _ => cappedCutWidth_le_two_mul _ _ _ _ _) v u
  have h2κ : 2 * matrixTotal κ ≤
      matrixTotal (rowCostMatrix P χ) + matrixTotal (colCostMatrix P χ) := by
    dsimp [κ]
    unfold chosenCostMatrix chooseRowOrientation
    by_cases hle : matrixTotal (rowCostMatrix P χ) ≤ matrixTotal (colCostMatrix P χ) <;>
      simp [hle] <;> omega
  have hsum_rc :
      P.B * (matrixTotal (rowCostMatrix P χ) + matrixTotal (colCostMatrix P χ)) ≤
        2 * P.B * (g * (g - 1) * (g * w)) +
          2 * ((Fintype.card (UpperPair g)) * (Fintype.card (UpperPair g)) *
            rectSymmBound P.A P.B P.m₀ w) := by
    rw [rowCostMatrix, colCostMatrix, matrixTotal_axisCostMatrix, matrixTotal_axisCostMatrix]
    -- swap the `pc, pr` sum in `colCostMatrix`
    rw [Finset.sum_comm (s := (Finset.univ : Finset (UpperPair g)))
      (f := fun pc pr => cappedCutWidth P.A P.B P.m₀ w (w - (χ (pr, pc)).val))]
    have hrect_le :
        P.B * ((∑ pr : UpperPair g, ∑ pc : UpperPair g,
            cappedCutWidth P.A P.B P.m₀ w (χ (pr, pc)).val) +
          (∑ pr : UpperPair g, ∑ pc : UpperPair g,
            cappedCutWidth P.A P.B P.m₀ w (w - (χ (pr, pc)).val))) ≤
        Fintype.card (UpperPair g) * Fintype.card (UpperPair g) *
          rectSymmBound P.A P.B P.m₀ w := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      calc
        (∑ pr : UpperPair g,
          P.B * ((∑ pc : UpperPair g, cappedCutWidth P.A P.B P.m₀ w (χ (pr, pc)).val) +
            (∑ pc : UpperPair g, cappedCutWidth P.A P.B P.m₀ w (w - (χ (pr, pc)).val)))) =
          ∑ pr : UpperPair g, ∑ pc : UpperPair g,
            P.B * (cappedCutWidth P.A P.B P.m₀ w (χ (pr, pc)).val +
              cappedCutWidth P.A P.B P.m₀ w (w - (χ (pr, pc)).val)) := by
          refine Finset.sum_congr rfl fun pr _ => ?_
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
        _ ≤ ∑ _pr : UpperPair g, ∑ _pc : UpperPair g, rectSymmBound P.A P.B P.m₀ w :=
          Finset.sum_le_sum fun pr _ => Finset.sum_le_sum fun pc _ =>
            cappedCutWidth_symm_sum_le P.hAB P.hB (Nat.le_of_lt_succ (χ (pr, pc)).isLt)
        _ = Fintype.card (UpperPair g) * Fintype.card (UpperPair g) *
            rectSymmBound P.A P.B P.m₀ w := by simp; ring
    dsimp [g, b] at hrect_le ⊢
    nlinarith
  have h4Bκ :
      4 * P.B * P.q * matrixTotal κ ≤
        4 * P.B * (P.p - 1) * (g * (g - 1)) * H := by
    have hcard_sq : 4 * (Fintype.card (UpperPair g) * Fintype.card (UpperPair g)) ≤
        (g * (g - 1)) * (g * g) := by
      have h2 := two_mul_card_upperPair g
      have hsub : g * (g - 1) ≤ g * g := Nat.mul_le_mul_left g (Nat.sub_le g 1)
      have h4 : 4 * (Fintype.card (UpperPair g) * Fintype.card (UpperPair g)) =
          (2 * Fintype.card (UpperPair g)) * (2 * Fintype.card (UpperPair g)) := by ring
      rw [h4, h2]
      exact Nat.mul_le_mul_left (g * (g - 1)) hsub
    have h4B1 : 4 * P.B * matrixTotal κ ≤
        (g * (g - 1)) * (4 * P.B * g * w + g * g * rectSymmBound P.A P.B P.m₀ w) := by
      have hmul1 : 4 * P.B * matrixTotal κ ≤
          2 * (P.B * (matrixTotal (rowCostMatrix P χ) + matrixTotal (colCostMatrix P χ))) := by
        nlinarith
      have hmul2 := Nat.mul_le_mul_left 2 hsum_rc
      have hmul3 := Nat.mul_le_mul_right (rectSymmBound P.A P.B P.m₀ w) hcard_sq
      nlinarith
    have hmul_q := Nat.mul_le_mul_left P.q h4B1
    -- hineq : P.q * (4 * P.B * w + g * rectSymmBound ...) ≤ 4 * P.B * (P.p - 1) * g * w
    have hmul_g : P.q * (4 * P.B * g * w + g * g * rectSymmBound P.A P.B P.m₀ w) ≤
        4 * P.B * (P.p - 1) * H := by
      have hlhs : P.q * (4 * P.B * g * w + g * g * rectSymmBound P.A P.B P.m₀ w) =
          g * (P.q * (4 * P.B * w + g * rectSymmBound P.A P.B P.m₀ w)) := by ring
      have hrhs : 4 * P.B * (P.p - 1) * H = g * (4 * P.B * (P.p - 1) * g * w) := by
        dsimp [H]; ring
      rw [hlhs, hrhs]
      exact Nat.mul_le_mul_left g hineq
    calc
      4 * P.B * P.q * matrixTotal κ = P.q * (4 * P.B * matrixTotal κ) := by ring
      _ ≤ P.q * ((g * (g - 1)) * (4 * P.B * g * w + g * g * rectSymmBound P.A P.B P.m₀ w)) := hmul_q
      _ = (g * (g - 1)) * (P.q * (4 * P.B * g * w + g * g * rectSymmBound P.A P.B P.m₀ w)) := by ring
      _ ≤ (g * (g - 1)) * (4 * P.B * (P.p - 1) * H) := Nat.mul_le_mul_left _ hmul_g
      _ = 4 * P.B * (P.p - 1) * (g * (g - 1)) * H := by ring
  -- Apply canonicalBalancedPerm_crossing_lt
  have hmart := canonicalBalancedPerm_crossing_lt (k := k) (b := b) hk P.hq hH (le_refl _)
    κ hdiag hbound hst
  -- Note canonicalBalancedPerm κ P.q H agrees pointwise with chosenBalancedMap P χ
  have hcost_eq :
      bucketCrossingCost κ (canonicalBalancedPerm κ P.q H) s t =
        bucketCrossingCost κ (chosenBalancedMap P χ) s t := rfl
  rw [hcost_eq] at hmart
  -- Show RHS of hmart ≤ compressedWidth P.p P.q k w in ℝ
  have hqR_pos : (0 : ℝ) < (P.q : ℝ) := by exact_mod_cast P.hq
  have hBR_pos : (0 : ℝ) < (P.B : ℝ) := by exact_mod_cast P.hB
  have hgg1_pos : (0 : ℝ) < ((g : ℝ) * ((g - 1 : ℕ) : ℝ)) := by
    have h1 : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (by omega : 0 < g)
    have h2 : (0 : ℝ) < ((g - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < g - 1)
    exact mul_pos h1 h2
  have hmean_le :
      (matrixTotal κ : ℝ) / ((g : ℝ) * ((g - 1 : ℕ) : ℝ)) ≤
        (((P.p - 1 : ℕ) : ℝ) * (H : ℝ)) / (P.q : ℝ) := by
    rw [div_le_div_iff₀ hgg1_pos hqR_pos]
    have h4BκR : (4 : ℝ) * (P.B : ℝ) * (P.q : ℝ) * (matrixTotal κ : ℝ) ≤
        (4 : ℝ) * (P.B : ℝ) * ((P.p - 1 : ℕ) : ℝ) * ((g : ℝ) * ((g - 1 : ℕ) : ℝ)) * (H : ℝ) := by
      exact_mod_cast h4Bκ
    have h4B_pos : (0 : ℝ) < 4 * (P.B : ℝ) := by positivity
    nlinarith
  have hrhs_le :
      (b : ℝ) ^ 2 * (matrixTotal κ : ℝ) / ((g : ℝ) * ((g - 1 : ℕ) : ℝ)) +
          ((b : ℝ) ^ 2 * (H : ℝ)) / (P.q : ℝ) ≤
        (compressedWidth P.p P.q k w : ℝ) := by
    have h1 : (b : ℝ) ^ 2 * ((matrixTotal κ : ℝ) / ((g : ℝ) * ((g - 1 : ℕ) : ℝ))) ≤
        (b : ℝ) ^ 2 * ((((P.p - 1 : ℕ) : ℝ) * (H : ℝ)) / (P.q : ℝ)) :=
      mul_le_mul_of_nonneg_left hmean_le (sq_nonneg _)
    have hp_sub : ((P.p - 1 : ℕ) : ℝ) + 1 = (P.p : ℝ) := by
      have hp1 : 1 ≤ P.p := le_trans (by decide) P.hp
      rw [Nat.cast_sub hp1, Nat.cast_one]; ring
    have hqw := q_mul_compressedWidth P.p P.q k w
    have hqwR : (P.q : ℝ) * (compressedWidth P.p P.q k w : ℝ) =
        (P.p : ℝ) * (b : ℝ) ^ 2 * (H : ℝ) := by
      have hcast : ((P.q * compressedWidth P.p P.q k w : ℕ) : ℝ) =
          ((P.p * b ^ 2 * (g ^ 2 * w) : ℕ) : ℝ) := by
        dsimp [b, g]; exact_mod_cast hqw
      push_cast at hcast
      dsimp [H]
      push_cast
      nlinarith
    have hcw_eq : (compressedWidth P.p P.q k w : ℝ) =
        ((P.p : ℝ) * (b : ℝ) ^ 2 * (H : ℝ)) / (P.q : ℝ) := by
      rw [eq_div_iff (ne_of_gt hqR_pos)]
      linarith
    rw [hcw_eq]
    have hcomb :
        (b : ℝ) ^ 2 * ((((P.p - 1 : ℕ) : ℝ) * (H : ℝ)) / (P.q : ℝ)) +
            ((b : ℝ) ^ 2 * (H : ℝ)) / (P.q : ℝ) =
          ((P.p : ℝ) * (b : ℝ) ^ 2 * (H : ℝ)) / (P.q : ℝ) := by
      calc
        (b : ℝ) ^ 2 * ((((P.p - 1 : ℕ) : ℝ) * (H : ℝ)) / (P.q : ℝ)) +
            ((b : ℝ) ^ 2 * (H : ℝ)) / (P.q : ℝ) =
          ((((P.p - 1 : ℕ) : ℝ) + 1) * (b : ℝ) ^ 2 * (H : ℝ)) / (P.q : ℝ) := by ring
        _ = ((P.p : ℝ) * (b : ℝ) ^ 2 * (H : ℝ)) / (P.q : ℝ) := by rw [hp_sub]
    have hmul_div : (b : ℝ) ^ 2 * (matrixTotal κ : ℝ) / ((g : ℝ) * ((g - 1 : ℕ) : ℝ)) =
        (b : ℝ) ^ 2 * ((matrixTotal κ : ℝ) / ((g : ℝ) * ((g - 1 : ℕ) : ℝ))) := by ring
    linarith
  have hlt_cw : (bucketCrossingCost κ (chosenBalancedMap P χ) s t : ℝ) <
      (compressedWidth P.p P.q k w : ℝ) := lt_of_lt_of_le hmart hrhs_le
  exact le_of_lt (by exact_mod_cast hlt_cw)

/-! ### Section 4B: Slice-History Encoding, Factor-Graph Construction, and Single-Round Theorem -/

/-- Equivalence partitioning a finite type `V` into the sigma of its fibers along `owner : V → Fin k`. -/
def fiberSigmaEquiv {V : Type} {k : ℕ} (owner : V → Fin k) :
    (Σ s : Fin k, { v : V // owner v = s }) ≃ V where
  toFun sv := sv.2.1
  invFun v := ⟨owner v, ⟨v, rfl⟩⟩
  left_inv sv := by
    rcases sv with ⟨s, ⟨v, hv⟩⟩
    subst hv
    rfl
  right_inv _ := rfl

lemma prod_fibers_eq_prod_univ {V : Type} [Fintype V] {k : ℕ}
    (owner : V → Fin k) (F : V → ZMod 2) :
    (∏ s : Fin k, ∏ v : { v : V // owner v = s }, F v.val) = ∏ v : V, F v := by
  rw [← Fintype.prod_sigma (α := fun s : Fin k => { v : V // owner v = s })
    (f := fun s v => F v.val)]
  exact Equiv.prod_comp (fiberSigmaEquiv owner) F

/-- Flat 4-tuple equivalence `((Fin g × Fin g) × (Fin g × Fin g)) ≃ Fin ((g * g) * (g * g))`. -/
def tuple4Equiv (g : ℕ) :
    ((Fin g × Fin g) × (Fin g × Fin g)) ≃ Fin ((g * g) * (g * g)) :=
  (Equiv.prodCongr (prodFinEquiv g g) (prodFinEquiv g g)).trans (prodFinEquiv (g * g) (g * g))

/-- Flat 3-tuple equivalence `((Fin g × Fin g) × Fin g) ≃ Fin ((g * g) * g)`. -/
def tuple3Equiv (g : ℕ) :
    ((Fin g × Fin g) × Fin g) ≃ Fin ((g * g) * g) :=
  (Equiv.prodCongr (prodFinEquiv g g) (Equiv.refl (Fin g))).trans (prodFinEquiv (g * g) g)

/-- Fixed bit-length of a single-round slice history on a `g × g` grid of wire width `w`. -/
def sliceHistoryBits (g w : ℕ) : ℕ :=
  ((g * g) * (g * g)) * bitLen w

/-- Fixed-length bitstring representing a single-round slice history. -/
abbrev SliceHistory (g w : ℕ) := Fin (sliceHistoryBits g w) → Bool

/-- Validity predicate on `χBits : SliceHistory g w`: upper-triangle entries `(r₁ < r₂, c₁ < c₂)`
must be `≤ w`, and all non-upper-triangle padding entries must be `0`. -/
def isValidSliceHistory {g w : ℕ} (χBits : SliceHistory g w) : Bool :=
  let raw := decodeNatVec (bitLen w) ((g * g) * (g * g)) χBits
  decide (∀ t : (Fin g × Fin g) × (Fin g × Fin g),
    if t.1.1 < t.1.2 ∧ t.2.1 < t.2.2 then raw (tuple4Equiv g t) ≤ w
    else raw (tuple4Equiv g t) = 0)

/-- Decode a `SliceHistory g w` to `Rect g → Fin (w + 1)` (defaulting out-of-range slots to `0`). -/
def decodeSliceOrZero {g w : ℕ} (χBits : SliceHistory g w) : Rect g → Fin (w + 1) :=
  let raw := decodeNatVec (bitLen w) ((g * g) * (g * g)) χBits
  fun rect =>
    let v := raw (tuple4Equiv g (rect.1.1, rect.2.1))
    if hv : v ≤ w then ⟨v, Nat.lt_succ_of_le hv⟩ else ⟨0, Nat.zero_lt_succ w⟩

/-- Encode `χ : Rect g → Fin (w + 1)` as a canonical valid `SliceHistory g w`. -/
def encodeSliceAssign {g w : ℕ} (χ : Rect g → Fin (w + 1)) : SliceHistory g w :=
  encodeNatVec (bitLen w) (Nat.succ_le_succ (Nat.zero_le _)) ((g * g) * (g * g))
    (fun idx =>
      let t := (tuple4Equiv g).symm idx
      if hr : t.1.1 < t.1.2 then
        if hc : t.2.1 < t.2.2 then
          (χ (⟨t.1, hr⟩, ⟨t.2, hc⟩)).val
        else 0
      else 0)

lemma encodeSliceAssign_raw_lt {g w : ℕ} (χ : Rect g → Fin (w + 1))
    (idx : Fin ((g * g) * (g * g))) :
    (let t := (tuple4Equiv g).symm idx
     if hr : t.1.1 < t.1.2 then
       if hc : t.2.1 < t.2.2 then (χ (⟨t.1, hr⟩, ⟨t.2, hc⟩)).val else 0
     else 0) < 2 ^ bitLen w := by
  dsimp
  have hw_lt : w < 2 ^ bitLen w := lt_two_pow_bitLen w
  split_ifs with hr hc
  · have hle : (χ (⟨((tuple4Equiv g).symm idx).1, hr⟩,
        ⟨((tuple4Equiv g).symm idx).2, hc⟩)).val ≤ w :=
      Nat.le_of_lt_succ (χ _).isLt
    exact lt_of_le_of_lt hle hw_lt
  · omega
  · omega

lemma isValidSliceHistory_encodeSliceAssign {g w : ℕ} (χ : Rect g → Fin (w + 1)) :
    isValidSliceHistory (encodeSliceAssign χ) = true := by
  unfold isValidSliceHistory encodeSliceAssign
  rw [decodeNatVec_encodeNatVec (bitLen w) (Nat.succ_le_succ (Nat.zero_le _))
    ((g * g) * (g * g)) _ (encodeSliceAssign_raw_lt χ)]
  rw [decide_eq_true_iff]
  intro t
  simp only [Equiv.symm_apply_apply]
  by_cases hr : t.1.1 < t.1.2
  · by_cases hc : t.2.1 < t.2.2
    · have hboth : t.1.1 < t.1.2 ∧ t.2.1 < t.2.2 := ⟨hr, hc⟩
      rw [ite_eq_left hboth, dite_eq_left hr, dite_eq_left hc]
      exact Nat.le_of_lt_succ (χ _).isLt
    · have hnb : ¬(t.1.1 < t.1.2 ∧ t.2.1 < t.2.2) := fun h => hc h.2
      rw [ite_eq_right hnb, dite_eq_left hr, dite_eq_right hc]
  · have hnb : ¬(t.1.1 < t.1.2 ∧ t.2.1 < t.2.2) := fun h => hr h.1
    rw [ite_eq_right hnb, dite_eq_right hr]

lemma decodeSliceOrZero_encodeSliceAssign {g w : ℕ} (χ : Rect g → Fin (w + 1)) :
    decodeSliceOrZero (encodeSliceAssign χ) = χ := by
  unfold decodeSliceOrZero encodeSliceAssign
  rw [decodeNatVec_encodeNatVec (bitLen w) (Nat.succ_le_succ (Nat.zero_le _))
    ((g * g) * (g * g)) _ (encodeSliceAssign_raw_lt χ)]
  funext ⟨⟨⟨r₁, r₂⟩, hr⟩, ⟨⟨c₁, c₂⟩, hc⟩⟩
  dsimp
  simp only [Equiv.symm_apply_apply, dite_eq_left hr, dite_eq_left hc]
  have hle : (χ (⟨(r₁, r₂), hr⟩, ⟨(c₁, c₂), hc⟩)).val ≤ w := Nat.le_of_lt_succ (χ _).isLt
  rw [dite_eq_left hle]

lemma encodeSliceAssign_decodeSliceOrZero {g w : ℕ} {χBits : SliceHistory g w}
    (hvalid : isValidSliceHistory χBits = true) :
    encodeSliceAssign (decodeSliceOrZero χBits) = χBits := by
  have hv := of_decide_eq_true hvalid
  unfold encodeSliceAssign decodeSliceOrZero
  dsimp only
  have hvec_eq :
      (fun idx : Fin ((g * g) * (g * g)) =>
        let t := (tuple4Equiv g).symm idx
        if hr : t.1.1 < t.1.2 then
          if hc : t.2.1 < t.2.2 then
            (let v := decodeNatVec (bitLen w) ((g * g) * (g * g)) χBits
                (tuple4Equiv g (t.1, t.2))
             if hv' : v ≤ w then (⟨v, Nat.lt_succ_of_le hv'⟩ : Fin (w + 1))
             else ⟨0, Nat.zero_lt_succ w⟩).val
          else 0
        else 0) =
      decodeNatVec (bitLen w) ((g * g) * (g * g)) χBits := by
    funext idx
    let t := (tuple4Equiv g).symm idx
    have ht_idx : tuple4Equiv g (t.1, t.2) = idx := by
      change tuple4Equiv g t = idx
      exact (tuple4Equiv g).apply_symm_apply idx
    have hvt := hv t
    dsimp only
    by_cases hr : t.1.1 < t.1.2
    · by_cases hc : t.2.1 < t.2.2
      · have hboth : t.1.1 < t.1.2 ∧ t.2.1 < t.2.2 := ⟨hr, hc⟩
        rw [ite_eq_left hboth] at hvt
        rw [dite_eq_left hr, dite_eq_left hc, ht_idx]
        rw [ht_idx] at hvt
        rw [dite_eq_left hvt]
      · have hnb : ¬(t.1.1 < t.1.2 ∧ t.2.1 < t.2.2) := fun h => hc h.2
        rw [ite_eq_right hnb, ht_idx] at hvt
        rw [dite_eq_left hr, dite_eq_right hc, hvt]
    · have hnb : ¬(t.1.1 < t.1.2 ∧ t.2.1 < t.2.2) := fun h => hr h.1
      rw [ite_eq_right hnb, ht_idx] at hvt
      rw [dite_eq_right hr, hvt]
  rw [hvec_eq]
  exact encodeNatVec_decodeNatVec (bitLen w) (Nat.succ_le_succ (Nat.zero_le _))
    ((g * g) * (g * g)) χBits

/-- Row-based site ownership on `Fin (g * g)`. -/
def rowOwnerFn {k b : ℕ} (π : Fin (k * b) → Fin (k * b)) (hπ : Function.Bijective π)
    (o : Fin ((k * b) * (k * b))) : Fin k :=
  axisBucket π hπ ((prodFinEquiv (k * b) (k * b)).symm o).1

/-- Column-based site ownership on `Fin (g * g)`. -/
def colOwnerFn {k b : ℕ} (π : Fin (k * b) → Fin (k * b)) (hπ : Function.Bijective π)
    (o : Fin ((k * b) * (k * b))) : Fin k :=
  axisBucket π hπ ((prodFinEquiv (k * b) (k * b)).symm o).2

/-- Canonical site ownership map `roundOwner : Fin (g * g) → Fin k` for `(P, k, w, χBits)`
(depends only on `(P, k, w, χBits)`, never on `K`). -/
def roundOwner (P : RoundParams) (k w : ℕ)
    (χBits : SliceHistory (k * balancedBucketSize P.q k) w) :
    Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) → Fin k :=
  let χ := decodeSliceOrZero χBits
  let π := chosenBalancedMap P χ
  let hπ := chosenBalancedMap_bijective P χ
  if chooseRowOrientation P χ then
    rowOwnerFn π hπ
  else
    colOwnerFn π hπ

/-- Computable bijection `{ o // rowOwnerFn π hπ o = s } ≃ Fin b × Fin (k * b)`. -/
def rowOwnerFiberEquiv {k b : ℕ} (π : Fin (k * b) → Fin (k * b))
    (hπ : Function.Bijective π) (s : Fin k) :
    (Fin b × Fin (k * b)) ≃ { o : Fin ((k * b) * (k * b)) // rowOwnerFn π hπ o = s } where
  toFun ic :=
    ⟨gridSite (k * b) (π (bucketSlot k b s ic.1)) ic.2, by
      unfold rowOwnerFn gridSite
      rw [Equiv.symm_apply_apply]
      exact axisBucket_bucketSlot π hπ s ic.1⟩
  invFun o :=
    let rc := (prodFinEquiv (k * b) (k * b)).symm o.1
    (((bucketDecompEquiv π hπ).symm rc.1).2, rc.2)
  left_inv ic := by
    rcases ic with ⟨i, c⟩
    dsimp [gridSite]
    rw [Equiv.symm_apply_apply]
    dsimp
    have h := (bucketDecompEquiv π hπ).symm_apply_apply (s, i)
    exact Prod.ext (congrArg Prod.snd h) rfl
  right_inv o := by
    rcases o with ⟨oVal, ho⟩
    apply Subtype.ext
    dsimp [gridSite]
    unfold rowOwnerFn axisBucket at ho
    let rc := (prodFinEquiv (k * b) (k * b)).symm oVal
    have hpair : (s, ((bucketDecompEquiv π hπ).symm rc.1).2) =
        (bucketDecompEquiv π hπ).symm rc.1 := Prod.ext ho.symm rfl
    have hrow : π (bucketSlot k b s ((bucketDecompEquiv π hπ).symm rc.1).2) = rc.1 := by
      change bucketDecompEquiv π hπ (s, ((bucketDecompEquiv π hπ).symm rc.1).2) = rc.1
      rw [hpair, Equiv.apply_symm_apply]
    rw [hrow]
    exact (prodFinEquiv (k * b) (k * b)).apply_symm_apply oVal

/-- Computable bijection `{ o // colOwnerFn π hπ o = s } ≃ Fin b × Fin (k * b)`. -/
def colOwnerFiberEquiv {k b : ℕ} (π : Fin (k * b) → Fin (k * b))
    (hπ : Function.Bijective π) (s : Fin k) :
    (Fin b × Fin (k * b)) ≃ { o : Fin ((k * b) * (k * b)) // colOwnerFn π hπ o = s } where
  toFun ir :=
    ⟨gridSite (k * b) ir.2 (π (bucketSlot k b s ir.1)), by
      unfold colOwnerFn gridSite
      rw [Equiv.symm_apply_apply]
      exact axisBucket_bucketSlot π hπ s ir.1⟩
  invFun o :=
    let rc := (prodFinEquiv (k * b) (k * b)).symm o.1
    (((bucketDecompEquiv π hπ).symm rc.2).2, rc.1)
  left_inv ir := by
    rcases ir with ⟨i, r⟩
    dsimp [gridSite]
    rw [Equiv.symm_apply_apply]
    dsimp
    have h := (bucketDecompEquiv π hπ).symm_apply_apply (s, i)
    exact Prod.ext (congrArg Prod.snd h) rfl
  right_inv o := by
    rcases o with ⟨oVal, ho⟩
    apply Subtype.ext
    dsimp [gridSite]
    unfold colOwnerFn axisBucket at ho
    let rc := (prodFinEquiv (k * b) (k * b)).symm oVal
    have hpair : (s, ((bucketDecompEquiv π hπ).symm rc.2).2) =
        (bucketDecompEquiv π hπ).symm rc.2 := Prod.ext ho.symm rfl
    have hcol : π (bucketSlot k b s ((bucketDecompEquiv π hπ).symm rc.2).2) = rc.2 := by
      change bucketDecompEquiv π hπ (s, ((bucketDecompEquiv π hπ).symm rc.2).2) = rc.2
      rw [hpair, Equiv.apply_symm_apply]
    rw [hcol]
    exact (prodFinEquiv (k * b) (k * b)).apply_symm_apply oVal

/-- Computable enumeration `Fin (b * g) ≃ { o // roundOwner P k w χBits o = s }` of the exact
`b * g` old sites owned by site `s : Fin k`. -/
def roundOwnerFiberEquiv (P : RoundParams) (k w : ℕ)
    (χBits : SliceHistory (k * balancedBucketSize P.q k) w) (s : Fin k) :
    let b := balancedBucketSize P.q k
    let g := k * b
    Fin (b * g) ≃ { o : Fin (g * g) // roundOwner P k w χBits o = s } := by
  intro b g
  let χ := decodeSliceOrZero χBits
  let π := chosenBalancedMap P χ
  let hπ := chosenBalancedMap_bijective P χ
  refine (prodFinEquiv b g).symm.trans ?_
  unfold roundOwner
  by_cases hrow : chooseRowOrientation P χ = true
  · rw [ite_eq_left hrow]
    exact rowOwnerFiberEquiv π hπ s
  · rw [ite_eq_right hrow]
    exact colOwnerFiberEquiv π hπ s

lemma card_roundOwnerFiber (P : RoundParams) (k w : ℕ)
    (χBits : SliceHistory (k * balancedBucketSize P.q k) w) (s : Fin k) :
    let b := balancedBucketSize P.q k
    let g := k * b
    Fintype.card { o : Fin (g * g) // roundOwner P k w χBits o = s } = b * g := by
  intro b g
  simpa using (Fintype.card_congr (roundOwnerFiberEquiv P k w χBits s)).symm

/-- Unified active-width summation lemma for any `BinaryFactorGraph` whose `(g * g) * g` straight
factors and `(g * g) * (g * g)` rectangle factors follow `(axisBucket π hπ u₁, axisBucket π hπ u₂)`
on `u₁ < u₂`. -/
lemma sum_activeWidth_eq_bucketCrossingCost
    {V : Type} {α : V → Type} {k b w w' : ℕ} (hk : 2 ≤ k)
    (π : Fin (k * b) → Fin (k * b)) (hπ : Function.Bijective π)
    (rectW : UpperPair (k * b) → UpperPair (k * b) → ℕ)
    (G : BinaryFactorGraph V α k w'
      (((k * b) * (k * b)) * (k * b) + ((k * b) * (k * b)) * ((k * b) * (k * b))))
    (hStraight : ∀ t3 : (Fin (k * b) × Fin (k * b)) × Fin (k * b),
      let f := sumFinEquiv _ _ (Sum.inl (tuple3Equiv (k * b) t3))
      if t3.1.1 < t3.1.2 then
        G.end1 f = axisBucket π hπ t3.1.1 ∧
        G.end2 f = axisBucket π hπ t3.1.2 ∧
        G.fWidth f = w
      else
        G.end1 f = G.end2 f)
    (hRect : ∀ t4 : (Fin (k * b) × Fin (k * b)) × (Fin (k * b) × Fin (k * b)),
      let f := sumFinEquiv _ _ (Sum.inr (tuple4Equiv (k * b) t4))
      if hu : t4.1.1 < t4.1.2 then
        if hq : t4.2.1 < t4.2.2 then
          G.end1 f = axisBucket π hπ t4.1.1 ∧
          G.end2 f = axisBucket π hπ t4.1.2 ∧
          G.fWidth f = rectW ⟨t4.1, hu⟩ ⟨t4.2, hq⟩
        else
          G.end1 f = G.end2 f
      else
        G.end1 f = G.end2 f)
    {s t : Fin k} (hst : s < t) :
    (∑ f, G.activeWidth f s t) =
      bucketCrossingCost (axisCostMatrix w rectW) π s t := by
  let g := k * b
  have hst_ne : s ≠ t := ne_of_lt hst
  have hnc_of_eq : ∀ f, G.end1 f = G.end2 f → ¬G.crossesPair f s t := by
    intro f heq
    unfold BinaryFactorGraph.crossesPair
    rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact hst_ne (h1.symm.trans (heq.trans h2))
    · exact hst_ne (h2.symm.trans (heq.symm.trans h1))
  -- Split `∑ f` into straight sum and rectangle sum
  rw [← Equiv.sum_comp (sumFinEquiv ((g * g) * g) ((g * g) * (g * g))),
    Fintype.sum_sum_type]
  -- Helper evaluating `∑ (u₁, u₂) : Fin g × Fin g, if u₁ < u₂ ∧ crossesPair then val (ordUpperPair)`
  have hpair_collapse : ∀ (val : UpperPair g → ℕ),
      (∑ uv : Fin g × Fin g,
        if hu : uv.1 < uv.2 then
          if (axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
              (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s) then
            val ⟨uv, hu⟩
          else 0
        else 0) =
      ∑ i : Fin b, ∑ j : Fin b,
        val (ordUpperPair (hπ.1.ne (bucketSlot_ne_of_ne hst_ne i j))) := by
    intro val
    let eB := bucketDecompEquiv π hπ
    rw [← Equiv.sum_comp (Equiv.prodCongr eB eB), Fintype.sum_prod_type]
    simp only [Equiv.prodCongr_apply, Prod.map_apply, Fintype.sum_prod_type]
    -- Now outer sums are `∑ s₁ : Fin k, ∑ i₁ : Fin b, ∑ s₂ : Fin k, ∑ i₂ : Fin b`
    have hsimp_b : ∀ (s₁ : Fin k) (i₁ : Fin b) (s₂ : Fin k) (i₂ : Fin b),
        (if hu : eB (s₁, i₁) < eB (s₂, i₂) then
          if (axisBucket π hπ (eB (s₁, i₁)) = s ∧ axisBucket π hπ (eB (s₂, i₂)) = t) ∨
              (axisBucket π hπ (eB (s₁, i₁)) = t ∧ axisBucket π hπ (eB (s₂, i₂)) = s) then
            val ⟨(eB (s₁, i₁), eB (s₂, i₂)), hu⟩
          else 0
        else 0) =
        (if s₁ = s ∧ s₂ = t then
          if hu : π (bucketSlot k b s i₁) < π (bucketSlot k b t i₂) then
            val ⟨(π (bucketSlot k b s i₁), π (bucketSlot k b t i₂)), hu⟩
          else 0
        else 0) +
        (if s₁ = t ∧ s₂ = s then
          if hu : π (bucketSlot k b t i₁) < π (bucketSlot k b s i₂) then
            val ⟨(π (bucketSlot k b t i₁), π (bucketSlot k b s i₂)), hu⟩
          else 0
        else 0) := by
      intro s₁ i₁ s₂ i₂
      have hb1 : axisBucket π hπ (eB (s₁, i₁)) = s₁ := axisBucket_bucketSlot π hπ s₁ i₁
      have hb2 : axisBucket π hπ (eB (s₂, i₂)) = s₂ := axisBucket_bucketSlot π hπ s₂ i₂
      rw [hb1, hb2]
      by_cases h1 : s₁ = s ∧ s₂ = t
      · rcases h1 with ⟨rfl, rfl⟩
        have hnot2 : ¬(s₁ = s₂ ∧ s₂ = s₁) := fun h => hst_ne h.1
        rw [ite_eq_left ⟨rfl, rfl⟩, ite_eq_right hnot2, add_zero]
        have hor : (s₁ = s₁ ∧ s₂ = s₂) ∨ (s₁ = s₂ ∧ s₂ = s₁) := Or.inl ⟨rfl, rfl⟩
        dsimp [eB]
        by_cases hu : π (bucketSlot k b s₁ i₁) < π (bucketSlot k b s₂ i₂)
        · rw [dite_eq_left hu, dite_eq_left hu, ite_eq_left hor]
        · rw [dite_eq_right hu, dite_eq_right hu]
      · rw [ite_eq_right h1, zero_add]
        by_cases h2 : s₁ = t ∧ s₂ = s
        · rcases h2 with ⟨rfl, rfl⟩
          rw [ite_eq_left ⟨rfl, rfl⟩]
          have hor : (s₁ = s₂ ∧ s₂ = s₁) ∨ (s₁ = s₁ ∧ s₂ = s₂) := Or.inr ⟨rfl, rfl⟩
          dsimp [eB]
          by_cases hu : π (bucketSlot k b s₁ i₁) < π (bucketSlot k b s₂ i₂)
          · rw [dite_eq_left hu, dite_eq_left hu, ite_eq_left hor]
          · rw [dite_eq_right hu, dite_eq_right hu]
        · rw [ite_eq_right h2]
          have hnor : ¬((s₁ = s ∧ s₂ = t) ∨ (s₁ = t ∧ s₂ = s)) := by tauto
          by_cases hu : eB (s₁, i₁) < eB (s₂, i₂)
          · rw [dite_eq_left hu, ite_eq_right hnor]
          · rw [dite_eq_right hu]
    simp only [hsimp_b, Finset.sum_add_distrib]
    -- Evaluate first double-bucket sum (`s₁ = s, s₂ = t`) and second (`s₁ = t, s₂ = s`)
    have hpart1 :
        (∑ s₁ : Fin k, ∑ i₁ : Fin b, ∑ s₂ : Fin k, ∑ i₂ : Fin b,
          if s₁ = s ∧ s₂ = t then
            if hu : π (bucketSlot k b s i₁) < π (bucketSlot k b t i₂) then
              val ⟨(π (bucketSlot k b s i₁), π (bucketSlot k b t i₂)), hu⟩
            else 0
          else 0) =
        ∑ i : Fin b, ∑ j : Fin b,
          if hu : π (bucketSlot k b s i) < π (bucketSlot k b t j) then
            val ⟨(π (bucketSlot k b s i), π (bucketSlot k b t j)), hu⟩
          else 0 := by
      have hs1 : ∀ s₁ : Fin k,
          (∑ i₁ : Fin b, ∑ s₂ : Fin k, ∑ i₂ : Fin b,
            if s₁ = s ∧ s₂ = t then
              if hu : π (bucketSlot k b s i₁) < π (bucketSlot k b t i₂) then
                val ⟨(π (bucketSlot k b s i₁), π (bucketSlot k b t i₂)), hu⟩
              else 0
            else 0) =
          if s₁ = s then
            ∑ i₁ : Fin b, ∑ i₂ : Fin b,
              if hu : π (bucketSlot k b s i₁) < π (bucketSlot k b t i₂) then
                val ⟨(π (bucketSlot k b s i₁), π (bucketSlot k b t i₂)), hu⟩
              else 0
          else 0 := by
        intro s₁
        by_cases hs₁ : s₁ = s
        · subst hs₁
          simp
        · simp [hs₁]
      simp only [hs1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hpart2 :
        (∑ s₁ : Fin k, ∑ i₁ : Fin b, ∑ s₂ : Fin k, ∑ i₂ : Fin b,
          if s₁ = t ∧ s₂ = s then
            if hu : π (bucketSlot k b t i₁) < π (bucketSlot k b s i₂) then
              val ⟨(π (bucketSlot k b t i₁), π (bucketSlot k b s i₂)), hu⟩
            else 0
          else 0) =
        ∑ i : Fin b, ∑ j : Fin b,
          if hu : π (bucketSlot k b t j) < π (bucketSlot k b s i) then
            val ⟨(π (bucketSlot k b t j), π (bucketSlot k b s i)), hu⟩
          else 0 := by
      have hs1 : ∀ s₁ : Fin k,
          (∑ i₁ : Fin b, ∑ s₂ : Fin k, ∑ i₂ : Fin b,
            if s₁ = t ∧ s₂ = s then
              if hu : π (bucketSlot k b t i₁) < π (bucketSlot k b s i₂) then
                val ⟨(π (bucketSlot k b t i₁), π (bucketSlot k b s i₂)), hu⟩
              else 0
            else 0) =
          if s₁ = t then
            ∑ i₁ : Fin b, ∑ i₂ : Fin b,
              if hu : π (bucketSlot k b t i₁) < π (bucketSlot k b s i₂) then
                val ⟨(π (bucketSlot k b t i₁), π (bucketSlot k b s i₂)), hu⟩
              else 0
          else 0 := by
        intro s₁
        by_cases hs₁ : s₁ = t
        · subst hs₁; simp
        · simp [hs₁]
      simp only [hs1, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      exact Finset.sum_comm
    rw [hpart1, hpart2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hne_ij : π (bucketSlot k b s i) ≠ π (bucketSlot k b t j) :=
      hπ.1.ne (bucketSlot_ne_of_ne hst_ne i j)
    unfold ordUpperPair
    by_cases hlt : π (bucketSlot k b s i) < π (bucketSlot k b t j)
    · have hngt : ¬(π (bucketSlot k b t j) < π (bucketSlot k b s i)) := lt_asymm hlt
      rw [dite_eq_left hlt, dite_eq_right hngt, dite_eq_left hlt, add_zero]
    · have hgt : π (bucketSlot k b t j) < π (bucketSlot k b s i) :=
        lt_of_le_of_ne (le_of_not_gt hlt) hne_ij.symm
      rw [dite_eq_right hlt, dite_eq_left hgt, dite_eq_right hlt, zero_add]
  -- Evaluate straight sum
  have hsum1 :
      (∑ idx1 : Fin ((g * g) * g), G.activeWidth (sumFinEquiv _ _ (Sum.inl idx1)) s t) =
        ∑ i : Fin b, ∑ j : Fin b, g * w := by
    rw [← Equiv.sum_comp (tuple3Equiv g), Fintype.sum_prod_type]
    have hterm1 : ∀ (uv : Fin g × Fin g),
        (∑ q : Fin g, G.activeWidth (sumFinEquiv _ _ (Sum.inl (tuple3Equiv g (uv, q)))) s t) =
        if hu : uv.1 < uv.2 then
          if (axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
              (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s) then
            g * w
          else 0
        else 0 := by
      intro uv
      by_cases hu : uv.1 < uv.2
      · rw [dite_eq_left hu]
        have hq_all : ∀ q : Fin g,
            G.activeWidth (sumFinEquiv _ _ (Sum.inl (tuple3Equiv g (uv, q)))) s t =
              if (axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
                  (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s) then w else 0 := by
          intro q
          have hs := hStraight (uv, q)
          dsimp only at hs
          rw [ite_eq_left hu] at hs
          rcases hs with ⟨he1, he2, hfw⟩
          have hiff :
              G.crossesPair (sumFinEquiv _ _ (Sum.inl (tuple3Equiv g (uv, q)))) s t ↔
                ((axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
                  (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s)) := by
            unfold BinaryFactorGraph.crossesPair
            dsimp [g]; rw [he1, he2]
          unfold BinaryFactorGraph.activeWidth
          dsimp [g] at hiff ⊢
          rw [hfw]
          by_cases hc : (axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
              (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s)
          · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
          · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
        simp only [hq_all]
        split_ifs <;> simp [g]
      · rw [dite_eq_right hu]
        refine Finset.sum_eq_zero fun q _ => ?_
        have hs := hStraight (uv, q)
        dsimp only at hs
        rw [ite_eq_right hu] at hs
        unfold BinaryFactorGraph.activeWidth
        rw [ite_eq_right (hnc_of_eq _ hs)]
    simp only [hterm1]
    exact hpair_collapse (fun _ => g * w)
  -- Evaluate rectangle sum
  have hsum2 :
      (∑ idx2 : Fin ((g * g) * (g * g)), G.activeWidth (sumFinEquiv _ _ (Sum.inr idx2)) s t) =
        ∑ i : Fin b, ∑ j : Fin b,
          ∑ q : UpperPair g,
            rectW (ordUpperPair (hπ.1.ne (bucketSlot_ne_of_ne hst_ne i j))) q := by
    rw [← Equiv.sum_comp (tuple4Equiv g), Fintype.sum_prod_type]
    have hterm2 : ∀ (uv : Fin g × Fin g),
        (∑ qq : Fin g × Fin g,
          G.activeWidth (sumFinEquiv _ _ (Sum.inr (tuple4Equiv g (uv, qq)))) s t) =
        if hu : uv.1 < uv.2 then
          if (axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
              (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s) then
            ∑ q : UpperPair g, rectW ⟨uv, hu⟩ q
          else 0
        else 0 := by
      intro uv
      by_cases hu : uv.1 < uv.2
      · rw [dite_eq_left hu]
        have hqq_all : ∀ qq : Fin g × Fin g,
            G.activeWidth (sumFinEquiv _ _ (Sum.inr (tuple4Equiv g (uv, qq)))) s t =
              if (axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
                  (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s) then
                if hq : qq.1 < qq.2 then rectW ⟨uv, hu⟩ ⟨qq, hq⟩ else 0
              else 0 := by
          intro qq
          have hr := hRect (uv, qq)
          dsimp only at hr
          rw [dite_eq_left hu] at hr
          by_cases hq : qq.1 < qq.2
          · rw [dite_eq_left hq] at hr
            rcases hr with ⟨he1, he2, hfw⟩
            have hiff :
                G.crossesPair (sumFinEquiv _ _ (Sum.inr (tuple4Equiv g (uv, qq)))) s t ↔
                  ((axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
                    (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s)) := by
              unfold BinaryFactorGraph.crossesPair
              dsimp [g]; rw [he1, he2]
            unfold BinaryFactorGraph.activeWidth
            dsimp [g] at hiff ⊢
            rw [hfw, dite_eq_left hq]
            by_cases hc : (axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
                (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s)
            · rw [ite_eq_left (hiff.mpr hc), ite_eq_left hc]
            · rw [ite_eq_right (mt hiff.mp hc), ite_eq_right hc]
          · rw [dite_eq_right hq] at hr
            unfold BinaryFactorGraph.activeWidth
            rw [ite_eq_right (hnc_of_eq _ hr), dite_eq_right hq]
            by_cases hc : (axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
                (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s)
            · rw [ite_eq_left hc]
            · rw [ite_eq_right hc]
        simp only [hqq_all]
        by_cases hc : (axisBucket π hπ uv.1 = s ∧ axisBucket π hπ uv.2 = t) ∨
            (axisBucket π hπ uv.1 = t ∧ axisBucket π hπ uv.2 = s)
        · simp only [ite_eq_left hc]
          -- rewrite `∑ qq : Fin g × Fin g, if hq : qq.1 < qq.2 then rectW ⟨uv, hu⟩ ⟨qq, hq⟩ else 0`
          let fQ : Fin g × Fin g → ℕ := fun qq =>
            if hq : qq.1 < qq.2 then rectW ⟨uv, hu⟩ ⟨qq, hq⟩ else 0
          change (∑ qq : Fin g × Fin g, fQ qq) = _
          have hfilt : (∑ qq : Fin g × Fin g, fQ qq) =
              ∑ qq ∈ Finset.univ.filter (fun qq : Fin g × Fin g => qq.1 < qq.2), fQ qq := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun qq _ => ?_
            dsimp [fQ]; split_ifs <;> rfl
          rw [hfilt, Finset.sum_subtype (p := fun qq : Fin g × Fin g => qq.1 < qq.2)
            (Finset.univ.filter (fun qq : Fin g × Fin g => qq.1 < qq.2))
            (fun _ => Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _)))
            fQ]
          refine Finset.sum_congr rfl fun q _ => ?_
          dsimp [fQ]; rw [dite_eq_left q.2]
        · simp [hc]
      · rw [dite_eq_right hu]
        refine Finset.sum_eq_zero fun qq _ => ?_
        have hr := hRect (uv, qq)
        dsimp only at hr
        rw [dite_eq_right hu] at hr
        unfold BinaryFactorGraph.activeWidth
        rw [ite_eq_right (hnc_of_eq _ hr)]
    simp only [hterm2]
    exact hpair_collapse (fun pr => ∑ q : UpperPair g, rectW pr q)
  rw [hsum1, hsum2, ← Finset.sum_add_distrib]
  unfold bucketCrossingCost
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne_ij : π (bucketSlot k b s i) ≠ π (bucketSlot k b t j) :=
    hπ.1.ne (bucketSlot_ne_of_ne hst_ne i j)
  unfold axisCostMatrix
  rw [dite_eq_left hne_ij]

/-- Packaged single binary cut factor over `owner : V → Fin k`, eliminating dependent `dite`
repetition across `end1`, `end2`, `fWidth`, `half1`, and `half2`. -/
structure SingleCutFactor {V : Type} {k : ℕ} (owner : V → Fin k) (α : V → Type) where
  end1 : Fin k
  end2 : Fin k
  fWidth : ℕ
  half1 : LocalVars owner α end1 → (Fin fWidth → Bool) → ZMod 2
  half2 : LocalVars owner α end2 → (Fin fWidth → Bool) → ZMod 2

/-- Dummy width-0 constant-1 factor (contributes `1` to the value and `0` bits to all labels). -/
def dummyCutFactor {V : Type} {k : ℕ} (hk : 1 ≤ k) (owner : V → Fin k) (α : V → Type) :
    SingleCutFactor owner α where
  end1 := ⟨0, hk⟩
  end2 := ⟨0, hk⟩
  fWidth := 0
  half1 := fun _ _ => 1
  half2 := fun _ _ => 1

/-- Assemble a `BinaryFactorGraph` from an ownership map, internal site functions, and a family of
`SingleCutFactor`s. -/
def mkFactorGraph {V : Type} {α : V → Type} {k : ℕ} (w' M : ℕ)
    (owner : V → Fin k)
    (internalFn : (s : Fin k) → LocalVars owner α s → ZMod 2)
    (factors : Fin M → SingleCutFactor owner α) :
    BinaryFactorGraph V α k w' M where
  owner := owner
  internalFn := internalFn
  end1 f := (factors f).end1
  end2 f := (factors f).end2
  fWidth f := (factors f).fWidth
  half1 f := (factors f).half1
  half2 f := (factors f).half2

/-- Row-orientation factor graph on `Fin (g * g)` (`g = k * b`). -/
def buildRowGraph (P : RoundParams) (k w : ℕ) (hk : 2 ≤ k)
    (χ : Rect (k * balancedBucketSize P.q k) → Fin (w + 1))
    (ownedFn : (s : Fin k) →
      (o : { o : Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) //
        rowOwnerFn (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ) o = s }) →
      (Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) → Fin w → Bool) →
        ZMod 2) :
    let g := k * balancedBucketSize P.q k
    BinaryFactorGraph (Fin (g * g)) (fun _ => Fin (g * g) → Fin w → Bool)
      k (compressedWidth P.p P.q k w) (((g * g) * g) + ((g * g) * (g * g))) := by
  intro g
  let π := chosenBalancedMap P χ
  let hπ := chosenBalancedMap_bijective P χ
  let own := rowOwnerFn π hπ
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  refine mkFactorGraph (compressedWidth P.p P.q k w) (((g * g) * g) + ((g * g) * (g * g))) own
    (fun s loc =>
      (∏ o : { o : Fin (g * g) // own o = s },
        ownedFn s o (loc o) * boolVecEqZ2 (loc o o.val) (fun _ => false)) *
      (∏ rp : { rp : Fin g × UpperPair g // axisBucket π hπ rp.1 = s },
        let o₁ : { o : Fin (g * g) // own o = s } :=
          ⟨(sameRowEdge rp.val).1.1, by
            dsimp [own, rowOwnerFn, sameRowEdge, gridSite]
            rw [Equiv.symm_apply_apply]; exact rp.2⟩
        let o₂ : { o : Fin (g * g) // own o = s } :=
          ⟨(sameRowEdge rp.val).1.2, by
            dsimp [own, rowOwnerFn, sameRowEdge, gridSite]
            rw [Equiv.symm_apply_apply]; exact rp.2⟩
        boolVecEqZ2 (loc o₁ o₂.val) (loc o₂ o₁.val)))
    (fun f =>
      match (sumFinEquiv ((g * g) * g) ((g * g) * (g * g))).symm f with
      | Sum.inl idx1 =>
          let t3 := (tuple3Equiv g).symm idx1
          if hr : t3.1.1 < t3.1.2 then
            let s₁ := axisBucket π hπ t3.1.1
            let s₂ := axisBucket π hπ t3.1.2
            let o₁ : { o : Fin (g * g) // own o = s₁ } :=
              ⟨gridSite g t3.1.1 t3.2, by
                dsimp [own, rowOwnerFn, gridSite]; rw [Equiv.symm_apply_apply]⟩
            let o₂ : { o : Fin (g * g) // own o = s₂ } :=
              ⟨gridSite g t3.1.2 t3.2, by
                dsimp [own, rowOwnerFn, gridSite]; rw [Equiv.symm_apply_apply]⟩
            { end1 := s₁
              end2 := s₂
              fWidth := w
              half1 := fun loc₁ z => boolVecEqZ2 (loc₁ o₁ o₂.val) z
              half2 := fun loc₂ z => boolVecEqZ2 (loc₂ o₂ o₁.val) z }
          else
            dummyCutFactor hk1 own _
      | Sum.inr idx2 =>
          let t4 := (tuple4Equiv g).symm idx2
          if hr : t4.1.1 < t4.1.2 then
            if hc : t4.2.1 < t4.2.2 then
              let rect : Rect g := (⟨t4.1, hr⟩, ⟨t4.2, hc⟩)
              let θ := (χ rect).val
              let s₁ := axisBucket π hπ t4.1.1
              let s₂ := axisBucket π hπ t4.1.2
              let tl : { o : Fin (g * g) // own o = s₁ } :=
                ⟨(mainDiagEdge rect).1.1, by
                  dsimp [own, rowOwnerFn, mainDiagEdge, gridSite]; rw [Equiv.symm_apply_apply]⟩
              let tr : { o : Fin (g * g) // own o = s₁ } :=
                ⟨(antiDiagEdge rect).1.1, by
                  dsimp [own, rowOwnerFn, antiDiagEdge, gridSite]; rw [Equiv.symm_apply_apply]⟩
              let bl : { o : Fin (g * g) // own o = s₂ } :=
                ⟨(antiDiagEdge rect).1.2, by
                  dsimp [own, rowOwnerFn, antiDiagEdge, gridSite]; rw [Equiv.symm_apply_apply]⟩
              let br : { o : Fin (g * g) // own o = s₂ } :=
                ⟨(mainDiagEdge rect).1.2, by
                  dsimp [own, rowOwnerFn, mainDiagEdge, gridSite]; rw [Equiv.symm_apply_apply]⟩
              { end1 := s₁
                end2 := s₂
                fWidth := cappedCutWidth P.A P.B P.m₀ w θ
                half1 := fun loc₁ z =>
                  cappedRowTop P.A P.B P.m₀ w θ P.hm₀ (loc₁ tl br.val) (loc₁ tr bl.val) z
                half2 := fun loc₂ z =>
                  cappedRowBot P.A P.B P.m₀ w θ P.hm₀ (loc₂ bl tr.val) (loc₂ br tl.val) z }
            else
              dummyCutFactor hk1 own _
          else
            dummyCutFactor hk1 own _)

/-- Column-orientation factor graph on `Fin (g * g)` (`g = k * b`). -/
def buildColGraph (P : RoundParams) (k w : ℕ) (hk : 2 ≤ k)
    (χ : Rect (k * balancedBucketSize P.q k) → Fin (w + 1))
    (ownedFn : (s : Fin k) →
      (o : { o : Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) //
        colOwnerFn (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ) o = s }) →
      (Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) → Fin w → Bool) →
        ZMod 2) :
    let g := k * balancedBucketSize P.q k
    BinaryFactorGraph (Fin (g * g)) (fun _ => Fin (g * g) → Fin w → Bool)
      k (compressedWidth P.p P.q k w) (((g * g) * g) + ((g * g) * (g * g))) := by
  intro g
  let π := chosenBalancedMap P χ
  let hπ := chosenBalancedMap_bijective P χ
  let own := colOwnerFn π hπ
  have hk1 : 1 ≤ k := le_trans (by decide) hk
  refine mkFactorGraph (compressedWidth P.p P.q k w) (((g * g) * g) + ((g * g) * (g * g))) own
    (fun s loc =>
      (∏ o : { o : Fin (g * g) // own o = s },
        ownedFn s o (loc o) * boolVecEqZ2 (loc o o.val) (fun _ => false)) *
      (∏ cp : { cp : UpperPair g × Fin g // axisBucket π hπ cp.2 = s },
        let o₁ : { o : Fin (g * g) // own o = s } :=
          ⟨(sameColEdge cp.val).1.1, by
            dsimp [own, colOwnerFn, sameColEdge, gridSite]
            rw [Equiv.symm_apply_apply]; exact cp.2⟩
        let o₂ : { o : Fin (g * g) // own o = s } :=
          ⟨(sameColEdge cp.val).1.2, by
            dsimp [own, colOwnerFn, sameColEdge, gridSite]
            rw [Equiv.symm_apply_apply]; exact cp.2⟩
        boolVecEqZ2 (loc o₁ o₂.val) (loc o₂ o₁.val)))
    (fun f =>
      match (sumFinEquiv ((g * g) * g) ((g * g) * (g * g))).symm f with
      | Sum.inl idx1 =>
          -- `((c₁, c₂), r)`
          let t3 := (tuple3Equiv g).symm idx1
          if hc : t3.1.1 < t3.1.2 then
            let s₁ := axisBucket π hπ t3.1.1
            let s₂ := axisBucket π hπ t3.1.2
            let o₁ : { o : Fin (g * g) // own o = s₁ } :=
              ⟨gridSite g t3.2 t3.1.1, by
                dsimp [own, colOwnerFn, gridSite]; rw [Equiv.symm_apply_apply]⟩
            let o₂ : { o : Fin (g * g) // own o = s₂ } :=
              ⟨gridSite g t3.2 t3.1.2, by
                dsimp [own, colOwnerFn, gridSite]; rw [Equiv.symm_apply_apply]⟩
            { end1 := s₁
              end2 := s₂
              fWidth := w
              half1 := fun loc₁ z => boolVecEqZ2 (loc₁ o₁ o₂.val) z
              half2 := fun loc₂ z => boolVecEqZ2 (loc₂ o₂ o₁.val) z }
          else
            dummyCutFactor hk1 own _
      | Sum.inr idx2 =>
          -- `((c₁, c₂), (r₁, r₂))`
          let t4 := (tuple4Equiv g).symm idx2
          if hc : t4.1.1 < t4.1.2 then
            if hr : t4.2.1 < t4.2.2 then
              let rect : Rect g := (⟨t4.2, hr⟩, ⟨t4.1, hc⟩)
              let θ := (χ rect).val
              let s₁ := axisBucket π hπ t4.1.1
              let s₂ := axisBucket π hπ t4.1.2
              let tl : { o : Fin (g * g) // own o = s₁ } :=
                ⟨(mainDiagEdge rect).1.1, by
                  dsimp [own, colOwnerFn, mainDiagEdge, gridSite]; rw [Equiv.symm_apply_apply]⟩
              let bl : { o : Fin (g * g) // own o = s₁ } :=
                ⟨(antiDiagEdge rect).1.2, by
                  dsimp [own, colOwnerFn, antiDiagEdge, gridSite]; rw [Equiv.symm_apply_apply]⟩
              let tr : { o : Fin (g * g) // own o = s₂ } :=
                ⟨(antiDiagEdge rect).1.1, by
                  dsimp [own, colOwnerFn, antiDiagEdge, gridSite]; rw [Equiv.symm_apply_apply]⟩
              let br : { o : Fin (g * g) // own o = s₂ } :=
                ⟨(mainDiagEdge rect).1.2, by
                  dsimp [own, colOwnerFn, mainDiagEdge, gridSite]; rw [Equiv.symm_apply_apply]⟩
              { end1 := s₁
                end2 := s₂
                fWidth := cappedCutWidth P.A P.B P.m₀ w (w - θ)
                half1 := fun loc₁ z =>
                  cappedColLeft P.A P.B P.m₀ w θ P.hm₀ (loc₁ tl br.val) (loc₁ bl tr.val) z
                half2 := fun loc₂ z =>
                  cappedColRight P.A P.B P.m₀ w θ P.hm₀ (loc₂ tr bl.val) (loc₂ br tl.val) z }
            else
              dummyCutFactor hk1 own _
          else
            dummyCutFactor hk1 own _)

lemma buildRowGraph_budget (P : RoundParams) {k w : ℕ} (hV : P.ValidAt k w)
    (χ : Rect (k * balancedBucketSize P.q k) → Fin (w + 1))
    (ownedFn : (s : Fin k) →
      (o : { o : Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) //
        rowOwnerFn (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ) o = s }) →
      (Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) → Fin w → Bool) →
        ZMod 2)
    (hrow : chooseRowOrientation P χ = true)
    (p : UpperPair k) :
    (∑ f, (buildRowGraph P k w hV.1 χ ownedFn).activeWidth f p.1.1 p.1.2) ≤
      compressedWidth P.p P.q k w := by
  have heq := sum_activeWidth_eq_bucketCrossingCost (w := w) hV.1
    (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ)
    (fun pr pc => cappedCutWidth P.A P.B P.m₀ w (χ (pr, pc)).val)
    (buildRowGraph P k w hV.1 χ ownedFn)
    (fun t3 => by
      dsimp [buildRowGraph, mkFactorGraph]
      simp only [Equiv.symm_apply_apply]
      by_cases hr : t3.1.1 < t3.1.2
      · rw [ite_eq_left hr, dite_eq_left hr]
        exact ⟨rfl, rfl, rfl⟩
      · rw [ite_eq_right hr, dite_eq_right hr]; rfl)
    (fun t4 => by
      dsimp [buildRowGraph, mkFactorGraph]
      simp only [Equiv.symm_apply_apply]
      by_cases hr : t4.1.1 < t4.1.2
      · rw [dite_eq_left hr, dite_eq_left hr]
        by_cases hc : t4.2.1 < t4.2.2
        · rw [dite_eq_left hc, dite_eq_left hc]
          exact ⟨rfl, rfl, rfl⟩
        · rw [dite_eq_right hc, dite_eq_right hc]; rfl
      · rw [dite_eq_right hr, dite_eq_right hr]; rfl)
    p.2
  rw [heq]
  have hcm : chosenCostMatrix P χ = rowCostMatrix P χ := by
    unfold chosenCostMatrix; rw [ite_eq_left hrow]
  have hle := chosenBalancedMap_crossing_le P hV χ p.2
  rwa [hcm] at hle

lemma buildColGraph_budget (P : RoundParams) {k w : ℕ} (hV : P.ValidAt k w)
    (χ : Rect (k * balancedBucketSize P.q k) → Fin (w + 1))
    (ownedFn : (s : Fin k) →
      (o : { o : Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) //
        colOwnerFn (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ) o = s }) →
      (Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) → Fin w → Bool) →
        ZMod 2)
    (hcol : ¬(chooseRowOrientation P χ = true))
    (p : UpperPair k) :
    (∑ f, (buildColGraph P k w hV.1 χ ownedFn).activeWidth f p.1.1 p.1.2) ≤
      compressedWidth P.p P.q k w := by
  have heq := sum_activeWidth_eq_bucketCrossingCost (w := w) hV.1
    (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ)
    (fun pc pr => cappedCutWidth P.A P.B P.m₀ w (w - (χ (pr, pc)).val))
    (buildColGraph P k w hV.1 χ ownedFn)
    (fun t3 => by
      dsimp [buildColGraph, mkFactorGraph]
      simp only [Equiv.symm_apply_apply]
      by_cases hc : t3.1.1 < t3.1.2
      · rw [ite_eq_left hc, dite_eq_left hc]
        exact ⟨rfl, rfl, rfl⟩
      · rw [ite_eq_right hc, dite_eq_right hc]; rfl)
    (fun t4 => by
      dsimp [buildColGraph, mkFactorGraph]
      simp only [Equiv.symm_apply_apply]
      by_cases hc : t4.1.1 < t4.1.2
      · rw [dite_eq_left hc, dite_eq_left hc]
        by_cases hr : t4.2.1 < t4.2.2
        · rw [dite_eq_left hr, dite_eq_left hr]
          exact ⟨rfl, rfl, rfl⟩
        · rw [dite_eq_right hr, dite_eq_right hr]; rfl
      · rw [dite_eq_right hc, dite_eq_right hc]; rfl)
    p.2
  rw [heq]
  have hcm : chosenCostMatrix P χ = colCostMatrix P χ := by
    unfold chosenCostMatrix; rw [ite_eq_right hcol]
  have hle := chosenBalancedMap_crossing_le P hV χ p.2
  rwa [hcm] at hle

/-- Local site evaluation function at new site `s : Fin k` in the compressed clique, constructed
**solely** from `χBits` and the old site functions at `{ o // roundOwner P k w χBits o = s }`. -/
def roundSiteFn (P : RoundParams) (k w : ℕ) (hV : P.ValidAt k w)
    (χBits : SliceHistory (k * balancedBucketSize P.q k) w) (s : Fin k)
    (localOwned :
      (o : { o : Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) //
        roundOwner P k w χBits o = s }) →
      (Fin ((k * balancedBucketSize P.q k) * (k * balancedBucketSize P.q k)) → Fin w → Bool) →
        ZMod 2) :
    (Fin k → Fin (compressedWidth P.p P.q k w) → Bool) → ZMod 2 :=
  if ¬(isValidSliceHistory χBits = true) ∧ s.val = 0 then
    fun _ => 0
  else
    let χ := decodeSliceOrZero χBits
    if hrow : chooseRowOrientation P χ = true then
      let hown : roundOwner P k w χBits =
          rowOwnerFn (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ) := by
        unfold roundOwner; dsimp only; rw [ite_eq_left hrow]
      let ownedAll : (s' : Fin k) →
          (o : { o // rowOwnerFn (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ) o = s' }) →
          _ → ZMod 2 := fun s' o =>
        if hs' : s' = s then
          localOwned ⟨o.val, by rw [hown, o.2, hs']⟩
        else
          fun _ => 0
      ((buildRowGraph P k w hV.1 χ ownedAll).contract
        (buildRowGraph_budget P hV χ ownedAll hrow)).site s
    else
      let hown : roundOwner P k w χBits =
          colOwnerFn (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ) := by
        unfold roundOwner; dsimp only; rw [ite_eq_right hcol]
      let ownedAll : (s' : Fin k) →
          (o : { o // colOwnerFn (chosenBalancedMap P χ) (chosenBalancedMap_bijective P χ) o = s' }) →
          _ → ZMod 2 := fun s' o =>
        if hs' : s' = s then
          localOwned ⟨o.val, by rw [hown, o.2, hs']⟩
        else
          fun _ => 0
      ((buildColGraph P k w hV.1 χ ownedAll).contract
        (buildColGraph_budget P hV χ ownedAll hcol)).site s
