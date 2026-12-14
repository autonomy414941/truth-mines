/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.ZGradedCochainShift

/-!
# Oriented Planar Link Diagrams & Writhe-Normalized `ℤ`-Graded Reidemeister I±, II, III Invariance

Compact micro-module (~235 lines) establishing strictly degree-preserving (`0`-shift) `ℤ`-graded
chain-homotopy equivalences and cohomology isomorphisms `H^i_ℤ ≃ₗ[R] H^i_ℤ` (`∀ i : ℤ`, including
`i = 0` on both positive and negative Reidemeister I!) across all four oriented Reidemeister moves
on `OrientedCheckerboardLinkDiagram.toZKhovanovComplex R h t`.
-/

namespace TruthMines.SmoothPoincare4D

noncomputable section

universe u

/-- Oriented planar checkerboard link diagram carrying crossing signs `isPositive : Fin n → Bool`
(`true` = positive crossing, `false` = negative crossing), enabling Khovanov's crossing-sign writhe
normalization `C^i(D) = C_raw^{i + n₋(D)}(D)`. -/
structure OrientedCheckerboardLinkDiagram (n m : ℕ) where
  diagram : CheckerboardLinkDiagram n m
  isPositive : Fin n → Bool

def OrientedCheckerboardLinkDiagram.posCount {n m : ℕ}
    (D : OrientedCheckerboardLinkDiagram n m) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => D.isPositive i = true)).card

def OrientedCheckerboardLinkDiagram.negCount {n m : ℕ}
    (D : OrientedCheckerboardLinkDiagram n m) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => D.isPositive i = false)).card

def OrientedCheckerboardLinkDiagram.writhe {n m : ℕ}
    (D : OrientedCheckerboardLinkDiagram n m) : ℤ :=
  (D.posCount : ℤ) - (D.negCount : ℤ)

/-- Writhe-normalized `ℤ`-graded deformed Bar-Natan / Khovanov cochain complex
`C^i(D; R, h, t) = C_raw^{i + n₋(D)}(D; R, h, t)`. -/
def OrientedCheckerboardLinkDiagram.toZKhovanovComplex
    (R : Type u) [CommRing R] (h t : R) {n m : ℕ}
    (D : OrientedCheckerboardLinkDiagram n m) : ZCochainComplex R :=
  (D.diagram.toNatCochainComplex R h t).shiftZ D.negCount

def OrientedCheckerboardLinkDiagram.orientedR1Pos {n m : ℕ}
    (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m)
    (hd₀ : IsCrossingFreeDart D.diagram d₀) :
    OrientedCheckerboardLinkDiagram (n + 1) (m + 1) where
  diagram := D.diagram.r1RightCurl d₀ hd₀
  isPositive := snocVertex D.isPositive true

def OrientedCheckerboardLinkDiagram.orientedR1Neg {n m : ℕ}
    (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m)
    (hd₀ : IsCrossingFreeDart D.diagram d₀) :
    OrientedCheckerboardLinkDiagram (n + 1) (m + 1) where
  diagram := D.diagram.r1LeftCurl d₀ hd₀
  isPositive := snocVertex D.isPositive false

def OrientedCheckerboardLinkDiagram.orientedR2Bigon {n m : ℕ}
    (D : OrientedCheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b) :
    OrientedCheckerboardLinkDiagram (n + 2) (m + 2) where
  diagram := D.diagram.r2BigonPoke a b hab ha hb
  isPositive := snocVertex (snocVertex D.isPositive true) false

def OrientedCheckerboardLinkDiagram.orientedR3BraidLeft {n m : ℕ}
    (D : OrientedCheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b)
    (hc : IsCrossingFreeDart D.diagram c) (s₁ s₂ s₃ : Bool) :
    OrientedCheckerboardLinkDiagram (n + 3) (m + 3) where
  diagram := D.diagram.r3BraidLeft a b c hab hac hbc ha hb hc
  isPositive := snocVertex (snocVertex (snocVertex D.isPositive s₁) s₂) s₃

def OrientedCheckerboardLinkDiagram.orientedR3BraidRight {n m : ℕ}
    (D : OrientedCheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b)
    (hc : IsCrossingFreeDart D.diagram c) (s₁ s₂ s₃ : Bool) :
    OrientedCheckerboardLinkDiagram (n + 3) (m + 3) where
  diagram := D.diagram.r3BraidRight a b c hab hac hbc ha hb hc
  isPositive := snocVertex (snocVertex (snocVertex D.isPositive s₁) s₂) s₃

private theorem filter_snocVertex_card_true {n : ℕ} (v : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin (n + 1) => snocVertex v true i = false)).card =
      (Finset.univ.filter (fun i : Fin n => v i = false)).card := by
  have hbij :
      Finset.univ.filter (fun i : Fin (n + 1) => snocVertex v true i = false) =
        (Finset.univ.filter (fun i : Fin n => v i = false)).map Fin.castSuccEmb := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [snocVertex_last]
    · simp [snocVertex_castSucc]
  rw [hbij, Finset.card_map]

private theorem filter_snocVertex_card_false {n : ℕ} (v : Fin n → Bool) :
    (Finset.univ.filter (fun i : Fin (n + 1) => snocVertex v false i = false)).card =
      (Finset.univ.filter (fun i : Fin n => v i = false)).card + 1 := by
  have hbij :
      Finset.univ.filter (fun i : Fin (n + 1) => snocVertex v false i = false) =
        insert (Fin.last n)
          ((Finset.univ.filter (fun i : Fin n => v i = false)).map Fin.castSuccEmb) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_map, Fin.castSuccEmb_apply]
    refine Fin.lastCases ?_ (fun i => ?_) k
    · simp [snocVertex_last]
    · simp [snocVertex_castSucc, Fin.castSucc_ne_last]
  rw [hbij, Finset.card_insert_of_notMem, Finset.card_map]
  simp [Fin.castSucc_ne_last]

@[simp]
theorem negCount_orientedR1Pos {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m)
    (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D.diagram d₀) :
    (D.orientedR1Pos d₀ hd₀).negCount = D.negCount :=
  filter_snocVertex_card_true D.isPositive

@[simp]
theorem negCount_orientedR1Neg {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m)
    (d₀ : Fin m) (hd₀ : IsCrossingFreeDart D.diagram d₀) :
    (D.orientedR1Neg d₀ hd₀).negCount = D.negCount + 1 :=
  filter_snocVertex_card_false D.isPositive

@[simp]
theorem negCount_orientedR2Bigon {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m)
    (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b) :
    (D.orientedR2Bigon a b hab ha hb).negCount = D.negCount + 1 := by
  dsimp [OrientedCheckerboardLinkDiagram.orientedR2Bigon, OrientedCheckerboardLinkDiagram.negCount]
  rw [filter_snocVertex_card_false, filter_snocVertex_card_true]

private def shiftZCongrEquiv {R : Type u} [CommRing R]
    (C : NatCochainComplex R) {n₁ n₂ : ℕ} (hn : n₁ = n₂) :
    ZChainHomotopyEquiv (C.shiftZ n₁) (C.shiftZ n₂) :=
  hn ▸ (NatChainHomotopyEquiv.refl C).toZShift n₁

def orientedR1Pos_zChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m)
    (hd₀ : IsCrossingFreeDart D.diagram d₀) :
    ZChainHomotopyEquiv
      ((D.orientedR1Pos d₀ hd₀).toZKhovanovComplex R h t)
      (D.toZKhovanovComplex R h t) :=
  (shiftZCongrEquiv ((D.diagram.r1RightCurl d₀ hd₀).toNatCochainComplex R h t)
    (negCount_orientedR1Pos D d₀ hd₀)).trans
    ((diagram_reidemeister1_right_natChainHomotopyEquiv R h t D.diagram d₀ hd₀).toZShift
      D.negCount)

def orientedR1Neg_zChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m)
    (hd₀ : IsCrossingFreeDart D.diagram d₀) :
    ZChainHomotopyEquiv
      ((D.orientedR1Neg d₀ hd₀).toZKhovanovComplex R h t)
      (D.toZKhovanovComplex R h t) :=
  ((shiftZCongrEquiv ((D.diagram.r1LeftCurl d₀ hd₀).toNatCochainComplex R h t)
    (negCount_orientedR1Neg D d₀ hd₀)).trans
    ((diagram_reidemeister1_left_shifted_natChainHomotopyEquiv R h t D.diagram d₀ hd₀).toZShift
      (D.negCount + 1))).trans
    (shiftSucc_shiftZ_succ_equiv (D.diagram.toNatCochainComplex R h t) D.negCount)

def orientedR2Bigon_zChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b) :
    ZChainHomotopyEquiv
      ((D.orientedR2Bigon a b hab ha hb).toZKhovanovComplex R h t)
      (D.toZKhovanovComplex R h t) :=
  ((shiftZCongrEquiv ((D.diagram.r2BigonPoke a b hab ha hb).toNatCochainComplex R h t)
    (negCount_orientedR2Bigon D a b hab ha hb)).trans
    ((diagram_reidemeister2_bigon_shifted_natChainHomotopyEquiv R h t D.diagram a b hab ha hb).toZShift
      (D.negCount + 1))).trans
    (shiftSucc_shiftZ_succ_equiv (D.diagram.toNatCochainComplex R h t) D.negCount)

private theorem isPositive_orientedR3BraidLeft {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m)
    (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b)
    (hc : IsCrossingFreeDart D.diagram c) (s₁ s₂ s₃ : Bool) :
    (D.orientedR3BraidLeft a b c hab hac hbc ha hb hc s₁ s₂ s₃).isPositive =
      snocVertex (snocVertex (snocVertex D.isPositive s₁) s₂) s₃ := rfl

private theorem isPositive_orientedR3BraidRight {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m)
    (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b)
    (hc : IsCrossingFreeDart D.diagram c) (s₁ s₂ s₃ : Bool) :
    (D.orientedR3BraidRight a b c hab hac hbc ha hb hc s₁ s₂ s₃).isPositive =
      snocVertex (snocVertex (snocVertex D.isPositive s₁) s₂) s₃ := rfl

theorem negCount_orientedR3Braid_eq {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m)
    (a b c : Fin m) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b)
    (hc : IsCrossingFreeDart D.diagram c) (s₁ s₂ s₃ : Bool) :
    (D.orientedR3BraidLeft a b c hab hac hbc ha hb hc s₁ s₂ s₃).negCount =
      (D.orientedR3BraidRight a b c hab hac hbc ha hb hc s₁ s₂ s₃).negCount := by
  simp only [OrientedCheckerboardLinkDiagram.negCount, isPositive_orientedR3BraidLeft,
    isPositive_orientedR3BraidRight]
  rfl

def orientedR3Braid_zChainHomotopyEquiv (R : Type u) [CommRing R] (h t : R)
    {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (a b c : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b)
    (hc : IsCrossingFreeDart D.diagram c) (s₁ s₂ s₃ : Bool) :
    ZChainHomotopyEquiv
      ((D.orientedR3BraidLeft a b c hab hac hbc ha hb hc s₁ s₂ s₃).toZKhovanovComplex R h t)
      ((D.orientedR3BraidRight a b c hab hac hbc ha hb hc s₁ s₂ s₃).toZKhovanovComplex R h t) :=
  ((diagram_reidemeister3_braid_natChainHomotopyEquiv R h t D.diagram a b c hab hac hbc ha hb hc).toZShift
    (D.orientedR3BraidLeft a b c hab hac hbc ha hb hc s₁ s₂ s₃).negCount).trans
    (shiftZCongrEquiv
      ((D.diagram.r3BraidRight a b c hab hac hbc ha hb hc).toNatCochainComplex R h t)
      (negCount_orientedR3Braid_eq D a b c hab hac hbc ha hb hc s₁ s₂ s₃))

/-- **Master Writhe-Normalized `ℤ`-Graded Reidemeister I±, II, and III Invariance Theorem**:
with crossing-sign normalization `C^i(D) = C_raw^{i + n₋(D)}(D)`, **all four** oriented Reidemeister
moves induce `R`-linear cohomology isomorphisms `H^i_ℤ ≃ₗ[R] H^i_ℤ` across **every integer degree
`i ∈ ℤ`** (including `i = 0` on both positive and negative Reidemeister I!) over every commutative
ring `R` and arbitrary deformed Frobenius parameters `h, t : R`. -/
theorem orientedDiagram_reidemeister123_zGraded_invariance
    (R : Type u) [CommRing R] (h t : R) :
    (∀ {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m)
        (hd₀ : IsCrossingFreeDart D.diagram d₀) (i : ℤ),
      Nonempty (((D.orientedR1Pos d₀ hd₀).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        (D.toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (d₀ : Fin m)
        (hd₀ : IsCrossingFreeDart D.diagram d₀) (i : ℤ),
      Nonempty (((D.orientedR1Neg d₀ hd₀).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        (D.toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (a b : Fin m) (hab : a ≠ b)
        (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b) (i : ℤ),
      Nonempty (((D.orientedR2Bigon a b hab ha hb).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
        (D.toZKhovanovComplex R h t).ZH i)) ∧
    (∀ {n m : ℕ} (D : OrientedCheckerboardLinkDiagram n m) (a b c : Fin m)
        (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        (ha : IsCrossingFreeDart D.diagram a) (hb : IsCrossingFreeDart D.diagram b)
        (hc : IsCrossingFreeDart D.diagram c) (s₁ s₂ s₃ : Bool) (i : ℤ),
      Nonempty
        (((D.orientedR3BraidLeft a b c hab hac hbc ha hb hc s₁ s₂ s₃).toZKhovanovComplex R h t).ZH i ≃ₗ[R]
         ((D.orientedR3BraidRight a b c hab hac hbc ha hb hc s₁ s₂ s₃).toZKhovanovComplex R h t).ZH i)) :=
  ⟨fun D d₀ hd₀ i => ⟨(orientedR1Pos_zChainHomotopyEquiv R h t D d₀ hd₀).ZHLinearEquiv i⟩,
   fun D d₀ hd₀ i => ⟨(orientedR1Neg_zChainHomotopyEquiv R h t D d₀ hd₀).ZHLinearEquiv i⟩,
   fun D a b hab ha hb i =>
     ⟨(orientedR2Bigon_zChainHomotopyEquiv R h t D a b hab ha hb).ZHLinearEquiv i⟩,
   fun D a b c hab hac hbc ha hb hc s₁ s₂ s₃ i =>
     ⟨(orientedR3Braid_zChainHomotopyEquiv R h t D a b c hab hac hbc ha hb hc s₁ s₂ s₃).ZHLinearEquiv i⟩⟩

/-- Positive (`writhe = +2, n₋ = 0`) and negative (`writhe = -2, n₋ = 2`) oriented Hopf links. -/
def posOrientedHopfDiagram : OrientedCheckerboardLinkDiagram 2 4 :=
  ⟨hopfLinkDiagram, fun _ => true⟩

def negOrientedHopfDiagram : OrientedCheckerboardLinkDiagram 2 4 :=
  ⟨hopfLinkDiagram, fun _ => false⟩

/-- **Positive vs. Negative Oriented Hopf Link `ℤ`-Grading Separation**:
`posOrientedHopfDiagram` (`writhe = +2, n₋ = 0`) has `ZH 0 ≃ₗ[R] (Fin 2 → R)` and `ZH (-2) = 0`,
whereas `negOrientedHopfDiagram` (`writhe = -2, n₋ = 2`) shifts its bottom `2`-dimensional
cohomology down to `ZH (-2) ≃ₗ[R] (Fin 2 → R)`. -/
theorem orientedHopf_pos_vs_neg_zGraded_cohomology
    (R : Type u) [CommRing R] (h t : R) :
    posOrientedHopfDiagram.writhe = 2 ∧
    negOrientedHopfDiagram.writhe = -2 ∧
    Nonempty ((posOrientedHopfDiagram.toZKhovanovComplex R h t).ZH 0 ≃ₗ[R] (Fin 2 → R)) ∧
    (∀ z : (posOrientedHopfDiagram.toZKhovanovComplex R h t).ZH (-2), z = 0) ∧
    Nonempty ((negOrientedHopfDiagram.toZKhovanovComplex R h t).ZH (-2) ≃ₗ[R] (Fin 2 → R)) := by
  have hpos_neg : posOrientedHopfDiagram.negCount = 0 := by
    decide
  have hneg_neg : negOrientedHopfDiagram.negCount = 2 := by
    decide
  refine ⟨by decide, by decide, ?_, ?_, ?_⟩
  · exact ⟨((shiftZCongrEquiv _ hpos_neg).ZHLinearEquiv 0).trans
      ((shiftZ_ZH_bottom_equiv_HZero (hopfLinkDiagram.toNatCochainComplex R h t) 0).trans
        (hopfHZeroEquiv R h t))⟩
  · intro z
    exact shiftZ_ZH_eq_zero_of_lt _ _ (by rw [hpos_neg]; omega) z
  · exact ⟨((shiftZCongrEquiv _ hneg_neg).ZHLinearEquiv (-2)).trans
      ((shiftZ_ZH_bottom_equiv_HZero (hopfLinkDiagram.toNatCochainComplex R h t) 2).trans
        (hopfHZeroEquiv R h t))⟩

end

end TruthMines.SmoothPoincare4D
