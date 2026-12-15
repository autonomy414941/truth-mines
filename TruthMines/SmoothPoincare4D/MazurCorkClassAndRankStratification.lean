/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.MazurSeifertVertexUniversalSplitR2

/-!
# Pillar XXVI-B — Rational Khovanov Cork Class, Mod-`2` Torsion Class & Rank Stratification on `ZH 0(mazurLinkDiagram)`

Extends the universal split `R²` Seifert subspace of `MazurSeifertVertexUniversalSplitR2` (`Pillar XXVI-A`)
to the full `7`-vertex `3`-circle weight-`2` sector (`[1, 3]` plus `[5, 6], [4, 6], [4, 5], [0, 6], [0, 5], [0, 4]`)
of writhe-normalized degree-`0` cohomology `ZH 0` (`= H²_raw`) on the `7`-crossing `14`-dart
**Mazur cork link diagram** `mazurLinkDiagram` (`L7a3`, `geometricMazurWindingThree12Diagram f`):

1. **Third Rational Khovanov `(0, 0)` Cork Class (`mazurCorkCochain`, `mazurZHZeroCorkClass`)**:
   - At undeformed Khovanov `(h, t) = (0, 0)`, `d²_(0,0) (mazurCorkCochain R) = 0` over **every**
     commutative ring `R`, pairing to `I₃` with `(ω₀, ω₁)` against `(π₀, π₁, mazurCorkFunc)` to construct
     a division-free split `R³` retraction `(geometricMazurWindingThree12Diagram f).writheZeroCohomology R 0 0 ↠ R³`
     (`3 ≤ finrank_k ZH 0(0, 0)` over every field `k`).
   - Under any `(h, t)`-deformation, `(d²_(h,t) (mazurCorkCochain R)) [4, 5, 6]` evaluates to `-2 * t` on
     `1₀ X₃ 1₆ 1₁₁` and `-h` on `X₀ X₃ 1₆ 1₁₁`, killing `mazurCorkCochain` whenever `h ≠ 0 ∨ 2 * t ≠ 0`.
2. **Fourth Mod-`2` Torsion Class (`mazurMod2TorsionCochain`, `mazurZHZeroCharTwoMod2Class`)**:
   - Over **every** commutative ring `R`, `d²_(0,0) (mazurMod2TorsionCochain R) = (2 : R) • b` with
     `(d²_(0,0) (mazurMod2TorsionCochain R)) [4, 5, 6] (X₀ X₃ 1₆ 1₁₁) = 2`: non-cocycle (`2`-torsion witness)
     whenever `(2 : R) ≠ 0` (`ℤ`, `ℚ`), and genuine `2`-cocycle whenever `(2 : R) = 0`, where `mazurMod2Func`
     yields a split `R⁴` retraction `(geometricMazurWindingThree12Diagram f).writheZeroCohomology R 0 0 ↠ R⁴`
     (`4 ≤ finrank_k ZH 0(0, 0)` over every characteristic-`2` field `k`, in particular `ZMod 2`).
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

open scoped BigOperators

universe u

/-! ## Section 1: Reusable `3`-Circle Dart-Basis Saddle Evaluators -/

theorem cycleMin_eq_of_iter {m : ℕ} (π : Equiv.Perm (Fin m)) (a c : Fin m)
    (hm : ∀ k ∈ List.range (m + 1), c ≤ iterApply π k c)
    (hany : (List.range m).any (fun k => iterApply π k c == a) = true) :
    cycleMin π a = c :=
  congrArg Subtype.val (cycleRepOf_eq_rep_of_any_iter π a ⟨c, cycleMin_self_of_iter π c hm⟩ hany)

theorem cycleRepOf_eq_of_cycleMin {m : ℕ} (π : Equiv.Perm (Fin m)) {a b c : Fin m}
    (ha : cycleMin π a = c) (hb : cycleMin π b = c) : cycleRepOf π a = cycleRepOf π b :=
  Subtype.ext (ha.trans hb.symm)

theorem cycleRepOf_ne_of_cycleMin {m : ℕ} (π : Equiv.Perm (Fin m)) {a b c₁ c₂ : Fin m}
    (ha : cycleMin π a = c₁) (hb : cycleMin π b = c₂) (hne : c₁ ≠ c₂) :
    cycleRepOf π a ≠ cycleRepOf π b :=
  fun h => hne (ha.symm.trans ((congrArg Subtype.val h).trans hb))

theorem cycleFwd_cycleRepOf_of_min {m : ℕ} (π π' : Equiv.Perm (Fin m)) (d : Fin m)
    (hd : cycleMin π d = d) :
    cycleFwd π π' (cycleRepOf π d) = cycleRepOf π' d := by
  apply Subtype.ext; dsimp [cycleFwd, cycleRepOf]; rw [hd]

theorem koszulEdgeSign_eq_one_of_even {n : ℕ} (R : Type*) [CommRing R]
    (v : CubeVertex n) (i : Fin n) (h : (koszulPrefixSet v i).card % 2 = 0) :
    koszulEdgeSign R v i = 1 := by
  unfold koszulEdgeSign
  rw [← Nat.div_add_mod (koszulPrefixSet v i).card 2, h, add_zero, pow_mul]
  simp

theorem koszulEdgeSign_eq_neg_one_of_odd {n : ℕ} (R : Type*) [CommRing R]
    (v : CubeVertex n) (i : Fin n) (h : (koszulPrefixSet v i).card % 2 = 1) :
    koszulEdgeSign R v i = -1 := by
  unfold koszulEdgeSign
  rw [← Nat.div_add_mod (koszulPrefixSet v i).card 2, h, pow_add, pow_mul]
  simp

/-- `3`-circle basis vector on `CycleRep π` indexed by dart representatives `(d₀, d₁, d₂)`. -/
def dartBasis3 (R : Type u) [CommRing R] {m : ℕ} (π : Equiv.Perm (Fin m))
    (d₀ d₁ d₂ : Fin m) (b₀ b₁ b₂ : Bool) : MultiCircleState R (CycleRep π) :=
  fun σ =>
    if (σ (cycleRepOf π d₀) == b₀) && (σ (cycleRepOf π d₁) == b₁) && (σ (cycleRepOf π d₂) == b₂) then
      1
    else 0

theorem dartBasis3_swap02 (R : Type u) [CommRing R] {m : ℕ} (π : Equiv.Perm (Fin m))
    (d₀ d₁ d₂ : Fin m) (b₀ b₁ b₂ : Bool) :
    dartBasis3 R π d₀ d₁ d₂ b₀ b₁ b₂ = dartBasis3 R π d₂ d₁ d₀ b₂ b₁ b₀ := by
  funext σ; dsimp [dartBasis3]
  cases σ (cycleRepOf π d₀) == b₀ <;>
    cases σ (cycleRepOf π d₁) == b₁ <;>
    cases σ (cycleRepOf π d₂) == b₂ <;> rfl

/-- Undeformed `(0, 0)` merge of two `X`-labeled circles annihilates `dartBasis3 R π d₀ d₁ d₂ true true b₂`. -/
theorem eval_merge_XX_dartBasis3_zero (R : Type u) [CommRing R] {m : ℕ}
    (π π' : Equiv.Perm (Fin m)) (da db : Fin m) (hdab : da ≠ db)
    (hs : π' = π * Equiv.swap da db)
    (d₀ d₁ d₂ : Fin m) (b₂ : Bool)
    (hne01 : cycleRepOf π d₀ ≠ cycleRepOf π d₁)
    (hne20 : cycleRepOf π d₂ ≠ cycleRepOf π d₀)
    (hne21 : cycleRepOf π d₂ ≠ cycleRepOf π d₁)
    (hm : (cycleRepOf π d₀ = cycleRepOf π da ∧ cycleRepOf π d₁ = cycleRepOf π db) ∨
          (cycleRepOf π d₀ = cycleRepOf π db ∧ cycleRepOf π d₁ = cycleRepOf π da)) :
    (permSwapValidSaddle π π' da db hdab hs).toPlanarSaddleEdge.eval (0 : R) (0 : R)
      (dartBasis3 R π d₀ d₁ d₂ true true b₂) = 0 := by
  have hne_ab : cycleRepOf π da ≠ cycleRepOf π db := by
    rcases hm with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [← h0, ← h1]; exact hne01
    · rw [← h1, ← h0]; exact hne01.symm
  rw [(permSwapEdge_sameSaddle_merge π π' da db hdab hs hne_ab
        (cycleRepOf π d₀) (cycleRepOf π d₁) (cycleRepOf π' da) hm rfl).eval_eq (0 : R) (0 : R)]
  funext τ
  dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, boolSum, dartBasis3, Pi.zero_apply]
  have hl0 : ∀ x y : Bool,
      liftMergeState (cycleFwd π π') (cycleRepOf π d₀) (cycleRepOf π d₁) τ x y (cycleRepOf π d₀) = x :=
    fun _ _ => by simp [liftMergeState]
  have hl1 : ∀ x y : Bool,
      liftMergeState (cycleFwd π π') (cycleRepOf π d₀) (cycleRepOf π d₁) τ x y (cycleRepOf π d₁) = y :=
    fun _ _ => by simp [liftMergeState, hne01.symm]
  have hl2 : ∀ x y : Bool,
      liftMergeState (cycleFwd π π') (cycleRepOf π d₀) (cycleRepOf π d₁) τ x y (cycleRepOf π d₂) =
        τ (cycleFwd π π' (cycleRepOf π d₂)) :=
    fun _ _ => by simp [liftMergeState, hne20, hne21]
  simp only [hl0, hl1, hl2]
  cases τ (cycleFwd π π' (cycleRepOf π d₂)) <;>
    cases b₂ <;>
    cases τ (cycleRepOf π' da) <;>
    simp [frobeniusMulCoeff]

/-- Undeformed `(0, 0)` merge of symmetric `(1 ⊗ X + X ⊗ 1)` yields `(2 : R)` times `X_{merged} ⊗ e_{b₂}`. -/
def sym1XMergeOut (R : Type u) [CommRing R] {m : ℕ}
    (π π' : Equiv.Perm (Fin m)) (da d₂ : Fin m) (b₂ : Bool) :
    MultiCircleState R (CycleRep π') :=
  fun τ => if Bool.and (τ (cycleRepOf π' da) == true) (τ (cycleFwd π π' (cycleRepOf π d₂)) == b₂) then 1 else 0

theorem eval_merge_sym1X_dartBasis3_eq_two_smul (R : Type u) [CommRing R] {m : ℕ}
    (π π' : Equiv.Perm (Fin m)) (da db : Fin m) (hdab : da ≠ db)
    (hs : π' = π * Equiv.swap da db)
    (d₀ d₁ d₂ : Fin m) (b₂ : Bool)
    (hne01 : cycleRepOf π d₀ ≠ cycleRepOf π d₁)
    (hne20 : cycleRepOf π d₂ ≠ cycleRepOf π d₀)
    (hne21 : cycleRepOf π d₂ ≠ cycleRepOf π d₁)
    (hm : (cycleRepOf π d₀ = cycleRepOf π da ∧ cycleRepOf π d₁ = cycleRepOf π db) ∨
          (cycleRepOf π d₀ = cycleRepOf π db ∧ cycleRepOf π d₁ = cycleRepOf π da)) :
    (permSwapValidSaddle π π' da db hdab hs).toPlanarSaddleEdge.eval (0 : R) (0 : R)
      (dartBasis3 R π d₀ d₁ d₂ false true b₂ + dartBasis3 R π d₀ d₁ d₂ true false b₂) =
      (2 : R) • sym1XMergeOut R π π' da d₂ b₂ := by
  have hne_ab : cycleRepOf π da ≠ cycleRepOf π db := by
    rcases hm with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [← h0, ← h1]; exact hne01
    · rw [← h1, ← h0]; exact hne01.symm
  rw [(permSwapEdge_sameSaddle_merge π π' da db hdab hs hne_ab
        (cycleRepOf π d₀) (cycleRepOf π d₁) (cycleRepOf π' da) hm rfl).eval_eq (0 : R) (0 : R)]
  funext τ
  dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, boolSum, dartBasis3,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, sym1XMergeOut]
  have hl0 : ∀ x y : Bool,
      liftMergeState (cycleFwd π π') (cycleRepOf π d₀) (cycleRepOf π d₁) τ x y (cycleRepOf π d₀) = x :=
    fun _ _ => by simp [liftMergeState]
  have hl1 : ∀ x y : Bool,
      liftMergeState (cycleFwd π π') (cycleRepOf π d₀) (cycleRepOf π d₁) τ x y (cycleRepOf π d₁) = y :=
    fun _ _ => by simp [liftMergeState, hne01.symm]
  have hl2 : ∀ x y : Bool,
      liftMergeState (cycleFwd π π') (cycleRepOf π d₀) (cycleRepOf π d₁) τ x y (cycleRepOf π d₂) =
        τ (cycleFwd π π' (cycleRepOf π d₂)) :=
    fun _ _ => by simp [liftMergeState, hne20, hne21]
  simp only [hl0, hl1, hl2]
  cases τ (cycleFwd π π' (cycleRepOf π d₂)) <;>
    cases b₂ <;>
    cases τ (cycleRepOf π' da) <;>
    (simp [frobeniusMulCoeff]; try ring)

/-- Exact deformed `(h, t)` evaluation of a `1 → 2` split on `dartBasis3 R π d₀ d₁ d₂ b₀ b₁ b₂` when `d₀` splits. -/
theorem eval_split_dartBasis3 (R : Type u) [CommRing R] (h t : R) {m : ℕ}
    (π π' : Equiv.Perm (Fin m)) (da db : Fin m) (hdab : da ≠ db)
    (hs : π' = π * Equiv.swap da db)
    (hsame : cycleRepOf π da = cycleRepOf π db)
    (d₀ d₁ d₂ : Fin m) (b₀ b₁ b₂ : Bool)
    (h0 : cycleRepOf π d₀ = cycleRepOf π da)
    (hmin1 : cycleMin π d₁ = d₁) (hmin2 : cycleMin π d₂ = d₂)
    (hne10 : cycleRepOf π d₁ ≠ cycleRepOf π da)
    (hne20 : cycleRepOf π d₂ ≠ cycleRepOf π da)
    (τ : CycleRep π' → Bool) :
    (permSwapValidSaddle π π' da db hdab hs).toPlanarSaddleEdge.eval h t
      (dartBasis3 R π d₀ d₁ d₂ b₀ b₁ b₂) τ =
      if (τ (cycleRepOf π' d₁) == b₁) && (τ (cycleRepOf π' d₂) == b₂) then
        frobeniusComulCoeff h t b₀ (τ (cycleRepOf π' da)) (τ (cycleRepOf π' db))
      else 0 := by
  rw [(permSwapEdge_sameSaddle_split π π' da db hdab hs hsame
        (cycleRepOf π da) (cycleRepOf π' da) (cycleRepOf π' db) rfl (Or.inl ⟨rfl, rfl⟩)).eval_eq h t]
  dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply, boolSum, dartBasis3]
  have hl0 : ∀ b : Bool,
      liftSplitState (cycleFwd π π') (cycleRepOf π da) τ b (cycleRepOf π d₀) = b := by
    intro b; rw [h0]; simp [liftSplitState]
  have hl1 : ∀ b : Bool,
      liftSplitState (cycleFwd π π') (cycleRepOf π da) τ b (cycleRepOf π d₁) =
        τ (cycleRepOf π' d₁) := by
    intro b; unfold liftSplitState
    rw [ite_eq_right hne10, cycleFwd_cycleRepOf_of_min π π' d₁ hmin1]
  have hl2 : ∀ b : Bool,
      liftSplitState (cycleFwd π π') (cycleRepOf π da) τ b (cycleRepOf π d₂) =
        τ (cycleRepOf π' d₂) := by
    intro b; unfold liftSplitState
    rw [ite_eq_right hne20, cycleFwd_cycleRepOf_of_min π π' d₂ hmin2]
  simp only [hl0, hl1, hl2]
  cases b₀ <;>
    cases (τ (cycleRepOf π' d₁) == b₁) <;>
    cases (τ (cycleRepOf π' d₂) == b₂) <;>
    simp

/-! ## Section 2: Six Non-Seifert `3`-Circle Weight-`2` Vertices & Four Split Weight-`3` Vertices -/

def mazurV56 : CubeVertex 7 := ![false, false, false, false, false, true, true]
def mazurV46 : CubeVertex 7 := ![false, false, false, false, true, false, true]
def mazurV45 : CubeVertex 7 := ![false, false, false, false, true, true, false]
def mazurV06 : CubeVertex 7 := ![true, false, false, false, false, false, true]
def mazurV05 : CubeVertex 7 := ![true, false, false, false, false, true, false]
def mazurV04 : CubeVertex 7 := ![true, false, false, false, true, false, false]

theorem cubeWeight_eq_sum7 (v : CubeVertex 7) :
    cubeWeight v =
      (if v 0 = true then 1 else 0) + (if v 1 = true then 1 else 0) +
      (if v 2 = true then 1 else 0) + (if v 3 = true then 1 else 0) +
      (if v 4 = true then 1 else 0) + (if v 5 = true then 1 else 0) +
      (if v 6 = true then 1 else 0) := by
  unfold cubeWeight
  rw [Finset.card_filter, Fin.sum_univ_seven]

abbrev mazurSubV56 : { v : CubeVertex 7 // cubeWeight v = 2 } := ⟨mazurV56, by rw [cubeWeight_eq_sum7]; rfl⟩

def mazurV056 : CubeVertex 7 := ![true, false, false, false, false, true, true]
def mazurV046 : CubeVertex 7 := ![true, false, false, false, true, false, true]
def mazurV045 : CubeVertex 7 := ![true, false, false, false, true, true, false]
def mazurV456 : CubeVertex 7 := ![false, false, false, false, true, true, true]

abbrev mazurSubV456 : { v : CubeVertex 7 // cubeWeight v = 3 } := ⟨mazurV456, by rw [cubeWeight_eq_sum7]; rfl⟩

/-- `4`-circle state assignment `(b₀, b₃, b₆, b₁₁)` on `mazurV456` (`cycleMins = [0, 3, 6, 11]`). -/
def mazurV456State (b₀ b₃ b₆ b₁₁ : Bool) :
    CycleRep (smoothedPerm mazurLinkDiagram mazurV456) → Bool :=
  fun c => if c.1 = 0 then b₀ else if c.1 = 3 then b₃ else if c.1 = 6 then b₆ else b₁₁

private theorem mazur_w3_no123_classification (v : CubeVertex 7)
    (hw : cubeWeight v = 3) (h1 : v 1 = false) (h2 : v 2 = false) (h3 : v 3 = false) :
    v = mazurV056 ∨ v = mazurV046 ∨ v = mazurV045 ∨ v = mazurV456 := by
  rw [cubeWeight_eq_sum7, h1, h2, h3] at hw
  have hv_eq : v = ![v 0, false, false, false, v 4, v 5, v 6] := by
    funext i; fin_cases i
    · rfl
    · exact h1
    · exact h2
    · exact h3
    · rfl
    · rfl
    · rfl
  rw [hv_eq]
  cases h0 : v 0 <;> cases h4 : v 4 <;> cases h5 : v 5 <;> cases h6 : v 6 <;>
    simp [h0, h4, h5, h6] at hw
  · exact Or.inr (Or.inr (Or.inr rfl))
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

private theorem vNe {v₁ v₂ : CubeVertex 7} (i : Fin 7) (h : v₁ i ≠ v₂ i := by decide) :
    v₁ ≠ v₂ :=
  fun heq => h (congrFun heq i)

/-- Fast `List.finRange`-based decidable equality on `CubeVertex n` (depth `O(n)`, avoiding `Finset.pi`). -/
def fastVertexDecEq {n : ℕ} (u v : CubeVertex n) : Decidable (u = v) :=
  if h : (List.finRange n).all (fun i => u i == v i) = true then
    isTrue (funext fun i => eq_of_beq (List.all_eq_true.mp h i (List.mem_finRange i)))
  else
    isFalse (fun heq => h (by subst heq; simp))

/-- Direct `6`-vertex `2`-cochain constructor on `{[5,6], [4,6], [4,5], [0,6], [0,5], [0,4]}`. -/
def mazurSixVertexCochain (R : Type u) [CommRing R]
    (g56 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV56)))
    (g46 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV46)))
    (g45 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV45)))
    (g06 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV06)))
    (g05 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV05)))
    (g04 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV04))) :
    DiagramDegObj R mazurLinkDiagram 2 :=
  fun w =>
    @dite _ (w.1 = mazurV56) (fastVertexDecEq w.1 mazurV56)
      (fun h56 => castPermState (congrArg (smoothedPerm mazurLinkDiagram) h56.symm) g56) fun _ =>
    @dite _ (w.1 = mazurV46) (fastVertexDecEq w.1 mazurV46)
      (fun h46 => castPermState (congrArg (smoothedPerm mazurLinkDiagram) h46.symm) g46) fun _ =>
    @dite _ (w.1 = mazurV45) (fastVertexDecEq w.1 mazurV45)
      (fun h45 => castPermState (congrArg (smoothedPerm mazurLinkDiagram) h45.symm) g45) fun _ =>
    @dite _ (w.1 = mazurV06) (fastVertexDecEq w.1 mazurV06)
      (fun h06 => castPermState (congrArg (smoothedPerm mazurLinkDiagram) h06.symm) g06) fun _ =>
    @dite _ (w.1 = mazurV05) (fastVertexDecEq w.1 mazurV05)
      (fun h05 => castPermState (congrArg (smoothedPerm mazurLinkDiagram) h05.symm) g05) fun _ =>
    @dite _ (w.1 = mazurV04) (fastVertexDecEq w.1 mazurV04)
      (fun h04 => castPermState (congrArg (smoothedPerm mazurLinkDiagram) h04.symm) g04) fun _ => 0

/-- Third rational Khovanov `(0, 0)` cork `2`-cochain `z_cork` on `mazurLinkDiagram`. -/
noncomputable def mazurCorkCochain (R : Type u) [CommRing R] :
    DiagramDegObj R mazurLinkDiagram 2 :=
  let D := mazurLinkDiagram
  mazurSixVertexCochain R
    (- dartBasis3 R (smoothedPerm D mazurV56) 0 3 11 true true false)
    (- dartBasis3 R (smoothedPerm D mazurV46) 0 3 6 true true false)
    (- dartBasis3 R (smoothedPerm D mazurV45) 0 3 6 true true false)
    (dartBasis3 R (smoothedPerm D mazurV06) 1 3 0 true true false)
    (dartBasis3 R (smoothedPerm D mazurV05) 1 3 0 true true false)
    (dartBasis3 R (smoothedPerm D mazurV04) 1 3 0 true true false)

/-- Fourth mod-`2` torsion `2`-cochain `z_mod2` on `mazurLinkDiagram`. -/
noncomputable def mazurMod2TorsionCochain (R : Type u) [CommRing R] :
    DiagramDegObj R mazurLinkDiagram 2 :=
  let D := mazurLinkDiagram
  mazurSixVertexCochain R
    (dartBasis3 R (smoothedPerm D mazurV56) 0 3 11 false true false +
     dartBasis3 R (smoothedPerm D mazurV56) 0 3 11 true false false)
    (dartBasis3 R (smoothedPerm D mazurV46) 0 3 6 false true false +
     dartBasis3 R (smoothedPerm D mazurV46) 0 3 6 true false false)
    (dartBasis3 R (smoothedPerm D mazurV45) 0 3 6 false true false +
     dartBasis3 R (smoothedPerm D mazurV45) 0 3 6 true false false)
    (dartBasis3 R (smoothedPerm D mazurV06) 1 3 0 false true false +
     dartBasis3 R (smoothedPerm D mazurV06) 1 3 0 true false false)
    (dartBasis3 R (smoothedPerm D mazurV05) 1 3 0 false true false +
     dartBasis3 R (smoothedPerm D mazurV05) 1 3 0 true false false)
    (dartBasis3 R (smoothedPerm D mazurV04) 1 3 0 false true false +
     dartBasis3 R (smoothedPerm D mazurV04) 1 3 0 true false false)

/-! ## Section 3: Functional Vanishing on `im(d¹)` at `[5, 6]` -/

theorem cycleRepOf_val_eq_of_iter {m : ℕ} (π : Equiv.Perm (Fin m)) (a c : Fin m)
    (hm : ∀ k ∈ List.range (m + 1), c ≤ iterApply π k c)
    (hany : (List.range m).any (fun k => iterApply π k c == a) = true) :
    (cycleRepOf π a).1 = c :=
  cycleMin_eq_of_iter π a c hm hany

/-- `3`-circle state assignment `(b₀, b₃, b₁₁)` on `mazurV56` (`cycleMins = [0, 3, 11]`). -/
def mazurV56State (b₀ b₃ b₁₁ : Bool) :
    CycleRep (smoothedPerm mazurLinkDiagram mazurV56) → Bool :=
  fun c => if c.1 = 0 then b₀ else if c.1 = 3 then b₃ else b₁₁

/-- `(0, 11)`-antisymmetric cork functional `p_cork(x) = x([5, 6])(0, 1, 1) - x([5, 6])(1, 1, 0)`. -/
noncomputable def mazurCorkFunc (R : Type u) [CommRing R] :
    DiagramDegObj R mazurLinkDiagram 2 →ₗ[R] R where
  toFun x :=
    x mazurSubV56 (mazurV56State false true true) -
      x mazurSubV56 (mazurV56State true true false)
  map_add' _ _ := by dsimp; ring
  map_smul' _ _ := by dsimp; ring

/-- Undeformed `(0, 0)` mod-`2` functional `p_mod2(x) = x([5, 6])(0, 1, 0)`. -/
noncomputable def mazurMod2Func (R : Type u) [CommRing R] :
    DiagramDegObj R mazurLinkDiagram 2 →ₗ[R] R where
  toFun x := x mazurSubV56 (mazurV56State false true false)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private def mazurW1V5 : CubeVertex 7 := ![false, false, false, false, false, true, false]
private def mazurW1V6 : CubeVertex 7 := ![false, false, false, false, false, false, true]

private theorem mazurW1_56_rep03_aux (v : CubeVertex 7)
    (hv : v = mazurW1V5 ∨ v = mazurW1V6) (x : Fin 14)
    (hle : ∀ k ∈ List.range 15, x ≤ iterApply (smoothedPerm mazurLinkDiagram v) k x) :
    x = 0 ∨ x = 3 := by
  rcases hv with rfl | rfl <;> (revert hle; fin_cases x <;> decide)

private theorem mazurV56_d1_eval (R : Type u) [CommRing R] (h t : R)
    (y : DiagramDegObj R mazurLinkDiagram 1) (b₀ b₁₁ : Bool) :
    (((mazurLinkDiagram.toNatCochainComplex R h t).d 1 y :
      DiagramDegObj R mazurLinkDiagram 2) mazurSubV56) (mazurV56State b₀ true b₁₁) =
      let rep0 : CycleRep (smoothedPerm mazurLinkDiagram mazurV56) :=
        ⟨0, cycleMin_self_of_iter _ 0 (by decide)⟩
      let rep11 : CycleRep (smoothedPerm mazurLinkDiagram mazurV56) :=
        ⟨11, cycleMin_self_of_iter _ 11 (by decide)⟩
      koszulEdgeSign R (Function.update mazurV56 5 false) 5 *
        boolSum (fun b_in =>
          frobeniusComulCoeff h t b_in
            (mazurV56State b₀ true b₁₁ rep0) (mazurV56State b₀ true b₁₁ rep11) *
          y ⟨mazurW1V6, by rw [cubeWeight_eq_sum7]; rfl⟩ (fun c => if c.1 = 0 then b_in else true)) +
      koszulEdgeSign R (Function.update mazurV56 6 false) 6 *
        boolSum (fun b_in =>
          frobeniusComulCoeff h t b_in
            (mazurV56State b₀ true b₁₁ rep11) (mazurV56State b₀ true b₁₁ rep0) *
          y ⟨mazurW1V5, by rw [cubeWeight_eq_sum7]; rfl⟩ (fun c => if c.1 = 0 then b_in else true)) := by
  have hu5 : Function.update mazurV56 5 false = mazurW1V6 := by funext k; fin_cases k <;> rfl
  have hu6 : Function.update mazurV56 6 false = mazurW1V5 := by funext k; fin_cases k <;> rfl
  have hw5 : cubeWeight (Function.update mazurV56 5 false) = 1 := by rw [hu5]; decide
  have hw6 : cubeWeight (Function.update mazurV56 6 false) = 1 := by rw [hu6]; decide
  rw [diagramToNatComplex_d_apply]
  have hsub : ({5, 6} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun i _ hni => by
    have hnt : ¬ mazurSubV56.1 i = true := by
      fin_cases i <;> simp_all [mazurV56]
    exact dite_eq_right hnt)]
  rw [Finset.sum_pair (by decide)]
  have ht5 : mazurSubV56.1 5 = true := rfl
  have ht6 : mazurSubV56.1 6 = true := rfl
  rw [dite_eq_left ht5, dite_eq_left ht6, dite_eq_left hw5, dite_eq_left hw6]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hy5 : y ⟨Function.update mazurV56 5 false, hw5⟩ =
      castPermState (congrArg (smoothedPerm mazurLinkDiagram) hu5).symm (y ⟨mazurW1V6, by rw [cubeWeight_eq_sum7]; rfl⟩) := by
    funext τ; exact diagramDegObj_congr_eval mazurLinkDiagram y hu5 _ _ (fun _ _ _ => rfl)
  have hy6 : y ⟨Function.update mazurV56 6 false, hw6⟩ =
      castPermState (congrArg (smoothedPerm mazurLinkDiagram) hu6).symm (y ⟨mazurW1V5, by rw [cubeWeight_eq_sum7]; rfl⟩) := by
    funext τ; exact diagramDegObj_congr_eval mazurLinkDiagram y hu6 _ _ (fun _ _ _ => rfl)
  have hs5 : smoothedPerm mazurLinkDiagram mazurV56 =
      smoothedPerm mazurLinkDiagram mazurW1V6 * Equiv.swap (mazurLinkDiagram.dartA 5) (mazurLinkDiagram.dartB 5) := by
    have hs := smoothedPerm_step mazurLinkDiagram mazurV56 5 rfl; rwa [hu5] at hs
  have hs6 : smoothedPerm mazurLinkDiagram mazurV56 =
      smoothedPerm mazurLinkDiagram mazurW1V5 * Equiv.swap (mazurLinkDiagram.dartA 6) (mazurLinkDiagram.dartB 6) := by
    have hs := smoothedPerm_step mazurLinkDiagram mazurV56 6 rfl; rwa [hu6] at hs
  rw [hy5, hy6,
    eval_permSwap_cast h t (congrArg (smoothedPerm mazurLinkDiagram) hu5) _ _ (mazurLinkDiagram.dart_ne 5) _ hs5,
    eval_permSwap_cast h t (congrArg (smoothedPerm mazurLinkDiagram) hu6) _ _ (mazurLinkDiagram.dart_ne 6) _ hs6]
  let r0_6 : CycleRep (smoothedPerm mazurLinkDiagram mazurW1V6) := ⟨0, cycleMin_self_of_iter _ 0 (by decide)⟩
  let r0_5 : CycleRep (smoothedPerm mazurLinkDiagram mazurW1V5) := ⟨0, cycleMin_self_of_iter _ 0 (by decide)⟩
  let rep0 : CycleRep (smoothedPerm mazurLinkDiagram mazurV56) := ⟨0, cycleMin_self_of_iter _ 0 (by decide)⟩
  let rep11 : CycleRep (smoothedPerm mazurLinkDiagram mazurV56) := ⟨11, cycleMin_self_of_iter _ 11 (by decide)⟩
  rw [(permSwapEdge_sameSaddle_split (smoothedPerm mazurLinkDiagram mazurW1V6) (smoothedPerm mazurLinkDiagram mazurV56)
        (mazurLinkDiagram.dartA 5) (mazurLinkDiagram.dartB 5) (mazurLinkDiagram.dart_ne 5) hs5
        (cycleRepOf_eq_of_any_iter _ _ _ (by decide)) r0_6 rep0 rep11
        (cycleRepOf_eq_rep_of_any_iter _ _ r0_6 (by decide)).symm
        (Or.inl ⟨(cycleRepOf_eq_rep_of_any_iter _ _ rep0 (by decide)).symm,
                 (cycleRepOf_eq_rep_of_any_iter _ _ rep11 (by decide)).symm⟩)).eval_eq h t,
      (permSwapEdge_sameSaddle_split (smoothedPerm mazurLinkDiagram mazurW1V5) (smoothedPerm mazurLinkDiagram mazurV56)
        (mazurLinkDiagram.dartA 6) (mazurLinkDiagram.dartB 6) (mazurLinkDiagram.dart_ne 6) hs6
        (cycleRepOf_eq_of_any_iter _ _ _ (by decide)) r0_5 rep11 rep0
        (cycleRepOf_eq_rep_of_any_iter _ _ r0_5 (by decide)).symm
        (Or.inl ⟨(cycleRepOf_eq_rep_of_any_iter _ _ rep11 (by decide)).symm,
                 (cycleRepOf_eq_rep_of_any_iter _ _ rep0 (by decide)).symm⟩)).eval_eq h t]
  dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply]
  have hm3_56 : cycleMin (smoothedPerm mazurLinkDiagram mazurV56) 3 = 3 :=
    cycleMin_eq_of_iter (smoothedPerm mazurLinkDiagram mazurV56) 3 3 (by decide) (by decide)
  have hl6 : ∀ b_in : Bool,
      liftSplitState (cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V6) (smoothedPerm mazurLinkDiagram mazurV56)) r0_6
        (mazurV56State b₀ true b₁₁) b_in = (fun c => if c.1 = 0 then b_in else true) := by
    intro b_in; funext c
    rcases mazurW1_56_rep03_aux mazurW1V6 (Or.inr rfl) c.1
      ((cycleMin_eq_self_iff_forall_range _ c.1).mp c.2) with h0 | h3
    · have hc : c = r0_6 := Subtype.ext h0
      subst hc; unfold liftSplitState; rw [ite_eq_left rfl]; rfl
    · have hne : c ≠ r0_6 := fun he => by
        have := congrArg Subtype.val he; rw [h3] at this; exact absurd this (by decide)
      have hfwd : (cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V6) (smoothedPerm mazurLinkDiagram mazurV56) c).1 = 3 := by
        have hfv : ∀ {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) (s : CycleRep π₁),
            (cycleFwd π₁ π₂ s).1 = cycleMin π₂ s.1 := fun _ _ _ => rfl
        rw [hfv, h3]; exact hm3_56
      have hc0 : c.1 ≠ 0 := by rw [h3]; decide
      unfold liftSplitState; rw [ite_eq_right hne, ite_eq_right hc0]
      unfold mazurV56State
      generalize (cycleFwd _ _ c).1 = kf at hfwd ⊢
      subst hfwd; rfl
  have hl5 : ∀ b_in : Bool,
      liftSplitState (cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V5) (smoothedPerm mazurLinkDiagram mazurV56)) r0_5
        (mazurV56State b₀ true b₁₁) b_in = (fun c => if c.1 = 0 then b_in else true) := by
    intro b_in; funext c
    rcases mazurW1_56_rep03_aux mazurW1V5 (Or.inl rfl) c.1
      ((cycleMin_eq_self_iff_forall_range _ c.1).mp c.2) with h0 | h3
    · have hc : c = r0_5 := Subtype.ext h0
      subst hc; unfold liftSplitState; rw [ite_eq_left rfl]; rfl
    · have hne : c ≠ r0_5 := fun he => by
        have := congrArg Subtype.val he; rw [h3] at this; exact absurd this (by decide)
      have hfwd : (cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V5) (smoothedPerm mazurLinkDiagram mazurV56) c).1 = 3 := by
        have hfv : ∀ {m : ℕ} (π₁ π₂ : Equiv.Perm (Fin m)) (s : CycleRep π₁),
            (cycleFwd π₁ π₂ s).1 = cycleMin π₂ s.1 := fun _ _ _ => rfl
        rw [hfv, h3]; exact hm3_56
      have hc0 : c.1 ≠ 0 := by rw [h3]; decide
      unfold liftSplitState; rw [ite_eq_right hne, ite_eq_right hc0]
      unfold mazurV56State
      generalize (cycleFwd _ _ c).1 = kf at hfwd ⊢
      subst hfwd; rfl
  dsimp only [boolSum]
  rw [hl6 false, hl6 true, hl5 false, hl5 true]

/-- `mazurCorkFunc` vanishes on `im(d¹)` over *every* `CommRing R` and *all* `(h, t) ∈ R × R`. -/
theorem mazurCorkFunc_vanishes_on_d1 (R : Type u) [CommRing R] (h t : R)
    (y : DiagramDegObj R mazurLinkDiagram 1) :
    mazurCorkFunc R ((mazurLinkDiagram.toNatCochainComplex R h t).d 1 y) = 0 := by
  dsimp [mazurCorkFunc]
  rw [mazurV56_d1_eval R h t y false true, mazurV56_d1_eval R h t y true false]
  dsimp [boolSum, mazurV56State, frobeniusComulCoeff]
  ring

/-- `mazurMod2Func` vanishes on `im(d¹)` at undeformed `(0, 0)` over *every* `CommRing R`. -/
theorem mazurMod2Func_vanishes_on_d1_undeformed (R : Type u) [CommRing R]
    (y : DiagramDegObj R mazurLinkDiagram 1) :
    mazurMod2Func R ((mazurLinkDiagram.toNatCochainComplex R 0 0).d 1 y) = 0 := by
  dsimp [mazurMod2Func]
  rw [mazurV56_d1_eval R 0 0 y false false]
  dsimp [boolSum, mazurV56State, frobeniusComulCoeff]
  ring

/-! ## Section 4: Exact `d²` Evaluation on Split Vertices `[4,5,6], [0,5,6], [0,4,6], [0,4,5]` -/

theorem mazur_d2_at_three_true (R : Type u) [CommRing R] (h t : R)
    (z : DiagramDegObj R mazurLinkDiagram 2)
    (w : { v : CubeVertex 7 // cubeWeight v = 3 })
    (i₁ i₂ i₃ : Fin 7) (h12 : i₁ ≠ i₂) (h13 : i₁ ≠ i₃) (h23 : i₂ ≠ i₃)
    (ht1 : w.1 i₁ = true) (ht2 : w.1 i₂ = true) (ht3 : w.1 i₃ = true)
    (hother : ∀ i : Fin 7, i ∉ ({i₁, i₂, i₃} : Finset (Fin 7)) → ¬ w.1 i = true)
    (v₁ v₂ v₃ : CubeVertex 7)
    (hu1 : Function.update w.1 i₁ false = v₁)
    (hu2 : Function.update w.1 i₂ false = v₂)
    (hu3 : Function.update w.1 i₃ false = v₃)
    (hv1 : cubeWeight v₁ = 2) (hv2 : cubeWeight v₂ = 2) (hv3 : cubeWeight v₃ = 2) :
    ((mazurLinkDiagram.toNatCochainComplex R h t).d 2 z : DiagramDegObj R mazurLinkDiagram 3) w =
      koszulEdgeSign R v₁ i₁ •
        (permSwapValidSaddle (smoothedPerm mazurLinkDiagram v₁) (smoothedPerm mazurLinkDiagram w.1)
          (mazurLinkDiagram.dartA i₁) (mazurLinkDiagram.dartB i₁) (mazurLinkDiagram.dart_ne i₁)
          (by have hs := smoothedPerm_step mazurLinkDiagram w.1 i₁ ht1; rwa [hu1] at hs)).toPlanarSaddleEdge.eval h t
          (z ⟨v₁, hv1⟩) +
      koszulEdgeSign R v₂ i₂ •
        (permSwapValidSaddle (smoothedPerm mazurLinkDiagram v₂) (smoothedPerm mazurLinkDiagram w.1)
          (mazurLinkDiagram.dartA i₂) (mazurLinkDiagram.dartB i₂) (mazurLinkDiagram.dart_ne i₂)
          (by have hs := smoothedPerm_step mazurLinkDiagram w.1 i₂ ht2; rwa [hu2] at hs)).toPlanarSaddleEdge.eval h t
          (z ⟨v₂, hv2⟩) +
      koszulEdgeSign R v₃ i₃ •
        (permSwapValidSaddle (smoothedPerm mazurLinkDiagram v₃) (smoothedPerm mazurLinkDiagram w.1)
          (mazurLinkDiagram.dartA i₃) (mazurLinkDiagram.dartB i₃) (mazurLinkDiagram.dart_ne i₃)
          (by have hs := smoothedPerm_step mazurLinkDiagram w.1 i₃ ht3; rwa [hu3] at hs)).toPlanarSaddleEdge.eval h t
          (z ⟨v₃, hv3⟩) := by
  have hw1 : cubeWeight (Function.update w.1 i₁ false) = 2 := by rwa [hu1]
  have hw2 : cubeWeight (Function.update w.1 i₂ false) = 2 := by rwa [hu2]
  have hw3 : cubeWeight (Function.update w.1 i₃ false) = 2 := by rwa [hu3]
  rw [diagramToNatComplex_d_apply]
  have hsub : ({i₁, i₂, i₃} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun i _ hni => dite_eq_right (hother i hni))]
  rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23, ← add_assoc]
  rw [dite_eq_left ht1, dite_eq_left ht2, dite_eq_left ht3,
    dite_eq_left hw1, dite_eq_left hw2, dite_eq_left hw3]
  have hz1 : z ⟨Function.update w.1 i₁ false, hw1⟩ =
      castPermState (congrArg (smoothedPerm mazurLinkDiagram) hu1).symm (z ⟨v₁, hv1⟩) := by
    funext τ; exact diagramDegObj_congr_eval mazurLinkDiagram z hu1 _ _ (fun _ _ _ => rfl)
  have hz2 : z ⟨Function.update w.1 i₂ false, hw2⟩ =
      castPermState (congrArg (smoothedPerm mazurLinkDiagram) hu2).symm (z ⟨v₂, hv2⟩) := by
    funext τ; exact diagramDegObj_congr_eval mazurLinkDiagram z hu2 _ _ (fun _ _ _ => rfl)
  have hz3 : z ⟨Function.update w.1 i₃ false, hw3⟩ =
      castPermState (congrArg (smoothedPerm mazurLinkDiagram) hu3).symm (z ⟨v₃, hv3⟩) := by
    funext τ; exact diagramDegObj_congr_eval mazurLinkDiagram z hu3 _ _ (fun _ _ _ => rfl)
  rw [hz1, hz2, hz3,
    eval_permSwap_cast h t (congrArg (smoothedPerm mazurLinkDiagram) hu1) _ _ (mazurLinkDiagram.dart_ne i₁) _
      (by have hs := smoothedPerm_step mazurLinkDiagram w.1 i₁ ht1; rwa [hu1] at hs),
    eval_permSwap_cast h t (congrArg (smoothedPerm mazurLinkDiagram) hu2) _ _ (mazurLinkDiagram.dart_ne i₂) _
      (by have hs := smoothedPerm_step mazurLinkDiagram w.1 i₂ ht2; rwa [hu2] at hs),
    eval_permSwap_cast h t (congrArg (smoothedPerm mazurLinkDiagram) hu3) _ _ (mazurLinkDiagram.dart_ne i₃) _
      (by have hs := smoothedPerm_step mazurLinkDiagram w.1 i₃ ht3; rwa [hu3] at hs),
    show koszulEdgeSign R (Function.update w.1 i₁ false) i₁ = koszulEdgeSign R v₁ i₁ from
      congrArg (fun u => koszulEdgeSign R u i₁) hu1,
    show koszulEdgeSign R (Function.update w.1 i₂ false) i₂ = koszulEdgeSign R v₂ i₂ from
      congrArg (fun u => koszulEdgeSign R u i₂) hu2,
    show koszulEdgeSign R (Function.update w.1 i₃ false) i₃ = koszulEdgeSign R v₃ i₃ from
      congrArg (fun u => koszulEdgeSign R u i₃) hu3]

private theorem mazurSixVertexCochain_eval (R : Type u) [CommRing R]
    (g56 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV56)))
    (g46 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV46)))
    (g45 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV45)))
    (g06 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV06)))
    (g05 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV05)))
    (g04 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV04)))
    (h56 : cubeWeight mazurV56 = 2) (h46 : cubeWeight mazurV46 = 2)
    (h45 : cubeWeight mazurV45 = 2) (h06 : cubeWeight mazurV06 = 2)
    (h05 : cubeWeight mazurV05 = 2) (h04 : cubeWeight mazurV04 = 2) :
    mazurSixVertexCochain R g56 g46 g45 g06 g05 g04 ⟨mazurV56, h56⟩ = g56 ∧
    mazurSixVertexCochain R g56 g46 g45 g06 g05 g04 ⟨mazurV46, h46⟩ = g46 ∧
    mazurSixVertexCochain R g56 g46 g45 g06 g05 g04 ⟨mazurV45, h45⟩ = g45 ∧
    mazurSixVertexCochain R g56 g46 g45 g06 g05 g04 ⟨mazurV06, h06⟩ = g06 ∧
    mazurSixVertexCochain R g56 g46 g45 g06 g05 g04 ⟨mazurV05, h05⟩ = g05 ∧
    mazurSixVertexCochain R g56 g46 g45 g06 g05 g04 ⟨mazurV04, h04⟩ = g04 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [mazurSixVertexCochain]; rw [dite_eq_left rfl]; rfl
  · dsimp only [mazurSixVertexCochain]; rw [dite_eq_right (vNe 4), dite_eq_left rfl]; rfl
  · dsimp only [mazurSixVertexCochain]; rw [dite_eq_right (vNe 4), dite_eq_right (vNe 5), dite_eq_left rfl]; rfl
  · dsimp only [mazurSixVertexCochain]
    rw [dite_eq_right (vNe 0), dite_eq_right (vNe 0), dite_eq_right (vNe 0), dite_eq_left rfl]; rfl
  · dsimp only [mazurSixVertexCochain]
    rw [dite_eq_right (vNe 0), dite_eq_right (vNe 0), dite_eq_right (vNe 0), dite_eq_right (vNe 5), dite_eq_left rfl]; rfl
  · dsimp only [mazurSixVertexCochain]
    rw [dite_eq_right (vNe 0), dite_eq_right (vNe 0), dite_eq_right (vNe 0),
        dite_eq_right (vNe 4), dite_eq_right (vNe 4), dite_eq_left rfl]; rfl

private theorem mazurCork_eval_six (R : Type u) [CommRing R] :
    mazurCorkCochain R ⟨mazurV56, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      - dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV56) 0 3 11 true true false ∧
    mazurCorkCochain R ⟨mazurV46, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      - dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV46) 0 3 6 true true false ∧
    mazurCorkCochain R ⟨mazurV45, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      - dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV45) 0 3 6 true true false ∧
    mazurCorkCochain R ⟨mazurV06, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV06) 1 3 0 true true false ∧
    mazurCorkCochain R ⟨mazurV05, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV05) 1 3 0 true true false ∧
    mazurCorkCochain R ⟨mazurV04, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV04) 1 3 0 true true false := by
  unfold mazurCorkCochain; exact mazurSixVertexCochain_eval R _ _ _ _ _ _ _ _ _ _ _ _

private theorem mazurMod2_eval_six (R : Type u) [CommRing R] :
    mazurMod2TorsionCochain R ⟨mazurV56, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV56) 0 3 11 false true false +
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV56) 0 3 11 true false false ∧
    mazurMod2TorsionCochain R ⟨mazurV46, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV46) 0 3 6 false true false +
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV46) 0 3 6 true false false ∧
    mazurMod2TorsionCochain R ⟨mazurV45, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV45) 0 3 6 false true false +
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV45) 0 3 6 true false false ∧
    mazurMod2TorsionCochain R ⟨mazurV06, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV06) 1 3 0 false true false +
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV06) 1 3 0 true false false ∧
    mazurMod2TorsionCochain R ⟨mazurV05, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV05) 1 3 0 false true false +
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV05) 1 3 0 true false false ∧
    mazurMod2TorsionCochain R ⟨mazurV04, by rw [cubeWeight_eq_sum7]; rfl⟩ =
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV04) 1 3 0 false true false +
      dartBasis3 R (smoothedPerm mazurLinkDiagram mazurV04) 1 3 0 true false false := by
  unfold mazurMod2TorsionCochain; exact mazurSixVertexCochain_eval R _ _ _ _ _ _ _ _ _ _ _ _

private theorem mazurSixVertexCochain_eq_zero_of_ne (R : Type u) [CommRing R]
    (g56 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV56)))
    (g46 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV46)))
    (g45 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV45)))
    (g06 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV06)))
    (g05 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV05)))
    (g04 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurV04)))
    (w : { v : CubeVertex 7 // cubeWeight v = 2 })
    (h56 : w.1 ≠ mazurV56) (h46 : w.1 ≠ mazurV46) (h45 : w.1 ≠ mazurV45)
    (h06 : w.1 ≠ mazurV06) (h05 : w.1 ≠ mazurV05) (h04 : w.1 ≠ mazurV04) :
    mazurSixVertexCochain R g56 g46 g45 g06 g05 g04 w = 0 := by
  dsimp only [mazurSixVertexCochain]
  rw [dite_eq_right h56, dite_eq_right h46, dite_eq_right h45,
      dite_eq_right h06, dite_eq_right h05, dite_eq_right h04]

theorem mazurCorkCochain_eq_zero_of_ne (R : Type u) [CommRing R]
    (w : { v : CubeVertex 7 // cubeWeight v = 2 })
    (h56 : w.1 ≠ mazurV56) (h46 : w.1 ≠ mazurV46) (h45 : w.1 ≠ mazurV45)
    (h06 : w.1 ≠ mazurV06) (h05 : w.1 ≠ mazurV05) (h04 : w.1 ≠ mazurV04) :
    mazurCorkCochain R w = 0 := by
  unfold mazurCorkCochain
  exact mazurSixVertexCochain_eq_zero_of_ne R _ _ _ _ _ _ w h56 h46 h45 h06 h05 h04

theorem mazurMod2TorsionCochain_eq_zero_of_ne (R : Type u) [CommRing R]
    (w : { v : CubeVertex 7 // cubeWeight v = 2 })
    (h56 : w.1 ≠ mazurV56) (h46 : w.1 ≠ mazurV46) (h45 : w.1 ≠ mazurV45)
    (h06 : w.1 ≠ mazurV06) (h05 : w.1 ≠ mazurV05) (h04 : w.1 ≠ mazurV04) :
    mazurMod2TorsionCochain R w = 0 := by
  unfold mazurMod2TorsionCochain
  exact mazurSixVertexCochain_eq_zero_of_ne R _ _ _ _ _ _ w h56 h46 h45 h06 h05 h04

attribute [irreducible] mazurSixVertexCochain mazurCorkCochain mazurMod2TorsionCochain

private abbrev mazurPerm (v : CubeVertex 7) : Equiv.Perm (Fin 14) :=
  smoothedPerm mazurLinkDiagram v

private theorem mCMin (v : CubeVertex 7) (a c : Fin 14)
    (hm : ∀ k ∈ List.range 15, c ≤ iterApply (mazurPerm v) k c := by decide)
    (ha : (List.range 14).any (fun k => iterApply (mazurPerm v) k c == a) = true := by decide) :
    cycleMin (mazurPerm v) a = c :=
  cycleMin_eq_of_iter (mazurPerm v) a c hm ha

private theorem mCRepEq (v : CubeVertex 7) (a b c : Fin 14)
    (ha : cycleMin (mazurPerm v) a = c) (hb : cycleMin (mazurPerm v) b = c) :
    cycleRepOf (mazurPerm v) a = cycleRepOf (mazurPerm v) b :=
  cycleRepOf_eq_of_cycleMin (mazurPerm v) ha hb

private theorem mCRepNe (v : CubeVertex 7) (a b c₁ c₂ : Fin 14)
    (ha : cycleMin (mazurPerm v) a = c₁) (hb : cycleMin (mazurPerm v) b = c₂)
    (hne : c₁ ≠ c₂ := by decide) :
    cycleRepOf (mazurPerm v) a ≠ cycleRepOf (mazurPerm v) b :=
  cycleRepOf_ne_of_cycleMin (mazurPerm v) ha hb hne

/-- Exact deformed `(h, t)` boundary formula at `[4, 5, 6]`:
`d²_(h,t) (mazurCorkCochain R) [4, 5, 6]` equals `-2 * t` on `1₀ X₃ 1₆ 1₁₁`, `-h` on `X₀ X₃ 1₆ 1₁₁`,
and `0` on all other `14` basis states. -/
theorem mazurCorkCochain_d2_at_V456 (R : Type u) [CommRing R] (h t : R)
    (τ : CycleRep (smoothedPerm mazurLinkDiagram mazurV456) → Bool) :
    let π_w := smoothedPerm mazurLinkDiagram mazurV456
    (((mazurLinkDiagram.toNatCochainComplex R h t).d 2 (mazurCorkCochain R) :
      DiagramDegObj R mazurLinkDiagram 3) mazurSubV456) τ =
      if (τ (cycleRepOf π_w 3) == true) && (τ (cycleRepOf π_w 6) == false) &&
         (τ (cycleRepOf π_w 11) == false) then
        if τ (cycleRepOf π_w 0) then -h else -(2 * t)
      else 0 := by
  let D := mazurLinkDiagram
  let π_w := mazurPerm mazurV456
  obtain ⟨h56, h46, h45, _, _, _⟩ := mazurCork_eval_six R
  have hd := congrFun (mazur_d2_at_three_true R h t (mazurCorkCochain R) mazurSubV456
    4 5 6 (by decide) (by decide) (by decide) rfl rfl rfl
    (fun i hni => by fin_cases i <;> simp_all [mazurV456])
    mazurV56 mazurV46 mazurV45
    (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
    (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl)) τ
  rw [hd, h56, h46, h45,
    koszulEdgeSign_eq_one_of_even R mazurV56 4 (by decide),
    koszulEdgeSign_eq_neg_one_of_odd R mazurV46 5 (by decide),
    koszulEdgeSign_eq_one_of_even R mazurV45 6 (by decide)]
  simp only [Pi.add_apply, map_neg, Pi.neg_apply, one_smul, neg_one_smul]
  rw [dartBasis3_swap02 R (mazurPerm mazurV46) 0 3 6 true true false,
    eval_split_dartBasis3 R h t (mazurPerm mazurV56) π_w (D.dartA 4) (D.dartB 4) (D.dart_ne 4) _
      (mCRepEq mazurV56 2 6 0 (mCMin mazurV56 2 0) (mCMin mazurV56 6 0))
      0 3 11 true true false
      (mCRepEq mazurV56 0 2 0 (mCMin mazurV56 0 0) (mCMin mazurV56 2 0))
      (mCMin mazurV56 3 3) (mCMin mazurV56 11 11)
      (mCRepNe mazurV56 3 2 3 0 (mCMin mazurV56 3 3) (mCMin mazurV56 2 0))
      (mCRepNe mazurV56 11 2 11 0 (mCMin mazurV56 11 11) (mCMin mazurV56 2 0)) τ,
    eval_split_dartBasis3 R h t (mazurPerm mazurV46) π_w (D.dartA 5) (D.dartB 5) (D.dart_ne 5) _
      (mCRepEq mazurV46 10 12 6 (mCMin mazurV46 10 6) (mCMin mazurV46 12 6))
      6 3 0 false true true
      (mCRepEq mazurV46 6 10 6 (mCMin mazurV46 6 6) (mCMin mazurV46 10 6))
      (mCMin mazurV46 3 3) (mCMin mazurV46 0 0)
      (mCRepNe mazurV46 3 10 3 6 (mCMin mazurV46 3 3) (mCMin mazurV46 10 6))
      (mCRepNe mazurV46 0 10 0 6 (mCMin mazurV46 0 0) (mCMin mazurV46 10 6)) τ,
    eval_split_dartBasis3 R h t (mazurPerm mazurV45) π_w (D.dartA 6) (D.dartB 6) (D.dart_ne 6) _
      (mCRepEq mazurV45 11 13 0 (mCMin mazurV45 11 0) (mCMin mazurV45 13 0))
      0 3 6 true true false
      (mCRepEq mazurV45 0 11 0 (mCMin mazurV45 0 0) (mCMin mazurV45 11 0))
      (mCMin mazurV45 3 3) (mCMin mazurV45 6 6)
      (mCRepNe mazurV45 3 11 3 0 (mCMin mazurV45 3 3) (mCMin mazurV45 11 0))
      (mCRepNe mazurV45 6 11 6 0 (mCMin mazurV45 6 6) (mCMin mazurV45 11 0)) τ,
    mCRepEq mazurV456 (D.dartA 4) 0 0 (mCMin mazurV456 2 0) (mCMin mazurV456 0 0),
    mCRepEq mazurV456 (D.dartB 4) 6 6 (mCMin mazurV456 6 6) (mCMin mazurV456 6 6),
    mCRepEq mazurV456 (D.dartA 5) 6 6 (mCMin mazurV456 10 6) (mCMin mazurV456 6 6),
    mCRepEq mazurV456 (D.dartB 5) 11 11 (mCMin mazurV456 12 11) (mCMin mazurV456 11 11),
    mCRepEq mazurV456 (D.dartA 6) 11 11 (mCMin mazurV456 11 11) (mCMin mazurV456 11 11),
    mCRepEq mazurV456 (D.dartB 6) 0 0 (mCMin mazurV456 13 0) (mCMin mazurV456 0 0)]
  cases τ (cycleRepOf π_w 0) <;>
    cases τ (cycleRepOf π_w 3) <;>
    cases τ (cycleRepOf π_w 6) <;>
    cases τ (cycleRepOf π_w 11) <;>
    (simp [frobeniusComulCoeff]; try ring)

/-- Whenever `h ≠ 0 ∨ 2 * t ≠ 0`, `mazurCorkCochain R` is NOT a `2`-cocycle (`d²_(h,t) z_cork ≠ 0`). -/
theorem mazurCorkCochain_not_cocycle_of_deformed (R : Type u) [CommRing R] (h t : R)
    (hdef : h ≠ 0 ∨ 2 * t ≠ 0) :
    (mazurCorkCochain R : (mazurLinkDiagram.toNatCochainComplex R h t).obj 2) ∉
      LinearMap.ker ((mazurLinkDiagram.toNatCochainComplex R h t).d 2) := by
  intro hmem
  have hzero : ((mazurLinkDiagram.toNatCochainComplex R h t).d 2 (mazurCorkCochain R) :
      DiagramDegObj R mazurLinkDiagram 3) = 0 := hmem
  have hm0 : (cycleRepOf (mazurPerm mazurV456) 0).1 = 0 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV456) 0 0 (by decide) (by decide)
  have hm3 : (cycleRepOf (mazurPerm mazurV456) 3).1 = 3 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV456) 3 3 (by decide) (by decide)
  have hm6 : (cycleRepOf (mazurPerm mazurV456) 6).1 = 6 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV456) 6 6 (by decide) (by decide)
  have hm11 : (cycleRepOf (mazurPerm mazurV456) 11).1 = 11 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV456) 11 11 (by decide) (by decide)
  rcases hdef with hh | ht
  · have hev := mazurCorkCochain_d2_at_V456 R h t (mazurV456State true true false false)
    have hz0 : (((mazurLinkDiagram.toNatCochainComplex R h t).d 2 (mazurCorkCochain R) :
        DiagramDegObj R mazurLinkDiagram 3) mazurSubV456) (mazurV456State true true false false) = 0 := by
      rw [hzero]; rfl
    rw [hz0] at hev
    have hs0 : mazurV456State true true false false (cycleRepOf (mazurPerm mazurV456) 0) = true := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 0).1 = k at hm0 ⊢; subst hm0; rfl
    have hs3 : mazurV456State true true false false (cycleRepOf (mazurPerm mazurV456) 3) = true := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 3).1 = k at hm3 ⊢; subst hm3; rfl
    have hs6 : mazurV456State true true false false (cycleRepOf (mazurPerm mazurV456) 6) = false := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 6).1 = k at hm6 ⊢; subst hm6; rfl
    have hs11 : mazurV456State true true false false (cycleRepOf (mazurPerm mazurV456) 11) = false := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 11).1 = k at hm11 ⊢; subst hm11; rfl
    dsimp only [] at hev; rw [hs0, hs3, hs6, hs11] at hev; simp at hev; exact hh hev
  · have hev := mazurCorkCochain_d2_at_V456 R h t (mazurV456State false true false false)
    have hz0 : (((mazurLinkDiagram.toNatCochainComplex R h t).d 2 (mazurCorkCochain R) :
        DiagramDegObj R mazurLinkDiagram 3) mazurSubV456) (mazurV456State false true false false) = 0 := by
      rw [hzero]; rfl
    rw [hz0] at hev
    have hs0 : mazurV456State false true false false (cycleRepOf (mazurPerm mazurV456) 0) = false := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 0).1 = k at hm0 ⊢; subst hm0; rfl
    have hs3 : mazurV456State false true false false (cycleRepOf (mazurPerm mazurV456) 3) = true := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 3).1 = k at hm3 ⊢; subst hm3; rfl
    have hs6 : mazurV456State false true false false (cycleRepOf (mazurPerm mazurV456) 6) = false := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 6).1 = k at hm6 ⊢; subst hm6; rfl
    have hs11 : mazurV456State false true false false (cycleRepOf (mazurPerm mazurV456) 11) = false := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 11).1 = k at hm11 ⊢; subst hm11; rfl
    dsimp only [] at hev; rw [hs0, hs3, hs6, hs11] at hev; simp at hev; exact ht hev

private theorem mazurMod2_d2_at_V456 (R : Type u) [CommRing R]
    (τ : CycleRep (smoothedPerm mazurLinkDiagram mazurV456) → Bool) :
    let π_w := smoothedPerm mazurLinkDiagram mazurV456
    (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurMod2TorsionCochain R) :
      DiagramDegObj R mazurLinkDiagram 3) mazurSubV456) τ =
      (2 : R) *
        (if (τ (cycleRepOf π_w 0) == true) && (τ (cycleRepOf π_w 3) == true) &&
            (τ (cycleRepOf π_w 6) == false) && (τ (cycleRepOf π_w 11) == false) then 1 else 0) := by
  let D := mazurLinkDiagram
  let π_w := mazurPerm mazurV456
  obtain ⟨h56, h46, h45, _, _, _⟩ := mazurMod2_eval_six R
  have hd := congrFun (mazur_d2_at_three_true R 0 0 (mazurMod2TorsionCochain R) mazurSubV456
    4 5 6 (by decide) (by decide) (by decide) rfl rfl rfl
    (fun i hni => by fin_cases i <;> simp_all [mazurV456])
    mazurV56 mazurV46 mazurV45
    (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
    (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl)) τ
  rw [hd, h56, h46, h45,
    koszulEdgeSign_eq_one_of_even R mazurV56 4 (by decide),
    koszulEdgeSign_eq_neg_one_of_odd R mazurV46 5 (by decide),
    koszulEdgeSign_eq_one_of_even R mazurV45 6 (by decide)]
  simp only [map_add, Pi.add_apply, Pi.neg_apply, one_smul, neg_one_smul]
  rw [dartBasis3_swap02 R (mazurPerm mazurV46) 0 3 6 false true false,
    dartBasis3_swap02 R (mazurPerm mazurV46) 0 3 6 true false false,
    eval_split_dartBasis3 R 0 0 (mazurPerm mazurV56) π_w (D.dartA 4) (D.dartB 4) (D.dart_ne 4) _
      (mCRepEq mazurV56 2 6 0 (mCMin mazurV56 2 0) (mCMin mazurV56 6 0)) 0 3 11 false true false
      (mCRepEq mazurV56 0 2 0 (mCMin mazurV56 0 0) (mCMin mazurV56 2 0))
      (mCMin mazurV56 3 3) (mCMin mazurV56 11 11)
      (mCRepNe mazurV56 3 2 3 0 (mCMin mazurV56 3 3) (mCMin mazurV56 2 0))
      (mCRepNe mazurV56 11 2 11 0 (mCMin mazurV56 11 11) (mCMin mazurV56 2 0)) τ,
    eval_split_dartBasis3 R 0 0 (mazurPerm mazurV56) π_w (D.dartA 4) (D.dartB 4) (D.dart_ne 4) _
      (mCRepEq mazurV56 2 6 0 (mCMin mazurV56 2 0) (mCMin mazurV56 6 0)) 0 3 11 true false false
      (mCRepEq mazurV56 0 2 0 (mCMin mazurV56 0 0) (mCMin mazurV56 2 0))
      (mCMin mazurV56 3 3) (mCMin mazurV56 11 11)
      (mCRepNe mazurV56 3 2 3 0 (mCMin mazurV56 3 3) (mCMin mazurV56 2 0))
      (mCRepNe mazurV56 11 2 11 0 (mCMin mazurV56 11 11) (mCMin mazurV56 2 0)) τ,
    eval_split_dartBasis3 R 0 0 (mazurPerm mazurV46) π_w (D.dartA 5) (D.dartB 5) (D.dart_ne 5) _
      (mCRepEq mazurV46 10 12 6 (mCMin mazurV46 10 6) (mCMin mazurV46 12 6)) 6 3 0 false true false
      (mCRepEq mazurV46 6 10 6 (mCMin mazurV46 6 6) (mCMin mazurV46 10 6))
      (mCMin mazurV46 3 3) (mCMin mazurV46 0 0)
      (mCRepNe mazurV46 3 10 3 6 (mCMin mazurV46 3 3) (mCMin mazurV46 10 6))
      (mCRepNe mazurV46 0 10 0 6 (mCMin mazurV46 0 0) (mCMin mazurV46 10 6)) τ,
    eval_split_dartBasis3 R 0 0 (mazurPerm mazurV46) π_w (D.dartA 5) (D.dartB 5) (D.dart_ne 5) _
      (mCRepEq mazurV46 10 12 6 (mCMin mazurV46 10 6) (mCMin mazurV46 12 6)) 6 3 0 false false true
      (mCRepEq mazurV46 6 10 6 (mCMin mazurV46 6 6) (mCMin mazurV46 10 6))
      (mCMin mazurV46 3 3) (mCMin mazurV46 0 0)
      (mCRepNe mazurV46 3 10 3 6 (mCMin mazurV46 3 3) (mCMin mazurV46 10 6))
      (mCRepNe mazurV46 0 10 0 6 (mCMin mazurV46 0 0) (mCMin mazurV46 10 6)) τ,
    eval_split_dartBasis3 R 0 0 (mazurPerm mazurV45) π_w (D.dartA 6) (D.dartB 6) (D.dart_ne 6) _
      (mCRepEq mazurV45 11 13 0 (mCMin mazurV45 11 0) (mCMin mazurV45 13 0)) 0 3 6 false true false
      (mCRepEq mazurV45 0 11 0 (mCMin mazurV45 0 0) (mCMin mazurV45 11 0))
      (mCMin mazurV45 3 3) (mCMin mazurV45 6 6)
      (mCRepNe mazurV45 3 11 3 0 (mCMin mazurV45 3 3) (mCMin mazurV45 11 0))
      (mCRepNe mazurV45 6 11 6 0 (mCMin mazurV45 6 6) (mCMin mazurV45 11 0)) τ,
    eval_split_dartBasis3 R 0 0 (mazurPerm mazurV45) π_w (D.dartA 6) (D.dartB 6) (D.dart_ne 6) _
      (mCRepEq mazurV45 11 13 0 (mCMin mazurV45 11 0) (mCMin mazurV45 13 0)) 0 3 6 true false false
      (mCRepEq mazurV45 0 11 0 (mCMin mazurV45 0 0) (mCMin mazurV45 11 0))
      (mCMin mazurV45 3 3) (mCMin mazurV45 6 6)
      (mCRepNe mazurV45 3 11 3 0 (mCMin mazurV45 3 3) (mCMin mazurV45 11 0))
      (mCRepNe mazurV45 6 11 6 0 (mCMin mazurV45 6 6) (mCMin mazurV45 11 0)) τ,
    mCRepEq mazurV456 (D.dartA 4) 0 0 (mCMin mazurV456 2 0) (mCMin mazurV456 0 0),
    mCRepEq mazurV456 (D.dartB 4) 6 6 (mCMin mazurV456 6 6) (mCMin mazurV456 6 6),
    mCRepEq mazurV456 (D.dartA 5) 6 6 (mCMin mazurV456 10 6) (mCMin mazurV456 6 6),
    mCRepEq mazurV456 (D.dartB 5) 11 11 (mCMin mazurV456 12 11) (mCMin mazurV456 11 11),
    mCRepEq mazurV456 (D.dartA 6) 11 11 (mCMin mazurV456 11 11) (mCMin mazurV456 11 11),
    mCRepEq mazurV456 (D.dartB 6) 0 0 (mCMin mazurV456 13 0) (mCMin mazurV456 0 0)]
  cases τ (cycleRepOf π_w 0) <;>
    cases τ (cycleRepOf π_w 3) <;>
    cases τ (cycleRepOf π_w 6) <;>
    cases τ (cycleRepOf π_w 11) <;>
    (simp [frobeniusComulCoeff]; try ring)

private theorem mazur_d2_at_V056 (R : Type u) [CommRing R] :
    (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurCorkCochain R) :
      DiagramDegObj R mazurLinkDiagram 3) ⟨mazurV056, by rw [cubeWeight_eq_sum7]; rfl⟩ = 0) ∧
    (∀ τ : CycleRep (mazurPerm mazurV056) → Bool,
      ∃ c : R,
        (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurMod2TorsionCochain R) :
          DiagramDegObj R mazurLinkDiagram 3) ⟨mazurV056, by rw [cubeWeight_eq_sum7]; rfl⟩) τ = (2 : R) * c) := by
  let D := mazurLinkDiagram
  let π_w := mazurPerm mazurV056
  obtain ⟨c56, _, _, c06, c05, _⟩ := mazurCork_eval_six R
  obtain ⟨m56, _, _, m06, m05, _⟩ := mazurMod2_eval_six R
  refine ⟨funext (fun (τ : CycleRep π_w → Bool) => ?_), fun τ => ?_⟩
  · have hd := congrFun (mazur_d2_at_three_true R 0 0 (mazurCorkCochain R) ⟨mazurV056, by rw [cubeWeight_eq_sum7]; rfl⟩
      0 5 6 (by decide) (by decide) (by decide) rfl rfl rfl
      (fun i hni => by fin_cases i <;> simp_all [mazurV056])
      mazurV56 mazurV06 mazurV05
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
      (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl)) τ
    rw [hd, c56, c06, c05,
      koszulEdgeSign_eq_one_of_even R mazurV56 0 (by decide),
      koszulEdgeSign_eq_neg_one_of_odd R mazurV06 5 (by decide),
      koszulEdgeSign_eq_one_of_even R mazurV05 6 (by decide)]
    simp only [Pi.add_apply, map_neg, Pi.neg_apply, one_smul, neg_one_smul]
    change _ = (0 : R)
    rw [dartBasis3_swap02 R (mazurPerm mazurV05) 1 3 0 true true false,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV56) π_w (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (mCRepEq mazurV56 0 7 0 (mCMin mazurV56 0 0) (mCMin mazurV56 7 0)) 0 3 11 true true false
        (mCRepEq mazurV56 0 0 0 (mCMin mazurV56 0 0) (mCMin mazurV56 0 0))
        (mCMin mazurV56 3 3) (mCMin mazurV56 11 11)
        (mCRepNe mazurV56 3 0 3 0 (mCMin mazurV56 3 3) (mCMin mazurV56 0 0))
        (mCRepNe mazurV56 11 0 11 0 (mCMin mazurV56 11 11) (mCMin mazurV56 0 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV06) π_w (D.dartA 5) (D.dartB 5) (D.dart_ne 5) _
        (mCRepEq mazurV06 10 12 1 (mCMin mazurV06 10 1) (mCMin mazurV06 12 1)) 1 3 0 true true false
        (mCRepEq mazurV06 1 10 1 (mCMin mazurV06 1 1) (mCMin mazurV06 10 1))
        (mCMin mazurV06 3 3) (mCMin mazurV06 0 0)
        (mCRepNe mazurV06 3 10 3 1 (mCMin mazurV06 3 3) (mCMin mazurV06 10 1))
        (mCRepNe mazurV06 0 10 0 1 (mCMin mazurV06 0 0) (mCMin mazurV06 10 1)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV05) π_w (D.dartA 6) (D.dartB 6) (D.dart_ne 6) _
        (mCRepEq mazurV05 11 13 0 (mCMin mazurV05 11 0) (mCMin mazurV05 13 0)) 0 3 1 false true true
        (mCRepEq mazurV05 0 11 0 (mCMin mazurV05 0 0) (mCMin mazurV05 11 0))
        (mCMin mazurV05 3 3) (mCMin mazurV05 1 1)
        (mCRepNe mazurV05 3 11 3 0 (mCMin mazurV05 3 3) (mCMin mazurV05 11 0))
        (mCRepNe mazurV05 1 11 1 0 (mCMin mazurV05 1 1) (mCMin mazurV05 11 0)) τ,
      mCRepEq mazurV056 (D.dartA 0) 0 0 (mCMin mazurV056 0 0) (mCMin mazurV056 0 0),
      mCRepEq mazurV056 (D.dartB 0) 1 1 (mCMin mazurV056 7 1) (mCMin mazurV056 1 1),
      mCRepEq mazurV056 (D.dartA 5) 1 1 (mCMin mazurV056 10 1) (mCMin mazurV056 1 1),
      mCRepEq mazurV056 (D.dartB 5) 11 11 (mCMin mazurV056 12 11) (mCMin mazurV056 11 11),
      mCRepEq mazurV056 (D.dartA 6) 11 11 (mCMin mazurV056 11 11) (mCMin mazurV056 11 11),
      mCRepEq mazurV056 (D.dartB 6) 0 0 (mCMin mazurV056 13 0) (mCMin mazurV056 0 0)]
    cases τ (cycleRepOf π_w 0) <;>
      cases τ (cycleRepOf π_w 1) <;>
      cases τ (cycleRepOf π_w 3) <;>
      cases τ (cycleRepOf π_w 11) <;>
      simp [frobeniusComulCoeff]
  · have hd := congrFun (mazur_d2_at_three_true R 0 0 (mazurMod2TorsionCochain R) ⟨mazurV056, by rw [cubeWeight_eq_sum7]; rfl⟩
      0 5 6 (by decide) (by decide) (by decide) rfl rfl rfl
      (fun i hni => by fin_cases i <;> simp_all [mazurV056])
      mazurV56 mazurV06 mazurV05
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
      (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl)) τ
    rw [hd, m56, m06, m05,
      koszulEdgeSign_eq_one_of_even R mazurV56 0 (by decide),
      koszulEdgeSign_eq_neg_one_of_odd R mazurV06 5 (by decide),
      koszulEdgeSign_eq_one_of_even R mazurV05 6 (by decide)]
    simp only [map_add, Pi.add_apply, Pi.neg_apply, one_smul, neg_one_smul]
    rw [dartBasis3_swap02 R (mazurPerm mazurV05) 1 3 0 false true false,
      dartBasis3_swap02 R (mazurPerm mazurV05) 1 3 0 true false false,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV56) π_w (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (mCRepEq mazurV56 0 7 0 (mCMin mazurV56 0 0) (mCMin mazurV56 7 0)) 0 3 11 false true false
        (mCRepEq mazurV56 0 0 0 (mCMin mazurV56 0 0) (mCMin mazurV56 0 0))
        (mCMin mazurV56 3 3) (mCMin mazurV56 11 11)
        (mCRepNe mazurV56 3 0 3 0 (mCMin mazurV56 3 3) (mCMin mazurV56 0 0))
        (mCRepNe mazurV56 11 0 11 0 (mCMin mazurV56 11 11) (mCMin mazurV56 0 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV56) π_w (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (mCRepEq mazurV56 0 7 0 (mCMin mazurV56 0 0) (mCMin mazurV56 7 0)) 0 3 11 true false false
        (mCRepEq mazurV56 0 0 0 (mCMin mazurV56 0 0) (mCMin mazurV56 0 0))
        (mCMin mazurV56 3 3) (mCMin mazurV56 11 11)
        (mCRepNe mazurV56 3 0 3 0 (mCMin mazurV56 3 3) (mCMin mazurV56 0 0))
        (mCRepNe mazurV56 11 0 11 0 (mCMin mazurV56 11 11) (mCMin mazurV56 0 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV06) π_w (D.dartA 5) (D.dartB 5) (D.dart_ne 5) _
        (mCRepEq mazurV06 10 12 1 (mCMin mazurV06 10 1) (mCMin mazurV06 12 1)) 1 3 0 false true false
        (mCRepEq mazurV06 1 10 1 (mCMin mazurV06 1 1) (mCMin mazurV06 10 1))
        (mCMin mazurV06 3 3) (mCMin mazurV06 0 0)
        (mCRepNe mazurV06 3 10 3 1 (mCMin mazurV06 3 3) (mCMin mazurV06 10 1))
        (mCRepNe mazurV06 0 10 0 1 (mCMin mazurV06 0 0) (mCMin mazurV06 10 1)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV06) π_w (D.dartA 5) (D.dartB 5) (D.dart_ne 5) _
        (mCRepEq mazurV06 10 12 1 (mCMin mazurV06 10 1) (mCMin mazurV06 12 1)) 1 3 0 true false false
        (mCRepEq mazurV06 1 10 1 (mCMin mazurV06 1 1) (mCMin mazurV06 10 1))
        (mCMin mazurV06 3 3) (mCMin mazurV06 0 0)
        (mCRepNe mazurV06 3 10 3 1 (mCMin mazurV06 3 3) (mCMin mazurV06 10 1))
        (mCRepNe mazurV06 0 10 0 1 (mCMin mazurV06 0 0) (mCMin mazurV06 10 1)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV05) π_w (D.dartA 6) (D.dartB 6) (D.dart_ne 6) _
        (mCRepEq mazurV05 11 13 0 (mCMin mazurV05 11 0) (mCMin mazurV05 13 0)) 0 3 1 false true false
        (mCRepEq mazurV05 0 11 0 (mCMin mazurV05 0 0) (mCMin mazurV05 11 0))
        (mCMin mazurV05 3 3) (mCMin mazurV05 1 1)
        (mCRepNe mazurV05 3 11 3 0 (mCMin mazurV05 3 3) (mCMin mazurV05 11 0))
        (mCRepNe mazurV05 1 11 1 0 (mCMin mazurV05 1 1) (mCMin mazurV05 11 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV05) π_w (D.dartA 6) (D.dartB 6) (D.dart_ne 6) _
        (mCRepEq mazurV05 11 13 0 (mCMin mazurV05 11 0) (mCMin mazurV05 13 0)) 0 3 1 false false true
        (mCRepEq mazurV05 0 11 0 (mCMin mazurV05 0 0) (mCMin mazurV05 11 0))
        (mCMin mazurV05 3 3) (mCMin mazurV05 1 1)
        (mCRepNe mazurV05 3 11 3 0 (mCMin mazurV05 3 3) (mCMin mazurV05 11 0))
        (mCRepNe mazurV05 1 11 1 0 (mCMin mazurV05 1 1) (mCMin mazurV05 11 0)) τ,
      mCRepEq mazurV056 (D.dartA 0) 0 0 (mCMin mazurV056 0 0) (mCMin mazurV056 0 0),
      mCRepEq mazurV056 (D.dartB 0) 1 1 (mCMin mazurV056 7 1) (mCMin mazurV056 1 1),
      mCRepEq mazurV056 (D.dartA 5) 1 1 (mCMin mazurV056 10 1) (mCMin mazurV056 1 1),
      mCRepEq mazurV056 (D.dartB 5) 11 11 (mCMin mazurV056 12 11) (mCMin mazurV056 11 11),
      mCRepEq mazurV056 (D.dartA 6) 11 11 (mCMin mazurV056 11 11) (mCMin mazurV056 11 11),
      mCRepEq mazurV056 (D.dartB 6) 0 0 (mCMin mazurV056 13 0) (mCMin mazurV056 0 0)]
    refine ⟨if (τ (cycleRepOf π_w 0) == true) && (τ (cycleRepOf π_w 11) == false) &&
        (((τ (cycleRepOf π_w 1) == false) && (τ (cycleRepOf π_w 3) == true)) ||
         ((τ (cycleRepOf π_w 1) == true) && (τ (cycleRepOf π_w 3) == false))) then 1 else 0, ?_⟩
    cases τ (cycleRepOf π_w 0) <;>
      cases τ (cycleRepOf π_w 1) <;>
      cases τ (cycleRepOf π_w 3) <;>
      cases τ (cycleRepOf π_w 11) <;>
      (simp [frobeniusComulCoeff]; try ring)

private theorem mazur_d2_at_V046 (R : Type u) [CommRing R] :
    (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurCorkCochain R) :
      DiagramDegObj R mazurLinkDiagram 3) ⟨mazurV046, by rw [cubeWeight_eq_sum7]; rfl⟩ = 0) ∧
    (∀ τ : CycleRep (mazurPerm mazurV046) → Bool,
      ∃ c : R,
        (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurMod2TorsionCochain R) :
          DiagramDegObj R mazurLinkDiagram 3) ⟨mazurV046, by rw [cubeWeight_eq_sum7]; rfl⟩) τ = (2 : R) * c) := by
  let D := mazurLinkDiagram
  let π_w := mazurPerm mazurV046
  obtain ⟨_, c46, _, c06, _, c04⟩ := mazurCork_eval_six R
  obtain ⟨_, m46, _, m06, _, m04⟩ := mazurMod2_eval_six R
  refine ⟨funext (fun (τ : CycleRep π_w → Bool) => ?_), fun τ => ?_⟩
  · have hd := congrFun (mazur_d2_at_three_true R 0 0 (mazurCorkCochain R) ⟨mazurV046, by rw [cubeWeight_eq_sum7]; rfl⟩
      0 4 6 (by decide) (by decide) (by decide) rfl rfl rfl
      (fun i hni => by fin_cases i <;> simp_all [mazurV046])
      mazurV46 mazurV06 mazurV04
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
      (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl)) τ
    rw [hd, c46, c06, c04,
      koszulEdgeSign_eq_one_of_even R mazurV46 0 (by decide),
      koszulEdgeSign_eq_neg_one_of_odd R mazurV06 4 (by decide),
      koszulEdgeSign_eq_one_of_even R mazurV04 6 (by decide)]
    simp only [Pi.add_apply, map_neg, Pi.neg_apply, one_smul, neg_one_smul]
    change _ = (0 : R)
    rw [dartBasis3_swap02 R (mazurPerm mazurV04) 1 3 0 true true false,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV46) π_w (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (mCRepEq mazurV46 0 7 0 (mCMin mazurV46 0 0) (mCMin mazurV46 7 0)) 0 3 6 true true false
        (mCRepEq mazurV46 0 0 0 (mCMin mazurV46 0 0) (mCMin mazurV46 0 0))
        (mCMin mazurV46 3 3) (mCMin mazurV46 6 6)
        (mCRepNe mazurV46 3 0 3 0 (mCMin mazurV46 3 3) (mCMin mazurV46 0 0))
        (mCRepNe mazurV46 6 0 6 0 (mCMin mazurV46 6 6) (mCMin mazurV46 0 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV06) π_w (D.dartA 4) (D.dartB 4) (D.dart_ne 4) _
        (mCRepEq mazurV06 2 6 1 (mCMin mazurV06 2 1) (mCMin mazurV06 6 1)) 1 3 0 true true false
        (mCRepEq mazurV06 1 2 1 (mCMin mazurV06 1 1) (mCMin mazurV06 2 1))
        (mCMin mazurV06 3 3) (mCMin mazurV06 0 0)
        (mCRepNe mazurV06 3 2 3 1 (mCMin mazurV06 3 3) (mCMin mazurV06 2 1))
        (mCRepNe mazurV06 0 2 0 1 (mCMin mazurV06 0 0) (mCMin mazurV06 2 1)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV04) π_w (D.dartA 6) (D.dartB 6) (D.dart_ne 6) _
        (mCRepEq mazurV04 11 13 0 (mCMin mazurV04 11 0) (mCMin mazurV04 13 0)) 0 3 1 false true true
        (mCRepEq mazurV04 0 11 0 (mCMin mazurV04 0 0) (mCMin mazurV04 11 0))
        (mCMin mazurV04 3 3) (mCMin mazurV04 1 1)
        (mCRepNe mazurV04 3 11 3 0 (mCMin mazurV04 3 3) (mCMin mazurV04 11 0))
        (mCRepNe mazurV04 1 11 1 0 (mCMin mazurV04 1 1) (mCMin mazurV04 11 0)) τ,
      mCRepEq mazurV046 (D.dartA 0) 0 0 (mCMin mazurV046 0 0) (mCMin mazurV046 0 0),
      mCRepEq mazurV046 (D.dartB 0) 1 1 (mCMin mazurV046 7 1) (mCMin mazurV046 1 1),
      mCRepEq mazurV046 (D.dartA 4) 1 1 (mCMin mazurV046 2 1) (mCMin mazurV046 1 1),
      mCRepEq mazurV046 (D.dartB 4) 6 6 (mCMin mazurV046 6 6) (mCMin mazurV046 6 6),
      mCRepEq mazurV046 (D.dartA 6) 6 6 (mCMin mazurV046 11 6) (mCMin mazurV046 6 6),
      mCRepEq mazurV046 (D.dartB 6) 0 0 (mCMin mazurV046 13 0) (mCMin mazurV046 0 0)]
    cases τ (cycleRepOf π_w 0) <;>
      cases τ (cycleRepOf π_w 1) <;>
      cases τ (cycleRepOf π_w 3) <;>
      cases τ (cycleRepOf π_w 6) <;>
      simp [frobeniusComulCoeff]
  · have hd := congrFun (mazur_d2_at_three_true R 0 0 (mazurMod2TorsionCochain R) ⟨mazurV046, by rw [cubeWeight_eq_sum7]; rfl⟩
      0 4 6 (by decide) (by decide) (by decide) rfl rfl rfl
      (fun i hni => by fin_cases i <;> simp_all [mazurV046])
      mazurV46 mazurV06 mazurV04
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
      (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl)) τ
    rw [hd, m46, m06, m04,
      koszulEdgeSign_eq_one_of_even R mazurV46 0 (by decide),
      koszulEdgeSign_eq_neg_one_of_odd R mazurV06 4 (by decide),
      koszulEdgeSign_eq_one_of_even R mazurV04 6 (by decide)]
    simp only [map_add, Pi.add_apply, Pi.neg_apply, one_smul, neg_one_smul]
    rw [dartBasis3_swap02 R (mazurPerm mazurV04) 1 3 0 false true false,
      dartBasis3_swap02 R (mazurPerm mazurV04) 1 3 0 true false false,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV46) π_w (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (mCRepEq mazurV46 0 7 0 (mCMin mazurV46 0 0) (mCMin mazurV46 7 0)) 0 3 6 false true false
        (mCRepEq mazurV46 0 0 0 (mCMin mazurV46 0 0) (mCMin mazurV46 0 0))
        (mCMin mazurV46 3 3) (mCMin mazurV46 6 6)
        (mCRepNe mazurV46 3 0 3 0 (mCMin mazurV46 3 3) (mCMin mazurV46 0 0))
        (mCRepNe mazurV46 6 0 6 0 (mCMin mazurV46 6 6) (mCMin mazurV46 0 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV46) π_w (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (mCRepEq mazurV46 0 7 0 (mCMin mazurV46 0 0) (mCMin mazurV46 7 0)) 0 3 6 true false false
        (mCRepEq mazurV46 0 0 0 (mCMin mazurV46 0 0) (mCMin mazurV46 0 0))
        (mCMin mazurV46 3 3) (mCMin mazurV46 6 6)
        (mCRepNe mazurV46 3 0 3 0 (mCMin mazurV46 3 3) (mCMin mazurV46 0 0))
        (mCRepNe mazurV46 6 0 6 0 (mCMin mazurV46 6 6) (mCMin mazurV46 0 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV06) π_w (D.dartA 4) (D.dartB 4) (D.dart_ne 4) _
        (mCRepEq mazurV06 2 6 1 (mCMin mazurV06 2 1) (mCMin mazurV06 6 1)) 1 3 0 false true false
        (mCRepEq mazurV06 1 2 1 (mCMin mazurV06 1 1) (mCMin mazurV06 2 1))
        (mCMin mazurV06 3 3) (mCMin mazurV06 0 0)
        (mCRepNe mazurV06 3 2 3 1 (mCMin mazurV06 3 3) (mCMin mazurV06 2 1))
        (mCRepNe mazurV06 0 2 0 1 (mCMin mazurV06 0 0) (mCMin mazurV06 2 1)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV06) π_w (D.dartA 4) (D.dartB 4) (D.dart_ne 4) _
        (mCRepEq mazurV06 2 6 1 (mCMin mazurV06 2 1) (mCMin mazurV06 6 1)) 1 3 0 true false false
        (mCRepEq mazurV06 1 2 1 (mCMin mazurV06 1 1) (mCMin mazurV06 2 1))
        (mCMin mazurV06 3 3) (mCMin mazurV06 0 0)
        (mCRepNe mazurV06 3 2 3 1 (mCMin mazurV06 3 3) (mCMin mazurV06 2 1))
        (mCRepNe mazurV06 0 2 0 1 (mCMin mazurV06 0 0) (mCMin mazurV06 2 1)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV04) π_w (D.dartA 6) (D.dartB 6) (D.dart_ne 6) _
        (mCRepEq mazurV04 11 13 0 (mCMin mazurV04 11 0) (mCMin mazurV04 13 0)) 0 3 1 false true false
        (mCRepEq mazurV04 0 11 0 (mCMin mazurV04 0 0) (mCMin mazurV04 11 0))
        (mCMin mazurV04 3 3) (mCMin mazurV04 1 1)
        (mCRepNe mazurV04 3 11 3 0 (mCMin mazurV04 3 3) (mCMin mazurV04 11 0))
        (mCRepNe mazurV04 1 11 1 0 (mCMin mazurV04 1 1) (mCMin mazurV04 11 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV04) π_w (D.dartA 6) (D.dartB 6) (D.dart_ne 6) _
        (mCRepEq mazurV04 11 13 0 (mCMin mazurV04 11 0) (mCMin mazurV04 13 0)) 0 3 1 false false true
        (mCRepEq mazurV04 0 11 0 (mCMin mazurV04 0 0) (mCMin mazurV04 11 0))
        (mCMin mazurV04 3 3) (mCMin mazurV04 1 1)
        (mCRepNe mazurV04 3 11 3 0 (mCMin mazurV04 3 3) (mCMin mazurV04 11 0))
        (mCRepNe mazurV04 1 11 1 0 (mCMin mazurV04 1 1) (mCMin mazurV04 11 0)) τ,
      mCRepEq mazurV046 (D.dartA 0) 0 0 (mCMin mazurV046 0 0) (mCMin mazurV046 0 0),
      mCRepEq mazurV046 (D.dartB 0) 1 1 (mCMin mazurV046 7 1) (mCMin mazurV046 1 1),
      mCRepEq mazurV046 (D.dartA 4) 1 1 (mCMin mazurV046 2 1) (mCMin mazurV046 1 1),
      mCRepEq mazurV046 (D.dartB 4) 6 6 (mCMin mazurV046 6 6) (mCMin mazurV046 6 6),
      mCRepEq mazurV046 (D.dartA 6) 6 6 (mCMin mazurV046 11 6) (mCMin mazurV046 6 6),
      mCRepEq mazurV046 (D.dartB 6) 0 0 (mCMin mazurV046 13 0) (mCMin mazurV046 0 0)]
    refine ⟨if (τ (cycleRepOf π_w 0) == true) && (τ (cycleRepOf π_w 6) == false) &&
        (((τ (cycleRepOf π_w 1) == false) && (τ (cycleRepOf π_w 3) == true)) ||
         ((τ (cycleRepOf π_w 1) == true) && (τ (cycleRepOf π_w 3) == false))) then 1 else 0, ?_⟩
    cases τ (cycleRepOf π_w 0) <;>
      cases τ (cycleRepOf π_w 1) <;>
      cases τ (cycleRepOf π_w 3) <;>
      cases τ (cycleRepOf π_w 6) <;>
      (simp [frobeniusComulCoeff]; try ring)

private theorem mazur_d2_at_V045 (R : Type u) [CommRing R] :
    (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurCorkCochain R) :
      DiagramDegObj R mazurLinkDiagram 3) ⟨mazurV045, by rw [cubeWeight_eq_sum7]; rfl⟩ = 0) ∧
    (∀ τ : CycleRep (mazurPerm mazurV045) → Bool,
      ∃ c : R,
        (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurMod2TorsionCochain R) :
          DiagramDegObj R mazurLinkDiagram 3) ⟨mazurV045, by rw [cubeWeight_eq_sum7]; rfl⟩) τ = (2 : R) * c) := by
  let D := mazurLinkDiagram
  let π_w := mazurPerm mazurV045
  obtain ⟨_, _, c45, _, c05, c04⟩ := mazurCork_eval_six R
  obtain ⟨_, _, m45, _, m05, m04⟩ := mazurMod2_eval_six R
  refine ⟨funext (fun (τ : CycleRep π_w → Bool) => ?_), fun τ => ?_⟩
  · have hd := congrFun (mazur_d2_at_three_true R 0 0 (mazurCorkCochain R) ⟨mazurV045, by rw [cubeWeight_eq_sum7]; rfl⟩
      0 4 5 (by decide) (by decide) (by decide) rfl rfl rfl
      (fun i hni => by fin_cases i <;> simp_all [mazurV045])
      mazurV45 mazurV05 mazurV04
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
      (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl)) τ
    rw [hd, c45, c05, c04,
      koszulEdgeSign_eq_one_of_even R mazurV45 0 (by decide),
      koszulEdgeSign_eq_neg_one_of_odd R mazurV05 4 (by decide),
      koszulEdgeSign_eq_one_of_even R mazurV04 5 (by decide)]
    simp only [Pi.add_apply, map_neg, Pi.neg_apply, one_smul, neg_one_smul]
    change _ = (0 : R)
    rw [dartBasis3_swap02 R (mazurPerm mazurV04) 1 3 0 true true false,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV45) π_w (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (mCRepEq mazurV45 0 7 0 (mCMin mazurV45 0 0) (mCMin mazurV45 7 0)) 0 3 6 true true false
        (mCRepEq mazurV45 0 0 0 (mCMin mazurV45 0 0) (mCMin mazurV45 0 0))
        (mCMin mazurV45 3 3) (mCMin mazurV45 6 6)
        (mCRepNe mazurV45 3 0 3 0 (mCMin mazurV45 3 3) (mCMin mazurV45 0 0))
        (mCRepNe mazurV45 6 0 6 0 (mCMin mazurV45 6 6) (mCMin mazurV45 0 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV05) π_w (D.dartA 4) (D.dartB 4) (D.dart_ne 4) _
        (mCRepEq mazurV05 2 6 1 (mCMin mazurV05 2 1) (mCMin mazurV05 6 1)) 1 3 0 true true false
        (mCRepEq mazurV05 1 2 1 (mCMin mazurV05 1 1) (mCMin mazurV05 2 1))
        (mCMin mazurV05 3 3) (mCMin mazurV05 0 0)
        (mCRepNe mazurV05 3 2 3 1 (mCMin mazurV05 3 3) (mCMin mazurV05 2 1))
        (mCRepNe mazurV05 0 2 0 1 (mCMin mazurV05 0 0) (mCMin mazurV05 2 1)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV04) π_w (D.dartA 5) (D.dartB 5) (D.dart_ne 5) _
        (mCRepEq mazurV04 10 12 0 (mCMin mazurV04 10 0) (mCMin mazurV04 12 0)) 0 3 1 false true true
        (mCRepEq mazurV04 0 10 0 (mCMin mazurV04 0 0) (mCMin mazurV04 10 0))
        (mCMin mazurV04 3 3) (mCMin mazurV04 1 1)
        (mCRepNe mazurV04 3 10 3 0 (mCMin mazurV04 3 3) (mCMin mazurV04 10 0))
        (mCRepNe mazurV04 1 10 1 0 (mCMin mazurV04 1 1) (mCMin mazurV04 10 0)) τ,
      mCRepEq mazurV045 (D.dartA 0) 0 0 (mCMin mazurV045 0 0) (mCMin mazurV045 0 0),
      mCRepEq mazurV045 (D.dartB 0) 1 1 (mCMin mazurV045 7 1) (mCMin mazurV045 1 1),
      mCRepEq mazurV045 (D.dartA 4) 1 1 (mCMin mazurV045 2 1) (mCMin mazurV045 1 1),
      mCRepEq mazurV045 (D.dartB 4) 6 6 (mCMin mazurV045 6 6) (mCMin mazurV045 6 6),
      mCRepEq mazurV045 (D.dartA 5) 6 6 (mCMin mazurV045 10 6) (mCMin mazurV045 6 6),
      mCRepEq mazurV045 (D.dartB 5) 0 0 (mCMin mazurV045 12 0) (mCMin mazurV045 0 0)]
    cases τ (cycleRepOf π_w 0) <;>
      cases τ (cycleRepOf π_w 1) <;>
      cases τ (cycleRepOf π_w 3) <;>
      cases τ (cycleRepOf π_w 6) <;>
      simp [frobeniusComulCoeff]
  · have hd := congrFun (mazur_d2_at_three_true R 0 0 (mazurMod2TorsionCochain R) ⟨mazurV045, by rw [cubeWeight_eq_sum7]; rfl⟩
      0 4 5 (by decide) (by decide) (by decide) rfl rfl rfl
      (fun i hni => by fin_cases i <;> simp_all [mazurV045])
      mazurV45 mazurV05 mazurV04
      (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl) (by funext k; fin_cases k <;> rfl)
      (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl) (by rw [cubeWeight_eq_sum7]; rfl)) τ
    rw [hd, m45, m05, m04,
      koszulEdgeSign_eq_one_of_even R mazurV45 0 (by decide),
      koszulEdgeSign_eq_neg_one_of_odd R mazurV05 4 (by decide),
      koszulEdgeSign_eq_one_of_even R mazurV04 5 (by decide)]
    simp only [map_add, Pi.add_apply, Pi.neg_apply, one_smul, neg_one_smul]
    rw [dartBasis3_swap02 R (mazurPerm mazurV04) 1 3 0 false true false,
      dartBasis3_swap02 R (mazurPerm mazurV04) 1 3 0 true false false,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV45) π_w (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (mCRepEq mazurV45 0 7 0 (mCMin mazurV45 0 0) (mCMin mazurV45 7 0)) 0 3 6 false true false
        (mCRepEq mazurV45 0 0 0 (mCMin mazurV45 0 0) (mCMin mazurV45 0 0))
        (mCMin mazurV45 3 3) (mCMin mazurV45 6 6)
        (mCRepNe mazurV45 3 0 3 0 (mCMin mazurV45 3 3) (mCMin mazurV45 0 0))
        (mCRepNe mazurV45 6 0 6 0 (mCMin mazurV45 6 6) (mCMin mazurV45 0 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV45) π_w (D.dartA 0) (D.dartB 0) (D.dart_ne 0) _
        (mCRepEq mazurV45 0 7 0 (mCMin mazurV45 0 0) (mCMin mazurV45 7 0)) 0 3 6 true false false
        (mCRepEq mazurV45 0 0 0 (mCMin mazurV45 0 0) (mCMin mazurV45 0 0))
        (mCMin mazurV45 3 3) (mCMin mazurV45 6 6)
        (mCRepNe mazurV45 3 0 3 0 (mCMin mazurV45 3 3) (mCMin mazurV45 0 0))
        (mCRepNe mazurV45 6 0 6 0 (mCMin mazurV45 6 6) (mCMin mazurV45 0 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV05) π_w (D.dartA 4) (D.dartB 4) (D.dart_ne 4) _
        (mCRepEq mazurV05 2 6 1 (mCMin mazurV05 2 1) (mCMin mazurV05 6 1)) 1 3 0 false true false
        (mCRepEq mazurV05 1 2 1 (mCMin mazurV05 1 1) (mCMin mazurV05 2 1))
        (mCMin mazurV05 3 3) (mCMin mazurV05 0 0)
        (mCRepNe mazurV05 3 2 3 1 (mCMin mazurV05 3 3) (mCMin mazurV05 2 1))
        (mCRepNe mazurV05 0 2 0 1 (mCMin mazurV05 0 0) (mCMin mazurV05 2 1)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV05) π_w (D.dartA 4) (D.dartB 4) (D.dart_ne 4) _
        (mCRepEq mazurV05 2 6 1 (mCMin mazurV05 2 1) (mCMin mazurV05 6 1)) 1 3 0 true false false
        (mCRepEq mazurV05 1 2 1 (mCMin mazurV05 1 1) (mCMin mazurV05 2 1))
        (mCMin mazurV05 3 3) (mCMin mazurV05 0 0)
        (mCRepNe mazurV05 3 2 3 1 (mCMin mazurV05 3 3) (mCMin mazurV05 2 1))
        (mCRepNe mazurV05 0 2 0 1 (mCMin mazurV05 0 0) (mCMin mazurV05 2 1)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV04) π_w (D.dartA 5) (D.dartB 5) (D.dart_ne 5) _
        (mCRepEq mazurV04 10 12 0 (mCMin mazurV04 10 0) (mCMin mazurV04 12 0)) 0 3 1 false true false
        (mCRepEq mazurV04 0 10 0 (mCMin mazurV04 0 0) (mCMin mazurV04 10 0))
        (mCMin mazurV04 3 3) (mCMin mazurV04 1 1)
        (mCRepNe mazurV04 3 10 3 0 (mCMin mazurV04 3 3) (mCMin mazurV04 10 0))
        (mCRepNe mazurV04 1 10 1 0 (mCMin mazurV04 1 1) (mCMin mazurV04 10 0)) τ,
      eval_split_dartBasis3 R 0 0 (mazurPerm mazurV04) π_w (D.dartA 5) (D.dartB 5) (D.dart_ne 5) _
        (mCRepEq mazurV04 10 12 0 (mCMin mazurV04 10 0) (mCMin mazurV04 12 0)) 0 3 1 false false true
        (mCRepEq mazurV04 0 10 0 (mCMin mazurV04 0 0) (mCMin mazurV04 10 0))
        (mCMin mazurV04 3 3) (mCMin mazurV04 1 1)
        (mCRepNe mazurV04 3 10 3 0 (mCMin mazurV04 3 3) (mCMin mazurV04 10 0))
        (mCRepNe mazurV04 1 10 1 0 (mCMin mazurV04 1 1) (mCMin mazurV04 10 0)) τ,
      mCRepEq mazurV045 (D.dartA 0) 0 0 (mCMin mazurV045 0 0) (mCMin mazurV045 0 0),
      mCRepEq mazurV045 (D.dartB 0) 1 1 (mCMin mazurV045 7 1) (mCMin mazurV045 1 1),
      mCRepEq mazurV045 (D.dartA 4) 1 1 (mCMin mazurV045 2 1) (mCMin mazurV045 1 1),
      mCRepEq mazurV045 (D.dartB 4) 6 6 (mCMin mazurV045 6 6) (mCMin mazurV045 6 6),
      mCRepEq mazurV045 (D.dartA 5) 6 6 (mCMin mazurV045 10 6) (mCMin mazurV045 6 6),
      mCRepEq mazurV045 (D.dartB 5) 0 0 (mCMin mazurV045 12 0) (mCMin mazurV045 0 0)]
    refine ⟨if (τ (cycleRepOf π_w 0) == true) && (τ (cycleRepOf π_w 6) == false) &&
        (((τ (cycleRepOf π_w 1) == false) && (τ (cycleRepOf π_w 3) == true)) ||
         ((τ (cycleRepOf π_w 1) == true) && (τ (cycleRepOf π_w 3) == false))) then 1 else 0, ?_⟩
    cases τ (cycleRepOf π_w 0) <;>
      cases τ (cycleRepOf π_w 1) <;>
      cases τ (cycleRepOf π_w 3) <;>
      cases τ (cycleRepOf π_w 6) <;>
      (simp [frobeniusComulCoeff]; try ring)

private theorem mazur_merge123_hyp_A (v : CubeVertex 7) (d₂ : Fin 14)
    (hv : v = mazurV56 ∧ d₂ = 11 ∨ v = mazurV46 ∧ d₂ = 6 ∨ v = mazurV45 ∧ d₂ = 6)
    (i : Fin 7) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    cycleRepOf (mazurPerm v) 0 ≠ cycleRepOf (mazurPerm v) 3 ∧
    cycleRepOf (mazurPerm v) d₂ ≠ cycleRepOf (mazurPerm v) 0 ∧
    cycleRepOf (mazurPerm v) d₂ ≠ cycleRepOf (mazurPerm v) 3 ∧
    ((cycleRepOf (mazurPerm v) 0 = cycleRepOf (mazurPerm v) (mazurLinkDiagram.dartA i) ∧
      cycleRepOf (mazurPerm v) 3 = cycleRepOf (mazurPerm v) (mazurLinkDiagram.dartB i)) ∨
     (cycleRepOf (mazurPerm v) 0 = cycleRepOf (mazurPerm v) (mazurLinkDiagram.dartB i) ∧
      cycleRepOf (mazurPerm v) 3 = cycleRepOf (mazurPerm v) (mazurLinkDiagram.dartA i))) := by
  rcases hv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨mCRepNe mazurV56 0 3 0 3 (mCMin mazurV56 0 0) (mCMin mazurV56 3 3),
      mCRepNe mazurV56 11 0 11 0 (mCMin mazurV56 11 11) (mCMin mazurV56 0 0),
      mCRepNe mazurV56 11 3 11 3 (mCMin mazurV56 11 11) (mCMin mazurV56 3 3), ?_⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inr ⟨mCRepEq mazurV56 0 5 0 (mCMin mazurV56 0 0) (mCMin mazurV56 5 0),
        mCRepEq mazurV56 3 8 3 (mCMin mazurV56 3 3) (mCMin mazurV56 8 3)⟩
    · exact Or.inl ⟨mCRepEq mazurV56 0 1 0 (mCMin mazurV56 0 0) (mCMin mazurV56 1 0),
        mCRepEq mazurV56 3 4 3 (mCMin mazurV56 3 3) (mCMin mazurV56 4 3)⟩
    · exact Or.inr ⟨mCRepEq mazurV56 0 9 0 (mCMin mazurV56 0 0) (mCMin mazurV56 9 0),
        mCRepEq mazurV56 3 3 3 (mCMin mazurV56 3 3) (mCMin mazurV56 3 3)⟩
  · refine ⟨mCRepNe mazurV46 0 3 0 3 (mCMin mazurV46 0 0) (mCMin mazurV46 3 3),
      mCRepNe mazurV46 6 0 6 0 (mCMin mazurV46 6 6) (mCMin mazurV46 0 0),
      mCRepNe mazurV46 6 3 6 3 (mCMin mazurV46 6 6) (mCMin mazurV46 3 3), ?_⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inr ⟨mCRepEq mazurV46 0 5 0 (mCMin mazurV46 0 0) (mCMin mazurV46 5 0),
        mCRepEq mazurV46 3 8 3 (mCMin mazurV46 3 3) (mCMin mazurV46 8 3)⟩
    · exact Or.inl ⟨mCRepEq mazurV46 0 1 0 (mCMin mazurV46 0 0) (mCMin mazurV46 1 0),
        mCRepEq mazurV46 3 4 3 (mCMin mazurV46 3 3) (mCMin mazurV46 4 3)⟩
    · exact Or.inr ⟨mCRepEq mazurV46 0 9 0 (mCMin mazurV46 0 0) (mCMin mazurV46 9 0),
        mCRepEq mazurV46 3 3 3 (mCMin mazurV46 3 3) (mCMin mazurV46 3 3)⟩
  · refine ⟨mCRepNe mazurV45 0 3 0 3 (mCMin mazurV45 0 0) (mCMin mazurV45 3 3),
      mCRepNe mazurV45 6 0 6 0 (mCMin mazurV45 6 6) (mCMin mazurV45 0 0),
      mCRepNe mazurV45 6 3 6 3 (mCMin mazurV45 6 6) (mCMin mazurV45 3 3), ?_⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inr ⟨mCRepEq mazurV45 0 5 0 (mCMin mazurV45 0 0) (mCMin mazurV45 5 0),
        mCRepEq mazurV45 3 8 3 (mCMin mazurV45 3 3) (mCMin mazurV45 8 3)⟩
    · exact Or.inl ⟨mCRepEq mazurV45 0 1 0 (mCMin mazurV45 0 0) (mCMin mazurV45 1 0),
        mCRepEq mazurV45 3 4 3 (mCMin mazurV45 3 3) (mCMin mazurV45 4 3)⟩
    · exact Or.inr ⟨mCRepEq mazurV45 0 9 0 (mCMin mazurV45 0 0) (mCMin mazurV45 9 0),
        mCRepEq mazurV45 3 3 3 (mCMin mazurV45 3 3) (mCMin mazurV45 3 3)⟩

private theorem mazur_merge123_hyp_B (v : CubeVertex 7)
    (hv : v = mazurV06 ∨ v = mazurV05 ∨ v = mazurV04)
    (i : Fin 7) (hi : i = 1 ∨ i = 2 ∨ i = 3) :
    cycleRepOf (mazurPerm v) 1 ≠ cycleRepOf (mazurPerm v) 3 ∧
    cycleRepOf (mazurPerm v) 0 ≠ cycleRepOf (mazurPerm v) 1 ∧
    cycleRepOf (mazurPerm v) 0 ≠ cycleRepOf (mazurPerm v) 3 ∧
    ((cycleRepOf (mazurPerm v) 1 = cycleRepOf (mazurPerm v) (mazurLinkDiagram.dartA i) ∧
      cycleRepOf (mazurPerm v) 3 = cycleRepOf (mazurPerm v) (mazurLinkDiagram.dartB i)) ∨
     (cycleRepOf (mazurPerm v) 1 = cycleRepOf (mazurPerm v) (mazurLinkDiagram.dartB i) ∧
      cycleRepOf (mazurPerm v) 3 = cycleRepOf (mazurPerm v) (mazurLinkDiagram.dartA i))) := by
  rcases hv with rfl | rfl | rfl
  · refine ⟨mCRepNe mazurV06 1 3 1 3 (mCMin mazurV06 1 1) (mCMin mazurV06 3 3),
      mCRepNe mazurV06 0 1 0 1 (mCMin mazurV06 0 0) (mCMin mazurV06 1 1),
      mCRepNe mazurV06 0 3 0 3 (mCMin mazurV06 0 0) (mCMin mazurV06 3 3), ?_⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inr ⟨mCRepEq mazurV06 1 5 1 (mCMin mazurV06 1 1) (mCMin mazurV06 5 1),
        mCRepEq mazurV06 3 8 3 (mCMin mazurV06 3 3) (mCMin mazurV06 8 3)⟩
    · exact Or.inl ⟨mCRepEq mazurV06 1 1 1 (mCMin mazurV06 1 1) (mCMin mazurV06 1 1),
        mCRepEq mazurV06 3 4 3 (mCMin mazurV06 3 3) (mCMin mazurV06 4 3)⟩
    · exact Or.inr ⟨mCRepEq mazurV06 1 9 1 (mCMin mazurV06 1 1) (mCMin mazurV06 9 1),
        mCRepEq mazurV06 3 3 3 (mCMin mazurV06 3 3) (mCMin mazurV06 3 3)⟩
  · refine ⟨mCRepNe mazurV05 1 3 1 3 (mCMin mazurV05 1 1) (mCMin mazurV05 3 3),
      mCRepNe mazurV05 0 1 0 1 (mCMin mazurV05 0 0) (mCMin mazurV05 1 1),
      mCRepNe mazurV05 0 3 0 3 (mCMin mazurV05 0 0) (mCMin mazurV05 3 3), ?_⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inr ⟨mCRepEq mazurV05 1 5 1 (mCMin mazurV05 1 1) (mCMin mazurV05 5 1),
        mCRepEq mazurV05 3 8 3 (mCMin mazurV05 3 3) (mCMin mazurV05 8 3)⟩
    · exact Or.inl ⟨mCRepEq mazurV05 1 1 1 (mCMin mazurV05 1 1) (mCMin mazurV05 1 1),
        mCRepEq mazurV05 3 4 3 (mCMin mazurV05 3 3) (mCMin mazurV05 4 3)⟩
    · exact Or.inr ⟨mCRepEq mazurV05 1 9 1 (mCMin mazurV05 1 1) (mCMin mazurV05 9 1),
        mCRepEq mazurV05 3 3 3 (mCMin mazurV05 3 3) (mCMin mazurV05 3 3)⟩
  · refine ⟨mCRepNe mazurV04 1 3 1 3 (mCMin mazurV04 1 1) (mCMin mazurV04 3 3),
      mCRepNe mazurV04 0 1 0 1 (mCMin mazurV04 0 0) (mCMin mazurV04 1 1),
      mCRepNe mazurV04 0 3 0 3 (mCMin mazurV04 0 0) (mCMin mazurV04 3 3), ?_⟩
    rcases hi with rfl | rfl | rfl
    · exact Or.inr ⟨mCRepEq mazurV04 1 5 1 (mCMin mazurV04 1 1) (mCMin mazurV04 5 1),
        mCRepEq mazurV04 3 8 3 (mCMin mazurV04 3 3) (mCMin mazurV04 8 3)⟩
    · exact Or.inl ⟨mCRepEq mazurV04 1 1 1 (mCMin mazurV04 1 1) (mCMin mazurV04 1 1),
        mCRepEq mazurV04 3 4 3 (mCMin mazurV04 3 3) (mCMin mazurV04 4 3)⟩
    · exact Or.inr ⟨mCRepEq mazurV04 1 9 1 (mCMin mazurV04 1 1) (mCMin mazurV04 9 1),
        mCRepEq mazurV04 3 3 3 (mCMin mazurV04 3 3) (mCMin mazurV04 3 3)⟩

private theorem mazur_no123_forces_i123 {w : CubeVertex 7}
    (h123 : w 1 = true ∨ w 2 = true ∨ w 3 = true) {i : Fin 7} {v₀ : CubeVertex 7}
    (hu : Function.update w i false = v₀)
    (h1 : v₀ 1 = false) (h2 : v₀ 2 = false) (h3 : v₀ 3 = false) :
    i = 1 ∨ i = 2 ∨ i = 3 := by
  rw [← hu] at h1 h2 h3
  fin_cases i
  · simp at h1 h2 h3; rcases h123 with h | h | h <;> simp [h] at h1 h2 h3
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · simp at h1 h2 h3; rcases h123 with h | h | h <;> simp [h] at h1 h2 h3
  · simp at h1 h2 h3; rcases h123 with h | h | h <;> simp [h] at h1 h2 h3
  · simp at h1 h2 h3; rcases h123 with h | h | h <;> simp [h] at h1 h2 h3

private theorem sum_eq_two_mul_of_forall {R : Type u} [CommRing R] {α : Type*}
    (s : Finset α) (f : α → R) (hf : ∀ a ∈ s, ∃ c : R, f a = (2 : R) * c) :
    ∃ c : R, (∑ a ∈ s, f a) = (2 : R) * c := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, by simp⟩
  | cons a s ha ih =>
    obtain ⟨ca, hca⟩ := hf a (Finset.mem_cons_self a s)
    obtain ⟨cs, hcs⟩ := ih (fun b hb => hf b (Finset.mem_cons_of_mem hb))
    exact ⟨ca + cs, by rw [Finset.sum_cons, hca, hcs]; ring⟩

private theorem list_mem_or_forall_ne {n k : ℕ}
    (L : List { v : CubeVertex n // cubeWeight v = k }) (u : CubeVertex n) :
    (∃ v₀ ∈ L, u = v₀.1) ∨ (∀ v₀ ∈ L, u ≠ v₀.1) := by
  induction L with
  | nil => exact Or.inr (fun _ h => nomatch h)
  | cons v₀ tl ih =>
    by_cases heq : u = v₀.1
    · exact Or.inl ⟨v₀, List.mem_cons_self, heq⟩
    · rcases ih with ⟨v₁, hm, he₁⟩ | hall
      · exact Or.inl ⟨v₁, List.mem_cons_of_mem _ hm, he₁⟩
      · exact Or.inr (fun v₁ hm => by
          rcases List.mem_cons.mp hm with rfl | htl
          · exact heq
          · exact hall v₁ htl)

private theorem d_eq_zero_via_concrete_list (R : Type u) [CommRing R] {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (h t : R) (k : ℕ)
    (z : DiagramDegObj R D k) (w : { v : CubeVertex n // cubeWeight v = k + 1 })
    (S : List { v : CubeVertex n // cubeWeight v = k })
    (hout : ∀ u : { v : CubeVertex n // cubeWeight v = k }, (∀ v₀ ∈ S, u.1 ≠ v₀.1) → z u = 0)
    (honS : ∀ v₀ ∈ S, ∀ (i : Fin n), w.1 i = true → Function.update w.1 i false = v₀.1 →
      ∀ (π2 : Equiv.Perm (Fin m)) (hs : π2 = smoothedPerm D v₀.1 * Equiv.swap (D.dartA i) (D.dartB i)),
        (permSwapValidSaddle (smoothedPerm D v₀.1) π2 (D.dartA i) (D.dartB i) (D.dart_ne i) hs).toPlanarSaddleEdge.eval
          h t (z v₀) = 0) :
    ((D.toNatCochainComplex R h t).d k z : DiagramDegObj R D (k + 1)) w = 0 := by
  rw [diagramToNatComplex_d_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hwi : w.1 i = true
  · rw [dite_eq_left hwi]
    by_cases hv : cubeWeight (Function.update w.1 i false) = k
    · rw [dite_eq_left hv]
      rcases list_mem_or_forall_ne S (Function.update w.1 i false) with ⟨v₀, hmem, hu⟩ | hall
      · have hz : z ⟨Function.update w.1 i false, hv⟩ =
            castPermState (congrArg (smoothedPerm D) hu).symm (z v₀) := by
          funext σ; exact diagramDegObj_congr_eval D z hu _ _ (fun _ _ _ => rfl)
        have hs₀ : smoothedPerm D w.1 = smoothedPerm D v₀.1 * Equiv.swap (D.dartA i) (D.dartB i) := by
          have hs := smoothedPerm_step D w.1 i hwi; rwa [hu] at hs
        rw [hz, eval_permSwap_cast h t (congrArg (smoothedPerm D) hu) _ _ (D.dart_ne i) _ hs₀,
          honS v₀ hmem i hwi hu (smoothedPerm D w.1) hs₀, smul_zero]; rfl
      · rw [hout ⟨Function.update w.1 i false, hv⟩ hall, map_zero, smul_zero]; rfl
    · rw [dite_eq_right hv, map_zero, smul_zero]; rfl
  · rw [dite_eq_right hwi]; rfl

private theorem d_eq_two_mul_via_concrete_list (R : Type u) [CommRing R] {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (h t : R) (k : ℕ)
    (z : DiagramDegObj R D k) (w : { v : CubeVertex n // cubeWeight v = k + 1 })
    (S : List { v : CubeVertex n // cubeWeight v = k })
    (hout : ∀ u : { v : CubeVertex n // cubeWeight v = k }, (∀ v₀ ∈ S, u.1 ≠ v₀.1) → z u = 0)
    (honS : ∀ v₀ ∈ S, ∀ (i : Fin n), w.1 i = true → Function.update w.1 i false = v₀.1 →
      ∀ (π2 : Equiv.Perm (Fin m)) (hs : π2 = smoothedPerm D v₀.1 * Equiv.swap (D.dartA i) (D.dartB i))
        (τ : CycleRep π2 → Bool),
        ∃ c : R,
          ((permSwapValidSaddle (smoothedPerm D v₀.1) π2 (D.dartA i) (D.dartB i) (D.dart_ne i) hs).toPlanarSaddleEdge.eval
            h t (z v₀)) τ = (2 : R) * c)
    (τ : CycleRep (smoothedPerm D w.1) → Bool) :
    ∃ c : R, (((D.toNatCochainComplex R h t).d k z : DiagramDegObj R D (k + 1)) w) τ = (2 : R) * c := by
  have hd := congrFun (diagramToNatComplex_d_apply D h t k z w) τ
  rw [Finset.sum_apply] at hd
  refine Exists.imp (fun c hc => hd.trans hc) (sum_eq_two_mul_of_forall Finset.univ _ (fun i _ => ?_))
  by_cases hwi : w.1 i = true
  · rw [dite_eq_left hwi]
    by_cases hv : cubeWeight (Function.update w.1 i false) = k
    · rw [dite_eq_left hv]
      rcases list_mem_or_forall_ne S (Function.update w.1 i false) with ⟨v₀, hmem, hu⟩ | hall
      · have hz : z ⟨Function.update w.1 i false, hv⟩ =
            castPermState (congrArg (smoothedPerm D) hu).symm (z v₀) := by
          funext σ; exact diagramDegObj_congr_eval D z hu _ _ (fun _ _ _ => rfl)
        have hs₀ : smoothedPerm D w.1 = smoothedPerm D v₀.1 * Equiv.swap (D.dartA i) (D.dartB i) := by
          have hs := smoothedPerm_step D w.1 i hwi; rwa [hu] at hs
        rw [hz, eval_permSwap_cast h t (congrArg (smoothedPerm D) hu) _ _ (D.dart_ne i) _ hs₀]
        obtain ⟨c₀, hc₀⟩ := honS v₀ hmem i hwi hu (smoothedPerm D w.1) hs₀ τ
        refine ⟨koszulEdgeSign R (Function.update w.1 i false) i * c₀, ?_⟩
        dsimp only [Pi.smul_apply, smul_eq_mul]; rw [hc₀]; ring
      · exact ⟨0, by rw [hout ⟨Function.update w.1 i false, hv⟩ hall, map_zero, smul_zero]; simp⟩
    · exact ⟨0, by rw [dite_eq_right hv, map_zero, smul_zero]; simp⟩
  · exact ⟨0, by rw [dite_eq_right hwi]; simp⟩

private def mazurSixSupportList : List { v : CubeVertex 7 // cubeWeight v = 2 } :=
  [⟨mazurV56, by rw [cubeWeight_eq_sum7]; rfl⟩,
   ⟨mazurV46, by rw [cubeWeight_eq_sum7]; rfl⟩,
   ⟨mazurV45, by rw [cubeWeight_eq_sum7]; rfl⟩,
   ⟨mazurV06, by rw [cubeWeight_eq_sum7]; rfl⟩,
   ⟨mazurV05, by rw [cubeWeight_eq_sum7]; rfl⟩,
   ⟨mazurV04, by rw [cubeWeight_eq_sum7]; rfl⟩]

private theorem mazur_merge123_on_sixList (R : Type u) [CommRing R]
    (w : { v : CubeVertex 7 // cubeWeight v = 3 })
    (h123 : w.1 1 = true ∨ w.1 2 = true ∨ w.1 3 = true)
    (v₀ : { v : CubeVertex 7 // cubeWeight v = 2 }) (hmem : v₀ ∈ mazurSixSupportList)
    (i : Fin 7) (_hwi : w.1 i = true) (hu : Function.update w.1 i false = v₀.1)
    (π2 : Equiv.Perm (Fin 14))
    (hs : π2 = smoothedPerm mazurLinkDiagram v₀.1 * Equiv.swap (mazurLinkDiagram.dartA i) (mazurLinkDiagram.dartB i)) :
    (permSwapValidSaddle (smoothedPerm mazurLinkDiagram v₀.1) π2
      (mazurLinkDiagram.dartA i) (mazurLinkDiagram.dartB i) (mazurLinkDiagram.dart_ne i) hs).toPlanarSaddleEdge.eval
      (0 : R) (0 : R) (mazurCorkCochain R v₀) = 0 ∧
    (∀ τ : CycleRep π2 → Bool,
      ∃ c : R,
        ((permSwapValidSaddle (smoothedPerm mazurLinkDiagram v₀.1) π2
          (mazurLinkDiagram.dartA i) (mazurLinkDiagram.dartB i) (mazurLinkDiagram.dart_ne i) hs).toPlanarSaddleEdge.eval
          (0 : R) (0 : R) (mazurMod2TorsionCochain R v₀)) τ = (2 : R) * c) := by
  obtain ⟨c56, c46, c45, c06, c05, c04⟩ := mazurCork_eval_six R
  obtain ⟨m56, m46, m45, m06, m05, m04⟩ := mazurMod2_eval_six R
  dsimp only [mazurSixSupportList] at hmem
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hm := mazur_merge123_hyp_A mazurV56 11 (Or.inl ⟨rfl, rfl⟩) i (mazur_no123_forces_i123 h123 hu rfl rfl rfl)
    refine ⟨?_, fun τ => ?_⟩
    · rw [c56, map_neg, eval_merge_XX_dartBasis3_zero R (smoothedPerm mazurLinkDiagram mazurV56) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 0 3 11 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2, neg_zero]
    · rw [m56, eval_merge_sym1X_dartBasis3_eq_two_smul R (smoothedPerm mazurLinkDiagram mazurV56) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 0 3 11 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
      exact ⟨_, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hm := mazur_merge123_hyp_A mazurV46 6 (Or.inr (Or.inl ⟨rfl, rfl⟩)) i (mazur_no123_forces_i123 h123 hu rfl rfl rfl)
    refine ⟨?_, fun τ => ?_⟩
    · rw [c46, map_neg, eval_merge_XX_dartBasis3_zero R (smoothedPerm mazurLinkDiagram mazurV46) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 0 3 6 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2, neg_zero]
    · rw [m46, eval_merge_sym1X_dartBasis3_eq_two_smul R (smoothedPerm mazurLinkDiagram mazurV46) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 0 3 6 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
      exact ⟨_, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hm := mazur_merge123_hyp_A mazurV45 6 (Or.inr (Or.inr ⟨rfl, rfl⟩)) i (mazur_no123_forces_i123 h123 hu rfl rfl rfl)
    refine ⟨?_, fun τ => ?_⟩
    · rw [c45, map_neg, eval_merge_XX_dartBasis3_zero R (smoothedPerm mazurLinkDiagram mazurV45) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 0 3 6 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2, neg_zero]
    · rw [m45, eval_merge_sym1X_dartBasis3_eq_two_smul R (smoothedPerm mazurLinkDiagram mazurV45) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 0 3 6 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
      exact ⟨_, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hm := mazur_merge123_hyp_B mazurV06 (Or.inl rfl) i (mazur_no123_forces_i123 h123 hu rfl rfl rfl)
    refine ⟨?_, fun τ => ?_⟩
    · rw [c06, eval_merge_XX_dartBasis3_zero R (smoothedPerm mazurLinkDiagram mazurV06) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 1 3 0 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
    · rw [m06, eval_merge_sym1X_dartBasis3_eq_two_smul R (smoothedPerm mazurLinkDiagram mazurV06) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 1 3 0 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
      exact ⟨_, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hm := mazur_merge123_hyp_B mazurV05 (Or.inr (Or.inl rfl)) i (mazur_no123_forces_i123 h123 hu rfl rfl rfl)
    refine ⟨?_, fun τ => ?_⟩
    · rw [c05, eval_merge_XX_dartBasis3_zero R (smoothedPerm mazurLinkDiagram mazurV05) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 1 3 0 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
    · rw [m05, eval_merge_sym1X_dartBasis3_eq_two_smul R (smoothedPerm mazurLinkDiagram mazurV05) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 1 3 0 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
      exact ⟨_, rfl⟩
  rcases List.mem_cons.mp hmem with rfl | hmem
  · have hm := mazur_merge123_hyp_B mazurV04 (Or.inr (Or.inr rfl)) i (mazur_no123_forces_i123 h123 hu rfl rfl rfl)
    refine ⟨?_, fun τ => ?_⟩
    · rw [c04, eval_merge_XX_dartBasis3_zero R (smoothedPerm mazurLinkDiagram mazurV04) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 1 3 0 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
    · rw [m04, eval_merge_sym1X_dartBasis3_eq_two_smul R (smoothedPerm mazurLinkDiagram mazurV04) π2
        _ _ (mazurLinkDiagram.dart_ne i) hs 1 3 0 false hm.1 hm.2.1 hm.2.2.1 hm.2.2.2]
      exact ⟨_, rfl⟩
  · exact nomatch hmem

private theorem mazurCork_and_Mod2_d2_all (R : Type u) [CommRing R]
    (w : { v : CubeVertex 7 // cubeWeight v = 3 }) :
    (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurCorkCochain R) :
      DiagramDegObj R mazurLinkDiagram 3) w = 0) ∧
    (∀ τ : CycleRep (mazurPerm w.1) → Bool,
      ∃ c : R,
        (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurMod2TorsionCochain R) :
          DiagramDegObj R mazurLinkDiagram 3) w) τ = (2 : R) * c) := by
  have hout_extract : ∀ (u : { v : CubeVertex 7 // cubeWeight v = 2 }),
      (∀ v₀ ∈ mazurSixSupportList, u.1 ≠ v₀.1) →
        u.1 ≠ mazurV56 ∧ u.1 ≠ mazurV46 ∧ u.1 ≠ mazurV45 ∧
        u.1 ≠ mazurV06 ∧ u.1 ≠ mazurV05 ∧ u.1 ≠ mazurV04 := fun u hall =>
    ⟨hall _ List.mem_cons_self,
     hall _ (List.mem_cons_of_mem _ List.mem_cons_self),
     hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
     hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))),
     hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))),
     hall _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))))⟩
  by_cases h123 : w.1 1 = true ∨ w.1 2 = true ∨ w.1 3 = true
  · refine ⟨d_eq_zero_via_concrete_list R mazurLinkDiagram 0 0 2 (mazurCorkCochain R) w mazurSixSupportList
        (fun u hall => by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hout_extract u hall
          exact mazurCorkCochain_eq_zero_of_ne R u h1 h2 h3 h4 h5 h6)
        (fun v₀ hmem i hwi hu π2 hs => (mazur_merge123_on_sixList R w h123 v₀ hmem i hwi hu π2 hs).1),
      d_eq_two_mul_via_concrete_list R mazurLinkDiagram 0 0 2 (mazurMod2TorsionCochain R) w mazurSixSupportList
        (fun u hall => by
          obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hout_extract u hall
          exact mazurMod2TorsionCochain_eq_zero_of_ne R u h1 h2 h3 h4 h5 h6)
        (fun v₀ hmem i hwi hu π2 hs τ => (mazur_merge123_on_sixList R w h123 v₀ hmem i hwi hu π2 hs).2 τ)⟩
  · have hf1 : w.1 1 = false := Bool.eq_false_iff.mpr (fun h => h123 (Or.inl h))
    have hf2 : w.1 2 = false := Bool.eq_false_iff.mpr (fun h => h123 (Or.inr (Or.inl h)))
    have hf3 : w.1 3 = false := Bool.eq_false_iff.mpr (fun h => h123 (Or.inr (Or.inr h)))
    rcases mazur_w3_no123_classification w.1 w.2 hf1 hf2 hf3 with hw056 | hw046 | hw045 | hw456
    · have hsub : w = ⟨mazurV056, by rw [cubeWeight_eq_sum7]; rfl⟩ := Subtype.ext hw056
      subst hsub; exact mazur_d2_at_V056 R
    · have hsub : w = ⟨mazurV046, by rw [cubeWeight_eq_sum7]; rfl⟩ := Subtype.ext hw046
      subst hsub; exact mazur_d2_at_V046 R
    · have hsub : w = ⟨mazurV045, by rw [cubeWeight_eq_sum7]; rfl⟩ := Subtype.ext hw045
      subst hsub; exact mazur_d2_at_V045 R
    · have hsub : w = mazurSubV456 := Subtype.ext hw456
      subst hsub
      refine ⟨funext (fun (τ : CycleRep (mazurPerm mazurV456) → Bool) => ?_), fun τ => ⟨_, mazurMod2_d2_at_V456 R τ⟩⟩
      have hev := mazurCorkCochain_d2_at_V456 R 0 0 τ
      rw [hev]; simp; rfl

/-- At undeformed Khovanov `(0, 0)`, `mazurCorkCochain R` is a `2`-cocycle over *every* `CommRing R`. -/
theorem mazurCorkCochain_mem_ker_d2_undeformed (R : Type u) [CommRing R] :
    (mazurCorkCochain R : (mazurLinkDiagram.toNatCochainComplex R 0 0).obj 2) ∈
      LinearMap.ker ((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2) := by
  change ((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurCorkCochain R) :
    DiagramDegObj R mazurLinkDiagram 3) = 0
  funext w; exact (mazurCork_and_Mod2_d2_all R w).1

/-- Over *every* `CommRing R`, `d²_(0,0) (mazurMod2TorsionCochain R)` is a `(2 : R)`-multiple
evaluating to `(2 : R)` at `[4, 5, 6]` `(X₀ X₃ 1₆ 1₁₁)`. -/
theorem mazurMod2TorsionCochain_d2_eq_two_smul (R : Type u) [CommRing R] :
    (∃ b : DiagramDegObj R mazurLinkDiagram 3,
      ((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurMod2TorsionCochain R) :
        DiagramDegObj R mazurLinkDiagram 3) = (2 : R) • b) ∧
    (((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurMod2TorsionCochain R) :
      DiagramDegObj R mazurLinkDiagram 3) mazurSubV456)
      (mazurV456State true true false false) = (2 : R) := by
  refine ⟨⟨fun w τ => Classical.choose ((mazurCork_and_Mod2_d2_all R w).2 τ), ?_⟩, ?_⟩
  · funext w τ
    exact Classical.choose_spec ((mazurCork_and_Mod2_d2_all R w).2 τ)
  · have hev := mazurMod2_d2_at_V456 R (mazurV456State true true false false)
    dsimp at hev; rw [hev]
    have hm0 : (cycleRepOf (mazurPerm mazurV456) 0).1 = 0 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV456) 0 0 (by decide) (by decide)
    have hm3 : (cycleRepOf (mazurPerm mazurV456) 3).1 = 3 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV456) 3 3 (by decide) (by decide)
    have hm6 : (cycleRepOf (mazurPerm mazurV456) 6).1 = 6 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV456) 6 6 (by decide) (by decide)
    have hm11 : (cycleRepOf (mazurPerm mazurV456) 11).1 = 11 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV456) 11 11 (by decide) (by decide)
    have hs0 : mazurV456State true true false false (cycleRepOf (mazurPerm mazurV456) 0) = true := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 0).1 = k at hm0 ⊢; subst hm0; rfl
    have hs3 : mazurV456State true true false false (cycleRepOf (mazurPerm mazurV456) 3) = true := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 3).1 = k at hm3 ⊢; subst hm3; rfl
    have hs6 : mazurV456State true true false false (cycleRepOf (mazurPerm mazurV456) 6) = false := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 6).1 = k at hm6 ⊢; subst hm6; rfl
    have hs11 : mazurV456State true true false false (cycleRepOf (mazurPerm mazurV456) 11) = false := by
      unfold mazurV456State; generalize (cycleRepOf (mazurPerm mazurV456) 11).1 = k at hm11 ⊢; subst hm11; rfl
    rw [hs0, hs3, hs6, hs11]; simp

theorem mazurMod2TorsionCochain_not_cocycle_of_two_ne_zero (R : Type u) [CommRing R]
    (h2 : (2 : R) ≠ 0) :
    (mazurMod2TorsionCochain R : (mazurLinkDiagram.toNatCochainComplex R 0 0).obj 2) ∉
      LinearMap.ker ((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2) := by
  intro hmem
  have hz : ((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurMod2TorsionCochain R) :
      DiagramDegObj R mazurLinkDiagram 3) = 0 := hmem
  have hev := (mazurMod2TorsionCochain_d2_eq_two_smul R).2
  rw [hz] at hev; exact h2 hev.symm

theorem mazurMod2TorsionCochain_mem_ker_d2_of_two_eq_zero (R : Type u) [CommRing R]
    (h2 : (2 : R) = 0) :
    (mazurMod2TorsionCochain R : (mazurLinkDiagram.toNatCochainComplex R 0 0).obj 2) ∈
      LinearMap.ker ((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2) := by
  change ((mazurLinkDiagram.toNatCochainComplex R 0 0).d 2 (mazurMod2TorsionCochain R) :
    DiagramDegObj R mazurLinkDiagram 3) = 0
  obtain ⟨b, hb⟩ := (mazurMod2TorsionCochain_d2_eq_two_smul R).1
  rw [hb, h2, zero_smul]; rfl

/-! ## Section 5: Diagonal `I₄` Pairing, Undeformed Split `R³`, & Char-`2` Split `R⁴` on `ZH 0` -/

theorem mazur_four_cocycles_pairing_matrix (R : Type u) [CommRing R] :
    mazurSeifertFunc R false (mazurCorkCochain R) = 0 ∧
    mazurSeifertFunc R true (mazurCorkCochain R) = 0 ∧
    mazurSeifertFunc R false (mazurMod2TorsionCochain R) = 0 ∧
    mazurSeifertFunc R true (mazurMod2TorsionCochain R) = 0 ∧
    mazurCorkFunc R (mazurSeifertCocycle0 R) = 0 ∧
    mazurCorkFunc R (mazurSeifertCocycle1 R) = 0 ∧
    mazurCorkFunc R (mazurCorkCochain R) = 1 ∧
    mazurCorkFunc R (mazurMod2TorsionCochain R) = 0 ∧
    mazurMod2Func R (mazurSeifertCocycle0 R) = 0 ∧
    mazurMod2Func R (mazurSeifertCocycle1 R) = 0 ∧
    mazurMod2Func R (mazurCorkCochain R) = 0 ∧
    mazurMod2Func R (mazurMod2TorsionCochain R) = 1 := by
  have hcs0 : mazurCorkCochain R mazurSeifertSubVertex = 0 :=
    mazurCorkCochain_eq_zero_of_ne R mazurSeifertSubVertex (vNe 1) (vNe 1) (vNe 1) (vNe 1) (vNe 1) (vNe 1)
  have hms0 : mazurMod2TorsionCochain R mazurSeifertSubVertex = 0 :=
    mazurMod2TorsionCochain_eq_zero_of_ne R mazurSeifertSubVertex (vNe 1) (vNe 1) (vNe 1) (vNe 1) (vNe 1) (vNe 1)
  have hs0_56 : mazurSeifertCocycle0 R mazurSubV56 = 0 :=
    diagramSingleVertexCochain_at_ne R mazurLinkDiagram mazurSeifertVertex _ mazurSubV56 (vNe 1)
  have hs1_56 : mazurSeifertCocycle1 R mazurSubV56 = 0 :=
    diagramSingleVertexCochain_at_ne R mazurLinkDiagram mazurSeifertVertex _ mazurSubV56 (vNe 1)
  have hc56 := (mazurCork_eval_six R).1
  have hm56 := (mazurMod2_eval_six R).1
  have hr0 : (cycleRepOf (mazurPerm mazurV56) 0).1 = 0 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV56) 0 0 (by decide) (by decide)
  have hr3 : (cycleRepOf (mazurPerm mazurV56) 3).1 = 3 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV56) 3 3 (by decide) (by decide)
  have hr11 : (cycleRepOf (mazurPerm mazurV56) 11).1 = 11 := cycleRepOf_val_eq_of_iter (mazurPerm mazurV56) 11 11 (by decide) (by decide)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp [mazurSeifertFunc]; rw [hcs0]; simp
  · dsimp [mazurSeifertFunc]; rw [hcs0]; simp
  · dsimp [mazurSeifertFunc]; rw [hms0]; simp
  · dsimp [mazurSeifertFunc]; rw [hms0]; simp
  · dsimp [mazurCorkFunc]; rw [hs0_56]; simp
  · dsimp [mazurCorkFunc]; rw [hs1_56]; simp
  · have eval_st : ∀ b0 b11 : Bool,
        mazurV56State b0 true b11 (cycleRepOf (mazurPerm mazurV56) 0) = b0 ∧
        mazurV56State b0 true b11 (cycleRepOf (mazurPerm mazurV56) 3) = true ∧
        mazurV56State b0 true b11 (cycleRepOf (mazurPerm mazurV56) 11) = b11 := by
      intro b0 b11
      refine ⟨?_, ?_, ?_⟩
      · unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 0).1 = k at hr0 ⊢; subst hr0; rfl
      · unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 3).1 = k at hr3 ⊢; subst hr3; rfl
      · unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 11).1 = k at hr11 ⊢; subst hr11; rfl
    dsimp only [mazurCorkFunc, LinearMap.coe_mk, AddHom.coe_mk]; rw [hc56]
    dsimp only [Pi.neg_apply, dartBasis3]
    rw [(eval_st false true).1, (eval_st false true).2.1, (eval_st false true).2.2,
        (eval_st true false).1, (eval_st true false).2.1, (eval_st true false).2.2]
    norm_num
  · have eval_st : ∀ b0 b11 : Bool,
        mazurV56State b0 true b11 (cycleRepOf (mazurPerm mazurV56) 0) = b0 ∧
        mazurV56State b0 true b11 (cycleRepOf (mazurPerm mazurV56) 3) = true ∧
        mazurV56State b0 true b11 (cycleRepOf (mazurPerm mazurV56) 11) = b11 := by
      intro b0 b11
      refine ⟨?_, ?_, ?_⟩
      · unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 0).1 = k at hr0 ⊢; subst hr0; rfl
      · unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 3).1 = k at hr3 ⊢; subst hr3; rfl
      · unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 11).1 = k at hr11 ⊢; subst hr11; rfl
    dsimp only [mazurCorkFunc, LinearMap.coe_mk, AddHom.coe_mk]; rw [hm56]
    dsimp only [Pi.add_apply, dartBasis3]
    rw [(eval_st false true).1, (eval_st false true).2.1, (eval_st false true).2.2,
        (eval_st true false).1, (eval_st true false).2.1, (eval_st true false).2.2]
    norm_num
  · dsimp [mazurMod2Func]; rw [hs0_56]; rfl
  · dsimp [mazurMod2Func]; rw [hs1_56]; rfl
  · have s0 : mazurV56State false true false (cycleRepOf (mazurPerm mazurV56) 0) = false := by
      unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 0).1 = k at hr0 ⊢; subst hr0; rfl
    have s3 : mazurV56State false true false (cycleRepOf (mazurPerm mazurV56) 3) = true := by
      unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 3).1 = k at hr3 ⊢; subst hr3; rfl
    have s11 : mazurV56State false true false (cycleRepOf (mazurPerm mazurV56) 11) = false := by
      unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 11).1 = k at hr11 ⊢; subst hr11; rfl
    dsimp only [mazurMod2Func, LinearMap.coe_mk, AddHom.coe_mk]; rw [hc56]
    dsimp only [Pi.neg_apply, dartBasis3]; rw [s0, s3, s11]; norm_num
  · have s0 : mazurV56State false true false (cycleRepOf (mazurPerm mazurV56) 0) = false := by
      unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 0).1 = k at hr0 ⊢; subst hr0; rfl
    have s3 : mazurV56State false true false (cycleRepOf (mazurPerm mazurV56) 3) = true := by
      unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 3).1 = k at hr3 ⊢; subst hr3; rfl
    have s11 : mazurV56State false true false (cycleRepOf (mazurPerm mazurV56) 11) = false := by
      unfold mazurV56State; generalize (cycleRepOf (mazurPerm mazurV56) 11).1 = k at hr11 ⊢; subst hr11; rfl
    dsimp only [mazurMod2Func, LinearMap.coe_mk, AddHom.coe_mk]; rw [hm56]
    dsimp only [Pi.add_apply, dartBasis3]; rw [s0, s3, s11]; norm_num

/-- Induced cork functional `H²_raw(mazurLinkDiagram; R, h, t) →ₗ[R] R`. -/
noncomputable def mazurNatH2CorkProj (R : Type u) [CommRing R] (h t : R) :
    (mazurLinkDiagram.toNatCochainComplex R h t).natH 2 →ₗ[R] R :=
  let C := mazurLinkDiagram.toNatCochainComplex R h t
  let fc : C.obj 2 →ₗ[R] R :=
    { toFun := mazurCorkFunc R
      map_add' := (mazurCorkFunc R).map_add'
      map_smul' := (mazurCorkFunc R).map_smul' }
  (C.coboundarySubmodule 2).liftQ (fc.comp (LinearMap.ker (C.d 2)).subtype)
    (fun z hz => by
      obtain ⟨y, hy⟩ := Submodule.mem_comap.mp hz
      change mazurCorkFunc R ((LinearMap.ker (C.d 2)).subtype z) = 0
      rw [← hy]; exact mazurCorkFunc_vanishes_on_d1 R h t y)

/-- Induced undeformed mod-`2` functional `H²_raw(mazurLinkDiagram; R, 0, 0) →ₗ[R] R`. -/
noncomputable def mazurNatH2Mod2Proj (R : Type u) [CommRing R] :
    (mazurLinkDiagram.toNatCochainComplex R 0 0).natH 2 →ₗ[R] R :=
  let C := mazurLinkDiagram.toNatCochainComplex R 0 0
  let fm : C.obj 2 →ₗ[R] R :=
    { toFun := mazurMod2Func R
      map_add' := (mazurMod2Func R).map_add'
      map_smul' := (mazurMod2Func R).map_smul' }
  (C.coboundarySubmodule 2).liftQ (fm.comp (LinearMap.ker (C.d 2)).subtype)
    (fun z hz => by
      obtain ⟨y, hy⟩ := Submodule.mem_comap.mp hz
      change mazurMod2Func R ((LinearMap.ker (C.d 2)).subtype z) = 0
      rw [← hy]; exact mazurMod2Func_vanishes_on_d1_undeformed R y)

/-- Undeformed `(0, 0)` cork cohomology class in `ZH 0(mazurLinkDiagram)`. -/
noncomputable def mazurZHZeroCorkClass (R : Type u) [CommRing R] (f : ℤ) :
    (geometricMazurWindingThree12Diagram f).writheZeroCohomology R 0 0 :=
  (mazurWritheZeroEquivNatH2 R 0 0 f).symm
    (Submodule.Quotient.mk ⟨mazurCorkCochain R, mazurCorkCochain_mem_ker_d2_undeformed R⟩)

/-- Universal undeformed `(0, 0)` division-free `R`-linear projection `ZH 0(mazurLinkDiagram) →ₗ[R] (Fin 3 → R)`. -/
noncomputable def mazurZHZeroUndeformedSplit3Proj (R : Type u) [CommRing R] (f : ℤ) :
    (geometricMazurWindingThree12Diagram f).writheZeroCohomology R 0 0 →ₗ[R] (Fin 3 → R) :=
  LinearMap.pi
    ![(LinearMap.proj 0).comp (mazurZHZeroSplitProj R 0 0 f),
      (LinearMap.proj 1).comp (mazurZHZeroSplitProj R 0 0 f),
      (mazurNatH2CorkProj R 0 0).comp (mazurWritheZeroEquivNatH2 R 0 0 f).toLinearMap]

/-- Universal undeformed `(0, 0)` division-free `R`-linear section `(Fin 3 → R) →ₗ[R] ZH 0(mazurLinkDiagram)`. -/
noncomputable def mazurZHZeroUndeformedSplit3Sec (R : Type u) [CommRing R] (f : ℤ) :
    (Fin 3 → R) →ₗ[R] (geometricMazurWindingThree12Diagram f).writheZeroCohomology R 0 0 :=
  { toFun := fun v =>
      v 0 • mazurZHZeroClass0 R 0 0 f +
      v 1 • mazurZHZeroClass1 R 0 0 f +
      v 2 • mazurZHZeroCorkClass R f
    map_add' := fun u v => by simp [add_smul]; abel
    map_smul' := fun r v => by simp [smul_add, mul_smul] }

private theorem mazurZHZeroSplitProj_eval_classes (R : Type u) [CommRing R] (f : ℤ) :
    mazurZHZeroSplitProj R 0 0 f (mazurZHZeroClass0 R 0 0 f) = ![1, 0] ∧
    mazurZHZeroSplitProj R 0 0 f (mazurZHZeroClass1 R 0 0 f) = ![0, 1] ∧
    mazurZHZeroSplitProj R 0 0 f (mazurZHZeroCorkClass R f) = ![0, 0] ∧
    mazurNatH2CorkProj R 0 0 (mazurWritheZeroEquivNatH2 R 0 0 f (mazurZHZeroClass0 R 0 0 f)) = 0 ∧
    mazurNatH2CorkProj R 0 0 (mazurWritheZeroEquivNatH2 R 0 0 f (mazurZHZeroClass1 R 0 0 f)) = 0 ∧
    mazurNatH2CorkProj R 0 0 (mazurWritheZeroEquivNatH2 R 0 0 f (mazurZHZeroCorkClass R f)) = 1 := by
  obtain ⟨h0c, h1c, _, _, hc0, hc1, hcc, _, _, _, _, _⟩ := mazur_four_cocycles_pairing_matrix R
  refine ⟨LinearMap.congr_fun (mazurZHZeroSplitProj_comp_sec R 0 0 f) ![1, 0],
          LinearMap.congr_fun (mazurZHZeroSplitProj_comp_sec R 0 0 f) ![0, 1],
          ?_, ?_, ?_, ?_⟩
  · funext j; fin_cases j
    · dsimp [mazurZHZeroSplitProj, mazurZHZeroCorkClass, mazurNatH2SplitProj]
      rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]; exact h0c
    · dsimp [mazurZHZeroSplitProj, mazurZHZeroCorkClass, mazurNatH2SplitProj]
      rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]; exact h1c
  · dsimp [mazurZHZeroClass0, mazurZHZeroSplitSec, mazurNatH2SplitSec]
    rw [LinearEquiv.apply_symm_apply, one_smul, zero_smul, add_zero]
    dsimp [mazurNatH2CorkProj]; exact hc0
  · dsimp [mazurZHZeroClass1, mazurZHZeroSplitSec, mazurNatH2SplitSec]
    rw [LinearEquiv.apply_symm_apply, zero_smul, one_smul, zero_add]
    dsimp [mazurNatH2CorkProj]; exact hc1
  · dsimp [mazurZHZeroCorkClass, mazurNatH2CorkProj]
    rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]; exact hcc

theorem mazurZHZeroUndeformedSplit3Proj_comp_sec (R : Type u) [CommRing R] (f : ℤ) :
    (mazurZHZeroUndeformedSplit3Proj R f).comp (mazurZHZeroUndeformedSplit3Sec R f) = LinearMap.id := by
  obtain ⟨p0, p1, pc, c0, c1, cc⟩ := mazurZHZeroSplitProj_eval_classes R f
  apply LinearMap.ext; intro v; funext i
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  change mazurZHZeroUndeformedSplit3Proj R f
    (v 0 • mazurZHZeroClass0 R 0 0 f + v 1 • mazurZHZeroClass1 R 0 0 f + v 2 • mazurZHZeroCorkClass R f) i = v i
  rw [map_add, map_add, map_smul, map_smul, map_smul]
  fin_cases i
  · simp [mazurZHZeroUndeformedSplit3Proj, p0, p1, pc]
  · simp [mazurZHZeroUndeformedSplit3Proj, p0, p1, pc]
  · simp [mazurZHZeroUndeformedSplit3Proj, c0, c1, cc]

theorem mazur_ZHZero_undeformed_triple_linearIndependent
    (R : Type u) [CommRing R] [Nontrivial R] (f : ℤ) :
    LinearIndependent R
      ![mazurZHZeroClass0 R 0 0 f, mazurZHZeroClass1 R 0 0 f, mazurZHZeroCorkClass R f] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsec : mazurZHZeroUndeformedSplit3Sec R f g = ∑ i : Fin 3,
      g i • ![mazurZHZeroClass0 R 0 0 f, mazurZHZeroClass1 R 0 0 f, mazurZHZeroCorkClass R f] i := by
    rw [Fin.sum_univ_three]; rfl
  have hp := congrArg (mazurZHZeroUndeformedSplit3Proj R f) (hsec.trans hg)
  change ((mazurZHZeroUndeformedSplit3Proj R f).comp (mazurZHZeroUndeformedSplit3Sec R f)) g = _ at hp
  rw [mazurZHZeroUndeformedSplit3Proj_comp_sec R f, LinearMap.id_apply, map_zero] at hp
  exact fun i => congrFun hp i

theorem mazur_ZHZero_undeformed_three_le_finrank
    (k : Type u) [Field k] (f : ℤ) :
    3 ≤ Module.finrank k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k 0 0) := by
  have : Module.Finite k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k 0 0) :=
    Module.Finite.equiv (mazurWritheZeroEquivNatH2 k 0 0 f).symm
  have hli := mazur_ZHZero_undeformed_triple_linearIndependent k f
  simpa using hli.fintype_card_le_finrank

/-- Characteristic-`2` (`(2 : R) = 0`) fourth cohomology class in `ZH 0(mazurLinkDiagram; R, 0, 0)`. -/
noncomputable def mazurZHZeroCharTwoMod2Class (R : Type u) [CommRing R] (h2 : (2 : R) = 0) (f : ℤ) :
    (geometricMazurWindingThree12Diagram f).writheZeroCohomology R 0 0 :=
  (mazurWritheZeroEquivNatH2 R 0 0 f).symm
    (Submodule.Quotient.mk
      ⟨mazurMod2TorsionCochain R, mazurMod2TorsionCochain_mem_ker_d2_of_two_eq_zero R h2⟩)

noncomputable def mazurZHZeroCharTwoSplit4Proj (R : Type u) [CommRing R] (f : ℤ) :
    (geometricMazurWindingThree12Diagram f).writheZeroCohomology R 0 0 →ₗ[R] (Fin 4 → R) :=
  LinearMap.pi
    ![(LinearMap.proj 0).comp (mazurZHZeroSplitProj R 0 0 f),
      (LinearMap.proj 1).comp (mazurZHZeroSplitProj R 0 0 f),
      (mazurNatH2CorkProj R 0 0).comp (mazurWritheZeroEquivNatH2 R 0 0 f).toLinearMap,
      (mazurNatH2Mod2Proj R).comp (mazurWritheZeroEquivNatH2 R 0 0 f).toLinearMap]

noncomputable def mazurZHZeroCharTwoSplit4Sec (R : Type u) [CommRing R] (h2 : (2 : R) = 0) (f : ℤ) :
    (Fin 4 → R) →ₗ[R] (geometricMazurWindingThree12Diagram f).writheZeroCohomology R 0 0 :=
  { toFun := fun v =>
      v 0 • mazurZHZeroClass0 R 0 0 f +
      v 1 • mazurZHZeroClass1 R 0 0 f +
      v 2 • mazurZHZeroCorkClass R f +
      v 3 • mazurZHZeroCharTwoMod2Class R h2 f
    map_add' := fun u v => by simp [add_smul]; abel
    map_smul' := fun r v => by simp [smul_add, mul_smul] }

theorem mazurZHZeroCharTwoSplit4Proj_comp_sec (R : Type u) [CommRing R] (h2 : (2 : R) = 0) (f : ℤ) :
    (mazurZHZeroCharTwoSplit4Proj R f).comp (mazurZHZeroCharTwoSplit4Sec R h2 f) = LinearMap.id := by
  obtain ⟨p0, p1, pc, c0, c1, cc⟩ := mazurZHZeroSplitProj_eval_classes R f
  obtain ⟨_, _, h0m, h1m, _, _, _, hcm, hm0, hm1, hmc, hmm⟩ := mazur_four_cocycles_pairing_matrix R
  have pm : mazurZHZeroSplitProj R 0 0 f (mazurZHZeroCharTwoMod2Class R h2 f) = ![0, 0] := by
    funext j; fin_cases j
    · dsimp [mazurZHZeroSplitProj, mazurZHZeroCharTwoMod2Class, mazurNatH2SplitProj]
      rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]; exact h0m
    · dsimp [mazurZHZeroSplitProj, mazurZHZeroCharTwoMod2Class, mazurNatH2SplitProj]
      rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]; exact h1m
  have cm : mazurNatH2CorkProj R 0 0
      (mazurWritheZeroEquivNatH2 R 0 0 f (mazurZHZeroCharTwoMod2Class R h2 f)) = 0 := by
    dsimp [mazurZHZeroCharTwoMod2Class, mazurNatH2CorkProj]
    rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]; exact hcm
  have m0 : mazurNatH2Mod2Proj R
      (mazurWritheZeroEquivNatH2 R 0 0 f (mazurZHZeroClass0 R 0 0 f)) = 0 := by
    dsimp [mazurZHZeroClass0, mazurZHZeroSplitSec, mazurNatH2SplitSec]
    rw [LinearEquiv.apply_symm_apply, one_smul, zero_smul, add_zero]
    dsimp [mazurNatH2Mod2Proj]; exact hm0
  have m1 : mazurNatH2Mod2Proj R
      (mazurWritheZeroEquivNatH2 R 0 0 f (mazurZHZeroClass1 R 0 0 f)) = 0 := by
    dsimp [mazurZHZeroClass1, mazurZHZeroSplitSec, mazurNatH2SplitSec]
    rw [LinearEquiv.apply_symm_apply, zero_smul, one_smul, zero_add]
    dsimp [mazurNatH2Mod2Proj]; exact hm1
  have mc : mazurNatH2Mod2Proj R
      (mazurWritheZeroEquivNatH2 R 0 0 f (mazurZHZeroCorkClass R f)) = 0 := by
    dsimp [mazurZHZeroCorkClass, mazurNatH2Mod2Proj]
    rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]; exact hmc
  have mm : mazurNatH2Mod2Proj R
      (mazurWritheZeroEquivNatH2 R 0 0 f (mazurZHZeroCharTwoMod2Class R h2 f)) = 1 := by
    dsimp [mazurZHZeroCharTwoMod2Class, mazurNatH2Mod2Proj]
    rw [LinearEquiv.apply_symm_apply, Submodule.liftQ_apply]; exact hmm
  apply LinearMap.ext; intro v; funext i
  rw [LinearMap.comp_apply, LinearMap.id_apply]
  change mazurZHZeroCharTwoSplit4Proj R f
    (v 0 • mazurZHZeroClass0 R 0 0 f + v 1 • mazurZHZeroClass1 R 0 0 f +
     v 2 • mazurZHZeroCorkClass R f + v 3 • mazurZHZeroCharTwoMod2Class R h2 f) i = v i
  rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  fin_cases i
  · simp [mazurZHZeroCharTwoSplit4Proj, p0, p1, pc, pm]
  · simp [mazurZHZeroCharTwoSplit4Proj, p0, p1, pc, pm]
  · simp [mazurZHZeroCharTwoSplit4Proj, c0, c1, cc, cm]
  · simp [mazurZHZeroCharTwoSplit4Proj, m0, m1, mc, mm]

theorem mazur_ZHZero_charTwo_quadruple_linearIndependent
    (R : Type u) [CommRing R] [Nontrivial R] (h2 : (2 : R) = 0) (f : ℤ) :
    LinearIndependent R
      ![mazurZHZeroClass0 R 0 0 f, mazurZHZeroClass1 R 0 0 f,
        mazurZHZeroCorkClass R f, mazurZHZeroCharTwoMod2Class R h2 f] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsec : mazurZHZeroCharTwoSplit4Sec R h2 f g = ∑ i : Fin 4,
      g i • ![mazurZHZeroClass0 R 0 0 f, mazurZHZeroClass1 R 0 0 f,
        mazurZHZeroCorkClass R f, mazurZHZeroCharTwoMod2Class R h2 f] i := by
    rw [Fin.sum_univ_four]; rfl
  have hp := congrArg (mazurZHZeroCharTwoSplit4Proj R f) (hsec.trans hg)
  change ((mazurZHZeroCharTwoSplit4Proj R f).comp (mazurZHZeroCharTwoSplit4Sec R h2 f)) g = _ at hp
  rw [mazurZHZeroCharTwoSplit4Proj_comp_sec R h2 f, LinearMap.id_apply, map_zero] at hp
  exact fun i => congrFun hp i

theorem mazur_ZHZero_charTwo_four_le_finrank
    (k : Type u) [Field k] (h2 : (2 : k) = 0) (f : ℤ) :
    4 ≤ Module.finrank k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k 0 0) := by
  have : Module.Finite k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k 0 0) :=
    Module.Finite.equiv (mazurWritheZeroEquivNatH2 k 0 0 f).symm
  have hli := mazur_ZHZero_charTwo_quadruple_linearIndependent k h2 f
  simpa using hli.fintype_card_le_finrank

end TruthMines.SmoothPoincare4D
