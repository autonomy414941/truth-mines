/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.WritheZeroEvaluationAndLassoBridge

/-!
# Pillar XXVI-A — Canonical Seifert Resolution Vertex & Universal Split `R²` in `ZH 0(mazurLinkDiagram)`

Computes the canonical oriented / Seifert resolution subspace inside writhe-normalized degree-`0`
Khovanov / Bar-Natan / Lee cohomology `ZH 0` (`= H²_raw`, since `negCount = 2`) of the `7`-crossing
`14`-dart planar **Mazur cork link diagram** `mazurLinkDiagram` (`L7a3`,
`geometricMazurWindingThree12Diagram f`):

1. **Canonical Seifert / Lee Resolution Vertex (`mazurSeifertVertex`)**:
   - At `mazurSeifertVertex = ![false, true, false, true, false, false, false]` (`w = 2`, smoothing
     precisely the `2` negative crossings `{1, 3}` of `mazurStrandOrientation`), the `14` darts
     decompose into `3` Seifert circles `c₀ = (0 1 2 10 11)`, `c₁ = (3 7 13 12 6 5 4)`, `c₂ = (8 9)`.
   - All `5` outgoing positive crossings `{0, 2, 4, 5, 6}` merge `c₀` with `c₁` (leaving `c₂` as
     spectator), while both incoming negative crossings `{1, 3}` split into `(c₁, c₂)` (leaving
     `c₀` as spectator).
2. **Universal Division-Free Split `R²` Retraction (`mazurZHZeroSplitProj_comp_sec`)**:
   - Because multiplication kills `X_{c₀} - X_{c₁}` and comultiplication into `(c₁, c₂)` is
     cocommutative over **every** commutative ring `R` and **all** `(h, t) ∈ R × R`, the two
     `(h, t)`-independent Seifert `2`-cocycles `mazurSeifertCocycle0` (`(X₀ - X₃) ⊗ 1₈`) and
     `mazurSeifertCocycle1` (`(X₀ - X₃) ⊗ X₈`) pair to the exact `2 × 2` identity matrix `I₂` against
     the two `(c₁, c₂)`-antisymmetric `1`-coboundary-annihilating functionals `mazurSeifertFunc false`
     and `mazurSeifertFunc true`.
   - Lifts across `orientedZHEquiv_natH` and `writheZeroCohomologyEquiv` to construct a division-free
     split `R`-linear retraction `(geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t ↠ R²`
     over *every* commutative ring `R` and *all* `(h, t) ∈ R × R`, certifying
     `LinearIndependent R ![mazurZHZeroClass0 R h t f, mazurZHZeroClass1 R h t f]` (`[Nontrivial R]`)
     and `2 ≤ Module.finrank k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k h t)`
     over every field `k` (discharging `seedClass0`, `seedClass1`, and `seedPair_linearIndependent`
     of `WritheZeroDotted12Bridge` unconditionally on `geometricMazurWindingThree12Diagram f`).
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

open scoped BigOperators

universe u

/-! ## Section 1: Decidable Cycle-Representative Helpers & Single-Vertex `2`-Cochains -/

theorem cycleMin_self_of_iter {m : ℕ} (π : Equiv.Perm (Fin m)) (c : Fin m)
    (hc : ∀ k ∈ List.range (m + 1), c ≤ iterApply π k c) : cycleMin π c = c :=
  (cycleMin_eq_self_iff_forall_range π c).mpr hc

theorem cycleRepOf_eq_of_any_iter {m : ℕ} (π : Equiv.Perm (Fin m)) (a b : Fin m)
    (hany : (List.range m).any (fun k => iterApply π k a == b) = true) :
    cycleRepOf π a = cycleRepOf π b := by
  obtain ⟨k, hk, hkb⟩ := List.any_eq_true.mp hany
  have hkm : k < m := List.mem_range.mp hk
  have hab : iterApply π k a = b := eq_of_beq hkb
  have hmem : b ∈ permOrbit π a :=
    Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_lt hkm), hab⟩
  exact (cycleRepOf_eq_iff π a b).mpr ((permOrbit_eq_iff_mem π b a).mpr hmem).symm

theorem cycleRepOf_eq_rep_of_any_iter {m : ℕ} (π : Equiv.Perm (Fin m)) (a : Fin m)
    (r : CycleRep π)
    (hany : (List.range m).any (fun k => iterApply π k r.1 == a) = true) :
    cycleRepOf π a = r :=
  (cycleRepOf_eq_of_any_iter π r.1 a hany).symm.trans (Subtype.ext r.2)

theorem eval_permSwap_cast {R : Type u} [CommRing R] (h t : R) {m : ℕ}
    {P₀ P₁ P' : Equiv.Perm (Fin m)} (e : P₁ = P₀) (da db : Fin m) (hdab : da ≠ db)
    (hs₁ : P' = P₁ * Equiv.swap da db) (hs₀ : P' = P₀ * Equiv.swap da db)
    (g : MultiCircleState R (CycleRep P₀)) :
    (permSwapValidSaddle P₁ P' da db hdab hs₁).toPlanarSaddleEdge.eval h t (castPermState e.symm g) =
      (permSwapValidSaddle P₀ P' da db hdab hs₀).toPlanarSaddleEdge.eval h t g := by
  subst e; rfl

/-- Single-vertex `k`-cochain on a planar checkerboard diagram `D`, supported at `v₀` (`cubeWeight v₀ = k`). -/
noncomputable def diagramSingleVertexCochain (R : Type u) [CommRing R]
    {n m k : ℕ} (D : CheckerboardLinkDiagram n m) (v₀ : CubeVertex n)
    (state₀ : MultiCircleState R (CycleRep (smoothedPerm D v₀))) :
    DiagramDegObj R D k :=
  fun w =>
    if h : w.1 = v₀ then
      castPermState (congrArg (smoothedPerm D) h.symm) state₀
    else 0

theorem diagramSingleVertexCochain_at_self (R : Type u) [CommRing R]
    {n m k : ℕ} (D : CheckerboardLinkDiagram n m) (v₀ : CubeVertex n) (hv₀ : cubeWeight v₀ = k)
    (state₀ : MultiCircleState R (CycleRep (smoothedPerm D v₀))) :
    diagramSingleVertexCochain R D v₀ state₀ ⟨v₀, hv₀⟩ = state₀ := by
  dsimp [diagramSingleVertexCochain]
  rw [dite_eq_left rfl]
  rfl

theorem diagramSingleVertexCochain_at_ne (R : Type u) [CommRing R]
    {n m k : ℕ} (D : CheckerboardLinkDiagram n m) (v₀ : CubeVertex n)
    (state₀ : MultiCircleState R (CycleRep (smoothedPerm D v₀)))
    (w : { v : CubeVertex n // cubeWeight v = k }) (hne : w.1 ≠ v₀) :
    diagramSingleVertexCochain R D v₀ state₀ w = 0 := by
  dsimp [diagramSingleVertexCochain]
  rw [dite_eq_right hne]

/-! ## Section 2: Canonical Seifert Resolution Vertex `[1, 3]` of `mazurLinkDiagram` -/

/-- Canonical Seifert / Lee resolution vertex `v_seifert = ![false, true, false, true, false, false, false]`
of `mazurStrandOrientation`, smoothing precisely the `2` negative crossings `1` and `3`. -/
def mazurSeifertVertex : CubeVertex 7 :=
  ![false, true, false, true, false, false, false]

abbrev mazurSeifertSubVertex : { v : CubeVertex 7 // cubeWeight v = 2 } :=
  ⟨mazurSeifertVertex, by decide⟩

/-- `mazurSeifertVertex` is the exact oriented resolution `i ↦ !derivedIsPositive i` of
`mazurStrandOrientation` (`cubeWeight = 2 = negCount`). -/
theorem mazurSeifertVertex_eq_negCrossings :
    (∀ i : Fin 7, mazurSeifertVertex i = !mazurStrandOrientation.derivedIsPositive i) ∧
    cubeWeight mazurSeifertVertex = 2 := by
  decide

noncomputable def mazurSeifertRep0 : CycleRep (smoothedPerm mazurLinkDiagram mazurSeifertVertex) :=
  ⟨0, cycleMin_self_of_iter _ 0 (by decide)⟩

noncomputable def mazurSeifertRep3 : CycleRep (smoothedPerm mazurLinkDiagram mazurSeifertVertex) :=
  ⟨3, cycleMin_self_of_iter _ 3 (by decide)⟩

noncomputable def mazurSeifertRep8 : CycleRep (smoothedPerm mazurLinkDiagram mazurSeifertVertex) :=
  ⟨8, cycleMin_self_of_iter _ 8 (by decide)⟩

private theorem mazurSeifert_rep_aux (x : Fin 14)
    (hle : ∀ k ∈ List.range 15,
      x ≤ iterApply (smoothedPerm mazurLinkDiagram mazurSeifertVertex) k x) :
    x = 0 ∨ x = 3 ∨ x = 8 := by
  revert hle; fin_cases x <;> decide

theorem mazurSeifert_cycleRep_trichotomy
    (c : CycleRep (smoothedPerm mazurLinkDiagram mazurSeifertVertex)) :
    c = mazurSeifertRep0 ∨ c = mazurSeifertRep3 ∨ c = mazurSeifertRep8 := by
  rcases mazurSeifert_rep_aux c.1 ((cycleMin_eq_self_iff_forall_range _ c.1).mp c.2) with
    h0 | h3 | h8
  · exact Or.inl (Subtype.ext h0)
  · exact Or.inr (Or.inl (Subtype.ext h3))
  · exact Or.inr (Or.inr (Subtype.ext h8))

/-- `3`-circle state assignment `(b₀, b₃, b₈)` on `mazurSeifertVertex` (`false = 1`, `true = X`). -/
def mazurSeifertState (b₀ b₃ b₈ : Bool) :
    CycleRep (smoothedPerm mazurLinkDiagram mazurSeifertVertex) → Bool :=
  fun c => if c.1 = 0 then b₀ else if c.1 = 3 then b₃ else b₈

@[simp]
theorem mazurSeifertState_eval (b₀ b₃ b₈ : Bool) :
    mazurSeifertState b₀ b₃ b₈ mazurSeifertRep0 = b₀ ∧
    mazurSeifertState b₀ b₃ b₈ mazurSeifertRep3 = b₃ ∧
    mazurSeifertState b₀ b₃ b₈ mazurSeifertRep8 = b₈ :=
  ⟨rfl, rfl, rfl⟩

/-- Basis vector `e_{(b₀, b₃, b₈)}` in `MultiCircleState R (CycleRep (smoothedPerm D mazurSeifertVertex))`. -/
noncomputable def mazurSeifertBasis (R : Type u) [CommRing R] (b₀ b₃ b₈ : Bool) :
    MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurSeifertVertex)) :=
  fun σ =>
    if (σ mazurSeifertRep0 == b₀) && (σ mazurSeifertRep3 == b₃) && (σ mazurSeifertRep8 == b₈) then
      1
    else 0

/-- Antisymmetric Seifert state `(X₀ - X₃) ⊗ (b₈ ? X₈ : 1₈)` at `mazurSeifertVertex`. -/
noncomputable def mazurSeifertAntisymState (R : Type u) [CommRing R] (b₈ : Bool) :
    MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram mazurSeifertVertex)) :=
  mazurSeifertBasis R true false b₈ - mazurSeifertBasis R false true b₈

/-- Seifert `2`-cocycle `ω₀ = (X₀ - X₃) ⊗ 1₈` (`b₈ = false`) / `ω₁ = (X₀ - X₃) ⊗ X₈` (`b₈ = true`). -/
noncomputable def mazurSeifertCocycle (R : Type u) [CommRing R] (b₈ : Bool) :
    DiagramDegObj R mazurLinkDiagram 2 :=
  diagramSingleVertexCochain R mazurLinkDiagram mazurSeifertVertex (mazurSeifertAntisymState R b₈)

noncomputable abbrev mazurSeifertCocycle0 (R : Type u) [CommRing R] :
    DiagramDegObj R mazurLinkDiagram 2 :=
  mazurSeifertCocycle R false

noncomputable abbrev mazurSeifertCocycle1 (R : Type u) [CommRing R] :
    DiagramDegObj R mazurLinkDiagram 2 :=
  mazurSeifertCocycle R true

/-! ## Section 3: Universal `d² = 0` Cocycle & `d¹`-Annihilating Functional Proofs on `[1, 3]` -/

private theorem mazurSeifertRep_pairwise_ne :
    mazurSeifertRep0 ≠ mazurSeifertRep3 ∧
    mazurSeifertRep0 ≠ mazurSeifertRep8 ∧
    mazurSeifertRep3 ≠ mazurSeifertRep8 := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩
  · exact absurd (congrArg Subtype.val h) (by decide)
  · exact absurd (congrArg Subtype.val h) (by decide)
  · exact absurd (congrArg Subtype.val h) (by decide)

private theorem mazurSeifert_outgoing_merge_annihilates
    (R : Type u) [CommRing R] (h t : R) (b₈ : Bool)
    (i : Fin 7) (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 6)
    (π_w : Equiv.Perm (Fin 14))
    (hs : π_w = smoothedPerm mazurLinkDiagram mazurSeifertVertex *
      Equiv.swap (mazurLinkDiagram.dartA i) (mazurLinkDiagram.dartB i)) :
    (permSwapValidSaddle (smoothedPerm mazurLinkDiagram mazurSeifertVertex) π_w
      (mazurLinkDiagram.dartA i) (mazurLinkDiagram.dartB i)
      (mazurLinkDiagram.dart_ne i) hs).toPlanarSaddleEdge.eval h t
      (mazurSeifertAntisymState R b₈) = 0 := by
  let D := mazurLinkDiagram
  let π₀ := smoothedPerm D mazurSeifertVertex
  have hA : cycleRepOf π₀ (D.dartA i) = mazurSeifertRep0 := by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      exact cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep0 (by decide)
  have hB : cycleRepOf π₀ (D.dartB i) = mazurSeifertRep3 := by
    rcases hi with rfl | rfl | rfl | rfl | rfl <;>
      exact cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep3 (by decide)
  have hne : cycleRepOf π₀ (D.dartA i) ≠ cycleRepOf π₀ (D.dartB i) := by
    rw [hA, hB]; exact mazurSeifertRep_pairwise_ne.1
  rw [(permSwapEdge_sameSaddle_merge π₀ π_w (D.dartA i) (D.dartB i) (D.dart_ne i) hs hne
        mazurSeifertRep0 mazurSeifertRep3 (cycleRepOf π_w (D.dartA i))
        (Or.inl ⟨hA.symm, hB.symm⟩) rfl).eval_eq h t]
  funext τ
  dsimp only [PlanarSaddleEdge.eval, multiCircleMerge_apply, boolSum,
    mazurSeifertAntisymState, mazurSeifertBasis, Pi.sub_apply, Pi.zero_apply]
  have hne03 := mazurSeifertRep_pairwise_ne.1
  have hne80 := mazurSeifertRep_pairwise_ne.2.1.symm
  have hne83 := mazurSeifertRep_pairwise_ne.2.2.symm
  have hl0 : ∀ b₁ b₂ : Bool,
      liftMergeState (cycleFwd π₀ π_w) mazurSeifertRep0 mazurSeifertRep3 τ b₁ b₂
        mazurSeifertRep0 = b₁ := fun _ _ => by simp [liftMergeState]
  have hl3 : ∀ b₁ b₂ : Bool,
      liftMergeState (cycleFwd π₀ π_w) mazurSeifertRep0 mazurSeifertRep3 τ b₁ b₂
        mazurSeifertRep3 = b₂ := fun _ _ => by simp [liftMergeState, hne03.symm]
  have hl8 : ∀ b₁ b₂ : Bool,
      liftMergeState (cycleFwd π₀ π_w) mazurSeifertRep0 mazurSeifertRep3 τ b₁ b₂
        mazurSeifertRep8 = τ (cycleFwd π₀ π_w mazurSeifertRep8) :=
    fun _ _ => by simp [liftMergeState, hne80, hne83]
  simp only [hl0, hl3, hl8]
  cases τ (cycleFwd π₀ π_w mazurSeifertRep8) <;>
    cases b₈ <;>
    cases τ (cycleRepOf π_w (D.dartA i)) <;>
    simp [frobeniusMulCoeff]

/-- Both `mazurSeifertCocycle0` and `mazurSeifertCocycle1` are universal `2`-cocycles (`d² ω = 0`)
on the `7`-crossing `128`-vertex Mazur hypercube over *every* commutative ring `R` and `(h, t) ∈ R²`. -/
theorem mazurSeifertCocycle_mem_ker_d2 (R : Type u) [CommRing R] (h t : R) (b₈ : Bool) :
    (mazurSeifertCocycle R b₈ : (mazurLinkDiagram.toNatCochainComplex R h t).obj 2) ∈
      LinearMap.ker ((mazurLinkDiagram.toNatCochainComplex R h t).d 2) := by
  let D := mazurLinkDiagram
  change ((D.toNatCochainComplex R h t).d 2 (mazurSeifertCocycle R b₈) : DiagramDegObj R D 3) = 0
  funext w
  rw [diagramToNatComplex_d_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases hwi : w.1 i = true
  · rw [dite_eq_left hwi]
    by_cases hv : cubeWeight (Function.update w.1 i false) = 2
    · rw [dite_eq_left hv]
      by_cases heq : Function.update w.1 i false = mazurSeifertVertex
      · have hsf : mazurSeifertVertex i = false := by
          rw [← heq, Function.update_self]
        have hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
          fin_cases i
          · exact Or.inl rfl
          · exact absurd hsf (by decide)
          · exact Or.inr (Or.inl rfl)
          · exact absurd hsf (by decide)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
          · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
        have hc : mazurSeifertCocycle R b₈ ⟨Function.update w.1 i false, hv⟩ =
            castPermState (congrArg (smoothedPerm D) heq.symm) (mazurSeifertAntisymState R b₈) := by
          dsimp [mazurSeifertCocycle, diagramSingleVertexCochain]
          rw [dite_eq_left heq]
        have hs₀ : smoothedPerm D w.1 =
            smoothedPerm D mazurSeifertVertex * Equiv.swap (D.dartA i) (D.dartB i) := by
          have hs := smoothedPerm_step D w.1 i hwi
          rwa [heq] at hs
        rw [hc, eval_permSwap_cast h t (congrArg (smoothedPerm D) heq)
          (D.dartA i) (D.dartB i) (D.dart_ne i) _ hs₀,
          mazurSeifert_outgoing_merge_annihilates R h t b₈ i hi (smoothedPerm D w.1) hs₀,
          smul_zero]; rfl
      · have hc0 : mazurSeifertCocycle R b₈ ⟨Function.update w.1 i false, hv⟩ = 0 :=
          diagramSingleVertexCochain_at_ne R D mazurSeifertVertex _ _ heq
        rw [hc0, map_zero, smul_zero]; rfl
    · rw [dite_eq_right hv, map_zero, smul_zero]; rfl
  · rw [dite_eq_right hwi]; rfl

/-- `(c₁, c₂)`-antisymmetric linear functional `π_{b₀}` on `C²(mazurLinkDiagram)` evaluating
`x(v_seifert)(b₀, false, true) - x(v_seifert)(b₀, true, false)`. -/
noncomputable def mazurSeifertFunc (R : Type u) [CommRing R] (b₀ : Bool) :
    DiagramDegObj R mazurLinkDiagram 2 →ₗ[R] R where
  toFun x :=
    x mazurSeifertSubVertex (mazurSeifertState b₀ false true) -
      x mazurSeifertSubVertex (mazurSeifertState b₀ true false)
  map_add' x y := by dsimp; ring
  map_smul' r x := by dsimp; ring

private def mazurW1V1 : CubeVertex 7 :=
  ![false, false, false, true, false, false, false]

private def mazurW1V3 : CubeVertex 7 :=
  ![false, true, false, false, false, false, false]

private theorem mazurW1_rep03_aux (v : CubeVertex 7)
    (hv : v = mazurW1V1 ∨ v = mazurW1V3)
    (x : Fin 14)
    (hle : ∀ k ∈ List.range 15, x ≤ iterApply (smoothedPerm mazurLinkDiagram v) k x) :
    x = 0 ∨ x = 3 := by
  rcases hv with rfl | rfl <;> (revert hle; fin_cases x <;> decide)

private theorem mazurW1_rep03 {v : CubeVertex 7}
    (hv : v = mazurW1V1 ∨ v = mazurW1V3)
    (c : CycleRep (smoothedPerm mazurLinkDiagram v)) :
    c.1 = 0 ∨ c.1 = 3 :=
  mazurW1_rep03_aux v hv c.1 ((cycleMin_eq_self_iff_forall_range _ c.1).mp c.2)

/-- Both `mazurSeifertFunc false` and `mazurSeifertFunc true` vanish identically on `im(d¹)` over
*every* commutative ring `R` and *all* `(h, t) ∈ R × R` by cocommutativity of `Δ` into `(c₁, c₂)`. -/
theorem mazurSeifertFunc_vanishes_on_d1 (R : Type u) [CommRing R] (h t : R) (b₀ : Bool)
    (y : DiagramDegObj R mazurLinkDiagram 1) :
    mazurSeifertFunc R b₀ ((mazurLinkDiagram.toNatCochainComplex R h t).d 1 y) = 0 := by
  have hu1 : Function.update mazurSeifertVertex 1 false = mazurW1V1 := by
    funext k; fin_cases k <;> rfl
  have hu3 : Function.update mazurSeifertVertex 3 false = mazurW1V3 := by
    funext k; fin_cases k <;> rfl
  have hw1 : cubeWeight (Function.update mazurSeifertVertex 1 false) = 1 := by rw [hu1]; decide
  have hw3 : cubeWeight (Function.update mazurSeifertVertex 3 false) = 1 := by rw [hu3]; decide
  have eval_at : ∀ b₃ b₈ : Bool,
      (((mazurLinkDiagram.toNatCochainComplex R h t).d 1 y :
        DiagramDegObj R mazurLinkDiagram 2) mazurSeifertSubVertex)
        (mazurSeifertState b₀ b₃ b₈) =
      koszulEdgeSign R (Function.update mazurSeifertVertex 1 false) 1 *
        ((permSwapValidSaddle (smoothedPerm mazurLinkDiagram mazurW1V1)
          (smoothedPerm mazurLinkDiagram mazurSeifertVertex)
          (mazurLinkDiagram.dartA 1) (mazurLinkDiagram.dartB 1) (mazurLinkDiagram.dart_ne 1)
          (by have hs := smoothedPerm_step mazurLinkDiagram mazurSeifertVertex 1 rfl; rw [hu1] at hs; exact hs)
          ).toPlanarSaddleEdge.eval h t (y ⟨mazurW1V1, by decide⟩) (mazurSeifertState b₀ b₃ b₈)) +
      koszulEdgeSign R (Function.update mazurSeifertVertex 3 false) 3 *
        ((permSwapValidSaddle (smoothedPerm mazurLinkDiagram mazurW1V3)
          (smoothedPerm mazurLinkDiagram mazurSeifertVertex)
          (mazurLinkDiagram.dartA 3) (mazurLinkDiagram.dartB 3) (mazurLinkDiagram.dart_ne 3)
          (by have hs := smoothedPerm_step mazurLinkDiagram mazurSeifertVertex 3 rfl; rw [hu3] at hs; exact hs)
          ).toPlanarSaddleEdge.eval h t (y ⟨mazurW1V3, by decide⟩) (mazurSeifertState b₀ b₃ b₈)) := by
    intro b₃ b₈
    have hd := diagramToNatComplex_d_apply mazurLinkDiagram h t 1 y mazurSeifertSubVertex
    rw [hd]
    have hsub : ({1, 3} : Finset (Fin 7)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hsub (fun i _ hni => by
      have hnt : ¬ mazurSeifertSubVertex.1 i = true := by
        fin_cases i <;> simp_all [mazurSeifertSubVertex, mazurSeifertVertex]
      exact dite_eq_right hnt)]
    rw [Finset.sum_pair (by decide)]
    have ht1 : mazurSeifertSubVertex.1 1 = true := rfl
    have ht3 : mazurSeifertSubVertex.1 3 = true := rfl
    rw [dite_eq_left ht1, dite_eq_left ht3, dite_eq_left hw1, dite_eq_left hw3]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hy1 : y ⟨Function.update mazurSeifertVertex 1 false, hw1⟩ =
        castPermState (congrArg (smoothedPerm mazurLinkDiagram) hu1).symm
          (y ⟨mazurW1V1, by decide⟩) := by
      funext τ; exact diagramDegObj_congr_eval mazurLinkDiagram y hu1 _ _ (fun _ _ _ => rfl)
    have hy3 : y ⟨Function.update mazurSeifertVertex 3 false, hw3⟩ =
        castPermState (congrArg (smoothedPerm mazurLinkDiagram) hu3).symm
          (y ⟨mazurW1V3, by decide⟩) := by
      funext τ; exact diagramDegObj_congr_eval mazurLinkDiagram y hu3 _ _ (fun _ _ _ => rfl)
    rw [hy1, hy3,
      eval_permSwap_cast h t (congrArg (smoothedPerm mazurLinkDiagram) hu1) _ _
        (mazurLinkDiagram.dart_ne 1) _
        (by have hs := smoothedPerm_step mazurLinkDiagram mazurSeifertVertex 1 rfl; rw [hu1] at hs; exact hs),
      eval_permSwap_cast h t (congrArg (smoothedPerm mazurLinkDiagram) hu3) _ _
        (mazurLinkDiagram.dart_ne 3) _
        (by have hs := smoothedPerm_step mazurLinkDiagram mazurSeifertVertex 3 rfl; rw [hu3] at hs; exact hs)]
  dsimp [mazurSeifertFunc]
  rw [eval_at false true, eval_at true false]
  let r3_1 : CycleRep (smoothedPerm mazurLinkDiagram mazurW1V1) :=
    ⟨3, cycleMin_self_of_iter _ 3 (by decide)⟩
  let r3_3 : CycleRep (smoothedPerm mazurLinkDiagram mazurW1V3) :=
    ⟨3, cycleMin_self_of_iter _ 3 (by decide)⟩
  rw [(permSwapEdge_sameSaddle_split (smoothedPerm mazurLinkDiagram mazurW1V1)
        (smoothedPerm mazurLinkDiagram mazurSeifertVertex)
        (mazurLinkDiagram.dartA 1) (mazurLinkDiagram.dartB 1) (mazurLinkDiagram.dart_ne 1) _
        (cycleRepOf_eq_of_any_iter _ _ _ (by decide)) r3_1 mazurSeifertRep8 mazurSeifertRep3
        (cycleRepOf_eq_rep_of_any_iter _ _ r3_1 (by decide)).symm
        (Or.inl ⟨(cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep8 (by decide)).symm,
                 (cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep3 (by decide)).symm⟩)).eval_eq h t,
      (permSwapEdge_sameSaddle_split (smoothedPerm mazurLinkDiagram mazurW1V3)
        (smoothedPerm mazurLinkDiagram mazurSeifertVertex)
        (mazurLinkDiagram.dartA 3) (mazurLinkDiagram.dartB 3) (mazurLinkDiagram.dart_ne 3) _
        (cycleRepOf_eq_of_any_iter _ _ _ (by decide)) r3_3 mazurSeifertRep3 mazurSeifertRep8
        (cycleRepOf_eq_rep_of_any_iter _ _ r3_3 (by decide)).symm
        (Or.inl ⟨(cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep3 (by decide)).symm,
                 (cycleRepOf_eq_rep_of_any_iter _ _ mazurSeifertRep8 (by decide)).symm⟩)).eval_eq h t]
  dsimp only [PlanarSaddleEdge.eval, multiCircleSplit_apply, boolSum]
  have hs_eval :
      mazurSeifertState b₀ false true mazurSeifertRep3 = false ∧
      mazurSeifertState b₀ false true mazurSeifertRep8 = true ∧
      mazurSeifertState b₀ true false mazurSeifertRep3 = true ∧
      mazurSeifertState b₀ true false mazurSeifertRep8 = false := ⟨rfl, rfl, rfl, rfl⟩
  rw [hs_eval.1, hs_eval.2.1, hs_eval.2.2.1, hs_eval.2.2.2]
  have hl1 : ∀ b_in : Bool,
      liftSplitState (cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V1)
        (smoothedPerm mazurLinkDiagram mazurSeifertVertex)) r3_1
        (mazurSeifertState b₀ false true) b_in =
      liftSplitState (cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V1)
        (smoothedPerm mazurLinkDiagram mazurSeifertVertex)) r3_1
        (mazurSeifertState b₀ true false) b_in := by
    intro b_in; funext c
    rcases mazurW1_rep03 (Or.inl rfl) c with h0 | h3
    · have hne : c ≠ r3_1 := fun he => by
        have := congrArg Subtype.val he; rw [h0] at this; exact absurd this (by decide)
      have hfwd : cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V1)
          (smoothedPerm mazurLinkDiagram mazurSeifertVertex) c = mazurSeifertRep0 := by
        dsimp [cycleFwd]; rw [h0]; exact cycleRepOf_eq_rep_of_any_iter _ 0 mazurSeifertRep0 (by decide)
      unfold liftSplitState
      rw [ite_eq_right hne, ite_eq_right hne, hfwd]; rfl
    · have hc : c = r3_1 := Subtype.ext h3
      subst hc; unfold liftSplitState
      rw [ite_eq_left rfl, ite_eq_left rfl]
  have hl3 : ∀ b_in : Bool,
      liftSplitState (cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V3)
        (smoothedPerm mazurLinkDiagram mazurSeifertVertex)) r3_3
        (mazurSeifertState b₀ false true) b_in =
      liftSplitState (cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V3)
        (smoothedPerm mazurLinkDiagram mazurSeifertVertex)) r3_3
        (mazurSeifertState b₀ true false) b_in := by
    intro b_in; funext c
    rcases mazurW1_rep03 (Or.inr rfl) c with h0 | h3
    · have hne : c ≠ r3_3 := fun he => by
        have := congrArg Subtype.val he; rw [h0] at this; exact absurd this (by decide)
      have hfwd : cycleFwd (smoothedPerm mazurLinkDiagram mazurW1V3)
          (smoothedPerm mazurLinkDiagram mazurSeifertVertex) c = mazurSeifertRep0 := by
        dsimp [cycleFwd]; rw [h0]; exact cycleRepOf_eq_rep_of_any_iter _ 0 mazurSeifertRep0 (by decide)
      unfold liftSplitState
      rw [ite_eq_right hne, ite_eq_right hne, hfwd]; rfl
    · have hc : c = r3_3 := Subtype.ext h3
      subst hc; unfold liftSplitState
      rw [ite_eq_left rfl, ite_eq_left rfl]
  rw [hl1 false, hl1 true, hl3 false, hl3 true]
  have hfc : ∀ b_in : Bool,
      frobeniusComulCoeff h t b_in true false = frobeniusComulCoeff h t b_in false true := by
    intro b_in; cases b_in <;> rfl
  rw [hfc false, hfc true]
  ring

theorem mazurSeifertFunc_eval_cocycle (R : Type u) [CommRing R] :
    mazurSeifertFunc R false (mazurSeifertCocycle0 R) = 1 ∧
    mazurSeifertFunc R false (mazurSeifertCocycle1 R) = 0 ∧
    mazurSeifertFunc R true (mazurSeifertCocycle0 R) = 0 ∧
    mazurSeifertFunc R true (mazurSeifertCocycle1 R) = 1 := by
  have h0 : mazurSeifertCocycle0 R mazurSeifertSubVertex = mazurSeifertAntisymState R false :=
    diagramSingleVertexCochain_at_self R mazurLinkDiagram mazurSeifertVertex (by decide) _
  have h1 : mazurSeifertCocycle1 R mazurSeifertSubVertex = mazurSeifertAntisymState R true :=
    diagramSingleVertexCochain_at_self R mazurLinkDiagram mazurSeifertVertex (by decide) _
  dsimp [mazurSeifertFunc]
  rw [h0, h1]
  dsimp [mazurSeifertAntisymState, mazurSeifertBasis]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num

/-! ## Section 4: Universal Split `R²` Retraction on `ZH 0(mazurLinkDiagram)` & `writheZeroCohomology` -/

/-- Canonical `R`-linear identification `(geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t
≃ₗ[R] (mazurLinkDiagram.toNatCochainComplex R h t).natH 2`. -/
noncomputable def mazurWritheZeroEquivNatH2 (R : Type u) [CommRing R] (h t : R) (f : ℤ) :
    (geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t ≃ₗ[R]
      (mazurLinkDiagram.toNatCochainComplex R h t).natH 2 :=
  ((geometricMazurWindingThree12Diagram f).writheZeroCohomologyEquiv R h t).trans
    (orientedZHEquiv_natH R h t mazurStrandOrientation.toOrientedDiagram 0 2 (by
      have hn : mazurStrandOrientation.toOrientedDiagram.negCount = 2 := by decide
      rw [hn]; norm_num))

/-- Division-free `R`-linear projection `H²_raw(mazurLinkDiagram; R, h, t) →ₗ[R] (Fin 2 → R)`. -/
noncomputable def mazurNatH2SplitProj (R : Type u) [CommRing R] (h t : R) :
    (mazurLinkDiagram.toNatCochainComplex R h t).natH 2 →ₗ[R] (Fin 2 → R) :=
  let C := mazurLinkDiagram.toNatCochainComplex R h t
  let f0 : C.obj 2 →ₗ[R] R := mazurSeifertFunc R false
  let f1 : C.obj 2 →ₗ[R] R := mazurSeifertFunc R true
  let raw : LinearMap.ker (C.d 2) →ₗ[R] (Fin 2 → R) :=
    (LinearMap.pi ![f0, f1]).comp (Submodule.subtype (LinearMap.ker (C.d 2)))
  Submodule.liftQ (C.coboundarySubmodule 2) raw (by
    intro z hz
    rcases hz with ⟨y, hy⟩
    rw [LinearMap.mem_ker]
    funext i; fin_cases i
    · change f0 ((LinearMap.ker (C.d 2)).subtype z) = 0
      rw [← hy]; exact mazurSeifertFunc_vanishes_on_d1 R h t false y
    · change f1 ((LinearMap.ker (C.d 2)).subtype z) = 0
      rw [← hy]; exact mazurSeifertFunc_vanishes_on_d1 R h t true y)

/-- Division-free `R`-linear section `(Fin 2 → R) →ₗ[R] H²_raw(mazurLinkDiagram; R, h, t)`. -/
noncomputable def mazurNatH2SplitSec (R : Type u) [CommRing R] (h t : R) :
    (Fin 2 → R) →ₗ[R] (mazurLinkDiagram.toNatCochainComplex R h t).natH 2 :=
  let C := mazurLinkDiagram.toNatCochainComplex R h t
  let z0 : LinearMap.ker (C.d 2) := ⟨mazurSeifertCocycle0 R, mazurSeifertCocycle_mem_ker_d2 R h t false⟩
  let z1 : LinearMap.ker (C.d 2) := ⟨mazurSeifertCocycle1 R, mazurSeifertCocycle_mem_ker_d2 R h t true⟩
  { toFun := fun v => v 0 • Submodule.Quotient.mk z0 + v 1 • Submodule.Quotient.mk z1
    map_add' := fun u v => by simp [add_smul]; abel
    map_smul' := fun r v => by simp [smul_add, mul_smul] }

theorem mazurNatH2SplitProj_comp_sec (R : Type u) [CommRing R] (h t : R) :
    (mazurNatH2SplitProj R h t).comp (mazurNatH2SplitSec R h t) = LinearMap.id := by
  obtain ⟨h00, h01, h10, h11⟩ := mazurSeifertFunc_eval_cocycle R
  apply LinearMap.ext
  intro v; funext i; fin_cases i
  · dsimp [mazurNatH2SplitProj, mazurNatH2SplitSec]
    rw [map_add, map_smul, map_smul, Submodule.liftQ_apply, Submodule.liftQ_apply]
    dsimp
    change v 0 * mazurSeifertFunc R false (mazurSeifertCocycle0 R) +
        v 1 * mazurSeifertFunc R false (mazurSeifertCocycle1 R) = v 0
    rw [h00, h01]; ring
  · dsimp [mazurNatH2SplitProj, mazurNatH2SplitSec]
    rw [map_add, map_smul, map_smul, Submodule.liftQ_apply, Submodule.liftQ_apply]
    dsimp
    change v 0 * mazurSeifertFunc R true (mazurSeifertCocycle0 R) +
        v 1 * mazurSeifertFunc R true (mazurSeifertCocycle1 R) = v 1
    rw [h10, h11]; ring

/-- Universal division-free `R`-linear projection
`(geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t →ₗ[R] (Fin 2 → R)`. -/
noncomputable def mazurZHZeroSplitProj (R : Type u) [CommRing R] (h t : R) (f : ℤ) :
    (geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t →ₗ[R] (Fin 2 → R) :=
  (mazurNatH2SplitProj R h t).comp (mazurWritheZeroEquivNatH2 R h t f).toLinearMap

/-- Universal division-free `R`-linear section
`(Fin 2 → R) →ₗ[R] (geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t`. -/
noncomputable def mazurZHZeroSplitSec (R : Type u) [CommRing R] (h t : R) (f : ℤ) :
    (Fin 2 → R) →ₗ[R] (geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t :=
  (mazurWritheZeroEquivNatH2 R h t f).symm.toLinearMap.comp (mazurNatH2SplitSec R h t)

/-- **Universal Division-Free Split `R²` Retraction in `ZH 0(mazurLinkDiagram)`**:
holds unconditionally over *every* commutative ring `R`, *all* `(h, t) ∈ R × R`, and *all* `f : ℤ`. -/
theorem mazurZHZeroSplitProj_comp_sec (R : Type u) [CommRing R] (h t : R) (f : ℤ) :
    (mazurZHZeroSplitProj R h t f).comp (mazurZHZeroSplitSec R h t f) = LinearMap.id := by
  apply LinearMap.ext
  intro v; funext i
  dsimp [mazurZHZeroSplitProj, mazurZHZeroSplitSec]
  rw [LinearEquiv.apply_symm_apply]
  exact congrFun (LinearMap.congr_fun (mazurNatH2SplitProj_comp_sec R h t) v) i

noncomputable def mazurZHZeroClass0 (R : Type u) [CommRing R] (h t : R) (f : ℤ) :
    (geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t :=
  mazurZHZeroSplitSec R h t f ![1, 0]

noncomputable def mazurZHZeroClass1 (R : Type u) [CommRing R] (h t : R) (f : ℤ) :
    (geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t :=
  mazurZHZeroSplitSec R h t f ![0, 1]

/-- Over every nontrivial commutative ring `R` and arbitrary `(h, t) ∈ R × R`, the two explicit
Seifert classes `mazurZHZeroClass0` and `mazurZHZeroClass1` in
`(geometricMazurWindingThree12Diagram f).writheZeroCohomology R h t` are `R`-linearly independent. -/
theorem mazur_ZHZero_pair_linearIndependent
    (R : Type u) [CommRing R] [Nontrivial R] (h t : R) (f : ℤ) :
    LinearIndependent R ![mazurZHZeroClass0 R h t f, mazurZHZeroClass1 R h t f] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_two] at hg
  have hp := congrArg (mazurZHZeroSplitProj R h t f) hg
  rw [map_add, map_smul, map_smul, map_zero] at hp
  dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at hp
  have h0 : mazurZHZeroSplitProj R h t f (mazurZHZeroClass0 R h t f) = ![1, 0] :=
    LinearMap.congr_fun (mazurZHZeroSplitProj_comp_sec R h t f) ![1, 0]
  have h1 : mazurZHZeroSplitProj R h t f (mazurZHZeroClass1 R h t f) = ![0, 1] :=
    LinearMap.congr_fun (mazurZHZeroSplitProj_comp_sec R h t f) ![0, 1]
  rw [h0, h1] at hp
  intro i; fin_cases i
  · simpa using congrFun hp 0
  · simpa using congrFun hp 1

/-- Every degree of `D.toNatCochainComplex k h t` and its cohomology `natH p` is finite-dimensional
over any field `k`. -/
instance diagramNatH_moduleFinite (k : Type u) [Field k] (h t : k)
    {n m : ℕ} (D : CheckerboardLinkDiagram n m) (p : ℕ) :
    Module.Finite k ((D.toNatCochainComplex k h t).natH p) := by
  have : Module.Finite k (DiagramDegObj k D p) := Module.Finite.pi
  have : Module.Finite k ((D.toNatCochainComplex k h t).obj p) := this
  infer_instance

/-- Unconditional dimension lower bound `2 ≤ Module.finrank k (ZH 0(mazurLinkDiagram))` over
*every* field `k`, *all* `(h, t) ∈ k × k`, and *all* `f : ℤ` (zero `[Module.Finite]` hypothesis). -/
theorem mazur_ZHZero_two_le_finrank
    (k : Type u) [Field k] (h t : k) (f : ℤ) :
    2 ≤ Module.finrank k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k h t) := by
  have : Module.Finite k ((geometricMazurWindingThree12Diagram f).writheZeroCohomology k h t) :=
    Module.Finite.equiv (mazurWritheZeroEquivNatH2 k h t f).symm
  have hli := mazur_ZHZero_pair_linearIndependent k h t f
  simpa using hli.fintype_card_le_finrank

end TruthMines.SmoothPoincare4D
