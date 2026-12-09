import TruthMines.LebesgueUniversalCovering.RotationPlacement

/-!
# Generic Branch-and-Bound Tree Verifier over Contact Segments and Support Bisections

This module proves the soundness of recursive branch-and-bound certificate trees (`CertNode α`)
combining:
- Witnessed linear box contractions (`RuleWitness`),
- Continuous parameter bisections (`splitVar` on `[a, mid] ∪ [mid, b] = [a, b]`),
- Constant-width support-function dichotomies (`splitPlane` on `(u, M)` vs `(-u, S*N - M)`), and
- Certified leaf placements (`leaf` verified by any sound `leafOk` predicate).

Setting `α = PEmpty` (`Goal = False`) immediately certifies pure exclusion trees (such as Stage 0
Gibbs `A_H` exclusion), while setting `α = PlacementCert` certifies multi-stage corner-cut trees.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

/-- Recursive branch-and-bound certificate tree parameterized by leaf certificate type `α`. -/
inductive CertNode (α : Type) where
  | empty (steps : List RuleWitness)
  | leaf (steps : List RuleWitness) (cert : α)
  | splitVar (steps : List RuleWitness) (varIdx : Fin 5) (left right : CertNode α)
  | splitPlane (steps : List RuleWitness) (ux uy N M : ℤ) (left right : CertNode α)
  deriving Repr

/-- Decidable verifier for `CertNode α` given a leaf verifier `leafOk`. -/
def verifyCertNode {α : Type}
    (segs : Fin 8 → SegSpec)
    (basePlanes : Array (ℤ × ℤ × ℤ))
    (leafOk : Box5 → Array (ℤ × ℤ × ℤ) → α → Bool)
    (b : Box5) (activePlanes : Array (ℤ × ℤ × ℤ))
    (node : CertNode α) : Bool :=
  match node with
  | .empty steps =>
    match contractWithSteps segs basePlanes activePlanes b steps with
    | none => true
    | some _ => false
  | .leaf steps cert =>
    match contractWithSteps segs basePlanes activePlanes b steps with
    | none => true
    | some b' => leafOk b' activePlanes cert
  | .splitVar steps j left right =>
    match contractWithSteps segs basePlanes activePlanes b steps with
    | none => true
    | some b' =>
      let a := (b' j).1
      let hi := (b' j).2
      let mid := floorDiv (a + hi) 2
      (a < mid) && (mid < hi) &&
      verifyCertNode segs basePlanes leafOk (Function.update b' j (a, mid)) activePlanes left &&
      verifyCertNode segs basePlanes leafOk (Function.update b' j (mid, hi)) activePlanes right
  | .splitPlane steps ux uy N M left right =>
    match contractWithSteps segs basePlanes activePlanes b steps with
    | none => true
    | some b' =>
      let limit := gridS * N
      (0 ≤ N) && (ux * ux + uy * uy ≤ N * N) && (0 < M) && (M < limit) &&
      verifyCertNode segs basePlanes leafOk b' (activePlanes.push (ux, uy, M)) left &&
      verifyCertNode segs basePlanes leafOk b' (activePlanes.push (-ux, -uy, limit - M)) right

/-- **Master Soundness Theorem for `CertNode α`**:
If `verifyCertNode` returns `true` and every accepted leaf implies `GoalProp`, then any constant-
width-`1` body `K` admitting a valid contact system `(σ, w)` inside box `b` and satisfying
`basePlanes` and `activePlanes` satisfies `GoalProp`. -/
theorem verifyCertNode_sound {α : Type} {GoalProp : Prop}
    {segs : Fin 8 → SegSpec} {K : Set Plane} (hK : IsConstantWidthOne K)
    {σ : Fin 5 → ℝ} {w : Fin 8 → Plane} (hsys : ValidContactSystem segs K σ w)
    {basePlanes : Array (ℤ × ℤ × ℤ)}
    (hbase : ∀ p ∈ basePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    {leafOk : Box5 → Array (ℤ × ℤ × ℤ) → α → Bool}
    (hleaf_sound : ∀ (b' : Box5) (act : Array (ℤ × ℤ × ℤ)) (c : α),
      InBox5 σ b' →
      (∀ p ∈ act.toList, ValidIntPlane K p.1 p.2.1 p.2.2) →
      leafOk b' act c = true → GoalProp)
    (node : CertNode α) (b : Box5) (hb : InBox5 σ b)
    (activePlanes : Array (ℤ × ℤ × ℤ))
    (hact : ∀ p ∈ activePlanes.toList, ValidIntPlane K p.1 p.2.1 p.2.2)
    (hok : verifyCertNode segs basePlanes leafOk b activePlanes node = true) :
    GoalProp := by
  induction node generalizing b activePlanes with
  | empty steps =>
    unfold verifyCertNode at hok
    rcases contractWithSteps_sound hK.diam_le_one hsys hbase hact b hb steps with ⟨b', hEq, _⟩
    rw [hEq] at hok
    simp at hok
  | leaf steps cert =>
    unfold verifyCertNode at hok
    rcases contractWithSteps_sound hK.diam_le_one hsys hbase hact b hb steps with ⟨b', hEq, hb'⟩
    rw [hEq] at hok
    exact hleaf_sound b' activePlanes cert hb' hact hok
  | splitVar steps j left right ihL ihR =>
    unfold verifyCertNode at hok
    rcases contractWithSteps_sound hK.diam_le_one hsys hbase hact b hb steps with ⟨b', hEq, hb'⟩
    rw [hEq] at hok
    dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨h_amid, h_midhi⟩, hokL⟩, hokR⟩
    set a := (b' j).1
    set hi := (b' j).2
    set mid := floorDiv (a + hi) 2
    by_cases hle : σ j ≤ (mid : ℝ)
    · refine ihL (Function.update b' j (a, mid)) ?_ activePlanes hact hokL
      intro k
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; exact ⟨(hb' k).1, hle⟩
      · rw [Function.update_of_ne hkj]; exact hb' k
    · push Not at hle
      refine ihR (Function.update b' j (mid, hi)) ?_ activePlanes hact hokR
      intro k
      by_cases hkj : k = j
      · subst hkj; rw [Function.update_self]; exact ⟨hle.le, (hb' k).2⟩
      · rw [Function.update_of_ne hkj]; exact hb' k
  | splitPlane steps ux uy N M left right ihL ihR =>
    unfold verifyCertNode at hok
    rcases contractWithSteps_sound hK.diam_le_one hsys hbase hact b hb steps with ⟨b', hEq, hb'⟩
    rw [hEq] at hok
    dsimp only at hok
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    rcases hok with ⟨⟨⟨⟨⟨hN0, hNsq⟩, _⟩, _⟩, hokL⟩, hokR⟩
    rcases validIntPlane_dichotomy hK ux uy N M hN0 hNsq with hpl1 | hpl2
    · refine ihL b' hb' (activePlanes.push (ux, uy, M)) ?_ hokL
      intro p hp
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hact p hp
      · exact hpl1
    · refine ihR b' hb' (activePlanes.push (-ux, -uy, gridS * N - M)) ?_ hokR
      intro p hp
      rw [Array.toList_push, List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact hact p hp
      · exact hpl2

/-- Standard initial box `[0, S]^5`. -/
def initBox5 : Box5 := fun _ => (0, gridS)

lemma inInitBox5 {σ : Fin 5 → ℝ} (hσ : ∀ j : Fin 5, 0 ≤ σ j ∧ σ j ≤ (gridS : ℝ)) :
    InBox5 σ initBox5 := by
  intro j; simp [initBox5, hσ j]

end TruthMines.LebesgueUniversalCovering
