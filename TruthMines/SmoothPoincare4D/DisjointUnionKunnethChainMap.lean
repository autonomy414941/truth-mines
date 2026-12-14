/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.DisjointUnionCubeKoszul

/-!
# Pillar XXII-A2 — All-Degree Disjoint-Union Künneth Cochain Product & Graded Koszul Leibniz Rule

Builds the all-degree Koszul-signed cochain product `disjointUnionCochainBilin` across
`D₁.disjointUnion D₂` for arbitrary planar checkerboard/ribbon link diagrams `D₁, D₂` and arbitrary
bidegrees `(p, q) ∈ ℕ × ℕ` over *every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`:

1. **`disjointUnionCochainBilin_zero_zero_eq`**: agrees identically at `(0, 0)` with
   `disjointUnionZeroBilin`.
2. **`disjointUnionCochainBilin_leibniz`**: proves the graded Koszul Leibniz differential rule
   `d^{p + q}(x₁ ⊔ x₂) = recast ((d^p x₁) ⊔ x₂) + (-1)^p • (x₁ ⊔ (d^q x₂))`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

section AllDegreeDisjointUnionCochain

/-- Degree-reindexing `R`-linear equivalence on `(D.toNatCochainComplex R h t).obj` along `hk : k₁ = k₂`
(acting purely on vertex-weight proofs, with zero permutation casts). -/
def recastDiagramDegObj {R : Type u} [CommRing R] (h t : R) {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) {k₁ k₂ : ℕ} (hk : k₁ = k₂) :
    (D.toNatCochainComplex R h t).obj k₁ ≃ₗ[R] (D.toNatCochainComplex R h t).obj k₂ where
  toFun x := show DiagramDegObj R D k₂ from fun w =>
    (x : DiagramDegObj R D k₁) ⟨w.1, w.2.trans hk.symm⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := show DiagramDegObj R D k₁ from fun w =>
    (y : DiagramDegObj R D k₂) ⟨w.1, w.2.trans hk⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem smoothedPerm_disjointUnion_left_right {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (w : CubeVertex (n₁ + n₂)) :
    blockPerm (smoothedPerm D₁ (leftCubeVertex w)) (smoothedPerm D₂ (rightCubeVertex w)) =
      smoothedPerm (D₁.disjointUnion D₂) w :=
  (smoothedPerm_disjointUnion D₁ D₂ (leftCubeVertex w) (rightCubeVertex w)).symm.trans
    (congrArg (smoothedPerm (D₁.disjointUnion D₂)) (appendVertex_left_right w))

/-- Pointwise external product of a degree-`p` cochain on `D₁` and a degree-`q` cochain on `D₂`. -/
def disjointUnionCochainMul {R : Type u} [CommRing R] {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (p q : ℕ) (x₁ : DiagramDegObj R D₁ p) (x₂ : DiagramDegObj R D₂ q) :
    DiagramDegObj R (D₁.disjointUnion D₂) (p + q) :=
  fun w =>
    if hp : cubeWeight (leftCubeVertex w.1) = p then
      castPermState (R := R) (smoothedPerm_disjointUnion_left_right D₁ D₂ w.1)
        (blockCircleStateMul (x₁ ⟨leftCubeVertex w.1, hp⟩)
          (x₂ ⟨rightCubeVertex w.1, by
            have := cubeWeight_eq_left_add_right w.1; have := w.2; omega⟩))
    else 0

/-- `R`-bilinear external cochain product on `DiagramDegObj`. -/
def disjointUnionDegBilin (R : Type u) [CommRing R]
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (p q : ℕ) :
    DiagramDegObj R D₁ p →ₗ[R] DiagramDegObj R D₂ q →ₗ[R]
      DiagramDegObj R (D₁.disjointUnion D₂) (p + q) where
  toFun x₁ :=
    { toFun := fun x₂ => disjointUnionCochainMul D₁ D₂ p q x₁ x₂
      map_add' := fun x₂ y₂ => by
        funext w σ; dsimp only [disjointUnionCochainMul, Pi.add_apply]
        by_cases hp : cubeWeight (leftCubeVertex w.1) = p
        · simp only [hp, ↓reduceDIte, castPermState_apply, blockCircleStateMul, Pi.add_apply]; ring
        · simp only [hp, ↓reduceDIte, Pi.zero_apply, add_zero]
      map_smul' := fun r x₂ => by
        funext w σ; dsimp only [disjointUnionCochainMul, Pi.smul_apply, RingHom.id_apply]
        by_cases hp : cubeWeight (leftCubeVertex w.1) = p
        · simp only [hp, ↓reduceDIte, castPermState_apply, blockCircleStateMul, Pi.smul_apply, smul_eq_mul]; ring
        · simp only [hp, ↓reduceDIte, Pi.zero_apply, smul_zero] }
  map_add' x₁ y₁ := by
    apply LinearMap.ext; intro x₂; funext w σ
    change disjointUnionCochainMul D₁ D₂ p q (x₁ + y₁) x₂ w σ =
      disjointUnionCochainMul D₁ D₂ p q x₁ x₂ w σ + disjointUnionCochainMul D₁ D₂ p q y₁ x₂ w σ
    dsimp only [disjointUnionCochainMul]
    by_cases hp : cubeWeight (leftCubeVertex w.1) = p
    · simp only [hp, ↓reduceDIte, castPermState_apply, blockCircleStateMul, Pi.add_apply]; ring
    · simp only [hp, ↓reduceDIte, Pi.zero_apply, add_zero]
  map_smul' r x₁ := by
    apply LinearMap.ext; intro x₂; funext w σ
    change disjointUnionCochainMul D₁ D₂ p q (r • x₁) x₂ w σ =
      r * disjointUnionCochainMul D₁ D₂ p q x₁ x₂ w σ
    dsimp only [disjointUnionCochainMul]
    by_cases hp : cubeWeight (leftCubeVertex w.1) = p
    · simp only [hp, ↓reduceDIte, castPermState_apply, blockCircleStateMul, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [hp, ↓reduceDIte, Pi.zero_apply, mul_zero]

/-- `R`-bilinear external cochain product across all bidegrees `(p, q) ∈ ℕ × ℕ`. -/
def disjointUnionCochainBilin (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (p q : ℕ) :
    (D₁.toNatCochainComplex R h t).obj p →ₗ[R]
      (D₂.toNatCochainComplex R h t).obj q →ₗ[R]
        ((D₁.disjointUnion D₂).toNatCochainComplex R h t).obj (p + q) :=
  disjointUnionDegBilin R D₁ D₂ p q

/-- Compatibility of `disjointUnionCochainBilin` at `(p, q) = (0, 0)` with `disjointUnionZeroBilin`. -/
theorem disjointUnionCochainBilin_zero_zero_eq (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) :
    disjointUnionCochainBilin R h t D₁ D₂ 0 0 = disjointUnionZeroBilin R h t D₁ D₂ := by
  apply LinearMap.ext; intro x₁; apply LinearMap.ext; intro x₂
  apply (diagramObjZeroEquiv R h t (D₁.disjointUnion D₂)).injective
  funext σ
  have hrhs :
      diagramObjZeroEquiv R h t (D₁.disjointUnion D₂)
          (disjointUnionZeroBilin R h t D₁ D₂ x₁ x₂) σ =
        baseStateMulBilin R D₁ D₂
          (diagramObjZeroEquiv R h t D₁ x₁) (diagramObjZeroEquiv R h t D₂ x₂) σ := by
    dsimp only [disjointUnionZeroBilin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.comp_apply,
      LinearEquiv.coe_toLinearMap]
    rw [LinearEquiv.apply_symm_apply]
  rw [hrhs]
  have hp0 : cubeWeight (leftCubeVertex (zeroCubeVertex (n₁ + n₂)).1) = 0 :=
    (zeroCubeVertex n₁).2
  change castPermState (R := R) (smoothedPerm_zeroCubeVertex (D₁.disjointUnion D₂))
      (disjointUnionCochainMul D₁ D₂ 0 0 x₁ x₂ (zeroCubeVertex (n₁ + n₂))) σ = _
  dsimp only [disjointUnionCochainMul, baseStateMulBilin, diagramObjZeroEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  simp only [hp0, ↓reduceDIte, blockCircleStateMul]
  rfl
private theorem eval_castPermState_congr {R : Type u} [CommRing R] (h t : R) {m : ℕ}
    {P₀ P₁ P₀' P₁' : Equiv.Perm (Fin m)} (hP : P₀ = P₁) (hP' : P₀' = P₁')
    {a₀ a₁ b₀ b₁ : Fin m} (ha : a₀ = a₁) (hb : b₀ = b₁)
    (hab₀ : a₀ ≠ b₀) (hab₁ : a₁ ≠ b₁)
    (hs₀ : P₀' = P₀ * Equiv.swap a₀ b₀) (hs₁ : P₁' = P₁ * Equiv.swap a₁ b₁)
    (f : MultiCircleState R (CycleRep P₀)) :
    (permSwapValidSaddle P₁ P₁' a₁ b₁ hab₁ hs₁).toPlanarSaddleEdge.eval h t (castPermState (R := R) hP f) =
      castPermState (R := R) hP'
        ((permSwapValidSaddle P₀ P₀' a₀ b₀ hab₀ hs₀).toPlanarSaddleEdge.eval h t f) := by
  subst hP; subst hP'; subst ha; subst hb; rfl

private theorem disjointUnion_dartA_castAdd {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) (i : Fin n₁) :
    (D₁.disjointUnion D₂).dartA (Fin.castAdd n₂ i) = Fin.castAdd m₂ (D₁.dartA i) := by
  dsimp only [CheckerboardLinkDiagram.disjointUnion]
  rw [show finSumFinEquiv.symm (Fin.castAdd n₂ i) = Sum.inl i by
    rw [← finSumFinEquiv_inl_eq, finSumFinEquiv.symm_apply_apply]]
private theorem disjointUnion_dartB_castAdd {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) (i : Fin n₁) :
    (D₁.disjointUnion D₂).dartB (Fin.castAdd n₂ i) = Fin.castAdd m₂ (D₁.dartB i) := by
  dsimp only [CheckerboardLinkDiagram.disjointUnion]
  rw [show finSumFinEquiv.symm (Fin.castAdd n₂ i) = Sum.inl i by
    rw [← finSumFinEquiv_inl_eq, finSumFinEquiv.symm_apply_apply]]
private theorem disjointUnion_dartA_natAdd {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) (j : Fin n₂) :
    (D₁.disjointUnion D₂).dartA (Fin.natAdd n₁ j) = Fin.natAdd m₁ (D₂.dartA j) := by
  dsimp only [CheckerboardLinkDiagram.disjointUnion]
  rw [show finSumFinEquiv.symm (Fin.natAdd n₁ j) = Sum.inr j by
    rw [← finSumFinEquiv_inr_eq, finSumFinEquiv.symm_apply_apply]]
private theorem disjointUnion_dartB_natAdd {n₁ m₁ n₂ m₂ : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂) (j : Fin n₂) :
    (D₁.disjointUnion D₂).dartB (Fin.natAdd n₁ j) = Fin.natAdd m₁ (D₂.dartB j) := by
  dsimp only [CheckerboardLinkDiagram.disjointUnion]
  rw [show finSumFinEquiv.symm (Fin.natAdd n₁ j) = Sum.inr j by
    rw [← finSumFinEquiv_inr_eq, finSumFinEquiv.symm_apply_apply]]

private theorem castPermState_blockMul_sum_left {R : Type u} [CommRing R] {m₁ m₂ : ℕ}
    {p₁ : Equiv.Perm (Fin m₁)} {p₂ : Equiv.Perm (Fin m₂)} {Q : Equiv.Perm (Fin (m₁ + m₂))}
    (e : blockPerm p₁ p₂ = Q) {ι : Type*} (S : Finset ι)
    (s : ι → MultiCircleState R (CycleRep p₁)) (g : MultiCircleState R (CycleRep p₂)) :
    castPermState (R := R) e (blockCircleStateMul (∑ i ∈ S, s i) g) =
      ∑ i ∈ S, castPermState (R := R) e (blockCircleStateMul (s i) g) := by
  funext σ; simp only [castPermState_apply, blockCircleStateMul, Finset.sum_apply, Finset.sum_mul]

private theorem castPermState_blockMul_sum_right {R : Type u} [CommRing R] {m₁ m₂ : ℕ}
    {p₁ : Equiv.Perm (Fin m₁)} {p₂ : Equiv.Perm (Fin m₂)} {Q : Equiv.Perm (Fin (m₁ + m₂))}
    (e : blockPerm p₁ p₂ = Q) (c : R) {ι : Type*} (S : Finset ι)
    (f : MultiCircleState R (CycleRep p₁)) (s : ι → MultiCircleState R (CycleRep p₂)) :
    c • castPermState (R := R) e (blockCircleStateMul f (∑ j ∈ S, s j)) =
      ∑ j ∈ S, c • castPermState (R := R) e (blockCircleStateMul f (s j)) := by
  funext σ
  simp only [Pi.smul_apply, castPermState_apply, blockCircleStateMul, Finset.sum_apply,
    Finset.mul_sum, smul_eq_mul]

private theorem castPermState_blockMul_vertex_congr {R : Type u} [CommRing R]
    {n₁ m₁ n₂ m₂ p q : ℕ}
    (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (x₁' : DiagramDegObj R D₁ p) (x₂' : DiagramDegObj R D₂ q)
    (u : CubeVertex (n₁ + n₂))
    {v₁ : CubeVertex n₁} {v₂ : CubeVertex n₂}
    (huL : leftCubeVertex u = v₁) (huR : rightCubeVertex u = v₂)
    (hp₀ : cubeWeight (leftCubeVertex u) = p) (hp₁ : cubeWeight v₁ = p)
    (hq₀ : cubeWeight (rightCubeVertex u) = q) (hq₁ : cubeWeight v₂ = q) :
    castPermState (R := R) (smoothedPerm_disjointUnion_left_right D₁ D₂ u)
        (blockCircleStateMul (x₁' ⟨leftCubeVertex u, hp₀⟩) (x₂' ⟨rightCubeVertex u, hq₀⟩)) =
      castPermState (R := R)
        ((congrArg₂ blockPerm (congrArg (smoothedPerm D₁) huL.symm)
          (congrArg (smoothedPerm D₂) huR.symm)).trans
          (smoothedPerm_disjointUnion_left_right D₁ D₂ u))
        (blockCircleStateMul (x₁' ⟨v₁, hp₁⟩) (x₂' ⟨v₂, hq₁⟩)) := by
  subst huL; subst huR; rfl


private theorem disjointUnionCochainMul_leibniz (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (p q : ℕ) (x₁' : DiagramDegObj R D₁ p) (x₂' : DiagramDegObj R D₂ q) :
    (((D₁.disjointUnion D₂).toNatCochainComplex R h t).d (p + q)
      (disjointUnionCochainMul D₁ D₂ p q x₁' x₂') :
        DiagramDegObj R (D₁.disjointUnion D₂) ((p + q) + 1)) =
    (fun w =>
      disjointUnionCochainMul D₁ D₂ (p + 1) q ((D₁.toNatCochainComplex R h t).d p x₁') x₂'
        ⟨w.1, by have := w.2; omega⟩ +
      (-1 : R) ^ p •
        disjointUnionCochainMul D₁ D₂ p (q + 1) x₁' ((D₂.toNatCochainComplex R h t).d q x₂') w) := by
  funext w
  rw [diagramToNatComplex_d_apply (D₁.disjointUnion D₂) h t (p + q)
    (disjointUnionCochainMul D₁ D₂ p q x₁' x₂') w, Fin.sum_univ_add]
  congr 1
  · dsimp only [disjointUnionCochainMul]
    by_cases hwL : cubeWeight (leftCubeVertex w.1) = p + 1
    · simp only [hwL, ↓reduceDIte]
      have hwR : cubeWeight (rightCubeVertex w.1) = q := by
        have := cubeWeight_eq_left_add_right w.1; have := w.2; omega
      rw [diagramToNatComplex_d_apply D₁ h t p x₁' ⟨leftCubeVertex w.1, hwL⟩,
        castPermState_blockMul_sum_left]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      have hwi_eq : w.1 (Fin.castAdd n₂ i) = leftCubeVertex w.1 i := rfl
      by_cases hwi : w.1 (Fin.castAdd n₂ i) = true
      · have hwLi : leftCubeVertex w.1 i = true := hwi_eq ▸ hwi
        simp only [hwi, hwLi, ↓reduceDIte]
        have hu_wt : cubeWeight (Function.update w.1 (Fin.castAdd n₂ i) false) = p + q := by
          have := cubeWeight_update_false_add_one w.1 (Fin.castAdd n₂ i) hwi
          have := w.2; omega
        have huL : leftCubeVertex (Function.update w.1 (Fin.castAdd n₂ i) false) =
            Function.update (leftCubeVertex w.1) i false :=
          leftCubeVertex_update_castAdd w.1 i false
        have huR : rightCubeVertex (Function.update w.1 (Fin.castAdd n₂ i) false) =
            rightCubeVertex w.1 :=
          rightCubeVertex_update_castAdd w.1 i false
        have hupL' : cubeWeight (Function.update (leftCubeVertex w.1) i false) = p := by
          have := cubeWeight_update_false_add_one (leftCubeVertex w.1) i hwLi; omega
        have hupL : cubeWeight (leftCubeVertex (Function.update w.1 (Fin.castAdd n₂ i) false)) = p :=
          huL ▸ hupL'
        simp only [hu_wt, hupL, hupL', ↓reduceDIte]
        have hks : koszulEdgeSign R (Function.update w.1 (Fin.castAdd n₂ i) false) (Fin.castAdd n₂ i) =
            koszulEdgeSign R (Function.update (leftCubeVertex w.1) i false) i := by
          conv_lhs => rw [← appendVertex_left_right (Function.update w.1 (Fin.castAdd n₂ i) false), huL]
          exact koszulEdgeSign_appendVertex_castAdd R _ _ i
        rw [hks, show ∀ (r : R) (f : MultiCircleState R _) (g : MultiCircleState R _),
            blockCircleStateMul (r • f) g = r • blockCircleStateMul f g from fun r f g => by
              funext σ; dsimp [blockCircleStateMul]; ring, map_smul]
        congr 1
        rw [castPermState_blockMul_vertex_congr D₁ D₂ x₁' x₂'
          (Function.update w.1 (Fin.castAdd n₂ i) false) huL huR hupL hupL' _ hwR,
          eval_castPermState_congr h t _ (smoothedPerm_disjointUnion_left_right D₁ D₂ w.1)
            (disjointUnion_dartA_castAdd D₁ D₂ i).symm
            (disjointUnion_dartB_castAdd D₁ D₂ i).symm
            (fun e => D₁.dart_ne i ((Fin.castAdd_injective m₁ m₂) e))
            ((D₁.disjointUnion D₂).dart_ne (Fin.castAdd n₂ i))
            (by
              rw [smoothedPerm_step D₁ (leftCubeVertex w.1) i hwLi,
                ← blockPerm_swap_left (m₂ := m₂) (D₁.dartA i) (D₁.dartB i),
                ← blockPerm_mul, mul_one])
            (smoothedPerm_step (D₁.disjointUnion D₂) w.1 (Fin.castAdd n₂ i) hwi)]
        congr 1
        exact blockStateMul_saddle_left h t _ _ _ _ _ (D₁.dart_ne i)
          (smoothedPerm_step D₁ (leftCubeVertex w.1) i hwLi) _ _
      · have hwLi : ¬ leftCubeVertex w.1 i = true := hwi_eq ▸ hwi
        simp only [hwi, hwLi, Bool.false_eq_true, ↓reduceDIte]
        funext σ; simp [castPermState_apply, blockCircleStateMul]
    · simp only [hwL, ↓reduceDIte]
      refine Finset.sum_eq_zero (fun i _ => ?_)
      by_cases hwi : w.1 (Fin.castAdd n₂ i) = true
      · have hwLi : leftCubeVertex w.1 i = true := hwi
        have hu_wt : cubeWeight (Function.update w.1 (Fin.castAdd n₂ i) false) = p + q := by
          have := cubeWeight_update_false_add_one w.1 (Fin.castAdd n₂ i) hwi
          have := w.2; omega
        have hnotp : ¬ cubeWeight (leftCubeVertex (Function.update w.1 (Fin.castAdd n₂ i) false)) = p := by
          rw [leftCubeVertex_update_castAdd]
          have := cubeWeight_update_false_add_one (leftCubeVertex w.1) i hwLi; omega
        simp only [hwi, hu_wt, hnotp, ↓reduceDIte, map_zero, smul_zero]
      · simp only [hwi, Bool.false_eq_true, ↓reduceDIte]
  · dsimp only [disjointUnionCochainMul, Pi.smul_apply]
    by_cases hwL : cubeWeight (leftCubeVertex w.1) = p
    · simp only [hwL, ↓reduceDIte]
      have hwR : cubeWeight (rightCubeVertex w.1) = q + 1 := by
        have := cubeWeight_eq_left_add_right w.1; have := w.2; omega
      rw [diagramToNatComplex_d_apply D₂ h t q x₂' ⟨rightCubeVertex w.1, hwR⟩,
        castPermState_blockMul_sum_right]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hwj_eq : w.1 (Fin.natAdd n₁ j) = rightCubeVertex w.1 j := rfl
      by_cases hwj : w.1 (Fin.natAdd n₁ j) = true
      · have hwRj : rightCubeVertex w.1 j = true := hwj_eq ▸ hwj
        simp only [hwj, hwRj, ↓reduceDIte]
        have hu_wt : cubeWeight (Function.update w.1 (Fin.natAdd n₁ j) false) = p + q := by
          have := cubeWeight_update_false_add_one w.1 (Fin.natAdd n₁ j) hwj
          have := w.2; omega
        have huL : leftCubeVertex (Function.update w.1 (Fin.natAdd n₁ j) false) =
            leftCubeVertex w.1 := leftCubeVertex_update_natAdd w.1 j false
        have huR : rightCubeVertex (Function.update w.1 (Fin.natAdd n₁ j) false) =
            Function.update (rightCubeVertex w.1) j false :=
          rightCubeVertex_update_natAdd w.1 j false
        have hupL : cubeWeight (leftCubeVertex (Function.update w.1 (Fin.natAdd n₁ j) false)) = p :=
          huL ▸ hwL
        have huqR' : cubeWeight (Function.update (rightCubeVertex w.1) j false) = q := by
          have := cubeWeight_update_false_add_one (rightCubeVertex w.1) j hwRj; omega
        simp only [hu_wt, hupL, huqR', ↓reduceDIte]
        have hks : koszulEdgeSign R (Function.update w.1 (Fin.natAdd n₁ j) false) (Fin.natAdd n₁ j) =
            (-1 : R) ^ p * koszulEdgeSign R (Function.update (rightCubeVertex w.1) j false) j := by
          conv_lhs => rw [← appendVertex_left_right (Function.update w.1 (Fin.natAdd n₁ j) false), huL, huR]
          rw [koszulEdgeSign_appendVertex_natAdd, hwL]
        rw [hks, mul_smul, show ∀ (r : R) (f : MultiCircleState R _) (g : MultiCircleState R _),
            blockCircleStateMul f (r • g) = r • blockCircleStateMul f g from fun r f g => by
              funext σ; dsimp [blockCircleStateMul]; ring, map_smul]
        congr 2
        rw [castPermState_blockMul_vertex_congr D₁ D₂ x₁' x₂'
          (Function.update w.1 (Fin.natAdd n₁ j) false) huL huR hupL hwL _ huqR',
          eval_castPermState_congr h t _ (smoothedPerm_disjointUnion_left_right D₁ D₂ w.1)
            (disjointUnion_dartA_natAdd D₁ D₂ j).symm
            (disjointUnion_dartB_natAdd D₁ D₂ j).symm
            (fun e => D₂.dart_ne j ((Fin.natAdd_injective m₂ m₁) e))
            ((D₁.disjointUnion D₂).dart_ne (Fin.natAdd n₁ j))
            (by
              rw [smoothedPerm_step D₂ (rightCubeVertex w.1) j hwRj,
                ← blockPerm_swap_right (m₁ := m₁) (D₂.dartA j) (D₂.dartB j),
                ← blockPerm_mul, mul_one])
            (smoothedPerm_step (D₁.disjointUnion D₂) w.1 (Fin.natAdd n₁ j) hwj)]
        congr 1
        exact blockStateMul_saddle_right h t _ _ _ _ _ (D₂.dart_ne j)
          (smoothedPerm_step D₂ (rightCubeVertex w.1) j hwRj) _ _
      · have hwRj : ¬ rightCubeVertex w.1 j = true := hwj_eq ▸ hwj
        simp only [hwj, hwRj, Bool.false_eq_true, ↓reduceDIte]
        funext σ; simp [castPermState_apply, blockCircleStateMul]
    · simp only [hwL, ↓reduceDIte, smul_zero]
      refine Finset.sum_eq_zero (fun j _ => ?_)
      by_cases hwj : w.1 (Fin.natAdd n₁ j) = true
      · have hu_wt : cubeWeight (Function.update w.1 (Fin.natAdd n₁ j) false) = p + q := by
          have := cubeWeight_update_false_add_one w.1 (Fin.natAdd n₁ j) hwj
          have := w.2; omega
        have hnotp : ¬ cubeWeight (leftCubeVertex (Function.update w.1 (Fin.natAdd n₁ j) false)) = p := by
          rw [leftCubeVertex_update_natAdd]; exact hwL
        simp only [hwj, hu_wt, hnotp, ↓reduceDIte, map_zero, smul_zero]
      · simp only [hwj, Bool.false_eq_true, ↓reduceDIte]

/-- **All-Degree Graded Koszul Leibniz Differential Rule Across `D₁.disjointUnion D₂`**:
`d^{p + q}(x₁ ⊔ x₂) = recast ((d^p x₁) ⊔ x₂) + (-1)^p • (x₁ ⊔ (d^q x₂))`. -/
theorem disjointUnionCochainBilin_leibniz (R : Type u) [CommRing R] (h t : R)
    {n₁ m₁ n₂ m₂ : ℕ} (D₁ : CheckerboardLinkDiagram n₁ m₁) (D₂ : CheckerboardLinkDiagram n₂ m₂)
    (p q : ℕ)
    (x₁ : (D₁.toNatCochainComplex R h t).obj p)
    (x₂ : (D₂.toNatCochainComplex R h t).obj q) :
    ((D₁.disjointUnion D₂).toNatCochainComplex R h t).d (p + q)
        (disjointUnionCochainBilin R h t D₁ D₂ p q x₁ x₂) =
      recastDiagramDegObj h t (D₁.disjointUnion D₂) (by omega : (p + 1) + q = (p + q) + 1)
        (disjointUnionCochainBilin R h t D₁ D₂ (p + 1) q
          ((D₁.toNatCochainComplex R h t).d p x₁) x₂) +
      (-1 : R) ^ p •
        disjointUnionCochainBilin R h t D₁ D₂ p (q + 1)
          x₁ ((D₂.toNatCochainComplex R h t).d q x₂) :=
  disjointUnionCochainMul_leibniz R h t D₁ D₂ p q x₁ x₂

end AllDegreeDisjointUnionCochain

end TruthMines.SmoothPoincare4D
