module

public import TruthMines.Results.ChowdhuryBinaryFormDuality.DualDegreeZeroAndPlaneConic

/-!
# Higher-Dimensional Dual-Degree-One Rank-Deficiency Criteria (`d = 1`, `m = b + e + 2`)

While dual degree one (`d = 1`, `m = b + e + 2`) in the projective plane (`b = 2`, `m = e + 4`)
admits conic left-kernel vectors when `(2 : F) ≠ 0` (every `5`-arc in `PG(2, F)` lies on a unique
conic, and `(e + 4)`-arcs on a conic have nonzero left kernel; in `char(F) = 2` every `(e + 4)`-arc
has a `3`-dimensional alternating bilinear-form left kernel), this module gives **rank-deficiency criteria across the remaining dual-degree-one regimes** (`b ≥ 3`,
`e ≥ 0`, arbitrary field `F`, as well as all-dimension characteristic `2`):

1. **Higher dimensions with positive excess in characteristic `≠ 2` (`b ≥ 3`, `e ≥ 1`, `(2 : F) ≠ 0`)**:
   - Fixing any `(b - 3)`-face `W` of a `b`-row `C = W ∪ {p₀, p₁, p₂}` projects `F^{b+1} / span(v_W)`
     to a `4`-dimensional quotient space containing `e + 5 ≥ 6` arc points `{p₀, p₁, p₂, p₃, p₄, p₅}`
     outside `W`.
   - Applying the sign-free dual-degree-one local linear-form characterization
     (`chowdhury_dualDegreeOne_leftKernel_iff_local_linearForms`) to all `2`-point extensions
     `W ∪ {x, z}` yields the symmetric quadratic compatibility equations `L_{p_a, q}(v_q) = 0`
     (`a ∈ {0, 1, 2, 3}`), forcing the four triple weights `(t₀, t₁, t₂, t₃)` on `{p₀, p₁, p₂, p₃}` to
     be proportional to the quotient basis coordinates of `v_q`
     (`fourPoint_quadratic_weights_proportional`).
   - Comparing `q = p₄` and `q = p₅` forces `t₃ = rescaledWeight v y C = 0` (else `{p₄, p₅} ∪ W`
     would be linearly dependent, contradicting `IsArc v`), proving
     `(chowdhury v e)ᵀ *ᵥ y = 0 ↔ y = 0` uniformly over every field `F` with `(2 : F) ≠ 0`
     (`chowdhury_higherDim_dualDegreeOne_fullRowRank_of_two_ne_zero`).
2. **All-dimension characteristic-`2` universal point-minor left kernel (`(2 : F) = 0` / `[CharP F 2]`,
   all `b ≥ 1`, all `e ≥ 0`, `m = b + e + 2`)**:
   - Because `insertSign F S i = 1` when `(2 : F) = 0`, every arc point `u : Fin m` induces an
     explicit left-kernel vector `charTwoDualDegreeOnePointKernelVec v u` (`C ↦ minor v C u *
     (complementMinorProd v C)⁻¹`), and any `(b + 1)`-subset `B ⊆ Fin m` yields `b + 1` linearly
     independent left-kernel vectors (`chowdhury_dualDegreeOne_charTwo_pointKernel_linearIndependent`).
     In particular, `chowdhury v e` is universally rank-deficient with left-kernel dimension at
     least `b + 1` on every `(b + e + 2)`-arc in characteristic `2`
     (`chowdhury_dualDegreeOne_charTwo_nonzero_leftKernel`).
3. **Higher dimensions at zero excess in characteristic `≠ 2` (`b ≥ 3`, `e = 0`, `m = b + 2`,
   `(2 : F) ≠ 0`)**:
   - Four-triangle cancellation on `(b - 2)`-faces together with Johnson-graph connectivity on
     `b`-subsets of `Fin (b + 2)` (`b ≥ 3`) proves the exact necessary-and-sufficient condition
     `(chowdhury v 0)ᵀ *ᵥ y = 0 ↔ ∃ κ : F, (3 : F) * κ = 0 ∧ ∀ C, y C = κ`
     (`chowdhury_higherDim_dualDegreeOne_zeroExcess_leftKernel_iff`): `chowdhury v 0` has full row
     rank when `(3 : F) ≠ 0` (`char(F) = 0` or `p ≥ 5`), whereas in characteristic `3`
     (`[CharP F 3]`) it has an exact `1`-dimensional constant left kernel that disappears as soon
     as `e ≥ 1`.
4. **Unified all-field `d = 1` theorem (`chowdhury_dualDegreeOne_all_fields_classification`)**:
   packages all four exhaustive branches across every `Field F`, `b ≥ 2`, and `e ≥ 0` at
   `m = b + e + 2`.

**Comparison with Xiang Fan (*arXiv:2610.03740v2*, Section 4.4, Theorem 4.4)**:
In positive characteristic `p > 0`, Fan Theorem 4.4 proves full row rank whenever `b ≥ d + 2` and
`(e + 1)(p - 2) ≥ d + 1`. At `d = 1` (`d + 1 = 2`, `b ≥ 3`), Fan Theorem 4.4 already covers full
row rank for `(b ≥ 3, e ≥ 1, odd p ≥ 3)` and `(b ≥ 3, e = 0, p ≥ 5)`. The results here outside that range include (i) characteristic-`0` full row rank for all `b ≥ 3, e ≥ 0`; (ii) universal rank deficiency of
dimension `≥ b + 1` in characteristic `p = 2` for all `b ≥ 1, e ≥ 0` (where `(e + 1)(2 - 2) = 0 < 2`);
(iii) the exact `1`-dimensional constant left kernel at `(b ≥ 3, e = 0, p = 3)` (proving sharpness
of Fan's `(e + 1)(p - 2) ≥ 2` inequality when `(0 + 1)(3 - 2) = 1 < 2`); and (iv) in `b = 2`
(`DualDegreeZeroAndPlaneConic.lean`), the arc-dependent projective-plane conic criterion for
`char(F) ≠ 2` vs. universal `3`-dimensional alternating-form left kernel in `char(F) = 2` below
Fan's dimension threshold `b ≥ 3`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ChowdhuryBinaryFormDuality

open Finset Matrix TruthMines.Core.LinearAlgebra.ArcMatrix

theorem forall_fin_four {P : Fin 4 → Prop}
    (hZero : P 0) (hOne : P 1) (hTwo : P 2) (hThree : P 3) : ∀ i : Fin 4, P i :=
  Fin.cases hZero (Fin.cases hOne (Fin.cases hTwo (Fin.cases hThree fun i => i.elim0)))

theorem injective_vecFour {α : Type*} {pZero pOne pTwo pThree : α}
    (h01 : pZero ≠ pOne) (h02 : pZero ≠ pTwo) (h03 : pZero ≠ pThree)
    (h12 : pOne ≠ pTwo) (h13 : pOne ≠ pThree) (h23 : pTwo ≠ pThree) :
    Function.Injective ![pZero, pOne, pTwo, pThree] := by
  refine forall_fin_four ?_ ?_ ?_ ?_
  · exact forall_fin_four (fun _ => rfl) (fun h => absurd h h01)
      (fun h => absurd h h02) (fun h => absurd h h03)
  · exact forall_fin_four (fun h => absurd h.symm h01) (fun _ => rfl)
      (fun h => absurd h h12) (fun h => absurd h h13)
  · exact forall_fin_four (fun h => absurd h.symm h02) (fun h => absurd h.symm h12)
      (fun _ => rfl) (fun h => absurd h h23)
  · exact forall_fin_four (fun h => absurd h.symm h03) (fun h => absurd h.symm h13)
      (fun h => absurd h.symm h23) (fun _ => rfl)

/-- Algebraic elimination lemma for the four quotient-`PG(3)` quadratic vanishing equations:
when `(2 : F) ≠ 0` and all four coordinates `α 0, α 1, α 2, α 3` are nonzero, the four triple
weights `(tZero, tOne, tTwo, tThree)` are proportional to `(α 0, α 1, α 2, α 3)`. -/
theorem fourPoint_quadratic_weights_proportional {F : Type*} [Field F]
    (hTwo : (2 : F) ≠ 0) {α : Fin 4 → F} (hαNe : ∀ a : Fin 4, α a ≠ 0)
    {tZero tOne tTwo tThree : F}
    (hZero : (2 : F) * (α 1 * α 2 * tThree + α 1 * α 3 * tTwo + α 2 * α 3 * tOne) = 0)
    (hOne : (2 : F) * (α 0 * α 2 * tThree + α 0 * α 3 * tTwo + α 2 * α 3 * tZero) = 0)
    (hTwoEq : (2 : F) * (α 0 * α 1 * tThree + α 0 * α 3 * tOne + α 1 * α 3 * tZero) = 0)
    (hThree : (2 : F) * (α 0 * α 1 * tTwo + α 0 * α 2 * tOne + α 1 * α 2 * tZero) = 0) :
    tZero = tThree * (α 3)⁻¹ * α 0 ∧
      tOne = tThree * (α 3)⁻¹ * α 1 ∧
      tTwo = tThree * (α 3)⁻¹ * α 2 := by
  have hEqZero := (mul_eq_zero.mp hZero).resolve_left hTwo
  have hEqOne := (mul_eq_zero.mp hOne).resolve_left hTwo
  have hEqTwo := (mul_eq_zero.mp hTwoEq).resolve_left hTwo
  have hEqThree := (mul_eq_zero.mp hThree).resolve_left hTwo
  let uZero : F := tZero * (α 0)⁻¹
  let uOne : F := tOne * (α 1)⁻¹
  let uTwo : F := tTwo * (α 2)⁻¹
  let uThree : F := tThree * (α 3)⁻¹
  have huSumZero : uOne + uTwo + uThree = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hαNe 1) (hαNe 2)) (hαNe 3))
    calc
      α 1 * α 2 * α 3 * (uOne + uTwo + uThree)
        = α 2 * α 3 * (tOne * ((α 1)⁻¹ * α 1)) + α 1 * α 3 * (tTwo * ((α 2)⁻¹ * α 2)) +
            α 1 * α 2 * (tThree * ((α 3)⁻¹ * α 3)) := by
              dsimp [uOne, uTwo, uThree]; ring
      _ = α 1 * α 2 * tThree + α 1 * α 3 * tTwo + α 2 * α 3 * tOne := by
            rw [inv_mul_cancel₀ (hαNe 1), inv_mul_cancel₀ (hαNe 2), inv_mul_cancel₀ (hαNe 3)]
            ring
      _ = α 1 * α 2 * α 3 * 0 := by rw [hEqZero, mul_zero]
  have huSumOne : uZero + uTwo + uThree = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hαNe 0) (hαNe 2)) (hαNe 3))
    calc
      α 0 * α 2 * α 3 * (uZero + uTwo + uThree)
        = α 2 * α 3 * (tZero * ((α 0)⁻¹ * α 0)) + α 0 * α 3 * (tTwo * ((α 2)⁻¹ * α 2)) +
            α 0 * α 2 * (tThree * ((α 3)⁻¹ * α 3)) := by
              dsimp [uZero, uTwo, uThree]; ring
      _ = α 0 * α 2 * tThree + α 0 * α 3 * tTwo + α 2 * α 3 * tZero := by
            rw [inv_mul_cancel₀ (hαNe 0), inv_mul_cancel₀ (hαNe 2), inv_mul_cancel₀ (hαNe 3)]
            ring
      _ = α 0 * α 2 * α 3 * 0 := by rw [hEqOne, mul_zero]
  have huSumTwo : uZero + uOne + uThree = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hαNe 0) (hαNe 1)) (hαNe 3))
    calc
      α 0 * α 1 * α 3 * (uZero + uOne + uThree)
        = α 1 * α 3 * (tZero * ((α 0)⁻¹ * α 0)) + α 0 * α 3 * (tOne * ((α 1)⁻¹ * α 1)) +
            α 0 * α 1 * (tThree * ((α 3)⁻¹ * α 3)) := by
              dsimp [uZero, uOne, uThree]; ring
      _ = α 0 * α 1 * tThree + α 0 * α 3 * tOne + α 1 * α 3 * tZero := by
            rw [inv_mul_cancel₀ (hαNe 0), inv_mul_cancel₀ (hαNe 1), inv_mul_cancel₀ (hαNe 3)]
            ring
      _ = α 0 * α 1 * α 3 * 0 := by rw [hEqTwo, mul_zero]
  have huSumThree : uZero + uOne + uTwo = 0 := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (hαNe 0) (hαNe 1)) (hαNe 2))
    calc
      α 0 * α 1 * α 2 * (uZero + uOne + uTwo)
        = α 1 * α 2 * (tZero * ((α 0)⁻¹ * α 0)) + α 0 * α 2 * (tOne * ((α 1)⁻¹ * α 1)) +
            α 0 * α 1 * (tTwo * ((α 2)⁻¹ * α 2)) := by
              dsimp [uZero, uOne, uTwo]; ring
      _ = α 0 * α 1 * tTwo + α 0 * α 2 * tOne + α 1 * α 2 * tZero := by
            rw [inv_mul_cancel₀ (hαNe 0), inv_mul_cancel₀ (hαNe 1), inv_mul_cancel₀ (hαNe 2)]
            ring
      _ = α 0 * α 1 * α 2 * 0 := by rw [hEqThree, mul_zero]
  have huZeroEq : uZero = uThree := by
    calc
      uZero = (uZero + uOne + uTwo) - (uOne + uTwo + uThree) + uThree := by ring
      _ = uThree := by rw [huSumThree, huSumZero]; ring
  have huOneEq : uOne = uThree := by
    calc
      uOne = (uZero + uOne + uTwo) - (uZero + uTwo + uThree) + uThree := by ring
      _ = uThree := by rw [huSumThree, huSumOne]; ring
  have huTwoEq : uTwo = uThree := by
    calc
      uTwo = (uZero + uOne + uTwo) - (uZero + uOne + uThree) + uThree := by ring
      _ = uThree := by rw [huSumThree, huSumTwo]; ring
  refine ⟨?_, ?_, ?_⟩
  · calc
      tZero = uZero * α 0 := by dsimp [uZero]; rw [mul_assoc, inv_mul_cancel₀ (hαNe 0), mul_one]
      _ = tThree * (α 3)⁻¹ * α 0 := by rw [huZeroEq]
  · calc
      tOne = uOne * α 1 := by dsimp [uOne]; rw [mul_assoc, inv_mul_cancel₀ (hαNe 1), mul_one]
      _ = tThree * (α 3)⁻¹ * α 1 := by rw [huOneEq]
  · calc
      tTwo = uTwo * α 2 := by dsimp [uTwo]; rw [mul_assoc, inv_mul_cancel₀ (hαNe 2), mul_one]
      _ = tThree * (α 3)⁻¹ * α 2 := by rw [huTwoEq]

/-- Any `4` pairwise-distinct points outside a `(b - 3)`-subset `W` of an arc `v`, together with
`W`, form a `(b + 1) × (b + 1)` submatrix of `v` with nonzero determinant. -/
theorem quotientFourSpace_det_ne_zero {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {W : Finset (Fin m)} (hW : W.card + 3 = b)
    {pts : Fin 4 → Fin m} (hNotW : ∀ a : Fin 4, pts a ∉ W) (hPtsInj : Function.Injective pts) :
    (Matrix.of fun r : Fin (b + 1) =>
      v (Fin.append pts (W.orderEmbOfFin rfl)
        (Fin.cast (by omega : b + 1 = 4 + W.card) r))).det ≠ 0 := by
  let idx : Fin (b + 1) → Fin m := fun r =>
    Fin.append pts (W.orderEmbOfFin rfl) (Fin.cast (by omega : b + 1 = 4 + W.card) r)
  have hTupleInj : Function.Injective (Fin.append pts (W.orderEmbOfFin rfl)) := by
    intro a₁ a₂
    refine Fin.addCases (fun i₁ => ?_) (fun j₁ => ?_) a₁
    · refine Fin.addCases (fun i₂ hEq => ?_) (fun j₂ hEq => ?_) a₂
      · simp only [Fin.append_left] at hEq
        exact congrArg (Fin.castAdd W.card) (hPtsInj hEq)
      · simp only [Fin.append_left, Fin.append_right] at hEq
        exact absurd (hEq ▸ Finset.orderEmbOfFin_mem W rfl j₂) (hNotW i₁)
    · refine Fin.addCases (fun i₂ hEq => ?_) (fun j₂ hEq => ?_) a₂
      · simp only [Fin.append_left, Fin.append_right] at hEq
        exact absurd (hEq.symm ▸ Finset.orderEmbOfFin_mem W rfl j₁) (hNotW i₂)
      · simp only [Fin.append_right] at hEq
        exact congrArg (Fin.natAdd 4) ((W.orderEmbOfFin rfl).injective hEq)
  have hInj : Function.Injective idx := by
    intro r₁ r₂ hEq
    have hCastEq := hTupleInj hEq
    exact Fin.ext (by simpa using congrArg Fin.val hCastEq)
  exact hv.2 ⟨idx, hInj⟩

/-- Expanding a fifth arc point `q ∉ W` (`q ≠ basePts a`) in the `(b + 1)`-point arc basis
`basePts ∪ W` produces four strictly nonzero coordinates `α 0, α 1, α 2, α 3`. -/
theorem quotientFourSpace_point_decomposition {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {W : Finset (Fin m)} (hW : W.card + 3 = b)
    {basePts : Fin 4 → Fin m} (hBaseNotW : ∀ a : Fin 4, basePts a ∉ W)
    (hBaseInj : Function.Injective basePts)
    {q : Fin m} (hqNotW : q ∉ W) (hqNeBase : ∀ a : Fin 4, q ≠ basePts a) :
    ∃ (α : Fin 4 → F) (γ : Fin W.card → F),
      v q = α 0 • v (basePts 0) + α 1 • v (basePts 1) + α 2 • v (basePts 2) +
        α 3 • v (basePts 3) + ∑ j : Fin W.card, γ j • v (W.orderEmbOfFin rfl j) ∧
      ∀ a : Fin 4, α a ≠ 0 := by
  let B : Matrix (Fin (b + 1)) (Fin (b + 1)) F :=
    Matrix.of fun r =>
      v (Fin.append basePts (W.orderEmbOfFin rfl)
        (Fin.cast (by omega : b + 1 = 4 + W.card) r))
  have hDetBt : Bᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact quotientFourSpace_det_ne_zero hv hW hBaseNotW hBaseInj
  obtain ⟨cVec, hcVec⟩ := exists_mulVec_eq_of_det_ne_zero hDetBt (v q)
  let eCast : Fin (4 + W.card) ≃ Fin (b + 1) :=
    (Fin.castOrderIso (by omega : 4 + W.card = b + 1)).toEquiv
  let α : Fin 4 → F := fun a => cVec (eCast (Fin.castAdd W.card a))
  let γ : Fin W.card → F := fun j => cVec (eCast (Fin.natAdd 4 j))
  have hvqEq : v q = α 0 • v (basePts 0) + α 1 • v (basePts 1) + α 2 • v (basePts 2) +
      α 3 • v (basePts 3) + ∑ j : Fin W.card, γ j • v (W.orderEmbOfFin rfl j) := by
    ext col
    have hAt := congrFun hcVec col
    simp only [mulVec, dotProduct, transpose_apply] at hAt
    rw [← hAt, ← eCast.sum_comp, Fin.sum_univ_add]
    have hLeftTerm : ∀ a : Fin 4,
        B (eCast (Fin.castAdd W.card a)) col * cVec (eCast (Fin.castAdd W.card a)) =
          α a * v (basePts a) col := by
      intro a
      have hCastId :
          Fin.cast (by omega : b + 1 = 4 + W.card) (eCast (Fin.castAdd W.card a)) =
            Fin.castAdd W.card a := by ext; rfl
      simp only [B, of_apply, hCastId, Fin.append_left, α, mul_comm]
    have hRightTerm : ∀ j : Fin W.card,
        B (eCast (Fin.natAdd 4 j)) col * cVec (eCast (Fin.natAdd 4 j)) =
          γ j * v (W.orderEmbOfFin rfl j) col := by
      intro j
      have hCastId :
          Fin.cast (by omega : b + 1 = 4 + W.card) (eCast (Fin.natAdd 4 j)) =
            Fin.natAdd 4 j := by ext; rfl
      simp only [B, of_apply, hCastId, Fin.append_right, γ, mul_comm]
    rw [Fin.sum_univ_four, hLeftTerm 0, hLeftTerm 1, hLeftTerm 2, hLeftTerm 3,
      sum_congr rfl fun j _ => hRightTerm j]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_assoc]
  have hαNe : ∀ a : Fin 4, α a ≠ 0 := by
    intro a hαZ
    let ptsAlt : Fin 4 → Fin m := Function.update basePts a q
    have hPtsAltNotW : ∀ x : Fin 4, ptsAlt x ∉ W := by
      intro x
      by_cases hxa : x = a
      · subst hxa; simp [ptsAlt, hqNotW]
      · simp [ptsAlt, hxa, hBaseNotW x]
    have hPtsAltInj : Function.Injective ptsAlt := by
      intro x₁ x₂ hxEq
      by_cases h₁ : x₁ = a
      · by_cases h₂ : x₂ = a
        · exact h₁.trans h₂.symm
        · subst h₁
          simp only [ptsAlt, Function.update_self, Function.update_of_ne h₂] at hxEq
          exact absurd hxEq (hqNeBase x₂)
      · by_cases h₂ : x₂ = a
        · subst h₂
          simp only [ptsAlt, Function.update_self, Function.update_of_ne h₁] at hxEq
          exact absurd hxEq.symm (hqNeBase x₁)
        · simp only [ptsAlt, Function.update_of_ne h₁, Function.update_of_ne h₂] at hxEq
          exact hBaseInj hxEq
    let BAlt : Matrix (Fin (b + 1)) (Fin (b + 1)) F :=
      Matrix.of fun r =>
        v (Fin.append ptsAlt (W.orderEmbOfFin rfl)
          (Fin.cast (by omega : b + 1 = 4 + W.card) r))
    have hDetBAlt : BAltᵀ.det ≠ 0 := by
      rw [det_transpose]
      exact quotientFourSpace_det_ne_zero hv hW hPtsAltNotW hPtsAltInj
    let dVec : Fin (b + 1) → F := fun r =>
      Fin.append (Function.update α a (-1)) γ (Fin.cast (by omega : b + 1 = 4 + W.card) r)
    have hdZero : BAltᵀ.mulVec dVec = 0 := by
      ext col
      simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply]
      rw [← eCast.sum_comp, Fin.sum_univ_add]
      have hL : ∀ x : Fin 4,
          BAlt (eCast (Fin.castAdd W.card x)) col * dVec (eCast (Fin.castAdd W.card x)) =
            Function.update α a (-1) x * v (ptsAlt x) col := by
        intro x
        have hC : Fin.cast (by omega : b + 1 = 4 + W.card) (eCast (Fin.castAdd W.card x)) =
            Fin.castAdd W.card x := by ext; rfl
        simp only [BAlt, dVec, of_apply, hC, Fin.append_left, mul_comm]
      have hR : ∀ j : Fin W.card,
          BAlt (eCast (Fin.natAdd 4 j)) col * dVec (eCast (Fin.natAdd 4 j)) =
            γ j * v (W.orderEmbOfFin rfl j) col := by
        intro j
        have hC : Fin.cast (by omega : b + 1 = 4 + W.card) (eCast (Fin.natAdd 4 j)) =
            Fin.natAdd 4 j := by ext; rfl
        simp only [BAlt, dVec, of_apply, hC, Fin.append_right, mul_comm]
      rw [sum_congr rfl fun x _ => hL x, sum_congr rfl fun j _ => hR j]
      have hUpdateSum :
          (∑ x : Fin 4, Function.update α a (-1) x * v (ptsAlt x) col) =
            (∑ x : Fin 4, α x * v (basePts x) col) - α a * v (basePts a) col - v q col := by
        rw [← sum_erase_add _ _ (mem_univ a), ← sum_erase_add _ _ (mem_univ a)]
        have hEraseEq :
            (∑ x ∈ univ.erase a, Function.update α a (-1) x * v (ptsAlt x) col) =
              ∑ x ∈ univ.erase a, α x * v (basePts x) col := by
          refine sum_congr rfl fun x hx => ?_
          have hxa : x ≠ a := (mem_erase.mp hx).1
          simp [ptsAlt, Function.update_of_ne hxa]
        rw [hEraseEq]
        simp only [ptsAlt, Function.update_self]
        ring
      rw [hUpdateSum, hαZ, zero_mul, sub_zero]
      have hAtQ := congrFun hvqEq col
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply] at hAtQ
      rw [Fin.sum_univ_four, hAtQ]
      ring
    have hdAllZero := mulVec_eq_zero_of_det_ne_zero hDetBAlt hdZero
    have hdAt := congrFun hdAllZero (eCast (Fin.castAdd W.card a))
    have hC : Fin.cast (by omega : b + 1 = 4 + W.card) (eCast (Fin.castAdd W.card a)) =
        Fin.castAdd W.card a := by ext; rfl
    simp only [dVec, hC, Fin.append_left, Function.update_self, Pi.zero_apply] at hdAt
    exact neg_ne_zero.mpr one_ne_zero hdAt
  exact ⟨α, γ, hvqEq, hαNe⟩

/-- Constructing a `b`-element row by adjoining three pairwise-distinct points outside a
`(b - 3)`-subset `W`. -/
def tripleRow {m b : ℕ} (W : Finset (Fin m)) (hW : W.card + 3 = b)
    (x y z : Fin m) (hx : x ∉ W) (hy : y ∉ W) (hz : z ∉ W)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) : Row m b :=
  ⟨insert x (insert y (insert z W)), by
    rw [card_insert_of_notMem (by simp [hx, hxy, hxz]),
      card_insert_of_notMem (by simp [hy, hyz]),
      card_insert_of_notMem hz, hW]⟩

theorem insert_three_rot {α : Type*} [DecidableEq α] (a b c : α) (W : Finset α) :
    insert c (insert a (insert b W)) = insert a (insert b (insert c W)) := by
  rw [insert_comm c a, insert_comm c b]

theorem insert_three_swap {α : Type*} [DecidableEq α] (a b c : α) (W : Finset α) :
    insert b (insert a (insert c W)) = insert a (insert b (insert c W)) :=
  insert_comm b a _

theorem insert_three_outer {α : Type*} [DecidableEq α] (a b c : α) (W : Finset α) :
    insert a (insert b (insert c W)) = insert c (insert b (insert a W)) := by
  rw [insert_comm a b, insert_comm a c, insert_comm b c]

theorem rescaledWeight_eq_of_val_eq {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F)
    {CLeft CRight : Row m b} (h : CLeft.val = CRight.val) :
    rescaledWeight v y CLeft = rescaledWeight v y CRight :=
  congrArg (rescaledWeight v y) (Subtype.ext h)

/-- Core `6`-point quotient-`PG(3)` rigidity theorem above any `(b - 3)`-face `W`:
if `y` satisfies the sign-free dual-degree-one local linear-form equations and `p₀, ..., p₅` are
six pairwise-distinct points outside `W`, then `rescaledWeight v y (W ∪ {p₀, p₁, p₂}) = 0`. -/
theorem quotientFourSpace_tripleWeight_eq_zero {F : Type*} [Field F] {m b : ℕ}
    (hTwo : (2 : F) ≠ 0) {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F)
    (hLin : ∀ (S : Finset (Fin m)) (hS : S.card + 1 = b),
      ∃! L : (Fin (b + 1) → F) →ₗ[F] F,
        (∀ s ∈ S, L (v s) = 0) ∧
          ∀ (i : Fin m) (hi : i ∉ S),
            rescaledWeight v y ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ = L (v i))
    (W : Finset (Fin m)) (hWCard : W.card + 3 = b)
    {pZero pOne pTwo pThree pFour pFive : Fin m}
    (hpZeroNotW : pZero ∉ W) (hpOneNotW : pOne ∉ W) (hpTwoNotW : pTwo ∉ W)
    (hpThreeNotW : pThree ∉ W) (hpFourNotW : pFour ∉ W) (hpFiveNotW : pFive ∉ W)
    (hpOneNeZero : pOne ≠ pZero) (hpTwoNeZero : pTwo ≠ pZero) (hpTwoNeOne : pTwo ≠ pOne)
    (hpThreeNeZero : pThree ≠ pZero) (hpThreeNeOne : pThree ≠ pOne) (hpThreeNeTwo : pThree ≠ pTwo)
    (hpFourNeZero : pFour ≠ pZero) (hpFourNeOne : pFour ≠ pOne)
    (hpFourNeTwo : pFour ≠ pTwo) (hpFourNeThree : pFour ≠ pThree)
    (hpFiveNeZero : pFive ≠ pZero) (hpFiveNeOne : pFive ≠ pOne)
    (hpFiveNeTwo : pFive ≠ pTwo) (hpFiveNeThree : pFive ≠ pThree) (hpFiveNeFour : pFive ≠ pFour) :
    rescaledWeight v y
      (tripleRow W hWCard pZero pOne pTwo hpZeroNotW hpOneNotW hpTwoNotW
        hpOneNeZero.symm hpTwoNeZero.symm hpTwoNeOne.symm) = 0 := by
  obtain ⟨tZero, htZero⟩ : ∃ t : F,
      rescaledWeight v y (tripleRow W hWCard pOne pTwo pThree hpOneNotW hpTwoNotW hpThreeNotW
        hpTwoNeOne.symm hpThreeNeOne.symm hpThreeNeTwo.symm) = t := ⟨_, rfl⟩
  obtain ⟨tOne, htOne⟩ : ∃ t : F,
      rescaledWeight v y (tripleRow W hWCard pZero pTwo pThree hpZeroNotW hpTwoNotW hpThreeNotW
        hpTwoNeZero.symm hpThreeNeZero.symm hpThreeNeTwo.symm) = t := ⟨_, rfl⟩
  obtain ⟨tTwo, htTwo⟩ : ∃ t : F,
      rescaledWeight v y (tripleRow W hWCard pZero pOne pThree hpZeroNotW hpOneNotW hpThreeNotW
        hpOneNeZero.symm hpThreeNeZero.symm hpThreeNeOne.symm) = t := ⟨_, rfl⟩
  obtain ⟨tThree, htThree⟩ : ∃ t : F,
      rescaledWeight v y (tripleRow W hWCard pZero pOne pTwo hpZeroNotW hpOneNotW hpTwoNotW
        hpOneNeZero.symm hpTwoNeZero.symm hpTwoNeOne.symm) = t := ⟨_, rfl⟩
  rw [htThree]
  have hPairForm : ∀ (x z : Fin m) (hx : x ∉ W) (hz : z ∉ W) (hxz : x ≠ z),
      ∃ L : (Fin (b + 1) → F) →ₗ[F] F,
        L (v x) = 0 ∧ L (v z) = 0 ∧ (∀ w ∈ W, L (v w) = 0) ∧
        ∀ (t : Fin m) (htW : t ∉ W) (htx : t ≠ x) (htz : t ≠ z),
          L (v t) = rescaledWeight v y (tripleRow W hWCard t x z htW hx hz htx htz hxz) := by
    intro x z hx hz hxz
    let S : Finset (Fin m) := insert x (insert z W)
    have hSCard : S.card + 1 = b := by
      rw [card_insert_of_notMem (by simp [hx, hxz]), card_insert_of_notMem hz]; omega
    obtain ⟨L, ⟨hLS, hLEval⟩, _⟩ := hLin S hSCard
    refine ⟨L, hLS x (mem_insert_self x _),
      hLS z (mem_insert_of_mem (mem_insert_self z W)),
      fun w hw => hLS w (mem_insert_of_mem (mem_insert_of_mem hw)), ?_⟩
    intro t htW htx htz
    have htNotS : t ∉ S := by simp [S, htW, htx, htz]
    exact (hLEval t htNotS).symm
  obtain ⟨L01, hL01_0, hL01_1, hL01_W, hL01_ev⟩ :=
    hPairForm pZero pOne hpZeroNotW hpOneNotW hpOneNeZero.symm
  obtain ⟨L02, hL02_0, hL02_2, hL02_W, hL02_ev⟩ :=
    hPairForm pZero pTwo hpZeroNotW hpTwoNotW hpTwoNeZero.symm
  obtain ⟨L03, hL03_0, hL03_3, hL03_W, hL03_ev⟩ :=
    hPairForm pZero pThree hpZeroNotW hpThreeNotW hpThreeNeZero.symm
  obtain ⟨L12, hL12_1, hL12_2, hL12_W, hL12_ev⟩ :=
    hPairForm pOne pTwo hpOneNotW hpTwoNotW hpTwoNeOne.symm
  obtain ⟨L13, hL13_1, hL13_3, hL13_W, hL13_ev⟩ :=
    hPairForm pOne pThree hpOneNotW hpThreeNotW hpThreeNeOne.symm
  obtain ⟨L23, hL23_2, hL23_3, hL23_W, hL23_ev⟩ :=
    hPairForm pTwo pThree hpTwoNotW hpThreeNotW hpThreeNeTwo.symm
  have h01_2 : L01 (v pTwo) = tThree := by
    rw [hL01_ev pTwo hpTwoNotW hpTwoNeZero hpTwoNeOne, ← htThree]
    exact rescaledWeight_eq_of_val_eq v y (insert_three_rot pZero pOne pTwo W)
  have h01_3 : L01 (v pThree) = tTwo := by
    rw [hL01_ev pThree hpThreeNotW hpThreeNeZero hpThreeNeOne, ← htTwo]
    exact rescaledWeight_eq_of_val_eq v y (insert_three_rot pZero pOne pThree W)
  have h02_1 : L02 (v pOne) = tThree := by
    rw [hL02_ev pOne hpOneNotW hpOneNeZero hpTwoNeOne.symm, ← htThree]
    exact rescaledWeight_eq_of_val_eq v y (insert_three_swap pZero pOne pTwo W)
  have h02_3 : L02 (v pThree) = tOne := by
    rw [hL02_ev pThree hpThreeNotW hpThreeNeZero hpThreeNeTwo, ← htOne]
    exact rescaledWeight_eq_of_val_eq v y (insert_three_rot pZero pTwo pThree W)
  have h03_1 : L03 (v pOne) = tTwo := by
    rw [hL03_ev pOne hpOneNotW hpOneNeZero hpThreeNeOne.symm, ← htTwo]
    exact rescaledWeight_eq_of_val_eq v y (insert_three_swap pZero pOne pThree W)
  have h03_2 : L03 (v pTwo) = tOne := by
    rw [hL03_ev pTwo hpTwoNotW hpTwoNeZero hpThreeNeTwo.symm, ← htOne]
    exact rescaledWeight_eq_of_val_eq v y (insert_three_swap pZero pTwo pThree W)
  have h12_0 : L12 (v pZero) = tThree := by
    rw [hL12_ev pZero hpZeroNotW hpOneNeZero.symm hpTwoNeZero.symm, htThree]
  have h12_3 : L12 (v pThree) = tZero := by
    rw [hL12_ev pThree hpThreeNotW hpThreeNeOne hpThreeNeTwo, ← htZero]
    exact rescaledWeight_eq_of_val_eq v y (insert_three_rot pOne pTwo pThree W)
  have h13_0 : L13 (v pZero) = tTwo := by
    rw [hL13_ev pZero hpZeroNotW hpOneNeZero.symm hpThreeNeZero.symm, htTwo]
  have h13_2 : L13 (v pTwo) = tZero := by
    rw [hL13_ev pTwo hpTwoNotW hpTwoNeOne hpThreeNeTwo.symm, ← htZero]
    exact rescaledWeight_eq_of_val_eq v y (insert_three_swap pOne pTwo pThree W)
  have h23_0 : L23 (v pZero) = tOne := by
    rw [hL23_ev pZero hpZeroNotW hpTwoNeZero.symm hpThreeNeZero.symm, htOne]
  have h23_1 : L23 (v pOne) = tZero := by
    rw [hL23_ev pOne hpOneNotW hpTwoNeOne.symm hpThreeNeOne.symm, htZero]
  let basePts : Fin 4 → Fin m := ![pZero, pOne, pTwo, pThree]
  have hBaseNotW : ∀ a : Fin 4, basePts a ∉ W :=
    forall_fin_four hpZeroNotW hpOneNotW hpTwoNotW hpThreeNotW
  have hBaseInj : Function.Injective basePts :=
    injective_vecFour hpOneNeZero.symm hpTwoNeZero.symm hpThreeNeZero.symm
      hpTwoNeOne.symm hpThreeNeOne.symm hpThreeNeTwo.symm
  have hProportional : ∀ (q : Fin m) (hqNotW : q ∉ W)
      (hq0 : q ≠ pZero) (hq1 : q ≠ pOne) (hq2 : q ≠ pTwo) (hq3 : q ≠ pThree)
      (α : Fin 4 → F) (γ : Fin W.card → F),
      v q = α 0 • v pZero + α 1 • v pOne + α 2 • v pTwo + α 3 • v pThree +
        ∑ j : Fin W.card, γ j • v (W.orderEmbOfFin rfl j) →
      (∀ a : Fin 4, α a ≠ 0) →
        tZero = tThree * (α 3)⁻¹ * α 0 ∧
          tOne = tThree * (α 3)⁻¹ * α 1 ∧
          tTwo = tThree * (α 3)⁻¹ * α 2 := by
    intro q hqNotW hq0 hq1 hq2 hq3 α γ hvq hαNe
    obtain ⟨L0q, hL0q_0, hL0q_q, hL0q_W, hL0q_ev⟩ :=
      hPairForm pZero q hpZeroNotW hqNotW hq0.symm
    obtain ⟨L1q, hL1q_1, hL1q_q, hL1q_W, hL1q_ev⟩ :=
      hPairForm pOne q hpOneNotW hqNotW hq1.symm
    obtain ⟨L2q, hL2q_2, hL2q_q, hL2q_W, hL2q_ev⟩ :=
      hPairForm pTwo q hpTwoNotW hqNotW hq2.symm
    obtain ⟨L3q, hL3q_3, hL3q_q, hL3q_W, hL3q_ev⟩ :=
      hPairForm pThree q hpThreeNotW hqNotW hq3.symm
    have h0q_1 : L0q (v pOne) = L01 (v q) := by
      rw [hL0q_ev pOne hpOneNotW hpOneNeZero hq1.symm, hL01_ev q hqNotW hq0 hq1]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_outer pOne pZero q W)
    have h0q_2 : L0q (v pTwo) = L02 (v q) := by
      rw [hL0q_ev pTwo hpTwoNotW hpTwoNeZero hq2.symm, hL02_ev q hqNotW hq0 hq2]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_outer pTwo pZero q W)
    have h0q_3 : L0q (v pThree) = L03 (v q) := by
      rw [hL0q_ev pThree hpThreeNotW hpThreeNeZero hq3.symm, hL03_ev q hqNotW hq0 hq3]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_outer pThree pZero q W)
    have h1q_0 : L1q (v pZero) = L01 (v q) := by
      rw [hL1q_ev pZero hpZeroNotW hpOneNeZero.symm hq0.symm, hL01_ev q hqNotW hq0 hq1]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_rot pZero pOne q W).symm
    have h1q_2 : L1q (v pTwo) = L12 (v q) := by
      rw [hL1q_ev pTwo hpTwoNotW hpTwoNeOne hq2.symm, hL12_ev q hqNotW hq1 hq2]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_outer pTwo pOne q W)
    have h1q_3 : L1q (v pThree) = L13 (v q) := by
      rw [hL1q_ev pThree hpThreeNotW hpThreeNeOne hq3.symm, hL13_ev q hqNotW hq1 hq3]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_outer pThree pOne q W)
    have h2q_0 : L2q (v pZero) = L02 (v q) := by
      rw [hL2q_ev pZero hpZeroNotW hpTwoNeZero.symm hq0.symm, hL02_ev q hqNotW hq0 hq2]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_rot pZero pTwo q W).symm
    have h2q_1 : L2q (v pOne) = L12 (v q) := by
      rw [hL2q_ev pOne hpOneNotW hpTwoNeOne.symm hq1.symm, hL12_ev q hqNotW hq1 hq2]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_rot pOne pTwo q W).symm
    have h2q_3 : L2q (v pThree) = L23 (v q) := by
      rw [hL2q_ev pThree hpThreeNotW hpThreeNeTwo hq3.symm, hL23_ev q hqNotW hq2 hq3]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_outer pThree pTwo q W)
    have h3q_0 : L3q (v pZero) = L03 (v q) := by
      rw [hL3q_ev pZero hpZeroNotW hpThreeNeZero.symm hq0.symm, hL03_ev q hqNotW hq0 hq3]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_rot pZero pThree q W).symm
    have h3q_1 : L3q (v pOne) = L13 (v q) := by
      rw [hL3q_ev pOne hpOneNotW hpThreeNeOne.symm hq1.symm, hL13_ev q hqNotW hq1 hq3]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_rot pOne pThree q W).symm
    have h3q_2 : L3q (v pTwo) = L23 (v q) := by
      rw [hL3q_ev pTwo hpTwoNotW hpThreeNeTwo.symm hq2.symm, hL23_ev q hqNotW hq2 hq3]
      exact rescaledWeight_eq_of_val_eq v y
        (insert_three_rot pTwo pThree q W).symm
    have hEvalLin : ∀ (L : (Fin (b + 1) → F) →ₗ[F] F), (∀ w ∈ W, L (v w) = 0) →
        L (v q) = α 0 * L (v pZero) + α 1 * L (v pOne) + α 2 * L (v pTwo) + α 3 * L (v pThree) := by
      intro L hLW
      rw [hvq]
      have hSumW : L (∑ j : Fin W.card, γ j • v (W.orderEmbOfFin rfl j)) = 0 := by
        rw [map_sum]
        refine sum_eq_zero fun j _ => ?_
        rw [map_smul, hLW _ (Finset.orderEmbOfFin_mem W rfl j), smul_zero]
      simp only [map_add, map_smul, smul_eq_mul, hSumW, add_zero]
    apply fourPoint_quadratic_weights_proportional hTwo hαNe
    · have h := hEvalLin L0q hL0q_W
      rw [hL0q_q, hL0q_0, h0q_1, h0q_2, h0q_3,
        hEvalLin L01 hL01_W, hEvalLin L02 hL02_W, hEvalLin L03 hL03_W,
        hL01_0, hL01_1, h01_2, h01_3, hL02_0, h02_1, hL02_2, h02_3,
        hL03_0, h03_1, h03_2, hL03_3] at h
      calc
        (2 : F) * (α 1 * α 2 * tThree + α 1 * α 3 * tTwo + α 2 * α 3 * tOne)
          = α 0 * 0 + α 1 * (α 0 * 0 + α 1 * 0 + α 2 * tThree + α 3 * tTwo) +
              α 2 * (α 0 * 0 + α 1 * tThree + α 2 * 0 + α 3 * tOne) +
              α 3 * (α 0 * 0 + α 1 * tTwo + α 2 * tOne + α 3 * 0) := by ring
        _ = 0 := h.symm
    · have h := hEvalLin L1q hL1q_W
      rw [hL1q_q, h1q_0, hL1q_1, h1q_2, h1q_3,
        hEvalLin L01 hL01_W, hEvalLin L12 hL12_W, hEvalLin L13 hL13_W,
        hL01_0, hL01_1, h01_2, h01_3, h12_0, hL12_1, hL12_2, h12_3,
        h13_0, hL13_1, h13_2, hL13_3] at h
      calc
        (2 : F) * (α 0 * α 2 * tThree + α 0 * α 3 * tTwo + α 2 * α 3 * tZero)
          = α 0 * (α 0 * 0 + α 1 * 0 + α 2 * tThree + α 3 * tTwo) + α 1 * 0 +
              α 2 * (α 0 * tThree + α 1 * 0 + α 2 * 0 + α 3 * tZero) +
              α 3 * (α 0 * tTwo + α 1 * 0 + α 2 * tZero + α 3 * 0) := by ring
        _ = 0 := h.symm
    · have h := hEvalLin L2q hL2q_W
      rw [hL2q_q, h2q_0, h2q_1, hL2q_2, h2q_3,
        hEvalLin L02 hL02_W, hEvalLin L12 hL12_W, hEvalLin L23 hL23_W,
        hL02_0, h02_1, hL02_2, h02_3, h12_0, hL12_1, hL12_2, h12_3,
        h23_0, h23_1, hL23_2, hL23_3] at h
      calc
        (2 : F) * (α 0 * α 1 * tThree + α 0 * α 3 * tOne + α 1 * α 3 * tZero)
          = α 0 * (α 0 * 0 + α 1 * tThree + α 2 * 0 + α 3 * tOne) +
              α 1 * (α 0 * tThree + α 1 * 0 + α 2 * 0 + α 3 * tZero) + α 2 * 0 +
              α 3 * (α 0 * tOne + α 1 * tZero + α 2 * 0 + α 3 * 0) := by ring
        _ = 0 := h.symm
    · have h := hEvalLin L3q hL3q_W
      rw [hL3q_q, h3q_0, h3q_1, h3q_2, hL3q_3,
        hEvalLin L03 hL03_W, hEvalLin L13 hL13_W, hEvalLin L23 hL23_W,
        hL03_0, h03_1, h03_2, hL03_3, h13_0, hL13_1, h13_2, hL13_3,
        h23_0, h23_1, hL23_2, hL23_3] at h
      calc
        (2 : F) * (α 0 * α 1 * tTwo + α 0 * α 2 * tOne + α 1 * α 2 * tZero)
          = α 0 * (α 0 * 0 + α 1 * tTwo + α 2 * tOne + α 3 * 0) +
              α 1 * (α 0 * tTwo + α 1 * 0 + α 2 * tZero + α 3 * 0) +
              α 2 * (α 0 * tOne + α 1 * tZero + α 2 * 0 + α 3 * 0) + α 3 * 0 := by ring
        _ = 0 := h.symm
  have hpFourNeBase : ∀ a : Fin 4, pFour ≠ basePts a :=
    forall_fin_four hpFourNeZero hpFourNeOne hpFourNeTwo hpFourNeThree
  have hpFiveNeBase : ∀ a : Fin 4, pFive ≠ basePts a :=
    forall_fin_four hpFiveNeZero hpFiveNeOne hpFiveNeTwo hpFiveNeThree
  obtain ⟨α, γFour, hvFour, hαNe⟩ :=
    quotientFourSpace_point_decomposition hv hWCard hBaseNotW hBaseInj hpFourNotW hpFourNeBase
  obtain ⟨β, γFive, hvFive, hβNe⟩ :=
    quotientFourSpace_point_decomposition hv hWCard hBaseNotW hBaseInj hpFiveNotW hpFiveNeBase
  have ⟨ht0α, ht1α, ht2α⟩ := hProportional pFour hpFourNotW
    hpFourNeZero hpFourNeOne hpFourNeTwo hpFourNeThree α γFour hvFour hαNe
  have ⟨ht0β, ht1β, ht2β⟩ := hProportional pFive hpFiveNotW
    hpFiveNeZero hpFiveNeOne hpFiveNeTwo hpFiveNeThree β γFive hvFive hβNe
  by_contra htThreeNe
  let lam : F := β 3 * (α 3)⁻¹
  have hβEqLam : ∀ a : Fin 4, β a = lam * α a := by
    refine forall_fin_four ?_ ?_ ?_ ?_
    · apply mul_left_cancel₀ (mul_ne_zero htThreeNe (inv_ne_zero (hβNe 3)))
      calc
        tThree * (β 3)⁻¹ * β 0 = tZero := ht0β.symm
        _ = tThree * (α 3)⁻¹ * α 0 := ht0α
        _ = tThree * ((β 3)⁻¹ * β 3) * (α 3)⁻¹ * α 0 := by
              rw [inv_mul_cancel₀ (hβNe 3), mul_one]
        _ = tThree * (β 3)⁻¹ * (lam * α 0) := by dsimp [lam]; ring
    · apply mul_left_cancel₀ (mul_ne_zero htThreeNe (inv_ne_zero (hβNe 3)))
      calc
        tThree * (β 3)⁻¹ * β 1 = tOne := ht1β.symm
        _ = tThree * (α 3)⁻¹ * α 1 := ht1α
        _ = tThree * ((β 3)⁻¹ * β 3) * (α 3)⁻¹ * α 1 := by
              rw [inv_mul_cancel₀ (hβNe 3), mul_one]
        _ = tThree * (β 3)⁻¹ * (lam * α 1) := by dsimp [lam]; ring
    · apply mul_left_cancel₀ (mul_ne_zero htThreeNe (inv_ne_zero (hβNe 3)))
      calc
        tThree * (β 3)⁻¹ * β 2 = tTwo := ht2β.symm
        _ = tThree * (α 3)⁻¹ * α 2 := ht2α
        _ = tThree * ((β 3)⁻¹ * β 3) * (α 3)⁻¹ * α 2 := by
              rw [inv_mul_cancel₀ (hβNe 3), mul_one]
        _ = tThree * (β 3)⁻¹ * (lam * α 2) := by dsimp [lam]; ring
    · dsimp [lam]
      rw [mul_assoc, inv_mul_cancel₀ (hαNe 3), mul_one]
  let ptsDep : Fin 4 → Fin m := ![pFive, pFour, pTwo, pThree]
  have hPtsDepNotW : ∀ a : Fin 4, ptsDep a ∉ W :=
    forall_fin_four hpFiveNotW hpFourNotW hpTwoNotW hpThreeNotW
  have hPtsDepInj : Function.Injective ptsDep :=
    injective_vecFour hpFiveNeFour hpFiveNeTwo hpFiveNeThree
      hpFourNeTwo hpFourNeThree hpThreeNeTwo.symm
  let BDep : Matrix (Fin (b + 1)) (Fin (b + 1)) F :=
    Matrix.of fun r =>
      v (Fin.append ptsDep (W.orderEmbOfFin rfl)
        (Fin.cast (by omega : b + 1 = 4 + W.card) r))
  have hDetBDep : BDepᵀ.det ≠ 0 := by
    rw [det_transpose]
    exact quotientFourSpace_det_ne_zero hv hWCard hPtsDepNotW hPtsDepInj
  let eCast : Fin (4 + W.card) ≃ Fin (b + 1) :=
    (Fin.castOrderIso (by omega : 4 + W.card = b + 1)).toEquiv
  let dDep : Fin (b + 1) → F := fun r =>
    Fin.append ![-1, lam, 0, 0] (fun j => γFive j - lam * γFour j)
      (Fin.cast (by omega : b + 1 = 4 + W.card) r)
  have hdDepZero : BDepᵀ.mulVec dDep = 0 := by
    ext col
    simp only [mulVec, dotProduct, transpose_apply, Pi.zero_apply]
    rw [← eCast.sum_comp, Fin.sum_univ_add]
    have hL : ∀ x : Fin 4,
        BDep (eCast (Fin.castAdd W.card x)) col * dDep (eCast (Fin.castAdd W.card x)) =
          ![-1, lam, 0, 0] x * v (ptsDep x) col := by
      intro x
      have hC : Fin.cast (by omega : b + 1 = 4 + W.card) (eCast (Fin.castAdd W.card x)) =
          Fin.castAdd W.card x := by ext; rfl
      simp only [BDep, dDep, of_apply, hC, Fin.append_left, mul_comm]
    have hR : ∀ j : Fin W.card,
        BDep (eCast (Fin.natAdd 4 j)) col * dDep (eCast (Fin.natAdd 4 j)) =
          (γFive j - lam * γFour j) * v (W.orderEmbOfFin rfl j) col := by
      intro j
      have hC : Fin.cast (by omega : b + 1 = 4 + W.card) (eCast (Fin.natAdd 4 j)) =
          Fin.natAdd 4 j := by ext; rfl
      simp only [BDep, dDep, of_apply, hC, Fin.append_right, mul_comm]
    rw [Fin.sum_univ_four, hL 0, hL 1, hL 2, hL 3, sum_congr rfl fun j _ => hR j]
    have hAtFour := congrFun hvFour col
    have hAtFive := congrFun hvFive col
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, basePts] at hAtFour hAtFive
    change (-1 : F) * v pFive col + lam * v pFour col + 0 * v pTwo col + 0 * v pThree col +
      ∑ j : Fin W.card, (γFive j - lam * γFour j) * v (W.orderEmbOfFin rfl j) col = 0
    dsimp at hAtFour hAtFive
    rw [hAtFive, hAtFour, hβEqLam 0, hβEqLam 1, hβEqLam 2, hβEqLam 3]
    have hSumSub :
        (∑ j : Fin W.card, (γFive j - lam * γFour j) * v (W.orderEmbOfFin rfl j) col) =
          (∑ j : Fin W.card, γFive j * v (W.orderEmbOfFin rfl j) col) -
            lam * (∑ j : Fin W.card, γFour j * v (W.orderEmbOfFin rfl j) col) := by
      rw [mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ => by ring
    rw [hSumSub]
    ring
  have hdAllZero := mulVec_eq_zero_of_det_ne_zero hDetBDep hdDepZero
  have hdZeroAt := congrFun hdAllZero (eCast (Fin.castAdd W.card 0))
  have hC0 : Fin.cast (by omega : b + 1 = 4 + W.card) (eCast (Fin.castAdd W.card 0)) =
      Fin.castAdd W.card 0 := by ext; rfl
  simp only [dDep, hC0, Fin.append_left, Matrix.cons_val_zero, Pi.zero_apply] at hdZeroAt
  exact neg_ne_zero.mpr one_ne_zero hdZeroAt

/-- **Higher-Dimension Dual-Degree-One Full Row Rank (`b ≥ 3`, `e ≥ 1`, `m = b + e + 2`)**:
over every field `F` with `(2 : F) ≠ 0`, for every projective dimension `b ≥ 3` and lift degree
`e ≥ 1`, Chowdhury's lifted matrix `chowdhury v e` of any `(b + e + 2)`-arc `v` has trivial left
kernel. -/
theorem chowdhury_higherDim_dualDegreeOne_fullRowRank_of_two_ne_zero {F : Type*} [Field F]
    {m b e : ℕ} (hb : 3 ≤ b) (he : 1 ≤ e) (hm : m = b + e + 2) (hTwo : (2 : F) ≠ 0)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (y : Row m b → F) :
    (chowdhury v e)ᵀ.mulVec y = 0 ↔ y = 0 := by
  constructor
  · intro hKer
    have hLin :=
      (chowdhury_dualDegreeOne_leftKernel_iff_local_linearForms hm hv y).mp hKer
    ext C
    simp only [Pi.zero_apply]
    apply mul_right_cancel₀ (complementMinorProd_ne_zero (by omega) hv C)
    rw [zero_mul]
    change rescaledWeight v y C = 0
    have hNonemptyZero : C.val.Nonempty := card_pos.mp (by rw [C.property]; omega)
    obtain ⟨pZero, hpZeroC⟩ := hNonemptyZero
    have hNonemptyOne : (C.val.erase pZero).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem hpZeroC, C.property]; omega)
    obtain ⟨pOne, hpOneE⟩ := hNonemptyOne
    have hpOneNeZero : pOne ≠ pZero := (mem_erase.mp hpOneE).1
    have hpOneC : pOne ∈ C.val := (mem_erase.mp hpOneE).2
    have hNonemptyTwo : ((C.val.erase pZero).erase pOne).Nonempty :=
      card_pos.mp (by
        rw [card_erase_of_mem hpOneE, card_erase_of_mem hpZeroC, C.property]
        omega)
    obtain ⟨pTwo, hpTwoE⟩ := hNonemptyTwo
    have hpTwoNeOne : pTwo ≠ pOne := (mem_erase.mp hpTwoE).1
    have hpTwoNeZero : pTwo ≠ pZero := (mem_erase.mp (mem_erase.mp hpTwoE).2).1
    have hpTwoC : pTwo ∈ C.val := (mem_erase.mp (mem_erase.mp hpTwoE).2).2
    obtain ⟨W, hWCard, hpZeroNotW, hpOneNotW, hpTwoNotW, hCDecomp⟩ :
        ∃ W : Finset (Fin m), W.card + 3 = b ∧ pZero ∉ W ∧ pOne ∉ W ∧ pTwo ∉ W ∧
          C.val = insert pZero (insert pOne (insert pTwo W)) := by
      refine ⟨((C.val.erase pZero).erase pOne).erase pTwo, ?_, ?_, ?_, notMem_erase pTwo _, ?_⟩
      · rw [card_erase_of_mem hpTwoE, card_erase_of_mem hpOneE, card_erase_of_mem hpZeroC, C.property]
        omega
      · exact fun h => (mem_erase.mp (mem_erase.mp (mem_erase.mp h).2).2).1 rfl
      · exact fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
      · rw [insert_erase hpTwoE, insert_erase hpOneE, insert_erase hpZeroC]
    have hComplCard : 3 ≤ C.valᶜ.card := by
      rw [card_compl, Fintype.card_fin, C.property]
      omega
    have hComplPos : C.valᶜ.Nonempty := card_pos.mp (by omega)
    obtain ⟨pThree, hpThreeCompl⟩ := hComplPos
    have hComplPosFour : (C.valᶜ.erase pThree).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem hpThreeCompl]; omega)
    obtain ⟨pFour, hpFourE⟩ := hComplPosFour
    have hpFourNeThree : pFour ≠ pThree := (mem_erase.mp hpFourE).1
    have hpFourCompl : pFour ∈ C.valᶜ := (mem_erase.mp hpFourE).2
    have hComplPosFive : ((C.valᶜ.erase pThree).erase pFour).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem hpFourE, card_erase_of_mem hpThreeCompl]; omega)
    obtain ⟨pFive, hpFiveE⟩ := hComplPosFive
    have hpFiveNeFour : pFive ≠ pFour := (mem_erase.mp hpFiveE).1
    have hpFiveNeThree : pFive ≠ pThree := (mem_erase.mp (mem_erase.mp hpFiveE).2).1
    have hpFiveCompl : pFive ∈ C.valᶜ := (mem_erase.mp (mem_erase.mp hpFiveE).2).2
    have hNotC_of_compl : ∀ {x : Fin m}, x ∈ C.valᶜ →
        x ∉ W ∧ x ≠ pZero ∧ x ≠ pOne ∧ x ≠ pTwo := by
      intro x hx
      have hxNotC : x ∉ C.val := mem_compl.mp hx
      refine ⟨fun hxW => hxNotC ?_, fun h => hxNotC (h ▸ hpZeroC),
        fun h => hxNotC (h ▸ hpOneC), fun h => hxNotC (h ▸ hpTwoC)⟩
      rw [hCDecomp]
      exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hxW))
    have ⟨hpThreeNotW, hpThreeNeZero, hpThreeNeOne, hpThreeNeTwo⟩ := hNotC_of_compl hpThreeCompl
    have ⟨hpFourNotW, hpFourNeZero, hpFourNeOne, hpFourNeTwo⟩ := hNotC_of_compl hpFourCompl
    have ⟨hpFiveNotW, hpFiveNeZero, hpFiveNeOne, hpFiveNeTwo⟩ := hNotC_of_compl hpFiveCompl
    rw [rescaledWeight_eq_of_val_eq (CRight := tripleRow W hWCard pZero pOne pTwo
      hpZeroNotW hpOneNotW hpTwoNotW hpOneNeZero.symm hpTwoNeZero.symm hpTwoNeOne.symm) v y hCDecomp]
    exact quotientFourSpace_tripleWeight_eq_zero hTwo hv y hLin W hWCard
      hpZeroNotW hpOneNotW hpTwoNotW hpThreeNotW hpFourNotW hpFiveNotW
      hpOneNeZero hpTwoNeZero hpTwoNeOne
      hpThreeNeZero hpThreeNeOne hpThreeNeTwo
      hpFourNeZero hpFourNeOne hpFourNeTwo hpFourNeThree
      hpFiveNeZero hpFiveNeOne hpFiveNeTwo hpFiveNeThree hpFiveNeFour
  · rintro rfl
    simp

section CharTwoAllDimensionPointMinorKernel

theorem minor_eq_zero_of_mem {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (C : Row m b) {u : Fin m} (hu : u ∈ C.val) :
    minor v C u = 0 := by
  unfold minor
  have huRange : u ∈ Set.range (C.val.orderEmbOfFin C.property) := by
    rw [Finset.range_orderEmbOfFin]
    exact hu
  obtain ⟨k, hk⟩ := huRange
  apply Matrix.det_zero_of_row_eq (Fin.succ_ne_zero k).symm
  ext col
  simp [hk]

theorem minor_ne_zero_of_notMem {F : Type*} [Field F] {m b : ℕ}
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (C : Row m b)
    {u : Fin m} (hu : u ∉ C.val) :
    minor v C u ≠ 0 := by
  unfold minor
  let eC := C.val.orderEmbOfFin C.property
  have hInj : Function.Injective (Fin.cons u eC) := by
    intro i j
    refine Fin.cases ?_ (fun iSucc => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun jSucc hEq => ?_) j
      exfalso
      apply hu
      rw [show u = eC jSucc from hEq]
      exact Finset.orderEmbOfFin_mem C.val C.property jSucc
    · refine Fin.cases (fun hEq => ?_) (fun jSucc hEq => ?_) j
      · exfalso
        apply hu
        rw [show u = eC iSucc from hEq.symm]
        exact Finset.orderEmbOfFin_mem C.val C.property iSucc
      · exact congrArg Fin.succ (eC.injective hEq)
  exact hv.2 ⟨Fin.cons u eC, hInj⟩

theorem insertSign_eq_one_of_two_eq_zero {m : ℕ} {F : Type*} [Field F]
    (hTwoZero : (2 : F) = 0) (S : Finset (Fin m)) (i : Fin m) :
    insertSign F S i = 1 := by
  unfold insertSign
  have hNegOne : (-1 : F) = 1 := by
    calc
      (-1 : F) = 1 - (2 : F) := by ring
      _ = 1 := by rw [hTwoZero, sub_zero]
  rw [hNegOne, one_pow]

/-- Point-minor left-kernel vector on `Row m b` associated to an arc point `u : Fin m` at dual
degree one (`m = b + e + 2`). When `(2 : F) = 0`, every insertion sign equals `1`, so
`rescaledWeight` along any `(b - 1)`-subset `S` evaluates to the ambient linear functional
`quotientBracketRightLinear v hS (v u)`. -/
noncomputable def charTwoDualDegreeOnePointKernelVec {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (u : Fin m) (C : Row m b) : F :=
  minor v C u * (complementMinorProd v C)⁻¹

theorem rescaledWeight_charTwoDualDegreeOnePointKernelVec {F : Type*} [Field F] {m b : ℕ}
    (hb : 1 ≤ b) {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    (u : Fin m) (C : Row m b) :
    rescaledWeight v (charTwoDualDegreeOnePointKernelVec v u) C = minor v C u := by
  unfold rescaledWeight charTwoDualDegreeOnePointKernelVec
  rw [mul_assoc, inv_mul_cancel₀ (complementMinorProd_ne_zero hb hv C), mul_one]

/-- **All-Dimension Characteristic-`2` Point-Minor Left Kernel (`d = 1`, `m = b + e + 2`)**:
over every field `F` with `(2 : F) = 0`, for every projective dimension `b ≥ 1`, every excess
`e ≥ 0`, every `(b + e + 2)`-arc `v`, and every arc point `u : Fin m`, the vector
`charTwoDualDegreeOnePointKernelVec v u` lies in the left kernel of `chowdhury v e`. -/
theorem charTwoDualDegreeOnePointKernelVec_in_leftKernel {F : Type*} [Field F] {m b e : ℕ}
    (hb : 1 ≤ b) (hm : m = b + e + 2) (hTwoZero : (2 : F) = 0)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) (u : Fin m) :
    (chowdhury v e)ᵀ.mulVec (charTwoDualDegreeOnePointKernelVec v u) = 0 := by
  rw [chowdhury_dualDegreeOne_leftKernel_iff_local_linearForms hm hv]
  intro S hS
  let L : (Fin (b + 1) → F) →ₗ[F] F := quotientBracketRightLinear v hS (v u)
  have hEval : ∀ (i : Fin m) (hi : i ∉ S),
      rescaledWeight v (charTwoDualDegreeOnePointKernelVec v u)
        ⟨insert i S, by rw [card_insert_of_notMem hi, hS]⟩ = L (v i) := by
    intro i hi
    rw [rescaledWeight_charTwoDualDegreeOnePointKernelVec hb hv u,
      minor_insert_eq_insertSign_mul_quotientBracket v hS hi u,
      insertSign_eq_one_of_two_eq_zero hTwoZero S i, one_mul]
    rfl
  refine ⟨L, ⟨fun s hs => quotientBracket_mem_right v hS (v u) hs, hEval⟩, ?_⟩
  rintro LOther ⟨hLOtherS, hLOtherEval⟩
  have hEqFun : (fun w => LOther w) = (fun w => L w) :=
    isQuotientBinaryForm_ext_on_complement hv (by omega) hS
      ((isQuotientBinaryForm_one_iff hv hS _).mpr ⟨LOther, hLOtherS, fun _ => rfl⟩)
      ((isQuotientBinaryForm_one_iff hv hS _).mpr ⟨L,
        fun s hs => quotientBracket_mem_right v hS (v u) hs, fun _ => rfl⟩)
      fun q hq => (hLOtherEval q hq).symm.trans (hEval q hq)
  exact LinearMap.ext fun w => congrFun hEqFun w

/-- **All-Dimension `(b + 1)`-Dimensional Linear Independence of Characteristic-`2` Point-Minor
Kernels**: for every arc `v` in `PG(b, F)` (`b ≥ 1`) and every `(b + 1)`-subset `B ⊆ Fin m`, the
`b + 1` vectors `{charTwoDualDegreeOnePointKernelVec v u | u ∈ B}` are `F`-linearly independent
(hence `dim ker((chowdhury v e)ᵀ) ≥ b + 1` universally when `(2 : F) = 0` and `m = b + e + 2`). -/
theorem chowdhury_dualDegreeOne_charTwo_pointKernel_linearIndependent
    {F : Type*} [Field F] {m b : ℕ} (hb : 1 ≤ b)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v)
    {B : Finset (Fin m)} (hB : B.card = b + 1)
    (coeff : Fin m → F)
    (hComb : ∑ u ∈ B, coeff u • charTwoDualDegreeOnePointKernelVec v u = 0) :
    ∀ u ∈ B, coeff u = 0 := by
  intro u hu
  let Cu : Row m b := ⟨B.erase u, by rw [card_erase_of_mem hu, hB]; omega⟩
  have hEvalZero :
      (∑ w ∈ B, coeff w • charTwoDualDegreeOnePointKernelVec v w) Cu *
        complementMinorProd v Cu = 0 := by
    rw [hComb, Pi.zero_apply, zero_mul]
  have hEvalSum :
      (∑ w ∈ B, coeff w • charTwoDualDegreeOnePointKernelVec v w) Cu *
        complementMinorProd v Cu =
        ∑ w ∈ B, coeff w * minor v Cu w := by
    rw [Finset.sum_apply, Finset.sum_mul]
    refine sum_congr rfl fun w _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc]
    change coeff w * rescaledWeight v (charTwoDualDegreeOnePointKernelVec v w) Cu =
      coeff w * minor v Cu w
    rw [rescaledWeight_charTwoDualDegreeOnePointKernelVec hb hv w Cu]
  rw [hEvalSum, ← Finset.insert_erase hu, Finset.sum_insert (notMem_erase u B)] at hEvalZero
  have hRestZero : ∑ w ∈ B.erase u, coeff w * minor v Cu w = 0 := by
    apply Finset.sum_eq_zero
    intro w hw
    rw [minor_eq_zero_of_mem v Cu hw, mul_zero]
  rw [hRestZero, add_zero] at hEvalZero
  exact (mul_eq_zero.mp hEvalZero).resolve_right
    (minor_ne_zero_of_notMem hv Cu (notMem_erase u B))

/-- Over every field `F` with `(2 : F) = 0`, for all `b ≥ 1` and `e ≥ 0` (`m = b + e + 2`), every
`m`-arc `v` in `PG(b, F)` admits an explicit nonzero left-kernel vector for `chowdhury v e`. -/
theorem chowdhury_dualDegreeOne_nonzero_leftKernel_of_two_eq_zero
    {F : Type*} [Field F] {m b e : ℕ}
    (hb : 1 ≤ b) (hm : m = b + e + 2) (hTwoZero : (2 : F) = 0)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) :
    ∃ y : Row m b → F, y ≠ 0 ∧ (chowdhury v e)ᵀ.mulVec y = 0 := by
  let uZero : Fin m := ⟨0, by omega⟩
  have hEraseCard : b ≤ (univ.erase uZero).card := by
    rw [card_erase_of_mem (mem_univ uZero), card_univ, Fintype.card_fin]
    omega
  obtain ⟨CSet, hCSub, hCCard⟩ := exists_subset_card_eq hEraseCard
  let C : Row m b := ⟨CSet, hCCard⟩
  have huNotC : uZero ∉ C.val := fun huC => (mem_erase.mp (hCSub huC)).1 rfl
  refine ⟨charTwoDualDegreeOnePointKernelVec v uZero, ?_,
    charTwoDualDegreeOnePointKernelVec_in_leftKernel hb hm hTwoZero hv uZero⟩
  intro hZero
  have hResZero : rescaledWeight v (charTwoDualDegreeOnePointKernelVec v uZero) C = 0 := by
    unfold rescaledWeight
    rw [hZero, Pi.zero_apply, zero_mul]
  rw [rescaledWeight_charTwoDualDegreeOnePointKernelVec hb hv uZero C] at hResZero
  exact minor_ne_zero_of_notMem hv C huNotC hResZero

/-- **All-Dimension Characteristic-`2` Universal Dual-Degree-One Rank Deficiency (`[CharP F 2]`,
`b ≥ 1`, `e ≥ 0`, `m = b + e + 2`)**: over every field `F` of characteristic `2`, every
`(b + e + 2)`-arc `v` in `PG(b, F)` admits a nonzero left-kernel vector for `chowdhury v e`. -/
theorem chowdhury_dualDegreeOne_charTwo_nonzero_leftKernel
    {F : Type*} [Field F] [CharP F 2] {m b e : ℕ}
    (hb : 1 ≤ b) (hm : m = b + e + 2)
    {v : Matrix (Fin m) (Fin (b + 1)) F} (hv : IsArc v) :
    ∃ y : Row m b → F, y ≠ 0 ∧ (chowdhury v e)ᵀ.mulVec y = 0 := by
  have hTwoZero : (2 : F) = 0 := by simpa using (CharP.cast_eq_zero F 2)
  exact chowdhury_dualDegreeOne_nonzero_leftKernel_of_two_eq_zero hb hm hTwoZero hv

end CharTwoAllDimensionPointMinorKernel

section HigherDimZeroExcessDualDegreeOne

/-- Column of `chowdhury v 0` indexed by `(∅, S)` for a `(b - 1)`-subset `S`. -/
def zeroExcessDualOneCol {m b : ℕ} (S : Finset (Fin m)) (hS : S.card + 1 = b) : Col m b 0 :=
  ⟨(∅, S), card_empty, hS, disjoint_empty_left S⟩

theorem chowdhury_zeroExcessDualOne_mulVec_apply {F : Type*} [Field F] {m b : ℕ}
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F)
    (S : Finset (Fin m)) (hS : S.card + 1 = b) :
    ((chowdhury v 0)ᵀ.mulVec y) (zeroExcessDualOneCol S hS) =
      ∑ C ∈ univ.filter (fun C : Row m b => S ⊆ C.val), y C := by
  simp only [mulVec, dotProduct, transpose_apply, chowdhury, zeroExcessDualOneCol,
    disjoint_empty_right, and_true, prod_empty]
  rw [sum_filter]
  refine sum_congr rfl fun C _ => ?_
  split_ifs <;> ring

/-- Total extension of `z ↦ y ⟨insert z S, _⟩` on `Fin m` for summation without `.attach`. -/
def extRowVal {F : Type*} [Zero F] {m b : ℕ}
    (S : Finset (Fin m)) (y : Row m b → F) (z : Fin m) : F :=
  if h : (insert z S).card = b then y ⟨insert z S, h⟩ else 0

theorem extRowVal_of_notMem {F : Type*} [Zero F] {m b : ℕ}
    (y : Row m b → F) (S : Finset (Fin m)) (hS : S.card + 1 = b)
    {z : Fin m} (hz : z ∉ S) :
    extRowVal S y z = y ⟨insert z S, by rw [card_insert_of_notMem hz, hS]⟩ := by
  have hCard : (insert z S).card = b := by rw [card_insert_of_notMem hz, hS]
  simp [extRowVal, hCard]

theorem zeroExcess_filter_sum_eq_compl_sum {F : Type*} [AddCommMonoid F] {m b : ℕ}
    (y : Row m b → F) (S : Finset (Fin m)) (hS : S.card + 1 = b) :
    ∑ C ∈ univ.filter (fun C : Row m b => S ⊆ C.val), y C =
      ∑ z ∈ Sᶜ, extRowVal S y z := by
  rw [← Finset.sum_attach Sᶜ (extRowVal S y)]
  symm
  refine Finset.sum_bij
    (fun (x : {z // z ∈ Sᶜ}) _ =>
      (⟨insert x.1 S, by rw [card_insert_of_notMem (mem_compl.mp x.2), hS]⟩ : Row m b))
    ?_ ?_ ?_ ?_
  · intro x _
    exact mem_filter.mpr ⟨mem_univ _, subset_insert x.1 S⟩
  · intro xLeft _ xRight _ hEq
    have hSetEq : insert xLeft.1 S = insert xRight.1 S := congrArg Subtype.val hEq
    have hMem : xLeft.1 ∈ insert xRight.1 S := hSetEq ▸ mem_insert_self xLeft.1 S
    rcases mem_insert.mp hMem with hSame | hInS
    · exact Subtype.ext hSame
    · exact absurd hInS (mem_compl.mp xLeft.2)
  · intro C hC
    have hSub : S ⊆ C.val := (mem_filter.mp hC).2
    have hDiffOne : (C.val \ S).card = 1 := by
      rw [card_sdiff_of_subset hSub, C.property]
      omega
    obtain ⟨z, hzEq⟩ := card_eq_one.mp hDiffOne
    have hzMem : z ∈ C.val \ S := hzEq ▸ mem_singleton_self z
    have hzNotS : z ∉ S := (mem_sdiff.mp hzMem).2
    refine ⟨⟨z, mem_compl.mpr hzNotS⟩, mem_attach _ _, Subtype.ext ?_⟩
    calc
      insert z S = ({z} : Finset (Fin m)) ∪ S := by rw [singleton_union]
      _ = (C.val \ S) ∪ S := by rw [hzEq]
      _ = C.val := sdiff_union_of_subset hSub
  · intro x _
    exact extRowVal_of_notMem y S hS (mem_compl.mp x.2)

theorem zeroExcess_threePoint_sum_eq_zero {F : Type*} [Field F] {m b : ℕ}
    (hm : m = b + 2) (v : Matrix (Fin m) (Fin (b + 1)) F)
    {y : Row m b → F} (hy : (chowdhury v 0)ᵀ.mulVec y = 0)
    {S : Finset (Fin m)} (hS : S.card + 1 = b)
    {xFirst xSecond xThird : Fin m}
    (hFirstNotS : xFirst ∉ S) (hSecondNotS : xSecond ∉ S) (hThirdNotS : xThird ∉ S)
    (hFirstSecond : xFirst ≠ xSecond) (hFirstThird : xFirst ≠ xThird)
    (hSecondThird : xSecond ≠ xThird) :
    y ⟨insert xFirst S, by rw [card_insert_of_notMem hFirstNotS, hS]⟩ +
      y ⟨insert xSecond S, by rw [card_insert_of_notMem hSecondNotS, hS]⟩ +
      y ⟨insert xThird S, by rw [card_insert_of_notMem hThirdNotS, hS]⟩ = 0 := by
  have hColZero : ((chowdhury v 0)ᵀ.mulVec y) (zeroExcessDualOneCol S hS) = 0 := by
    rw [hy, Pi.zero_apply]
  rw [chowdhury_zeroExcessDualOne_mulVec_apply, zeroExcess_filter_sum_eq_compl_sum y S hS]
    at hColZero
  let triple : Finset (Fin m) := {xFirst, xSecond, xThird}
  have hTripleSub : triple ⊆ Sᶜ := by
    intro z hz
    simp only [triple, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_compl.mpr hFirstNotS
    · exact mem_compl.mpr hSecondNotS
    · exact mem_compl.mpr hThirdNotS
  have hTripleCard : triple.card = 3 := by
    dsimp [triple]
    rw [card_insert_of_notMem (by simp [hFirstSecond, hFirstThird]),
      card_insert_of_notMem (by simp [hSecondThird]), card_singleton]
  have hComplCard : Sᶜ.card = 3 := by
    rw [card_compl, Fintype.card_fin]
    omega
  have hTripleEq : triple = Sᶜ :=
    eq_of_subset_of_card_le hTripleSub (by rw [hComplCard, hTripleCard])
  rw [← hTripleEq] at hColZero
  dsimp only [triple] at hColZero
  rw [sum_insert (by simp [hFirstSecond, hFirstThird]),
    sum_insert (by simp [hSecondThird]), sum_singleton,
    extRowVal_of_notMem y S hS hFirstNotS,
    extRowVal_of_notMem y S hS hSecondNotS,
    extRowVal_of_notMem y S hS hThirdNotS, ← add_assoc] at hColZero
  exact hColZero

theorem zeroExcess_fourPoint_opposite_eq {F : Type*} [Field F] {m b : ℕ}
    (hm : m = b + 2) (hTwo : (2 : F) ≠ 0) (v : Matrix (Fin m) (Fin (b + 1)) F)
    {y : Row m b → F} (hy : (chowdhury v 0)ᵀ.mulVec y = 0)
    {T : Finset (Fin m)} (hT : T.card + 2 = b)
    {xFirst xSecond xThird xFourth : Fin m}
    (hFirstNotT : xFirst ∉ T) (hSecondNotT : xSecond ∉ T)
    (hThirdNotT : xThird ∉ T) (hFourthNotT : xFourth ∉ T)
    (hFirstSecond : xFirst ≠ xSecond) (hFirstThird : xFirst ≠ xThird)
    (hFirstFourth : xFirst ≠ xFourth) (hSecondThird : xSecond ≠ xThird)
    (hSecondFourth : xSecond ≠ xFourth) (hThirdFourth : xThird ≠ xFourth) :
    y ⟨insert xSecond (insert xFirst T), by
        rw [card_insert_of_notMem (by simp [hSecondNotT, hFirstSecond.symm]),
          card_insert_of_notMem hFirstNotT, hT]⟩ =
      y ⟨insert xFourth (insert xThird T), by
        rw [card_insert_of_notMem (by simp [hFourthNotT, hThirdFourth.symm]),
          card_insert_of_notMem hThirdNotT, hT]⟩ := by
  let SFirst : Finset (Fin m) := insert xFirst T
  let SSecond : Finset (Fin m) := insert xSecond T
  let SThird : Finset (Fin m) := insert xThird T
  let SFourth : Finset (Fin m) := insert xFourth T
  have hSFirst : SFirst.card + 1 = b := by rw [card_insert_of_notMem hFirstNotT]; omega
  have hSSecond : SSecond.card + 1 = b := by rw [card_insert_of_notMem hSecondNotT]; omega
  have hSThird : SThird.card + 1 = b := by rw [card_insert_of_notMem hThirdNotT]; omega
  have hSFourth : SFourth.card + 1 = b := by rw [card_insert_of_notMem hFourthNotT]; omega
  have eqFirst := zeroExcess_threePoint_sum_eq_zero hm v hy hSFirst
    (xFirst := xSecond) (xSecond := xThird) (xThird := xFourth)
    (by simp [SFirst, hSecondNotT, hFirstSecond.symm])
    (by simp [SFirst, hThirdNotT, hFirstThird.symm])
    (by simp [SFirst, hFourthNotT, hFirstFourth.symm])
    hSecondThird hSecondFourth hThirdFourth
  have eqSecond := zeroExcess_threePoint_sum_eq_zero hm v hy hSSecond
    (xFirst := xFirst) (xSecond := xThird) (xThird := xFourth)
    (by simp [SSecond, hFirstNotT, hFirstSecond])
    (by simp [SSecond, hThirdNotT, hSecondThird.symm])
    (by simp [SSecond, hFourthNotT, hSecondFourth.symm])
    hFirstThird hFirstFourth hThirdFourth
  have eqThird := zeroExcess_threePoint_sum_eq_zero hm v hy hSThird
    (xFirst := xFirst) (xSecond := xSecond) (xThird := xFourth)
    (by simp [SThird, hFirstNotT, hFirstThird])
    (by simp [SThird, hSecondNotT, hSecondThird])
    (by simp [SThird, hFourthNotT, hThirdFourth.symm])
    hFirstSecond hFirstFourth hSecondFourth
  have eqFourth := zeroExcess_threePoint_sum_eq_zero hm v hy hSFourth
    (xFirst := xFirst) (xSecond := xSecond) (xThird := xThird)
    (by simp [SFourth, hFirstNotT, hFirstFourth])
    (by simp [SFourth, hSecondNotT, hSecondFourth])
    (by simp [SFourth, hThirdNotT, hThirdFourth])
    hFirstSecond hFirstThird hSecondThird
  let rFirstSecond : Row m b :=
    ⟨insert xSecond SFirst, by
      rw [card_insert_of_notMem (by simp [SFirst, hSecondNotT, hFirstSecond.symm]), hSFirst]⟩
  let rFirstThird : Row m b :=
    ⟨insert xThird SFirst, by
      rw [card_insert_of_notMem (by simp [SFirst, hThirdNotT, hFirstThird.symm]), hSFirst]⟩
  let rFirstFourth : Row m b :=
    ⟨insert xFourth SFirst, by
      rw [card_insert_of_notMem (by simp [SFirst, hFourthNotT, hFirstFourth.symm]), hSFirst]⟩
  let rSecondThird : Row m b :=
    ⟨insert xThird SSecond, by
      rw [card_insert_of_notMem (by simp [SSecond, hThirdNotT, hSecondThird.symm]), hSSecond]⟩
  let rSecondFourth : Row m b :=
    ⟨insert xFourth SSecond, by
      rw [card_insert_of_notMem (by simp [SSecond, hFourthNotT, hSecondFourth.symm]), hSSecond]⟩
  let rThirdFourth : Row m b :=
    ⟨insert xFourth SThird, by
      rw [card_insert_of_notMem (by simp [SThird, hFourthNotT, hThirdFourth.symm]), hSThird]⟩
  have hSwapFirstSecond :
      (⟨insert xFirst SSecond, by
        rw [card_insert_of_notMem (by simp [SSecond, hFirstNotT, hFirstSecond]), hSSecond]⟩ :
        Row m b) = rFirstSecond := Subtype.ext (insert_comm xFirst xSecond T)
  have hSwapFirstThird :
      (⟨insert xFirst SThird, by
        rw [card_insert_of_notMem (by simp [SThird, hFirstNotT, hFirstThird]), hSThird]⟩ :
        Row m b) = rFirstThird := Subtype.ext (insert_comm xFirst xThird T)
  have hSwapSecondThird :
      (⟨insert xSecond SThird, by
        rw [card_insert_of_notMem (by simp [SThird, hSecondNotT, hSecondThird]), hSThird]⟩ :
        Row m b) = rSecondThird := Subtype.ext (insert_comm xSecond xThird T)
  have hSwapFirstFourth :
      (⟨insert xFirst SFourth, by
        rw [card_insert_of_notMem (by simp [SFourth, hFirstNotT, hFirstFourth]), hSFourth]⟩ :
        Row m b) = rFirstFourth := Subtype.ext (insert_comm xFirst xFourth T)
  have hSwapSecondFourth :
      (⟨insert xSecond SFourth, by
        rw [card_insert_of_notMem (by simp [SFourth, hSecondNotT, hSecondFourth]), hSFourth]⟩ :
        Row m b) = rSecondFourth := Subtype.ext (insert_comm xSecond xFourth T)
  have hSwapThirdFourth :
      (⟨insert xThird SFourth, by
        rw [card_insert_of_notMem (by simp [SFourth, hThirdNotT, hThirdFourth]), hSFourth]⟩ :
        Row m b) = rThirdFourth := Subtype.ext (insert_comm xThird xFourth T)
  change y rFirstSecond + y rFirstThird + y rFirstFourth = 0 at eqFirst
  rw [hSwapFirstSecond] at eqSecond
  change y rFirstSecond + y rSecondThird + y rSecondFourth = 0 at eqSecond
  rw [hSwapFirstThird, hSwapSecondThird] at eqThird
  change y rFirstThird + y rSecondThird + y rThirdFourth = 0 at eqThird
  rw [hSwapFirstFourth, hSwapSecondFourth, hSwapThirdFourth] at eqFourth
  change y rFirstFourth + y rSecondFourth + y rThirdFourth = 0 at eqFourth
  have hTwoMul : (2 : F) * (y rFirstSecond - y rThirdFourth) = 0 := by
    calc
      (2 : F) * (y rFirstSecond - y rThirdFourth)
        = (y rFirstSecond + y rFirstThird + y rFirstFourth) +
            (y rFirstSecond + y rSecondThird + y rSecondFourth) -
            (y rFirstThird + y rSecondThird + y rThirdFourth) -
            (y rFirstFourth + y rSecondFourth + y rThirdFourth) := by ring
      _ = 0 := by rw [eqFirst, eqSecond, eqThird, eqFourth]; ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hTwoMul).resolve_left hTwo)

theorem zeroExcess_adjacent_rows_eq {F : Type*} [Field F] {m b : ℕ}
    (hb : 3 ≤ b) (hm : m = b + 2) (hTwo : (2 : F) ≠ 0)
    (v : Matrix (Fin m) (Fin (b + 1)) F)
    {y : Row m b → F} (hy : (chowdhury v 0)ᵀ.mulVec y = 0)
    (CLeft CRight : Row m b) (hLeOne : (CLeft.val \ CRight.val).card ≤ 1) :
    y CLeft = y CRight := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hLeOne with hZero | hOne
  · have hSub : CLeft.val ⊆ CRight.val := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hZero)
    have hEq : CLeft = CRight :=
      Subtype.ext (eq_of_subset_of_card_le hSub (by rw [CLeft.property, CRight.property]))
    rw [hEq]
  · obtain ⟨p, hpEq⟩ := card_eq_one.mp hOne
    have hpMem : p ∈ CLeft.val \ CRight.val := hpEq ▸ mem_singleton_self p
    have hpLeft : p ∈ CLeft.val := (mem_sdiff.mp hpMem).1
    have hpNotRight : p ∉ CRight.val := (mem_sdiff.mp hpMem).2
    let I : Finset (Fin m) := CLeft.val ∩ CRight.val
    have hLeftUnion : CLeft.val = insert p I := by
      ext x
      simp only [I, mem_insert, mem_inter]
      constructor
      · intro hxL
        by_cases hxR : x ∈ CRight.val
        · exact Or.inr ⟨hxL, hxR⟩
        · have hxDiff : x ∈ CLeft.val \ CRight.val := mem_sdiff.mpr ⟨hxL, hxR⟩
          rw [hpEq, mem_singleton] at hxDiff
          exact Or.inl hxDiff
      · rintro (rfl | ⟨hxL, _⟩)
        · exact hpLeft
        · exact hxL
    have hpNotI : p ∉ I := fun hpI => hpNotRight (mem_inter.mp hpI).2
    have hICard : I.card + 1 = b := by
      have hCardL := CLeft.property
      rw [hLeftUnion, card_insert_of_notMem hpNotI] at hCardL
      exact hCardL
    have hRightDiffCard : (CRight.val \ I).card = 1 := by
      rw [card_sdiff_of_subset inter_subset_right, CRight.property]
      dsimp only [I] at hICard ⊢
      omega
    obtain ⟨q, hqEq⟩ := card_eq_one.mp hRightDiffCard
    have hqMem : q ∈ CRight.val \ I := hqEq ▸ mem_singleton_self q
    have hqRight : q ∈ CRight.val := (mem_sdiff.mp hqMem).1
    have hqNotI : q ∉ I := (mem_sdiff.mp hqMem).2
    have hpqNe : p ≠ q := fun hEq => hpNotRight (hEq ▸ hqRight)
    have hRightUnion : CRight.val = insert q I := by
      calc
        CRight.val = (CRight.val \ I) ∪ I := (sdiff_union_of_subset inter_subset_right).symm
        _ = insert q I := by rw [hqEq, singleton_union]
    have hComplNonempty : (insert p (insert q I))ᶜ.Nonempty := by
      apply card_pos.mp
      rw [card_compl, Fintype.card_fin,
        card_insert_of_notMem (by simp [hpqNe, hpNotI]),
        card_insert_of_notMem hqNotI]
      omega
    obtain ⟨r, hrCompl⟩ := hComplNonempty
    have hrNotAll : r ∉ insert p (insert q I) := mem_compl.mp hrCompl
    have hrNeP : r ≠ p := by
      rintro rfl
      exact hrNotAll (mem_insert_self r _)
    have hrNeQ : r ≠ q := by
      rintro rfl
      exact hrNotAll (mem_insert_of_mem (mem_insert_self r I))
    have hrNotI : r ∉ I := fun h => hrNotAll (mem_insert_of_mem (mem_insert_of_mem h))
    have hINonempty : I.Nonempty := card_pos.mp (by omega)
    obtain ⟨u, huI⟩ := hINonempty
    have hIEraseNonempty : (I.erase u).Nonempty :=
      card_pos.mp (by rw [card_erase_of_mem huI]; omega)
    obtain ⟨w, hwErase⟩ := hIEraseNonempty
    have hwuNe : w ≠ u := (mem_erase.mp hwErase).1
    let W : Finset (Fin m) := (I.erase u).erase w
    have hWCard : W.card + 3 = b := by
      rw [card_erase_of_mem hwErase, card_erase_of_mem huI]
      omega
    have huNotW : u ∉ W := fun h => (mem_erase.mp (mem_erase.mp h).2).1 rfl
    have hwNotW : w ∉ W := notMem_erase w (I.erase u)
    have hWSubI : W ⊆ I := Subset.trans (erase_subset w _) (erase_subset u I)
    have hpNotW : p ∉ W := fun h => hpNotI (hWSubI h)
    have hqNotW : q ∉ W := fun h => hqNotI (hWSubI h)
    have hrNotW : r ∉ W := fun h => hrNotI (hWSubI h)
    have hIDecomp : I = insert u (insert w W) := by
      dsimp [W]
      rw [insert_erase hwErase, insert_erase huI]
    have huNeP : u ≠ p := fun h => hpNotI (h ▸ huI)
    have hwNeP : w ≠ p := fun h => hpNotI (h ▸ (mem_erase.mp hwErase).2)
    have huNeQ : u ≠ q := fun h => hqNotI (h ▸ huI)
    have hwNeQ : w ≠ q := fun h => hqNotI (h ▸ (mem_erase.mp hwErase).2)
    have huNeR : u ≠ r := fun h => hrNotI (h ▸ huI)
    have hwNeR : w ≠ r := fun h => hrNotI (h ▸ (mem_erase.mp hwErase).2)
    let TFirst : Finset (Fin m) := insert p W
    let TSecond : Finset (Fin m) := insert q W
    have hTFirst : TFirst.card + 2 = b := by rw [card_insert_of_notMem hpNotW]; omega
    have hTSecond : TSecond.card + 2 = b := by rw [card_insert_of_notMem hqNotW]; omega
    have hEqFirst := zeroExcess_fourPoint_opposite_eq hm hTwo v hy hTFirst
      (xFirst := u) (xSecond := w) (xThird := q) (xFourth := r)
      (by simp [TFirst, huNotW, huNeP])
      (by simp [TFirst, hwNotW, hwNeP])
      (by simp [TFirst, hqNotW, hpqNe.symm])
      (by simp [TFirst, hrNotW, hrNeP])
      hwuNe.symm huNeQ huNeR hwNeQ hwNeR hrNeQ.symm
    have hEqSecond := zeroExcess_fourPoint_opposite_eq hm hTwo v hy hTSecond
      (xFirst := u) (xSecond := w) (xThird := p) (xFourth := r)
      (by simp [TSecond, huNotW, huNeQ])
      (by simp [TSecond, hwNotW, hwNeQ])
      (by simp [TSecond, hpNotW, hpqNe])
      (by simp [TSecond, hrNotW, hrNeQ])
      hwuNe.symm huNeP huNeR hwNeP hwNeR hrNeP.symm
    have hCLeftEq :
        CLeft = ⟨insert w (insert u TFirst), by
          rw [card_insert_of_notMem (by simp [TFirst, hwNotW, hwNeP, hwuNe]),
            card_insert_of_notMem (by simp [TFirst, huNotW, huNeP]), hTFirst]⟩ := by
      apply Subtype.ext
      change CLeft.val = insert w (insert u (insert p W))
      rw [hLeftUnion, hIDecomp, insert_comm p u, insert_comm p w, insert_comm u w]
    have hCRightEq :
        CRight = ⟨insert w (insert u TSecond), by
          rw [card_insert_of_notMem (by simp [TSecond, hwNotW, hwNeQ, hwuNe]),
            card_insert_of_notMem (by simp [TSecond, huNotW, huNeQ]), hTSecond]⟩ := by
      apply Subtype.ext
      change CRight.val = insert w (insert u (insert q W))
      rw [hRightUnion, hIDecomp, insert_comm q u, insert_comm q w, insert_comm u w]
    have hMidEq :
        (⟨insert r (insert q TFirst), by
          rw [card_insert_of_notMem (by simp [TFirst, hrNotW, hrNeP, hrNeQ]),
            card_insert_of_notMem (by simp [TFirst, hqNotW, hpqNe.symm]), hTFirst]⟩ : Row m b) =
        ⟨insert r (insert p TSecond), by
          rw [card_insert_of_notMem (by simp [TSecond, hrNotW, hrNeQ, hrNeP]),
            card_insert_of_notMem (by simp [TSecond, hpNotW, hpqNe]), hTSecond]⟩ := by
      apply Subtype.ext
      change insert r (insert q (insert p W)) = insert r (insert p (insert q W))
      rw [insert_comm q p W]
    exact (congrArg y hCLeftEq).trans
      (hEqFirst.trans ((congrArg y hMidEq).trans
        (hEqSecond.symm.trans (congrArg y hCRightEq).symm)))

/-- **Higher-Dimensional Zero-Excess Dual-Degree-One Exact Left-Kernel Classification
(`b ≥ 3`, `e = 0`, `m = b + 2`, `(2 : F) ≠ 0`)**:
over every field `F` with `(2 : F) ≠ 0`, for every projective dimension `b ≥ 3` and `m = b + 2`,
a row vector `y : Row m b → F` lies in the left kernel of `chowdhury v 0` if and only if `y` is
constant with constant value `κ` satisfying `(3 : F) * κ = 0`. -/
theorem chowdhury_higherDim_dualDegreeOne_zeroExcess_leftKernel_iff
    {F : Type*} [Field F] {m b : ℕ}
    (hb : 3 ≤ b) (hm : m = b + 2) (hTwo : (2 : F) ≠ 0)
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F) :
    (chowdhury v 0)ᵀ.mulVec y = 0 ↔
      ∃ κ : F, (3 : F) * κ = 0 ∧ ∀ C : Row m b, y C = κ := by
  constructor
  · intro hy
    have hConn : ∀ (k : ℕ) (CLeft CRight : Row m b), (CLeft.val \ CRight.val).card ≤ k →
        y CLeft = y CRight := by
      intro k
      induction k with
      | zero =>
        intro CLeft CRight hk
        exact zeroExcess_adjacent_rows_eq hb hm hTwo v hy CLeft CRight
          (Nat.le_trans hk (Nat.zero_le 1))
      | succ k ih =>
        intro CLeft CRight hk
        by_cases hLeOne : (CLeft.val \ CRight.val).card ≤ 1
        · exact zeroExcess_adjacent_rows_eq hb hm hTwo v hy CLeft CRight hLeOne
        · have hPosL : (CLeft.val \ CRight.val).Nonempty := card_pos.mp (by omega)
          obtain ⟨i, hiDiff⟩ := hPosL
          have hiL : i ∈ CLeft.val := (mem_sdiff.mp hiDiff).1
          have hCardRL : (CRight.val \ CLeft.val).card = (CLeft.val \ CRight.val).card := by
            have hL := card_sdiff_add_card_inter CLeft.val CRight.val
            have hR := card_sdiff_add_card_inter CRight.val CLeft.val
            rw [inter_comm] at hR
            rw [CLeft.property] at hL
            rw [CRight.property] at hR
            omega
          have hPosR : (CRight.val \ CLeft.val).Nonempty := card_pos.mp (by omega)
          obtain ⟨j, hjDiff⟩ := hPosR
          have hjR : j ∈ CRight.val := (mem_sdiff.mp hjDiff).1
          have hjNotL : j ∉ CLeft.val := (mem_sdiff.mp hjDiff).2
          have hjNotErase : j ∉ CLeft.val.erase i := fun hjE => hjNotL (mem_erase.mp hjE).2
          let CMid : Row m b := ⟨insert j (CLeft.val.erase i), by
            rw [card_insert_of_notMem hjNotErase, card_erase_of_mem hiL, CLeft.property]
            omega⟩
          have hStepLeft : (CLeft.val \ CMid.val).card ≤ 1 := by
            have hSubSingleton : CLeft.val \ CMid.val ⊆ {i} := by
              intro x hx
              have ⟨hxL, hxNotMid⟩ := mem_sdiff.mp hx
              rw [mem_singleton]
              by_contra hxi
              exact hxNotMid (mem_insert_of_mem (mem_erase.mpr ⟨hxi, hxL⟩))
            exact le_trans (card_le_card hSubSingleton) (by simp)
          have hDiffMid : CMid.val \ CRight.val = (CLeft.val \ CRight.val).erase i := by
            ext x
            simp only [CMid, mem_sdiff, mem_insert, mem_erase]
            constructor
            · rintro ⟨rfl | ⟨hxi, hxL⟩, hxNotR⟩
              · exact absurd hjR hxNotR
              · exact ⟨hxi, hxL, hxNotR⟩
            · rintro ⟨hxi, hxL, hxNotR⟩
              exact ⟨Or.inr ⟨hxi, hxL⟩, hxNotR⟩
          have hMidCard : (CMid.val \ CRight.val).card ≤ k := by
            rw [hDiffMid, card_erase_of_mem hiDiff]
            omega
          exact (zeroExcess_adjacent_rows_eq hb hm hTwo v hy CLeft CMid hStepLeft).trans
            (ih CMid CRight hMidCard)
    let CBaseSet : Finset (Fin m) :=
      (univ : Finset (Fin b)).map (Fin.castLEEmb (by omega : b ≤ m))
    let rBase : Row m b := ⟨CBaseSet, by simp [CBaseSet]⟩
    have hConst : ∀ C : Row m b, y C = y rBase := fun C =>
      hConn b C rBase (by
        calc
          (C.val \ rBase.val).card ≤ C.val.card := card_le_card sdiff_subset
          _ = b := C.property)
    refine ⟨y rBase, ?_, hConst⟩
    have hBaseNonempty : rBase.val.Nonempty := card_pos.mp (by rw [rBase.property]; omega)
    obtain ⟨sDrop, hsDrop⟩ := hBaseNonempty
    let S : Finset (Fin m) := rBase.val.erase sDrop
    have hS : S.card + 1 = b := by
      rw [card_erase_of_mem hsDrop, rBase.property]
      omega
    have hColZero : ((chowdhury v 0)ᵀ.mulVec y) (zeroExcessDualOneCol S hS) = 0 := by
      rw [hy, Pi.zero_apply]
    rw [chowdhury_zeroExcessDualOne_mulVec_apply,
      zeroExcess_filter_sum_eq_compl_sum y S hS] at hColZero
    have hSummandConst : ∀ z ∈ Sᶜ, extRowVal S y z = y rBase := by
      intro z hz
      rw [extRowVal_of_notMem y S hS (mem_compl.mp hz)]
      exact hConst _
    rw [Finset.sum_congr rfl hSummandConst, Finset.sum_const, nsmul_eq_mul] at hColZero
    have hComplCard : Sᶜ.card = 3 := by
      rw [card_compl, Fintype.card_fin]
      omega
    rw [hComplCard] at hColZero
    simpa using hColZero
  · rintro ⟨κ, hThreeKappa, hConst⟩
    funext col
    rw [Pi.zero_apply]
    have hFirstEmpty : col.val.1 = ∅ := card_eq_zero.mp col.property.1
    let S : Finset (Fin m) := col.val.2
    have hS : S.card + 1 = b := col.property.2.1
    have hColEq : col = zeroExcessDualOneCol S hS := by
      apply Subtype.ext
      exact Prod.ext hFirstEmpty rfl
    rw [hColEq, chowdhury_zeroExcessDualOne_mulVec_apply,
      zeroExcess_filter_sum_eq_compl_sum y S hS]
    have hSummandConst : ∀ z ∈ Sᶜ, extRowVal S y z = κ := by
      intro z hz
      rw [extRowVal_of_notMem y S hS (mem_compl.mp hz)]
      exact hConst _
    rw [Finset.sum_congr rfl hSummandConst, Finset.sum_const, nsmul_eq_mul]
    have hComplCard : Sᶜ.card = 3 := by
      rw [card_compl, Fintype.card_fin]
      omega
    rw [hComplCard]
    simpa using hThreeKappa

/-- **Higher-Dimensional Zero-Excess Dual-Degree-One Full Row Rank (`b ≥ 3`, `e = 0`, `m = b + 2`,
`(2 : F) ≠ 0`, `(3 : F) ≠ 0`)**: in characteristic `0` and all prime characteristics `p ≥ 5`,
`chowdhury v 0` has trivial left kernel at `m = b + 2` for every `b ≥ 3`. -/
theorem chowdhury_higherDim_dualDegreeOne_zeroExcess_fullRowRank
    {F : Type*} [Field F] {m b : ℕ}
    (hb : 3 ≤ b) (hm : m = b + 2) (hTwo : (2 : F) ≠ 0) (hThree : (3 : F) ≠ 0)
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F) :
    (chowdhury v 0)ᵀ.mulVec y = 0 ↔ y = 0 := by
  rw [chowdhury_higherDim_dualDegreeOne_zeroExcess_leftKernel_iff hb hm hTwo v y]
  constructor
  · rintro ⟨κ, hThreeKappa, hConst⟩
    have hKappaZero : κ = 0 := (mul_eq_zero.mp hThreeKappa).resolve_left hThree
    funext C
    rw [hConst C, hKappaZero, Pi.zero_apply]
  · rintro rfl
    exact ⟨0, mul_zero (3 : F), fun _ => rfl⟩

/-- **Characteristic-`3` Exact `1`-Dimensional Constant Left Kernel at `(b ≥ 3, e = 0, m = b + 2)`**:
at `d = 1, e = 0` in characteristic `3` (`[CharP F 3]`), where Fan's condition
`(e + 1)(p - 2) ≥ d + 1` evaluates to `1 < 2`, `chowdhury v 0` fails full row rank and its left
kernel is the `1`-dimensional subspace of constant vectors `C ↦ κ`. -/
theorem chowdhury_higherDim_dualDegreeOne_zeroExcess_charThree_leftKernel_iff
    {F : Type*} [Field F] [CharP F 3] {m b : ℕ}
    (hb : 3 ≤ b) (hm : m = b + 2)
    (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F) :
    (chowdhury v 0)ᵀ.mulVec y = 0 ↔ ∃ κ : F, ∀ C : Row m b, y C = κ := by
  have hThreeZero : (3 : F) = 0 := by simpa using (CharP.cast_eq_zero F 3)
  have hTwoNe : (2 : F) ≠ 0 := by
    intro hTwoZ
    have hOneZero : (1 : F) = 0 := by
      calc
        (1 : F) = (3 : F) - (2 : F) := by ring
        _ = 0 := by rw [hThreeZero, hTwoZ, sub_zero]
    exact one_ne_zero hOneZero
  rw [chowdhury_higherDim_dualDegreeOne_zeroExcess_leftKernel_iff hb hm hTwoNe v y]
  simp [hThreeZero]

theorem chowdhury_higherDim_dualDegreeOne_zeroExcess_charThree_nonzero_leftKernel
    {F : Type*} [Field F] [CharP F 3] {m b : ℕ}
    (hb : 3 ≤ b) (hm : m = b + 2)
    (v : Matrix (Fin m) (Fin (b + 1)) F) :
    ∃ y : Row m b → F, y ≠ 0 ∧ (chowdhury v 0)ᵀ.mulVec y = 0 := by
  let CBaseSet : Finset (Fin m) :=
    (univ : Finset (Fin b)).map (Fin.castLEEmb (by omega : b ≤ m))
  let rBase : Row m b := ⟨CBaseSet, by simp [CBaseSet]⟩
  refine ⟨fun _ => 1, ?_, ?_⟩
  · intro hZero
    exact one_ne_zero (congrFun hZero rBase)
  · rw [chowdhury_higherDim_dualDegreeOne_zeroExcess_charThree_leftKernel_iff hb hm v]
    exact ⟨1, fun _ => rfl⟩

/-- **All-Field Dual-Degree-One Rank-Deficiency Criteria (`d = 1`, `m = b + e + 2`, all `b ≥ 2`,
all `e ≥ 0`, arbitrary `Field F`)**:
1. When `(2 : F) = 0` (`char(F) = 2`), every `(b + e + 2)`-arc `v` in `PG(b, F)` (`b ≥ 1, e ≥ 0`)
   has a nonzero left-kernel vector (with `dim ker ≥ b + 1` via
   `chowdhury_dualDegreeOne_charTwo_pointKernel_linearIndependent`);
2. When `(2 : F) ≠ 0` and `b = 2` (`m = e + 4`, `e ≥ 0`), `chowdhury v e` on a planar `(e + 4)`-arc
   has a nonzero left-kernel vector if and only if `LiesOnPlaneConic v`;
3. When `(2 : F) ≠ 0`, `b ≥ 3`, and `e ≥ 1` (`m = b + e + 2`), `chowdhury v e` has trivial left
   kernel (`y = 0`) on every `(b + e + 2)`-arc `v`;
4. When `(2 : F) ≠ 0`, `b ≥ 3`, and `e = 0` (`m = b + 2`), `(chowdhury v 0)ᵀ *ᵥ y = 0` if and only
   if `y` is a constant `κ` with `(3 : F) * κ = 0` (trivial left kernel when `(3 : F) ≠ 0`, and
   `1`-dimensional constant left kernel when `(3 : F) = 0`). -/
theorem chowdhury_dualDegreeOne_all_fields_classification {F : Type*} [Field F] :
    ((2 : F) = 0 →
      ∀ {m b e : ℕ}, 1 ≤ b → m = b + e + 2 →
        ∀ {v : Matrix (Fin m) (Fin (b + 1)) F}, IsArc v →
          ∃ y : Row m b → F, y ≠ 0 ∧ (chowdhury v e)ᵀ.mulVec y = 0) ∧
    ((2 : F) ≠ 0 →
      (∀ {m e : ℕ}, m = e + 4 →
        ∀ {v : Matrix (Fin m) (Fin 3) F}, IsArc v →
          ((∃ y : Row m 2 → F, y ≠ 0 ∧ (chowdhury (b := 2) v e)ᵀ.mulVec y = 0) ↔
            LiesOnPlaneConic v)) ∧
      (∀ {m b e : ℕ}, 3 ≤ b → 1 ≤ e → m = b + e + 2 →
        ∀ {v : Matrix (Fin m) (Fin (b + 1)) F}, IsArc v →
          ∀ y : Row m b → F, (chowdhury v e)ᵀ.mulVec y = 0 ↔ y = 0) ∧
      (∀ {m b : ℕ}, 3 ≤ b → m = b + 2 →
        ∀ (v : Matrix (Fin m) (Fin (b + 1)) F) (y : Row m b → F),
          (chowdhury v 0)ᵀ.mulVec y = 0 ↔
            ∃ κ : F, (3 : F) * κ = 0 ∧ ∀ C : Row m b, y C = κ)) :=
  ⟨fun hTwoZ {_ _ _} hb hm {_} hv =>
      chowdhury_dualDegreeOne_nonzero_leftKernel_of_two_eq_zero hb hm hTwoZ hv,
   fun hTwoNe =>
     ⟨fun {_ _} hm {_} hv =>
        chowdhury_plane_dualDegreeOne_nonzero_leftKernel_iff_liesOnPlaneConic hTwoNe hm hv,
      fun {_ _ _} hb he hm {_} hv y =>
        chowdhury_higherDim_dualDegreeOne_fullRowRank_of_two_ne_zero hb he hm hTwoNe hv y,
      fun {_ _} hb hm v y =>
        chowdhury_higherDim_dualDegreeOne_zeroExcess_leftKernel_iff hb hm hTwoNe v y⟩⟩

end HigherDimZeroExcessDualDegreeOne

end TruthMines.Results.ChowdhuryBinaryFormDuality
