/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.MazurWindingThreePlanarDiagram

/-!
# Pillar XXV-B — Universal `3`-Circle All-Pair-Merge Discriminant Vanishing & Mazur `2`-Torsion Rank Jump

Establishes the exact universal-coefficient and deformed `(h, t)` Frobenius cohomology of any
all-pair-merge `3`-circle `0`-smoothing diagram (`mazurLinkDiagram` and `whiteheadLinkDiagram`)
over an arbitrary commutative ring `R` (with **zero** `IsUnit (2 : R)` assumption):

1. **Exact `ℤ[h, t]` Discriminant Annihilation (`threeCircle_allPairMerge_discriminant_annihilates`)**:
   - Whenever all three pairs `(0, 2)`, `(1, 2)`, `(0, 1)` of a `3`-circle `0`-smoothing merge at
     weight-`1` cube edges, `(h ^ 2 + 4 * t)` annihilates every component `g b₀ b₁ b₂` of any
     degree-`0` cocycle over *every* commutative ring `R` (including characteristic `2`).
   - Consequently, whenever `IsUnit (h ^ 2 + 4 * t)` (including rational Lee `(0, 1)` over `ℚ` and
     Bar-Natan `(1, 0)` over `ℚ` **and** `ZMod 2`), unnormalized `H⁰(mazurLinkDiagram; R, h, t)`
     (`= ZH (-2)`) vanishes identically (`Subsingleton`).
2. **Exact Universal-Coefficient Formula & `2`-Torsion Rank Jump at `(h, t) = (0, 0)`**:
   - Over *every* commutative ring `R`, constructs the explicit `R`-linear isomorphism
     `mazurHZeroUndeformedEquiv R : H⁰(mazurLinkDiagram; R, 0, 0) ≃ₗ[R] R × ker(2 · -)`
     (and hence `ZH (-2)(mazurStrandOrientation; R, 0, 0) ≃ₗ[R] R × R[2]`).
   - Machine-checks the integral `2`-torsion rank jump
     `Module.finrank ℚ (ZH (-2)(mazur; ℚ, 0, 0)) = 1 < 2 = Module.finrank (ZMod 2) (ZH (-2)(mazur; ZMod 2, 0, 0))`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

universe u

/-! ## Section 1: Pure `3`-Circle All-Pair-Merge Algebra over Arbitrary `CommRing R` -/

/-- Pairwise `(h, t)`-Frobenius merge equations on a `3`-circle state `g : Bool → Bool → Bool → R`:
`0` merges circles `(0, 2)` (spectator `1`), `1` merges `(1, 2)` (spectator `0`), and
`2` merges `(0, 1)` (spectator `2`). -/
def pairMergeEq {R : Type*} [CommRing R] (h t : R)
    (g : Bool → Bool → Bool → R) : Fin 3 → Bool → Bool → R
  | 0, b₁, b_out =>
      boolSum fun a => boolSum fun b => frobeniusMulCoeff h t a b b_out * g a b₁ b
  | 1, b₀, b_out =>
      boolSum fun a => boolSum fun b => frobeniusMulCoeff h t a b b_out * g b₀ a b
  | 2, b₂, b_out =>
      boolSum fun a => boolSum fun b => frobeniusMulCoeff h t a b b_out * g a b b₂

/-- **Universal `ℤ[h, t]` Discriminant Annihilation on `3`-Circle All-Pair-Merge Cocycles**:
over *every* commutative ring `R` (including characteristic `2`), if `pairMergeEq h t g = 0`, then
`(h ^ 2 + 4 * t) * g b₀ b₁ b₂ = 0` for all `b₀, b₁, b₂ : Bool`. -/
theorem threeCircle_allPairMerge_discriminant_annihilates {R : Type*} [CommRing R] (h t : R)
    (g : Bool → Bool → Bool → R)
    (hm : ∀ (k : Fin 3) (b_spec b_out : Bool), pairMergeEq h t g k b_spec b_out = 0) :
    ∀ b₀ b₁ b₂ : Bool, (h ^ 2 + 4 * t) * g b₀ b₁ b₂ = 0 := by
  have e02_00 : g false false false + t * g true false true = 0 := by
    simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 0 false false
  have e02_10 : g false true false + t * g true true true = 0 := by
    simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 0 true false
  have e12_10 : g true false false + t * g true true true = 0 := by
    simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 1 true false
  have e01_10 : g false false true + t * g true true true = 0 := by
    simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 2 true false
  have e01_01 : g false true false + g true false false + h * g true true false = 0 := by
    simpa [pairMergeEq, boolSum, frobeniusMulCoeff, add_assoc] using hm 2 false true
  have e02_11 : g false true true + g true true false + h * g true true true = 0 := by
    simpa [pairMergeEq, boolSum, frobeniusMulCoeff, add_assoc] using hm 0 true true
  have e12_11 : g true false true + g true true false + h * g true true true = 0 := by
    simpa [pairMergeEq, boolSum, frobeniusMulCoeff, add_assoc] using hm 1 true true
  have e01_11 : g false true true + g true false true + h * g true true true = 0 := by
    simpa [pairMergeEq, boolSum, frobeniusMulCoeff, add_assoc] using hm 2 true true
  have hd_111 : (h ^ 2 + 4 * t) * g true true true = 0 := by
    linear_combination 2 * e02_10 + 2 * e12_10 - 2 * e01_01 + h * e02_11 + h * e12_11 - h * e01_11
  have hd_010 : (h ^ 2 + 4 * t) * g false true false = 0 := by
    linear_combination (h ^ 2 + 4 * t) * e02_10 - t * hd_111
  have hd_100 : (h ^ 2 + 4 * t) * g true false false = 0 := by
    linear_combination (h ^ 2 + 4 * t) * e12_10 - t * hd_111
  have hd_001 : (h ^ 2 + 4 * t) * g false false true = 0 := by
    linear_combination (h ^ 2 + 4 * t) * e01_10 - t * hd_111
  have hh_110 : h * g true true false + g false true false + g true false false = 0 := by
    linear_combination e01_01
  have h2_110 : 2 * g true true false + h * g true true true = 0 := by
    linear_combination e02_11 + e12_11 - e01_11
  have hd_110 : (h ^ 2 + 4 * t) * g true true false = 0 := by
    linear_combination h * hh_110 + (2 * t) * h2_110 - h * e02_10 - h * e12_10
  have hd_011 : (h ^ 2 + 4 * t) * g false true true = 0 := by
    linear_combination (h ^ 2 + 4 * t) * e02_11 - hd_110 - h * hd_111
  have hd_101 : (h ^ 2 + 4 * t) * g true false true = 0 := by
    linear_combination (h ^ 2 + 4 * t) * e12_11 - hd_110 - h * hd_111
  have hd_000 : (h ^ 2 + 4 * t) * g false false false = 0 := by
    linear_combination (h ^ 2 + 4 * t) * e02_00 - t * hd_101
  intro b₀ b₁ b₂
  cases b₀ <;> cases b₁ <;> cases b₂
  · exact hd_000
  · exact hd_001
  · exact hd_010
  · exact hd_011
  · exact hd_100
  · exact hd_101
  · exact hd_110
  · exact hd_111

/-- Exact undeformed `(h, t) = (0, 0)` solution space of `pairMergeEq 0 0 g = 0` over *every*
commutative ring `R`: `g(T, T, T)` is free in `R`, `g(T, T, F) = g(T, F, T) = g(F, T, T) = u`
lies in the `2`-torsion submodule `2 * u = 0`, and all four remaining entries vanish. -/
theorem threeCircle_allPairMerge_undeformed_iff {R : Type*} [CommRing R]
    (g : Bool → Bool → Bool → R) :
    (∀ (k : Fin 3) (b_spec b_out : Bool), pairMergeEq (0 : R) 0 g k b_spec b_out = 0) ↔
      (g false false false = 0 ∧
       g false false true = 0 ∧
       g false true false = 0 ∧
       g true false false = 0 ∧
       g false true true = g true true false ∧
       g true false true = g true true false ∧
       (2 : R) * g true true false = 0) := by
  constructor
  · intro hm
    have h000 : g false false false = 0 := by
      simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 0 false false
    have h010 : g false true false = 0 := by
      simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 0 true false
    have h100 : g true false false = 0 := by
      simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 1 true false
    have h001 : g false false true = 0 := by
      simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 2 true false
    have e02 : g false true true + g true true false = 0 := by
      simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 0 true true
    have e12 : g true false true + g true true false = 0 := by
      simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 1 true true
    have e01 : g false true true + g true false true = 0 := by
      simpa [pairMergeEq, boolSum, frobeniusMulCoeff] using hm 2 true true
    have h2 : (2 : R) * g true true false = 0 := by
      linear_combination e02 + e12 - e01
    refine ⟨h000, h001, h010, h100, ?_, ?_, h2⟩
    · linear_combination e02 - h2
    · linear_combination e12 - h2
  · rintro ⟨h000, h001, h010, h100, h011, h101, h2⟩ k b_spec b_out
    fin_cases k <;> cases b_spec <;> cases b_out <;>
      dsimp only [pairMergeEq, boolSum, frobeniusMulCoeff] <;>
      simp only [h000, h001, h010, h100, h011, h101, mul_zero, zero_mul, one_mul, zero_add,
        add_zero] <;>
      linear_combination h2

/-! ## Section 2: Application to `mazurLinkDiagram` -/

private theorem koszulEdgeSign_sq_eq_one {n : ℕ} (R : Type*) [CommRing R]
    (v : CubeVertex n) (i : Fin n) :
    koszulEdgeSign R v i * koszulEdgeSign R v i = 1 := by
  unfold koszulEdgeSign
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private theorem koszulEdgeSign_smul_eq_zero_iff {n : ℕ} {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    (v : CubeVertex n) (i : Fin n) (x : M) :
    koszulEdgeSign R v i • x = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have h1 := congrArg (fun y => koszulEdgeSign R v i • y) hx
    rwa [smul_smul, koszulEdgeSign_sq_eq_one, one_smul, smul_zero] at h1
  · rintro rfl; exact smul_zero _

private def singleBitWeightOne {n : ℕ} (i₀ : Fin n) :
    { v : CubeVertex n // cubeWeight v = 1 } :=
  ⟨fun j => j == i₀, by
    change (Finset.univ.filter (fun j : Fin n => (j == i₀) = true)).card = 1
    have hset : Finset.univ.filter (fun j : Fin n => (j == i₀) = true) = {i₀} := by
      ext j; simp
    rw [hset, Finset.card_singleton]⟩

private def mazurRep0 : CycleRep mazurLinkDiagram.basePerm := ⟨0, by decide⟩
private def mazurRep1 : CycleRep mazurLinkDiagram.basePerm := ⟨3, by decide⟩
private def mazurRep2 : CycleRep mazurLinkDiagram.basePerm := ⟨5, by decide⟩

private theorem mazurRep_cases (c : CycleRep mazurLinkDiagram.basePerm) :
    c = mazurRep0 ∨ c = mazurRep1 ∨ c = mazurRep2 := by
  rcases c with ⟨x, hx⟩
  have h : x = 0 ∨ x = 3 ∨ x = 5 := by revert hx; fin_cases x <;> decide
  rcases h with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private def mazurThreeState (b₀ b₁ b₂ : Bool) : CycleRep mazurLinkDiagram.basePerm → Bool :=
  fun c => if c.1 = 0 then b₀ else if c.1 = 3 then b₁ else b₂

private theorem mazurThreeState_eta (σ : CycleRep mazurLinkDiagram.basePerm → Bool) :
    σ = mazurThreeState (σ mazurRep0) (σ mazurRep1) (σ mazurRep2) := by
  funext c
  rcases mazurRep_cases c with rfl | rfl | rfl <;> rfl

private def mazurZeroStateToTriple {R : Type u} [CommRing R] (h t : R)
    (z : (mazurLinkDiagram.toNatCochainComplex R h t).obj 0) :
    Bool → Bool → Bool → R :=
  fun b₀ b₁ b₂ => diagramObjZeroEquiv R h t mazurLinkDiagram z (mazurThreeState b₀ b₁ b₂)

private theorem mazur_crossing_reps (i : Fin 7) :
    (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA i) = mazurRep0 ∧
      cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB i) = mazurRep2) ∨
    (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA i) = mazurRep1 ∧
      cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB i) = mazurRep2) ∨
    (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA i) = mazurRep0 ∧
      cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB i) = mazurRep1) := by
  fin_cases i
  · exact Or.inl ⟨by decide, by decide⟩
  · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
  · exact Or.inr (Or.inr ⟨by decide, by decide⟩)
  · exact Or.inr (Or.inl ⟨by decide, by decide⟩)
  · exact Or.inl ⟨by decide, by decide⟩
  · exact Or.inl ⟨by decide, by decide⟩
  · exact Or.inl ⟨by decide, by decide⟩

private theorem mazur_lift_k0 {I₂ : Type*} (fwd : CycleRep mazurLinkDiagram.basePerm → I₂)
    (σ₂ : I₂ → Bool) (a b : Bool) :
    liftMergeState fwd mazurRep0 mazurRep2 σ₂ a b =
      mazurThreeState a (σ₂ (fwd mazurRep1)) b := by
  funext c; rcases mazurRep_cases c with rfl | rfl | rfl <;> rfl

private theorem mazur_lift_k1 {I₂ : Type*} (fwd : CycleRep mazurLinkDiagram.basePerm → I₂)
    (σ₂ : I₂ → Bool) (a b : Bool) :
    liftMergeState fwd mazurRep1 mazurRep2 σ₂ a b =
      mazurThreeState (σ₂ (fwd mazurRep0)) a b := by
  funext c; rcases mazurRep_cases c with rfl | rfl | rfl <;> rfl

private theorem mazur_lift_k2 {I₂ : Type*} (fwd : CycleRep mazurLinkDiagram.basePerm → I₂)
    (σ₂ : I₂ → Bool) (a b : Bool) :
    liftMergeState fwd mazurRep0 mazurRep1 σ₂ a b =
      mazurThreeState a b (σ₂ (fwd mazurRep2)) := by
  funext c; rcases mazurRep_cases c with rfl | rfl | rfl <;> rfl

/-- Degree-`0` differential formula on any all-merge diagram `D` recording `w.1 i₀ = true`. -/
theorem d_zero_apply_bit_of_allMerge {R : Type u} [CommRing R] (h t : R) {n m : ℕ}
    (D : CheckerboardLinkDiagram n m)
    (hmerge : ∀ i : Fin n, cycleRepOf D.basePerm (D.dartA i) ≠ cycleRepOf D.basePerm (D.dartB i))
    (z : (D.toNatCochainComplex R h t).obj 0)
    (w : { v : CubeVertex n // cubeWeight v = 1 }) :
    ∃ i₀ : Fin n, w.1 i₀ = true ∧
      ((D.toNatCochainComplex R h t).d 0 z : DiagramDegObj R D 1) w =
        koszulEdgeSign R (Function.update w.1 i₀ false) i₀ •
          multiCircleMerge h t (cycleFwd D.basePerm (smoothedPerm D w.1))
            (cycleRepOf D.basePerm (D.dartA i₀)) (cycleRepOf D.basePerm (D.dartB i₀))
            (cycleRepOf (smoothedPerm D w.1) (D.dartA i₀))
            (diagramObjZeroEquiv R h t D z) := by
  let z' : DiagramDegObj R D 0 := z
  obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp w.2
  have hmem : ∀ j : Fin n, w.1 j = true ↔ j = i₀ := by
    intro j; simpa using Finset.ext_iff.mp hi₀ j
  have hwi : w.1 i₀ = true := (hmem i₀).mpr rfl
  refine ⟨i₀, hwi, ?_⟩
  have hother : ∀ j : Fin n, j ≠ i₀ → w.1 j = false := fun j hj =>
    Bool.eq_false_iff.mpr (mt (hmem j).mp hj)
  have hupd : Function.update w.1 i₀ false = (fun _ => false) := by
    funext j; by_cases hj : j = i₀
    · subst hj; simp
    · rw [Function.update_of_ne hj]; exact hother j hj
  change ((D.toNatCochainComplex R h t).d 0 z' : DiagramDegObj R D 1) w = _
  rw [diagramToNatComplex_d_apply D h t 0 z' w, Finset.sum_eq_single i₀
    (fun j _ hji => by simp only [hother j hji, Bool.false_eq_true, ↓reduceDIte])
    (fun hm => absurd (Finset.mem_univ i₀) hm)]
  have hw0 : cubeWeight (Function.update w.1 i₀ false) = 0 := by rw [hupd]; simp [cubeWeight]
  have hz0 : z' ⟨Function.update w.1 i₀ false, hw0⟩ =
      castPermState
        ((congrArg (smoothedPerm D) hupd).trans (smoothedPerm_zeroCubeVertex D)).symm
        (diagramObjZeroEquiv R h t D z) := by
    funext τ; dsimp only [z', diagramObjZeroEquiv, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, castPermState_apply]
    exact diagramDegObj_congr_eval D z' hupd _ _ (fun _ _ _ => rfl)
  simp only [hwi, ↓reduceDIte, hw0]; rw [hz0]
  have hcast : ∀ {P₁ : Equiv.Perm (Fin m)} (e : P₁ = D.basePerm)
      (hs₁ : smoothedPerm D w.1 = P₁ * Equiv.swap (D.dartA i₀) (D.dartB i₀))
      (hs₀ : smoothedPerm D w.1 = D.basePerm * Equiv.swap (D.dartA i₀) (D.dartB i₀))
      (g : MultiCircleState R (CycleRep D.basePerm)),
      (permSwapValidSaddle P₁ (smoothedPerm D w.1) (D.dartA i₀) (D.dartB i₀) (D.dart_ne i₀) hs₁).toPlanarSaddleEdge.eval
        h t (castPermState e.symm g) =
      (permSwapValidSaddle D.basePerm (smoothedPerm D w.1) (D.dartA i₀) (D.dartB i₀) (D.dart_ne i₀) hs₀).toPlanarSaddleEdge.eval
        h t g := by intro _ e _ _ _; subst e; rfl
  rw [hcast ((congrArg (smoothedPerm D) hupd).trans (smoothedPerm_zeroCubeVertex D)) _
    (by have hs := smoothedPerm_step D w.1 i₀ hwi; rwa [hupd, smoothedPerm_zeroCubeVertex] at hs)]
  rw [(permSwapEdge_sameSaddle_merge D.basePerm (smoothedPerm D w.1)
    (D.dartA i₀) (D.dartB i₀) (D.dart_ne i₀) _ (hmerge i₀)
    (cycleRepOf D.basePerm (D.dartA i₀)) (cycleRepOf D.basePerm (D.dartB i₀))
    (cycleRepOf (smoothedPerm D w.1) (D.dartA i₀)) (Or.inl ⟨rfl, rfl⟩) rfl).eval_eq h t]
  rfl

private def mazurCircleTag : Fin 14 → Fin 3 :=
  ![0, 0, 0, 1, 1, 2, 2, 2, 1, 2, 0, 0, 2, 2]

private theorem mazurCircleTag_ite_eq {α : Type*} {π : Equiv.Perm (Fin 14)} {tc : Fin 3}
    (hstep : ∀ x : Fin 14, (mazurCircleTag (π x) == tc) = (mazurCircleTag x == tc))
    (x : Fin 14) (a b : α) :
    (if (mazurCircleTag (cycleRepOf π x).1 == tc) then a else b) =
      if (mazurCircleTag x == tc) then a else b := by
  have hiter : ∀ (k : ℕ) (y : Fin 14),
      (mazurCircleTag (iterApply π k y) == tc) = (mazurCircleTag y == tc) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro y; dsimp [iterApply]; rw [hstep, ih]
  have hmem : ∀ {z : Fin 14}, z ∈ permOrbit π x →
      (mazurCircleTag z == tc) = (mazurCircleTag x == tc) := by
    intro z hz; unfold permOrbit at hz
    rcases Finset.mem_image.mp hz with ⟨k, _, hk⟩
    rw [← hk, hiter k x]
  have hrep : (cycleRepOf π x).1 ∈ permOrbit π x := by
    rw [← permOrbit_cycleRepOf π x]
    exact Finset.mem_image.mpr ⟨0, by decide, rfl⟩
  rw [hmem hrep]

private theorem mazur_smoothedPerm_singleBit (i₀ : Fin 7) :
    smoothedPerm mazurLinkDiagram (singleBitWeightOne i₀).1 =
      mazurLinkDiagram.basePerm *
        Equiv.swap (mazurLinkDiagram.dartA i₀) (mazurLinkDiagram.dartB i₀) := by
  have hwi : (singleBitWeightOne i₀).1 i₀ = true := by simp [singleBitWeightOne]
  have hupd : Function.update (singleBitWeightOne i₀).1 i₀ false = (fun _ => false) := by
    funext j; by_cases hj : j = i₀
    · subst hj; simp
    · rw [Function.update_of_ne hj]; simp [singleBitWeightOne, hj]
  have hs := smoothedPerm_step mazurLinkDiagram (singleBitWeightOne i₀).1 i₀ hwi
  rwa [hupd, smoothedPerm_zeroCubeVertex] at hs

private theorem mazur_eval_merge_k0 {R : Type u} [CommRing R] (h t : R)
    {I₂ : Type*} (fwd : CycleRep mazurLinkDiagram.basePerm → I₂) (c_out : I₂)
    (f : MultiCircleState R (CycleRep mazurLinkDiagram.basePerm))
    (σ₂ : I₂ → Bool) (b_spec b_out : Bool)
    (h_sp : σ₂ (fwd mazurRep1) = b_spec) (h_out : σ₂ c_out = b_out)
    (hz : multiCircleMerge h t fwd mazurRep0 mazurRep2 c_out f σ₂ = 0) :
    pairMergeEq h t (fun b₀ b₁ b₂ => f (mazurThreeState b₀ b₁ b₂)) 0 b_spec b_out = 0 := by
  rw [multiCircleMerge_apply] at hz
  dsimp only [pairMergeEq]
  rw [← hz]; congr 1; funext a; congr 1; funext b
  rw [h_out, mazur_lift_k0, h_sp]

private theorem mazur_eval_merge_k1 {R : Type u} [CommRing R] (h t : R)
    {I₂ : Type*} (fwd : CycleRep mazurLinkDiagram.basePerm → I₂) (c_out : I₂)
    (f : MultiCircleState R (CycleRep mazurLinkDiagram.basePerm))
    (σ₂ : I₂ → Bool) (b_spec b_out : Bool)
    (h_sp : σ₂ (fwd mazurRep0) = b_spec) (h_out : σ₂ c_out = b_out)
    (hz : multiCircleMerge h t fwd mazurRep1 mazurRep2 c_out f σ₂ = 0) :
    pairMergeEq h t (fun b₀ b₁ b₂ => f (mazurThreeState b₀ b₁ b₂)) 1 b_spec b_out = 0 := by
  rw [multiCircleMerge_apply] at hz
  dsimp only [pairMergeEq]
  rw [← hz]; congr 1; funext a; congr 1; funext b
  rw [h_out, mazur_lift_k1, h_sp]

private theorem mazur_eval_merge_k2 {R : Type u} [CommRing R] (h t : R)
    {I₂ : Type*} (fwd : CycleRep mazurLinkDiagram.basePerm → I₂) (c_out : I₂)
    (f : MultiCircleState R (CycleRep mazurLinkDiagram.basePerm))
    (σ₂ : I₂ → Bool) (b_spec b_out : Bool)
    (h_sp : σ₂ (fwd mazurRep2) = b_spec) (h_out : σ₂ c_out = b_out)
    (hz : multiCircleMerge h t fwd mazurRep0 mazurRep1 c_out f σ₂ = 0) :
    pairMergeEq h t (fun b₀ b₁ b₂ => f (mazurThreeState b₀ b₁ b₂)) 2 b_spec b_out = 0 := by
  rw [multiCircleMerge_apply] at hz
  dsimp only [pairMergeEq]
  rw [← hz]; congr 1; funext a; congr 1; funext b
  rw [h_out, mazur_lift_k2, h_sp]

/-- Exact characterization of `z ∈ H⁰(mazurLinkDiagram; R, h, t)` via the `3` pairwise merge
equations `pairMergeEq h t (mazurZeroStateToTriple h t z) = 0`. -/
theorem mazur_mem_HZero_iff_pairMergeEq {R : Type u} [CommRing R] (h t : R)
    (z : (mazurLinkDiagram.toNatCochainComplex R h t).obj 0) :
    z ∈ (mazurLinkDiagram.toNatCochainComplex R h t).HZero ↔
      ∀ (k : Fin 3) (b_spec b_out : Bool),
        pairMergeEq h t (mazurZeroStateToTriple h t z) k b_spec b_out = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hz k b_spec b_out
    have hdz : ((mazurLinkDiagram.toNatCochainComplex R h t).d 0 z :
        DiagramDegObj R mazurLinkDiagram 1) = 0 := hz
    fin_cases k
    · let w₀ := singleBitWeightOne (0 : Fin 7)
      obtain ⟨i₀, hwi, hi₀⟩ :=
        d_zero_apply_bit_of_allMerge h t mazurLinkDiagram mazur_allCrossings_merge z w₀
      have hi0_eq : i₀ = 0 := by simpa [w₀, singleBitWeightOne] using hwi
      subst hi0_eq
      have hw_zero :
          koszulEdgeSign R (Function.update w₀.1 0 false) 0 •
            multiCircleMerge h t (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w₀.1))
              (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA 0))
              (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB 0))
              (cycleRepOf (smoothedPerm mazurLinkDiagram w₀.1) (mazurLinkDiagram.dartA 0))
              (diagramObjZeroEquiv R h t mazurLinkDiagram z) = 0 :=
        hi₀.symm.trans (congrFun hdz w₀)
      rw [koszulEdgeSign_smul_eq_zero_iff] at hw_zero
      have hpres : ∀ x : Fin 14,
          (mazurCircleTag (smoothedPerm mazurLinkDiagram w₀.1 x) == 1) =
            (mazurCircleTag x == 1) := by
        rw [mazur_smoothedPerm_singleBit 0]; intro x; fin_cases x <;> decide
      have hcA : cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA 0) = mazurRep0 := by decide
      have hcB : cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB 0) = mazurRep2 := by decide
      rw [hcA, hcB] at hw_zero
      exact mazur_eval_merge_k0 h t
        (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w₀.1))
        (cycleRepOf (smoothedPerm mazurLinkDiagram w₀.1) (mazurLinkDiagram.dartA 0))
        (diagramObjZeroEquiv R h t mazurLinkDiagram z)
        (fun d => if (mazurCircleTag d.1 == 1) then b_spec else b_out) b_spec b_out
        ((mazurCircleTag_ite_eq hpres mazurRep1.1 b_spec b_out).trans rfl)
        ((mazurCircleTag_ite_eq hpres (mazurLinkDiagram.dartA 0) b_spec b_out).trans rfl)
        (congrFun hw_zero _)
    · let w₁ := singleBitWeightOne (1 : Fin 7)
      obtain ⟨i₀, hwi, hi₀⟩ :=
        d_zero_apply_bit_of_allMerge h t mazurLinkDiagram mazur_allCrossings_merge z w₁
      have hi0_eq : i₀ = 1 := by simpa [w₁, singleBitWeightOne] using hwi
      subst hi0_eq
      have hw_zero :
          koszulEdgeSign R (Function.update w₁.1 1 false) 1 •
            multiCircleMerge h t (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w₁.1))
              (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA 1))
              (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB 1))
              (cycleRepOf (smoothedPerm mazurLinkDiagram w₁.1) (mazurLinkDiagram.dartA 1))
              (diagramObjZeroEquiv R h t mazurLinkDiagram z) = 0 :=
        hi₀.symm.trans (congrFun hdz w₁)
      rw [koszulEdgeSign_smul_eq_zero_iff] at hw_zero
      have hpres : ∀ x : Fin 14,
          (mazurCircleTag (smoothedPerm mazurLinkDiagram w₁.1 x) == 0) =
            (mazurCircleTag x == 0) := by
        rw [mazur_smoothedPerm_singleBit 1]; intro x; fin_cases x <;> decide
      have hcA : cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA 1) = mazurRep1 := by decide
      have hcB : cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB 1) = mazurRep2 := by decide
      rw [hcA, hcB] at hw_zero
      exact mazur_eval_merge_k1 h t
        (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w₁.1))
        (cycleRepOf (smoothedPerm mazurLinkDiagram w₁.1) (mazurLinkDiagram.dartA 1))
        (diagramObjZeroEquiv R h t mazurLinkDiagram z)
        (fun d => if (mazurCircleTag d.1 == 0) then b_spec else b_out) b_spec b_out
        ((mazurCircleTag_ite_eq hpres mazurRep0.1 b_spec b_out).trans rfl)
        ((mazurCircleTag_ite_eq hpres (mazurLinkDiagram.dartA 1) b_spec b_out).trans rfl)
        (congrFun hw_zero _)
    · let w₂ := singleBitWeightOne (2 : Fin 7)
      obtain ⟨i₀, hwi, hi₀⟩ :=
        d_zero_apply_bit_of_allMerge h t mazurLinkDiagram mazur_allCrossings_merge z w₂
      have hi0_eq : i₀ = 2 := by simpa [w₂, singleBitWeightOne] using hwi
      subst hi0_eq
      have hw_zero :
          koszulEdgeSign R (Function.update w₂.1 2 false) 2 •
            multiCircleMerge h t (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w₂.1))
              (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA 2))
              (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB 2))
              (cycleRepOf (smoothedPerm mazurLinkDiagram w₂.1) (mazurLinkDiagram.dartA 2))
              (diagramObjZeroEquiv R h t mazurLinkDiagram z) = 0 :=
        hi₀.symm.trans (congrFun hdz w₂)
      rw [koszulEdgeSign_smul_eq_zero_iff] at hw_zero
      have hpres : ∀ x : Fin 14,
          (mazurCircleTag (smoothedPerm mazurLinkDiagram w₂.1 x) == 2) =
            (mazurCircleTag x == 2) := by
        rw [mazur_smoothedPerm_singleBit 2]; intro x; fin_cases x <;> decide
      have hcA : cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA 2) = mazurRep0 := by decide
      have hcB : cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB 2) = mazurRep1 := by decide
      rw [hcA, hcB] at hw_zero
      exact mazur_eval_merge_k2 h t
        (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w₂.1))
        (cycleRepOf (smoothedPerm mazurLinkDiagram w₂.1) (mazurLinkDiagram.dartA 2))
        (diagramObjZeroEquiv R h t mazurLinkDiagram z)
        (fun d => if (mazurCircleTag d.1 == 2) then b_spec else b_out) b_spec b_out
        ((mazurCircleTag_ite_eq hpres mazurRep2.1 b_spec b_out).trans rfl)
        ((mazurCircleTag_ite_eq hpres (mazurLinkDiagram.dartA 2) b_spec b_out).trans rfl)
        (congrFun hw_zero _)
  · intro hm
    change ((mazurLinkDiagram.toNatCochainComplex R h t).d 0 z :
      DiagramDegObj R mazurLinkDiagram 1) = 0
    funext w
    obtain ⟨i₀, _, hi₀⟩ :=
      d_zero_apply_bit_of_allMerge h t mazurLinkDiagram mazur_allCrossings_merge z w
    refine hi₀.trans ?_
    change _ = (0 : MultiCircleState R (CycleRep (smoothedPerm mazurLinkDiagram w.1)))
    rw [koszulEdgeSign_smul_eq_zero_iff]
    funext σ₂
    change multiCircleMerge h t (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w.1))
        (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartA i₀))
        (cycleRepOf mazurLinkDiagram.basePerm (mazurLinkDiagram.dartB i₀))
        (cycleRepOf (smoothedPerm mazurLinkDiagram w.1) (mazurLinkDiagram.dartA i₀))
        (diagramObjZeroEquiv R h t mazurLinkDiagram z) σ₂ = 0
    rw [multiCircleMerge_apply]
    rcases mazur_crossing_reps i₀ with ⟨hcA, hcB⟩ | ⟨hcA, hcB⟩ | ⟨hcA, hcB⟩
    · rw [hcA, hcB]
      have h0 := hm 0
        (σ₂ (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w.1) mazurRep1))
        (σ₂ (cycleRepOf (smoothedPerm mazurLinkDiagram w.1) (mazurLinkDiagram.dartA i₀)))
      dsimp only [pairMergeEq, mazurZeroStateToTriple] at h0
      rw [← h0]; congr 1; funext a; congr 1; funext b; rw [mazur_lift_k0]
    · rw [hcA, hcB]
      have h1 := hm 1
        (σ₂ (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w.1) mazurRep0))
        (σ₂ (cycleRepOf (smoothedPerm mazurLinkDiagram w.1) (mazurLinkDiagram.dartA i₀)))
      dsimp only [pairMergeEq, mazurZeroStateToTriple] at h1
      rw [← h1]; congr 1; funext a; congr 1; funext b; rw [mazur_lift_k1]
    · rw [hcA, hcB]
      have h2 := hm 2
        (σ₂ (cycleFwd mazurLinkDiagram.basePerm (smoothedPerm mazurLinkDiagram w.1) mazurRep2))
        (σ₂ (cycleRepOf (smoothedPerm mazurLinkDiagram w.1) (mazurLinkDiagram.dartA i₀)))
      dsimp only [pairMergeEq, mazurZeroStateToTriple] at h2
      rw [← h2]; congr 1; funext a; congr 1; funext b; rw [mazur_lift_k2]

/-- **Universal Unit-Discriminant Vanishing of Unnormalized `H⁰(mazurLinkDiagram; R, h, t)`**:
over *every* commutative ring `R` (including `ZMod 2` at Bar-Natan `(1, 0)`), whenever
`IsUnit (h ^ 2 + 4 * t)`, `H⁰(mazurLinkDiagram; R, h, t)` (`= ZH (-2)`) is `Subsingleton`. -/
theorem mazur_HZero_raw_subsingleton_of_discriminant_unit
    (R : Type u) [CommRing R] (h t : R) (hu : IsUnit (h ^ 2 + 4 * t)) :
    Subsingleton ((mazurLinkDiagram.toNatCochainComplex R h t).HZero) := by
  obtain ⟨u, hu_eq⟩ := hu
  refine Subsingleton.intro (fun x y => ?_)
  have hsub : (x - y).1 ∈ (mazurLinkDiagram.toNatCochainComplex R h t).HZero := (x - y).2
  have hm := (mazur_mem_HZero_iff_pairMergeEq h t (x - y).1).mp hsub
  have hann := threeCircle_allPairMerge_discriminant_annihilates h t
    (mazurZeroStateToTriple h t (x - y).1) hm
  have hzero_val : (x - y).1 = 0 := by
    apply (diagramObjZeroEquiv R h t mazurLinkDiagram).injective
    rw [map_zero]; funext σ
    rw [mazurThreeState_eta σ]
    change mazurZeroStateToTriple h t (x - y).1 (σ mazurRep0) (σ mazurRep1) (σ mazurRep2) = 0
    have hd := hann (σ mazurRep0) (σ mazurRep1) (σ mazurRep2)
    calc
      mazurZeroStateToTriple h t (x - y).1 (σ mazurRep0) (σ mazurRep1) (σ mazurRep2)
          = ((↑(u⁻¹) : R) * (↑u : R)) *
              mazurZeroStateToTriple h t (x - y).1 (σ mazurRep0) (σ mazurRep1) (σ mazurRep2) := by
            rw [Units.inv_mul, one_mul]
      _ = (↑(u⁻¹) : R) * ((h ^ 2 + 4 * t) *
            mazurZeroStateToTriple h t (x - y).1 (σ mazurRep0) (σ mazurRep1) (σ mazurRep2)) := by
            rw [hu_eq]; ring
      _ = 0 := by rw [hd, mul_zero]
  exact sub_eq_zero.mp (Subtype.ext hzero_val)

/-- **Universal-Coefficient Isomorphism `H⁰(mazurLinkDiagram; R, 0, 0) ≃ₗ[R] R × ker(2 · -)`**:
over *every* commutative ring `R`, `H⁰(mazurLinkDiagram; R, 0, 0)` splits canonically into the
free `R`-summand generated by `X ⊗ X ⊗ X` and the `2`-torsion summand `ker(mulLeft R 2)` generated
by `X ⊗ X ⊗ 1 + X ⊗ 1 ⊗ X + 1 ⊗ X ⊗ X`. -/
def mazurHZeroUndeformedEquiv (R : Type u) [CommRing R] :
    (mazurLinkDiagram.toNatCochainComplex R 0 0).HZero ≃ₗ[R]
      (R × ↥(LinearMap.ker (LinearMap.mulLeft R (2 : R)))) where
  toFun z :=
    let g := mazurZeroStateToTriple (0 : R) 0 z.1
    have h2 : (2 : R) * g true true false = 0 :=
      ((threeCircle_allPairMerge_undeformed_iff g).mp
        ((mazur_mem_HZero_iff_pairMergeEq (0 : R) 0 z.1).mp z.2)).2.2.2.2.2.2
    (g true true true, ⟨g true true false, LinearMap.mem_ker.mpr h2⟩)
  map_add' x y := by
    have hm : diagramObjZeroEquiv R 0 0 mazurLinkDiagram (x + y).1 =
        diagramObjZeroEquiv R 0 0 mazurLinkDiagram x.1 +
          diagramObjZeroEquiv R 0 0 mazurLinkDiagram y.1 := map_add _ x.1 y.1
    apply Prod.ext
    · dsimp only [mazurZeroStateToTriple]; rw [hm]; rfl
    · apply Subtype.ext; dsimp only [mazurZeroStateToTriple]; rw [hm]; rfl
  map_smul' r x := by
    have hm : diagramObjZeroEquiv R 0 0 mazurLinkDiagram (r • x).1 =
        r • diagramObjZeroEquiv R 0 0 mazurLinkDiagram x.1 := map_smul _ r x.1
    apply Prod.ext
    · dsimp only [mazurZeroStateToTriple]; rw [hm]; rfl
    · apply Subtype.ext; dsimp only [mazurZeroStateToTriple]; rw [hm]; rfl
  invFun p :=
    let stateFn : (CycleRep mazurLinkDiagram.basePerm → Bool) → R := fun σ =>
      match σ mazurRep0, σ mazurRep1, σ mazurRep2 with
      | true,  true,  true  => p.1
      | true,  true,  false => p.2.1
      | true,  false, true  => p.2.1
      | false, true,  true  => p.2.1
      | _,     _,     _     => 0
    ⟨(diagramObjZeroEquiv R 0 0 mazurLinkDiagram).symm stateFn, by
      rw [mazur_mem_HZero_iff_pairMergeEq, threeCircle_allPairMerge_undeformed_iff]
      have hsym : diagramObjZeroEquiv R 0 0 mazurLinkDiagram
          ((diagramObjZeroEquiv R 0 0 mazurLinkDiagram).symm stateFn) = stateFn :=
        (diagramObjZeroEquiv R 0 0 mazurLinkDiagram).apply_symm_apply stateFn
      have h2 : (2 : R) * p.2.1 = 0 := LinearMap.mem_ker.mp p.2.2
      dsimp only [mazurZeroStateToTriple]; rw [hsym]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, h2⟩⟩
  left_inv z := by
    apply Subtype.ext
    apply (diagramObjZeroEquiv R 0 0 mazurLinkDiagram).injective
    dsimp only
    rw [(diagramObjZeroEquiv R 0 0 mazurLinkDiagram).apply_symm_apply]
    obtain ⟨h000, h001, h010, h100, h011, h101, _⟩ :=
      (threeCircle_allPairMerge_undeformed_iff (mazurZeroStateToTriple (0 : R) 0 z.1)).mp
        ((mazur_mem_HZero_iff_pairMergeEq (0 : R) 0 z.1).mp z.2)
    funext σ
    conv_rhs => rw [mazurThreeState_eta σ]
    change _ = mazurZeroStateToTriple (0 : R) 0 z.1 (σ mazurRep0) (σ mazurRep1) (σ mazurRep2)
    cases σ mazurRep0 <;> cases σ mazurRep1 <;> cases σ mazurRep2
    · exact h000.symm
    · exact h001.symm
    · exact h010.symm
    · exact h011.symm
    · exact h100.symm
    · exact h101.symm
    · rfl
    · rfl
  right_inv p := by
    rcases p with ⟨r, ⟨u, hu⟩⟩
    apply Prod.ext
    · dsimp only [mazurZeroStateToTriple]
      rw [(diagramObjZeroEquiv R 0 0 mazurLinkDiagram).apply_symm_apply]; rfl
    · apply Subtype.ext
      dsimp only [mazurZeroStateToTriple]
      rw [(diagramObjZeroEquiv R 0 0 mazurLinkDiagram).apply_symm_apply]; rfl

/-- Universal-coefficient isomorphism at writhe-normalized degree `-2` for `mazurStrandOrientation`:
`ZH (-2)(mazurStrandOrientation; R, 0, 0) ≃ₗ[R] R × ker(mulLeft R 2)`. -/
noncomputable def mazurZHNegTwoUndeformedEquiv (R : Type u) [CommRing R] :
    ((mazurStrandOrientation.toOrientedDiagram).toZKhovanovComplex R 0 0).ZH (-2) ≃ₗ[R]
      (R × ↥(LinearMap.ker (LinearMap.mulLeft R (2 : R)))) :=
  have hn : mazurStrandOrientation.toOrientedDiagram.negCount = 2 := by decide
  let eBottom :
      ((mazurStrandOrientation.toOrientedDiagram).toZKhovanovComplex R 0 0).ZH
        (-(mazurStrandOrientation.toOrientedDiagram.negCount : ℤ)) ≃ₗ[R]
        (mazurLinkDiagram.toNatCochainComplex R 0 0).HZero :=
    shiftZ_ZH_bottom_equiv_HZero (mazurLinkDiagram.toNatCochainComplex R 0 0)
      mazurStrandOrientation.toOrientedDiagram.negCount
  have hdeg : (-(mazurStrandOrientation.toOrientedDiagram.negCount : ℤ)) = (-2 : ℤ) := by
    rw [hn]; rfl
  (hdeg ▸ eBottom).trans (mazurHZeroUndeformedEquiv R)

/-- **Mod-`2` `2`-Torsion Rank Jump on `mazurLinkDiagram`**:
`ZH (-2)` at `(h, t) = (0, 0)` has `finrank ℚ = 1` vs. `finrank (ZMod 2) = 2` (`1 < 2`). -/
theorem mazur_ZH_negTwo_rat_vs_zmod2_rank_jump :
    Module.finrank ℚ
      (((mazurStrandOrientation.toOrientedDiagram).toZKhovanovComplex ℚ 0 0).ZH (-2)) = 1 ∧
    Module.finrank (ZMod 2)
      (((mazurStrandOrientation.toOrientedDiagram).toZKhovanovComplex (ZMod 2) 0 0).ZH (-2)) = 2 := by
  constructor
  · rw [(mazurZHNegTwoUndeformedEquiv ℚ).finrank_eq, Module.finrank_prod, Module.finrank_self]
    have hsub : Subsingleton ↥(LinearMap.ker (LinearMap.mulLeft ℚ (2 : ℚ))) :=
      Subsingleton.intro (fun ⟨x, hx⟩ ⟨y, hy⟩ => Subtype.ext (by
        have hx0 : (2 : ℚ) * x = 0 := LinearMap.mem_ker.mp hx
        have hy0 : (2 : ℚ) * y = 0 := LinearMap.mem_ker.mp hy
        linarith))
    have h0 : Module.finrank ℚ ↥(LinearMap.ker (LinearMap.mulLeft ℚ (2 : ℚ))) = 0 :=
      Module.finrank_zero_of_subsingleton
    omega
  · rw [(mazurZHNegTwoUndeformedEquiv (ZMod 2)).finrank_eq, Module.finrank_prod,
        Module.finrank_self]
    have htop : LinearMap.ker (LinearMap.mulLeft (ZMod 2) (2 : ZMod 2)) = ⊤ := by
      ext x; simp [show (2 : ZMod 2) = 0 from rfl]
    let heqTop : ↥(LinearMap.ker (LinearMap.mulLeft (ZMod 2) (2 : ZMod 2))) ≃ₗ[ZMod 2] ZMod 2 :=
      { toFun := fun z => z.1
        invFun := fun r => ⟨r, by rw [htop]; trivial⟩
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl
        left_inv := fun _ => Subtype.ext rfl
        right_inv := fun _ => rfl }
    rw [heqTop.finrank_eq, Module.finrank_self]

end TruthMines.SmoothPoincare4D
