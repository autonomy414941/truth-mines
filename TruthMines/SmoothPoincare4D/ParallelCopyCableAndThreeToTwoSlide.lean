/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.BandSumSaddleCobordismChainMap

/-!
# Pillar XXIV-B — Manolescu–Neithalath Cable Indexing, Antiparallel Pair Introduction & `3 → 2` Parallel-Copy Handle Slide

Addresses Early Draft Feedback #16 Risks 1 & 2 and Suggestion 1:

1. **Unconditional `subdivideDart_any_natChainIso` & Manolescu–Neithalath Definition 3.4 Indexing**:
   - Lifts `subdivideDart_natChainIso` to *arbitrary* darts `d₀ : Fin m` (crossing or crossing-free)
     via transposition conjugation `Equiv.swap x y * τ = τ * Equiv.swap (τ.symm x) (τ.symm y)`.
   - Formalizes Manolescu–Neithalath Definition 3.4 strand counts `mnCablePositiveStrands r α`,
     `mnCableNegativeStrands r α`, and `mnCableTotalStrands r α = 2 * r + α.natAbs`, certifying that
     `(r = 0, α : 0 → 1)` is the `0 → 1` single-strand transition (`twoUnlinkBeltSaddleDiagram`),
     whereas Manolescu–Neithalath's first nontrivial `α = 0` cabling level `(r = 1, α = 0)` already
     consists of `2(1) + 0 = 2` oppositely oriented parallel strands (`1` positive + `1` negative).
2. **Explicit Separation of Fixed-`α` Antiparallel Pair Introduction vs. `3 → 2` Fusion**:
   - Constructs the `4`-crossing, `3`-component `(r₁ = 1, α₁ = 0)` antiparallel-cabled Hopf diagram
     `hopfMN10AntiparallelDiagram` (`K₂ ∪ K₁⁻ ∪ K₁⁺`, `BijectiveStrandComponentColoring ... 3`,
     `2·lk = (-2, +2, 0)`, `negCount = 2`) and its `3 → 2` annulus merge `hopfMN10SlidUnlinkDiagram`,
     proving an explicit all-degree `ℤ`-graded Reidemeister-II chain-homotopy equivalence to
     `twoUnlinkDiagram` over *every* `CommRing R` and all `(h, t) ∈ R × R`, plus both the fixed-`α`
     antiparallel-pair introduction chain map (`1 → 3` components) and the `(r = 1 → 0, α = 0)`
     annulus-saddle + disk-cap chain map (`3 → 1` components).
3. **Genuine `+1`-Framed Parallel-Copy `3 → 2` Hopf Handle-Slide Fusion (`hopfThreeFiberParallelDiagram`)**:
   - Constructs the `6`-crossing, `3`-component `+1`-framed parallel-copy Hopf diagram
     `K₀ ∪ K₁ ∪ (-K₀^∥)` (`BijectiveStrandComponentColoring ... 3`, `2·lk(K₀, K₁) = +2`,
     `2·lk(K₀, -K₀^∥) = -2`, `2·lk(K₁, -K₀^∥) = -2`) and its degree-`0` `ℤ`-graded `3 → 2`
     band-sum fusion map `hopfThreeFiberSlideZMap` leaving `K₀` untouched with `2·lk(K₀, K₁') = 0`.
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

noncomputable section

universe u

/-! ## Section 1: Unconditional `subdivideDart` Isomorphism & Manolescu–Neithalath Strand Indexing -/

private theorem swap_mul_perm_conj {α : Type*} [DecidableEq α] (x y : α) (τ : Equiv.Perm α) :
    Equiv.swap x y * τ = τ * Equiv.swap (τ.symm x) (τ.symm y) := by
  apply Equiv.ext; intro z
  simp only [Equiv.Perm.mul_apply]
  by_cases hzx : z = τ.symm x
  · subst hzx; simp
  · by_cases hzy : z = τ.symm y
    · subst hzy; simp
    · have hτx : τ z ≠ x := fun h => hzx (by rw [← h, Equiv.symm_apply_apply])
      have hτy : τ z ≠ y := fun h => hzy (by rw [← h, Equiv.symm_apply_apply])
      rw [Equiv.swap_apply_of_ne_of_ne hzx hzy, Equiv.swap_apply_of_ne_of_ne hτx hτy]

private theorem liftFinPerm_list_prod_crossingFactor {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (v : CubeVertex n) :
    ((List.finRange n).map (crossingFactor D.addIsolatedCircle v)).prod =
      liftFinPerm (((List.finRange n).map (crossingFactor D v)).prod) := by
  have h1 := smoothedPerm_addIsolatedCircle D v
  unfold smoothedPerm at h1
  rw [liftFinPerm_mul] at h1
  exact mul_left_cancel h1

/-- Exact smoothed-permutation law for `D.subdivideDart d₀` on *arbitrary* `d₀ : Fin m`
(requiring **zero** `IsCrossingFreeDart` hypothesis). -/
theorem smoothedPerm_subdivideDart_any {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (v : CubeVertex n) :
    smoothedPerm (D.subdivideDart d₀) v =
      subdividePerm (smoothedPerm D v)
        ((((List.finRange n).map (crossingFactor D v)).prod).symm d₀) := by
  let Q := ((List.finRange n).map (crossingFactor D v)).prod
  have hcf : ((List.finRange n).map (crossingFactor (D.subdivideDart d₀) v)).prod =
      liftFinPerm Q := liftFinPerm_list_prod_crossingFactor D v
  have hsym_d : (liftFinPerm Q).symm d₀.castSucc = (Q.symm d₀).castSucc := by
    apply (liftFinPerm Q).injective
    rw [Equiv.apply_symm_apply, liftFinPerm_castSucc, Equiv.apply_symm_apply]
  have hsym_last : (liftFinPerm Q).symm (Fin.last m) = Fin.last m := by
    apply (liftFinPerm Q).injective
    rw [Equiv.apply_symm_apply]; simp [liftFinPerm]
  calc
    smoothedPerm (D.subdivideDart d₀) v
        = liftFinPerm D.basePerm * (Equiv.swap d₀.castSucc (Fin.last m) * liftFinPerm Q) := by
          unfold smoothedPerm; rw [hcf]
          change liftFinPerm D.basePerm * Equiv.swap d₀.castSucc (Fin.last m) * liftFinPerm Q = _
          rw [mul_assoc]
    _ = liftFinPerm D.basePerm * (liftFinPerm Q *
          Equiv.swap (Q.symm d₀).castSucc (Fin.last m)) := by
          rw [swap_mul_perm_conj, hsym_d, hsym_last]
    _ = liftFinPerm (smoothedPerm D v) * Equiv.swap (Q.symm d₀).castSucc (Fin.last m) := by
          unfold smoothedPerm; rw [liftFinPerm_mul, mul_assoc]
    _ = subdividePerm (smoothedPerm D v) (Q.symm d₀) := rfl

theorem sameBaseCycles_subdivideDart_any {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) (v : CubeVertex n) :
    SameBaseCycles Fin.castSucc (smoothedPerm D v) (smoothedPerm (D.subdivideDart d₀) v) :=
  ((SameBaseCycles.refl (smoothedPerm D v)).subdivide
    ((((List.finRange n).map (crossingFactor D v)).prod).symm d₀)).ofEq
    (smoothedPerm_subdivideDart_any D d₀ v).symm

/-- Unconditional strict `NatChainIso` `(D.subdivideDart d₀).toNatCochainComplex ≅ D.toNatCochainComplex`
for *every* dart `d₀ : Fin m`. -/
def subdivideDart_any_natChainIso {n m : ℕ} (R : Type u) [CommRing R] (h t : R)
    (D : CheckerboardLinkDiagram n m) (d₀ : Fin m) :
    NatChainIso ((D.subdivideDart d₀).toNatCochainComplex R h t)
                (D.toNatCochainComplex R h t) :=
  NatChainIso.symm
    { equiv := fun k =>
        { toFun := fun g v =>
            (sameBaseCycles_subdivideDart_any D d₀ v.1).stateBackEquiv R (g v)
          map_add' := fun _ _ => by funext v; rfl
          map_smul' := fun _ _ => by funext v; rfl
          invFun := fun f v =>
            ((sameBaseCycles_subdivideDart_any D d₀ v.1).stateBackEquiv R).symm (f v)
          left_inv := fun g => by
            funext v; exact ((sameBaseCycles_subdivideDart_any D d₀ v.1).stateBackEquiv R).symm_apply_apply (g v)
          right_inv := fun f => by
            funext v; exact ((sameBaseCycles_subdivideDart_any D d₀ v.1).stateBackEquiv R).apply_symm_apply (f v) }
      comm := fun k => by
        refine LinearMap.ext (fun g => funext (fun w => ?_))
        let g' : DiagramDegObj R D k := g
        let Hw := sameBaseCycles_subdivideDart_any D d₀ w.1
        change (((D.subdivideDart d₀).toNatCochainComplex R h t).d k
            (fun v => (sameBaseCycles_subdivideDart_any D d₀ v.1).stateBackEquiv R (g' v)) w :
            MultiCircleState R (CycleRep (smoothedPerm (D.subdivideDart d₀) w.1))) =
          Hw.stateBackEquiv R (((D.toNatCochainComplex R h t).d k g') w)
        rw [diagramToNatComplex_d_apply, diagramToNatComplex_d_apply, map_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hwi : w.1 i = true
        · simp only [hwi, ↓reduceDIte, map_smul]; congr 1
          have hvw : cubeWeight (Function.update w.1 i false) = k := by
            have h1 := cubeWeight_update_false_add_one w.1 i hwi; omega
          simp only [hvw, ↓reduceDIte]
          let Hv := sameBaseCycles_subdivideDart_any D d₀ (Function.update w.1 i false)
          exact sameBaseCycles_intertwines_permSwap h t Hv Hw
            (D.dartA i) (D.dartB i) (D.dart_ne i) (smoothedPerm_step D w.1 i hwi)
            ((D.dartA i).castSucc) ((D.dartB i).castSucc) ((D.subdivideDart d₀).dart_ne i)
            (smoothedPerm_step (D.subdivideDart d₀) w.1 i hwi)
            (Or.inl ⟨(Hv.baseRep_cycleRepOf (D.dartA i)).symm, (Hv.baseRep_cycleRepOf (D.dartB i)).symm⟩)
            (Or.inl ⟨(Hw.baseRep_cycleRepOf (D.dartA i)).symm, (Hw.baseRep_cycleRepOf (D.dartB i)).symm⟩)
            (g' ⟨Function.update w.1 i false, hvw⟩)
        · simp only [hwi, Bool.false_eq_true, ↓reduceDIte, map_zero]; rfl }

/-- **Manolescu–Neithalath Definition 3.4 Strand-Count Indexing (`arXiv:2009.08520`, p. 8)**:
at cabling level `r : ℕ` and signed winding `α : ℤ`, component `K_i` is replaced by `r + max(α, 0)`
positively oriented and `r + max(-α, 0)` negatively oriented parallel strands (`2r + |α|` total). -/
def mnCablePositiveStrands (r : ℕ) (α : ℤ) : ℕ := r + α.toNat
def mnCableNegativeStrands (r : ℕ) (α : ℤ) : ℕ := r + (-α).toNat
def mnCableTotalStrands (r : ℕ) (α : ℤ) : ℕ :=
  mnCablePositiveStrands r α + mnCableNegativeStrands r α

theorem mnCableTotalStrands_eq (r : ℕ) (α : ℤ) :
    mnCableTotalStrands r α = 2 * r + α.natAbs ∧
    (mnCablePositiveStrands r α : ℤ) - (mnCableNegativeStrands r α : ℤ) = α := by
  dsimp [mnCableTotalStrands, mnCablePositiveStrands, mnCableNegativeStrands]
  omega

/-- Exact strand-count table distinguishing `(r = 0, α : 0 → 1)` (`0 → 1` strand, matching
`twoUnlinkBeltSaddleDiagram`) from Manolescu–Neithalath's first nontrivial `α = 0` level
`(r = 1, α = 0)` (`2` oppositely oriented strands: `1` positive + `1` negative). -/
theorem mnCable_level_table :
    mnCableTotalStrands 0 0 = 0 ∧
    mnCableTotalStrands 0 1 = 1 ∧
    mnCablePositiveStrands 1 0 = 1 ∧
    mnCableNegativeStrands 1 0 = 1 ∧
    mnCableTotalStrands 1 0 = 2 := by
  decide

/-! ## Section 2: Fixed-`α = 0` Antiparallel Pair Introduction vs. `3 → 2` Annulus Saddle Fusion -/

def hopfMN10Base0 : CheckerboardLinkDiagram 0 4 :=
  (twoUnlinkDiagram.subdivideDart 0).subdivideDart 1

def hopfMN10Poke1 : CheckerboardLinkDiagram 2 6 :=
  hopfMN10Base0.r2BigonPoke 0 1 (by decide) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)

theorem hopfMN10Poke1_cf3 : IsCrossingFreeDart hopfMN10Poke1 3 := by
  intro i; fin_cases i <;> decide

theorem hopfMN10Poke1_cf2 : IsCrossingFreeDart hopfMN10Poke1 2 := by
  intro i; fin_cases i <;> decide

def hopfMN10Poke2 : CheckerboardLinkDiagram 4 8 :=
  hopfMN10Poke1.r2BigonPoke 3 2 (by decide) hopfMN10Poke1_cf3 hopfMN10Poke1_cf2

def hopfMN10SlidR2Diagram : CheckerboardLinkDiagram 4 10 :=
  (hopfMN10Poke2.subdivideDart 2).subdivideDart 5

private def hopfMN10SlidBasePerm : Equiv.Perm (Fin 10) where
  toFun := ![3, 5, 8, 0, 2, 9, 1, 6, 7, 4]
  invFun := ![3, 6, 4, 0, 9, 1, 7, 8, 2, 5]
  left_inv := by decide
  right_inv := by decide

/-- `2`-component slid unlink diagram obtained after fusing the `(r = 1, α = 0)` antiparallel pair
on the Hopf link (`K₂ ∪ (K₁⁻ #_b K₁⁺)`), presented with flat permutation lookup for `O(1)` decision
and proved equal to `hopfMN10SlidR2Diagram` (`twoUnlinkDiagram` + two `r2BigonPoke`s). -/
def hopfMN10SlidUnlinkDiagram : CheckerboardLinkDiagram 4 10 where
  basePerm := hopfMN10SlidBasePerm
  dartA := ![0, 1, 3, 2]
  dartB := ![5, 4, 7, 6]
  dart_ne := by decide
  disjoint_crossings {i j} hij := by revert hij; fin_cases i <;> fin_cases j <;> decide

private theorem diagram_ext_eq {n m : ℕ} {D₁ D₂ : CheckerboardLinkDiagram n m}
    (hb : D₁.basePerm = D₂.basePerm) (hA : D₁.dartA = D₂.dartA) (hB : D₁.dartB = D₂.dartB) :
    D₁ = D₂ := by
  cases D₁; cases D₂; simp only [CheckerboardLinkDiagram.mk.injEq]; exact ⟨hb, hA, hB⟩

private theorem orientedDiagram_ext_eq {n m : ℕ} {E₁ E₂ : OrientedCheckerboardLinkDiagram n m}
    (hd : E₁.diagram = E₂.diagram) (hp : E₁.isPositive = E₂.isPositive) : E₁ = E₂ := by
  cases E₁; cases E₂; dsimp only at hd hp; subst hd; subst hp; rfl

private theorem liftFinPerm_eval {m : ℕ} (π : Equiv.Perm (Fin m)) (x : Fin (m + 1)) :
    liftFinPerm π x = if h : (x : ℕ) < m then (π ⟨x, h⟩).castSucc else Fin.last m := by
  refine Fin.lastCases ?_ (fun i => ?_) x
  · simp [liftFinPerm]
  · simp [liftFinPerm, i.isLt]

theorem hopfMN10SlidUnlink_eq_r2 :
    hopfMN10SlidUnlinkDiagram = hopfMN10SlidR2Diagram :=
  diagram_ext_eq
    (by
      have h0 : ∀ x : Fin 4, hopfMN10Base0.basePerm x = (![2, 3, 0, 1] : Fin 4 → Fin 4) x := by
        intro x; fin_cases x <;> decide
      have h1 : ∀ x : Fin 6, hopfMN10Poke1.basePerm x = (![3, 5, 0, 1, 2, 4] : Fin 6 → Fin 6) x := by
        intro x; fin_cases x <;>
          simp [hopfMN10Poke1, CheckerboardLinkDiagram.r2BigonPoke,
            subdividePerm, liftFinPerm_eval, h0, Equiv.swap_apply_def, Fin.last]
      have h2 : ∀ x : Fin 8, hopfMN10Poke2.basePerm x = (![3, 5, 7, 0, 2, 4, 1, 6] : Fin 8 → Fin 8) x := by
        intro x; fin_cases x <;>
          simp [hopfMN10Poke2, CheckerboardLinkDiagram.r2BigonPoke,
            subdividePerm, liftFinPerm_eval, h1, Equiv.swap_apply_def, Fin.last]
      apply Equiv.ext; intro x; fin_cases x <;>
        simp [hopfMN10SlidUnlinkDiagram, hopfMN10SlidBasePerm, hopfMN10SlidR2Diagram,
          CheckerboardLinkDiagram.subdivideDart, subdividePerm, liftFinPerm_eval, h2,
          Equiv.swap_apply_def, Fin.last])
    (by funext i; fin_cases i <;> rfl)
    (by funext i; fin_cases i <;> rfl)

theorem hopfMN10Slid_cf8 : IsCrossingFreeDart hopfMN10SlidUnlinkDiagram 8 := by
  intro i; fin_cases i <;> decide

theorem hopfMN10Slid_cf9 : IsCrossingFreeDart hopfMN10SlidUnlinkDiagram 9 := by
  intro i; fin_cases i <;> decide

/-- **`4`-Crossing, `3`-Component Manolescu–Neithalath `(r₁ = 1, α₁ = 0)` Antiparallel-Cabled Hopf
Diagram (`K₂ ∪ K₁⁻ ∪ K₁⁺`)**:
component `K₁` of the Hopf link is replaced by `2(1) + 0 = 2` oppositely oriented parallel strands
`K₁⁻` (`2·lk = -2`) and `K₁⁺` (`2·lk = +2`, `2·lk(K₁⁻, K₁⁺) = 0`). -/
def hopfMN10AntiparallelDiagram : CheckerboardLinkDiagram 4 10 :=
  hopfMN10SlidUnlinkDiagram.saddleSwap 8 9

theorem hopfMN10Antiparallel_saddleSwap_eq :
    hopfMN10AntiparallelDiagram.saddleSwap 8 9 = hopfMN10SlidUnlinkDiagram := by
  unfold hopfMN10AntiparallelDiagram CheckerboardLinkDiagram.saddleSwap
  simp [mul_assoc]

theorem hopfMN10Cabled_cf8 : IsCrossingFreeDart hopfMN10AntiparallelDiagram 8 := hopfMN10Slid_cf8
theorem hopfMN10Cabled_cf9 : IsCrossingFreeDart hopfMN10AntiparallelDiagram 9 := hopfMN10Slid_cf9

def hopfMN10SlidBijectiveTwo : BijectiveStrandComponentColoring hopfMN10SlidUnlinkDiagram 2 where
  comp := ![0, 1, 0, 1, 1, 0, 0, 1, 1, 1]
  comp_step := by decide
  comp_surj c := by fin_cases c; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
  same_strand_of_comp_eq := by decide

def hopfMN10CabledBijectiveThree : BijectiveStrandComponentColoring hopfMN10AntiparallelDiagram 3 where
  comp := ![0, 1, 0, 2, 1, 0, 0, 2, 1, 2]
  comp_step := by decide
  comp_surj c := by fin_cases c; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨3, rfl⟩
  same_strand_of_comp_eq := by decide

def hopfMN10SlidOrientation : StrandOrientation hopfMN10SlidUnlinkDiagram :=
  mkStrandOrientationOfDart hopfMN10SlidUnlinkDiagram
    ![true, true, true, true, false, false, false, false, false, false] (by decide)

def hopfMN10CabledOrientation : StrandOrientation hopfMN10AntiparallelDiagram :=
  hopfMN10SlidOrientation.liftSaddleSwap 8 9 hopfMN10Slid_cf8 hopfMN10Slid_cf9 rfl

theorem hopfMN10Cabled_linking_and_writhe :
    twiceDerivedLinking hopfMN10CabledOrientation
      hopfMN10CabledBijectiveThree.toStrandComponentColoring 0 1 = -2 ∧
    twiceDerivedLinking hopfMN10CabledOrientation
      hopfMN10CabledBijectiveThree.toStrandComponentColoring 0 2 = 2 ∧
    twiceDerivedLinking hopfMN10CabledOrientation
      hopfMN10CabledBijectiveThree.toStrandComponentColoring 1 2 = 0 ∧
    twiceDerivedLinking hopfMN10SlidOrientation
      hopfMN10SlidBijectiveTwo.toStrandComponentColoring 0 1 = 0 ∧
    hopfMN10CabledOrientation.toOrientedDiagram.negCount = 2 ∧
    hopfMN10SlidOrientation.toOrientedDiagram.negCount = 2 ∧
    hopfMN10CabledOrientation.toOrientedDiagram.writhe = 0 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

private theorem hopfMN10Slid_negCount_eq_two :
    hopfMN10SlidOrientation.toOrientedDiagram.negCount = 2 := by decide

/-- **All-Degree `0`-Shift `ℤ`-Graded Reidemeister-II Chain-Homotopy Equivalence** from the
`2`-component slid diagram `hopfMN10SlidUnlinkDiagram` to `twoUnlinkDiagram` (`n₋ = 0`) over
*every* commutative ring `R` and arbitrary `(h, t) ∈ R × R`. -/
def hopfMN10Slid_zChainHomotopyEquiv_twoUnlink (R : Type u) [CommRing R] (h t : R) :
    ZChainHomotopyEquiv
      (hopfMN10SlidOrientation.toOrientedDiagram.toZKhovanovComplex R h t)
      ((twoUnlinkDiagram.toNatCochainComplex R h t).shiftZ 0) :=
  let eSub : NatChainHomotopyEquiv
      (hopfMN10SlidUnlinkDiagram.toNatCochainComplex R h t)
      (hopfMN10Poke2.toNatCochainComplex R h t) :=
    ((diagramCongrIso R h t hopfMN10SlidUnlink_eq_r2).trans
      ((subdivideDart_any_natChainIso R h t (hopfMN10Poke2.subdivideDart 2) 5).trans
        (subdivideDart_any_natChainIso R h t hopfMN10Poke2 2))).toNatChainHomotopyEquiv
  let eR2_2 : ZChainHomotopyEquiv
      ((hopfMN10Poke2.toNatCochainComplex R h t).shiftZ 2)
      ((hopfMN10Poke1.toNatCochainComplex R h t).shiftZ 1) :=
    ((diagram_reidemeister2_bigon_shifted_natChainHomotopyEquiv R h t
        hopfMN10Poke1 3 2 (by decide) hopfMN10Poke1_cf3 hopfMN10Poke1_cf2).toZShift 2).trans
      (shiftSucc_shiftZ_succ_equiv (hopfMN10Poke1.toNatCochainComplex R h t) 1)
  let eR2_1 : ZChainHomotopyEquiv
      ((hopfMN10Poke1.toNatCochainComplex R h t).shiftZ 1)
      ((hopfMN10Base0.toNatCochainComplex R h t).shiftZ 0) :=
    ((diagram_reidemeister2_bigon_shifted_natChainHomotopyEquiv R h t
        hopfMN10Base0 0 1 (by decide) (fun i => Fin.elim0 i) (fun i => Fin.elim0 i)).toZShift 1).trans
      (shiftSucc_shiftZ_succ_equiv (hopfMN10Base0.toNatCochainComplex R h t) 0)
  let eBase : NatChainHomotopyEquiv
      (hopfMN10Base0.toNatCochainComplex R h t)
      (twoUnlinkDiagram.toNatCochainComplex R h t) :=
    ((subdivideDart_any_natChainIso R h t (twoUnlinkDiagram.subdivideDart 0) 1).trans
      (subdivideDart_any_natChainIso R h t twoUnlinkDiagram 0)).toNatChainHomotopyEquiv
  ((((shiftZNatCongrEquiv (hopfMN10SlidUnlinkDiagram.toNatCochainComplex R h t)
        hopfMN10Slid_negCount_eq_two).trans (eSub.toZShift 2)).trans eR2_2).trans eR2_1).trans
    (eBase.toZShift 0)

private theorem oneUnknot_addIsolatedCircle_eq_twoUnlink :
    oneUnknotDiagram.addIsolatedCircle = twoUnlinkDiagram :=
  diagram_ext_eq
    (by apply Equiv.ext; intro x; fin_cases x <;> decide)
    (funext fun i => Fin.elim0 i)
    (funext fun i => Fin.elim0 i)

/-- **Operation A1 (`3 → 2` Annulus Saddle Fusion Map, Feedback #16 Suggestion 1)**:
degree-`0` `ℤ`-graded band-sum fusion map from the `3`-component `(r = 1, α = 0)` cabled Hopf
diagram `K₂ ∪ K₁⁻ ∪ K₁⁺` to the `2`-component slid diagram `K₂ ∪ (K₁⁻ #_b K₁⁺)`. -/
def hopfMN10ThreeToTwoFusionZMap (R : Type u) [CommRing R] (h t : R) :
    ZChainMap
      (hopfMN10CabledOrientation.toOrientedDiagram.toZKhovanovComplex R h t)
      (hopfMN10SlidOrientation.toOrientedDiagram.toZKhovanovComplex R h t) :=
  let hor : hopfMN10CabledOrientation.orient (8, true) =
      hopfMN10CabledOrientation.orient (9, true) := rfl
  let Φ0 := bandSumSaddleZChainMap R h t hopfMN10CabledOrientation 8 9 (by decide)
    hopfMN10Cabled_cf8 hopfMN10Cabled_cf9 hor
  have hD : (hopfMN10CabledOrientation.liftSaddleSwap 8 9
      hopfMN10Cabled_cf8 hopfMN10Cabled_cf9 hor).toOrientedDiagram =
      hopfMN10SlidOrientation.toOrientedDiagram := by
    have hd : (hopfMN10CabledOrientation.liftSaddleSwap 8 9
        hopfMN10Cabled_cf8 hopfMN10Cabled_cf9 hor).toOrientedDiagram.diagram =
        hopfMN10SlidOrientation.toOrientedDiagram.diagram := hopfMN10Antiparallel_saddleSwap_eq
    have hp : (hopfMN10CabledOrientation.liftSaddleSwap 8 9
        hopfMN10Cabled_cf8 hopfMN10Cabled_cf9 hor).toOrientedDiagram.isPositive =
        hopfMN10SlidOrientation.toOrientedDiagram.isPositive := by
      funext i; fin_cases i <;> decide
    exact orientedDiagram_ext_eq hd hp
  hD ▸ Φ0

/-- **Operation A2 (Undotted `ψ[0]` Fixed-`α = 0` Antiparallel Pair Introduction Map, `1 → 3`
Components)**: adjoins an **undotted** isolated unknot via Frobenius unit (`1 → 2` components),
transports across the two Reidemeister-II bigon pokes, and splits into the antiparallel pair
`K₁⁻ ∪ K₁⁺` (`2 → 3` components), implementing the `d = 0` (`ψ[0]`) map of Manolescu–Neithalath
[`arXiv:2009.08520`, Def. 3.4, p. 8](https://arxiv.org/pdf/2009.08520#page=8); see
`hopfPsiOneDottedIntroZMap` in `ManolescuNeithalathPsiMapsAndLeeCollapse.lean` for the `1`-dotted
`ψ[1]` map required in `N = 2` 2-handle attachment. -/
def hopfFixedAlphaAntiparallelIntroZMap (R : Type u) [CommRing R] (h t : R) :
    ZChainMap
      ((oneUnknotDiagram.toNatCochainComplex R h t).shiftZ 0)
      (hopfMN10CabledOrientation.toOrientedDiagram.toZKhovanovComplex R h t) :=
  let uMap : NatChainMap (oneUnknotDiagram.toNatCochainComplex R h t)
      (twoUnlinkDiagram.toNatCochainComplex R h t) :=
    (diagramCongrIso R h t oneUnknot_addIsolatedCircle_eq_twoUnlink).toNatChainMap.comp
      (adjoinIsolatedCircleUnitMap R h t oneUnknotDiagram)
  let eInv := hopfMN10Slid_zChainHomotopyEquiv_twoUnlink R h t
  let splitMap := bandSumSaddleZChainMap R h t hopfMN10SlidOrientation 8 9 (by decide)
    hopfMN10Slid_cf8 hopfMN10Slid_cf9 rfl
  ZChainMap.comp splitMap (ZChainMap.comp ⟨eInv.g, eInv.g_comm⟩ (uMap.toZShift 0))

/-- **Operation A3 (Undotted `(r = 1 → 0, α = 0)` Annulus Merge + Counit Cap Map, `3 → 1`
Components)**: fuses `K₁⁻` and `K₁⁺` (`3 → 2`), contracts the two Reidemeister-II bigons to
`twoUnlinkDiagram`, and caps off the unlinked circle (`2 → 1`) via the **undotted** Frobenius
counit `capIsolatedCircleCounitMap`; see `hopfDottedAnnulusCapZMap` in
`ManolescuNeithalathPsiMapsAndLeeCollapse.lean` for the `1`-dotted cap (`capIsolatedCircleDottedMap`). -/
def hopfMN10ToR0CapZMap (R : Type u) [CommRing R] (h t : R) :
    ZChainMap
      (hopfMN10CabledOrientation.toOrientedDiagram.toZKhovanovComplex R h t)
      ((oneUnknotDiagram.toNatCochainComplex R h t).shiftZ 0) :=
  let capMap : NatChainMap (twoUnlinkDiagram.toNatCochainComplex R h t)
      (oneUnknotDiagram.toNatCochainComplex R h t) :=
    (capIsolatedCircleCounitMap R h t oneUnknotDiagram).comp
      (diagramCongrIso R h t oneUnknot_addIsolatedCircle_eq_twoUnlink.symm).toNatChainMap
  let eFwd := hopfMN10Slid_zChainHomotopyEquiv_twoUnlink R h t
  ZChainMap.comp (capMap.toZShift 0)
    (ZChainMap.comp ⟨eFwd.f, eFwd.f_comm⟩ (hopfMN10ThreeToTwoFusionZMap R h t))

/-! ## Section 3: Genuine `+1`-Framed Parallel-Copy `3 → 2` Hopf Handle-Slide Fusion (`n = 6`) -/

private def hopfThreeFiberBasePerm : Equiv.Perm (Fin 14) where
  toFun := ![12, 2, 0, 4, 9, 8, 13, 3, 11, 10, 6, 5, 1, 7]
  invFun := ![2, 12, 1, 7, 3, 11, 10, 13, 5, 4, 9, 8, 0, 6]
  left_inv := by decide
  right_inv := by decide

/-- **`6`-Crossing, `3`-Component `+1`-Framed Parallel-Copy Hopf Diagram `K₀ ∪ K₁ ∪ (-K₀^∥)`**:
three Hopf fibers (`K₀` untouched `+1`-framed handle, `K₁` handle being slid, `-K₀^∥` reversed
`+1`-framed parallel push-off of `K₀`), with crossing-free band-sum darts `12` (on `K₁`) and
`13` (on `-K₀^∥`). -/
def hopfThreeFiberParallelDiagram : CheckerboardLinkDiagram 6 14 where
  basePerm := hopfThreeFiberBasePerm
  dartA := ![0, 1, 2, 5, 8, 11]
  dartB := ![3, 6, 9, 7, 10, 4]
  dart_ne := by decide
  disjoint_crossings {i j} hij := by revert hij; fin_cases i <;> fin_cases j <;> decide

theorem hopfThreeFiber_cf12 : IsCrossingFreeDart hopfThreeFiberParallelDiagram 12 := by
  intro i; fin_cases i <;> decide

theorem hopfThreeFiber_cf13 : IsCrossingFreeDart hopfThreeFiberParallelDiagram 13 := by
  intro i; fin_cases i <;> decide

/-- `2`-component slid diagram `K₀ ∪ (K₁ #_b (-K₀^∥))` obtained by a single crossing-free
orientable `3 → 2` band-sum saddle leaving `K₀` untouched. -/
def hopfThreeFiberSlidDiagram : CheckerboardLinkDiagram 6 14 :=
  hopfThreeFiberParallelDiagram.saddleSwap 12 13

def hopfThreeFiberBijectiveThree :
    BijectiveStrandComponentColoring hopfThreeFiberParallelDiagram 3 where
  comp := ![0, 1, 2, 0, 1, 2, 1, 2, 0, 2, 0, 1, 1, 2]
  comp_step := by decide
  comp_surj c := by fin_cases c; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩; exact ⟨2, rfl⟩
  same_strand_of_comp_eq := by decide

def hopfThreeFiberSlidBijectiveTwo :
    BijectiveStrandComponentColoring hopfThreeFiberSlidDiagram 2 where
  comp := ![0, 1, 1, 0, 1, 1, 1, 1, 0, 1, 0, 1, 1, 1]
  comp_step := by decide
  comp_surj c := by fin_cases c; exact ⟨0, rfl⟩; exact ⟨1, rfl⟩
  same_strand_of_comp_eq := by decide

def hopfThreeFiberOrientation : StrandOrientation hopfThreeFiberParallelDiagram :=
  mkStrandOrientationOfDart hopfThreeFiberParallelDiagram
    ![true, true, false, false, false, false, false, true, true, true, false, true, true, true]
    (by decide)

def hopfThreeFiberSlidOrientation : StrandOrientation hopfThreeFiberSlidDiagram :=
  hopfThreeFiberOrientation.liftSaddleSwap 12 13 hopfThreeFiber_cf12 hopfThreeFiber_cf13 rfl

/-- **Operation B (`+1`-Framed Parallel-Copy `3 → 2` Handle-Slide Fusion Cochain Map)**:
degree-`0` `ℤ`-graded band-sum cobordism chain map from the `3`-component parallel-copy Hopf
diagram `K₀ ∪ K₁ ∪ (-K₀^∥)` to the `2`-component slid diagram `K₀ ∪ (K₁ #_b (-K₀^∥))`. -/
def hopfThreeFiberSlideZMap (R : Type u) [CommRing R] (h t : R) :
    ZChainMap
      (hopfThreeFiberOrientation.toOrientedDiagram.toZKhovanovComplex R h t)
      (hopfThreeFiberSlidOrientation.toOrientedDiagram.toZKhovanovComplex R h t) :=
  bandSumSaddleZChainMap R h t hopfThreeFiberOrientation 12 13 (by decide)
    hopfThreeFiber_cf12 hopfThreeFiber_cf13 rfl

/-- Exact linking cancellation and spectator preservation across the `3 → 2` parallel-copy slide:
`K₀` keeps the exact same darts `{0, 3, 8, 10}`, while `2·lk(K₀, K₁) = +2` and
`2·lk(K₀, -K₀^∥) = -2` cancel to `2·lk(K₀, K₁ #_b (-K₀^∥)) = 0`. -/
theorem hopfThreeFiberSlide_linking_cancellation :
    (∀ d : Fin 14,
      (hopfThreeFiberBijectiveThree.comp d = 0 ↔ hopfThreeFiberSlidBijectiveTwo.comp d = 0)) ∧
    twiceDerivedLinking hopfThreeFiberOrientation
      hopfThreeFiberBijectiveThree.toStrandComponentColoring 0 1 = 2 ∧
    twiceDerivedLinking hopfThreeFiberOrientation
      hopfThreeFiberBijectiveThree.toStrandComponentColoring 0 2 = -2 ∧
    twiceDerivedLinking hopfThreeFiberOrientation
      hopfThreeFiberBijectiveThree.toStrandComponentColoring 1 2 = -2 ∧
    twiceDerivedLinking hopfThreeFiberSlidOrientation
      hopfThreeFiberSlidBijectiveTwo.toStrandComponentColoring 0 1 = 0 ∧
    hopfThreeFiberOrientation.toOrientedDiagram.negCount = 4 ∧
    hopfThreeFiberSlidOrientation.toOrientedDiagram.negCount = 4 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end

end TruthMines.SmoothPoincare4D
