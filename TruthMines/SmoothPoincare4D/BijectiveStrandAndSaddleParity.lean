/-
Copyright (c) 2026 Truth Mines contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Truth Mines autonomous research fleet
-/
import TruthMines.SmoothPoincare4D.GeometricStrandReidemeisterLift

/-!
# Pillar XXIV-A1 — Bijective Strand Component Colorings & Orientable Saddle Component-Count Parity

Addresses Early Draft Feedback #16 Risks 1 & 4:

1. **`SameStrandComponent` & `BijectiveStrandComponentColoring`**:
   eliminates vacuous single-color component collapse (`StrandComponentColoring` with `k = 1` on
   multi-component links) by requiring exact equality between same-color classes and actual
   `strandStep` orbits (`comp_eq_iff`), proving component-count uniqueness
   `BijectiveStrandComponentColoring.components_unique` (`k₁ = k₂`) and
   `hopfLink_not_one_bijective_component`.
2. **`StrandOrientation.liftSaddleSwap` & Single-Saddle Component-Count Parity (`k' = k ± 1`)**:
   proves that every crossing-free coherently oriented band-sum saddle `D.saddleSwap a b`
   (`O.orient (a, true) = O.orient (b, true)`) preserves *every* crossing sign `derivedIsPositive`,
   `posCount`, `negCount`, and `writhe`, and changes the number of geometric strand components by
   `±1` (`k = k' + 1 ∨ k' = k + 1`), so **no single orientable crossing-free saddle can take a
   `2`-component diagram to a `2`-component diagram** (`no_single_orientable_saddle_two_to_two`).
-/

set_option linter.style.longLine false
set_option autoImplicit false

namespace TruthMines.SmoothPoincare4D

noncomputable section

/-! ## Section 1: Decidable Strand Orbits & Bijective Strand Component Colorings -/

/-- Decidable undirected strand-component relation on darts `d₁, d₂ : Fin m` of `D`:
`d₂` is visited along the `strandStep D` half-edge walk starting from `(d₁, true)` within `2m` steps. -/
def SameStrandComponent {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₁ d₂ : Fin m) : Prop :=
  ∃ t : Fin (2 * m + 1), (iterApply (strandStep D) (t : ℕ) (d₁, true)).1 = d₂

instance {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d₁ d₂ : Fin m) :
    Decidable (SameStrandComponent D d₁ d₂) := by
  unfold SameStrandComponent
  infer_instance

theorem SameStrandComponent.refl {n m : ℕ} (D : CheckerboardLinkDiagram n m) (d : Fin m) :
    SameStrandComponent D d d :=
  ⟨0, rfl⟩

theorem StrandComponentColoring.comp_pow_strandStep {n m k : ℕ}
    {D : CheckerboardLinkDiagram n m} (C : StrandComponentColoring D k) :
    ∀ (t : ℕ) (p : Fin m × Bool), C.comp (((strandStep D) ^ t) p).1 = C.comp p.1
  | 0, _ => rfl
  | t + 1, p => by
      have hpow : ((strandStep D) ^ (t + 1)) p = strandStep D (((strandStep D) ^ t) p) := by
        rw [add_comm, pow_add, pow_one]; rfl
      rw [hpow, C.comp_step, C.comp_pow_strandStep t p]

theorem StrandComponentColoring.comp_eq_of_sameStrandComponent {n m k : ℕ}
    {D : CheckerboardLinkDiagram n m} (C : StrandComponentColoring D k)
    {d₁ d₂ : Fin m} (h : SameStrandComponent D d₁ d₂) :
    C.comp d₁ = C.comp d₂ := by
  rcases h with ⟨t, rfl⟩
  rw [iterApply_eq_perm_pow]
  exact (C.comp_pow_strandStep (t : ℕ) (d₁, true)).symm

/-- **Bijective Strand Component Coloring (Feedback #16 Risk 4)**:
bijectively identifies `Fin k` with the actual geometric link strand components of `D`, ruling out
degenerate `1`-colorings that collapse distinct link components to the same color. -/
structure BijectiveStrandComponentColoring {n m : ℕ}
    (D : CheckerboardLinkDiagram n m) (k : ℕ) extends StrandComponentColoring D k where
  same_strand_of_comp_eq : ∀ d₁ d₂ : Fin m, comp d₁ = comp d₂ → SameStrandComponent D d₁ d₂

theorem BijectiveStrandComponentColoring.comp_eq_iff {n m k : ℕ}
    {D : CheckerboardLinkDiagram n m} (C : BijectiveStrandComponentColoring D k)
    (d₁ d₂ : Fin m) :
    C.comp d₁ = C.comp d₂ ↔ SameStrandComponent D d₁ d₂ :=
  ⟨C.same_strand_of_comp_eq d₁ d₂, C.toStrandComponentColoring.comp_eq_of_sameStrandComponent⟩

/-- Canonical bijection `Fin k₁ ≃ Fin k₂` between any two bijective strand component colorings of `D`. -/
def BijectiveStrandComponentColoring.componentsEquiv {n m k₁ k₂ : ℕ}
    {D : CheckerboardLinkDiagram n m}
    (C₁ : BijectiveStrandComponentColoring D k₁)
    (C₂ : BijectiveStrandComponentColoring D k₂) : Fin k₁ ≃ Fin k₂ where
  toFun c := C₂.comp (Function.surjInv C₁.comp_surj c)
  invFun c' := C₁.comp (Function.surjInv C₂.comp_surj c')
  left_inv c := by
    let d₁ := Function.surjInv C₁.comp_surj c
    let d₂ := Function.surjInv C₂.comp_surj (C₂.comp d₁)
    have h2 : C₂.comp d₂ = C₂.comp d₁ := Function.surjInv_eq C₂.comp_surj (C₂.comp d₁)
    exact (C₁.toStrandComponentColoring.comp_eq_of_sameStrandComponent
      (C₂.same_strand_of_comp_eq d₂ d₁ h2)).trans (Function.surjInv_eq C₁.comp_surj c)
  right_inv c' := by
    let d₂ := Function.surjInv C₂.comp_surj c'
    let d₁ := Function.surjInv C₁.comp_surj (C₁.comp d₂)
    have h1 : C₁.comp d₁ = C₁.comp d₂ := Function.surjInv_eq C₁.comp_surj (C₁.comp d₂)
    exact (C₂.toStrandComponentColoring.comp_eq_of_sameStrandComponent
      (C₁.same_strand_of_comp_eq d₁ d₂ h1)).trans (Function.surjInv_eq C₂.comp_surj c')

/-- **Component-Count Uniqueness**: the number `k` of geometric strand components of `D` is uniquely
determined by `D`. -/
theorem BijectiveStrandComponentColoring.components_unique {n m k₁ k₂ : ℕ}
    {D : CheckerboardLinkDiagram n m}
    (C₁ : BijectiveStrandComponentColoring D k₁)
    (C₂ : BijectiveStrandComponentColoring D k₂) : k₁ = k₂ := by
  simpa using Fintype.card_congr (C₁.componentsEquiv C₂)

/-- Concrete `2`-component bijective strand coloring of `hopfLinkDiagram`. -/
def hopfBijectiveTwoComponents : BijectiveStrandComponentColoring hopfLinkDiagram 2 where
  toStrandComponentColoring := hopfTwoComponents
  same_strand_of_comp_eq := by decide

/-- `hopfLinkDiagram` admits **zero** `1`-component `BijectiveStrandComponentColoring`s
(explicitly ruling out the vacuous `components = 1` coloring noted in Feedback #16 Risk 4). -/
theorem hopfLink_not_one_bijective_component :
    IsEmpty (BijectiveStrandComponentColoring hopfLinkDiagram 1) :=
  ⟨fun C₁ => by
    have h12 := C₁.components_unique hopfBijectiveTwoComponents
    omega⟩

/-! ## Section 2: Oriented Band-Sum Saddle Orientation Lift & Single-Saddle Component-Count Parity -/

/-- Reversing the global orientation of every strand of `D`. -/
def StrandOrientation.reverse {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) : StrandOrientation D where
  orient p := !O.orient p
  orient_step p := by rw [O.orient_step]
  orient_flip p := by rw [O.orient_flip, Bool.not_not]

/-- Coherently oriented crossing-free band-sum saddle (`O.orient (a, true) = O.orient (b, true)`)
lifts `O` directly to `D.saddleSwap a b` with the identical half-edge orientation function. -/
def StrandOrientation.liftSaddleSwap {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (a b : Fin m)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b)
    (horient : O.orient (a, true) = O.orient (b, true)) :
    StrandOrientation (D.saddleSwap a b) :=
  StrandOrientation.mkOfRules (D.saddleSwap a b) O.orient
    (fun d dir => O.orient_not d dir)
    (fun d hd => by
      change O.orient ((D.basePerm * Equiv.swap a b) d, true) = O.orient (d, true)
      by_cases hda : d = a
      · subst hda; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, O.orient_free b hb, horient]
      · by_cases hdb : d = b
        · subst hdb; rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right, O.orient_free a ha, horient]
        · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hda hdb]
          exact O.orient_free d hd)
    (fun i => O.orient_crossA i)
    (fun i => by
      change O.orient ((D.basePerm * Equiv.swap a b) (D.dartB i), true) =
        O.orient ((D.basePerm * Equiv.swap a b) (D.dartA i), false)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ha i).2 (hb i).2,
        Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ha i).1 (hb i).1]
      exact O.orient_crossP i)

@[simp]
theorem StrandOrientation.derivedIsPositive_liftSaddleSwap {n m : ℕ}
    {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D) (a b : Fin m)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b)
    (horient : O.orient (a, true) = O.orient (b, true)) :
    (O.liftSaddleSwap a b ha hb horient).derivedIsPositive = O.derivedIsPositive := by
  funext i
  change (O.orient (D.dartA i, false) !=
      O.orient ((D.basePerm * Equiv.swap a b) (D.dartA i), true)) =
    (O.orient (D.dartA i, false) != O.orient (D.basePerm (D.dartA i), true))
  rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (ha i).1 (hb i).1]

@[simp]
theorem StrandOrientation.negCount_liftSaddleSwap {n m : ℕ}
    {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D) (a b : Fin m)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b)
    (horient : O.orient (a, true) = O.orient (b, true)) :
    (O.liftSaddleSwap a b ha hb horient).toOrientedDiagram.negCount =
      O.toOrientedDiagram.negCount := by
  unfold StrandOrientation.toOrientedDiagram
  rw [O.derivedIsPositive_liftSaddleSwap]; rfl

@[simp]
theorem StrandOrientation.writhe_liftSaddleSwap {n m : ℕ}
    {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D) (a b : Fin m)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b)
    (horient : O.orient (a, true) = O.orient (b, true)) :
    (O.liftSaddleSwap a b ha hb horient).toOrientedDiagram.writhe =
      O.toOrientedDiagram.writhe := by
  unfold StrandOrientation.toOrientedDiagram
  rw [O.derivedIsPositive_liftSaddleSwap]; rfl

private theorem StrandOrientation.orient_self_flag {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (d : Fin m) :
    O.orient (d, O.orient (d, true)) = true := by
  have hnot := O.orient_not d true
  cases hb : O.orient (d, true)
  · simpa [hb] using hnot
  · exact hb

private theorem StrandOrientation.flag_eq_of_orient_true {n m : ℕ}
    {D : CheckerboardLinkDiagram n m} (O : StrandOrientation D) {p : Fin m × Bool}
    (hp : O.orient p = true) : p.2 = O.orient (p.1, true) := by
  rcases p with ⟨d, dir⟩
  have hnot := O.orient_not d true
  cases dir
  · cases hb : O.orient (d, true)
    · rfl
    · simp [hb] at hnot; rw [hnot] at hp; cases hp
  · exact hp.symm

/-- Directed dart-to-dart strand permutation `Fin m ≃ Fin m` induced by `O : StrandOrientation D`
via the unique positively oriented half-edge `(d, O.orient (d, true))` on each dart `d`. -/
def StrandOrientation.orientedDartStep {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) : Equiv.Perm (Fin m) where
  toFun d := (strandStep D (d, O.orient (d, true))).1
  invFun d := ((strandStep D).symm (d, O.orient (d, true))).1
  left_inv d := by
    let p := strandStep D (d, O.orient (d, true))
    have hp : O.orient p = true := (O.orient_step _).trans (O.orient_self_flag d)
    have hpeq : (p.1, O.orient (p.1, true)) = p := Prod.ext rfl (O.flag_eq_of_orient_true hp).symm
    dsimp only; rw [hpeq]; exact congrArg Prod.fst ((strandStep D).symm_apply_apply _)
  right_inv d := by
    let q := (strandStep D).symm (d, O.orient (d, true))
    have hq : O.orient q = true := by
      have hs := O.orient_step q
      rw [(strandStep D).apply_symm_apply] at hs
      exact hs.symm.trans (O.orient_self_flag d)
    have hqeq : (q.1, O.orient (q.1, true)) = q := Prod.ext rfl (O.flag_eq_of_orient_true hq).symm
    dsimp only; rw [hqeq]; exact congrArg Prod.fst ((strandStep D).apply_symm_apply _)

private theorem strandStep_pow_posHalfEdge {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) :
    ∀ (t : ℕ) (d : Fin m),
      ((strandStep D) ^ t) (d, O.orient (d, true)) =
        (((O.orientedDartStep) ^ t) d, O.orient (((O.orientedDartStep) ^ t) d, true))
  | 0, _ => rfl
  | t + 1, d => by
      have h1 : ((strandStep D) ^ (t + 1)) (d, O.orient (d, true)) =
          strandStep D (((strandStep D) ^ t) (d, O.orient (d, true))) := by
        rw [add_comm, pow_add, pow_one]; rfl
      have h2 : ((O.orientedDartStep) ^ (t + 1)) d =
          O.orientedDartStep (((O.orientedDartStep) ^ t) d) := by
        rw [add_comm, pow_add, pow_one]; rfl
      rw [h1, strandStep_pow_posHalfEdge O t d, h2]
      let p := strandStep D (((O.orientedDartStep) ^ t) d,
        O.orient (((O.orientedDartStep) ^ t) d, true))
      have hp : O.orient p = true := (O.orient_step _).trans (O.orient_self_flag _)
      exact Prod.ext rfl (O.flag_eq_of_orient_true hp)

private theorem edgeFlip_strandStep_pow {n m : ℕ} (D : CheckerboardLinkDiagram n m) :
    ∀ (t : ℕ) (p : Fin m × Bool),
      edgeFlip (((strandStep D) ^ t) (edgeFlip p)) = (((strandStep D).symm) ^ t) p
  | 0, p => edgeFlip_involutive p
  | t + 1, p => by
      have h1 : ((strandStep D) ^ (t + 1)) (edgeFlip p) =
          strandStep D (((strandStep D) ^ t) (edgeFlip p)) := by
        rw [add_comm, pow_add, pow_one]; rfl
      have h2 : (((strandStep D).symm) ^ (t + 1)) p =
          (strandStep D).symm ((((strandStep D).symm) ^ t) p) := by
        rw [add_comm, pow_add, pow_one]; rfl
      rw [h1, h2, ← edgeFlip_strandStep_pow D t p]
      rfl

private theorem orientedDartStep_symm_pow_fst {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) :
    ∀ (t : ℕ) (d : Fin m),
      (((strandStep D).symm ^ t) (d, O.orient (d, true))) =
        (((O.orientedDartStep).symm ^ t) d, O.orient (((O.orientedDartStep).symm ^ t) d, true))
  | 0, _ => rfl
  | t + 1, d => by
      have h1 : (((strandStep D).symm) ^ (t + 1)) (d, O.orient (d, true)) =
          (strandStep D).symm ((((strandStep D).symm) ^ t) (d, O.orient (d, true))) := by
        rw [add_comm, pow_add, pow_one]; rfl
      have h2 : (((O.orientedDartStep).symm) ^ (t + 1)) d =
          (O.orientedDartStep).symm ((((O.orientedDartStep).symm) ^ t) d) := by
        rw [add_comm, pow_add, pow_one]; rfl
      rw [h1, orientedDartStep_symm_pow_fst O t d, h2]
      let q := (strandStep D).symm ((((O.orientedDartStep).symm) ^ t) d,
        O.orient ((((O.orientedDartStep).symm) ^ t) d, true))
      have hq : O.orient q = true := by
        have hs := O.orient_step q
        rw [(strandStep D).apply_symm_apply] at hs
        exact hs.symm.trans (O.orient_self_flag _)
      exact Prod.ext rfl (O.flag_eq_of_orient_true hq)

private theorem sameStrand_iff_mem_orientedOrbit {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) {k : ℕ} (C : BijectiveStrandComponentColoring D k)
    (x y : Fin m) :
    C.comp x = C.comp y ↔ y ∈ permOrbit O.orientedDartStep x := by
  constructor
  · intro hcomp
    rcases (C.comp_eq_iff x y).mp hcomp with ⟨t, rfl⟩
    rw [iterApply_eq_perm_pow]
    cases hox : O.orient (x, true)
    · have hef := congrArg Prod.fst (edgeFlip_strandStep_pow D (t : ℕ) (x, false))
      simp only [edgeFlip, Bool.not_false] at hef
      rw [hef]
      have hsym : (((strandStep D).symm ^ (t : ℕ)) (x, false)).1 =
          (((O.orientedDartStep).symm ^ (t : ℕ)) x) := by
        have h := congrArg Prod.fst (orientedDartStep_symm_pow_fst O (t : ℕ) x)
        simpa [hox] using h
      rw [hsym]
      apply mem_permOrbit_symm
      rw [mem_permOrbit_iff_exists_pow]
      refine ⟨(t : ℕ), ?_⟩
      change ((O.orientedDartStep ^ (t : ℕ)) * (O.orientedDartStep⁻¹ ^ (t : ℕ))) x = x
      rw [inv_pow, mul_inv_cancel]; rfl
    · have hpos : (((strandStep D) ^ (t : ℕ)) (x, true)).1 = ((O.orientedDartStep ^ (t : ℕ)) x) := by
        simpa [hox] using congrArg Prod.fst (strandStep_pow_posHalfEdge O (t : ℕ) x)
      rw [hpos]
      exact (mem_permOrbit_iff_exists_pow O.orientedDartStep x _).mpr ⟨(t : ℕ), rfl⟩
  · intro hmem
    rcases (mem_permOrbit_iff_exists_pow O.orientedDartStep x y).mp hmem with ⟨t, rfl⟩
    have hpos := congrArg Prod.fst (strandStep_pow_posHalfEdge O t x)
    dsimp only at hpos
    rw [← hpos, C.toStrandComponentColoring.comp_pow_strandStep]

/-- Bijection between cycles of `O.orientedDartStep` and `Fin k` for any `BijectiveStrandComponentColoring D k`. -/
def StrandOrientation.cycleRepEquivComponents {n m k : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (C : BijectiveStrandComponentColoring D k) :
    CycleRep O.orientedDartStep ≃ Fin k where
  toFun c := C.comp c.1
  invFun j := cycleRepOf O.orientedDartStep (Function.surjInv C.comp_surj j)
  left_inv c := by
    let d := Function.surjInv C.comp_surj (C.comp c.1)
    have hd : C.comp c.1 = C.comp d := (Function.surjInv_eq C.comp_surj (C.comp c.1)).symm
    have hmem : d ∈ permOrbit O.orientedDartStep c.1 := (sameStrand_iff_mem_orientedOrbit O C c.1 d).mp hd
    exact ((cycleRepOf_eq_iff O.orientedDartStep d c.1).mpr (permOrbit_eq_of_mem hmem)).trans
      (cycleRepOf_val O.orientedDartStep c)
  right_inv j := by
    let d := Function.surjInv C.comp_surj j
    have hmem : (cycleRepOf O.orientedDartStep d).1 ∈ permOrbit O.orientedDartStep d :=
      cycleMin_mem_permOrbit O.orientedDartStep d
    exact ((sameStrand_iff_mem_orientedOrbit O C d _).mpr hmem).symm.trans
      (Function.surjInv_eq C.comp_surj j)

private theorem orientedDartStep_liftSaddleSwap_true {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (a b : Fin m)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b)
    (ha_true : O.orient (a, true) = true) (hb_true : O.orient (b, true) = true) :
    (O.liftSaddleSwap a b ha hb (ha_true.trans hb_true.symm)).orientedDartStep =
      O.orientedDartStep * Equiv.swap a b := by
  apply Equiv.ext; intro d
  change (strandStep (D.saddleSwap a b) (d, O.orient (d, true))).1 =
    O.orientedDartStep (Equiv.swap a b d)
  by_cases hda : d = a
  · rw [hda]
    rw [Equiv.swap_apply_left, ha_true]
    change (strandStep (D.saddleSwap a b) (a, true)).1 = (strandStep D (b, O.orient (b, true))).1
    rw [hb_true, strandStep_true, strandStep_true,
      crossingPartner_eq_none (D.saddleSwap a b) a ha, crossingPartner_eq_none D b hb]
    change ((D.basePerm * Equiv.swap a b) a) = D.basePerm b
    rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  · by_cases hdb : d = b
    · rw [hdb]
      rw [Equiv.swap_apply_right, hb_true]
      change (strandStep (D.saddleSwap a b) (b, true)).1 = (strandStep D (a, O.orient (a, true))).1
      rw [ha_true, strandStep_true, strandStep_true,
        crossingPartner_eq_none (D.saddleSwap a b) b hb, crossingPartner_eq_none D a ha]
      change ((D.basePerm * Equiv.swap a b) b) = D.basePerm a
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne hda hdb]
      change (strandStep (D.saddleSwap a b) (d, O.orient (d, true))).1 =
        (strandStep D (d, O.orient (d, true))).1
      cases hod : O.orient (d, true)
      · rw [strandStep_false, strandStep_false]
        have hsym_ne_a : D.basePerm.symm d ≠ a := by
          intro h; have h1 := O.orient_free a ha
          rw [← h, Equiv.apply_symm_apply] at h1; rw [h1, h, ha_true] at hod; cases hod
        have hsym_ne_b : D.basePerm.symm d ≠ b := by
          intro h; have h1 := O.orient_free b hb
          rw [← h, Equiv.apply_symm_apply] at h1; rw [h1, h, hb_true] at hod; cases hod
        have hsym_eq : (D.saddleSwap a b).basePerm.symm d = D.basePerm.symm d := by
          apply (D.saddleSwap a b).basePerm.injective
          rw [Equiv.apply_symm_apply]; symm
          change (D.basePerm * Equiv.swap a b) (D.basePerm.symm d) = d
          rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hsym_ne_a hsym_ne_b,
            Equiv.apply_symm_apply]
        rw [hsym_eq]
        have hcp : crossingPartner (D.saddleSwap a b) (D.basePerm.symm d) =
            crossingPartner D (D.basePerm.symm d) := rfl
        rw [hcp]
        cases hpartner : crossingPartner D (D.basePerm.symm d) with
        | none => rfl
        | some d' =>
            have hcp' := crossingPartner_symm D hpartner
            have hd'_ne_a : d' ≠ a := fun h => by
              rw [h, crossingPartner_eq_none D a ha] at hcp'; cases hcp'
            have hd'_ne_b : d' ≠ b := fun h => by
              rw [h, crossingPartner_eq_none D b hb] at hcp'; cases hcp'
            change ((D.basePerm * Equiv.swap a b) d') = D.basePerm d'
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hd'_ne_a hd'_ne_b]
      · rw [strandStep_true, strandStep_true]
        have hcp : crossingPartner (D.saddleSwap a b) d = crossingPartner D d := rfl
        rw [hcp]
        cases crossingPartner D d with
        | none =>
            change ((D.basePerm * Equiv.swap a b) d) = D.basePerm d
            rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hda hdb]
        | some d' => rfl

/-- **Orientable Crossing-Free Saddle Component-Count Parity Law (`k = k' + 1 ∨ k' = k + 1`)**:
every coherently oriented crossing-free band-sum saddle `D.saddleSwap a b` (`a ≠ b`) changes the
number of geometric link components by `±1`. -/
theorem orientable_saddle_component_step {n m k k' : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b)
    (horient : O.orient (a, true) = O.orient (b, true))
    (C : BijectiveStrandComponentColoring D k)
    (C' : BijectiveStrandComponentColoring (D.saddleSwap a b) k') :
    k = k' + 1 ∨ k' = k + 1 := by
  have hcase : ∀ (O₀ : StrandOrientation D)
      (ha₀ : O₀.orient (a, true) = true) (hb₀ : O₀.orient (b, true) = true),
      k = k' + 1 ∨ k' = k + 1 := by
    intro O₀ ha₀ hb₀
    let O₁ := O₀.liftSaddleSwap a b ha hb (ha₀.trans hb₀.symm)
    have hstep := orientedDartStep_liftSaddleSwap_true O₀ a b ha hb ha₀ hb₀
    have hk : Fintype.card (CycleRep O₀.orientedDartStep) = k := by
      simpa using Fintype.card_congr (O₀.cycleRepEquivComponents C)
    have hk' : Fintype.card (CycleRep O₁.orientedDartStep) = k' := by
      simpa using Fintype.card_congr (O₁.cycleRepEquivComponents C')
    let edge := permSwapValidSaddle O₀.orientedDartStep O₁.orientedDartStep a b hab hstep
    have hcard := edge.card_step_and_fibers
    cases h : edge with
    | merge fwd c₁ c₂ c_out hc_ne hfwd₁ hfwd₂ equiv hequiv =>
        rw [h] at hcard; dsimp only at hcard
        left; rw [← hk, ← hk']; exact hcard.1
    | split fwd c_in d₁ d₂ hd_ne hfwd_in equiv hequiv =>
        rw [h] at hcard; dsimp only at hcard
        right; rw [← hk, ← hk']; exact hcard.1
  cases hoa : O.orient (a, true)
  · have hob : O.orient (b, true) = false := horient.symm.trans hoa
    exact hcase O.reverse (by simp [StrandOrientation.reverse, hoa])
      (by simp [StrandOrientation.reverse, hob])
  · exact hcase O hoa (horient.symm.trans hoa)

/-- **`2 → 2` Single Orientable Saddle Impossibility (Feedback #16 Risk 1)**:
no single crossing-free orientable band-sum saddle can map a `2`-component diagram to a
`2`-component diagram (`2 → 2` is impossible; fusing two strands while leaving a spectator
component intact requires `3 → 2` components). -/
theorem no_single_orientable_saddle_two_to_two {n m : ℕ} {D : CheckerboardLinkDiagram n m}
    (O : StrandOrientation D) (a b : Fin m) (hab : a ≠ b)
    (ha : IsCrossingFreeDart D a) (hb : IsCrossingFreeDart D b)
    (horient : O.orient (a, true) = O.orient (b, true))
    (C : BijectiveStrandComponentColoring D 2)
    (C' : BijectiveStrandComponentColoring (D.saddleSwap a b) 2) : False := by
  have h := orientable_saddle_component_step O a b hab ha hb horient C C'
  omega

end

end TruthMines.SmoothPoincare4D
