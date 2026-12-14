/-
Copyright (c) 2026 Truth Mines. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import TruthMines.SmoothPoincare4D.TorusFillingAndDirectEvaluationAudit

/-!
# `ℤ`-Graded Cochain Complexes, Chain-Homotopy Equivalences & Negative-Crossing Shift Cancellation

Compact micro-module (~350 lines) addressing Early Draft Feedback #13 Risk 3 & Suggestion 2:

* Defines `ZCochainComplex R` with Mathlib-style two-index differentials `d i j : obj i →ₗ[R] obj j`
  (`shape : j ≠ i + 1 → d i j = 0`, `d_sq : (d j k).comp (d i j) = 0`), cohomology
  `ZH (i : ℤ) = ker(d i (i + 1)) ⧸ im(d (i - 1) i)`, and `ZChainHomotopyEquiv` inducing
  `ZHLinearEquiv (i : ℤ) : C.ZH i ≃ₗ[R] D.ZH i` in every integer degree `i ∈ ℤ`.
* Defines `NatCochainComplex.shiftZ (C : NatCochainComplex R) (nNeg : ℕ) : ZCochainComplex R`
  (`C^i = C_raw^{i + nNeg}` for `i + nNeg ≥ 0`, `{0}` for `i + nNeg < 0`), functorial lifting
  `NatChainHomotopyEquiv.toZShift`, and strict shift cancellation
  `shiftSucc_shiftZ_succ_equiv : (shiftSuccNatComplex C).shiftZ (nNeg + 1) ≃_h C.shiftZ nNeg`.
-/

namespace TruthMines.SmoothPoincare4D

noncomputable section

universe u

/-- `ℤ`-graded cochain complex of `R`-modules with two-index differentials
`d i j : obj i →ₗ[R] obj j` (`j ≠ i + 1 → d i j = 0`), eliminating `(i - 1) + 1 = i` casts. -/
structure ZCochainComplex (R : Type u) [CommRing R] where
  obj : ℤ → Type u
  [addCommGroup : ∀ i : ℤ, AddCommGroup (obj i)]
  [module : ∀ i : ℤ, Module R (obj i)]
  d : ∀ i j : ℤ, obj i →ₗ[R] obj j
  shape : ∀ i j : ℤ, j ≠ i + 1 → d i j = 0
  d_sq : ∀ i j k : ℤ, (d j k).comp (d i j) = 0

attribute [instance] ZCochainComplex.addCommGroup ZCochainComplex.module

/-- Cohomology `H^i(C) = ker(d^{i, i+1}) / im(d^{i-1, i})` in every integer degree `i ∈ ℤ`. -/
def ZCochainComplex.ZH {R : Type u} [CommRing R] (C : ZCochainComplex R) (i : ℤ) : Type u :=
  LinearMap.ker (C.d i (i + 1)) ⧸
    (LinearMap.range (C.d (i - 1) i)).comap (LinearMap.ker (C.d i (i + 1))).subtype

instance {R : Type u} [CommRing R] (C : ZCochainComplex R) (i : ℤ) :
    AddCommGroup (C.ZH i) := by
  unfold ZCochainComplex.ZH; infer_instance

instance {R : Type u} [CommRing R] (C : ZCochainComplex R) (i : ℤ) :
    Module R (C.ZH i) := by
  unfold ZCochainComplex.ZH; infer_instance

/-- Degree-preserving (`0`-shift) two-sided `R`-linear chain-homotopy equivalence between
`ℤ`-graded cochain complexes. -/
structure ZChainHomotopyEquiv {R : Type u} [CommRing R]
    (C D : ZCochainComplex R) where
  f : ∀ i : ℤ, C.obj i →ₗ[R] D.obj i
  g : ∀ i : ℤ, D.obj i →ₗ[R] C.obj i
  f_comm : ∀ i j : ℤ, (D.d i j).comp (f i) = (f j).comp (C.d i j)
  g_comm : ∀ i j : ℤ, (C.d i j).comp (g i) = (g j).comp (D.d i j)
  hC : ∀ j i : ℤ, C.obj j →ₗ[R] C.obj i
  hD : ∀ j i : ℤ, D.obj j →ₗ[R] D.obj i
  gf_eq : ∀ i : ℤ,
    (g i).comp (f i) + (C.d (i - 1) i).comp (hC i (i - 1)) +
      (hC (i + 1) i).comp (C.d i (i + 1)) = LinearMap.id
  fg_eq : ∀ i : ℤ,
    (f i).comp (g i) + (D.d (i - 1) i).comp (hD i (i - 1)) +
      (hD (i + 1) i).comp (D.d i (i + 1)) = LinearMap.id

def ZChainHomotopyEquiv.trans {R : Type u} [CommRing R] {A B C : ZCochainComplex R}
    (E₁ : ZChainHomotopyEquiv A B) (E₂ : ZChainHomotopyEquiv B C) :
    ZChainHomotopyEquiv A C where
  f i := (E₂.f i).comp (E₁.f i)
  g i := (E₁.g i).comp (E₂.g i)
  f_comm i j := by
    rw [← LinearMap.comp_assoc, E₂.f_comm, LinearMap.comp_assoc, E₁.f_comm, LinearMap.comp_assoc]
  g_comm i j := by
    rw [← LinearMap.comp_assoc, E₁.g_comm, LinearMap.comp_assoc, E₂.g_comm, LinearMap.comp_assoc]
  hC j i := E₁.hC j i + (E₁.g i).comp ((E₂.hC j i).comp (E₁.f j))
  hD j i := E₂.hD j i + (E₂.f i).comp ((E₁.hD j i).comp (E₂.g j))
  gf_eq i := by
    apply LinearMap.ext; intro x
    have h2 := LinearMap.congr_fun (E₂.gf_eq i) (E₁.f i x)
    have h1 := LinearMap.congr_fun (E₁.gf_eq i) x
    have hc1 := LinearMap.congr_fun (E₁.g_comm (i - 1) i) (E₂.hC i (i - 1) (E₁.f i x))
    have hc2 := LinearMap.congr_fun (E₁.f_comm i (i + 1)) x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h2 h1 hc1 hc2 ⊢
    have h2' := congrArg (E₁.g i) h2
    simp only [map_add] at h2' ⊢
    rw [hc1, ← hc2]
    calc
      E₁.g i (E₂.g i (E₂.f i (E₁.f i x))) +
          (A.d (i - 1) i (E₁.hC i (i - 1) x) +
            E₁.g i (B.d (i - 1) i (E₂.hC i (i - 1) (E₁.f i x)))) +
          (E₁.hC (i + 1) i (A.d i (i + 1) x) +
            E₁.g i (E₂.hC (i + 1) i (B.d i (i + 1) (E₁.f i x)))) =
        (E₁.g i (E₂.g i (E₂.f i (E₁.f i x))) +
          E₁.g i (B.d (i - 1) i (E₂.hC i (i - 1) (E₁.f i x))) +
          E₁.g i (E₂.hC (i + 1) i (B.d i (i + 1) (E₁.f i x)))) +
          A.d (i - 1) i (E₁.hC i (i - 1) x) + E₁.hC (i + 1) i (A.d i (i + 1) x) := by abel
      _ = E₁.g i (E₁.f i x) + A.d (i - 1) i (E₁.hC i (i - 1) x) +
            E₁.hC (i + 1) i (A.d i (i + 1) x) := by rw [← h2']
      _ = x := h1
  fg_eq i := by
    apply LinearMap.ext; intro y
    have h1 := LinearMap.congr_fun (E₁.fg_eq i) (E₂.g i y)
    have h2 := LinearMap.congr_fun (E₂.fg_eq i) y
    have hc1 := LinearMap.congr_fun (E₂.f_comm (i - 1) i) (E₁.hD i (i - 1) (E₂.g i y))
    have hc2 := LinearMap.congr_fun (E₂.g_comm i (i + 1)) y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at h1 h2 hc1 hc2 ⊢
    have h1' := congrArg (E₂.f i) h1
    simp only [map_add] at h1' ⊢
    rw [hc1, ← hc2]
    calc
      E₂.f i (E₁.f i (E₁.g i (E₂.g i y))) +
          (C.d (i - 1) i (E₂.hD i (i - 1) y) +
            E₂.f i (B.d (i - 1) i (E₁.hD i (i - 1) (E₂.g i y)))) +
          (E₂.hD (i + 1) i (C.d i (i + 1) y) +
            E₂.f i (E₁.hD (i + 1) i (B.d i (i + 1) (E₂.g i y)))) =
        (E₂.f i (E₁.f i (E₁.g i (E₂.g i y))) +
          E₂.f i (B.d (i - 1) i (E₁.hD i (i - 1) (E₂.g i y))) +
          E₂.f i (E₁.hD (i + 1) i (B.d i (i + 1) (E₂.g i y)))) +
          C.d (i - 1) i (E₂.hD i (i - 1) y) + E₂.hD (i + 1) i (C.d i (i + 1) y) := by abel
      _ = E₂.f i (E₂.g i y) + C.d (i - 1) i (E₂.hD i (i - 1) y) +
            E₂.hD (i + 1) i (C.d i (i + 1) y) := by rw [← h1']
      _ = y := h2

/-- Induced `R`-linear cohomology isomorphism `H^i(C) ≃ₗ[R] H^i(D)` in **every** integer degree
`i ∈ ℤ` from a `ZChainHomotopyEquiv C D`. -/
def ZChainHomotopyEquiv.ZHLinearEquiv {R : Type u} [CommRing R]
    {C D : ZCochainComplex R} (E : ZChainHomotopyEquiv C D) (i : ℤ) :
    C.ZH i ≃ₗ[R] D.ZH i := by
  let B_C := (LinearMap.range (C.d (i - 1) i)).comap (LinearMap.ker (C.d i (i + 1))).subtype
  let B_D := (LinearMap.range (D.d (i - 1) i)).comap (LinearMap.ker (D.d i (i + 1))).subtype
  let fKer : LinearMap.ker (C.d i (i + 1)) →ₗ[R] LinearMap.ker (D.d i (i + 1)) :=
    { toFun := fun z => ⟨E.f i z.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.congr_fun (E.f_comm i (i + 1)) z.1
        simp only [LinearMap.comp_apply] at hc
        rw [hc, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (E.f i) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (E.f i) r x.1) }
  let gKer : LinearMap.ker (D.d i (i + 1)) →ₗ[R] LinearMap.ker (C.d i (i + 1)) :=
    { toFun := fun z => ⟨E.g i z.1, by
        rw [LinearMap.mem_ker]
        have hc := LinearMap.congr_fun (E.g_comm i (i + 1)) z.1
        simp only [LinearMap.comp_apply] at hc
        rw [hc, LinearMap.mem_ker.mp z.2, map_zero]⟩
      map_add' := fun x y => Subtype.ext (map_add (E.g i) x.1 y.1)
      map_smul' := fun r x => Subtype.ext (map_smul (E.g i) r x.1) }
  let fwd := Submodule.mapQ B_C B_D fKer (by
    rintro z ⟨u, hu⟩
    change E.f i z.1 ∈ LinearMap.range (D.d (i - 1) i)
    refine ⟨E.f (i - 1) u, ?_⟩
    have hc := LinearMap.congr_fun (E.f_comm (i - 1) i) u
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hu]; rfl)
  let bwd := Submodule.mapQ B_D B_C gKer (by
    rintro z ⟨u, hu⟩
    change E.g i z.1 ∈ LinearMap.range (C.d (i - 1) i)
    refine ⟨E.g (i - 1) u, ?_⟩
    have hc := LinearMap.congr_fun (E.g_comm (i - 1) i) u
    simp only [LinearMap.comp_apply] at hc
    rw [hc, hu]; rfl)
  exact LinearEquiv.ofLinearMap fwd bwd
    (LinearMap.ext fun q => Submodule.Quotient.induction_on B_D q fun z => by
      change Submodule.Quotient.mk (fKer (gKer z)) = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      change E.f i (E.g i z.1) - z.1 ∈ LinearMap.range (D.d (i - 1) i)
      have hfg := LinearMap.congr_fun (E.fg_eq i) z.1
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hfg
      rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at hfg
      refine ⟨-(E.hD i (i - 1) z.1), ?_⟩
      calc
        D.d (i - 1) i (-(E.hD i (i - 1) z.1)) = - D.d (i - 1) i (E.hD i (i - 1) z.1) :=
          map_neg _ _
        _ = E.f i (E.g i z.1) - (E.f i (E.g i z.1) + D.d (i - 1) i (E.hD i (i - 1) z.1)) := by
          abel
        _ = E.f i (E.g i z.1) - z.1 := by rw [hfg])
    (LinearMap.ext fun q => Submodule.Quotient.induction_on B_C q fun z => by
      change Submodule.Quotient.mk (gKer (fKer z)) = Submodule.Quotient.mk z
      rw [Submodule.Quotient.eq]
      change E.g i (E.f i z.1) - z.1 ∈ LinearMap.range (C.d (i - 1) i)
      have hgf := LinearMap.congr_fun (E.gf_eq i) z.1
      simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] at hgf
      rw [LinearMap.mem_ker.mp z.2, map_zero, add_zero] at hgf
      refine ⟨-(E.hC i (i - 1) z.1), ?_⟩
      calc
        C.d (i - 1) i (-(E.hC i (i - 1) z.1)) = - C.d (i - 1) i (E.hC i (i - 1) z.1) :=
          map_neg _ _
        _ = E.g i (E.f i z.1) - (E.g i (E.f i z.1) + C.d (i - 1) i (E.hC i (i - 1) z.1)) := by
          abel
        _ = E.g i (E.f i z.1) - z.1 := by rw [hgf])

private def castComplexObj {R : Type u} [CommRing R] (C : NatCochainComplex R)
    {a b : ℕ} (h : a = b) : C.obj a ≃ₗ[R] C.obj b :=
  h ▸ LinearEquiv.refl R (C.obj a)

@[simp]
private theorem castComplexObj_rfl {R : Type u} [CommRing R] (C : NatCochainComplex R)
    (a : ℕ) (z : C.obj a) :
    castComplexObj C rfl z = z := rfl

@[simp]
private theorem castComplexObj_trans {R : Type u} [CommRing R] (C : NatCochainComplex R)
    {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : C.obj a) :
    castComplexObj C h2 (castComplexObj C h1 z) = castComplexObj C (h1.trans h2) z := by
  subst h1; subst h2; rfl

/-- Reducible degree-`i` module type of a shifted `ℕ`-cochain complex. -/
abbrev ShiftZObj {R : Type u} [CommRing R] (C : NatCochainComplex R) (nNeg : ℕ) (i : ℤ) :
    Type u :=
  PLift (0 ≤ i + (nNeg : ℤ)) → C.obj (i + (nNeg : ℤ)).toNat

private def shiftZDiff {R : Type u} [CommRing R] (C : NatCochainComplex R) (nNeg : ℕ)
    (i j : ℤ) : ShiftZObj C nNeg i →ₗ[R] ShiftZObj C nNeg j where
  toFun x _ :=
    if h : 0 ≤ i + (nNeg : ℤ) ∧ j = i + 1 then
      castComplexObj C (by omega : (i + (nNeg : ℤ)).toNat + 1 = (j + (nNeg : ℤ)).toNat)
        (C.d (i + (nNeg : ℤ)).toNat (x ⟨h.1⟩))
    else 0
  map_add' x y := by
    funext q; dsimp; split_ifs with h <;> simp
  map_smul' r x := by
    funext q; dsimp; split_ifs with h <;> simp

@[simp]
private theorem shiftZDiff_apply {R : Type u} [CommRing R] (C : NatCochainComplex R) (nNeg : ℕ)
    (i j : ℤ) (x : ShiftZObj C nNeg i) (q : PLift (0 ≤ j + (nNeg : ℤ))) :
    shiftZDiff C nNeg i j x q =
      if h : 0 ≤ i + (nNeg : ℤ) ∧ j = i + 1 then
        castComplexObj C (by omega : (i + (nNeg : ℤ)).toNat + 1 = (j + (nNeg : ℤ)).toNat)
          (C.d (i + (nNeg : ℤ)).toNat (x ⟨h.1⟩))
      else 0 := rfl

/-- Crossing-sign writhe-shifted `ℤ`-graded cochain complex `(C.shiftZ nNeg)^i = C^{i + nNeg}`
for `i + nNeg ≥ 0` (and `{0}` for `i + nNeg < 0`). Marked `abbrev` so `.obj`, `.addCommGroup`,
and `.module` reduce transparently at `reducible`/`implicit` transparency. -/
abbrev NatCochainComplex.shiftZ {R : Type u} [CommRing R]
    (C : NatCochainComplex R) (nNeg : ℕ) : ZCochainComplex R where
  obj i := ShiftZObj C nNeg i
  d i j := shiftZDiff C nNeg i j
  shape i j hne := by
    apply LinearMap.ext; intro x; funext q
    have hnot : ¬ (0 ≤ i + (nNeg : ℤ) ∧ j = i + 1) := fun h => hne h.2
    simp [hnot]
  d_sq i j k := by
    apply LinearMap.ext; intro x; funext q
    simp only [LinearMap.comp_apply, shiftZDiff_apply, LinearMap.zero_apply, Pi.zero_apply]
    split_ifs with hjk hij
    · have hgen :
          ∀ (k0 k1 k2 : ℕ) (hk1 : k0 + 1 = k1) (hk2 : k1 + 1 = k2) (z : C.obj k0),
            castComplexObj C hk2 (C.d k1 (castComplexObj C hk1 (C.d k0 z))) = 0 := by
        rintro k0 _ _ rfl rfl z
        exact LinearMap.congr_fun (C.d_sq k0) z
      exact hgen (i + (nNeg : ℤ)).toNat (j + (nNeg : ℤ)).toNat (k + (nNeg : ℤ)).toNat
        (by omega) (by omega) (x ⟨hij.1⟩)
    · simp
    · rfl

private def shiftZHomotopy {R : Type u} [CommRing R] (C : NatCochainComplex R)
    (hMap : ∀ k : ℕ, C.obj (k + 1) →ₗ[R] C.obj k) (nNeg : ℕ) (j i : ℤ) :
    ShiftZObj C nNeg j →ₗ[R] ShiftZObj C nNeg i where
  toFun x _ :=
    if h : 0 ≤ i + (nNeg : ℤ) ∧ j = i + 1 then
      hMap (i + (nNeg : ℤ)).toNat
        (castComplexObj C (by omega : (j + (nNeg : ℤ)).toNat = (i + (nNeg : ℤ)).toNat + 1)
          (x ⟨by omega⟩))
    else 0
  map_add' x y := by
    funext q; dsimp; split_ifs with h <;> simp
  map_smul' r x := by
    funext q; dsimp; split_ifs with h <;> simp

@[simp]
private theorem shiftZHomotopy_apply {R : Type u} [CommRing R] (C : NatCochainComplex R)
    (hMap : ∀ k : ℕ, C.obj (k + 1) →ₗ[R] C.obj k) (nNeg : ℕ) (j i : ℤ)
    (x : ShiftZObj C nNeg j) (q : PLift (0 ≤ i + (nNeg : ℤ))) :
    shiftZHomotopy C hMap nNeg j i x q =
      if h : 0 ≤ i + (nNeg : ℤ) ∧ j = i + 1 then
        hMap (i + (nNeg : ℤ)).toNat
          (castComplexObj C (by omega : (j + (nNeg : ℤ)).toNat = (i + (nNeg : ℤ)).toNat + 1)
            (x ⟨by omega⟩))
      else 0 := rfl

private def shiftZLiftMap {R : Type u} [CommRing R] {C D : NatCochainComplex R}
    (φ : ∀ k : ℕ, C.obj k →ₗ[R] D.obj k) (nNeg : ℕ) (i : ℤ) :
    ShiftZObj C nNeg i →ₗ[R] ShiftZObj D nNeg i where
  toFun x hi := φ (i + (nNeg : ℤ)).toNat (x hi)
  map_add' x y := by funext hi; exact map_add _ (x hi) (y hi)
  map_smul' r x := by funext hi; exact map_smul _ r (x hi)

@[simp]
private theorem shiftZLiftMap_apply {R : Type u} [CommRing R] {C D : NatCochainComplex R}
    (φ : ∀ k : ℕ, C.obj k →ₗ[R] D.obj k) (nNeg : ℕ) (i : ℤ)
    (x : ShiftZObj C nNeg i) (hi : PLift (0 ≤ i + (nNeg : ℤ))) :
    shiftZLiftMap φ nNeg i x hi = φ (i + (nNeg : ℤ)).toNat (x hi) := rfl

/-- Any `NatChainHomotopyEquiv C D` shifts along `.shiftZ nNeg` to a `ZChainHomotopyEquiv`. -/
def NatChainHomotopyEquiv.toZShift {R : Type u} [CommRing R]
    {C D : NatCochainComplex R} (E : NatChainHomotopyEquiv C D) (nNeg : ℕ) :
    ZChainHomotopyEquiv (C.shiftZ nNeg) (D.shiftZ nNeg) where
  f i := shiftZLiftMap E.f nNeg i
  g i := shiftZLiftMap E.g nNeg i
  f_comm i j := by
    apply LinearMap.ext; intro x; funext q
    simp only [LinearMap.comp_apply, shiftZDiff_apply, shiftZLiftMap_apply]
    split_ifs with hij
    · have hgen :
          ∀ (k0 k1 : ℕ) (hk1 : k0 + 1 = k1) (z : C.obj k0),
            castComplexObj D hk1 (D.d k0 (E.f k0 z)) =
              E.f k1 (castComplexObj C hk1 (C.d k0 z)) := by
        rintro k0 _ rfl z
        exact LinearMap.congr_fun (E.f_comm k0) z
      exact hgen (i + (nNeg : ℤ)).toNat (j + (nNeg : ℤ)).toNat (by omega) (x ⟨hij.1⟩)
    · exact (map_zero _).symm
  g_comm i j := by
    apply LinearMap.ext; intro y; funext q
    simp only [LinearMap.comp_apply, shiftZDiff_apply, shiftZLiftMap_apply]
    split_ifs with hij
    · have hgen :
          ∀ (k0 k1 : ℕ) (hk1 : k0 + 1 = k1) (z : D.obj k0),
            castComplexObj C hk1 (C.d k0 (E.g k0 z)) =
              E.g k1 (castComplexObj D hk1 (D.d k0 z)) := by
        rintro k0 _ rfl z
        exact LinearMap.congr_fun (E.g_comm k0) z
      exact hgen (i + (nNeg : ℤ)).toNat (j + (nNeg : ℤ)).toNat (by omega) (y ⟨hij.1⟩)
    · exact (map_zero _).symm
  hC j i := shiftZHomotopy C E.hC nNeg j i
  hD j i := shiftZHomotopy D E.hD nNeg j i
  gf_eq i := by
    apply LinearMap.ext; intro x; funext ⟨hi⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply,
      shiftZDiff_apply, shiftZHomotopy_apply, shiftZLiftMap_apply, hi, ↓reduceDIte, and_true,
      castComplexObj_trans, castComplexObj_rfl]
    by_cases him1 : 0 ≤ (i - 1) + (nNeg : ℤ)
    · have hhim1 : 0 ≤ (i - 1) + (nNeg : ℤ) ∧ i = (i - 1) + 1 := ⟨him1, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hhim1), dite_eq_left_of_eq_true (eq_true hhim1)]
      have hgen :
          ∀ (m0 k0 : ℕ) (hk0 : k0 = m0 + 1) (hk0' : m0 + 1 = k0) (z : C.obj k0),
            E.g k0 (E.f k0 z) +
              castComplexObj C hk0' (C.d m0 (E.hC m0 (castComplexObj C hk0 z))) +
              E.hC k0 (C.d k0 z) = z := by
        rintro m0 _ rfl _ z
        have h := LinearMap.congr_fun (E.gf_succ m0) z
        simpa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, add_assoc] using h
      exact hgen ((i - 1) + (nNeg : ℤ)).toNat (i + (nNeg : ℤ)).toNat
        (by omega) (by omega) (x ⟨hi⟩)
    · have hnot : ¬ (0 ≤ (i - 1) + (nNeg : ℤ) ∧ i = (i - 1) + 1) := fun h => him1 h.1
      rw [dite_eq_right_of_eq_false (eq_false hnot), add_zero]
      have hgen0 : ∀ (k0 : ℕ) (_ : k0 = 0) (z : C.obj k0),
          E.g k0 (E.f k0 z) + E.hC k0 (C.d k0 z) = z := by
        rintro _ rfl z
        have h := LinearMap.congr_fun E.gf_zero z
        simpa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] using h
      exact hgen0 (i + (nNeg : ℤ)).toNat (by omega) (x ⟨hi⟩)
  fg_eq i := by
    apply LinearMap.ext; intro y; funext ⟨hi⟩
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Pi.add_apply,
      shiftZDiff_apply, shiftZHomotopy_apply, shiftZLiftMap_apply, hi, ↓reduceDIte, and_true,
      castComplexObj_trans, castComplexObj_rfl]
    by_cases him1 : 0 ≤ (i - 1) + (nNeg : ℤ)
    · have hhim1 : 0 ≤ (i - 1) + (nNeg : ℤ) ∧ i = (i - 1) + 1 := ⟨him1, by omega⟩
      rw [dite_eq_left_of_eq_true (eq_true hhim1), dite_eq_left_of_eq_true (eq_true hhim1)]
      have hgen :
          ∀ (m0 k0 : ℕ) (hk0 : k0 = m0 + 1) (hk0' : m0 + 1 = k0) (z : D.obj k0),
            E.f k0 (E.g k0 z) +
              castComplexObj D hk0' (D.d m0 (E.hD m0 (castComplexObj D hk0 z))) +
              E.hD k0 (D.d k0 z) = z := by
        rintro m0 _ rfl _ z
        have h := LinearMap.congr_fun (E.fg_succ m0) z
        simpa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, add_assoc] using h
      exact hgen ((i - 1) + (nNeg : ℤ)).toNat (i + (nNeg : ℤ)).toNat
        (by omega) (by omega) (y ⟨hi⟩)
    · have hnot : ¬ (0 ≤ (i - 1) + (nNeg : ℤ) ∧ i = (i - 1) + 1) := fun h => him1 h.1
      rw [dite_eq_right_of_eq_false (eq_false hnot), add_zero]
      have hgen0 : ∀ (k0 : ℕ) (_ : k0 = 0) (z : D.obj k0),
          E.f k0 (E.g k0 z) + E.hD k0 (D.d k0 z) = z := by
        rintro _ rfl z
        have h := LinearMap.congr_fun E.fg_zero z
        simpa [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply] using h
      exact hgen0 (i + (nNeg : ℤ)).toNat (by omega) (y ⟨hi⟩)

private def shiftSuccObjEquiv {R : Type u} [CommRing R] (C : NatCochainComplex R) (k : ℕ) :
    C.obj k ≃ₗ[R] (shiftSuccNatComplex C).obj (k + 1) :=
  LinearEquiv.refl R (C.obj k)

private def shiftCancelFwd {R : Type u} [CommRing R] (C : NatCochainComplex R)
    (nNeg : ℕ) (i : ℤ) :
    ShiftZObj (shiftSuccNatComplex C) (nNeg + 1) i →ₗ[R] ShiftZObj C nNeg i where
  toFun x q :=
    (shiftSuccObjEquiv C (i + (nNeg : ℤ)).toNat).symm
      (castComplexObj (shiftSuccNatComplex C)
        (by have := q.down; omega :
          (i + ((nNeg + 1 : ℕ) : ℤ)).toNat = (i + (nNeg : ℤ)).toNat + 1)
        (x ⟨by have := q.down; omega⟩))
  map_add' x y := by funext q; dsimp; simp
  map_smul' r x := by funext q; dsimp; simp

@[simp]
private theorem shiftCancelFwd_apply {R : Type u} [CommRing R] (C : NatCochainComplex R)
    (nNeg : ℕ) (i : ℤ) (x : ShiftZObj (shiftSuccNatComplex C) (nNeg + 1) i)
    (q : PLift (0 ≤ i + (nNeg : ℤ))) :
    shiftCancelFwd C nNeg i x q =
      (shiftSuccObjEquiv C (i + (nNeg : ℤ)).toNat).symm
        (castComplexObj (shiftSuccNatComplex C)
          (by have := q.down; omega :
            (i + ((nNeg + 1 : ℕ) : ℤ)).toNat = (i + (nNeg : ℤ)).toNat + 1)
          (x ⟨by have := q.down; omega⟩)) := rfl

private def shiftCancelBwd {R : Type u} [CommRing R] (C : NatCochainComplex R)
    (nNeg : ℕ) (i : ℤ) :
    ShiftZObj C nNeg i →ₗ[R] ShiftZObj (shiftSuccNatComplex C) (nNeg + 1) i where
  toFun y _ :=
    if hi : 0 ≤ i + (nNeg : ℤ) then
      castComplexObj (shiftSuccNatComplex C)
        (by omega : (i + (nNeg : ℤ)).toNat + 1 = (i + ((nNeg + 1 : ℕ) : ℤ)).toNat)
        (shiftSuccObjEquiv C (i + (nNeg : ℤ)).toNat (y ⟨hi⟩))
    else 0
  map_add' x y := by
    funext q; dsimp; split_ifs with hi <;> simp
  map_smul' r x := by
    funext q; dsimp; split_ifs with hi <;> simp

@[simp]
private theorem shiftCancelBwd_apply {R : Type u} [CommRing R] (C : NatCochainComplex R)
    (nNeg : ℕ) (i : ℤ) (y : ShiftZObj C nNeg i)
    (q : PLift (0 ≤ i + ((nNeg + 1 : ℕ) : ℤ))) :
    shiftCancelBwd C nNeg i y q =
      if hi : 0 ≤ i + (nNeg : ℤ) then
        castComplexObj (shiftSuccNatComplex C)
          (by omega : (i + (nNeg : ℤ)).toNat + 1 = (i + ((nNeg + 1 : ℕ) : ℤ)).toNat)
          (shiftSuccObjEquiv C (i + (nNeg : ℤ)).toNat (y ⟨hi⟩))
      else 0 := rfl

/-- **Shift-Cancellation Cochain Equivalence `(shiftSuccNatComplex C).shiftZ (nNeg + 1) ≃_h C.shiftZ nNeg`**:
adding `1` to `nNeg` cancels `shiftSuccNatComplex` (`C[+1]`) identically across every `i ∈ ℤ`. -/
def shiftSucc_shiftZ_succ_equiv {R : Type u} [CommRing R]
    (C : NatCochainComplex R) (nNeg : ℕ) :
    ZChainHomotopyEquiv ((shiftSuccNatComplex C).shiftZ (nNeg + 1)) (C.shiftZ nNeg) where
  f i := shiftCancelFwd C nNeg i
  g i := shiftCancelBwd C nNeg i
  f_comm i j := by
    apply LinearMap.ext; intro x; funext ⟨hj⟩
    simp only [LinearMap.comp_apply, shiftZDiff_apply, shiftCancelFwd_apply]
    by_cases heq : j = i + 1
    · subst heq
      by_cases hi : 0 ≤ i + (nNeg : ℤ)
      · have h1 : 0 ≤ i + (nNeg : ℤ) ∧ i + 1 = i + 1 := ⟨hi, rfl⟩
        have h2 : 0 ≤ i + ((nNeg + 1 : ℕ) : ℤ) ∧ i + 1 = i + 1 := ⟨by omega, rfl⟩
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true h2)]
        simp only [castComplexObj_trans]
        have hgen :
            ∀ (k0 s0 k1 : ℕ) (hs0 : s0 = k0 + 1) (hk1 : k0 + 1 = k1)
              (hs1 : s0 + 1 = k1 + 1) (z : (shiftSuccNatComplex C).obj s0),
              castComplexObj C hk1
                (C.d k0 ((shiftSuccObjEquiv C k0).symm
                  (castComplexObj (shiftSuccNatComplex C) hs0 z))) =
              (shiftSuccObjEquiv C k1).symm
                (castComplexObj (shiftSuccNatComplex C) hs1
                  ((shiftSuccNatComplex C).d s0 z)) := by
          rintro k0 _ _ rfl rfl _ z; rfl
        exact hgen (i + (nNeg : ℤ)).toNat (i + ((nNeg + 1 : ℕ) : ℤ)).toNat
          (i + 1 + (nNeg : ℤ)).toNat (by omega) (by omega) (by omega) (x ⟨by omega⟩)
      · have hnot1 : ¬ (0 ≤ i + (nNeg : ℤ) ∧ i + 1 = i + 1) := fun h => hi h.1
        have hi_s : 0 ≤ i + ((nNeg + 1 : ℕ) : ℤ) := by omega
        have h2 : 0 ≤ i + ((nNeg + 1 : ℕ) : ℤ) ∧ i + 1 = i + 1 := ⟨hi_s, rfl⟩
        rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_left_of_eq_true (eq_true h2)]
        simp only [castComplexObj_trans]
        have hgen0 :
            ∀ (s0 k1 : ℕ) (_ : s0 = 0) (hs1 : s0 + 1 = k1 + 1)
              (z : (shiftSuccNatComplex C).obj s0),
              (0 : C.obj k1) =
                (shiftSuccObjEquiv C k1).symm
                  (castComplexObj (shiftSuccNatComplex C) hs1 ((shiftSuccNatComplex C).d s0 z)) := by
          rintro _ k1 rfl hs1 z
          have hk1 : k1 = 0 := by omega
          subst hk1; rfl
        exact hgen0 (i + ((nNeg + 1 : ℕ) : ℤ)).toNat (i + 1 + (nNeg : ℤ)).toNat
          (by omega) (by omega) (x ⟨hi_s⟩)
    · have hnot1 : ¬ (0 ≤ i + (nNeg : ℤ) ∧ j = i + 1) := fun h => heq h.2
      have hnot2 : ¬ (0 ≤ i + ((nNeg + 1 : ℕ) : ℤ) ∧ j = i + 1) := fun h => heq h.2
      rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_right_of_eq_false (eq_false hnot2),
        map_zero, map_zero]
  g_comm i j := by
    apply LinearMap.ext; intro y; funext ⟨hj_s⟩
    simp only [LinearMap.comp_apply, shiftZDiff_apply, shiftCancelBwd_apply]
    by_cases heq : j = i + 1
    · subst heq
      by_cases hi : 0 ≤ i + (nNeg : ℤ)
      · have h1 : 0 ≤ i + ((nNeg + 1 : ℕ) : ℤ) ∧ i + 1 = i + 1 := ⟨by omega, rfl⟩
        have h2 : 0 ≤ i + (nNeg : ℤ) ∧ i + 1 = i + 1 := ⟨hi, rfl⟩
        have hi1 : 0 ≤ i + 1 + (nNeg : ℤ) := by omega
        rw [dite_eq_left_of_eq_true (eq_true h1), dite_eq_left_of_eq_true (eq_true hi),
          dite_eq_left_of_eq_true (eq_true hi1), dite_eq_left_of_eq_true (eq_true h2)]
        have hgen :
            ∀ (k0 k1 s0 s1 : ℕ) (hs0 : k0 + 1 = s0) (hs1 : s0 + 1 = s1)
              (hk1 : k0 + 1 = k1) (hs1' : k1 + 1 = s1) (z : C.obj k0),
              castComplexObj (shiftSuccNatComplex C) hs1
                ((shiftSuccNatComplex C).d s0
                  (castComplexObj (shiftSuccNatComplex C) hs0
                    (shiftSuccObjEquiv C k0 z))) =
              castComplexObj (shiftSuccNatComplex C) hs1'
                (shiftSuccObjEquiv C k1 (castComplexObj C hk1 (C.d k0 z))) := by
          rintro k0 _ _ _ rfl rfl rfl _ z; rfl
        exact hgen (i + (nNeg : ℤ)).toNat (i + 1 + (nNeg : ℤ)).toNat
          (i + ((nNeg + 1 : ℕ) : ℤ)).toNat (i + 1 + ((nNeg + 1 : ℕ) : ℤ)).toNat
          (by omega) (by omega) (by omega) (by omega) (y ⟨hi⟩)
      · have hnot2 : ¬ (0 ≤ i + (nNeg : ℤ) ∧ i + 1 = i + 1) := fun h => hi h.1
        rw [dite_eq_right_of_eq_false (eq_false hi), dite_eq_right_of_eq_false (eq_false hnot2)]
        simp
    · have hnot1 : ¬ (0 ≤ i + ((nNeg + 1 : ℕ) : ℤ) ∧ j = i + 1) := fun h => heq h.2
      have hnot2 : ¬ (0 ≤ i + (nNeg : ℤ) ∧ j = i + 1) := fun h => heq h.2
      rw [dite_eq_right_of_eq_false (eq_false hnot1), dite_eq_right_of_eq_false (eq_false hnot2)]
      simp
  hC _ _ := 0
  hD _ _ := 0
  gf_eq i := by
    apply LinearMap.ext; intro x
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
      add_zero, LinearMap.id_apply]
    funext ⟨hi_s⟩
    simp only [shiftCancelFwd_apply, shiftCancelBwd_apply]
    split_ifs with hi
    · simp only [LinearEquiv.apply_symm_apply, castComplexObj_trans, castComplexObj_rfl]
    · have hunit : ∀ (s0 : ℕ) (_ : s0 = 0) (z : (shiftSuccNatComplex C).obj s0),
          (0 : (shiftSuccNatComplex C).obj s0) = z := by
        rintro _ rfl z; rfl
      exact hunit (i + ((nNeg + 1 : ℕ) : ℤ)).toNat (by omega) (x ⟨hi_s⟩)
  fg_eq i := by
    apply LinearMap.ext; intro y
    simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.zero_apply, map_zero,
      add_zero, LinearMap.id_apply]
    funext ⟨hi⟩
    simp only [shiftCancelFwd_apply, shiftCancelBwd_apply, hi, ↓reduceDIte,
      castComplexObj_trans, castComplexObj_rfl, LinearEquiv.symm_apply_apply]

/-- Below the bottom degree `-nNeg`, `C.shiftZ nNeg` has vanishing cohomology `ZH i = 0`. -/
theorem shiftZ_ZH_eq_zero_of_lt {R : Type u} [CommRing R]
    (C : NatCochainComplex R) (nNeg : ℕ) {i : ℤ} (hlt : i + (nNeg : ℤ) < 0)
    (z : (C.shiftZ nNeg).ZH i) : z = 0 := by
  refine Submodule.Quotient.induction_on _ z fun x => ?_
  have hx0 : x = 0 := by
    apply Subtype.ext
    funext ⟨hi⟩
    omega
  rw [hx0, Submodule.Quotient.mk_zero]
  rfl

private def shiftZBottomEquivHZeroAux {R : Type u} [CommRing R]
    (C : NatCochainComplex R) (nNeg : ℕ) (i : ℤ)
    (hi : 0 ≤ i + (nNeg : ℤ)) (him1 : ¬ (0 ≤ (i - 1) + (nNeg : ℤ)))
    (h0 : (i + (nNeg : ℤ)).toNat = 0) (h1 : (i + 1 + (nNeg : ℤ)).toNat = 1) :
    (C.shiftZ nNeg).ZH i ≃ₗ[R] C.HZero := by
  let cast0 := castComplexObj C h0
  let cast1 := castComplexObj C h1
  have hd_comm :
      ∀ w : C.obj (i + (nNeg : ℤ)).toNat,
        cast1 (((C.shiftZ nNeg).d i (i + 1)) (fun _ => w) ⟨by omega⟩) = C.d 0 (cast0 w) := by
    intro w
    change cast1 (shiftZDiff C nNeg i (i + 1) (fun _ => w) ⟨by omega⟩) = C.d 0 (cast0 w)
    rw [shiftZDiff_apply]
    have hcond : 0 ≤ i + (nNeg : ℤ) ∧ i + 1 = i + 1 := ⟨hi, rfl⟩
    rw [dite_eq_left_of_eq_true (eq_true hcond)]
    dsimp only [cast0, cast1]
    have hgen :
        ∀ (a b : ℕ) (ha : a = 0) (hb : b = 1) (hab : a + 1 = b) (u : C.obj a),
          castComplexObj C hb (castComplexObj C hab (C.d a u)) =
            C.d 0 (castComplexObj C ha u) := by
      rintro _ _ rfl rfl _ u; rfl
    exact hgen (i + (nNeg : ℤ)).toNat (i + 1 + (nNeg : ℤ)).toNat h0 h1 (by omega) w
  let kerFwd : LinearMap.ker ((C.shiftZ nNeg).d i (i + 1)) →ₗ[R] C.HZero :=
    { toFun := fun z => ⟨cast0 (z.1 ⟨hi⟩), by
        rw [LinearMap.mem_ker]
        have hconst : z.1 = fun _ => z.1 ⟨hi⟩ := by funext ⟨_⟩; rfl
        have hker := congrFun (LinearMap.mem_ker.mp z.2) ⟨by omega⟩
        rw [← hd_comm (z.1 ⟨hi⟩), ← hconst, hker]
        exact map_zero cast1⟩
      map_add' := fun x y => Subtype.ext (map_add cast0 _ _)
      map_smul' := fun r x => Subtype.ext (map_smul cast0 r _) }
  let kerBwd : C.HZero →ₗ[R] LinearMap.ker ((C.shiftZ nNeg).d i (i + 1)) :=
    { toFun := fun z => ⟨fun _ => cast0.symm z.1, by
        rw [LinearMap.mem_ker]
        funext ⟨_⟩
        apply cast1.injective
        rw [hd_comm (cast0.symm z.1), LinearEquiv.apply_symm_apply, LinearMap.mem_ker.mp z.2]
        exact (map_zero cast1).symm⟩
      map_add' := fun x y => Subtype.ext (by funext _; exact map_add cast0.symm _ _)
      map_smul' := fun r x => Subtype.ext (by funext _; exact map_smul cast0.symm r _) }
  let B := (LinearMap.range ((C.shiftZ nNeg).d (i - 1) i)).comap
    (LinearMap.ker ((C.shiftZ nNeg).d i (i + 1))).subtype
  have hB : B = ⊥ := by
    rw [eq_bot_iff]
    rintro z ⟨u, hu⟩
    have hu0 : ((C.shiftZ nNeg).d (i - 1) i) u = 0 := by
      funext ⟨_⟩
      change shiftZDiff C nNeg (i - 1) i u _ = 0
      rw [shiftZDiff_apply]
      have hnot : ¬ (0 ≤ (i - 1) + (nNeg : ℤ) ∧ i = (i - 1) + 1) := fun h => him1 h.1
      exact dite_eq_right_of_eq_false (eq_false hnot)
    rw [Submodule.mem_bot]
    apply Subtype.ext
    exact hu.symm.trans hu0
  let quotEquiv :
      (C.shiftZ nNeg).ZH i ≃ₗ[R] LinearMap.ker ((C.shiftZ nNeg).d i (i + 1)) :=
    Submodule.quotEquivOfEqBot B hB
  let kerEquiv :
      LinearMap.ker ((C.shiftZ nNeg).d i (i + 1)) ≃ₗ[R] C.HZero :=
    LinearEquiv.ofLinearMap kerFwd kerBwd
      (LinearMap.ext fun z => Subtype.ext (LinearEquiv.apply_symm_apply cast0 z.1))
      (LinearMap.ext fun z =>
        Subtype.ext (by funext ⟨_⟩; exact LinearEquiv.symm_apply_apply cast0 _))
  exact quotEquiv.trans kerEquiv

/-- Canonical bottom-degree `ℤ`-cohomology identification `(C.shiftZ nNeg).ZH (-nNeg) ≃ₗ[R] C.HZero`. -/
def shiftZ_ZH_bottom_equiv_HZero {R : Type u} [CommRing R]
    (C : NatCochainComplex R) (nNeg : ℕ) :
    (C.shiftZ nNeg).ZH (-(nNeg : ℤ)) ≃ₗ[R] C.HZero :=
  shiftZBottomEquivHZeroAux C nNeg (-(nNeg : ℤ)) (by omega) (by omega) (by omega) (by omega)

end

end TruthMines.SmoothPoincare4D
