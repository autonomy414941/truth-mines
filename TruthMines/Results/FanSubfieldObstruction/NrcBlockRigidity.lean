module

public import TruthMines.Results.FanSubfieldObstruction.GlynnFastProduct
public import TruthMines.Results.FanSubfieldObstruction.GlynnOrbitRepresentatives
public import TruthMines.Results.FanSubfieldObstruction.NrcPencilBasis
public import TruthMines.Results.FanSubfieldObstruction.NrcGaloisQuadratic
public import TruthMines.Results.FanSubfieldObstruction.NrcOrbitPaths
public import TruthMines.Results.FanSubfieldObstruction.NrcRationalApolar
public import TruthMines.Results.FanSubfieldObstruction.PuncturedColumnBoundary

/-!
# `[V₀ | W]` block-Bezout and quadratic-syzygy rigidity certificates
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.FanSubfieldObstruction

namespace NrcSplitInputs

open Finset Matrix GlynnPacked GlynnBoundary GlynnSplitWords GlynnOrbitTable
open NrcSecant TruthMines.ArcMatrixKernelRigidity
open TruthMines.Core.Combinatorics.VanDerWaerden (allBelow allBelow_spec)

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

def cached (table : Nat → Nat × Nat) {n : Nat} (i : Fin n) : Row 77 :=
  unpackRow (compact table i.val)

/-- Two verified encodings of `nrcMixed (GlynnOrbitTable.decode n)` for a five-digit height code. -/
structure NrcHeightCheck (n : Nat) (a : Nat → Nat × Nat) : Prop where
  mixed_eq : ∀ s : Fin 210, cached a s = nrcChartMixed (GlynnOrbitTable.decode n) s
  wide_eq : ∀ s : Fin 210, wide a s.val = GlynnFast.encode (cached a s)

theorem decode_frame_zero (n : Nat) (j : Fin 5) : GlynnOrbitTable.decode n (frameIndex j) = 0 := by
  simp [GlynnOrbitTable.decode, frameIndex, j.isLt]

theorem NrcHeightCheck.read {n : Nat} {a : Nat → Nat × Nat} (h : NrcHeightCheck n a)
    (s : Fin 210) (r : Fin 77) :
    GlynnPacked.read (cached a s) r = nrcMixed (GlynnOrbitTable.decode n) s r := by
  rw [h.mixed_eq, read_nrcChartMixed (GlynnOrbitTable.decode n) (decode_frame_zero n)]

theorem NrcHeightCheck.of_check {n : Nat} {a : Nat → Nat × Nat}
    (hm : GlynnSplitInputs.checkMixedBlocks n nrcPencilBasisWord a 27 = true)
    (hw : GlynnSplitInputs.checkWideBlocks a 27 = true) :
    NrcHeightCheck n a where
  mixed_eq := fun s =>
    GlynnSplitInputs.mixed_eq_of_checkMixedBlocks n nrcPencilBasisWord
      nrcPencilBasisWord_shift a hm
      (fun j => GlynnOrbitTable.decode n (tailLabel j))
      (fun j => by
        simp only [GlynnOrbitTable.decode, tailLabel, digit, show ¬ 5 + j.val < 5 by omega, ↓reduceIte,
          Nat.add_sub_cancel_left, fin9ToF9_eq_f9OfNat]
        rfl) s
  wide_eq := GlynnSplitInputs.wide_eq_of_checkWideBlocks a hw

/-- Column `m` (`r ↦ U_{r, m}`) of the packed `77 × 77` left-inverse `U` of `Q`. -/
def invCol (undo : Nat → Nat) (m : Fin 77) (r : Fin 77) : F9 :=
  GlynnFast.coeff (GlynnFast.entry (undo r.val) m.val)

def bezoutDot (bezP : Nat → Nat × Nat) (undo : Nat → Nat) (rowIdx : Fin 32) (v : Fin 4) : F9 :=
  ∑ r : Fin 77, GlynnPacked.read (cached bezP rowIdx) r *
    invCol undo ⟨73 + v.val, by omega⟩ r

def bezoutPolyEntry (bezP : Nat → Nat × Nat) (undo : Nat → Nat)
    (α v : Fin 4) (deg : Fin 5) : F9 :=
  match deg.val with
  | 0 => bezoutDot bezP undo ⟨α.val, by omega⟩ v
  | 1 => bezoutDot bezP undo ⟨16 + α.val, by omega⟩ v +
         bezoutDot bezP undo ⟨4 + α.val, by omega⟩ v
  | 2 => bezoutDot bezP undo ⟨16 + 4 + α.val, by omega⟩ v +
         bezoutDot bezP undo ⟨8 + α.val, by omega⟩ v
  | 3 => bezoutDot bezP undo ⟨16 + 8 + α.val, by omega⟩ v +
         bezoutDot bezP undo ⟨12 + α.val, by omega⟩ v
  | _ => bezoutDot bezP undo ⟨16 + 12 + α.val, by omega⟩ v

def augBezoutDot (augBezP : Nat → Nat × Nat) (undo : Nat → Nat)
    (rowIdx : Fin 16) (v : Fin 4) : F9 :=
  ∑ r : Fin 77, GlynnPacked.read (cached augBezP rowIdx) r *
    invCol undo ⟨73 + v.val, by omega⟩ r

def augBezoutPolyEntry (augBezP : Nat → Nat × Nat) (undo : Nat → Nat)
    (α v : Fin 4) (deg : Fin 5) : F9 :=
  match deg.val with
  | 0 => augBezoutDot augBezP undo ⟨α.val, by omega⟩ v
  | 1 => augBezoutDot augBezP undo ⟨8 + α.val, by omega⟩ v +
         augBezoutDot augBezP undo ⟨4 + α.val, by omega⟩ v
  | 2 => augBezoutDot augBezP undo ⟨8 + 4 + α.val, by omega⟩ v
  | _ => 0

private def sbTriple : Finset (Fin 11) := {1, 2, 3}
private def sbSite : Fin 7 → Fin 11 := ![4, 5, 6, 7, 8, 9, 10]
def sbIdx21 : Fin 7 → Fin 6 → Fin 21 :=
  ![![0, 1, 2, 3, 4, 5], ![0, 6, 7, 8, 9, 10], ![1, 6, 11, 12, 13, 14],
    ![2, 7, 11, 15, 16, 17], ![3, 8, 12, 15, 18, 19], ![4, 9, 13, 16, 18, 20],
    ![5, 10, 14, 17, 19, 20]]

private def sbIdx (i : Fin 7) (j : Fin 6) : Fin 252 :=
  ⟨(sbIdx21 i j).val, by have := (sbIdx21 i j).isLt; omega⟩

private theorem sb_outer : univ.image sbSite = away 0 sbTriple := by decide
private theorem sb_inner : ∀ i : Fin 7,
    univ.image (fun j => sbSite (i.succAbove j)) = away 0 (insert (sbSite i) sbTriple) := by
  decide
private theorem sb_site_inj : Function.Injective sbSite := by decide
private theorem sb_row_eq : ∀ (i : Fin 7) (j : Fin 6),
    insert (sbSite (i.succAbove j)) (insert (sbSite i) sbTriple) = (row (sbIdx i j)).val := by
  have hmask : ∀ (i : Fin 7) (j : Fin 6),
      GlynnIncidenceData.rowMask (sbIdx i j).val =
        ((1 <<< (sbSite (i.succAbove j)).val) ||| (1 <<< (sbSite i).val) ||| 14) := by
    decide
  have h14 : ∀ x : Fin 11, (14 : Nat).testBit x.val = true ↔ x = 1 ∨ x = 2 ∨ x = 3 := by
    decide
  have hbit : ∀ (a : Fin 11) (x : Fin 11), ((1 <<< a.val).testBit x.val = true) ↔ x = a := by
    intro a x
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
    simp [Fin.ext_iff, eq_comm]
  intro i j
  ext x
  simp only [mem_row_iff, hmask i j, mem_insert, sbTriple, mem_singleton,
    Nat.testBit_or, Bool.or_eq_true, hbit, h14]
  tauto

private theorem sb_link_sum {K : Type*} [Field K] (g : Finset (Fin 11) → K) :
    outsideBoundary 0 (outsideBoundary 0 g) sbTriple =
      ∑ i : Fin 7, ∑ j : Fin 6, g (row (sbIdx i j)).val := by
  simp only [outsideBoundary, ← sb_outer, sum_image sb_site_inj.injOn]
  apply sum_congr rfl
  intro i _
  have hi : Function.Injective (fun j : Fin 6 => sbSite (i.succAbove j)) :=
    sb_site_inj.comp i.succAbove_right_injective
  rw [← sb_inner i, sum_image hi.injOn]
  simp only [sb_row_eq]

/-- Degree-`≤ 3` parent second-boundary polynomial on triple `{1, 2, 3}` and pair `{4, pairLabel.succ}`
evaluated along the linear syzygy `u₇₆ + T u₇₅`. -/
def quadSecondBoundaryPoly (u v : Nat) (undo : Nat → Nat) (pairLabel : Fin 10) : Fin 5 → F9 :=
  let syzygyConst : Fin 21 → F9 := fun m =>
    ∑ r : Fin 77, basisEntry ⟨m.val, by omega⟩ r * invCol undo 76 r
  let syzygyLinear : Fin 21 → F9 := fun m =>
    ∑ r : Fin 77, basisEntry ⟨m.val, by omega⟩ r * invCol undo 75 r
  let firstOrigin : Fin 21 → F9 := fun m => lineResidual (GlynnOrbitTable.decode u) ⟨m.val, by omega⟩ 3
  let firstDir : Fin 21 → F9 := fun m => lineResidual (GlynnOrbitTable.decode v) ⟨m.val, by omega⟩ 3
  let secondOrigin : Fin 21 → F9 := fun m => lineResidual (GlynnOrbitTable.decode u) ⟨m.val, by omega⟩ pairLabel
  let secondDir : Fin 21 → F9 := fun m => lineResidual (GlynnOrbitTable.decode v) ⟨m.val, by omega⟩ pairLabel
  let quadConstTerm : Fin 21 → F9 := fun m => firstOrigin m * secondOrigin m
  let quadLinTerm : Fin 21 → F9 := fun m => firstOrigin m * secondDir m + firstDir m * secondOrigin m
  let quadSqTerm : Fin 21 → F9 := fun m => firstDir m * secondDir m
  fun deg => match deg.val with
    | 0 => ∑ i : Fin 7, ∑ j : Fin 6, syzygyConst (sbIdx21 i j) * quadConstTerm (sbIdx21 i j)
    | 1 => ∑ i : Fin 7, ∑ j : Fin 6,
             (syzygyConst (sbIdx21 i j) * quadLinTerm (sbIdx21 i j) +
              syzygyLinear (sbIdx21 i j) * quadConstTerm (sbIdx21 i j))
    | 2 => ∑ i : Fin 7, ∑ j : Fin 6,
             (syzygyConst (sbIdx21 i j) * quadSqTerm (sbIdx21 i j) +
              syzygyLinear (sbIdx21 i j) * quadLinTerm (sbIdx21 i j))
    | 3 => ∑ i : Fin 7, ∑ j : Fin 6, syzygyLinear (sbIdx21 i j) * quadSqTerm (sbIdx21 i j)
    | _ => 0

/-- Common split-row + degree-`3` tail-Bezout product checks shared by all 42 nonsingular orbits. -/
structure NrcBaseBlockCert (a b q : Nat → Nat × Nat) (p undo l r : Nat → Nat)
    (k : Nat) (bez : Nat → Nat) (bezP : Nat → Nat × Nat) : Prop where
  basis_enc : ∀ j : Fin 77, wide q j.val = GlynnFast.encode (cached q j)
  bez_enc : ∀ j : Fin 32, wide bezP j.val = GlynnFast.encode (cached bezP j)
  left_eq : ∀ j : Fin 77, GlynnFast.checkRow 210 (p j.val) (wide a) (l j.val) (wide q j.val)
  right_eq : ∀ j : Fin 77, GlynnFast.checkRow 210 (p j.val) (wide b) (r j.val) (wide q j.val)
  inverse_eq : ∀ j : Fin 77, GlynnFast.checkRow 77 (undo j.val) (wide q) 1 (GlynnFast.unitWord j)
  nonzero : ∀ j : Fin 77, j.val < k →
    GlynnFast.coeff (l j.val) ≠ 0 ∨ GlynnFast.coeff (r j.val) ≠ 0
  rank_ge : 73 ≤ k
  bez_left : ∀ j : Fin 16, GlynnFast.checkRow 210 (bez j.val) (wide a) 1 (wide bezP j.val)
  bez_right : ∀ j : Fin 16, GlynnFast.checkRow 210 (bez j.val) (wide b) 1 (wide bezP (16 + j.val))

/-- Full-rank block-Bezout certificate (`26` orbits). -/
structure NrcFullRankCert (a b q : Nat → Nat × Nat) (p undo l r : Nat → Nat)
    (k : Nat) (bez : Nat → Nat) (bezP : Nat → Nat × Nat) (g : Fin 5 → F9) : Prop where
  base : NrcBaseBlockCert a b q p undo l r k bez bezP
  bez_diag : ∀ (α v : Fin 4) (deg : Fin 5), k ≤ 73 + α.val → k ≤ 73 + v.val →
    bezoutPolyEntry bezP undo α v deg = if α = v then g deg else 0
  poly_irred : ∀ x y : F9, IrredQuad x y → remModQuad g x y ≠ (0, 0)

/-- Quadratic-drop block-Bezout + linear syzygy + parent second-boundary certificate (`16` orbits). -/
structure NrcQuadDropCert (u v : Nat) (a b q : Nat → Nat × Nat) (p undo l r : Nat → Nat)
    (k : Nat) (bez : Nat → Nat) (bezP : Nat → Nat × Nat) (g : Fin 5 → F9)
    (quadLin quadCon : F9) (augBez : Nat → Nat) (augBezP : Nat → Nat × Nat)
    (gAug : Fin 5 → F9) (pairLabel : Fin 10) : Prop where
  base : NrcBaseBlockCert a b q p undo l r k bez bezP
  rank_cases : k = 74 ∨ k = 75
  bez_diag : ∀ (α v : Fin 4) (deg : Fin 5), k ≤ 73 + α.val → k ≤ 73 + v.val →
    bezoutPolyEntry bezP undo α v deg = if α = v then g deg else 0
  poly_only_quad : ∀ x y : F9, IrredQuad x y → (x ≠ quadLin ∨ y ≠ quadCon) →
    remModQuad g x y ≠ (0, 0)
  syz_const : nrcMulVecPacked (GlynnOrbitTable.decode u) (invCol undo 76) =
    GlynnPacked.scale quadCon (nrcMulVecPacked (GlynnOrbitTable.decode v) (invCol undo 75))
  syz_lin : GlynnPacked.add (nrcMulVecPacked (GlynnOrbitTable.decode u) (invCol undo 75))
      (nrcMulVecPacked (GlynnOrbitTable.decode v) (invCol undo 76)) =
    GlynnPacked.scale quadLin (nrcMulVecPacked (GlynnOrbitTable.decode v) (invCol undo 75))
  aug_enc : ∀ j : Fin 16, wide augBezP j.val = GlynnFast.encode (cached augBezP j)
  aug_left : ∀ j : Fin 8, GlynnFast.checkRow 210 (augBez j.val) (wide a) 1 (wide augBezP j.val)
  aug_right : ∀ j : Fin 8, GlynnFast.checkRow 210 (augBez j.val) (wide b) 1 (wide augBezP (8 + j.val))
  aug_diag : ∀ (α v : Fin 4) (deg : Fin 5),
    k ≤ 73 + α.val → α.val < 3 → k ≤ 73 + v.val → v.val < 3 →
      augBezoutPolyEntry augBezP undo α v deg = if α = v then gAug deg else 0
  aug_irred : ∀ x y : F9, IrredQuad x y → remModQuad gAug x y ≠ (0, 0)
  pair_cases : pairLabel = 4 ∨ pairLabel = 5
  second_boundary_nz : remModQuad (quadSecondBoundaryPoly u v undo pairLabel) quadLin quadCon ≠ (0, 0)

/-- Height rigidity over `GF(81)` for any `NormalChartLine` with the given five-digit codes. -/
def NrcRepRigid (u v : Nat) : Prop :=
  ∀ line : NormalChartLine, line.origin = GlynnOrbitTable.decode u → line.direction = GlynnOrbitTable.decode v →
    NormalRigidOnArcs line

private theorem separate_scalar {K : Type*} [Field K] (φ : F9 →+* K) {t : K}
    (ht : ∀ s : F9, t ≠ φ s) {a b : F9} (h : a ≠ 0 ∨ b ≠ 0) :
    φ a + t * φ b ≠ 0 := by
  by_cases hb : b = 0
  · simpa [hb] using (map_ne_zero φ).mpr (h.resolve_right (not_not.mpr hb))
  · intro he
    apply ht (-a / b)
    rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr hb)]
    linear_combination he

private def tailIdx (v : Fin 4) : Fin 77 := ⟨73 + v.val, by omega⟩

private theorem tailIdx_inj : Function.Injective tailIdx := by
  intro x y hxy
  apply Fin.ext
  have h := congrArg Fin.val hxy
  dsimp [tailIdx] at h
  omega

private theorem sum_fin77_tail {M : Type*} [AddCommMonoid M] (f : Fin 77 → M)
    (hz : ∀ m : Fin 77, m.val < 73 → f m = 0) :
    (∑ m : Fin 77, f m) = ∑ v : Fin 4, f (tailIdx v) := by
  rw [← sum_image (s := univ) (fun x _ y _ h => tailIdx_inj h)]
  refine (sum_subset (subset_univ _) ?_).symm
  intro m _ hm
  apply hz
  by_contra hge
  apply hm
  have hlt4 : m.val - 73 < 4 := by have := m.isLt; omega
  refine mem_image.mpr ⟨⟨m.val - 73, hlt4⟩, mem_univ _, ?_⟩
  apply Fin.ext
  dsimp [tailIdx]
  omega

private theorem base_tail_decomp {K : Type*} [Field K]
    {u v : Nat} {a b q : Nat → Nat × Nat} {p undo l r : Nat → Nat}
    {k : Nat} {bez : Nat → Nat} {bezP : Nat → Nat × Nat}
    (hu : NrcHeightCheck u a) (hv : NrcHeightCheck v b)
    (hb : NrcBaseBlockCert a b q p undo l r k bez bezP)
    (φ : F9 →+* K) (t : K) (ht : ∀ s : F9, t ≠ φ s) (c : Fin 77 → K)
    (hzero : (((nrcMixed (GlynnOrbitTable.decode u)).map φ + t • (nrcMixed (GlynnOrbitTable.decode v)).map φ).mulVec c) = 0) :
    ∃ e : Fin 4 → K,
      (∀ v0 : Fin 4, 73 + v0.val < k → e v0 = 0) ∧
      (∀ r0 : Fin 77, c r0 = ∑ v0 : Fin 4, e v0 * φ (invCol undo (tailIdx v0) r0)) := by
  let A := nrcMixed (GlynnOrbitTable.decode u)
  let B := nrcMixed (GlynnOrbitTable.decode v)
  let Q : Matrix (Fin 77) (Fin 77) F9 := fun m r0 => GlynnPacked.read (cached q m) r0
  let U : Matrix (Fin 77) (Fin 77) F9 := fun r0 m => invCol undo m r0
  have hUQ : U * Q = 1 := by
    apply Matrix.ext
    intro j col
    rw [Matrix.mul_apply]
    simpa only [U, Q, invCol, show GlynnFast.coeff 1 = 1 by decide, one_mul, read_packedUnit] using
      GlynnFast.checked_product (by decide) (undo j.val) (wide q) (cached q)
        hb.basis_enc 1 (packedUnit j) (GlynnFast.unitWord_eq_encode j ▸ hb.inverse_eq j) col
  let d : Fin 77 → K := (Q.map φ).mulVec c
  have hcd : (U.map φ).mulVec d = c := by
    dsimp [d]
    rw [Matrix.mulVec_mulVec, ← Matrix.map_mul, hUQ,
      Matrix.map_one φ (map_zero φ) (map_one φ), Matrix.one_mulVec]
  have hdj (j : Fin 77) (hj : j.val < k) : d j = 0 := by
    let Pj : Fin 210 → F9 := fun s => GlynnFast.coeff (GlynnFast.entry (p j.val) s.val)
    have hLA (col : Fin 77) : (∑ s : Fin 210, Pj s * A s col) =
        GlynnFast.coeff (l j.val) * Q j col := by
      simpa only [Pj, A, Q, ← hu.read] using
        GlynnFast.checked_product (by decide) (p j.val) (wide a) (cached a)
          hu.wide_eq (l j.val) (cached q j) (hb.basis_enc j ▸ hb.left_eq j) col
    have hRB (col : Fin 77) : (∑ s : Fin 210, Pj s * B s col) =
        GlynnFast.coeff (r j.val) * Q j col := by
      simpa only [Pj, B, Q, ← hv.read] using
        GlynnFast.checked_product (by decide) (p j.val) (wide b) (cached b)
          hv.wide_eq (r j.val) (cached q j) (hb.basis_enc j ▸ hb.right_eq j) col
    have hLA_φ (col : Fin 77) : (∑ s : Fin 210, φ (Pj s) * φ (A s col)) =
        φ (GlynnFast.coeff (l j.val)) * φ (Q j col) := by
      simpa only [map_sum, map_mul] using congrArg φ (hLA col)
    have hRB_φ (col : Fin 77) : (∑ s : Fin 210, φ (Pj s) * φ (B s col)) =
        φ (GlynnFast.coeff (r j.val)) * φ (Q j col) := by
      simpa only [map_sum, map_mul] using congrArg φ (hRB col)
    have hzero' : ((A.map φ + t • B.map φ).mulVec c) = 0 := hzero
    have hdot : (∑ s : Fin 210, φ (Pj s) *
        (((A.map φ + t • B.map φ).mulVec c) s)) = 0 := by
      rw [hzero']
      simp
    have hexp : (∑ s : Fin 210, φ (Pj s) * (((A.map φ + t • B.map φ).mulVec c) s)) =
        (φ (GlynnFast.coeff (l j.val)) + t * φ (GlynnFast.coeff (r j.val))) * d j := by
      calc
        _ = ∑ s : Fin 210, ∑ col : Fin 77,
              (φ (Pj s) * φ (A s col) * c col + t * (φ (Pj s) * φ (B s col)) * c col) := by
            refine sum_congr rfl fun s _ => ?_
            simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
              Matrix.map_apply, smul_eq_mul, mul_sum]
            exact sum_congr rfl fun col _ => by ring
        _ = ∑ col : Fin 77,
              ((∑ s : Fin 210, φ (Pj s) * φ (A s col)) * c col +
               t * (∑ s : Fin 210, φ (Pj s) * φ (B s col)) * c col) := by
            rw [sum_comm]
            refine sum_congr rfl fun col _ => ?_
            rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← mul_sum]
        _ = (φ (GlynnFast.coeff (l j.val)) + t * φ (GlynnFast.coeff (r j.val))) * d j := by
            simp only [hLA_φ, hRB_φ, d, Matrix.mulVec, dotProduct, Matrix.map_apply, mul_sum]
            exact sum_congr rfl fun col _ => by ring
    rw [hexp] at hdot
    exact (mul_eq_zero.mp hdot).resolve_left (separate_scalar φ ht (hb.nonzero j hj))
  refine ⟨fun v0 => d (tailIdx v0), fun v0 hv0 => hdj (tailIdx v0) hv0, fun r0 => ?_⟩
  have hr0 := (congrFun hcd r0).symm
  rw [hr0]
  change (∑ m : Fin 77, φ (invCol undo m r0) * d m) = _
  rw [sum_fin77_tail (fun m => φ (invCol undo m r0) * d m) (fun m hm => by
    rw [hdj m (lt_of_lt_of_le hm hb.rank_ge), mul_zero])]
  exact sum_congr rfl fun v0 _ => mul_comm _ _

private theorem tail_bezout_zero {K : Type*} [Field K]
    {u v : Nat} {a b q : Nat → Nat × Nat} {p undo l r : Nat → Nat}
    {k : Nat} {bez : Nat → Nat} {bezP : Nat → Nat × Nat} {g : Fin 5 → F9}
    (hu : NrcHeightCheck u a) (hv : NrcHeightCheck v b)
    (hb : NrcBaseBlockCert a b q p undo l r k bez bezP)
    (hdiag : ∀ (α v0 : Fin 4) (deg : Fin 5), k ≤ 73 + α.val → k ≤ 73 + v0.val →
      bezoutPolyEntry bezP undo α v0 deg = if α = v0 then g deg else 0)
    (φ : F9 →+* K) (t : K) (hg_ne : evalPoly5 φ g t ≠ 0)
    (c : Fin 77 → K) (e : Fin 4 → K)
    (he_low : ∀ v0 : Fin 4, 73 + v0.val < k → e v0 = 0)
    (hc_eq : ∀ r0 : Fin 77, c r0 = ∑ v0 : Fin 4, e v0 * φ (invCol undo (tailIdx v0) r0))
    (hzero : (((nrcMixed (GlynnOrbitTable.decode u)).map φ + t • (nrcMixed (GlynnOrbitTable.decode v)).map φ).mulVec c) = 0) :
    c = 0 := by
  let A := nrcMixed (GlynnOrbitTable.decode u)
  let B := nrcMixed (GlynnOrbitTable.decode v)
  have he0 (α : Fin 4) : e α = 0 := by
    by_cases hα : 73 + α.val < k
    · exact he_low α hα
    · have hα_ge : k ≤ 73 + α.val := Nat.le_of_not_lt hα
      have hm_eq (m : Fin 4) :
          (∑ v0 : Fin 4, e v0 *
            (φ (bezoutDot bezP undo ⟨4 * m.val + α.val, by omega⟩ v0) +
             t * φ (bezoutDot bezP undo ⟨16 + (4 * m.val + α.val), by omega⟩ v0))) = 0 := by
        let idx16 : Fin 16 := ⟨4 * m.val + α.val, by omega⟩
        let idxA : Fin 32 := ⟨idx16.val, by omega⟩
        let idxB : Fin 32 := ⟨16 + idx16.val, by omega⟩
        let Mm : Fin 210 → F9 := fun s => GlynnFast.coeff (GlynnFast.entry (bez idx16.val) s.val)
        have hMA (col : Fin 77) : (∑ s : Fin 210, Mm s * A s col) =
            GlynnPacked.read (cached bezP idxA) col := by
          simpa only [Mm, A, ← hu.read, show GlynnFast.coeff 1 = 1 by decide, one_mul] using
            GlynnFast.checked_product (by decide) (bez idx16.val) (wide a) (cached a)
              hu.wide_eq 1 (cached bezP idxA) (hb.bez_enc idxA ▸ hb.bez_left idx16) col
        have hMB (col : Fin 77) : (∑ s : Fin 210, Mm s * B s col) =
            GlynnPacked.read (cached bezP idxB) col := by
          simpa only [Mm, B, ← hv.read, show GlynnFast.coeff 1 = 1 by decide, one_mul] using
            GlynnFast.checked_product (by decide) (bez idx16.val) (wide b) (cached b)
              hv.wide_eq 1 (cached bezP idxB) (hb.bez_enc idxB ▸ hb.bez_right idx16) col
        have hMA_φ (col : Fin 77) : (∑ s : Fin 210, φ (Mm s) * φ (A s col)) =
            φ (GlynnPacked.read (cached bezP idxA) col) := by
          simpa only [map_sum, map_mul] using congrArg φ (hMA col)
        have hMB_φ (col : Fin 77) : (∑ s : Fin 210, φ (Mm s) * φ (B s col)) =
            φ (GlynnPacked.read (cached bezP idxB) col) := by
          simpa only [map_sum, map_mul] using congrArg φ (hMB col)
        have hzero' : ((A.map φ + t • B.map φ).mulVec c) = 0 := hzero
        have hdot : (∑ s : Fin 210, φ (Mm s) *
            (((A.map φ + t • B.map φ).mulVec c) s)) = 0 := by
          rw [hzero']
          simp
        rw [← hdot]
        calc
          _ = ∑ v0 : Fin 4, e v0 * (∑ col : Fin 77,
                ((∑ s : Fin 210, φ (Mm s) * φ (A s col)) +
                  t * (∑ s : Fin 210, φ (Mm s) * φ (B s col))) *
                φ (invCol undo (tailIdx v0) col)) := by
              refine sum_congr rfl fun v0 _ => ?_
              congr 1
              simp only [bezoutDot, idxA, idxB, idx16, hMA_φ, hMB_φ, map_sum, map_mul,
                mul_sum, ← sum_add_distrib, tailIdx]
              exact sum_congr rfl fun col _ => by ring
          _ = ∑ col : Fin 77, ((∑ s : Fin 210, φ (Mm s) * φ (A s col)) +
                t * (∑ s : Fin 210, φ (Mm s) * φ (B s col))) * c col := by
              simp_rw [hc_eq, mul_sum]
              rw [sum_comm]
              exact sum_congr rfl fun col _ => sum_congr rfl fun v0 _ => by ring
          _ = _ := by
              have hstep (col : Fin 77) :
                  ((∑ s : Fin 210, φ (Mm s) * φ (A s col)) +
                    t * (∑ s : Fin 210, φ (Mm s) * φ (B s col))) * c col =
                  ∑ s : Fin 210, φ (Mm s) * ((φ (A s col) + t * φ (B s col)) * c col) := by
                rw [mul_sum, ← sum_add_distrib, sum_mul]
                exact sum_congr rfl fun s _ => by ring
              simp_rw [hstep]
              rw [sum_comm]
              refine sum_congr rfl fun s _ => ?_
              simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
                Matrix.map_apply, smul_eq_mul, mul_sum]
      have h0 := hm_eq 0
      have h1 := hm_eq 1
      have h2 := hm_eq 2
      have h3 := hm_eq 3
      have hpoly : (∑ v0 : Fin 4, e v0 *
          evalPoly5 φ (bezoutPolyEntry bezP undo α v0) t) = 0 := by
        have hcomb : (∑ v0 : Fin 4, e v0 *
            evalPoly5 φ (bezoutPolyEntry bezP undo α v0) t) =
            (∑ v0 : Fin 4, e v0 * (φ (bezoutDot bezP undo ⟨4 * (0 : Fin 4).val + α.val, by omega⟩ v0) +
              t * φ (bezoutDot bezP undo ⟨16 + (4 * (0 : Fin 4).val + α.val), by omega⟩ v0))) +
            t * (∑ v0 : Fin 4, e v0 * (φ (bezoutDot bezP undo ⟨4 * (1 : Fin 4).val + α.val, by omega⟩ v0) +
              t * φ (bezoutDot bezP undo ⟨16 + (4 * (1 : Fin 4).val + α.val), by omega⟩ v0))) +
            t ^ 2 * (∑ v0 : Fin 4, e v0 * (φ (bezoutDot bezP undo ⟨4 * (2 : Fin 4).val + α.val, by omega⟩ v0) +
              t * φ (bezoutDot bezP undo ⟨16 + (4 * (2 : Fin 4).val + α.val), by omega⟩ v0))) +
            t ^ 3 * (∑ v0 : Fin 4, e v0 * (φ (bezoutDot bezP undo ⟨4 * (3 : Fin 4).val + α.val, by omega⟩ v0) +
              t * φ (bezoutDot bezP undo ⟨16 + (4 * (3 : Fin 4).val + α.val), by omega⟩ v0))) := by
          dsimp [evalPoly5, Fin.sum_univ_five, bezoutPolyEntry]
          simp only [map_add, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun v0 _ => by ring
        rw [hcomb, h0, h1, h2, h3]
        ring
      have hcoll : (∑ v0 : Fin 4, e v0 *
          evalPoly5 φ (bezoutPolyEntry bezP undo α v0) t) = e α * evalPoly5 φ g t := by
        rw [sum_eq_single α]
        · have hd : bezoutPolyEntry bezP undo α α = g := by
            funext deg
            simpa using hdiag α α deg hα_ge hα_ge
          rw [hd]
        · intro v0 _ hvne
          by_cases hvlt : 73 + v0.val < k
          · simp [he_low v0 hvlt]
          · have hv_ge : k ≤ 73 + v0.val := Nat.le_of_not_lt hvlt
            have hd0 : bezoutPolyEntry bezP undo α v0 = 0 := by
              funext deg
              simpa [hvne.symm] using hdiag α v0 deg hα_ge hv_ge
            simp [hd0, evalPoly5]
        · simp
      rw [hcoll] at hpoly
      exact (mul_eq_zero.mp hpoly).resolve_right hg_ne
  funext r0
  simp [hc_eq r0, he0]

private theorem aug_bezout_zero {K : Type*} [Field K]
    {u v : Nat} {a b : Nat → Nat × Nat} {undo : Nat → Nat}
    {k : Nat} {augBez : Nat → Nat} {augBezP : Nat → Nat × Nat} {gAug : Fin 5 → F9}
    (hu : NrcHeightCheck u a) (hv : NrcHeightCheck v b)
    (h_enc : ∀ j : Fin 16, wide augBezP j.val = GlynnFast.encode (cached augBezP j))
    (h_left : ∀ j : Fin 8, GlynnFast.checkRow 210 (augBez j.val) (wide a) 1 (wide augBezP j.val))
    (h_right : ∀ j : Fin 8, GlynnFast.checkRow 210 (augBez j.val) (wide b) 1 (wide augBezP (8 + j.val)))
    (hdiag : ∀ (α v0 : Fin 4) (deg : Fin 5),
      k ≤ 73 + α.val → α.val < 3 → k ≤ 73 + v0.val → v0.val < 3 →
        augBezoutPolyEntry augBezP undo α v0 deg = if α = v0 then gAug deg else 0)
    (φ : F9 →+* K) (t : K) (hg_ne : evalPoly5 φ gAug t ≠ 0)
    (c' : Fin 77 → K) (e' : Fin 4 → K)
    (he_low : ∀ v0 : Fin 4, 73 + v0.val < k → e' v0 = 0)
    (he_3 : e' 3 = 0)
    (hc_eq : ∀ r0 : Fin 77, c' r0 = ∑ v0 : Fin 4, e' v0 * φ (invCol undo (tailIdx v0) r0))
    (hzero : (((nrcMixed (GlynnOrbitTable.decode u)).map φ + t • (nrcMixed (GlynnOrbitTable.decode v)).map φ).mulVec c') = 0) :
    c' = 0 := by
  let A := nrcMixed (GlynnOrbitTable.decode u)
  let B := nrcMixed (GlynnOrbitTable.decode v)
  have he0 (α : Fin 4) : e' α = 0 := by
    by_cases h3 : α = 3
    · exact h3 ▸ he_3
    · have hα_lt3 : α.val < 3 := by
        have := α.isLt
        have : α.val ≠ 3 := fun h => h3 (Fin.ext h)
        omega
      by_cases hα : 73 + α.val < k
      · exact he_low α hα
      · have hα_ge : k ≤ 73 + α.val := Nat.le_of_not_lt hα
        have hm_eq (m : Fin 2) :
            (∑ v0 : Fin 4, e' v0 *
              (φ (augBezoutDot augBezP undo ⟨4 * m.val + α.val, by omega⟩ v0) +
               t * φ (augBezoutDot augBezP undo ⟨8 + (4 * m.val + α.val), by omega⟩ v0))) = 0 := by
          let idx8 : Fin 8 := ⟨4 * m.val + α.val, by omega⟩
          let idxA : Fin 16 := ⟨idx8.val, by omega⟩
          let idxB : Fin 16 := ⟨8 + idx8.val, by omega⟩
          let Mm : Fin 210 → F9 := fun s => GlynnFast.coeff (GlynnFast.entry (augBez idx8.val) s.val)
          have hMA (col : Fin 77) : (∑ s : Fin 210, Mm s * A s col) =
              GlynnPacked.read (cached augBezP idxA) col := by
            simpa only [Mm, A, ← hu.read, show GlynnFast.coeff 1 = 1 by decide, one_mul] using
              GlynnFast.checked_product (by decide) (augBez idx8.val) (wide a) (cached a)
                hu.wide_eq 1 (cached augBezP idxA) (h_enc idxA ▸ h_left idx8) col
          have hMB (col : Fin 77) : (∑ s : Fin 210, Mm s * B s col) =
              GlynnPacked.read (cached augBezP idxB) col := by
            simpa only [Mm, B, ← hv.read, show GlynnFast.coeff 1 = 1 by decide, one_mul] using
              GlynnFast.checked_product (by decide) (augBez idx8.val) (wide b) (cached b)
                hv.wide_eq 1 (cached augBezP idxB) (h_enc idxB ▸ h_right idx8) col
          have hMA_φ (col : Fin 77) : (∑ s : Fin 210, φ (Mm s) * φ (A s col)) =
              φ (GlynnPacked.read (cached augBezP idxA) col) := by
            simpa only [map_sum, map_mul] using congrArg φ (hMA col)
          have hMB_φ (col : Fin 77) : (∑ s : Fin 210, φ (Mm s) * φ (B s col)) =
              φ (GlynnPacked.read (cached augBezP idxB) col) := by
            simpa only [map_sum, map_mul] using congrArg φ (hMB col)
          have hzero' : ((A.map φ + t • B.map φ).mulVec c') = 0 := hzero
          have hdot : (∑ s : Fin 210, φ (Mm s) *
              (((A.map φ + t • B.map φ).mulVec c') s)) = 0 := by
            rw [hzero']
            simp
          rw [← hdot]
          calc
            _ = ∑ v0 : Fin 4, e' v0 * (∑ col : Fin 77,
                  ((∑ s : Fin 210, φ (Mm s) * φ (A s col)) +
                    t * (∑ s : Fin 210, φ (Mm s) * φ (B s col))) *
                  φ (invCol undo (tailIdx v0) col)) := by
                refine sum_congr rfl fun v0 _ => ?_
                congr 1
                simp only [augBezoutDot, idxA, idxB, idx8, hMA_φ, hMB_φ, map_sum, map_mul,
                  mul_sum, ← sum_add_distrib, tailIdx]
                exact sum_congr rfl fun col _ => by ring
            _ = ∑ col : Fin 77, ((∑ s : Fin 210, φ (Mm s) * φ (A s col)) +
                  t * (∑ s : Fin 210, φ (Mm s) * φ (B s col))) * c' col := by
                simp_rw [hc_eq, mul_sum]
                rw [sum_comm]
                exact sum_congr rfl fun col _ => sum_congr rfl fun v0 _ => by ring
            _ = _ := by
                have hstep (col : Fin 77) :
                    ((∑ s : Fin 210, φ (Mm s) * φ (A s col)) +
                      t * (∑ s : Fin 210, φ (Mm s) * φ (B s col))) * c' col =
                    ∑ s : Fin 210, φ (Mm s) * ((φ (A s col) + t * φ (B s col)) * c' col) := by
                  rw [mul_sum, ← sum_add_distrib, sum_mul]
                  exact sum_congr rfl fun s _ => by ring
                simp_rw [hstep]
                rw [sum_comm]
                refine sum_congr rfl fun s _ => ?_
                simp only [Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply,
                  Matrix.map_apply, smul_eq_mul, mul_sum]
        have h0 := hm_eq 0
        have h1 := hm_eq 1
        have hpoly : (∑ v0 : Fin 4, e' v0 *
            evalPoly5 φ (augBezoutPolyEntry augBezP undo α v0) t) = 0 := by
          have hcomb : (∑ v0 : Fin 4, e' v0 *
              evalPoly5 φ (augBezoutPolyEntry augBezP undo α v0) t) =
              (∑ v0 : Fin 4, e' v0 * (φ (augBezoutDot augBezP undo ⟨4 * (0 : Fin 2).val + α.val, by omega⟩ v0) +
                t * φ (augBezoutDot augBezP undo ⟨8 + (4 * (0 : Fin 2).val + α.val), by omega⟩ v0))) +
              t * (∑ v0 : Fin 4, e' v0 * (φ (augBezoutDot augBezP undo ⟨4 * (1 : Fin 2).val + α.val, by omega⟩ v0) +
                t * φ (augBezoutDot augBezP undo ⟨8 + (4 * (1 : Fin 2).val + α.val), by omega⟩ v0))) := by
            dsimp [evalPoly5, Fin.sum_univ_five, augBezoutPolyEntry]
            simp only [map_add, map_zero, mul_zero, add_zero, mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun v0 _ => by ring
          rw [hcomb, h0, h1]
          ring
        have hcoll : (∑ v0 : Fin 4, e' v0 *
            evalPoly5 φ (augBezoutPolyEntry augBezP undo α v0) t) = e' α * evalPoly5 φ gAug t := by
          rw [sum_eq_single α]
          · have hd : augBezoutPolyEntry augBezP undo α α = gAug := by
              funext deg
              simpa using hdiag α α deg hα_ge hα_lt3 hα_ge hα_lt3
            rw [hd]
          · intro v0 _ hvne
            by_cases hv3 : v0 = 3
            · simp [hv3, he_3]
            · have hv_lt3 : v0.val < 3 := by
                have := v0.isLt
                have : v0.val ≠ 3 := fun h => hv3 (Fin.ext h)
                omega
              by_cases hvlt : 73 + v0.val < k
              · simp [he_low v0 hvlt]
              · have hv_ge : k ≤ 73 + v0.val := Nat.le_of_not_lt hvlt
                have hd0 : augBezoutPolyEntry augBezP undo α v0 = 0 := by
                  funext deg
                  simpa [hvne.symm] using hdiag α v0 deg hα_ge hα_lt3 hv_ge hv_lt3
                simp [hd0, evalPoly5]
          · simp
        rw [hcoll] at hpoly
        exact (mul_eq_zero.mp hpoly).resolve_right hg_ne
  funext r0
  simp [hc_eq r0, he0]

private theorem normalHeightRigid_of_trivial_kernel {K : Type*} [Field K]
    (φ : F9 →+* K) (h : Fin 10 → K)
    (htriv : ∀ y, InChowdhuryLeftKernel (normalLift φ h) 2 y →
      ∀ C : Finset (Fin 11), C.card = 5 → y C = 0) :
    NormalHeightRigid φ h := by
  let : Algebra F9 K := φ.toAlgebra
  let : CharP K 3 := charP_of_injective_algebraMap
    (show Function.Injective (algebraMap F9 K) from φ.injective) 3
  constructor
  · rintro ⟨y, hy, C, hC, hne⟩
    exact (hne (htriv y hy C hC)).elim
  · intro hr
    obtain ⟨y, ⟨C, hC, hne⟩, hy⟩ := (reciprocal_has_kernel φ h hr).2.2
    exact (hne (htriv y hy C hC)).elim

/-- Every certified full-rank representative is height-rigid over `GF(81)`. -/
theorem nrc_fullRank_rigidity {u v : Nat} {a b q : Nat → Nat × Nat}
    {p undo l r : Nat → Nat} {k : Nat} {bez : Nat → Nat}
    {bezP : Nat → Nat × Nat} {g : Fin 5 → F9}
    (hu : NrcHeightCheck u a) (hv : NrcHeightCheck v b)
    (hc : NrcFullRankCert a b q p undo l r k bez bezP g) :
    NrcRepRigid u v := by
  intro line ho hd φ t ht ha
  apply normalHeightRigid_of_trivial_kernel φ (line.eval φ t)
  intro y hy
  obtain ⟨c, _, hzero, hdet⟩ := chowdhury_to_nrcMixed line φ t ha hy
  rw [ho, hd] at hzero
  obtain ⟨e, he_low, hc_eq⟩ := base_tail_decomp hu hv hc.base φ t ht c hzero
  have hg_ne := evalPoly5_ne_zero_gf81 g hc.poly_irred φ t ht
  exact hdet (tail_bezout_zero hu hv hc.base hc.bez_diag φ t hg_ne c e he_low hc_eq hzero)

private theorem rem_ne_zero_eval {K : Type*} [Field K] (φ : F9 →+* K) {t : K}
    (ht : ∀ s : F9, t ≠ φ s) {r : F9 × F9} (hr : r ≠ (0, 0)) :
    φ r.1 + t * φ r.2 ≠ 0 := by
  by_cases h2 : r.2 = 0
  · have h1 : r.1 ≠ 0 := fun h1 => hr (Prod.ext h1 h2)
    simpa [h2] using (map_ne_zero φ).mpr h1
  · intro he
    apply ht (-r.1 / r.2)
    rw [map_div₀, map_neg, eq_div_iff ((map_ne_zero φ).mpr h2)]
    linear_combination he

/-- Every certified quadratic-drop representative is height-rigid over `GF(81)`. -/
theorem nrc_quadDrop_rigidity {u v : Nat} {a b q : Nat → Nat × Nat}
    {p undo l r : Nat → Nat} {k : Nat} {bez : Nat → Nat}
    {bezP : Nat → Nat × Nat} {g : Fin 5 → F9} {quadLin quadCon : F9}
    {augBez : Nat → Nat} {augBezP : Nat → Nat × Nat}
    {gAug : Fin 5 → F9} {pairLabel : Fin 10}
    (hu : NrcHeightCheck u a) (hv : NrcHeightCheck v b)
    (hc : NrcQuadDropCert u v a b q p undo l r k bez bezP g quadLin quadCon augBez augBezP gAug pairLabel) :
    NrcRepRigid u v := by
  intro line ho hd φ t ht ha
  apply normalHeightRigid_of_trivial_kernel φ (line.eval φ t)
  intro y hy
  obtain ⟨c, hcoord, hzero, hdet⟩ := chowdhury_to_nrcMixed line φ t ha hy
  rw [ho, hd] at hzero
  obtain ⟨e, he_low, hc_eq⟩ := base_tail_decomp hu hv hc.base φ t ht c hzero
  rcases evalPoly5_ne_or_quad_gf81 g quadLin quadCon hc.poly_only_quad φ t ht with hg_ne | hq
  · exact hdet (tail_bezout_zero hu hv hc.base hc.bez_diag φ t hg_ne c e he_low hc_eq hzero)
  · let A := nrcMixed (GlynnOrbitTable.decode u)
    let B := nrcMixed (GlynnOrbitTable.decode v)
    let w (r0 : Fin 77) := φ (invCol undo 76 r0) + t * φ (invCol undo 75 r0)
    have hw_zero : ((A.map φ + t • B.map φ).mulVec w) = 0 := by
      funext s
      have hsc := congrArg (fun z => GlynnPacked.read z s) hc.syz_const
      have hsl := congrArg (fun z => GlynnPacked.read z s) hc.syz_lin
      rw [read_nrcMulVecPacked _ (decode_frame_zero _),
          GlynnPacked.read_scale,
          read_nrcMulVecPacked _ (decode_frame_zero _)] at hsc
      rw [GlynnPacked.read_add,
          read_nrcMulVecPacked _ (decode_frame_zero _),
          read_nrcMulVecPacked _ (decode_frame_zero _),
          GlynnPacked.read_scale,
          read_nrcMulVecPacked _ (decode_frame_zero _)] at hsl
      have hsc_φ := congrArg φ hsc
      have hsl_φ := congrArg φ hsl
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, map_add] at hsc_φ hsl_φ
      change (∑ r0 : Fin 77, (φ (A s r0) + t * φ (B s r0)) *
        (φ (invCol undo 76 r0) + t * φ (invCol undo 75 r0))) = 0
      have hexp :
          (∑ r0 : Fin 77, (φ (A s r0) + t * φ (B s r0)) *
            (φ (invCol undo 76 r0) + t * φ (invCol undo 75 r0))) =
          (∑ r0 : Fin 77, φ (A s r0) * φ (invCol undo 76 r0)) +
          t * ((∑ r0 : Fin 77, φ (A s r0) * φ (invCol undo 75 r0)) +
               (∑ r0 : Fin 77, φ (B s r0) * φ (invCol undo 76 r0))) +
          t ^ 2 * (∑ r0 : Fin 77, φ (B s r0) * φ (invCol undo 75 r0)) := by
        simp only [mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun r0 _ => by ring
      rw [hexp, hsc_φ, hsl_φ]
      linear_combination (∑ r0 : Fin 77, φ (B s r0) * φ (invCol undo 75 r0)) * hq
    let c' (r0 : Fin 77) := c r0 - e 3 * w r0
    let e' (v0 : Fin 4) :=
      match v0.val with
      | 0 => 0
      | 1 => e 1
      | 2 => e 2 - t * e 3
      | _ => 0
    have he0_zero : e 0 = 0 := by
      apply he_low 0
      rcases hc.rank_cases with hk | hk <;> omega
    have hc'_eq (r0 : Fin 77) :
        c' r0 = ∑ v0 : Fin 4, e' v0 * φ (invCol undo (tailIdx v0) r0) := by
      have ht2 : tailIdx 2 = 75 := rfl
      have ht3 : tailIdx 3 = 76 := rfl
      rw [show c' r0 = c r0 - e 3 * w r0 from rfl, hc_eq r0,
        Fin.sum_univ_four, Fin.sum_univ_four, ht2, ht3, he0_zero]
      dsimp [w, e']
      simp only [zero_mul, zero_add, add_zero, sub_mul, mul_add, mul_comm t (e 3), mul_assoc]
      abel
    have hc'_zero : ((A.map φ + t • B.map φ).mulVec c') = 0 := by
      have hsub : c' = c - e 3 • w := rfl
      rw [hsub, Matrix.mulVec_sub, Matrix.mulVec_smul, hzero, hw_zero, smul_zero, sub_self]
    have he'_low (v0 : Fin 4) (hv0 : 73 + v0.val < k) : e' v0 = 0 := by
      fin_cases v0
      · rfl
      · exact he_low 1 hv0
      · exfalso
        dsimp at hv0
        rcases hc.rank_cases with hk | hk <;> omega
      · rfl
    have hgAug_ne := evalPoly5_ne_zero_gf81 gAug hc.aug_irred φ t ht
    have hc'0 : c' = 0 := aug_bezout_zero hu hv hc.aug_enc hc.aug_left hc.aug_right
      hc.aug_diag φ t hgAug_ne c' e' he'_low rfl hc'_eq hc'_zero
    have hc_syz (r0 : Fin 77) : c r0 = e 3 * w r0 :=
      sub_eq_zero.mp (congrFun hc'0 r0)
    have h4ne : (4 : Fin 11) ≠ pairLabel.succ := by
      rcases hc.pair_cases with rfl | rfl <;> decide
    have hcard2 : ({4, pairLabel.succ} : Finset (Fin 11)).card = 2 := by
      rcases hc.pair_cases with rfl | rfl <;> decide
    have hsb := chowdhury_punctured_second_boundary hy 0 {4, pairLabel.succ} hcard2
      sbTriple (by decide) (by decide)
    rw [sb_link_sum] at hsb
    have hval_eq (d : Fin 252) (p0 : Fin 10) :
        detRow (normalLift φ (line.eval φ t)) p0.succ (row d).val /
          detRow (normalLift φ (line.eval φ t)) 0 (row d).val =
          φ (lineResidual (GlynnOrbitTable.decode u) d p0) + t * φ (lineResidual (GlynnOrbitTable.decode v) d p0) := by
      rw [height_slope_eq]
      dsimp only [NormalChartLine.eval]
      rw [ho, hd]
      have hsum :
          (∑ i : Fin 5, φ (weights d p0 i) *
            (φ (GlynnOrbitTable.decode u (label d i)) + t * φ (GlynnOrbitTable.decode v (label d i)))) =
          (∑ i : Fin 5, φ (weights d p0 i) * φ (GlynnOrbitTable.decode u (label d i))) +
          t * (∑ i : Fin 5, φ (weights d p0 i) * φ (GlynnOrbitTable.decode v (label d i))) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (φ (weights d p0 i)) t]
      rw [hsum]
      simp only [lineResidual, map_sub, map_sum, map_mul, mul_sub]
      abel
    have hsb_res :
        (∑ i : Fin 7, ∑ j : Fin 6,
          puncturedWeight (normalLift φ (line.eval φ t)) 0 y (row (sbIdx i j)).val *
            ((φ (lineResidual (GlynnOrbitTable.decode u) (sbIdx i j) 3) +
                t * φ (lineResidual (GlynnOrbitTable.decode v) (sbIdx i j) 3)) *
             (φ (lineResidual (GlynnOrbitTable.decode u) (sbIdx i j) pairLabel) +
                t * φ (lineResidual (GlynnOrbitTable.decode v) (sbIdx i j) pairLabel)))) = 0 := by
      rw [← hsb]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [← hval_eq (sbIdx i j) 3, ← hval_eq (sbIdx i j) pairLabel, prod_pair h4ne]
      simp only [puncturedWeight]
      have h3succ : (3 : Fin 10).succ = (4 : Fin 11) := rfl
      rw [h3succ]
      have hn : detRow (normalLift φ (line.eval φ t)) 0 (row (sbIdx i j)).val ≠ 0 :=
        height_center_det_ne φ (line.eval φ t) (sbIdx i j)
      field_simp
    have hsb_poly :
        (∑ i : Fin 7, ∑ j : Fin 6,
          puncturedWeight (normalLift φ (line.eval φ t)) 0 y (row (sbIdx i j)).val *
            ((φ (lineResidual (GlynnOrbitTable.decode u) (sbIdx i j) 3) +
                t * φ (lineResidual (GlynnOrbitTable.decode v) (sbIdx i j) 3)) *
             (φ (lineResidual (GlynnOrbitTable.decode u) (sbIdx i j) pairLabel) +
                t * φ (lineResidual (GlynnOrbitTable.decode v) (sbIdx i j) pairLabel)))) =
        e 3 * evalPoly5 φ (quadSecondBoundaryPoly u v undo pairLabel) t := by
      have hx_syz (m : Fin 21) :
          puncturedWeight (normalLift φ (line.eval φ t)) 0 y
            (row ⟨m.val, by omega⟩).val =
          e 3 * (φ (∑ r0 : Fin 77, basisEntry ⟨m.val, by omega⟩ r0 * invCol undo 76 r0) +
            t * φ (∑ r0 : Fin 77, basisEntry ⟨m.val, by omega⟩ r0 * invCol undo 75 r0)) := by
        rw [hcoord ⟨m.val, by omega⟩]
        simp only [hc_syz, w, map_sum, map_mul, mul_sum]
        rw [← sum_add_distrib, mul_sum]
        exact sum_congr rfl fun r0 _ => by ring
      have hmap76 (f : Fin 7 → Fin 6 → F9) :
          φ (∑ i : Fin 7, ∑ j : Fin 6, f i j) =
            ∑ i : Fin 7, ∑ j : Fin 6, φ (f i j) := by
        simp only [map_sum]
      dsimp [evalPoly5, quadSecondBoundaryPoly, sbIdx]
      simp only [hx_syz, hmap76, map_zero, mul_zero, add_zero,
        map_add, map_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
    rw [hsb_poly] at hsb_res
    have hrho_ne : evalPoly5 φ (quadSecondBoundaryPoly u v undo pairLabel) t ≠ 0 := by
      rw [evalPoly5_eq_remModQuad φ _ quadLin quadCon hq]
      exact rem_ne_zero_eval φ ht hc.second_boundary_nz
    have he3_zero : e 3 = 0 := (mul_eq_zero.mp hsb_res).resolve_right hrho_ne
    apply hdet
    funext r0
    simp [hc_syz r0, he3_zero]

theorem nrc_rep_rigid_of_codes {u v : Nat} (line : NormalChartLine)
    (ho : line.origin = GlynnOrbitTable.decode u) (hd : line.direction = GlynnOrbitTable.decode v)
    (hr : NrcRepRigid u v) : NormalRigidOnArcs line :=
  hr line ho hd

/-- Every chart line whose origin and direction Hankel matrices share a nonzero
base-field null vector is height-rigid over `GF(81)` (and over every extension). -/
theorem nrc_apolar_rep_rigidity (line : NormalChartLine) (q : Fin 3 → F9)
    (hq : ∃ k : Fin 3, q k ≠ 0)
    (ho : (hankel (.id F9) line.origin).mulVec q = 0)
    (hd : (hankel (.id F9) line.direction).mulVec q = 0) :
    NormalRigidOnArcs line := by
  intro φ t _ ha
  have hap : (hankel φ (line.eval φ t)).mulVec (fun k => φ (q k)) = 0 := by
    funext i
    have ho0 : (∑ k : Fin 3, (∑ u0 : Fin 10,
        base u0 ⟨i.val + k.val, by omega⟩ * line.origin u0) * q k) = 0 :=
      congrFun ho i
    have hd0 : (∑ k : Fin 3, (∑ u0 : Fin 10,
        base u0 ⟨i.val + k.val, by omega⟩ * line.direction u0) * q k) = 0 :=
      congrFun hd i
    have hoi : (∑ k : Fin 3, (∑ u0 : Fin 10,
        φ (base u0 ⟨i.val + k.val, by omega⟩) * φ (line.origin u0)) * φ (q k)) = 0 := by
      simpa only [map_sum, map_mul, map_zero] using congrArg φ ho0
    have hdi : (∑ k : Fin 3, (∑ u0 : Fin 10,
        φ (base u0 ⟨i.val + k.val, by omega⟩) * φ (line.direction u0)) * φ (q k)) = 0 := by
      simpa only [map_sum, map_mul, map_zero] using congrArg φ hd0
    change (∑ k : Fin 3, (∑ u0 : Fin 10, φ (base u0 ⟨i.val + k.val, by omega⟩) *
      (φ (line.origin u0) + t * φ (line.direction u0))) * φ (q k)) = 0
    have hlin :
        (∑ k : Fin 3, (∑ u0 : Fin 10, φ (base u0 ⟨i.val + k.val, by omega⟩) *
          (φ (line.origin u0) + t * φ (line.direction u0))) * φ (q k)) =
        (∑ k : Fin 3, (∑ u0 : Fin 10, φ (base u0 ⟨i.val + k.val, by omega⟩) *
          φ (line.origin u0)) * φ (q k)) +
        t * (∑ k : Fin 3, (∑ u0 : Fin 10, φ (base u0 ⟨i.val + k.val, by omega⟩) *
          φ (line.direction u0)) * φ (q k)) := by
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      simp only [sum_mul, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun u0 _ => by ring
    rw [hlin, hoi, hdi]
    ring
  exact (rational_apolar_height_rigidity φ (line.eval φ t) ha q hq hap).1

/-! ### Pure-`Nat` checkers for block-Bezout, syzygy, and second-boundary certificates -/

def fastEntry (w j : Nat) : Nat :=
  (w / GlynnSplitWords.pow2Fast (4 * j)) &&& 15

private theorem fastEntry_eq (w j : Nat) (hj : j < 77) :
    fastEntry w j = GlynnFast.entry w j := by
  unfold fastEntry GlynnFast.entry
  rw [GlynnSplitWords.pow2Fast_eq (4 * j) (by omega), ← Nat.shiftRight_eq_div_pow,
    show (15 : Nat) = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

def fastTestBit (w k : Nat) : Bool :=
  ((w / GlynnSplitWords.pow2Fast k) &&& 1) != 0

private theorem fastTestBit_eq (w k : Nat) (hk : k < 16384) :
    fastTestBit w k = w.testBit k := by
  unfold fastTestBit Nat.testBit
  rw [GlynnSplitWords.pow2Fast_eq k hk, ← Nat.shiftRight_eq_div_pow, Nat.and_comm]

def m210 : Nat := GlynnSplitWords.pow2Fast 210 - 1

private theorem m210_eq : m210 = (1 <<< 210) - 1 := by
  unfold m210
  rw [GlynnSplitWords.pow2Fast_eq 210 (by omega), Nat.shiftLeft_eq, Nat.one_mul]

def readCode77 (w r : Nat) : Nat :=
  let re := if fastTestBit w r then 1 else if fastTestBit w (77 + r) then 2 else 0
  let im := if fastTestBit w (154 + r) then 1 else if fastTestBit w (231 + r) then 2 else 0
  re + 3 * im

private theorem read_unpackRow_eq_f9OfNat (w : Nat) (r : Fin 77) :
    GlynnPacked.read (unpackRow w) r = f9OfNat (readCode77 w r.val) := by
  unfold GlynnPacked.read GlynnPacked.trit unpackRow readCode77 f9OfNat
  have hr := r.isLt
  rw [fastTestBit_eq w r.val (by omega), fastTestBit_eq w (77 + r.val) (by omega),
    fastTestBit_eq w (154 + r.val) (by omega), fastTestBit_eq w (231 + r.val) (by omega)]
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
    hr, decide_true, Bool.true_and]
  cases w.testBit r.val <;> cases w.testBit (77 + r.val) <;>
    cases w.testBit (154 + r.val) <;> cases w.testBit (231 + r.val) <;> decide

def f9SumRangeAux (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, lo, len => if len == 0 then 0 else f lo % 9
  | fuel + 1, lo, len =>
    if len == 0 then 0
    else if len == 1 then f lo % 9
    else
      let h := len / 2
      f9Add (f9SumRangeAux f fuel lo h) (f9SumRangeAux f fuel (lo + h) (len - h))

private theorem f9OfNat_f9SumRangeAux (f : Nat → Nat) :
    ∀ fuel lo len, len ≤ 2 ^ fuel →
      f9OfNat (f9SumRangeAux f fuel lo len) = ∑ j ∈ Finset.Ico lo (lo + len), f9OfNat (f j) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hlen
    unfold f9SumRangeAux
    by_cases h0 : len = 0
    · subst h0; simp [f9OfNat_zero]
    · have h1 : len = 1 := by omega
      subst h1
      have hne0 : ((1 : Nat) == 0) = false := rfl
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, Nat.Ico_succ_singleton, Finset.sum_singleton]
      exact f9OfNat_mod _
  | succ fuel ih =>
    intro lo len hlen
    unfold f9SumRangeAux
    by_cases h0 : len = 0
    · subst h0; simp [f9OfNat_zero]
    · by_cases h1 : len = 1
      · subst h1
        have hne0 : ((1 : Nat) == 0) = false := rfl
        have heq1 : ((1 : Nat) == 1) = true := rfl
        simp only [hne0, heq1, Bool.false_eq_true, ↓reduceIte, Nat.Ico_succ_singleton, Finset.sum_singleton]
        exact f9OfNat_mod _
      · have hne0 : (len == 0) = false := beq_false_of_ne h0
        have hne1 : (len == 1) = false := beq_false_of_ne h1
        simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte, ← f9OfNat_add]
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        rw [ih lo (len / 2) (by omega), ih (lo + len / 2) (len - len / 2) (by omega),
          show lo + len / 2 + (len - len / 2) = lo + len by omega]
        exact Finset.sum_Ico_consecutive _ (by omega) (by omega)

private theorem f9OfNat_sumRange_fin {n : Nat} (hn : n ≤ 2 ^ 7) (g : Fin n → F9) (f : Nat → Nat)
    (h : ∀ i : Fin n, g i = f9OfNat (f i.val)) :
    (∑ i : Fin n, g i) = f9OfNat (f9SumRangeAux f 7 0 n) := by
  rw [f9OfNat_f9SumRangeAux f 7 0 n hn, Nat.zero_add, Nat.Ico_zero_eq_range,
    ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => h i

def bezoutDotCode (bezP : Nat → Nat × Nat) (undo : Nat → Nat) (rowIdx v : Nat) : Nat :=
  let w := compact bezP rowIdx
  f9SumRangeAux (fun r => f9Mul (readCode77 w r) (fastEntry (undo r) (73 + v))) 7 0 77

private theorem bezoutDot_eq_f9OfNat (bezP : Nat → Nat × Nat) (undo : Nat → Nat)
    (rowIdx : Fin 32) (v : Fin 4) :
    bezoutDot bezP undo rowIdx v = f9OfNat (bezoutDotCode bezP undo rowIdx.val v.val) := by
  unfold bezoutDot bezoutDotCode
  refine f9OfNat_sumRange_fin (by omega) _ _ fun r => ?_
  have hv := v.isLt
  rw [cached, read_unpackRow_eq_f9OfNat, fastEntry_eq (undo r.val) (73 + v.val) (by omega)]
  change f9OfNat _ * f9OfNat _ = _
  exact f9OfNat_mul _ _

def bezoutPolyCode (bezP : Nat → Nat × Nat) (undo : Nat → Nat) (α v deg : Nat) : Nat :=
  match deg with
  | 0 => bezoutDotCode bezP undo α v
  | 1 => f9Add (bezoutDotCode bezP undo (16 + α) v) (bezoutDotCode bezP undo (4 + α) v)
  | 2 => f9Add (bezoutDotCode bezP undo (20 + α) v) (bezoutDotCode bezP undo (8 + α) v)
  | 3 => f9Add (bezoutDotCode bezP undo (24 + α) v) (bezoutDotCode bezP undo (12 + α) v)
  | _ => bezoutDotCode bezP undo (28 + α) v

private theorem bezoutPolyEntry_eq_f9OfNat (bezP : Nat → Nat × Nat) (undo : Nat → Nat)
    (α v : Fin 4) (deg : Fin 5) :
    bezoutPolyEntry bezP undo α v deg =
      f9OfNat (bezoutPolyCode bezP undo α.val v.val deg.val) := by
  fin_cases deg <;>
    simp only [bezoutPolyEntry, bezoutPolyCode, bezoutDot_eq_f9OfNat, f9OfNat_add]

def checkBezDiag (bezP : Nat → Nat × Nat) (undo : Nat → Nat) (k : Nat)
    (g0 g1 g2 g3 g4 : Nat) : Bool :=
  allBelow (fun α => if 73 + α < k then true else
    allBelow (fun v => if 73 + v < k then true else
      allBelow (fun deg =>
        let expect := if α == v then
          (match deg with | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | _ => g4)
          else 0
        bezoutPolyCode bezP undo α v deg == expect) 5) 4) 4

theorem bez_diag_of_check (bezP : Nat → Nat × Nat) (undo : Nat → Nat) (k : Nat)
    (g : Fin 5 → F9)
    (hchk : checkBezDiag bezP undo k
      (f9ToNat (g 0)) (f9ToNat (g 1)) (f9ToNat (g 2)) (f9ToNat (g 3)) (f9ToNat (g 4)) = true) :
    ∀ (α v : Fin 4) (deg : Fin 5), k ≤ 73 + α.val → k ≤ 73 + v.val →
      bezoutPolyEntry bezP undo α v deg = if α = v then g deg else 0 := by
  intro α v deg hα hv
  have h1 := allBelow_spec hchk α.isLt
  rw [ite_eq_right (by omega : ¬ 73 + α.val < k)] at h1
  have h2 := allBelow_spec h1 v.isLt
  rw [ite_eq_right (by omega : ¬ 73 + v.val < k)] at h2
  have h3B := allBelow_spec h2 deg.isLt
  have h3 := beq_iff_eq.mp h3B
  rw [bezoutPolyEntry_eq_f9OfNat, h3]
  by_cases hav : α = v
  · subst hav
    simp only [beq_self_eq_true, ↓reduceIte]
    fin_cases deg <;> simp [f9OfNat_toNat]
  · have hne : (α.val == v.val) = false := beq_false_of_ne (fun h => hav (Fin.ext h))
    simp [hav, hne, f9OfNat_zero]

def augBezoutPolyCode (augBezP : Nat → Nat × Nat) (undo : Nat → Nat) (α v deg : Nat) : Nat :=
  match deg with
  | 0 => bezoutDotCode augBezP undo α v
  | 1 => f9Add (bezoutDotCode augBezP undo (8 + α) v) (bezoutDotCode augBezP undo (4 + α) v)
  | 2 => bezoutDotCode augBezP undo (12 + α) v
  | _ => 0

private theorem augBezoutDot_eq_f9OfNat (augBezP : Nat → Nat × Nat) (undo : Nat → Nat)
    (rowIdx : Fin 16) (v : Fin 4) :
    augBezoutDot augBezP undo rowIdx v = f9OfNat (bezoutDotCode augBezP undo rowIdx.val v.val) := by
  unfold augBezoutDot bezoutDotCode
  refine f9OfNat_sumRange_fin (by omega) _ _ fun r => ?_
  have hv := v.isLt
  rw [cached, read_unpackRow_eq_f9OfNat, fastEntry_eq (undo r.val) (73 + v.val) (by omega)]
  change f9OfNat _ * f9OfNat _ = _
  exact f9OfNat_mul _ _

private theorem augBezoutPolyEntry_eq_f9OfNat (augBezP : Nat → Nat × Nat) (undo : Nat → Nat)
    (α v : Fin 4) (deg : Fin 5) :
    augBezoutPolyEntry augBezP undo α v deg =
      f9OfNat (augBezoutPolyCode augBezP undo α.val v.val deg.val) := by
  fin_cases deg <;>
    simp only [augBezoutPolyEntry, augBezoutPolyCode, augBezoutDot_eq_f9OfNat,
      f9OfNat_add, f9OfNat_zero]

def checkAugDiag (augBezP : Nat → Nat × Nat) (undo : Nat → Nat) (k : Nat)
    (g0 g1 g2 g3 g4 : Nat) : Bool :=
  allBelow (fun α => if 73 + α < k then true else
    allBelow (fun v => if 73 + v < k then true else
      allBelow (fun deg =>
        let expect := if α == v then
          (match deg with | 0 => g0 | 1 => g1 | 2 => g2 | 3 => g3 | _ => g4)
          else 0
        augBezoutPolyCode augBezP undo α v deg == expect) 5) 3) 3

theorem aug_diag_of_check (augBezP : Nat → Nat × Nat) (undo : Nat → Nat) (k : Nat)
    (g : Fin 5 → F9)
    (hchk : checkAugDiag augBezP undo k
      (f9ToNat (g 0)) (f9ToNat (g 1)) (f9ToNat (g 2)) (f9ToNat (g 3)) (f9ToNat (g 4)) = true) :
    ∀ (α v : Fin 4) (deg : Fin 5),
      k ≤ 73 + α.val → α.val < 3 → k ≤ 73 + v.val → v.val < 3 →
        augBezoutPolyEntry augBezP undo α v deg = if α = v then g deg else 0 := by
  intro α v deg hα hα3 hv hv3
  have h1 := allBelow_spec hchk hα3
  rw [ite_eq_right (by omega : ¬ 73 + α.val < k)] at h1
  have h2 := allBelow_spec h1 hv3
  rw [ite_eq_right (by omega : ¬ 73 + v.val < k)] at h2
  have h3B := allBelow_spec h2 deg.isLt
  have h3 := beq_iff_eq.mp h3B
  rw [augBezoutPolyEntry_eq_f9OfNat, h3]
  by_cases hav : α = v
  · subst hav
    simp only [beq_self_eq_true, ↓reduceIte]
    fin_cases deg <;> simp [f9OfNat_toNat]
  · have hne : (α.val == v.val) = false := beq_false_of_ne (fun h => hav (Fin.ext h))
    simp [hav, hne, f9OfNat_zero]

def nrcMulVecCode (u : Nat) (undo : Nat → Nat) (m : Nat) : GlynnPacked.NatRow :=
  GlynnPacked.productWRange m210
    (fun j => (u / 9 ^ j) % 9)
    (fun j =>
      GlynnPacked.productWRange m210
        (fun r => fastEntry (undo r) m)
        (fun r =>
          let w := nrcPencilTransposeWord j r
          (w, w / GlynnSplitWords.pow2Fast 210, w / GlynnSplitWords.pow2Fast 420,
            w / GlynnSplitWords.pow2Fast 630)) 0 77) 0 5

private theorem nrcMulVecCode_eq (u : Nat) (undo : Nat → Nat) (m : Fin 77) :
    GlynnPacked.ofNatRow 210 (nrcMulVecCode u undo m.val) =
      nrcMulVecPacked (GlynnOrbitTable.decode u) (invCol undo m) := by
  dsimp only [nrcMulVecCode, nrcMulVecPacked]
  rw [m210_eq]
  refine GlynnPacked.ofNatRow_productWRange (by omega) _ _ (fun j => ?_) _ _ (fun j => ?_)
  · simp only [GlynnOrbitTable.decode, tailLabel, digit, show ¬ 5 + j.val < 5 by omega, ↓reduceIte,
      Nat.add_sub_cancel_left, fin9ToF9_eq_f9OfNat, Fin.val_ofNat]
  · refine (GlynnPacked.ofNatRow_productWRange (by omega) _ _ (fun r => by
        rw [fastEntry_eq (undo r.val) m.val m.isLt]; rfl) _ _ (fun r => ?_)).symm
    simp only [nrcPencilTranspose, nrcUnpackRow210, GlynnPacked.ofNatRow,
      GlynnSplitWords.pow2Fast_eq 210 (by omega),
      GlynnSplitWords.pow2Fast_eq 420 (by omega),
      GlynnSplitWords.pow2Fast_eq 630 (by omega),
      Nat.shiftRight_eq_div_pow]

def checkSyzConst (u v : Nat) (undo : Nat → Nat) (quadCon : Nat) : Bool :=
  let lhs := nrcMulVecCode u undo 76
  let rv := nrcMulVecCode v undo 75
  GlynnPacked.eqRowW m210 lhs (GlynnPacked.scaleW m210 quadCon rv)

theorem syz_const_of_check (u v : Nat) (undo : Nat → Nat) (quadCon : F9)
    (hchk : checkSyzConst u v undo (f9ToNat quadCon) = true) :
    nrcMulVecPacked (GlynnOrbitTable.decode u) (invCol undo 76) =
      GlynnPacked.scale quadCon (nrcMulVecPacked (GlynnOrbitTable.decode v) (invCol undo 75)) := by
  dsimp only [checkSyzConst] at hchk
  rw [m210_eq] at hchk
  rw [← nrcMulVecCode_eq u undo 76, ← nrcMulVecCode_eq v undo 75, ← f9OfNat_toNat quadCon,
    ← GlynnPacked.ofNatRow_scaleW]
  exact GlynnPacked.ofNatRow_eq_of_eqRowW _ _ hchk

def checkSyzLin (u v : Nat) (undo : Nat → Nat) (quadLin : Nat) : Bool :=
  let lu := nrcMulVecCode u undo 75
  let lv := nrcMulVecCode v undo 76
  let rv := nrcMulVecCode v undo 75
  GlynnPacked.eqRowW m210 (GlynnPacked.addRowW m210 lu lv) (GlynnPacked.scaleW m210 quadLin rv)

theorem syz_lin_of_check (u v : Nat) (undo : Nat → Nat) (quadLin : F9)
    (hchk : checkSyzLin u v undo (f9ToNat quadLin) = true) :
    GlynnPacked.add (nrcMulVecPacked (GlynnOrbitTable.decode u) (invCol undo 75))
        (nrcMulVecPacked (GlynnOrbitTable.decode v) (invCol undo 76)) =
      GlynnPacked.scale quadLin (nrcMulVecPacked (GlynnOrbitTable.decode v) (invCol undo 75)) := by
  dsimp only [checkSyzLin] at hchk
  rw [m210_eq] at hchk
  rw [← nrcMulVecCode_eq u undo 75, ← nrcMulVecCode_eq v undo 76, ← nrcMulVecCode_eq v undo 75,
    ← GlynnPacked.ofNatRow_addRowW, ← f9OfNat_toNat quadLin, ← GlynnPacked.ofNatRow_scaleW]
  exact GlynnPacked.ofNatRow_eq_of_eqRowW _ _ hchk

def decodeCode (n p : Nat) : Nat :=
  if p < 5 then 0 else (n / 9 ^ (p - 5)) % 9

private theorem decode_eq_f9OfNat (n : Nat) (p : Fin 10) :
    GlynnOrbitTable.decode n p = f9OfNat (decodeCode n p.val) := by
  unfold GlynnOrbitTable.decode decodeCode
  by_cases hp : p.val < 5
  · simp [hp, f9OfNat_zero]
  · simp [hp, digit, fin9ToF9_eq_f9OfNat]

def lineResidualCode (n d p : Nat) : Nat :=
  f9Sub (decodeCode n p)
    (f9SumAux (fun i =>
      f9Mul (weightsCode d p i) (decodeCode n (GlynnMinorData.label (5 * d + i) % 10))) 5)

private theorem lineResidual_decode_eq_f9OfNat (n : Nat) (d : Fin 252) (p : Fin 10) :
    lineResidual (GlynnOrbitTable.decode n) d p = f9OfNat (lineResidualCode n d.val p.val) := by
  unfold lineResidual lineResidualCode
  rw [decode_eq_f9OfNat n p]
  have hsum : (∑ i : Fin 5, weights d p i * GlynnOrbitTable.decode n (label d i)) =
      f9OfNat (f9SumAux (fun i =>
        f9Mul (weightsCode d.val p.val i) (decodeCode n (GlynnMinorData.label (5 * d.val + i) % 10))) 5) := by
    refine f9OfNat_sum_fin _ _ fun i => ?_
    rw [weights_eq_f9OfNat, decode_eq_f9OfNat, f9OfNat_mul]
    rfl
  rw [hsum, f9OfNat_sub]

def basisSyzygyCode (undo : Nat → Nat) (m col : Nat) : Nat :=
  let r1 := GlynnPackedBasisData.rowOne m
  let r2 := GlynnPackedBasisData.rowTwo m
  f9SumRangeAux (fun r =>
    let b := if fastTestBit r1 r then 1 else if fastTestBit r2 r then 2 else 0
    f9Mul b (fastEntry (undo r) col)) 7 0 77

private theorem basisSyzygy_eq_f9OfNat (undo : Nat → Nat) (m : Fin 21) (col : Fin 77) :
    (∑ r : Fin 77, basisEntry ⟨m.val, by omega⟩ r * invCol undo col r) =
      f9OfNat (basisSyzygyCode undo m.val col.val) := by
  unfold basisSyzygyCode
  refine f9OfNat_sumRange_fin (by omega) _ _ fun r => ?_
  have hr := r.isLt
  have hb : basisEntry ⟨m.val, by omega⟩ r =
      f9OfNat (if fastTestBit (GlynnPackedBasisData.rowOne m.val) r.val then 1
        else if fastTestBit (GlynnPackedBasisData.rowTwo m.val) r.val then 2 else 0) := by
    rw [fastTestBit_eq _ r.val (by omega), fastTestBit_eq _ r.val (by omega),
      ← read_basis ⟨m.val, by omega⟩ r]
    unfold GlynnPacked.read GlynnPacked.trit packedBasis f9OfNat
    simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit_mod_two_pow,
      hr, decide_true, Bool.true_and]
    have hz : (BitVec.toNat (0 : BitVec 77)).testBit r.val = false := by simp
    simp only [hz]
    cases (GlynnPackedBasisData.rowOne m.val).testBit r.val <;>
      cases (GlynnPackedBasisData.rowTwo m.val).testBit r.val <;> decide
  rw [hb, fastEntry_eq (undo r.val) col.val col.isLt]
  change f9OfNat _ * f9OfNat _ = _
  exact f9OfNat_mul _ _

private theorem f9Add_lt_nine (a b : Nat) : f9Add a b < 9 := by unfold f9Add; omega
private theorem f9Mul_lt_nine (a b : Nat) : f9Mul a b < 9 := by unfold f9Mul; dsimp only; omega

private theorem quadSB_pack_digits {t0 t1 t2 t3 : Nat}
    (h0 : t0 < 9) (h1 : t1 < 9) (h2 : t2 < 9) (h3 : t3 < 9) :
    let p := t0 + 9 * (t1 + 9 * (t2 + 9 * t3))
    p % 9 = t0 ∧ (p / 9) % 9 = t1 ∧ (p / 81) % 9 = t2 ∧ (p / 729) % 9 = t3 := by
  dsimp only; omega

def quadSBLeaf (u v : Nat) (undo : Nat → Nat) (pairLabel m : Nat) : Nat :=
  let sc := basisSyzygyCode undo m 76
  let sl := basisSyzygyCode undo m 75
  let fo := lineResidualCode u m 3
  let fd := lineResidualCode v m 3
  let so := lineResidualCode u m pairLabel
  let sd := lineResidualCode v m pairLabel
  let qc := f9Mul fo so
  let ql := f9Add (f9Mul fo sd) (f9Mul fd so)
  let qs := f9Mul fd sd
  let t0 := f9Mul sc qc
  let t1 := f9Add (f9Mul sc ql) (f9Mul sl qc)
  let t2 := f9Add (f9Mul sc qs) (f9Mul sl ql)
  let t3 := f9Mul sl qs
  t0 + 9 * (t1 + 9 * (t2 + 9 * t3))

private theorem quadSBLeaf_digits (u v : Nat) (undo : Nat → Nat) (pairLabel m : Nat) :
    let sc := basisSyzygyCode undo m 76
    let sl := basisSyzygyCode undo m 75
    let fo := lineResidualCode u m 3
    let fd := lineResidualCode v m 3
    let so := lineResidualCode u m pairLabel
    let sd := lineResidualCode v m pairLabel
    let qc := f9Mul fo so
    let ql := f9Add (f9Mul fo sd) (f9Mul fd so)
    let qs := f9Mul fd sd
    let p := quadSBLeaf u v undo pairLabel m
    p % 9 = f9Mul sc qc ∧
    (p / 9) % 9 = f9Add (f9Mul sc ql) (f9Mul sl qc) ∧
    (p / 81) % 9 = f9Add (f9Mul sc qs) (f9Mul sl ql) ∧
    (p / 729) % 9 = f9Mul sl qs :=
  quadSB_pack_digits (f9Mul_lt_nine _ _) (f9Add_lt_nine _ _) (f9Add_lt_nine _ _) (f9Mul_lt_nine _ _)

def quadSBAdd (a b : Nat) : Nat :=
  let c0 := f9Add (a % 9) (b % 9)
  let c1 := f9Add ((a / 9) % 9) ((b / 9) % 9)
  let c2 := f9Add ((a / 81) % 9) ((b / 81) % 9)
  let c3 := f9Add ((a / 729) % 9) ((b / 729) % 9)
  c0 + 9 * (c1 + 9 * (c2 + 9 * c3))

private theorem quadSBAdd_digits (a b : Nat) :
    let p := quadSBAdd a b
    p % 9 = f9Add (a % 9) (b % 9) ∧
    (p / 9) % 9 = f9Add ((a / 9) % 9) ((b / 9) % 9) ∧
    (p / 81) % 9 = f9Add ((a / 81) % 9) ((b / 81) % 9) ∧
    (p / 729) % 9 = f9Add ((a / 729) % 9) ((b / 729) % 9) :=
  quadSB_pack_digits (f9Add_lt_nine _ _) (f9Add_lt_nine _ _) (f9Add_lt_nine _ _) (f9Add_lt_nine _ _)

def quadSBRangeAux (u v : Nat) (undo : Nat → Nat) (pairLabel : Nat) :
    Nat → Nat → Nat → Nat
  | 0, lo, len => if len == 0 then 0 else quadSBLeaf u v undo pairLabel lo
  | fuel + 1, lo, len =>
    if len == 0 then 0
    else if len == 1 then quadSBLeaf u v undo pairLabel lo
    else
      let h := len / 2
      quadSBAdd
        (quadSBRangeAux u v undo pairLabel fuel lo h)
        (quadSBRangeAux u v undo pairLabel fuel (lo + h) (len - h))

private theorem quadSBRangeAux_spec (u v : Nat) (undo : Nat → Nat) (pairLabel : Nat)
    (g0 g1 g2 g3 : Nat → F9)
    (hleaf : ∀ m, m < 21 →
      let p := quadSBLeaf u v undo pairLabel m
      f9OfNat (p % 9) = g0 m ∧
      f9OfNat ((p / 9) % 9) = g1 m ∧
      f9OfNat ((p / 81) % 9) = g2 m ∧
      f9OfNat ((p / 729) % 9) = g3 m) :
    ∀ fuel lo len, len ≤ 2 ^ fuel → lo + len ≤ 21 →
      let p := quadSBRangeAux u v undo pairLabel fuel lo len
      f9OfNat (p % 9) = ∑ j ∈ Finset.Ico lo (lo + len), g0 j ∧
      f9OfNat ((p / 9) % 9) = ∑ j ∈ Finset.Ico lo (lo + len), g1 j ∧
      f9OfNat ((p / 81) % 9) = ∑ j ∈ Finset.Ico lo (lo + len), g2 j ∧
      f9OfNat ((p / 729) % 9) = ∑ j ∈ Finset.Ico lo (lo + len), g3 j := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo len hlen hbound
    unfold quadSBRangeAux
    by_cases h0 : len = 0
    · subst h0; simp [f9OfNat_zero]
    · have h1 : len = 1 := by omega
      subst h1
      have hne0 : ((1 : Nat) == 0) = false := rfl
      simp only [hne0, Bool.false_eq_true, ↓reduceIte, Nat.Ico_succ_singleton, Finset.sum_singleton]
      exact hleaf lo (by omega)
  | succ fuel ih =>
    intro lo len hlen hbound
    unfold quadSBRangeAux
    by_cases h0 : len = 0
    · subst h0; simp [f9OfNat_zero]
    · by_cases h1 : len = 1
      · subst h1
        have hne0 : ((1 : Nat) == 0) = false := rfl
        have heq1 : ((1 : Nat) == 1) = true := rfl
        simp only [hne0, heq1, Bool.false_eq_true, ↓reduceIte, Nat.Ico_succ_singleton, Finset.sum_singleton]
        exact hleaf lo (by omega)
      · have hne0 : (len == 0) = false := beq_false_of_ne h0
        have hne1 : (len == 1) = false := beq_false_of_ne h1
        simp only [hne0, hne1, Bool.false_eq_true, ↓reduceIte]
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        obtain ⟨a0, a1, a2, a3⟩ := ih lo (len / 2) (by omega) (by omega)
        obtain ⟨b0, b1, b2, b3⟩ := ih (lo + len / 2) (len - len / 2) (by omega) (by omega)
        obtain ⟨d0, d1, d2, d3⟩ := quadSBAdd_digits
          (quadSBRangeAux u v undo pairLabel fuel lo (len / 2))
          (quadSBRangeAux u v undo pairLabel fuel (lo + len / 2) (len - len / 2))
        rw [d0, d1, d2, d3, ← f9OfNat_add, ← f9OfNat_add, ← f9OfNat_add, ← f9OfNat_add,
          a0, a1, a2, a3, b0, b1, b2, b3,
          show lo + len / 2 + (len - len / 2) = lo + len by omega]
        exact ⟨Finset.sum_Ico_consecutive _ (by omega) (by omega),
          Finset.sum_Ico_consecutive _ (by omega) (by omega),
          Finset.sum_Ico_consecutive _ (by omega) (by omega),
          Finset.sum_Ico_consecutive _ (by omega) (by omega)⟩

private theorem sb_sum_eq_two_mul (f : Fin 21 → F9) :
    (∑ i : Fin 7, ∑ j : Fin 6, f (sbIdx21 i j)) = (2 : F9) * ∑ m : Fin 21, f m := by
  have hfib : ∀ m : Fin 21,
      (univ.filter (fun p : Fin 7 × Fin 6 => sbIdx21 p.1 p.2 = m)).card = 2 := by
    decide
  rw [← Fintype.sum_prod_type', mul_sum]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : Fin 7 × Fin 6 => sbIdx21 p.1 p.2)
    (t := (univ : Finset (Fin 21))) (fun _ _ => mem_univ _)]
  refine sum_congr rfl fun m _ => ?_
  calc
    (∑ p ∈ univ.filter (fun p : Fin 7 × Fin 6 => sbIdx21 p.1 p.2 = m), f (sbIdx21 p.1 p.2))
      = ∑ p ∈ univ.filter (fun p : Fin 7 × Fin 6 => sbIdx21 p.1 p.2 = m), f m :=
        sum_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
    _ = ((univ.filter (fun p : Fin 7 × Fin 6 => sbIdx21 p.1 p.2 = m)).card : F9) * f m := by
        rw [sum_const, nsmul_eq_mul]
    _ = (2 : F9) * f m := by rw [hfib m]; norm_cast

def checkSecondBoundaryNz (u v : Nat) (undo : Nat → Nat) (pairLabel quadLin quadCon : Nat) : Bool :=
  let p := quadSBRangeAux u v undo pairLabel 5 0 21
  remModQuadNz (f9Mul 2 (p % 9)) (f9Mul 2 ((p / 9) % 9))
    (f9Mul 2 ((p / 81) % 9)) (f9Mul 2 ((p / 729) % 9)) 0 quadLin quadCon

theorem second_boundary_nz_of_check (u v : Nat) (undo : Nat → Nat)
    (pairLabel : Fin 10) (quadLin quadCon : F9)
    (hchk : checkSecondBoundaryNz u v undo pairLabel.val (f9ToNat quadLin) (f9ToNat quadCon) = true) :
    remModQuad (quadSecondBoundaryPoly u v undo pairLabel) quadLin quadCon ≠ (0, 0) := by
  let syzygyConst : Fin 21 → F9 := fun m =>
    ∑ r : Fin 77, basisEntry ⟨m.val, by omega⟩ r * invCol undo 76 r
  let syzygyLinear : Fin 21 → F9 := fun m =>
    ∑ r : Fin 77, basisEntry ⟨m.val, by omega⟩ r * invCol undo 75 r
  let firstOrigin : Fin 21 → F9 := fun m => lineResidual (GlynnOrbitTable.decode u) ⟨m.val, by omega⟩ 3
  let firstDir : Fin 21 → F9 := fun m => lineResidual (GlynnOrbitTable.decode v) ⟨m.val, by omega⟩ 3
  let secondOrigin : Fin 21 → F9 := fun m => lineResidual (GlynnOrbitTable.decode u) ⟨m.val, by omega⟩ pairLabel
  let secondDir : Fin 21 → F9 := fun m => lineResidual (GlynnOrbitTable.decode v) ⟨m.val, by omega⟩ pairLabel
  let quadConstTerm : Fin 21 → F9 := fun m => firstOrigin m * secondOrigin m
  let quadLinTerm : Fin 21 → F9 := fun m => firstOrigin m * secondDir m + firstDir m * secondOrigin m
  let quadSqTerm : Fin 21 → F9 := fun m => firstDir m * secondDir m
  let g0 : Nat → F9 := fun m => if h : m < 21 then syzygyConst ⟨m, h⟩ * quadConstTerm ⟨m, h⟩ else 0
  let g1 : Nat → F9 := fun m => if h : m < 21 then
    syzygyConst ⟨m, h⟩ * quadLinTerm ⟨m, h⟩ + syzygyLinear ⟨m, h⟩ * quadConstTerm ⟨m, h⟩ else 0
  let g2 : Nat → F9 := fun m => if h : m < 21 then
    syzygyConst ⟨m, h⟩ * quadSqTerm ⟨m, h⟩ + syzygyLinear ⟨m, h⟩ * quadLinTerm ⟨m, h⟩ else 0
  let g3 : Nat → F9 := fun m => if h : m < 21 then syzygyLinear ⟨m, h⟩ * quadSqTerm ⟨m, h⟩ else 0
  have hleaf : ∀ m, m < 21 →
      let p := quadSBLeaf u v undo pairLabel.val m
      f9OfNat (p % 9) = g0 m ∧
      f9OfNat ((p / 9) % 9) = g1 m ∧
      f9OfNat ((p / 81) % 9) = g2 m ∧
      f9OfNat ((p / 729) % 9) = g3 m := by
    intro m hm
    let fm : Fin 21 := ⟨m, hm⟩
    have hsc : syzygyConst fm = f9OfNat (basisSyzygyCode undo m 76) := basisSyzygy_eq_f9OfNat undo fm 76
    have hsl : syzygyLinear fm = f9OfNat (basisSyzygyCode undo m 75) := basisSyzygy_eq_f9OfNat undo fm 75
    have hfo : firstOrigin fm = f9OfNat (lineResidualCode u m 3) :=
      lineResidual_decode_eq_f9OfNat u ⟨m, by omega⟩ 3
    have hfd : firstDir fm = f9OfNat (lineResidualCode v m 3) :=
      lineResidual_decode_eq_f9OfNat v ⟨m, by omega⟩ 3
    have hso : secondOrigin fm = f9OfNat (lineResidualCode u m pairLabel.val) :=
      lineResidual_decode_eq_f9OfNat u ⟨m, by omega⟩ pairLabel
    have hsd : secondDir fm = f9OfNat (lineResidualCode v m pairLabel.val) :=
      lineResidual_decode_eq_f9OfNat v ⟨m, by omega⟩ pairLabel
    obtain ⟨d0, d1, d2, d3⟩ := quadSBLeaf_digits u v undo pairLabel.val m
    dsimp only [g0, g1, g2, g3, quadConstTerm, quadLinTerm, quadSqTerm]
    rw [d0, d1, d2, d3]
    simp only [hm, ↓reduceDIte]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hsc, hfo, hso, f9OfNat_mul, f9OfNat_mul]
    · rw [hsc, hsl, hfo, hfd, hso, hsd,
        f9OfNat_mul, f9OfNat_mul, f9OfNat_add, f9OfNat_mul, f9OfNat_mul, f9OfNat_mul, f9OfNat_add]
    · rw [hsc, hsl, hfo, hfd, hso, hsd,
        f9OfNat_mul, f9OfNat_mul, f9OfNat_mul, f9OfNat_mul, f9OfNat_add, f9OfNat_mul, f9OfNat_add]
    · rw [hsl, hfd, hsd, f9OfNat_mul, f9OfNat_mul]
  obtain ⟨r0, r1, r2, r3⟩ := quadSBRangeAux_spec u v undo pairLabel.val g0 g1 g2 g3 hleaf 5 0 21 (by omega) (by omega)
  have hsum_eq (f : Fin 21 → F9) :
      (∑ j ∈ Finset.Ico 0 (0 + 21), if h : j < 21 then f ⟨j, h⟩ else 0) = ∑ m : Fin 21, f m := by
    rw [Nat.zero_add, Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
    exact Finset.sum_congr rfl fun m _ => by simp [m.isLt]
  have h0 : (∑ m : Fin 21, syzygyConst m * quadConstTerm m) =
      f9OfNat (quadSBRangeAux u v undo pairLabel.val 5 0 21 % 9) :=
    (r0.trans (hsum_eq (fun m => syzygyConst m * quadConstTerm m))).symm
  have h1 : (∑ m : Fin 21, (syzygyConst m * quadLinTerm m + syzygyLinear m * quadConstTerm m)) =
      f9OfNat ((quadSBRangeAux u v undo pairLabel.val 5 0 21 / 9) % 9) :=
    (r1.trans (hsum_eq (fun m => syzygyConst m * quadLinTerm m + syzygyLinear m * quadConstTerm m))).symm
  have h2 : (∑ m : Fin 21, (syzygyConst m * quadSqTerm m + syzygyLinear m * quadLinTerm m)) =
      f9OfNat ((quadSBRangeAux u v undo pairLabel.val 5 0 21 / 81) % 9) :=
    (r2.trans (hsum_eq (fun m => syzygyConst m * quadSqTerm m + syzygyLinear m * quadLinTerm m))).symm
  have h3 : (∑ m : Fin 21, syzygyLinear m * quadSqTerm m) =
      f9OfNat ((quadSBRangeAux u v undo pairLabel.val 5 0 21 / 729) % 9) :=
    (r3.trans (hsum_eq (fun m => syzygyLinear m * quadSqTerm m))).symm
  have htwo : (2 : F9) = f9OfNat 2 := by decide
  refine remModQuad_ne_zero_of_check (quadSecondBoundaryPoly u v undo pairLabel) _ _ _ _ 0
    ?_ ?_ ?_ ?_ rfl quadLin quadCon hchk
  · change (∑ i : Fin 7, ∑ j : Fin 6, syzygyConst (sbIdx21 i j) * quadConstTerm (sbIdx21 i j)) = _
    rw [sb_sum_eq_two_mul (fun m => syzygyConst m * quadConstTerm m), h0, htwo, f9OfNat_mul]
  · change (∑ i : Fin 7, ∑ j : Fin 6, (syzygyConst (sbIdx21 i j) * quadLinTerm (sbIdx21 i j) +
      syzygyLinear (sbIdx21 i j) * quadConstTerm (sbIdx21 i j))) = _
    rw [sb_sum_eq_two_mul (fun m => syzygyConst m * quadLinTerm m + syzygyLinear m * quadConstTerm m),
      h1, htwo, f9OfNat_mul]
  · change (∑ i : Fin 7, ∑ j : Fin 6, (syzygyConst (sbIdx21 i j) * quadSqTerm (sbIdx21 i j) +
      syzygyLinear (sbIdx21 i j) * quadLinTerm (sbIdx21 i j))) = _
    rw [sb_sum_eq_two_mul (fun m => syzygyConst m * quadSqTerm m + syzygyLinear m * quadLinTerm m),
      h2, htwo, f9OfNat_mul]
  · change (∑ i : Fin 7, ∑ j : Fin 6, syzygyLinear (sbIdx21 i j) * quadSqTerm (sbIdx21 i j)) = _
    rw [sb_sum_eq_two_mul (fun m => syzygyLinear m * quadSqTerm m), h3, htwo, f9OfNat_mul]

theorem NrcBaseBlockCert.of_check {a b q : Nat → Nat × Nat} {p undo l r : Nat → Nat}
    {k : Nat} {bez : Nat → Nat} {bezP : Nat → Nat × Nat}
    {va vb : Fin 210 → Row 77}
    (ha : ∀ s : Fin 210, wide a s.val = GlynnFast.encode (va s))
    (hb : ∀ s : Fin 210, wide b s.val = GlynnFast.encode (vb s))
    (hq : ∀ j : Fin 77, wide q j.val = GlynnFast.encode (cached q j))
    (hbezEnc : GlynnSplitInputs.checkWideBlocks bezP 4 = true)
    (hl : GlynnSplitInputs.checkRowsRange 210 p a l (wide q) 0 77 = true)
    (hr : GlynnSplitInputs.checkRowsRange 210 p b r (wide q) 0 77 = true)
    (hi : GlynnSplitInputs.checkRowsRange 77 undo q (fun _ => 1) (fun j => GlynnSplitWords.pow2Fast (12 * j)) 0 77 = true)
    (hnz : GlynnSplitInputs.checkNonzeroRange l r k = true)
    (hrk : 73 ≤ k)
    (hbl : GlynnSplitInputs.checkRowsRange 210 bez a (fun _ => 1) (wide bezP) 0 16 = true)
    (hbr : GlynnSplitInputs.checkRowsRange 210 bez b (fun _ => 1) (fun j => wide bezP (16 + j)) 0 16 = true) :
    NrcBaseBlockCert a b q p undo l r k bez bezP := by
  have hbe : ∀ j : Fin 32, wide bezP j.val = GlynnFast.encode (cached bezP j) :=
    GlynnSplitInputs.wide_eq_of_checkWideBlocks bezP hbezEnc
  exact {
    basis_enc := hq
    bez_enc := hbe
    left_eq := fun j => GlynnSplitInputs.checkRowsRange_sound (by omega) p a
      (fun s => ⟨va s, ha s⟩) l (wide q) 0 77
      (fun m _ hm => ⟨cached q ⟨m, hm⟩, hq ⟨m, hm⟩⟩) hl j.val (Nat.zero_le _) j.isLt
    right_eq := fun j => GlynnSplitInputs.checkRowsRange_sound (by omega) p b
      (fun s => ⟨vb s, hb s⟩) r (wide q) 0 77
      (fun m _ hm => ⟨cached q ⟨m, hm⟩, hq ⟨m, hm⟩⟩) hr j.val (Nat.zero_le _) j.isLt
    inverse_eq := fun j => by
      have h := GlynnSplitInputs.checkRowsRange_sound (by omega) undo q
        (fun m => ⟨cached q m, hq m⟩) (fun _ => 1) (fun m => GlynnSplitWords.pow2Fast (12 * m)) 0 77
        (fun m _ hm => ⟨GlynnBoundary.packedUnit ⟨m, hm⟩, by
          rw [GlynnSplitWords.pow2Fast_eq (12 * m) (by omega),
            ← GlynnFast.unitWord_eq_encode ⟨m, hm⟩, GlynnFast.unitWord, Nat.shiftLeft_eq, Nat.one_mul]⟩)
        hi j.val (Nat.zero_le _) j.isLt
      have hu : GlynnSplitWords.pow2Fast (12 * j.val) = GlynnFast.unitWord j := by
        rw [GlynnSplitWords.pow2Fast_eq (12 * j.val) (by have := j.isLt; omega),
          GlynnFast.unitWord, Nat.shiftLeft_eq, Nat.one_mul]
      rwa [hu] at h
    nonzero := GlynnSplitInputs.nonzero_of_checkNonzeroRange l r k hnz
    rank_ge := hrk
    bez_left := fun j => GlynnSplitInputs.checkRowsRange_sound (by omega) bez a
      (fun s => ⟨va s, ha s⟩) (fun _ => 1) (wide bezP) 0 16
      (fun m _ hm => ⟨cached bezP ⟨m, by omega⟩, hbe ⟨m, by omega⟩⟩) hbl j.val (Nat.zero_le _) j.isLt
    bez_right := fun j => GlynnSplitInputs.checkRowsRange_sound (by omega) bez b
      (fun s => ⟨vb s, hb s⟩) (fun _ => 1) (fun m => wide bezP (16 + m)) 0 16
      (fun m _ hm => ⟨cached bezP ⟨16 + m, by omega⟩, hbe ⟨16 + m, by omega⟩⟩)
      hbr j.val (Nat.zero_le _) j.isLt
  }

theorem NrcFullRankCert.of_check {a b q : Nat → Nat × Nat} {p undo l r : Nat → Nat}
    {k : Nat} {bez : Nat → Nat} {bezP : Nat → Nat × Nat} {g : Fin 5 → F9}
    {va vb : Fin 210 → Row 77}
    (ha : ∀ s : Fin 210, wide a s.val = GlynnFast.encode (va s))
    (hb : ∀ s : Fin 210, wide b s.val = GlynnFast.encode (vb s))
    (hq : ∀ j : Fin 77, wide q j.val = GlynnFast.encode (cached q j))
    (hbezEnc : GlynnSplitInputs.checkWideBlocks bezP 4 = true)
    (hl : GlynnSplitInputs.checkRowsRange 210 p a l (wide q) 0 77 = true)
    (hr : GlynnSplitInputs.checkRowsRange 210 p b r (wide q) 0 77 = true)
    (hi : GlynnSplitInputs.checkRowsRange 77 undo q (fun _ => 1) (fun j => GlynnSplitWords.pow2Fast (12 * j)) 0 77 = true)
    (hnz : GlynnSplitInputs.checkNonzeroRange l r k = true)
    (hrk : 73 ≤ k)
    (hbl : GlynnSplitInputs.checkRowsRange 210 bez a (fun _ => 1) (wide bezP) 0 16 = true)
    (hbr : GlynnSplitInputs.checkRowsRange 210 bez b (fun _ => 1) (fun j => wide bezP (16 + j)) 0 16 = true)
    (hdiag : checkBezDiag bezP undo k (f9ToNat (g 0)) (f9ToNat (g 1)) (f9ToNat (g 2))
      (f9ToNat (g 3)) (f9ToNat (g 4)) = true)
    (hirr : checkPolyIrred (f9ToNat (g 0)) (f9ToNat (g 1)) (f9ToNat (g 2))
      (f9ToNat (g 3)) (f9ToNat (g 4)) = true) :
    NrcFullRankCert a b q p undo l r k bez bezP g where
  base := NrcBaseBlockCert.of_check ha hb hq hbezEnc hl hr hi hnz hrk hbl hbr
  bez_diag := bez_diag_of_check bezP undo k g hdiag
  poly_irred := poly_irred_of_check g hirr

theorem NrcQuadDropCert.of_base {u v : Nat} {a b q : Nat → Nat × Nat} {p undo l r : Nat → Nat}
    {k : Nat} {bez : Nat → Nat} {bezP : Nat → Nat × Nat} {g : Fin 5 → F9}
    {quadLin quadCon : F9} {augBez : Nat → Nat} {augBezP : Nat → Nat × Nat}
    {gAug : Fin 5 → F9} {pairLabel : Fin 10}
    {va vb : Fin 210 → Row 77}
    (hbase : NrcBaseBlockCert a b q p undo l r k bez bezP)
    (ha : ∀ s : Fin 210, wide a s.val = GlynnFast.encode (va s))
    (hb : ∀ s : Fin 210, wide b s.val = GlynnFast.encode (vb s))
    (hrkc : k = 74 ∨ k = 75)
    (hdiag : checkBezDiag bezP undo k (f9ToNat (g 0)) (f9ToNat (g 1)) (f9ToNat (g 2))
      (f9ToNat (g 3)) (f9ToNat (g 4)) = true)
    (honly : checkPolyOnlyQuad (f9ToNat (g 0)) (f9ToNat (g 1)) (f9ToNat (g 2))
      (f9ToNat (g 3)) (f9ToNat (g 4)) (f9ToNat quadLin) (f9ToNat quadCon) = true)
    (hsyzC : checkSyzConst u v undo (f9ToNat quadCon) = true)
    (hsyzL : checkSyzLin u v undo (f9ToNat quadLin) = true)
    (haugEnc : GlynnSplitInputs.checkWideBlocks augBezP 2 = true)
    (hal : GlynnSplitInputs.checkRowsRange 210 augBez a (fun _ => 1) (wide augBezP) 0 8 = true)
    (har : GlynnSplitInputs.checkRowsRange 210 augBez b (fun _ => 1) (fun j => wide augBezP (8 + j)) 0 8 = true)
    (haugDiag : checkAugDiag augBezP undo k (f9ToNat (gAug 0)) (f9ToNat (gAug 1)) (f9ToNat (gAug 2))
      (f9ToNat (gAug 3)) (f9ToNat (gAug 4)) = true)
    (haugIrr : checkPolyIrred (f9ToNat (gAug 0)) (f9ToNat (gAug 1)) (f9ToNat (gAug 2))
      (f9ToNat (gAug 3)) (f9ToNat (gAug 4)) = true)
    (hpair : pairLabel = 4 ∨ pairLabel = 5)
    (hsb : checkSecondBoundaryNz u v undo pairLabel.val (f9ToNat quadLin) (f9ToNat quadCon) = true) :
    NrcQuadDropCert u v a b q p undo l r k bez bezP g quadLin quadCon augBez augBezP gAug pairLabel := by
  have hae : ∀ j : Fin 16, wide augBezP j.val = GlynnFast.encode (cached augBezP j) :=
    GlynnSplitInputs.wide_eq_of_checkWideBlocks augBezP haugEnc
  exact {
    base := hbase
    rank_cases := hrkc
    bez_diag := bez_diag_of_check bezP undo k g hdiag
    poly_only_quad := poly_only_quad_of_check g quadLin quadCon honly
    syz_const := syz_const_of_check u v undo quadCon hsyzC
    syz_lin := syz_lin_of_check u v undo quadLin hsyzL
    aug_enc := hae
    aug_left := fun j => GlynnSplitInputs.checkRowsRange_sound (by omega) augBez a
      (fun s => ⟨va s, ha s⟩) (fun _ => 1) (wide augBezP) 0 8
      (fun m _ hm => ⟨cached augBezP ⟨m, by omega⟩, hae ⟨m, by omega⟩⟩) hal j.val (Nat.zero_le _) j.isLt
    aug_right := fun j => GlynnSplitInputs.checkRowsRange_sound (by omega) augBez b
      (fun s => ⟨vb s, hb s⟩) (fun _ => 1) (fun m => wide augBezP (8 + m)) 0 8
      (fun m _ hm => ⟨cached augBezP ⟨8 + m, by omega⟩, hae ⟨8 + m, by omega⟩⟩)
      har j.val (Nat.zero_le _) j.isLt
    aug_diag := aug_diag_of_check augBezP undo k gAug haugDiag
    aug_irred := poly_irred_of_check gAug haugIrr
    pair_cases := hpair
    second_boundary_nz := second_boundary_nz_of_check u v undo pairLabel quadLin quadCon hsb
  }

end NrcSplitInputs
end TruthMines.FanSubfieldObstruction
