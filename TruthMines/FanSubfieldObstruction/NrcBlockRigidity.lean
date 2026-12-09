import TruthMines.FanSubfieldObstruction.GlynnFastProduct
import TruthMines.FanSubfieldObstruction.GlynnOrbitRepresentatives
import TruthMines.FanSubfieldObstruction.NrcPencilBasis
import TruthMines.FanSubfieldObstruction.NrcGaloisQuadratic
import TruthMines.FanSubfieldObstruction.NrcOrbitPaths
import TruthMines.FanSubfieldObstruction.NrcRationalApolar
import TruthMines.FanSubfieldObstruction.PuncturedColumnBoundary

/-!
# `[V₀ | W]` block-Bezout and quadratic-syzygy rigidity certificates
-/

set_option autoImplicit false

namespace TruthMines.FanSubfieldObstruction

namespace NrcSplitInputs

open Finset Matrix GlynnPacked GlynnBoundary GlynnSplitWords GlynnOrbitTable
open NrcSecant TruthMines.ArcMatrixKernelRigidity

local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def cached (table : Nat → Nat × Nat) {n : Nat} (i : Fin n) : Row 77 :=
  unpackRow (compact table i.val)

/-- Two verified encodings of `nrcMixed (decode n)` for a five-digit height code. -/
structure NrcHeightCheck (n : Nat) (a : Nat → Nat × Nat) : Prop where
  mixed_eq : ∀ s : Fin 210, cached a s = nrcChartMixed (decode n) s
  wide_eq : ∀ s : Fin 210, wide a s.val = GlynnFast.encode (cached a s)

theorem decode_frame_zero (n : Nat) (j : Fin 5) : decode n (frameIndex j) = 0 := by
  simp [decode, frameIndex, j.isLt]

theorem NrcHeightCheck.read {n : Nat} {a : Nat → Nat × Nat} (h : NrcHeightCheck n a)
    (s : Fin 210) (r : Fin 77) :
    GlynnPacked.read (cached a s) r = nrcMixed (decode n) s r := by
  rw [h.mixed_eq, read_nrcChartMixed (decode n) (decode_frame_zero n)]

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
private def sbIdx21 : Fin 7 → Fin 6 → Fin 21 :=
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
  decide +kernel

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
  let firstOrigin : Fin 21 → F9 := fun m => lineResidual (decode u) ⟨m.val, by omega⟩ 3
  let firstDir : Fin 21 → F9 := fun m => lineResidual (decode v) ⟨m.val, by omega⟩ 3
  let secondOrigin : Fin 21 → F9 := fun m => lineResidual (decode u) ⟨m.val, by omega⟩ pairLabel
  let secondDir : Fin 21 → F9 := fun m => lineResidual (decode v) ⟨m.val, by omega⟩ pairLabel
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
  syz_const : nrcMulVecPacked (decode u) (invCol undo 76) =
    GlynnPacked.scale quadCon (nrcMulVecPacked (decode v) (invCol undo 75))
  syz_lin : GlynnPacked.add (nrcMulVecPacked (decode u) (invCol undo 75))
      (nrcMulVecPacked (decode v) (invCol undo 76)) =
    GlynnPacked.scale quadLin (nrcMulVecPacked (decode v) (invCol undo 75))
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
  ∀ line : NormalChartLine, line.origin = decode u → line.direction = decode v →
    NormalRigidOnArcs line

private theorem unit_encode_77 : ∀ j : Fin 77,
    GlynnFast.unitWord j = GlynnFast.encode (packedUnit j) := by
  decide +kernel

private theorem unit_read_77 (j k : Fin 77) :
    GlynnPacked.read (packedUnit j) k = (1 : Matrix (Fin 77) (Fin 77) F9) j k := by
  rw [Matrix.one_apply]
  revert j k
  decide +kernel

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
    (hzero : (((nrcMixed (decode u)).map φ + t • (nrcMixed (decode v)).map φ).mulVec c) = 0) :
    ∃ e : Fin 4 → K,
      (∀ v0 : Fin 4, 73 + v0.val < k → e v0 = 0) ∧
      (∀ r0 : Fin 77, c r0 = ∑ v0 : Fin 4, e v0 * φ (invCol undo (tailIdx v0) r0)) := by
  let A := nrcMixed (decode u)
  let B := nrcMixed (decode v)
  let Q : Matrix (Fin 77) (Fin 77) F9 := fun m r0 => GlynnPacked.read (cached q m) r0
  let U : Matrix (Fin 77) (Fin 77) F9 := fun r0 m => invCol undo m r0
  have hUQ : U * Q = 1 := by
    apply Matrix.ext
    intro j col
    rw [Matrix.mul_apply]
    simpa only [U, Q, invCol, show GlynnFast.coeff 1 = 1 by decide, one_mul, unit_read_77] using
      GlynnFast.checked_product (by decide) (undo j.val) (wide q) (cached q)
        hb.basis_enc 1 (packedUnit j) (unit_encode_77 j ▸ hb.inverse_eq j) col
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
    (hzero : (((nrcMixed (decode u)).map φ + t • (nrcMixed (decode v)).map φ).mulVec c) = 0) :
    c = 0 := by
  let A := nrcMixed (decode u)
  let B := nrcMixed (decode v)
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
    (hzero : (((nrcMixed (decode u)).map φ + t • (nrcMixed (decode v)).map φ).mulVec c') = 0) :
    c' = 0 := by
  let A := nrcMixed (decode u)
  let B := nrcMixed (decode v)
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
  · let A := nrcMixed (decode u)
    let B := nrcMixed (decode v)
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
          φ (lineResidual (decode u) d p0) + t * φ (lineResidual (decode v) d p0) := by
      rw [height_slope_eq]
      dsimp only [NormalChartLine.eval]
      rw [ho, hd]
      have hsum :
          (∑ i : Fin 5, φ (weights d p0 i) *
            (φ (decode u (label d i)) + t * φ (decode v (label d i)))) =
          (∑ i : Fin 5, φ (weights d p0 i) * φ (decode u (label d i))) +
          t * (∑ i : Fin 5, φ (weights d p0 i) * φ (decode v (label d i))) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by
          rw [mul_add, ← mul_assoc, ← mul_assoc, mul_comm (φ (weights d p0 i)) t]
      rw [hsum]
      simp only [lineResidual, map_sub, map_sum, map_mul, mul_sub]
      abel
    have hsb_res :
        (∑ i : Fin 7, ∑ j : Fin 6,
          puncturedWeight (normalLift φ (line.eval φ t)) 0 y (row (sbIdx i j)).val *
            ((φ (lineResidual (decode u) (sbIdx i j) 3) +
                t * φ (lineResidual (decode v) (sbIdx i j) 3)) *
             (φ (lineResidual (decode u) (sbIdx i j) pairLabel) +
                t * φ (lineResidual (decode v) (sbIdx i j) pairLabel)))) = 0 := by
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
            ((φ (lineResidual (decode u) (sbIdx i j) 3) +
                t * φ (lineResidual (decode v) (sbIdx i j) 3)) *
             (φ (lineResidual (decode u) (sbIdx i j) pairLabel) +
                t * φ (lineResidual (decode v) (sbIdx i j) pairLabel)))) =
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
    (ho : line.origin = decode u) (hd : line.direction = decode v)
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

end NrcSplitInputs
end TruthMines.FanSubfieldObstruction
