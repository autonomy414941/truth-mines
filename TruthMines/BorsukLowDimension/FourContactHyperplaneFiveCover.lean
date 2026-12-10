import TruthMines.BorsukLowDimension.SimplePolytopeCert
import TruthMines.BorsukLowDimension.FourContactJungDeficit
import TruthMines.BorsukLowDimension.FourContactStripTreeCertificate

/-!
# Five-Part Hyperplane-Slab Partition of Four-Contact Configurations on `R² ∈ [93 / 250, 3 / 8]`

Combining the `S₄`-ordered Hadamard–Gram–Schmidt orthonormal frame and minimal-circumball
contact stratification of `FourContactJungDeficit` with the pure-kernel simple-polytope
certificates of `FourContactStripCertificateData` and `FourContactStripTreeCertificate`,
this module proves:

1. **`four_contact_three_eighths_five_cover`**:
   Every set `S ⊆ ℝ⁴` of diameter at most `1` admitting a four-contact configuration at the
   regular-tetrahedron ceiling `R² = 3 / 8 = 0.375` can be covered by five subsets of Euclidean
   diameter at most `√(985 / 1000) ≤ 199 / 200 < 1` (`205` top vertices and `79` cone vertices).
   Peng–Wu's v3.1.0 certificates for Theorem 5.6 give the stronger squared-diameter bound
   `0.98408851763685` at this endpoint.

2. **`four_contact_strip_93_250_five_cover`**:
   Every set `S ⊆ ℝ⁴` of diameter at most `1` admitting a four-contact configuration with
   `93 / 250 ≤ R²` (`R² ∈ [0.372, 0.375]`, extending strictly below Peng–Wu 2026 v3.1.0
   Theorem 2.1's `373 / 1000 = 0.373` four-contact lens endpoint via a 12-leaf, 60-polytope,
   8,894-vertex Hadamard–Gram–Schmidt tree) can be covered by five subsets of Euclidean diameter
   at most `√(999 / 1000) < 1`.

3. **`minimal_circumball_strip_93_250_five_cover_or_five_contacts`**:
   For every nonempty set `S ⊆ ℝ⁴` of diameter at most `1` whose minimal circumball `B̄(c₀, R)`
   satisfies `93 / 250 ≤ R² ≤ 3 / 8`, either `S` admits a five-part cover of diameter at most
   `√(999 / 1000) < 1`, or `c₀` lies in the strict interior of a full-dimensional five-vertex
   affinely independent boundary contact simplex `p : Fin 5 → closure S` (`m = 5`).
-/

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.FourContactHyperplaneFiveCover

open Set
open TruthMines.BorsukLowDimension.SimplePolytopeCert
open TruthMines.BorsukLowDimension.FourContactJungDeficit
open TruthMines.BorsukLowDimension.FourContactStripCertificate

noncomputable section

/-! ## Part I: Pure-Halfspace Five-Cell Cover and `evalFourContactCut` Soundness -/

/-- The four tetrahedral Voronoi cone functionals on `(z₀, z₁, z₂)`. -/
def tetScore (i : Fin 4) (z : R4) : ℝ :=
  match i.val with
  | 0 =>  z 0 + z 1 + z 2
  | 1 =>  z 0 - z 1 - z 2
  | 2 => -z 0 + z 1 - z 2
  | _ => -z 0 - z 1 + z 2

/-- Closed halfspace-intersection cell `cellIdx ∈ {0, 1, 2, 3, 4}` at slab height `hNum / 1000`:
cells `0..3` are the four lower tetrahedral Voronoi cones intersected with `z₃ ≤ hNum / 1000`,
and cell `4` is the upper polar cap `z₃ ≥ hNum / 1000`. -/
def InFiveCell (hNum : Nat) (cellIdx : Nat) (z : R4) : Prop :=
  if hlt : cellIdx < 4 then
    z 3 ≤ (hNum : ℝ) / 1000 ∧ ∀ j : Fin 4, tetScore j z ≤ tetScore ⟨cellIdx, hlt⟩ z
  else
    (hNum : ℝ) / 1000 ≤ z 3

/-- Every point `z ∈ ℝ⁴` belongs to at least one of the five closed pure-halfspace cells. -/
theorem five_cell_cover (hNum : Nat) (z : R4) :
    ∃ k : Fin 5, InFiveCell hNum k.val z := by
  by_cases hz3 : (hNum : ℝ) / 1000 ≤ z 3
  · refine ⟨⟨4, by decide⟩, ?_⟩
    simp [InFiveCell, hz3]
  · obtain ⟨k, hk⟩ := affine_argmax_cover (by decide : 0 < 4) tetScore z
    refine ⟨⟨k.val, lt_trans k.isLt (by decide)⟩, ?_⟩
    simp [InFiveCell, k.isLt, le_of_not_ge hz3, hk]

/-- Structural cell-compatibility predicate for `FourContactCut`. -/
def cutValidForCell (cellIdx : Nat) : FourContactCut → Bool
  | .box _ _ _ _ => true
  | .slabTop _ _ => decide (4 ≤ cellIdx)
  | .slabUpper _ _ => decide (cellIdx < 4)
  | .slabLower _ _ => true
  | .coneWall _ _ _ => decide (cellIdx < 4)
  | .sphere _ _ _ _ _ _ => true
  | .contact i _ _ _ _ _ _ => decide (i < 4)

lemma mul_le_dirProdZ {w l u : Int} {t : ℝ}
    (hl : (l : ℝ) ≤ t) (hu : t ≤ (u : ℝ)) :
    (w : ℝ) * t ≤ (dirProdZ w l u : ℝ) := by
  cases w with
  | ofNat n =>
      dsimp [dirProdZ]
      push_cast
      exact mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)
  | negSucc n =>
      dsimp [dirProdZ]
      have hneg : (Int.negSucc n : ℝ) ≤ 0 := by
        exact_mod_cast Int.le_of_lt (Int.negSucc_lt_zero n)
      have hmul := mul_le_mul_of_nonpos_left hl hneg
      simpa only [Int.cast_mul] using hmul

lemma relaxHS_holds {h : HalfspaceZ} {z : R4} (hh : h.holds z) (multMinus1 bump : Nat) :
    (relaxHS h multMinus1 bump).holds z := by
  simp only [HalfspaceZ.holds, HalfspaceZ.normalR, dotR, relaxHS,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at hh ⊢
  push_cast
  have hm_nn : (0 : ℝ) ≤ (multMinus1 : ℝ) + 1 := by positivity
  have hb_nn : (0 : ℝ) ≤ (bump : ℝ) := Nat.cast_nonneg bump
  have hmul := mul_le_mul_of_nonneg_right hh hm_nn
  linarith

/-- Geometric hypotheses on `(z, qz)` ensuring all valid `FourContactCut` halfspaces for cell
`cellIdx` hold at `z`. -/
structure InCellGeo (r2Num hNum : Nat) (lo3 hi3 : ContactBox3Z) (cellIdx : Nat)
    (qz : Fin 4 → R4) (z : R4) : Prop where
  r2_le : r2Num ≤ 10000
  norm_sq_le : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≤ (r2Num : ℝ) / 10000
  z3_lower : -(1 / 2 : ℝ) ≤ z 3
  in_cell : InFiveCell hNum cellIdx z
  contact_z3 : ∀ i : Fin 4, qz i 3 = 0
  contact_dist : ∀ i : Fin 4, distSqG (fun _ => 1) z (qz i) ≤ 1
  contact_box : ∀ i : Fin 4,
    ((lo3.get i.val).x : ℝ) / 10000 ≤ qz i 0 ∧ qz i 0 ≤ ((hi3.get i.val).x : ℝ) / 10000 ∧
    ((lo3.get i.val).y : ℝ) / 10000 ≤ qz i 1 ∧ qz i 1 ≤ ((hi3.get i.val).y : ℝ) / 10000 ∧
    ((lo3.get i.val).z : ℝ) / 10000 ≤ qz i 2 ∧ qz i 2 ≤ ((hi3.get i.val).z : ℝ) / 10000

theorem rawFourContactCut_holds {r2Num hNum : Nat} {lo3 hi3 : ContactBox3Z} {cellIdx : Nat}
    {qz : Fin 4 → R4} {z : R4}
    (hgeo : InCellGeo r2Num hNum lo3 hi3 cellIdx qz z)
    {c : FourContactCut} (hvalid : cutValidForCell cellIdx c = true) :
    (rawFourContactCut r2Num hNum lo3 hi3 cellIdx c).holds z := by
  have hr2_one : (r2Num : ℝ) / 10000 ≤ 1 := by
    have : (r2Num : ℝ) ≤ 10000 := by exact_mod_cast hgeo.r2_le
    linarith
  have hnorm1 : z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 ≤ 1 :=
    le_trans hgeo.norm_sq_le hr2_one
  cases c with
  | box ax neg _ _ =>
      have hcoord : ∀ k : Fin 4, -1 ≤ z k ∧ z k ≤ 1 := by
        intro k
        have hsq : z k ^ 2 ≤ 1 := by
          fin_cases k <;>
            (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
             nlinarith [hnorm1, sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2), sq_nonneg (z 3)])
        exact abs_le.mp (by
          have : |z k| ^ 2 ≤ (1 : ℝ) ^ 2 := by rw [sq_abs]; linarith
          nlinarith [abs_nonneg (z k)])
      dsimp [rawFourContactCut]
      cases neg <;> (
        cases ax with
        | zero => unfold HalfspaceZ.holds HalfspaceZ.normalR dotR; simp; linarith [(hcoord 0).1, (hcoord 0).2]
        | succ ax1 =>
          cases ax1 with
          | zero => unfold HalfspaceZ.holds HalfspaceZ.normalR dotR; simp; linarith [(hcoord 1).1, (hcoord 1).2]
          | succ ax2 =>
            cases ax2 with
            | zero => unfold HalfspaceZ.holds HalfspaceZ.normalR dotR; simp; linarith [(hcoord 2).1, (hcoord 2).2]
            | succ _ => unfold HalfspaceZ.holds HalfspaceZ.normalR dotR; simp; linarith [(hcoord 3).1, (hcoord 3).2])
  | slabTop _ _ =>
      simp only [cutValidForCell, decide_eq_true_eq] at hvalid
      have hnot : ¬ (cellIdx < 4) := by omega
      have hcell := hgeo.in_cell
      simp only [InFiveCell, hnot, ↓reduceDIte] at hcell
      unfold rawFourContactCut HalfspaceZ.holds HalfspaceZ.normalR dotR
      simp; linarith
  | slabUpper _ _ =>
      simp only [cutValidForCell, decide_eq_true_eq] at hvalid
      have hcell := hgeo.in_cell
      simp only [InFiveCell, hvalid, ↓reduceDIte] at hcell
      unfold rawFourContactCut HalfspaceZ.holds HalfspaceZ.normalR dotR
      simp; linarith [hcell.1]
  | slabLower _ _ =>
      unfold rawFourContactCut HalfspaceZ.holds HalfspaceZ.normalR dotR
      simp; linarith [hgeo.z3_lower]
  | coneWall other _ _ =>
      simp only [cutValidForCell, decide_eq_true_eq] at hvalid
      have hcell := hgeo.in_cell
      simp only [InFiveCell, hvalid, ↓reduceDIte] at hcell
      have h0 := hcell.2 0; have h1 := hcell.2 1; have h2 := hcell.2 2; have h3 := hcell.2 3
      interval_cases cellIdx <;> (
        simp [tetScore] at h0 h1 h2 h3
        rcases other with _ | _ | _ | _ | _ <;>
          (unfold rawFourContactCut coneDeltaZ HalfspaceZ.holds HalfspaceZ.normalR dotR; simp; try linarith))
  | sphere w0 w1 w2 w3 _ _ =>
      unfold rawFourContactCut HalfspaceZ.holds HalfspaceZ.normalR dotR
      dsimp only
      push_cast
      have hn := hgeo.norm_sq_le
      have hs0 := sq_nonneg (100 * z 0 - (w0 : ℝ))
      have hs1 := sq_nonneg (100 * z 1 - (w1 : ℝ))
      have hs2 := sq_nonneg (100 * z 2 - (w2 : ℝ))
      have hs3 := sq_nonneg (100 * z 3 - (w3 : ℝ))
      linarith
  | contact i w0 w1 w2 w3 _ _ =>
      simp only [cutValidForCell, decide_eq_true_eq] at hvalid
      let idx : Fin 4 := ⟨i, hvalid⟩
      have hd := hgeo.contact_dist idx
      have hz3 := hgeo.contact_z3 idx
      have hbox := hgeo.contact_box idx
      dsimp [distSqG] at hd
      simp only [one_mul, hz3, sub_zero] at hd
      unfold rawFourContactCut HalfspaceZ.holds HalfspaceZ.normalR dotR
      dsimp only
      push_cast
      have hm0 : (w0 : ℝ) * (10000 * qz idx 0) ≤ (dirProdZ w0 (lo3.get i).x (hi3.get i).x : ℝ) :=
        mul_le_dirProdZ (by dsimp [idx]; linarith [hbox.1]) (by dsimp [idx]; linarith [hbox.2.1])
      have hm1 : (w1 : ℝ) * (10000 * qz idx 1) ≤ (dirProdZ w1 (lo3.get i).y (hi3.get i).y : ℝ) :=
        mul_le_dirProdZ (by dsimp [idx]; linarith [hbox.2.2.1]) (by dsimp [idx]; linarith [hbox.2.2.2.1])
      have hm2 : (w2 : ℝ) * (10000 * qz idx 2) ≤ (dirProdZ w2 (lo3.get i).z (hi3.get i).z : ℝ) :=
        mul_le_dirProdZ (by dsimp [idx]; linarith [hbox.2.2.2.2.1]) (by dsimp [idx]; linarith [hbox.2.2.2.2.2])
      have hs0 := sq_nonneg (100 * (z 0 - qz idx 0) - (w0 : ℝ))
      have hs1 := sq_nonneg (100 * (z 1 - qz idx 1) - (w1 : ℝ))
      have hs2 := sq_nonneg (100 * (z 2 - qz idx 2) - (w2 : ℝ))
      have hs3 := sq_nonneg (100 * z 3 - (w3 : ℝ))
      linarith

theorem evalFourContactCut_holds {r2Num hNum : Nat} {lo3 hi3 : ContactBox3Z} {cellIdx : Nat}
    {qz : Fin 4 → R4} {z : R4}
    (hgeo : InCellGeo r2Num hNum lo3 hi3 cellIdx qz z)
    {c : FourContactCut} (hvalid : cutValidForCell cellIdx c = true) :
    (evalFourContactCut r2Num hNum lo3 hi3 cellIdx c).holds z :=
  relaxHS_holds (rawFourContactCut_holds hgeo hvalid) c.multMinus1 c.bump

lemma stripMetric_gR4 : stripMetric.gR4 = fun _ => 1 := by
  ext j; fin_cases j <;> simp [stripMetric, MetricBoundZ.gR4]

lemma stripMetric_D2 : stripMetric.D2 = 999 / 1000 := by
  simp [stripMetric, MetricBoundZ.D2]

lemma regularThreeEighthsMetric_gR4 : regularThreeEighthsMetric.gR4 = fun _ => 1 := by
  ext j; fin_cases j <;> simp [regularThreeEighthsMetric, MetricBoundZ.gR4]

lemma regularThreeEighthsMetric_D2 : regularThreeEighthsMetric.D2 = 985 / 1000 := by
  simp [regularThreeEighthsMetric, MetricBoundZ.D2]

/-! ## Part II: Standalone Five-Part Cover at the Four-Contact Ceiling `R² = 3 / 8` -/

private theorem regularThreeEighthsCuts_valid :
    (regularThreeEighthsTopCuts.all (cutValidForCell 4) &&
     regularThreeEighthsCone0Cuts.all (cutValidForCell 0)) = true := by
  decide +kernel

private def kleinFlip (k : Fin 4) (z : R4) : R4 :=
  match k.val with
  | 0 => z
  | 1 => ![z 0, -z 1, -z 2, z 3]
  | 2 => ![-z 0, z 1, -z 2, z 3]
  | _ => ![-z 0, -z 1, z 2, z 3]

private def kleinIdx (k i : Fin 4) : Fin 4 :=
  match k.val, i.val with
  | 0, _ => i
  | 1, 0 => 1 | 1, 1 => 0 | 1, 2 => 3 | 1, _ => 2
  | 2, 0 => 2 | 2, 1 => 3 | 2, 2 => 0 | 2, _ => 1
  | _, 0 => 3 | _, 1 => 2 | _, 2 => 1 | _, _ => 0

private lemma kleinFlip_distSqG (k : Fin 4) (x y : R4) :
    distSqG (fun _ => 1) (kleinFlip k x) (kleinFlip k y) = distSqG (fun _ => 1) x y := by
  fin_cases k <;> (simp [kleinFlip, distSqG]; try ring)

private lemma kleinFlip_norm_sq (k : Fin 4) (z : R4) :
    (kleinFlip k z 0) ^ 2 + (kleinFlip k z 1) ^ 2 +
    (kleinFlip k z 2) ^ 2 + (kleinFlip k z 3) ^ 2 =
    z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 + z 3 ^ 2 := by
  fin_cases k <;> simp [kleinFlip]

private lemma kleinFlip_z3 (k : Fin 4) (z : R4) : kleinFlip k z 3 = z 3 := by
  fin_cases k <;> rfl

private lemma kleinFlip_inCone0 {hNum : Nat} (k : Fin 4) {z : R4}
    (h : InFiveCell hNum k.val z) :
    InFiveCell hNum 0 (kleinFlip k z) := by
  simp only [InFiveCell, k.isLt, (by decide : 0 < 4), ↓reduceDIte] at h ⊢
  refine ⟨by rw [kleinFlip_z3]; exact h.1, fun j => ?_⟩
  have h0 := h.2 0; have h1 := h.2 1; have h2 := h.2 2; have h3 := h.2 3
  fin_cases k <;> fin_cases j <;> (simp [kleinFlip, tetScore] at h0 h1 h2 h3 ⊢; try linarith)

private lemma regularThreeEighthsCone0Poly_facets :
    regularThreeEighthsCone0Poly.facets = regularThreeEighthsCone0Facets := rfl

private lemma regularThreeEighthsCone0Poly_metric :
    regularThreeEighthsCone0Poly.metric = regularThreeEighthsMetric := rfl

private lemma regularThreeEighthsTopPoly_facets :
    regularThreeEighthsTopPoly.facets = regularThreeEighthsTopFacets := rfl

private lemma regularThreeEighthsTopPoly_metric :
    regularThreeEighthsTopPoly.metric = regularThreeEighthsMetric := rfl

/-- **Five-Part Cover at the Regular-Tetrahedron Four-Contact Ceiling `R² = 3 / 8`**:
Every subset `S ⊆ ℝ⁴` of diameter at most `1` admitting a four-contact configuration of squared
radius `R² = 3 / 8` admits a five-part cover of Euclidean diameter at most `√(985 / 1000) < 1`
(hence at most `199 / 200 = 0.995`). -/
theorem four_contact_three_eighths_five_cover {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (hR : R ^ 2 = 3 / 8) :
    ∃ parts : Fin 5 → Set E4,
      (S ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i,
        dist x y ≤ Real.sqrt (985 / 1000) ∧ dist x y ≤ 199 / 200 := by
  have hR_gt : (11 / 32 : ℝ) < R ^ 2 := by rw [hR]; norm_num
  obtain ⟨F⟩ := four_contact_exists_ordered_hadamard_frame hcfg hR_gt
  -- At R² = 3 / 8, total deficit Edef = 0 and all skews vanish
  have hE_nn : 0 ≤ F.Edef := by
    have h1 := F.u2_nonneg; have h2 := F.d12_nonneg; have h3 := F.d01_nonneg
    linarith [F.E_eq, F.u0_eq, F.u1_eq]
  have hE0 : F.Edef = 0 := by
    have hcap := F.E_cap; rw [hR] at hcap; linarith
  have hu2_0 : F.u2 = 0 := by
    linarith [F.u2_nonneg, F.d12_nonneg, F.d01_nonneg, F.E_eq, F.u0_eq, F.u1_eq, hE0]
  have hd12_0 : F.d12 = 0 := by
    linarith [F.u2_nonneg, F.d12_nonneg, F.d01_nonneg, F.E_eq, F.u0_eq, F.u1_eq, hE0]
  have hd01_0 : F.d01 = 0 := by
    linarith [F.u2_nonneg, F.d12_nonneg, F.d01_nonneg, F.E_eq, F.u0_eq, F.u1_eq, hE0]
  have hw0_0 : F.w0 = 0 := by linarith [F.w0_bounds.1, F.w0_bounds.2, F.u0_eq, F.u1_eq, hu2_0, hd12_0, hd01_0]
  have hw1_0 : F.w1 = 0 := by linarith [F.w1_bounds.1, F.w1_bounds.2, F.u1_eq, hu2_0, hd12_0]
  have hw2_0 : F.w2 = 0 := by linarith [F.w2_bounds.1, F.w2_bounds.2, hu2_0]
  have hc00_sq : F.c00 ^ 2 = 1 / 2 := by
    have h := F.c00_sq; rw [hd01_0, hd12_0, hE0] at h; linarith
  have hc10_0 : F.c10 = 0 := by
    have h := F.c10_eq; rw [hw2_0] at h
    have hne : 4 * F.c00 ≠ 0 := ne_of_gt (by linarith [F.c00_pos])
    exact (mul_eq_zero.mp h).resolve_left hne
  have hc11_sq : F.c11 ^ 2 = 1 / 2 := by
    have h := F.c11_sq; rw [hd01_0, hd12_0, hE0, hc10_0] at h; linarith
  have hc20_0 : F.c20 = 0 := by
    have h := F.c20_eq; rw [hw1_0] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (by linarith [F.c00_pos]))
  have hc21_0 : F.c21 = 0 := by
    have h := F.c21_eq; rw [hw0_0, hc10_0] at h
    have h' : (4 * F.c11) * F.c21 = 0 := by linarith only [h]
    exact (mul_eq_zero.mp h').resolve_left (ne_of_gt (by linarith only [F.c11_pos]))
  have hc22_sq : F.c22 ^ 2 = 1 / 2 := by
    have h := F.c22_sq; rw [hd01_0, hd12_0, hE0, hc20_0, hc21_0] at h; linarith only [h]
  have hsx_0 : F.sx = 0 := by
    have h := F.sx_eq; rw [hw0_0] at h; simp only [neg_zero] at h
    exact (mul_eq_zero.mp h).resolve_left (ne_of_gt (by linarith only [F.c00_pos]))
  have hsy_0 : F.sy = 0 := by
    have h := F.sy_eq; rw [hw1_0, hc10_0, hsx_0] at h
    have h' : (4 * F.c11) * F.sy = 0 := by linarith only [h]
    exact (mul_eq_zero.mp h').resolve_left (ne_of_gt (by linarith only [F.c11_pos]))
  have hsz_0 : F.sz = 0 := by
    have h := F.sz_eq; rw [hw2_0, hc20_0, hc21_0, hsx_0, hsy_0] at h
    have h' : (4 * F.c22) * F.sz = 0 := by linarith only [h]
    exact (mul_eq_zero.mp h').resolve_left (ne_of_gt (by linarith only [F.c22_pos]))
  have hc11_eq : F.c11 = F.c00 := by
    nlinarith only [hc00_sq, hc11_sq, F.c00_pos, F.c11_pos]
  have hc22_eq : F.c22 = F.c00 := by
    nlinarith only [hc00_sq, hc22_sq, F.c00_pos, F.c22_pos]
  let a : ℝ := F.c00 / 2
  have ha_pos : 0 < a := by dsimp [a]; linarith only [F.c00_pos]
  have ha_sq : a ^ 2 = 1 / 8 := by dsimp [a]; linarith only [hc00_sq]
  have ha_lo : (3535 : ℝ) / 10000 ≤ a := by
    have hsq : ((3535 : ℝ) / 10000) ^ 2 ≤ a ^ 2 := by rw [ha_sq]; norm_num
    nlinarith only [ha_pos, hsq]
  have ha_hi : a ≤ (3536 : ℝ) / 10000 := by
    have hsq : a ^ 2 ≤ ((3536 : ℝ) / 10000) ^ 2 := by rw [ha_sq]; norm_num
    nlinarith only [ha_pos, hsq]
  have hq0 : F.coords (F.q 0) = ![a, a, a, 0] := by
    ext j; fin_cases j
    · simp [F.contact_coords_0.1, hsx_0, hc10_0, hc20_0, a]
    · simp [F.contact_coords_0.2.1, hsy_0, hc21_0, hc11_eq, a]
    · simp [F.contact_coords_0.2.2, hsz_0, hc22_eq, a]
    · simpa using F.contact_z3_zero 0
  have hq1 : F.coords (F.q 1) = ![a, -a, -a, 0] := by
    ext j; fin_cases j
    · simp [F.contact_coords_1.1, hsx_0, hc10_0, hc20_0, a]
    · simp [F.contact_coords_1.2.1, hsy_0, hc21_0, hc11_eq, a]; ring
    · simp [F.contact_coords_1.2.2, hsz_0, hc22_eq, a]; ring
    · simpa using F.contact_z3_zero 1
  have hq2 : F.coords (F.q 2) = ![-a, a, -a, 0] := by
    ext j; fin_cases j
    · simp [F.contact_coords_2.1, hsx_0, hc10_0, hc20_0, a]; ring
    · simp [F.contact_coords_2.2.1, hsy_0, hc21_0, hc11_eq, a]
    · simp [F.contact_coords_2.2.2, hsz_0, hc22_eq, a]; ring
    · simpa using F.contact_z3_zero 2
  have hq3 : F.coords (F.q 3) = ![-a, -a, a, 0] := by
    ext j; fin_cases j
    · simp [F.contact_coords_3.1, hsx_0, hc10_0, hc20_0, a]; ring
    · simp [F.contact_coords_3.2.1, hsy_0, hc21_0, hc11_eq, a]; ring
    · simp [F.contact_coords_3.2.2, hsz_0, hc22_eq, a]
    · simpa using F.contact_z3_zero 3
  let qz : Fin 4 → R4 := fun i => F.coords (F.q i)
  have hqz_box : ∀ i : Fin 4,
      ((regularThreeEighthsLo3.get i.val).x : ℝ) / 10000 ≤ qz i 0 ∧
      qz i 0 ≤ ((regularThreeEighthsHi3.get i.val).x : ℝ) / 10000 ∧
      ((regularThreeEighthsLo3.get i.val).y : ℝ) / 10000 ≤ qz i 1 ∧
      qz i 1 ≤ ((regularThreeEighthsHi3.get i.val).y : ℝ) / 10000 ∧
      ((regularThreeEighthsLo3.get i.val).z : ℝ) / 10000 ≤ qz i 2 ∧
      qz i 2 ≤ ((regularThreeEighthsHi3.get i.val).z : ℝ) / 10000 := by
    intro i; fin_cases i <;> (
      simp only [qz, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hq0, hq1, hq2, hq3,
        regularThreeEighthsLo3, regularThreeEighthsHi3, ContactBox3Z.get,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      push_cast
      refine ⟨by linarith only [ha_lo, ha_hi], by linarith only [ha_lo, ha_hi],
              by linarith only [ha_lo, ha_hi], by linarith only [ha_lo, ha_hi],
              by linarith only [ha_lo, ha_hi], by linarith only [ha_lo, ha_hi]⟩)
  have hklein_qz : ∀ k i : Fin 4, kleinFlip k (qz (kleinIdx k i)) = qz i := by
    intro k i
    fin_cases k <;> fin_cases i <;> (
      ext j; fin_cases j <;>
        simp [kleinFlip, kleinIdx, qz, hq0, hq1, hq2, hq3])
  let parts : Fin 5 → Set E4 := fun k => {x ∈ S | InFiveCell 240 k.val (F.coords x)}
  refine ⟨parts, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk⟩ := five_cell_cover 240 (F.coords x)
    exact Set.mem_iUnion.mpr ⟨k, hx, hk⟩
  · have hcuts := regularThreeEighthsCuts_valid
    simp only [Bool.and_eq_true] at hcuts
    have htop_all := BTree.all_sound hcuts.1
    have hcone_all := BTree.all_sound hcuts.2
    intro k x hx y hy
    have hbase : ∀ w ∈ S,
        (F.coords w 0) ^ 2 + (F.coords w 1) ^ 2 + (F.coords w 2) ^ 2 + (F.coords w 3) ^ 2 ≤
          (3750 : ℝ) / 10000 ∧
        -(1 / 2 : ℝ) ≤ F.coords w 3 ∧
        (∀ i : Fin 4, distSqG (fun _ => 1) (F.coords w) (qz i) ≤ 1) := by
      intro w hw
      have hnw : ‖w - c0‖ ^ 2 ≤ R ^ 2 := by
        have hen := F.config.enclosing w hw
        nlinarith only [hen, norm_nonneg (w - c0)]
      refine ⟨?_, F.lower_halfspace w hw, fun i => ?_⟩
      · rw [F.norm_sq_eq w]; rw [hR] at hnw; linarith only [hnw]
      · dsimp [qz]; rw [F.dist_sq_eq]
        have hd := F.config.contact_dist_le i w hw
        nlinarith only [hd, norm_nonneg (w - F.q i)]
    have hdist_sq : ‖x - y‖ ^ 2 ≤ 985 / 1000 := by
      rw [← F.dist_sq_eq x y]
      by_cases hk4 : k.val < 4
      · let kf : Fin 4 := ⟨k.val, hk4⟩
        have hgeo_cone : ∀ w ∈ parts k,
            InCellGeo 3750 240 regularThreeEighthsLo3 regularThreeEighthsHi3 0 qz
              (kleinFlip kf (F.coords w)) := by
          intro w hw
          obtain ⟨hwS, hwC⟩ := hw
          obtain ⟨hnw, hlw, hdw⟩ := hbase w hwS
          refine {
            r2_le := by decide
            norm_sq_le := by rw [kleinFlip_norm_sq]; exact hnw
            z3_lower := by rw [kleinFlip_z3]; exact hlw
            in_cell := kleinFlip_inCone0 kf hwC
            contact_z3 := fun i => F.contact_z3_zero i
            contact_dist := fun i => by
              rw [← hklein_qz kf i, kleinFlip_distSqG]
              exact hdw (kleinIdx kf i)
            contact_box := hqz_box
          }
        have hfac_holds : ∀ w ∈ parts k,
            ∀ h ∈ regularThreeEighthsCone0Poly.facets.toList,
              h.holds (kleinFlip kf (F.coords w)) := by
          intro w hw h hh
          rw [regularThreeEighthsCone0Poly_facets, regularThreeEighthsCone0Facets_eq,
            BTree.toList_map, List.mem_map] at hh
          obtain ⟨c, hc_mem, rfl⟩ := hh
          exact evalFourContactCut_holds (hgeo_cone w hw) (hcone_all c hc_mem)
        have hd := PolyCertZ.diam_le regularThreeEighthsCone0Poly
          regularThreeEighthsCone0Poly_valid (hfac_holds x hx) (hfac_holds y hy)
        rw [regularThreeEighthsCone0Poly_metric, regularThreeEighthsMetric_gR4,
          regularThreeEighthsMetric_D2, kleinFlip_distSqG] at hd
        exact hd
      · have hk_eq4 : k.val = 4 := by omega
        have hgeo_top : ∀ w ∈ parts k,
            InCellGeo 3750 240 regularThreeEighthsLo3 regularThreeEighthsHi3 4 qz (F.coords w) := by
          intro w hw
          obtain ⟨hwS, hwC⟩ := hw
          rw [hk_eq4] at hwC
          obtain ⟨hnw, hlw, hdw⟩ := hbase w hwS
          refine {
            r2_le := by decide
            norm_sq_le := hnw
            z3_lower := hlw
            in_cell := hwC
            contact_z3 := fun i => F.contact_z3_zero i
            contact_dist := hdw
            contact_box := hqz_box
          }
        have hfac_holds : ∀ w ∈ parts k,
            ∀ h ∈ regularThreeEighthsTopPoly.facets.toList, h.holds (F.coords w) := by
          intro w hw h hh
          rw [regularThreeEighthsTopPoly_facets, regularThreeEighthsTopFacets_eq,
            BTree.toList_map, List.mem_map] at hh
          obtain ⟨c, hc_mem, rfl⟩ := hh
          exact evalFourContactCut_holds (hgeo_top w hw) (htop_all c hc_mem)
        have hd := PolyCertZ.diam_le regularThreeEighthsTopPoly
          regularThreeEighthsTopPoly_valid (hfac_holds x hx) (hfac_holds y hy)
        rw [regularThreeEighthsTopPoly_metric, regularThreeEighthsMetric_gR4,
          regularThreeEighthsMetric_D2] at hd
        exact hd
    rw [dist_eq_norm]
    have hsqrt : ‖x - y‖ ≤ Real.sqrt (985 / 1000) := by
      rw [← Real.sqrt_sq (norm_nonneg (x - y))]
      exact Real.sqrt_le_sqrt hdist_sq
    have hrat : Real.sqrt (985 / 1000) ≤ 199 / 200 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 199 / 200)]
      exact Real.sqrt_le_sqrt (by norm_num)
    exact ⟨hsqrt, le_trans hsqrt hrat⟩

/-! ## Part III: Soundness of the Division-Free Hadamard–Gram–Schmidt Interval Tree -/

lemma prodLoZ_le_mul_le_prodHiZ {a b : ℝ} {aLo aHi bLo bHi : Int}
    (ha1 : (aLo : ℝ) ≤ a) (ha2 : a ≤ (aHi : ℝ))
    (hb1 : (bLo : ℝ) ≤ b) (hb2 : b ≤ (bHi : ℝ)) :
    (prodLoZ aLo aHi bLo bHi : ℝ) ≤ a * b ∧ a * b ≤ (prodHiZ aLo aHi bLo bHi : ℝ) := by
  have hab_lo : min ((aLo : ℝ) * b) ((aHi : ℝ) * b) ≤ a * b := by
    by_cases hb : 0 ≤ b
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_right ha1 hb)
    · push Not at hb
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_right ha2 (le_of_lt hb))
  have hab_hi : a * b ≤ max ((aLo : ℝ) * b) ((aHi : ℝ) * b) := by
    by_cases hb : 0 ≤ b
    · exact le_trans (mul_le_mul_of_nonneg_right ha2 hb) (le_max_right _ _)
    · push Not at hb
      exact le_trans (mul_le_mul_of_nonpos_right ha1 (le_of_lt hb)) (le_max_left _ _)
  have h1_lo : min ((aLo : ℝ) * (bLo : ℝ)) ((aLo : ℝ) * (bHi : ℝ)) ≤ (aLo : ℝ) * b := by
    by_cases h : 0 ≤ (aLo : ℝ)
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hb1 h)
    · push Not at h
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb2 (le_of_lt h))
  have h2_lo : min ((aHi : ℝ) * (bLo : ℝ)) ((aHi : ℝ) * (bHi : ℝ)) ≤ (aHi : ℝ) * b := by
    by_cases h : 0 ≤ (aHi : ℝ)
    · exact le_trans (min_le_left _ _) (mul_le_mul_of_nonneg_left hb1 h)
    · push Not at h
      exact le_trans (min_le_right _ _) (mul_le_mul_of_nonpos_left hb2 (le_of_lt h))
  have h1_hi : (aLo : ℝ) * b ≤ max ((aLo : ℝ) * (bLo : ℝ)) ((aLo : ℝ) * (bHi : ℝ)) := by
    by_cases h : 0 ≤ (aLo : ℝ)
    · exact le_trans (mul_le_mul_of_nonneg_left hb2 h) (le_max_right _ _)
    · push Not at h
      exact le_trans (mul_le_mul_of_nonpos_left hb1 (le_of_lt h)) (le_max_left _ _)
  have h2_hi : (aHi : ℝ) * b ≤ max ((aHi : ℝ) * (bLo : ℝ)) ((aHi : ℝ) * (bHi : ℝ)) := by
    by_cases h : 0 ≤ (aHi : ℝ)
    · exact le_trans (mul_le_mul_of_nonneg_left hb2 h) (le_max_right _ _)
    · push Not at h
      exact le_trans (mul_le_mul_of_nonpos_left hb1 (le_of_lt h)) (le_max_left _ _)
  unfold prodLoZ prodHiZ min4Z max4Z
  push_cast
  exact ⟨le_trans (min_le_min h1_lo h2_lo) hab_lo, le_trans hab_hi (max_le_max h1_hi h2_hi)⟩

lemma sqLoZ_le_sq_le_sqHiZ {a : ℝ} {aLo aHi : Int}
    (ha1 : (aLo : ℝ) ≤ a) (ha2 : a ≤ (aHi : ℝ)) :
    (sqLoZ aLo aHi : ℝ) ≤ a ^ 2 ∧ a ^ 2 ≤ (sqHiZ aLo aHi : ℝ) := by
  refine ⟨?_, ?_⟩
  · unfold sqLoZ
    by_cases h0 : aLo ≤ 0 ∧ 0 ≤ aHi
    · simp [h0, sq_nonneg a]
    · simp only [h0, decide_false, Bool.false_eq_true, ↓reduceIte]
      push_cast
      rw [not_and_or] at h0
      rcases h0 with hpos | hneg
      · have hlo : (0 : ℝ) < (aLo : ℝ) := by exact_mod_cast not_le.mp hpos
        refine le_trans (min_le_left _ _) ?_
        nlinarith only [ha1, hlo]
      · have hhi : (aHi : ℝ) < 0 := by exact_mod_cast not_le.mp hneg
        refine le_trans (min_le_right _ _) ?_
        nlinarith only [ha2, hhi]
  · unfold sqHiZ
    push_cast
    by_cases ha : 0 ≤ a
    · refine le_trans ?_ (le_max_right _ _)
      nlinarith only [ha, ha2]
    · push Not at ha
      refine le_trans ?_ (le_max_left _ _)
      nlinarith only [ha, ha1]

lemma checkDiv4Z_sound {rhs c x : ℝ} {rhsLo rhsHi cLo cHi xLo xHi : Int}
    (hok : checkDiv4Z rhsLo rhsHi cLo cHi xLo xHi = true)
    (hr1 : (rhsLo : ℝ) ≤ rhs) (hr2 : rhs ≤ (rhsHi : ℝ))
    (hc1 : (cLo : ℝ) ≤ c) (hc2 : c ≤ (cHi : ℝ))
    (heq : 4 * c * x = rhs) :
    (xLo : ℝ) ≤ x ∧ x ≤ (xHi : ℝ) := by
  unfold checkDiv4Z at hok
  rw [decide_eq_true_eq] at hok
  rcases hok with ⟨hcLo_pos, _, _, hlo_max, hhi_min⟩
  have hc_pos : (0 : ℝ) < c := lt_of_lt_of_le (by exact_mod_cast hcLo_pos) hc1
  have h4c_pos : (0 : ℝ) < 4 * c := by linarith only [hc_pos]
  have hmax_cast : max (4 * (cLo : ℝ) * (xLo : ℝ)) (4 * (cHi : ℝ) * (xLo : ℝ)) ≤ (rhsLo : ℝ) := by
    exact_mod_cast hlo_max
  have hmin_cast : (rhsHi : ℝ) ≤ min (4 * (cLo : ℝ) * (xHi : ℝ)) (4 * (cHi : ℝ) * (xHi : ℝ)) := by
    exact_mod_cast hhi_min
  have h4cxLo : 4 * c * (xLo : ℝ) ≤ max (4 * (cLo : ℝ) * (xLo : ℝ)) (4 * (cHi : ℝ) * (xLo : ℝ)) := by
    by_cases hx0 : (0 : ℝ) ≤ (xLo : ℝ)
    · refine le_trans ?_ (le_max_right _ _)
      have := mul_le_mul_of_nonneg_right hc2 hx0
      linarith only [this]
    · push Not at hx0
      refine le_trans ?_ (le_max_left _ _)
      have := mul_le_mul_of_nonpos_right hc1 (le_of_lt hx0)
      linarith only [this]
  have h4cxHi : min (4 * (cLo : ℝ) * (xHi : ℝ)) (4 * (cHi : ℝ) * (xHi : ℝ)) ≤ 4 * c * (xHi : ℝ) := by
    by_cases hx0 : (0 : ℝ) ≤ (xHi : ℝ)
    · refine le_trans (min_le_left _ _) ?_
      have := mul_le_mul_of_nonneg_right hc1 hx0
      linarith only [this]
    · push Not at hx0
      refine le_trans (min_le_right _ _) ?_
      have := mul_le_mul_of_nonpos_right hc2 (le_of_lt hx0)
      linarith only [this]
  have h1 : 4 * c * (xLo : ℝ) ≤ 4 * c * x := by linarith only [h4cxLo, hmax_cast, hr1, heq]
  have h2 : 4 * c * x ≤ 4 * c * (xHi : ℝ) := by linarith only [h4cxHi, hmin_cast, hr2, heq]
  exact ⟨le_of_mul_le_mul_left h1 h4c_pos, le_of_mul_le_mul_left h2 h4c_pos⟩

/-- Real membership of `(R, F)` in the scaled six-parameter integer box `b : Box6Z`
(`stripDen = 1600000`). -/
structure InBox6Z {S : Set E4} {c0 : E4} (b : Box6Z) (R : ℝ)
    (F : OrderedHadamardFrame S c0 R) : Prop where
  r_lo : (b.rLo : ℝ) ≤ (stripDen : ℝ) * R ^ 2
  r_hi : (stripDen : ℝ) * R ^ 2 ≤ (b.rHi : ℝ)
  w0_lo : (b.w0Lo : ℝ) ≤ (stripDen : ℝ) * F.w0
  w0_hi : (stripDen : ℝ) * F.w0 ≤ (b.w0Hi : ℝ)
  w1_lo : (b.w1Lo : ℝ) ≤ (stripDen : ℝ) * F.w1
  w1_hi : (stripDen : ℝ) * F.w1 ≤ (b.w1Hi : ℝ)
  w2_lo : (b.w2Lo : ℝ) ≤ (stripDen : ℝ) * F.w2
  w2_hi : (stripDen : ℝ) * F.w2 ≤ (b.w2Hi : ℝ)
  d01_lo : (b.d01Lo : ℝ) ≤ (stripDen : ℝ) * F.d01
  d01_hi : (stripDen : ℝ) * F.d01 ≤ (b.d01Hi : ℝ)
  d12_lo : (b.d12Lo : ℝ) ≤ (stripDen : ℝ) * F.d12
  d12_hi : (stripDen : ℝ) * F.d12 ≤ (b.d12Hi : ℝ)

lemma inBox6Z_stripRootBox {S : Set E4} {c0 : E4} {R : ℝ}
    (F : OrderedHadamardFrame S c0 R)
    (hR_lo : (93 / 250 : ℝ) ≤ R ^ 2) (hR_hi : R ^ 2 ≤ 3 / 8) :
    InBox6Z stripRootBox R F := by
  have hu2 := F.u2_nonneg; have hd01 := F.d01_nonneg; have hd12 := F.d12_nonneg
  have hu1 := F.u1_eq; have hu0 := F.u0_eq; have hE := F.E_eq
  have hE_nn : 0 ≤ F.Edef := by linarith only [hu2, hd01, hd12, hu1, hu0, hE]
  have hE_le : F.Edef ≤ 1 / 20 := by
    have hcap := F.E_cap
    have h1 : (61 / 125 : ℝ) * F.Edef ≤ (4 * R ^ 2 - 1) * F.Edef :=
      mul_le_mul_of_nonneg_right (by linarith only [hR_lo]) hE_nn
    linarith only [h1, hcap, hR_lo]
  have hw0 := F.w0_bounds; have hw1 := F.w1_bounds; have hw2 := F.w2_bounds
  refine {
    r_lo := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hR_lo]
    r_hi := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hR_hi]
    w0_lo := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hw0.1]
    w0_hi := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hw0.2, hu2, hd01, hd12, hu1, hu0, hE, hE_le]
    w1_lo := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hw1.1]
    w1_hi := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hw1.2, hu2, hd01, hd12, hu1, hu0, hE, hE_le]
    w2_lo := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hw2.1, hu2, hd01, hd12, hu1, hu0, hE, hE_le]
    w2_hi := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hw2.2, hu2, hd01, hd12, hu1, hu0, hE, hE_le]
    d01_lo := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hd01]
    d01_hi := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hu2, hd01, hd12, hu1, hu0, hE, hE_le]
    d12_lo := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hd12]
    d12_hi := by simp only [stripRootBox, stripDen]; norm_num; linarith only [hu2, hd01, hd12, hu1, hu0, hE, hE_le]
  }

lemma inBox6Z_split {S : Set E4} {c0 : E4} {b : Box6Z} {R : ℝ}
    {F : OrderedHadamardFrame S c0 R} (hb : InBox6Z b R F) (k : Nat) (mid : Int) :
    InBox6Z (b.splitLeft k mid) R F ∨ InBox6Z (b.splitRight k mid) R F := by
  rcases hb with ⟨r1, r2, w01, w02, w11, w12, w21, w22, d011, d012, d121, d122⟩
  match k with
  | 0 =>
      rcases le_total ((stripDen : ℝ) * R ^ 2) (mid : ℝ) with h | h
      · exact Or.inl ⟨r1, h, w01, w02, w11, w12, w21, w22, d011, d012, d121, d122⟩
      · exact Or.inr ⟨h, r2, w01, w02, w11, w12, w21, w22, d011, d012, d121, d122⟩
  | 1 =>
      rcases le_total ((stripDen : ℝ) * F.w0) (mid : ℝ) with h | h
      · exact Or.inl ⟨r1, r2, w01, h, w11, w12, w21, w22, d011, d012, d121, d122⟩
      · exact Or.inr ⟨r1, r2, h, w02, w11, w12, w21, w22, d011, d012, d121, d122⟩
  | 2 =>
      rcases le_total ((stripDen : ℝ) * F.w1) (mid : ℝ) with h | h
      · exact Or.inl ⟨r1, r2, w01, w02, w11, h, w21, w22, d011, d012, d121, d122⟩
      · exact Or.inr ⟨r1, r2, w01, w02, h, w12, w21, w22, d011, d012, d121, d122⟩
  | 3 =>
      rcases le_total ((stripDen : ℝ) * F.w2) (mid : ℝ) with h | h
      · exact Or.inl ⟨r1, r2, w01, w02, w11, w12, w21, h, d011, d012, d121, d122⟩
      · exact Or.inr ⟨r1, r2, w01, w02, w11, w12, h, w22, d011, d012, d121, d122⟩
  | 4 =>
      rcases le_total ((stripDen : ℝ) * F.d01) (mid : ℝ) with h | h
      · exact Or.inl ⟨r1, r2, w01, w02, w11, w12, w21, w22, d011, h, d121, d122⟩
      · exact Or.inr ⟨r1, r2, w01, w02, w11, w12, w21, w22, h, d012, d121, d122⟩
  | _ + 5 =>
      rcases le_total ((stripDen : ℝ) * F.d12) (mid : ℝ) with h | h
      · exact Or.inl ⟨r1, r2, w01, w02, w11, w12, w21, w22, d011, d012, d121, h⟩
      · exact Or.inr ⟨r1, r2, w01, w02, w11, w12, w21, w22, d011, d012, h, d122⟩

lemma checkPrunedCapZ_false {S : Set E4} {c0 : E4} {b : Box6Z} {R : ℝ}
    {F : OrderedHadamardFrame S c0 R} (hb : InBox6Z b R F) :
    checkPrunedCapZ b ≠ true := by
  intro hpr
  unfold checkPrunedCapZ at hpr
  rw [decide_eq_true_eq] at hpr
  rcases hpr with ⟨hrLo, hdisj⟩
  have hD_pos : (0 : ℝ) < (stripDen : ℝ) := by unfold stripDen; norm_num
  have hrLo_cast : (stripDen : ℝ) < 4 * (b.rLo : ℝ) := by exact_mod_cast hrLo
  have hden_pos : 0 < 4 * (b.rLo : ℝ) - (stripDen : ℝ) := by linarith only [hrLo_cast]
  have hu2 := F.u2_nonneg; have hd01 := F.d01_nonneg; have hd12 := F.d12_nonneg
  have hu1 := F.u1_eq; have hu0 := F.u0_eq; have hE := F.E_eq
  have hE_nn : 0 ≤ F.Edef := by linarith only [hu2, hd01, hd12, hu1, hu0, hE]
  have hcap_scaled :
      (4 * (b.rLo : ℝ) - (stripDen : ℝ)) * ((stripDen : ℝ) * F.Edef) ≤
      (3 * (stripDen : ℝ) - 8 * (b.rLo : ℝ)) * (stripDen : ℝ) := by
    have h1 : (4 * (b.rLo : ℝ) - (stripDen : ℝ)) * ((stripDen : ℝ) * F.Edef) ≤
        (4 * ((stripDen : ℝ) * R ^ 2) - (stripDen : ℝ)) * ((stripDen : ℝ) * F.Edef) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb.r_lo]) (mul_nonneg (le_of_lt hD_pos) hE_nn)
    have h2 : (4 * ((stripDen : ℝ) * R ^ 2) - (stripDen : ℝ)) * ((stripDen : ℝ) * F.Edef) ≤
        (3 * (stripDen : ℝ) - 8 * ((stripDen : ℝ) * R ^ 2)) * (stripDen : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left F.E_cap (sq_nonneg (stripDen : ℝ))
      nlinarith only [hmul]
    have h3 : (3 * (stripDen : ℝ) - 8 * ((stripDen : ℝ) * R ^ 2)) * (stripDen : ℝ) ≤
        (3 * (stripDen : ℝ) - 8 * (b.rLo : ℝ)) * (stripDen : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb.r_lo]) (le_of_lt hD_pos)
    exact le_trans h1 (le_trans h2 h3)
  have hE_split :
      (stripDen : ℝ) * F.Edef =
      3 * ((stripDen : ℝ) * F.u2) + ((stripDen : ℝ) * F.d01) + 2 * ((stripDen : ℝ) * F.d12) := by
    rw [hE, hu0, hu1]; ring
  have hw0_u : (stripDen : ℝ) * F.w0 ≤ (stripDen : ℝ) * F.u0 :=
    mul_le_mul_of_nonneg_left F.w0_bounds.2 (le_of_lt hD_pos)
  have hw1_u : (stripDen : ℝ) * F.w1 ≤ (stripDen : ℝ) * F.u1 :=
    mul_le_mul_of_nonneg_left F.w1_bounds.2 (le_of_lt hD_pos)
  have hw2_u1 : -((stripDen : ℝ) * F.u2) ≤ (stripDen : ℝ) * F.w2 := by
    have := mul_le_mul_of_nonneg_left F.w2_bounds.1 (le_of_lt hD_pos); linarith only [this]
  have hw2_u2 : (stripDen : ℝ) * F.w2 ≤ (stripDen : ℝ) * F.u2 :=
    mul_le_mul_of_nonneg_left F.w2_bounds.2 (le_of_lt hD_pos)
  have hu2_d : 0 ≤ (stripDen : ℝ) * F.u2 := mul_nonneg (le_of_lt hD_pos) hu2
  have hE_sum :
      (stripDen : ℝ) * F.Edef =
      (stripDen : ℝ) * F.u0 + (stripDen : ℝ) * F.u1 + (stripDen : ℝ) * F.u2 := by
    rw [hE]; ring
  rcases hdisj with ⟨_, hlt⟩ | ⟨_, hlt⟩ | hlt
  · have hlt_c : (3 * (stripDen : ℝ) - 8 * (b.rLo : ℝ)) * (stripDen : ℝ) <
        (4 * (b.rLo : ℝ) - (stripDen : ℝ)) *
        (3 * (b.w2Lo : ℝ) + (b.d01Lo : ℝ) + 2 * (b.d12Lo : ℝ)) := by
      exact_mod_cast hlt
    have hlb : 3 * (b.w2Lo : ℝ) + (b.d01Lo : ℝ) + 2 * (b.d12Lo : ℝ) ≤
        (stripDen : ℝ) * F.Edef := by
      linarith only [hb.w2_lo, hw2_u2, hb.d01_lo, hb.d12_lo, hE_split]
    have hm := mul_le_mul_of_nonneg_left hlb (le_of_lt hden_pos)
    linarith only [hlt_c, hm, hcap_scaled]
  · have hlt_c : (3 * (stripDen : ℝ) - 8 * (b.rLo : ℝ)) * (stripDen : ℝ) <
        (4 * (b.rLo : ℝ) - (stripDen : ℝ)) *
        (3 * (-(b.w2Hi : ℝ)) + (b.d01Lo : ℝ) + 2 * (b.d12Lo : ℝ)) := by
      exact_mod_cast hlt
    have hlb : 3 * (-(b.w2Hi : ℝ)) + (b.d01Lo : ℝ) + 2 * (b.d12Lo : ℝ) ≤
        (stripDen : ℝ) * F.Edef := by
      linarith only [hb.w2_hi, hw2_u1, hb.d01_lo, hb.d12_lo, hE_split]
    have hm := mul_le_mul_of_nonneg_left hlb (le_of_lt hden_pos)
    linarith only [hlt_c, hm, hcap_scaled]
  · have hlt_c : (3 * (stripDen : ℝ) - 8 * (b.rLo : ℝ)) * (stripDen : ℝ) <
        (4 * (b.rLo : ℝ) - (stripDen : ℝ)) * ((b.w0Lo : ℝ) + (b.w1Lo : ℝ)) := by
      exact_mod_cast hlt
    have hlb : (b.w0Lo : ℝ) + (b.w1Lo : ℝ) ≤ (stripDen : ℝ) * F.Edef := by
      linarith only [hb.w0_lo, hb.w1_lo, hw0_u, hw1_u, hu2_d, hE_sum]
    have hm := mul_le_mul_of_nonneg_left hlb (le_of_lt hden_pos)
    linarith only [hlt_c, hm, hcap_scaled]

/-- Scaled real Hadamard–Cholesky interval witness bounds implied by `checkHadamardCoreZ`. -/
structure WitnessBounds {S : Set E4} {c0 : E4} {R : ℝ}
    (w : HadamardWitnessZ) (F : OrderedHadamardFrame S c0 R) : Prop where
  e_lo : (w.eLo : ℝ) ≤ (stripDen : ℝ) * F.Edef
  e_hi : (stripDen : ℝ) * F.Edef ≤ (w.eHi : ℝ)
  c00_lo : (w.c00Lo : ℝ) ≤ (stripDen : ℝ) * F.c00
  c00_hi : (stripDen : ℝ) * F.c00 ≤ (w.c00Hi : ℝ)
  c10_lo : (w.c10Lo : ℝ) ≤ (stripDen : ℝ) * F.c10
  c10_hi : (stripDen : ℝ) * F.c10 ≤ (w.c10Hi : ℝ)
  c11_lo : (w.c11Lo : ℝ) ≤ (stripDen : ℝ) * F.c11
  c11_hi : (stripDen : ℝ) * F.c11 ≤ (w.c11Hi : ℝ)
  c20_lo : (w.c20Lo : ℝ) ≤ (stripDen : ℝ) * F.c20
  c20_hi : (stripDen : ℝ) * F.c20 ≤ (w.c20Hi : ℝ)
  c21_lo : (w.c21Lo : ℝ) ≤ (stripDen : ℝ) * F.c21
  c21_hi : (stripDen : ℝ) * F.c21 ≤ (w.c21Hi : ℝ)
  c22_lo : (w.c22Lo : ℝ) ≤ (stripDen : ℝ) * F.c22
  c22_hi : (stripDen : ℝ) * F.c22 ≤ (w.c22Hi : ℝ)
  sx_lo : (w.sxLo : ℝ) ≤ (stripDen : ℝ) * F.sx
  sx_hi : (stripDen : ℝ) * F.sx ≤ (w.sxHi : ℝ)
  sy_lo : (w.syLo : ℝ) ≤ (stripDen : ℝ) * F.sy
  sy_hi : (stripDen : ℝ) * F.sy ≤ (w.syHi : ℝ)
  sz_lo : (w.szLo : ℝ) ≤ (stripDen : ℝ) * F.sz
  sz_hi : (stripDen : ℝ) * F.sz ≤ (w.szHi : ℝ)

lemma checkHadamardCoreZ_sound {S : Set E4} {c0 : E4} {b : Box6Z} {R : ℝ}
    {F : OrderedHadamardFrame S c0 R} {w : HadamardWitnessZ}
    (hb : InBox6Z b R F) (hcore : checkHadamardCoreZ b w = true) :
    WitnessBounds w F := by
  unfold checkHadamardCoreZ at hcore
  simp only [Bool.and_eq_true] at hcore
  rcases hcore with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hLin, hClamp⟩, hC00⟩, hC10⟩, hC11⟩, hC20⟩, hC21⟩, hC22⟩, hSx⟩, hSy⟩, hSz⟩
  rw [decide_eq_true_eq] at hLin hClamp hC00 hC11 hC22
  have hD_pos : (0 : ℝ) < (stripDen : ℝ) := by unfold stripDen; norm_num
  have hD_nn : (0 : ℝ) ≤ (stripDen : ℝ) := le_of_lt hD_pos
  rcases hLin with ⟨hrLo, heCap_ineq, hu2Lo_disj, heRawLo_disj, hu2Hi_ineq, _,
    hu1Lo_disj, hu1Hi_disj, _, hu0Lo_disj, hu0Hi_disj, _, heLo_disj, heHi_disj, _⟩
  have hu2_nn : 0 ≤ (stripDen : ℝ) * F.u2 := mul_nonneg hD_nn F.u2_nonneg
  have hd01_nn : 0 ≤ (stripDen : ℝ) * F.d01 := mul_nonneg hD_nn F.d01_nonneg
  have hd12_nn : 0 ≤ (stripDen : ℝ) * F.d12 := mul_nonneg hD_nn F.d12_nonneg
  have hu1_eq : (stripDen : ℝ) * F.u1 = (stripDen : ℝ) * F.u2 + (stripDen : ℝ) * F.d12 := by rw [F.u1_eq]; ring
  have hu0_eq : (stripDen : ℝ) * F.u0 = (stripDen : ℝ) * F.u1 + (stripDen : ℝ) * F.d01 := by rw [F.u0_eq]; ring
  have hE_eq : (stripDen : ℝ) * F.Edef = (stripDen : ℝ) * F.u0 + (stripDen : ℝ) * F.u1 + (stripDen : ℝ) * F.u2 := by rw [F.E_eq]; ring
  have hE_nn : 0 ≤ (stripDen : ℝ) * F.Edef := by linarith only [hu2_nn, hd01_nn, hd12_nn, hu1_eq, hu0_eq, hE_eq]
  have hw0_u : (stripDen : ℝ) * F.w0 ≤ (stripDen : ℝ) * F.u0 := mul_le_mul_of_nonneg_left F.w0_bounds.2 hD_nn
  have hw1_u : (stripDen : ℝ) * F.w1 ≤ (stripDen : ℝ) * F.u1 := mul_le_mul_of_nonneg_left F.w1_bounds.2 hD_nn
  have hw2_u1 : -((stripDen : ℝ) * F.u2) ≤ (stripDen : ℝ) * F.w2 := by
    have := mul_le_mul_of_nonneg_left F.w2_bounds.1 hD_nn; linarith only [this]
  have hw2_u2 : (stripDen : ℝ) * F.w2 ≤ (stripDen : ℝ) * F.u2 := mul_le_mul_of_nonneg_left F.w2_bounds.2 hD_nn
  have hE_raw : 6 * (stripDen : ℝ) - 16 * ((stripDen : ℝ) * R ^ 2) ≤ (stripDen : ℝ) * F.Edef := by
    have := mul_le_mul_of_nonneg_left F.E_raw_lb hD_nn; linarith only [this]
  -- 1. E ≤ eCap
  have hE_le_cap : (stripDen : ℝ) * F.Edef ≤ (w.eCap : ℝ) := by
    have hrLo_c : (stripDen : ℝ) < 4 * (b.rLo : ℝ) := by exact_mod_cast hrLo
    have hden_pos : 0 < 4 * (b.rLo : ℝ) - (stripDen : ℝ) := by linarith only [hrLo_c]
    have h1 : (4 * (b.rLo : ℝ) - (stripDen : ℝ)) * ((stripDen : ℝ) * F.Edef) ≤ (4 * ((stripDen : ℝ) * R ^ 2) - (stripDen : ℝ)) * ((stripDen : ℝ) * F.Edef) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb.r_lo]) hE_nn
    have h2 : (4 * ((stripDen : ℝ) * R ^ 2) - (stripDen : ℝ)) * ((stripDen : ℝ) * F.Edef) ≤ (3 * (stripDen : ℝ) - 8 * ((stripDen : ℝ) * R ^ 2)) * (stripDen : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_left F.E_cap (sq_nonneg (stripDen : ℝ))
      nlinarith only [hmul]
    have h3 : (3 * (stripDen : ℝ) - 8 * ((stripDen : ℝ) * R ^ 2)) * (stripDen : ℝ) ≤ (3 * (stripDen : ℝ) - 8 * (b.rLo : ℝ)) * (stripDen : ℝ) :=
      mul_le_mul_of_nonneg_right (by linarith only [hb.r_lo]) hD_nn
    have h4 : (3 * (stripDen : ℝ) - 8 * (b.rLo : ℝ)) * (stripDen : ℝ) ≤ (4 * (b.rLo : ℝ) - (stripDen : ℝ)) * (w.eCap : ℝ) := by
      exact_mod_cast heCap_ineq
    exact le_of_mul_le_mul_left (le_trans h1 (le_trans h2 (le_trans h3 h4))) hden_pos
  -- 2. u2Lo ≤ (stripDen : ℝ) * u2 ≤ u2Hi
  have hu2_lo : (w.u2Lo : ℝ) ≤ (stripDen : ℝ) * F.u2 := by
    rcases hu2Lo_disj with h | ⟨_, h⟩ | ⟨_, h⟩ | h | h | h
    · have hc : (w.u2Lo : ℝ) ≤ 0 := by exact_mod_cast h
      linarith only [hc, hu2_nn]
    · have hc : (w.u2Lo : ℝ) ≤ (b.w2Lo : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.w2_lo, hw2_u2]
    · have hc : (w.u2Lo : ℝ) ≤ -(b.w2Hi : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.w2_hi, hw2_u1]
    · have hc : (w.u2Lo : ℝ) ≤ (b.w1Lo : ℝ) - (b.d12Hi : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.w1_lo, hb.d12_hi, hw1_u, hu1_eq]
    · have hc : (w.u2Lo : ℝ) ≤ (b.w0Lo : ℝ) - (b.d01Hi : ℝ) - (b.d12Hi : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.w0_lo, hb.d01_hi, hb.d12_hi, hw0_u, hu0_eq, hu1_eq]
    · have hc : 3 * (w.u2Lo : ℝ) ≤ 6 * (stripDen : ℝ) - 16 * (b.rHi : ℝ) - (b.d01Hi : ℝ) - 2 * (b.d12Hi : ℝ) := by
        exact_mod_cast h
      linarith only [hc, hb.r_hi, hb.d01_hi, hb.d12_hi, hE_raw, hu0_eq, hu1_eq, hE_eq]
  have heRaw_lo : (w.eRawLo : ℝ) ≤ (stripDen : ℝ) * F.Edef := by
    rcases heRawLo_disj with h | h | h | h | ⟨_, h⟩ | ⟨_, h⟩
    · have hc : (w.eRawLo : ℝ) ≤ 0 := by exact_mod_cast h
      linarith only [hc, hE_nn]
    · have hc : (w.eRawLo : ℝ) ≤ 6 * (stripDen : ℝ) - 16 * (b.rHi : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.r_hi, hE_raw]
    · have hc : (w.eRawLo : ℝ) ≤ 3 * (w.u2Lo : ℝ) + (b.d01Lo : ℝ) + 2 * (b.d12Lo : ℝ) := by
        exact_mod_cast h
      linarith only [hc, hu2_lo, hb.d01_lo, hb.d12_lo, hu0_eq, hu1_eq, hE_eq]
    · have hc : (w.eRawLo : ℝ) ≤ (b.w0Lo : ℝ) + (b.w1Lo : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.w0_lo, hb.w1_lo, hw0_u, hw1_u, hu2_nn, hE_eq]
    · have hc : (w.eRawLo : ℝ) ≤ (b.w0Lo : ℝ) + (b.w1Lo : ℝ) + (b.w2Lo : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.w0_lo, hb.w1_lo, hb.w2_lo, hw0_u, hw1_u, hw2_u2, hE_eq]
    · have hc : (w.eRawLo : ℝ) ≤ (b.w0Lo : ℝ) + (b.w1Lo : ℝ) - (b.w2Hi : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.w0_lo, hb.w1_lo, hb.w2_hi, hw0_u, hw1_u, hw2_u1, hE_eq]
  have hu2_hi : (stripDen : ℝ) * F.u2 ≤ (w.u2Hi : ℝ) := by
    have hc : (w.eCap : ℝ) - (b.d01Lo : ℝ) - 2 * (b.d12Lo : ℝ) ≤ 3 * (w.u2Hi : ℝ) := by
      exact_mod_cast hu2Hi_ineq
    linarith only [hc, hE_le_cap, hb.d01_lo, hb.d12_lo, hu0_eq, hu1_eq, hE_eq]
  -- 3. u1Lo ≤ (stripDen : ℝ) * u1 ≤ u1Hi
  have hu1_lo : (w.u1Lo : ℝ) ≤ (stripDen : ℝ) * F.u1 := by
    rcases hu1Lo_disj with h | h | h
    · have hc : (w.u1Lo : ℝ) ≤ (w.u2Lo : ℝ) + (b.d12Lo : ℝ) := by exact_mod_cast h
      linarith only [hc, hu2_lo, hb.d12_lo, hu1_eq]
    · have hc : (w.u1Lo : ℝ) ≤ (b.w1Lo : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.w1_lo, hw1_u]
    · have hc : 3 * (w.u1Lo : ℝ) ≤ (w.eRawLo : ℝ) - (b.d01Hi : ℝ) + (b.d12Lo : ℝ) := by
        exact_mod_cast h
      linarith only [hc, heRaw_lo, hb.d01_hi, hb.d12_lo, hu0_eq, hu1_eq, hE_eq]
  have hu1_hi : (stripDen : ℝ) * F.u1 ≤ (w.u1Hi : ℝ) := by
    rcases hu1Hi_disj with h | h
    · have hc : (w.u2Hi : ℝ) + (b.d12Hi : ℝ) ≤ (w.u1Hi : ℝ) := by exact_mod_cast h
      linarith only [hc, hu2_hi, hb.d12_hi, hu1_eq]
    · have hc : (w.eCap : ℝ) - (b.d01Lo : ℝ) + (b.d12Hi : ℝ) ≤ 3 * (w.u1Hi : ℝ) := by
        exact_mod_cast h
      linarith only [hc, hE_le_cap, hb.d01_lo, hb.d12_hi, hu0_eq, hu1_eq, hE_eq]
  -- 4. u0Lo ≤ (stripDen : ℝ) * u0 ≤ u0Hi
  have hu0_lo : (w.u0Lo : ℝ) ≤ (stripDen : ℝ) * F.u0 := by
    rcases hu0Lo_disj with h | h | h
    · have hc : (w.u0Lo : ℝ) ≤ (w.u1Lo : ℝ) + (b.d01Lo : ℝ) := by exact_mod_cast h
      linarith only [hc, hu1_lo, hb.d01_lo, hu0_eq]
    · have hc : (w.u0Lo : ℝ) ≤ (b.w0Lo : ℝ) := by exact_mod_cast h
      linarith only [hc, hb.w0_lo, hw0_u]
    · have hc : 3 * (w.u0Lo : ℝ) ≤ (w.eRawLo : ℝ) + 2 * (b.d01Lo : ℝ) + (b.d12Lo : ℝ) := by
        exact_mod_cast h
      linarith only [hc, heRaw_lo, hb.d01_lo, hb.d12_lo, hu0_eq, hu1_eq, hE_eq]
  have hu0_hi : (stripDen : ℝ) * F.u0 ≤ (w.u0Hi : ℝ) := by
    rcases hu0Hi_disj with h | h | h
    · have hc : (w.u1Hi : ℝ) + (b.d01Hi : ℝ) ≤ (w.u0Hi : ℝ) := by exact_mod_cast h
      linarith only [hc, hu1_hi, hb.d01_hi, hu0_eq]
    · have hc : (w.eCap : ℝ) ≤ (w.u0Hi : ℝ) := by exact_mod_cast h
      linarith only [hc, hE_le_cap, hu2_nn, hd12_nn, hu1_eq, hE_eq]
    · have hc : (w.eCap : ℝ) + 2 * (b.d01Hi : ℝ) + (b.d12Hi : ℝ) ≤ 3 * (w.u0Hi : ℝ) := by
        exact_mod_cast h
      linarith only [hc, hE_le_cap, hb.d01_hi, hb.d12_hi, hu0_eq, hu1_eq, hE_eq]
  -- 5. eLo ≤ (stripDen : ℝ) * Edef ≤ eHi
  have he_lo : (w.eLo : ℝ) ≤ (stripDen : ℝ) * F.Edef := by
    rcases heLo_disj with h | h
    · have hc : (w.eLo : ℝ) ≤ (w.eRawLo : ℝ) := by exact_mod_cast h
      linarith only [hc, heRaw_lo]
    · have hc : (w.eLo : ℝ) ≤ (w.u0Lo : ℝ) + (w.u1Lo : ℝ) + (w.u2Lo : ℝ) := by exact_mod_cast h
      linarith only [hc, hu0_lo, hu1_lo, hu2_lo, hE_eq]
  have he_hi : (stripDen : ℝ) * F.Edef ≤ (w.eHi : ℝ) := by
    rcases heHi_disj with h | h
    · have hc : (w.u0Hi : ℝ) + (w.u1Hi : ℝ) + (w.u2Hi : ℝ) ≤ (w.eHi : ℝ) := by exact_mod_cast h
      linarith only [hc, hu0_hi, hu1_hi, hu2_hi, hE_eq]
    · have hc : (w.eCap : ℝ) ≤ (w.eHi : ℝ) := by exact_mod_cast h
      linarith only [hc, hE_le_cap]
  -- 6. Clamped bounds
  set w0HiZ : Int := min b.w0Hi w.u0Hi with hw0HiZ_def
  set w1HiZ : Int := min b.w1Hi w.u1Hi with hw1HiZ_def
  set w2LoZ : Int := max b.w2Lo (-w.u2Hi) with hw2LoZ_def
  set w2HiZ : Int := min b.w2Hi w.u2Hi with hw2HiZ_def
  set d01HiZ : Int := min b.d01Hi (w.eHi - 2 * b.d12Lo) with hd01HiZ_def
  set twoD12HiZ : Int := min (2 * b.d12Hi) (w.eHi - b.d01Lo) with htwoD12HiZ_def
  have hw0_hi_c : (stripDen : ℝ) * F.w0 ≤ (w0HiZ : ℝ) := by
    rw [hw0HiZ_def]; push_cast; exact le_min hb.w0_hi (le_trans hw0_u hu0_hi)
  have hw1_hi_c : (stripDen : ℝ) * F.w1 ≤ (w1HiZ : ℝ) := by
    rw [hw1HiZ_def]; push_cast; exact le_min hb.w1_hi (le_trans hw1_u hu1_hi)
  have hw2_lo_c : (w2LoZ : ℝ) ≤ (stripDen : ℝ) * F.w2 := by
    rw [hw2LoZ_def]; push_cast; exact max_le hb.w2_lo (by linarith only [hw2_u1, hu2_hi])
  have hw2_hi_c : (stripDen : ℝ) * F.w2 ≤ (w2HiZ : ℝ) := by
    rw [hw2HiZ_def]; push_cast; exact le_min hb.w2_hi (le_trans hw2_u2 hu2_hi)
  have hd01_hi_c : (stripDen : ℝ) * F.d01 ≤ (d01HiZ : ℝ) := by
    rw [hd01HiZ_def]; push_cast
    refine le_min hb.d01_hi ?_
    linarith only [he_hi, hb.d12_lo, hu2_nn, hu0_eq, hu1_eq, hE_eq]
  have h2d12_hi_c : 2 * ((stripDen : ℝ) * F.d12) ≤ (twoD12HiZ : ℝ) := by
    rw [htwoD12HiZ_def]; push_cast
    refine le_min (by linarith only [hb.d12_hi]) ?_
    linarith only [he_hi, hb.d01_lo, hu2_nn, hu0_eq, hu1_eq, hE_eq]
  -- 7. Cholesky diagonal & off-diagonal bounds
  have hc00_pos : 0 < (stripDen : ℝ) * F.c00 := mul_pos hD_pos F.c00_pos
  have hc11_pos : 0 < (stripDen : ℝ) * F.c11 := mul_pos hD_pos F.c11_pos
  have hc22_pos : 0 < (stripDen : ℝ) * F.c22 := mul_pos hD_pos F.c22_pos
  have hc00_id : 12 * ((stripDen : ℝ) * F.c00) ^ 2 =
      (stripDen : ℝ) * (6 * (stripDen : ℝ) + 4 * ((stripDen : ℝ) * F.d01) + 2 * ((stripDen : ℝ) * F.d12) - (stripDen : ℝ) * F.Edef) := by
    linear_combination (stripDen : ℝ) ^ 2 * F.c00_sq
  have hc00_bd : (w.c00Lo : ℝ) ≤ (stripDen : ℝ) * F.c00 ∧ (stripDen : ℝ) * F.c00 ≤ (w.c00Hi : ℝ) := by
    rcases hC00 with ⟨hcLo_p, hle_lh, hlo_sq, hhi_sq⟩
    have hcLo_nn : (0 : ℝ) ≤ (w.c00Lo : ℝ) := le_of_lt (by exact_mod_cast hcLo_p)
    have hcHi_nn : (0 : ℝ) ≤ (w.c00Hi : ℝ) := le_trans hcLo_nn (by exact_mod_cast hle_lh)
    have h1 : 12 * (w.c00Lo : ℝ) * (w.c00Lo : ℝ) ≤
        (stripDen : ℝ) * (6 * (stripDen : ℝ) + 4 * (b.d01Lo : ℝ) + 2 * (b.d12Lo : ℝ) - (w.eHi : ℝ)) := by
      exact_mod_cast hlo_sq
    have h2 : (stripDen : ℝ) * (6 * (stripDen : ℝ) + 4 * (d01HiZ : ℝ) + (twoD12HiZ : ℝ) - (w.eLo : ℝ)) ≤
        12 * (w.c00Hi : ℝ) * (w.c00Hi : ℝ) := by
      exact_mod_cast hhi_sq
    have hmid1 : (stripDen : ℝ) * (6 * (stripDen : ℝ) + 4 * (b.d01Lo : ℝ) + 2 * (b.d12Lo : ℝ) - (w.eHi : ℝ)) ≤
        12 * ((stripDen : ℝ) * F.c00) ^ 2 := by
      rw [hc00_id]
      exact mul_le_mul_of_nonneg_left (by linarith only [hb.d01_lo, hb.d12_lo, he_hi]) hD_nn
    have hmid2 : 12 * ((stripDen : ℝ) * F.c00) ^ 2 ≤
        (stripDen : ℝ) * (6 * (stripDen : ℝ) + 4 * (d01HiZ : ℝ) + (twoD12HiZ : ℝ) - (w.eLo : ℝ)) := by
      rw [hc00_id]
      exact mul_le_mul_of_nonneg_left (by linarith only [hd01_hi_c, h2d12_hi_c, he_lo]) hD_nn
    exact ⟨by nlinarith only [h1, hmid1, hcLo_nn, hc00_pos],
           by nlinarith only [h2, hmid2, hcHi_nn, hc00_pos]⟩
  have hc10_bd : (w.c10Lo : ℝ) ≤ (stripDen : ℝ) * F.c10 ∧ (stripDen : ℝ) * F.c10 ≤ (w.c10Hi : ℝ) := by
    have heq : 4 * ((stripDen : ℝ) * F.c00) * ((stripDen : ℝ) * F.c10) = (stripDen : ℝ) * ((stripDen : ℝ) * F.w2) := by
      linear_combination (stripDen : ℝ) ^ 2 * F.c10_eq
    exact checkDiv4Z_sound hC10
      (by push_cast; exact mul_le_mul_of_nonneg_left hw2_lo_c hD_nn)
      (by push_cast; exact mul_le_mul_of_nonneg_left hw2_hi_c hD_nn)
      hc00_bd.1 hc00_bd.2 heq
  have hc10_sq := sqLoZ_le_sq_le_sqHiZ hc10_bd.1 hc10_bd.2
  have hc11_id : 12 * ((stripDen : ℝ) * F.c11) ^ 2 =
      (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * ((stripDen : ℝ) * F.d01) + 2 * ((stripDen : ℝ) * F.d12) - (stripDen : ℝ) * F.Edef) - 12 * ((stripDen : ℝ) * F.c10) ^ 2 := by
    linear_combination (stripDen : ℝ) ^ 2 * F.c11_sq
  have hc11_bd : (w.c11Lo : ℝ) ≤ (stripDen : ℝ) * F.c11 ∧ (stripDen : ℝ) * F.c11 ≤ (w.c11Hi : ℝ) := by
    rcases hC11 with ⟨hcLo_p, hle_lh, hlo_sq, hhi_sq⟩
    have hcLo_nn : (0 : ℝ) ≤ (w.c11Lo : ℝ) := le_of_lt (by exact_mod_cast hcLo_p)
    have hcHi_nn : (0 : ℝ) ≤ (w.c11Hi : ℝ) := le_trans hcLo_nn (by exact_mod_cast hle_lh)
    have h1 : 12 * (w.c11Lo : ℝ) * (w.c11Lo : ℝ) ≤
        (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * (d01HiZ : ℝ) + 2 * (b.d12Lo : ℝ) - (w.eHi : ℝ)) -
        12 * (sqHiZ w.c10Lo w.c10Hi : ℝ) := by exact_mod_cast hlo_sq
    have h2 : (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * (b.d01Lo : ℝ) + (twoD12HiZ : ℝ) - (w.eLo : ℝ)) -
        12 * (sqLoZ w.c10Lo w.c10Hi : ℝ) ≤ 12 * (w.c11Hi : ℝ) * (w.c11Hi : ℝ) := by
      exact_mod_cast hhi_sq
    have hd1 : (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * (d01HiZ : ℝ) + 2 * (b.d12Lo : ℝ) - (w.eHi : ℝ)) ≤
        (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * ((stripDen : ℝ) * F.d01) + 2 * ((stripDen : ℝ) * F.d12) - (stripDen : ℝ) * F.Edef) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd01_hi_c, hb.d12_lo, he_hi]) hD_nn
    have hd2 : (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * ((stripDen : ℝ) * F.d01) + 2 * ((stripDen : ℝ) * F.d12) - (stripDen : ℝ) * F.Edef) ≤
        (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * (b.d01Lo : ℝ) + (twoD12HiZ : ℝ) - (w.eLo : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb.d01_lo, h2d12_hi_c, he_lo]) hD_nn
    have hm1 : 12 * (w.c11Lo : ℝ) * (w.c11Lo : ℝ) ≤ 12 * ((stripDen : ℝ) * F.c11) ^ 2 := by
      linarith only [h1, hd1, hc10_sq.2, hc11_id]
    have hm2 : 12 * ((stripDen : ℝ) * F.c11) ^ 2 ≤ 12 * (w.c11Hi : ℝ) * (w.c11Hi : ℝ) := by
      linarith only [h2, hd2, hc10_sq.1, hc11_id]
    exact ⟨by nlinarith only [hm1, hcLo_nn, hc11_pos],
           by nlinarith only [hm2, hcHi_nn, hc11_pos]⟩
  have hc20_bd : (w.c20Lo : ℝ) ≤ (stripDen : ℝ) * F.c20 ∧ (stripDen : ℝ) * F.c20 ≤ (w.c20Hi : ℝ) := by
    have heq : 4 * ((stripDen : ℝ) * F.c00) * ((stripDen : ℝ) * F.c20) = (stripDen : ℝ) * ((stripDen : ℝ) * F.w1) := by
      linear_combination (stripDen : ℝ) ^ 2 * F.c20_eq
    exact checkDiv4Z_sound hC20
      (by push_cast; exact mul_le_mul_of_nonneg_left hb.w1_lo hD_nn)
      (by push_cast; exact mul_le_mul_of_nonneg_left hw1_hi_c hD_nn)
      hc00_bd.1 hc00_bd.2 heq
  have hp1020 := prodLoZ_le_mul_le_prodHiZ hc10_bd.1 hc10_bd.2 hc20_bd.1 hc20_bd.2
  have hc21_bd : (w.c21Lo : ℝ) ≤ (stripDen : ℝ) * F.c21 ∧ (stripDen : ℝ) * F.c21 ≤ (w.c21Hi : ℝ) := by
    have heq : 4 * ((stripDen : ℝ) * F.c11) * ((stripDen : ℝ) * F.c21) = (stripDen : ℝ) * ((stripDen : ℝ) * F.w0) - 4 * (((stripDen : ℝ) * F.c10) * ((stripDen : ℝ) * F.c20)) := by
      linear_combination (stripDen : ℝ) ^ 2 * F.c21_eq
    have hr1 : ((stripDen * b.w0Lo - 4 * prodHiZ w.c10Lo w.c10Hi w.c20Lo w.c20Hi : Int) : ℝ) ≤
        (stripDen : ℝ) * ((stripDen : ℝ) * F.w0) - 4 * (((stripDen : ℝ) * F.c10) * ((stripDen : ℝ) * F.c20)) := by
      push_cast; have := mul_le_mul_of_nonneg_left hb.w0_lo hD_nn; linarith only [this, hp1020.2]
    have hr2 : (stripDen : ℝ) * ((stripDen : ℝ) * F.w0) - 4 * (((stripDen : ℝ) * F.c10) * ((stripDen : ℝ) * F.c20)) ≤
        ((stripDen * w0HiZ - 4 * prodLoZ w.c10Lo w.c10Hi w.c20Lo w.c20Hi : Int) : ℝ) := by
      push_cast; have := mul_le_mul_of_nonneg_left hw0_hi_c hD_nn; linarith only [this, hp1020.1]
    exact checkDiv4Z_sound hC21 hr1 hr2 hc11_bd.1 hc11_bd.2 heq
  have hc20_sq := sqLoZ_le_sq_le_sqHiZ hc20_bd.1 hc20_bd.2
  have hc21_sq := sqLoZ_le_sq_le_sqHiZ hc21_bd.1 hc21_bd.2
  have hc22_id : 12 * ((stripDen : ℝ) * F.c22) ^ 2 =
      (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * ((stripDen : ℝ) * F.d01) - 4 * ((stripDen : ℝ) * F.d12) - (stripDen : ℝ) * F.Edef) -
      12 * ((stripDen : ℝ) * F.c20) ^ 2 - 12 * ((stripDen : ℝ) * F.c21) ^ 2 := by
    linear_combination (stripDen : ℝ) ^ 2 * F.c22_sq
  have hc22_bd : (w.c22Lo : ℝ) ≤ (stripDen : ℝ) * F.c22 ∧ (stripDen : ℝ) * F.c22 ≤ (w.c22Hi : ℝ) := by
    rcases hC22 with ⟨hcLo_p, hle_lh, hlo_sq, hhi_sq⟩
    have hcLo_nn : (0 : ℝ) ≤ (w.c22Lo : ℝ) := le_of_lt (by exact_mod_cast hcLo_p)
    have hcHi_nn : (0 : ℝ) ≤ (w.c22Hi : ℝ) := le_trans hcLo_nn (by exact_mod_cast hle_lh)
    have h1 : 12 * (w.c22Lo : ℝ) * (w.c22Lo : ℝ) ≤
        (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * (d01HiZ : ℝ) - 2 * (twoD12HiZ : ℝ) - (w.eHi : ℝ)) -
        12 * (sqHiZ w.c20Lo w.c20Hi : ℝ) - 12 * (sqHiZ w.c21Lo w.c21Hi : ℝ) := by
      exact_mod_cast hlo_sq
    have h2 : (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * (b.d01Lo : ℝ) - 4 * (b.d12Lo : ℝ) - (w.eLo : ℝ)) -
        12 * (sqLoZ w.c20Lo w.c20Hi : ℝ) - 12 * (sqLoZ w.c21Lo w.c21Hi : ℝ) ≤
        12 * (w.c22Hi : ℝ) * (w.c22Hi : ℝ) := by
      exact_mod_cast hhi_sq
    have hd1 : (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * (d01HiZ : ℝ) - 2 * (twoD12HiZ : ℝ) - (w.eHi : ℝ)) ≤
        (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * ((stripDen : ℝ) * F.d01) - 4 * ((stripDen : ℝ) * F.d12) - (stripDen : ℝ) * F.Edef) :=
      mul_le_mul_of_nonneg_left (by linarith only [hd01_hi_c, h2d12_hi_c, he_hi]) hD_nn
    have hd2 : (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * ((stripDen : ℝ) * F.d01) - 4 * ((stripDen : ℝ) * F.d12) - (stripDen : ℝ) * F.Edef) ≤
        (stripDen : ℝ) * (6 * (stripDen : ℝ) - 2 * (b.d01Lo : ℝ) - 4 * (b.d12Lo : ℝ) - (w.eLo : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hb.d01_lo, hb.d12_lo, he_lo]) hD_nn
    have hm1 : 12 * (w.c22Lo : ℝ) * (w.c22Lo : ℝ) ≤ 12 * ((stripDen : ℝ) * F.c22) ^ 2 := by
      linarith only [h1, hd1, hc20_sq.2, hc21_sq.2, hc22_id]
    have hm2 : 12 * ((stripDen : ℝ) * F.c22) ^ 2 ≤ 12 * (w.c22Hi : ℝ) * (w.c22Hi : ℝ) := by
      linarith only [h2, hd2, hc20_sq.1, hc21_sq.1, hc22_id]
    exact ⟨by nlinarith only [hm1, hcLo_nn, hc22_pos],
           by nlinarith only [hm2, hcHi_nn, hc22_pos]⟩
  have hsx_bd : (w.sxLo : ℝ) ≤ (stripDen : ℝ) * F.sx ∧ (stripDen : ℝ) * F.sx ≤ (w.sxHi : ℝ) := by
    have heq : 4 * ((stripDen : ℝ) * F.c00) * ((stripDen : ℝ) * F.sx) = -(stripDen : ℝ) * ((stripDen : ℝ) * F.w0) := by
      linear_combination (stripDen : ℝ) ^ 2 * F.sx_eq
    have hr1 : ((-stripDen * w0HiZ : Int) : ℝ) ≤ -(stripDen : ℝ) * ((stripDen : ℝ) * F.w0) := by
      push_cast; have := mul_le_mul_of_nonneg_left hw0_hi_c hD_nn; linarith only [this]
    have hr2 : -(stripDen : ℝ) * ((stripDen : ℝ) * F.w0) ≤ ((-stripDen * b.w0Lo : Int) : ℝ) := by
      push_cast; have := mul_le_mul_of_nonneg_left hb.w0_lo hD_nn; linarith only [this]
    exact checkDiv4Z_sound hSx hr1 hr2 hc00_bd.1 hc00_bd.2 heq
  have hp10sx := prodLoZ_le_mul_le_prodHiZ hc10_bd.1 hc10_bd.2 hsx_bd.1 hsx_bd.2
  have hsy_bd : (w.syLo : ℝ) ≤ (stripDen : ℝ) * F.sy ∧ (stripDen : ℝ) * F.sy ≤ (w.syHi : ℝ) := by
    have heq : 4 * ((stripDen : ℝ) * F.c11) * ((stripDen : ℝ) * F.sy) = -(stripDen : ℝ) * ((stripDen : ℝ) * F.w1) - 4 * (((stripDen : ℝ) * F.c10) * ((stripDen : ℝ) * F.sx)) := by
      linear_combination (stripDen : ℝ) ^ 2 * F.sy_eq
    have hr1 : ((-stripDen * w1HiZ - 4 * prodHiZ w.c10Lo w.c10Hi w.sxLo w.sxHi : Int) : ℝ) ≤
        -(stripDen : ℝ) * ((stripDen : ℝ) * F.w1) - 4 * (((stripDen : ℝ) * F.c10) * ((stripDen : ℝ) * F.sx)) := by
      push_cast; have := mul_le_mul_of_nonneg_left hw1_hi_c hD_nn; linarith only [this, hp10sx.2]
    have hr2 : -(stripDen : ℝ) * ((stripDen : ℝ) * F.w1) - 4 * (((stripDen : ℝ) * F.c10) * ((stripDen : ℝ) * F.sx)) ≤
        ((-stripDen * b.w1Lo - 4 * prodLoZ w.c10Lo w.c10Hi w.sxLo w.sxHi : Int) : ℝ) := by
      push_cast; have := mul_le_mul_of_nonneg_left hb.w1_lo hD_nn; linarith only [this, hp10sx.1]
    exact checkDiv4Z_sound hSy hr1 hr2 hc11_bd.1 hc11_bd.2 heq
  have hp20sx := prodLoZ_le_mul_le_prodHiZ hc20_bd.1 hc20_bd.2 hsx_bd.1 hsx_bd.2
  have hp21sy := prodLoZ_le_mul_le_prodHiZ hc21_bd.1 hc21_bd.2 hsy_bd.1 hsy_bd.2
  have hsz_bd : (w.szLo : ℝ) ≤ (stripDen : ℝ) * F.sz ∧ (stripDen : ℝ) * F.sz ≤ (w.szHi : ℝ) := by
    have heq : 4 * ((stripDen : ℝ) * F.c22) * ((stripDen : ℝ) * F.sz) =
        -(stripDen : ℝ) * ((stripDen : ℝ) * F.w2) - 4 * (((stripDen : ℝ) * F.c20) * ((stripDen : ℝ) * F.sx)) - 4 * (((stripDen : ℝ) * F.c21) * ((stripDen : ℝ) * F.sy)) := by
      linear_combination (stripDen : ℝ) ^ 2 * F.sz_eq
    have hr1 : ((-stripDen * w2HiZ - 4 * prodHiZ w.c20Lo w.c20Hi w.sxLo w.sxHi -
        4 * prodHiZ w.c21Lo w.c21Hi w.syLo w.syHi : Int) : ℝ) ≤
        -(stripDen : ℝ) * ((stripDen : ℝ) * F.w2) - 4 * (((stripDen : ℝ) * F.c20) * ((stripDen : ℝ) * F.sx)) - 4 * (((stripDen : ℝ) * F.c21) * ((stripDen : ℝ) * F.sy)) := by
      push_cast; have := mul_le_mul_of_nonneg_left hw2_hi_c hD_nn
      linarith only [this, hp20sx.2, hp21sy.2]
    have hr2 : -(stripDen : ℝ) * ((stripDen : ℝ) * F.w2) - 4 * (((stripDen : ℝ) * F.c20) * ((stripDen : ℝ) * F.sx)) - 4 * (((stripDen : ℝ) * F.c21) * ((stripDen : ℝ) * F.sy)) ≤
        ((-stripDen * w2LoZ - 4 * prodLoZ w.c20Lo w.c20Hi w.sxLo w.sxHi -
        4 * prodLoZ w.c21Lo w.c21Hi w.syLo w.syHi : Int) : ℝ) := by
      push_cast; have := mul_le_mul_of_nonneg_left hw2_lo_c hD_nn
      linarith only [this, hp20sx.1, hp21sy.1]
    exact checkDiv4Z_sound hSz hr1 hr2 hc22_bd.1 hc22_bd.2 heq
  exact {
    e_lo := he_lo, e_hi := he_hi,
    c00_lo := hc00_bd.1, c00_hi := hc00_bd.2,
    c10_lo := hc10_bd.1, c10_hi := hc10_bd.2,
    c11_lo := hc11_bd.1, c11_hi := hc11_bd.2,
    c20_lo := hc20_bd.1, c20_hi := hc20_bd.2,
    c21_lo := hc21_bd.1, c21_hi := hc21_bd.2,
    c22_lo := hc22_bd.1, c22_hi := hc22_bd.2,
    sx_lo := hsx_bd.1, sx_hi := hsx_bd.2,
    sy_lo := hsy_bd.1, sy_hi := hsy_bd.2,
    sz_lo := hsz_bd.1, sz_hi := hsz_bd.2
  }

lemma checkPrunedParsevalHighZ_false {S : Set E4} {c0 : E4} {b : Box6Z} {R : ℝ}
    {F : OrderedHadamardFrame S c0 R} {w : HadamardWitnessZ}
    (hb : InBox6Z b R F) :
    checkPrunedParsevalHighZ b w ≠ true := by
  intro hpr
  unfold checkPrunedParsevalHighZ at hpr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpr
  have hwb := checkHadamardCoreZ_sound hb hpr.1
  have hD_nn : (0 : ℝ) ≤ (stripDen : ℝ) := by unfold stripDen; norm_num
  have hsx2 := (sqLoZ_le_sq_le_sqHiZ hwb.sx_lo hwb.sx_hi).2
  have hsy2 := (sqLoZ_le_sq_le_sqHiZ hwb.sy_lo hwb.sy_hi).2
  have hsz2 := (sqLoZ_le_sq_le_sqHiZ hwb.sz_lo hwb.sz_hi).2
  have hpv : 16 * (stripDen : ℝ) * ((stripDen : ℝ) * R ^ 2) =
      (stripDen : ℝ) * (6 * (stripDen : ℝ) - (stripDen : ℝ) * F.Edef) + 4 * (((stripDen : ℝ) * F.sx) ^ 2 + ((stripDen : ℝ) * F.sy) ^ 2 + ((stripDen : ℝ) * F.sz) ^ 2) := by
    linear_combination (stripDen : ℝ) ^ 2 * F.parseval_eq
  have hd_le : (stripDen : ℝ) * (6 * (stripDen : ℝ) - (stripDen : ℝ) * F.Edef) ≤ (stripDen : ℝ) * (6 * (stripDen : ℝ) - (w.eLo : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith only [hwb.e_lo]) hD_nn
  have hlt_c : (stripDen : ℝ) * (6 * (stripDen : ℝ) - (w.eLo : ℝ)) +
      4 * ((sqHiZ w.sxLo w.sxHi : ℝ) + (sqHiZ w.syLo w.syHi : ℝ) + (sqHiZ w.szLo w.szHi : ℝ)) <
      16 * (stripDen : ℝ) * (b.rLo : ℝ) := by
    exact_mod_cast hpr.2
  have hr_le : 16 * (stripDen : ℝ) * (b.rLo : ℝ) ≤ 16 * (stripDen : ℝ) * ((stripDen : ℝ) * R ^ 2) :=
    mul_le_mul_of_nonneg_left hb.r_lo (by positivity)
  linarith only [hpv, hd_le, hsx2, hsy2, hsz2, hlt_c, hr_le]

lemma checkContactBoundsZ_sound {S : Set E4} {c0 : E4} {R : ℝ}
    {F : OrderedHadamardFrame S c0 R} {w : HadamardWitnessZ}
    (hwb : WitnessBounds w F) (hcb : checkContactBoundsZ w = true) :
    ∀ i : Fin 4,
      ((w.lo3.get i.val).x : ℝ) / 10000 ≤ F.coords (F.q i) 0 ∧
      F.coords (F.q i) 0 ≤ ((w.hi3.get i.val).x : ℝ) / 10000 ∧
      ((w.lo3.get i.val).y : ℝ) / 10000 ≤ F.coords (F.q i) 1 ∧
      F.coords (F.q i) 1 ≤ ((w.hi3.get i.val).y : ℝ) / 10000 ∧
      ((w.lo3.get i.val).z : ℝ) / 10000 ≤ F.coords (F.q i) 2 ∧
      F.coords (F.q i) 2 ≤ ((w.hi3.get i.val).z : ℝ) / 10000 := by
  unfold checkContactBoundsZ at hcb
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcb
  rcases hcb with ⟨⟨⟨hp0, hp1⟩, hp2⟩, hp3⟩
  have hD_val : (stripDen : ℝ) = 1600000 := by dsimp [stripDen]; norm_num
  have h0x : 3200000 * F.coords (F.q 0) 0 =
      (stripDen : ℝ) * F.sx + (stripDen : ℝ) * F.c00 + (stripDen : ℝ) * F.c10 + (stripDen : ℝ) * F.c20 := by
    rw [F.contact_coords_0.1, hD_val]; ring
  have h0y : 3200000 * F.coords (F.q 0) 1 =
      (stripDen : ℝ) * F.sy + (stripDen : ℝ) * F.c11 + (stripDen : ℝ) * F.c21 := by
    rw [F.contact_coords_0.2.1, hD_val]; ring
  have h0z : 3200000 * F.coords (F.q 0) 2 =
      (stripDen : ℝ) * F.sz + (stripDen : ℝ) * F.c22 := by
    rw [F.contact_coords_0.2.2, hD_val]; ring
  have h1x : 3200000 * F.coords (F.q 1) 0 =
      (stripDen : ℝ) * F.sx + (stripDen : ℝ) * F.c00 - (stripDen : ℝ) * F.c10 - (stripDen : ℝ) * F.c20 := by
    rw [F.contact_coords_1.1, hD_val]; ring
  have h1y : 3200000 * F.coords (F.q 1) 1 =
      (stripDen : ℝ) * F.sy - (stripDen : ℝ) * F.c11 - (stripDen : ℝ) * F.c21 := by
    rw [F.contact_coords_1.2.1, hD_val]; ring
  have h1z : 3200000 * F.coords (F.q 1) 2 =
      (stripDen : ℝ) * F.sz - (stripDen : ℝ) * F.c22 := by
    rw [F.contact_coords_1.2.2, hD_val]; ring
  have h2x : 3200000 * F.coords (F.q 2) 0 =
      (stripDen : ℝ) * F.sx - (stripDen : ℝ) * F.c00 + (stripDen : ℝ) * F.c10 - (stripDen : ℝ) * F.c20 := by
    rw [F.contact_coords_2.1, hD_val]; ring
  have h2y : 3200000 * F.coords (F.q 2) 1 =
      (stripDen : ℝ) * F.sy + (stripDen : ℝ) * F.c11 - (stripDen : ℝ) * F.c21 := by
    rw [F.contact_coords_2.2.1, hD_val]; ring
  have h2z : 3200000 * F.coords (F.q 2) 2 =
      (stripDen : ℝ) * F.sz - (stripDen : ℝ) * F.c22 := by
    rw [F.contact_coords_2.2.2, hD_val]; ring
  have h3x : 3200000 * F.coords (F.q 3) 0 =
      (stripDen : ℝ) * F.sx - (stripDen : ℝ) * F.c00 - (stripDen : ℝ) * F.c10 + (stripDen : ℝ) * F.c20 := by
    rw [F.contact_coords_3.1, hD_val]; ring
  have h3y : 3200000 * F.coords (F.q 3) 1 =
      (stripDen : ℝ) * F.sy - (stripDen : ℝ) * F.c11 + (stripDen : ℝ) * F.c21 := by
    rw [F.contact_coords_3.2.1, hD_val]; ring
  have h3z : 3200000 * F.coords (F.q 3) 2 =
      (stripDen : ℝ) * F.sz + (stripDen : ℝ) * F.c22 := by
    rw [F.contact_coords_3.2.2, hD_val]; ring
  intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rcases hp0 with ⟨x1, x2, y1, y2, z1, z2⟩
    have cx1 : 320 * ((w.lo3.get 0).x : ℝ) ≤ (w.sxLo : ℝ) + (w.c00Lo : ℝ) + (w.c10Lo : ℝ) + (w.c20Lo : ℝ) := by exact_mod_cast x1
    have cx2 : (w.sxHi : ℝ) + (w.c00Hi : ℝ) + (w.c10Hi : ℝ) + (w.c20Hi : ℝ) ≤ 320 * ((w.hi3.get 0).x : ℝ) := by exact_mod_cast x2
    have cy1 : 320 * ((w.lo3.get 0).y : ℝ) ≤ (w.syLo : ℝ) + (w.c11Lo : ℝ) + (w.c21Lo : ℝ) := by exact_mod_cast y1
    have cy2 : (w.syHi : ℝ) + (w.c11Hi : ℝ) + (w.c21Hi : ℝ) ≤ 320 * ((w.hi3.get 0).y : ℝ) := by exact_mod_cast y2
    have cz1 : 320 * ((w.lo3.get 0).z : ℝ) ≤ (w.szLo : ℝ) + (w.c22Lo : ℝ) := by exact_mod_cast z1
    have cz2 : (w.szHi : ℝ) + (w.c22Hi : ℝ) ≤ 320 * ((w.hi3.get 0).z : ℝ) := by exact_mod_cast z2
    exact ⟨by linarith only [cx1, h0x, hwb.sx_lo, hwb.c00_lo, hwb.c10_lo, hwb.c20_lo],
           by linarith only [cx2, h0x, hwb.sx_hi, hwb.c00_hi, hwb.c10_hi, hwb.c20_hi],
           by linarith only [cy1, h0y, hwb.sy_lo, hwb.c11_lo, hwb.c21_lo],
           by linarith only [cy2, h0y, hwb.sy_hi, hwb.c11_hi, hwb.c21_hi],
           by linarith only [cz1, h0z, hwb.sz_lo, hwb.c22_lo],
           by linarith only [cz2, h0z, hwb.sz_hi, hwb.c22_hi]⟩
  · rcases hp1 with ⟨x1, x2, y1, y2, z1, z2⟩
    have cx1 : 320 * ((w.lo3.get 1).x : ℝ) ≤ (w.sxLo : ℝ) + (w.c00Lo : ℝ) - (w.c10Hi : ℝ) - (w.c20Hi : ℝ) := by exact_mod_cast x1
    have cx2 : (w.sxHi : ℝ) + (w.c00Hi : ℝ) - (w.c10Lo : ℝ) - (w.c20Lo : ℝ) ≤ 320 * ((w.hi3.get 1).x : ℝ) := by exact_mod_cast x2
    have cy1 : 320 * ((w.lo3.get 1).y : ℝ) ≤ (w.syLo : ℝ) - (w.c11Hi : ℝ) - (w.c21Hi : ℝ) := by exact_mod_cast y1
    have cy2 : (w.syHi : ℝ) - (w.c11Lo : ℝ) - (w.c21Lo : ℝ) ≤ 320 * ((w.hi3.get 1).y : ℝ) := by exact_mod_cast y2
    have cz1 : 320 * ((w.lo3.get 1).z : ℝ) ≤ (w.szLo : ℝ) - (w.c22Hi : ℝ) := by exact_mod_cast z1
    have cz2 : (w.szHi : ℝ) - (w.c22Lo : ℝ) ≤ 320 * ((w.hi3.get 1).z : ℝ) := by exact_mod_cast z2
    exact ⟨by linarith only [cx1, h1x, hwb.sx_lo, hwb.c00_lo, hwb.c10_hi, hwb.c20_hi],
           by linarith only [cx2, h1x, hwb.sx_hi, hwb.c00_hi, hwb.c10_lo, hwb.c20_lo],
           by linarith only [cy1, h1y, hwb.sy_lo, hwb.c11_hi, hwb.c21_hi],
           by linarith only [cy2, h1y, hwb.sy_hi, hwb.c11_lo, hwb.c21_lo],
           by linarith only [cz1, h1z, hwb.sz_lo, hwb.c22_hi],
           by linarith only [cz2, h1z, hwb.sz_hi, hwb.c22_lo]⟩
  · rcases hp2 with ⟨x1, x2, y1, y2, z1, z2⟩
    have cx1 : 320 * ((w.lo3.get 2).x : ℝ) ≤ (w.sxLo : ℝ) - (w.c00Hi : ℝ) + (w.c10Lo : ℝ) - (w.c20Hi : ℝ) := by exact_mod_cast x1
    have cx2 : (w.sxHi : ℝ) - (w.c00Lo : ℝ) + (w.c10Hi : ℝ) - (w.c20Lo : ℝ) ≤ 320 * ((w.hi3.get 2).x : ℝ) := by exact_mod_cast x2
    have cy1 : 320 * ((w.lo3.get 2).y : ℝ) ≤ (w.syLo : ℝ) + (w.c11Lo : ℝ) - (w.c21Hi : ℝ) := by exact_mod_cast y1
    have cy2 : (w.syHi : ℝ) + (w.c11Hi : ℝ) - (w.c21Lo : ℝ) ≤ 320 * ((w.hi3.get 2).y : ℝ) := by exact_mod_cast y2
    have cz1 : 320 * ((w.lo3.get 2).z : ℝ) ≤ (w.szLo : ℝ) - (w.c22Hi : ℝ) := by exact_mod_cast z1
    have cz2 : (w.szHi : ℝ) - (w.c22Lo : ℝ) ≤ 320 * ((w.hi3.get 2).z : ℝ) := by exact_mod_cast z2
    exact ⟨by linarith only [cx1, h2x, hwb.sx_lo, hwb.c00_hi, hwb.c10_lo, hwb.c20_hi],
           by linarith only [cx2, h2x, hwb.sx_hi, hwb.c00_lo, hwb.c10_hi, hwb.c20_lo],
           by linarith only [cy1, h2y, hwb.sy_lo, hwb.c11_lo, hwb.c21_hi],
           by linarith only [cy2, h2y, hwb.sy_hi, hwb.c11_hi, hwb.c21_lo],
           by linarith only [cz1, h2z, hwb.sz_lo, hwb.c22_hi],
           by linarith only [cz2, h2z, hwb.sz_hi, hwb.c22_lo]⟩
  · rcases hp3 with ⟨x1, x2, y1, y2, z1, z2⟩
    have cx1 : 320 * ((w.lo3.get 3).x : ℝ) ≤ (w.sxLo : ℝ) - (w.c00Hi : ℝ) - (w.c10Hi : ℝ) + (w.c20Lo : ℝ) := by exact_mod_cast x1
    have cx2 : (w.sxHi : ℝ) - (w.c00Lo : ℝ) - (w.c10Lo : ℝ) + (w.c20Hi : ℝ) ≤ 320 * ((w.hi3.get 3).x : ℝ) := by exact_mod_cast x2
    have cy1 : 320 * ((w.lo3.get 3).y : ℝ) ≤ (w.syLo : ℝ) - (w.c11Hi : ℝ) + (w.c21Lo : ℝ) := by exact_mod_cast y1
    have cy2 : (w.syHi : ℝ) - (w.c11Lo : ℝ) + (w.c21Hi : ℝ) ≤ 320 * ((w.hi3.get 3).y : ℝ) := by exact_mod_cast y2
    have cz1 : 320 * ((w.lo3.get 3).z : ℝ) ≤ (w.szLo : ℝ) + (w.c22Lo : ℝ) := by exact_mod_cast z1
    have cz2 : (w.szHi : ℝ) + (w.c22Hi : ℝ) ≤ 320 * ((w.hi3.get 3).z : ℝ) := by exact_mod_cast z2
    exact ⟨by linarith only [cx1, h3x, hwb.sx_lo, hwb.c00_hi, hwb.c10_hi, hwb.c20_lo],
           by linarith only [cx2, h3x, hwb.sx_hi, hwb.c00_lo, hwb.c10_lo, hwb.c20_hi],
           by linarith only [cy1, h3y, hwb.sy_lo, hwb.c11_hi, hwb.c21_lo],
           by linarith only [cy2, h3y, hwb.sy_hi, hwb.c11_lo, hwb.c21_hi],
           by linarith only [cz1, h3z, hwb.sz_lo, hwb.c22_lo],
           by linarith only [cz2, h3z, hwb.sz_hi, hwb.c22_hi]⟩

lemma checkLeafBoxZ_sound {S : Set E4} {c0 : E4} {b : Box6Z} {R : ℝ}
    {F : OrderedHadamardFrame S c0 R} {w : HadamardWitnessZ}
    (hb : InBox6Z b R F) (hleaf : checkLeafBoxZ b w = true) :
    R ^ 2 ≤ (w.r2Num : ℝ) / 10000 ∧
    ∀ i : Fin 4,
      ((w.lo3.get i.val).x : ℝ) / 10000 ≤ F.coords (F.q i) 0 ∧
      F.coords (F.q i) 0 ≤ ((w.hi3.get i.val).x : ℝ) / 10000 ∧
      ((w.lo3.get i.val).y : ℝ) / 10000 ≤ F.coords (F.q i) 1 ∧
      F.coords (F.q i) 1 ≤ ((w.hi3.get i.val).y : ℝ) / 10000 ∧
      ((w.lo3.get i.val).z : ℝ) / 10000 ≤ F.coords (F.q i) 2 ∧
      F.coords (F.q i) 2 ≤ ((w.hi3.get i.val).z : ℝ) / 10000 := by
  unfold checkLeafBoxZ at hleaf
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hleaf
  rcases hleaf with ⟨⟨hcore, hcb⟩, ⟨_, hr_disj⟩⟩
  have hwb := checkHadamardCoreZ_sound hb hcore
  refine ⟨?_, checkContactBoundsZ_sound hwb hcb⟩
  have hD_val : (stripDen : ℝ) = 1600000 := by unfold stripDen; norm_num
  rcases hr_disj with hr_box | hr_pv
  · have hc : (b.rHi : ℝ) ≤ 160 * (w.r2Num : ℝ) := by exact_mod_cast hr_box
    have hr := hb.r_hi
    rw [hD_val] at hr
    linarith only [hr, hc]
  · have hsx2 := (sqLoZ_le_sq_le_sqHiZ hwb.sx_lo hwb.sx_hi).2
    have hsy2 := (sqLoZ_le_sq_le_sqHiZ hwb.sy_lo hwb.sy_hi).2
    have hsz2 := (sqLoZ_le_sq_le_sqHiZ hwb.sz_lo hwb.sz_hi).2
    have hpv : 16 * (stripDen : ℝ) * ((stripDen : ℝ) * R ^ 2) =
        (stripDen : ℝ) * (6 * (stripDen : ℝ) - (stripDen : ℝ) * F.Edef) +
        4 * (((stripDen : ℝ) * F.sx) ^ 2 + ((stripDen : ℝ) * F.sy) ^ 2 + ((stripDen : ℝ) * F.sz) ^ 2) := by
      linear_combination (stripDen : ℝ) ^ 2 * F.parseval_eq
    have hd_le : (stripDen : ℝ) * (6 * (stripDen : ℝ) - (stripDen : ℝ) * F.Edef) ≤
        (stripDen : ℝ) * (6 * (stripDen : ℝ) - (w.eLo : ℝ)) :=
      mul_le_mul_of_nonneg_left (by linarith only [hwb.e_lo]) (by rw [hD_val]; norm_num)
    have hc : (stripDen : ℝ) * (6 * (stripDen : ℝ) - (w.eLo : ℝ)) +
        4 * ((sqHiZ w.sxLo w.sxHi : ℝ) + (sqHiZ w.syLo w.syHi : ℝ) + (sqHiZ w.szLo w.szHi : ℝ)) ≤
        16 * (stripDen : ℝ) * 160 * (w.r2Num : ℝ) := by
      exact_mod_cast hr_pv
    have hcomb : 16 * (stripDen : ℝ) * ((stripDen : ℝ) * R ^ 2) ≤
        16 * (stripDen : ℝ) * 160 * (w.r2Num : ℝ) := by
      linarith only [hpv, hd_le, hsx2, hsy2, hsz2, hc]
    rw [hD_val] at hcomb
    linarith only [hcomb]

theorem checkTreeWithWitnesses_sound {S : Set E4} {c0 : E4} {R : ℝ}
    {F : OrderedHadamardFrame S c0 R}
    (getWitness : Nat → Option HadamardWitnessZ) :
    ∀ (t : FourContactBoxTree) (b : Box6Z),
      InBox6Z b R F →
      checkTreeWithWitnesses getWitness b t = true →
      ∃ (idx : Nat) (w : HadamardWitnessZ) (bLeaf : Box6Z),
        getWitness idx = some w ∧ InBox6Z bLeaf R F ∧ checkLeafBoxZ bLeaf w = true
  | .prunedCap, b, hb, h => (checkPrunedCapZ_false hb h).elim
  | .prunedParsevalHigh w, b, hb, h => (checkPrunedParsevalHighZ_false hb h).elim
  | .leaf idx, b, hb, h => by
      unfold checkTreeWithWitnesses at h
      cases hgw : getWitness idx with
      | none => simp [hgw] at h
      | some w =>
          simp only [hgw] at h
          exact ⟨idx, w, b, hgw, hb, h⟩
  | .split k mid l r, b, hb, h => by
      unfold checkTreeWithWitnesses at h
      simp only [Bool.and_eq_true] at h
      rcases inBox6Z_split hb k mid with hbl | hbr
      · exact checkTreeWithWitnesses_sound getWitness l (b.splitLeft k mid) hbl h.1
      · exact checkTreeWithWitnesses_sound getWitness r (b.splitRight k mid) hbr h.2

/-! ## Part IV: Main Five-Part Cover and Minimal-Circumball Reduction on `R² ∈ [93 / 250, 3 / 8]` -/

private def leafCutsValid (L : FourContactLeafCert) : Bool :=
  decide (L.witness.r2Num ≤ 10000) &&
  (L.cuts 0).all (cutValidForCell 0) &&
  (L.cuts 1).all (cutValidForCell 1) &&
  (L.cuts 2).all (cutValidForCell 2) &&
  (L.cuts 3).all (cutValidForCell 3) &&
  (L.cuts 4).all (cutValidForCell 4)

private theorem allStripLeavesCutsValid :
    (leafCutsValid lowSkewNegInnerLeaf && leafCutsValid lowSkewNegOuterLeaf &&
     leafCutsValid lowSkewPosInnerLeaf && leafCutsValid lowSkewPosOuterLeaf &&
     leafCutsValid highSkewNegMidLeaf && leafCutsValid highSkewNegExtremeLeaf &&
     leafCutsValid highSkewPosMidLeaf && leafCutsValid highSkewPosExtremeLeaf &&
     leafCutsValid dualSkewNegLeaf && leafCutsValid dualSkewPosLeaf &&
     leafCutsValid deficitGapLeaf && leafCutsValid upperRadiusLeaf) = true := by
  decide +kernel

private theorem stripLeafCert_cutsValid (n : Nat) (L : FourContactLeafCert)
    (h : stripLeafCert? n = some L) : leafCutsValid L = true := by
  have hall := allStripLeavesCutsValid
  simp only [Bool.and_eq_true] at hall
  rcases hall with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩
  match n with
  | 0 => rw [← Option.some.inj h]; exact h0
  | 1 => rw [← Option.some.inj h]; exact h1
  | 2 => rw [← Option.some.inj h]; exact h2
  | 3 => rw [← Option.some.inj h]; exact h3
  | 4 => rw [← Option.some.inj h]; exact h4
  | 5 => rw [← Option.some.inj h]; exact h5
  | 6 => rw [← Option.some.inj h]; exact h6
  | 7 => rw [← Option.some.inj h]; exact h7
  | 8 => rw [← Option.some.inj h]; exact h8
  | 9 => rw [← Option.some.inj h]; exact h9
  | 10 => rw [← Option.some.inj h]; exact h10
  | 11 => rw [← Option.some.inj h]; exact h11
  | _ + 12 => simp [stripLeafCert?] at h

private lemma leafCert_cell_check_and_cuts (L : FourContactLeafCert)
    (hpoly : L.polysValid = true) (hcuts : leafCutsValid L = true) (k : Fin 5) :
    L.witness.r2Num ≤ 10000 ∧
    L.facets k.val = (L.cuts k.val).map
      (evalFourContactCut L.witness.r2Num L.witness.hNum L.witness.lo3 L.witness.hi3 k.val) ∧
    (L.poly k.val).check = true ∧
    ∀ c ∈ (L.cuts k.val).toList, cutValidForCell k.val c = true := by
  unfold FourContactLeafCert.polysValid at hpoly
  unfold leafCutsValid at hcuts
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpoly hcuts
  rcases hpoly with ⟨⟨⟨⟨vp0, vp1⟩, vp2⟩, vp3⟩, vp4⟩
  rcases hcuts with ⟨⟨⟨⟨⟨hr2, vc0⟩, vc1⟩, vc2⟩, vc3⟩, vc4⟩
  unfold FourContactLeafCert.cellValid at vp0 vp1 vp2 vp3 vp4
  simp only [Bool.and_eq_true, decide_eq_true_eq] at vp0 vp1 vp2 vp3 vp4
  fin_cases k <;> dsimp only
  · exact ⟨hr2, vp0.1, vp0.2, BTree.all_sound vc0⟩
  · exact ⟨hr2, vp1.1, vp1.2, BTree.all_sound vc1⟩
  · exact ⟨hr2, vp2.1, vp2.2, BTree.all_sound vc2⟩
  · exact ⟨hr2, vp3.1, vp3.2, BTree.all_sound vc3⟩
  · exact ⟨hr2, vp4.1, vp4.2, BTree.all_sound vc4⟩

/-- **Five-Part Hyperplane-Slab Cover Across the Deformed Four-Contact Strip `R² ∈ [93 / 250, 3 / 8]`**:
Every subset `S ⊆ ℝ⁴` of diameter at most `1` admitting a four-contact configuration with
`93 / 250 ≤ R²` (`0.372 ≤ R² ≤ 0.375`) can be partitioned into five subsets of Euclidean
diameter at most `√(999 / 1000) < 1`. -/
theorem four_contact_strip_93_250_five_cover {S : Set E4} {c0 : E4} {R : ℝ}
    {p : Fin 4 → E4} {lam : Fin 4 → ℝ}
    (hcfg : IsFourContactConfig S c0 R p lam) (hR_lo : (93 / 250 : ℝ) ≤ R ^ 2) :
    ∃ parts : Fin 5 → Set E4,
      (S ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i,
        dist x y ≤ Real.sqrt (999 / 1000) ∧ Real.sqrt (999 / 1000) < 1 := by
  have hR_hi : R ^ 2 ≤ 3 / 8 := four_contact_rad_sq_le_three_eighths hcfg
  have hR_gt : (11 / 32 : ℝ) < R ^ 2 := by linarith only [hR_lo]
  obtain ⟨F⟩ := four_contact_exists_ordered_hadamard_frame hcfg hR_gt
  have hroot : InBox6Z stripRootBox R F := inBox6Z_stripRootBox F hR_lo hR_hi
  obtain ⟨idx, w, bLeaf, hgw, hbLeaf, hleaf_ok⟩ :=
    checkTreeWithWitnesses_sound stripWitness? fourContactStripTree stripRootBox
      hroot fourContactStripTree_valid
  unfold stripWitness? at hgw
  cases hL : stripLeafCert? idx with
  | none => simp [hL] at hgw
  | some L =>
      simp only [hL, Option.map_some, Option.some.injEq] at hgw
      subst hgw
      have hpoly_ok := stripLeafCert_all_polysValid idx L hL
      have hcuts_ok := stripLeafCert_cutsValid idx L hL
      obtain ⟨hR2_ub, hq_box⟩ := checkLeafBoxZ_sound hbLeaf hleaf_ok
      let parts : Fin 5 → Set E4 := fun k => {x ∈ S | InFiveCell L.witness.hNum k.val (F.coords x)}
      have hsqrt_lt1 : Real.sqrt (999 / 1000) < 1 := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
      refine ⟨parts, ?_, ?_⟩
      · intro x hx
        obtain ⟨k, hk⟩ := five_cell_cover L.witness.hNum (F.coords x)
        exact Set.mem_iUnion.mpr ⟨k, hx, hk⟩
      · intro k x hx y hy
        obtain ⟨hr2_le, hfac_eq, hcheck_k, hcuts_k⟩ :=
          leafCert_cell_check_and_cuts L hpoly_ok hcuts_ok k
        let qz : Fin 4 → R4 := fun i => F.coords (F.q i)
        have hgeo_of : ∀ u ∈ parts k,
            InCellGeo L.witness.r2Num L.witness.hNum L.witness.lo3 L.witness.hi3 k.val
              qz (F.coords u) := by
          intro u ⟨huS, huC⟩
          have hnu : ‖u - c0‖ ^ 2 ≤ R ^ 2 := by
            have hen := F.config.enclosing u huS
            nlinarith only [hen, norm_nonneg (u - c0)]
          refine {
            r2_le := hr2_le
            norm_sq_le := by rw [F.norm_sq_eq u]; exact le_trans hnu hR2_ub
            z3_lower := F.lower_halfspace u huS
            in_cell := huC
            contact_z3 := fun i => F.contact_z3_zero i
            contact_dist := fun i => by
              dsimp [qz]; rw [F.dist_sq_eq]
              have hd := F.config.contact_dist_le i u huS
              nlinarith only [hd, norm_nonneg (u - F.q i)]
            contact_box := hq_box
          }
        have hpoly_fac : (L.poly k.val).facets = L.facets k.val := by
          unfold FourContactLeafCert.poly FourContactLeafCert.facets
          fin_cases k <;> rfl
        have hpoly_met : (L.poly k.val).metric = stripMetric := by
          unfold FourContactLeafCert.poly
          fin_cases k <;> rfl
        have hfac_holds : ∀ u ∈ parts k,
            ∀ h ∈ (L.poly k.val).facets.toList, h.holds (F.coords u) := by
          intro u hu h hh
          rw [hpoly_fac, hfac_eq, BTree.toList_map, List.mem_map] at hh
          obtain ⟨c, hc_mem, rfl⟩ := hh
          exact evalFourContactCut_holds (hgeo_of u hu) (hcuts_k c hc_mem)
        have hd := PolyCertZ.diam_le (L.poly k.val) hcheck_k (hfac_holds x hx) (hfac_holds y hy)
        rw [hpoly_met] at hd
        rw [stripMetric_gR4, stripMetric_D2, F.dist_sq_eq] at hd
        rw [dist_eq_norm]
        refine ⟨?_, hsqrt_lt1⟩
        rw [← Real.sqrt_sq (norm_nonneg (x - y))]
        exact Real.sqrt_le_sqrt hd

/-- **Minimal-Circumball Reduction to Full-Dimensional Five-Contact Simplices on `[93 / 250, 3 / 8]`**:
For every nonempty set `S ⊆ ℝ⁴` of diameter at most `1` whose minimal circumball `B̄(c₀, R)`
satisfies `93 / 250 ≤ R² ≤ 3 / 8`, either `S` admits a five-part cover of Euclidean diameter at
most `√(999 / 1000) < 1`, or `c₀` lies in the strict interior of an affinely independent
five-vertex boundary contact simplex `p : Fin 5 → closure S` (`m = 5`). -/
theorem minimal_circumball_strip_93_250_five_cover_or_five_contacts
    {S : Set E4} (hne : S.Nonempty) (hdiam : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ 1)
    {c0 : E4} {R : ℝ} (hmin : IsMinimalCircumball S c0 R)
    (hR_lo : (93 / 250 : ℝ) ≤ R ^ 2) (hR_hi : R ^ 2 ≤ 3 / 8) :
    (∃ parts : Fin 5 → Set E4,
      (S ⊆ ⋃ i, parts i) ∧
      ∀ i, ∀ x ∈ parts i, ∀ y ∈ parts i,
        dist x y ≤ Real.sqrt (999 / 1000) ∧ Real.sqrt (999 / 1000) < 1) ∨
    (∃ (p : Fin 5 → E4) (lam : Fin 5 → ℝ), IsContactSimplex S c0 R 5 p lam) := by
  have _ := hR_hi
  have hdiam_norm : ∀ x ∈ S, ∀ y ∈ S, ‖x - y‖ ≤ 1 := by
    intro x hx y hy; simpa [dist_eq_norm] using hdiam x hx y hy
  obtain ⟨m, hm1, hm5, p, lam, hcs⟩ :=
    exists_minimal_circumball_contacts_of_isMinimalCircumball hne hdiam_norm hmin
  have hm4 : 4 ≤ m :=
    no_three_contact_of_rad_sq_gt_one_third hm1 hcs (by linarith only [hR_lo])
  have hm_cases : m = 4 ∨ m = 5 := by omega
  rcases hm_cases with rfl | rfl
  · left
    exact four_contact_strip_93_250_five_cover
      (hcs.toFourContactConfig hmin.1 hdiam_norm) hR_lo
  · right
    exact ⟨p, lam, hcs⟩

end

end TruthMines.BorsukLowDimension.FourContactHyperplaneFiveCover
