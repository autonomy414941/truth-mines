module

public import TruthMines.Results.BorsukLowDimension.SimplePolytopeCert
public import TruthMines.Results.BorsukLowDimension.ThreeContactCellBounds
public import TruthMines.Results.BorsukLowDimension.SecondPlaneAngularSpanCertificate
public import TruthMines.Results.BorsukLowDimension.MiddleCellAngularSpanCertificate

/-!
# Universal continuous angular-span and antipodal exclusion bounds for three-contact adaptive frames

Coarse pointwise finite-grid reductions of `ThreeContactAdaptiveFrames.Statement`
(such as the 18-frame `60°` grid refuted in `Frame18Blocker`) fail
because narrow pinhole unit chords near the boundaries of cells `2`, `3`, and `4`
can thread isolated angles in `θ` without covering the circle.

This module establishes universal continuous upper bounds on the `θ`-angular
width over which *any* unit chord `(p, q)` in `InEquilateralHull` (`H₃(1/3)`) can
remain inside a single cell for a fixed distinguished contact `k : Fin 3`:

1. **Middle cell (`j = 4`, `middle_cell_cos_sub_gt`):** If `p, q ∈ InEquilateralHull`
   satisfy `dist p q = 1` and belong to `cell k θ₁ 4 ∩ cell k θ₂ 4`, then
   `49 / 50 < Real.cos (θ₂ - θ₁)` (angular span `< arccos(49/50) ≈ 11.48° < π/15`).
2. **Second-plane side cells (`j ∈ {2, 3}`, `second_plane_cell_cos_sub_gt`):**
   If `p, q ∈ InEquilateralHull` satisfy `dist p q = 1` and belong to
   `cell k θ₁ j ∩ cell k θ₂ j` with `j = 2 ∨ j = 3`, then
   `7 / 8 < Real.cos (θ₂ - θ₁)` (angular span `< arccos(7/8) ≈ 28.96° < π/6`).
3. **Wide-arc classification (`wide_arc_chord_mem_first_plane_side_cells`):**
   Whenever `Real.cos (θ₂ - θ₁) ≤ 7 / 8` (in particular for any two angles
   separated by `[π/6, 11π/6]` mod `2π`), any unit chord in `H₃(1/3)` blocking
   the same cell `j` at both `(k, θ₁)` and `(k, θ₂)` must lie in `j = 0 ∨ j = 1`,
   forcing first-plane squared span `≤ 14/25` and second-plane squared span `≥ 11/25`.
4. **First-plane near-antipodal & universal antipodal exclusion (`first_plane_cell_cos_sub_gt`,
   `no_unit_chord_blocks_antipodal_cell`):** Even on `j = 0 ∨ j = 1`, any unit chord
   in `cell k θ₁ j ∩ cell k θ₂ j` satisfies `-4999 / 5000 < Real.cos (θ₂ - θ₁)`.
   Consequently, for *every* `k : Fin 3`, *every* `θ : ℝ`, and *every* `j : Fin 5`,
   no unit chord in `H₃(1/3)` can belong to `cell k θ j ∩ cell k (θ + π) j`.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.BorsukLowDimension.ThreeContactAngularSpan

open ThreeContactAdaptiveFrames
open ThreeContactCellBounds
open DoubleTriangleSectors (contact)
open SimplePolytopeCert
open TruthMines.Core.Geometry.QuaternionRotation (mk4_0 mk4_1 mk4_2 mk4_3 norm_sq_eq_four)

local notation "E" => EuclideanSpace ℝ (Fin 4)

def ballValue (z p : R4) : ℝ :=
  (z 0 - p 0) ^ 2 + 3 * (z 1 - p 1) ^ 2 + (z 2 - p 2) ^ 2 + 3 * (z 3 - p 3) ^ 2

def InBalls (z : R4) : Prop :=
  ∀ m : Fin 4, ballValue z (site m).normalR ≤ (site m).d

/-! ## Soundness of interval-relaxed angular polytope certificates -/

noncomputable section

private lemma root_sq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

def shiftedScore (C σ : ℝ) (s : Int) (j : Fin 5) (z : R4) : ℝ :=
  let y2 : ℝ := C * z 2 + (s : ℝ) * σ * z 3
  let y3 : ℝ := -((s : ℝ) * σ / 3) * z 2 + C * z 3
  ![-2 * z 0 + 4 * z 1 + y2,
    -2 * z 0 - 4 * z 1 + y2,
    z 0 - 2 * y2 + 4 * y3,
    z 0 - 2 * y2 - 4 * y3,
    2 * z 0 + 2 * y2 - 3 / 10] j

private lemma shiftedScore_tripled (C σ : ℝ) (s : Int) (j : Fin 5) (z : R4) :
    shiftedScore C σ s j z =
      let r := scTripled j s
      (r.ca : ℝ) * z 0 + (r.cb : ℝ) * z 1 +
        (((r.cc3 : ℝ) * C + (r.cs3 : ℝ) * σ) / 3) * z 2 +
        (((r.ec3 : ℝ) * C + (r.es3 : ℝ) * σ) / 3) * z 3 +
        (r.k10 : ℝ) / 10 := by
  fin_cases j <;> (simp [shiftedScore, scTripled]; try ring)

lemma relaxHalfspace_holds {h : HalfspaceZ} {z : R4} (hh : h.holds z)
    (mult bump : Nat) : (relaxHalfspace h mult bump).holds z := by
  unfold HalfspaceZ.holds dotR HalfspaceZ.normalR at hh ⊢
  simp only [relaxHalfspace, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Int.cast_mul, Int.cast_add, Int.cast_natCast] at hh ⊢
  have hm : (0 : ℝ) ≤ (mult : ℝ) := Nat.cast_nonneg mult
  have hb : (0 : ℝ) ≤ (bump : ℝ) := Nat.cast_nonneg bump
  nlinarith

lemma rawTangent_holds {z : R4} (hz : InBalls z) (m : Fin 4) (u v w t : Int) :
    (rawTangent m u v w t).holds z := by
  have h := hz m
  simp only [ballValue, HalfspaceZ.normalR, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val] at h
  simp [rawTangent, HalfspaceZ.holds, dotR, HalfspaceZ.normalR]
  nlinarith only [h,
    sq_nonneg (16 * (z 0 - (site m).a0) - u),
    sq_nonneg (16 * (z 1 - (site m).a1) - v),
    sq_nonneg (16 * (z 2 - (site m).a2) - w),
    sq_nonneg (16 * (z 3 - (site m).a3) - t)]

private lemma inBalls_coord_bounds {z : R4} (hz : InBalls z) :
    |z 2| ≤ 2 ∧ |z 3| ≤ 5774 / 5000 := by
  have h0 := hz 0
  simp [ballValue, site, HalfspaceZ.normalR] at h0
  have hz2_sq : z 2 ^ 2 ≤ 2 ^ 2 := by nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 3)]
  have hz3_sq : z 3 ^ 2 ≤ (5774 / 5000 : ℝ) ^ 2 := by
    nlinarith [sq_nonneg (z 0), sq_nonneg (z 1), sq_nonneg (z 2)]
  exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' hz2_sq (by norm_num)),
    abs_le.mpr (abs_le_of_sq_le_sq' hz3_sq (by norm_num))⟩

private lemma bilinear_box_err {C σ cLo cHi sLo sHi α β u M : ℝ}
    (hC1 : cLo / 2000 ≤ C) (hC2 : C ≤ cHi / 2000)
    (hS1 : sLo / 2000 ≤ σ) (hS2 : σ ≤ sHi / 2000)
    (hu : |u| ≤ M) :
    (α * (cLo + cHi) + β * (sLo + sHi)) * u - 4000 * (α * C + β * σ) * u ≤
      (|α| * (cHi - cLo) + |β| * (sHi - sLo)) * M := by
  have hC_abs : |(cLo + cHi) - 4000 * C| ≤ cHi - cLo :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hS_abs : |(sLo + sHi) - 4000 * σ| ≤ sHi - sLo :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  have hC_nn : 0 ≤ cHi - cLo := by linarith
  have hS_nn : 0 ≤ sHi - sLo := by linarith
  have hcomb_abs : |α * ((cLo + cHi) - 4000 * C) + β * ((sLo + sHi) - 4000 * σ)| ≤
      |α| * (cHi - cLo) + |β| * (sHi - sLo) := by
    calc
      |α * ((cLo + cHi) - 4000 * C) + β * ((sLo + sHi) - 4000 * σ)|
          ≤ |α * ((cLo + cHi) - 4000 * C)| + |β * ((sLo + sHi) - 4000 * σ)| :=
            abs_add_le _ _
      _ = |α| * |(cLo + cHi) - 4000 * C| + |β| * |(sLo + sHi) - 4000 * σ| := by
            rw [abs_mul, abs_mul]
      _ ≤ |α| * (cHi - cLo) + |β| * (sHi - sLo) :=
            add_le_add (mul_le_mul_of_nonneg_left hC_abs (abs_nonneg α))
              (mul_le_mul_of_nonneg_left hS_abs (abs_nonneg β))
  have hprod : |(α * ((cLo + cHi) - 4000 * C) + β * ((sLo + sHi) - 4000 * σ)) * u| ≤
      (|α| * (cHi - cLo) + |β| * (sHi - sLo)) * M := by
    rw [abs_mul]
    exact mul_le_mul hcomb_abs hu (abs_nonneg u) (by positivity)
  have hrew : (α * (cLo + cHi) + β * (sLo + sHi)) * u - 4000 * (α * C + β * σ) * u =
      (α * ((cLo + cHi) - 4000 * C) + β * ((sLo + sHi) - 4000 * σ)) * u := by ring
  rw [hrew]
  exact (le_abs_self _).trans hprod

private lemma int_ceil_div_5000 (n : Int) : (n : ℝ) / 5000 ≤ (((n + 4999) / 5000 : Int) : ℝ) := by
  have hdiv : n ≤ 5000 * ((n + 4999) / 5000) := by omega
  have hcast : (n : ℝ) ≤ 5000 * (((n + 4999) / 5000 : Int) : ℝ) := by exact_mod_cast hdiv
  linarith

lemma rawWall_holds {cid : Fin 5} {C σ : ℝ} {cLo cHi sLo sHi : Int} {z : R4}
    (hz : InBalls z)
    (hC1 : (cLo : ℝ) / 2000 ≤ C) (hC2 : C ≤ (cHi : ℝ) / 2000)
    (hS1 : (sLo : ℝ) / 2000 ≤ σ) (hS2 : σ ≤ (sHi : ℝ) / 2000)
    (hpos : ∀ j : Fin 5, shiftedScore C σ 1 j z ≤ shiftedScore C σ 1 cid z)
    (hneg : ∀ j : Fin 5, shiftedScore C σ (-1) j z ≤ shiftedScore C σ (-1) cid z)
    (idx : Fin 8) :
    (rawWall cid cLo cHi sLo sHi idx).holds z := by
  obtain ⟨hz2, hz3⟩ := inBalls_coord_bounds hz
  let p := wallPair cid idx
  have hs_le : shiftedScore C σ p.1 p.2 z ≤ shiftedScore C σ p.1 cid z := by
    have hp1 : p.1 = 1 ∨ p.1 = -1 := by
      dsimp [p, wallPair]
      split_ifs <;> (fin_cases idx <;> simp)
    rcases hp1 with hs1 | hsm1
    · rw [hs1]; exact hpos p.2
    · rw [hsm1]; exact hneg p.2
  rw [shiftedScore_tripled, shiftedScore_tripled] at hs_le
  dsimp only at hs_le
  let c0 := scTripled cid p.1
  let cj := scTripled p.2 p.1
  have herr2 := bilinear_box_err (α := ((cj.cc3 - c0.cc3 : Int) : ℝ))
    (β := ((cj.cs3 - c0.cs3 : Int) : ℝ)) hC1 hC2 hS1 hS2 hz2
  have herr3 := bilinear_box_err (α := ((cj.ec3 - c0.ec3 : Int) : ℝ))
    (β := ((cj.es3 - c0.es3 : Int) : ℝ)) hC1 hC2 hS1 hS2 hz3
  unfold rawWall HalfspaceZ.holds dotR HalfspaceZ.normalR
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  have hceil := int_ceil_div_5000
    ((((cj.ec3 - c0.ec3).natAbs : Int) * (cHi - cLo) +
      ((cj.es3 - c0.es3).natAbs : Int) * (sHi - sLo)) * 5774)
  push_cast at herr2 herr3 hceil ⊢
  dsimp only [c0, cj, p] at herr2 herr3 hceil
  linarith

private lemma angularBox_diam_le {cid : Fin 5} {b : AngularBox} (hv : b.valid cid = true)
    {C σ : ℝ} (hS_nn : 0 ≤ σ) (hE : C ^ 2 + σ ^ 2 / 3 = 1)
    (hC1 : (b.cLo : ℝ) / 2000 ≤ C) (hC2 : C ≤ (b.cHi : ℝ) / 2000)
    {z w : R4} (hz : InBalls z) (hw : InBalls w)
    (hzp : ∀ j, shiftedScore C σ 1 j z ≤ shiftedScore C σ 1 cid z)
    (hzn : ∀ j, shiftedScore C σ (-1) j z ≤ shiftedScore C σ (-1) cid z)
    (hwp : ∀ j, shiftedScore C σ 1 j w ≤ shiftedScore C σ 1 cid w)
    (hwn : ∀ j, shiftedScore C σ (-1) j w ≤ shiftedScore C σ (-1) cid w) :
    distSqG metricFull.gR4 z w ≤ 998 / 1000 := by
  unfold AngularBox.valid at hv
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
  rcases hv with ⟨⟨⟨⟨⟨⟨hcLo0, _⟩, hsLo0⟩, hsLoHi⟩, hsLo_sq⟩, hsHi_sq⟩, hchk⟩
  have hC_nn : 0 ≤ C := le_trans (by positivity : (0 : ℝ) ≤ (b.cLo : ℝ) / 2000) hC1
  have hcLoR : (0 : ℝ) ≤ (b.cLo : ℝ) := by exact_mod_cast hcLo0
  have hsLoR : (0 : ℝ) ≤ (b.sLo : ℝ) := by exact_mod_cast hsLo0
  have hsHiR : (0 : ℝ) ≤ (b.sHi : ℝ) := by
    exact_mod_cast le_trans hsLo0 hsLoHi
  have hC_le_hi_sq : C ^ 2 ≤ ((b.cHi : ℝ) / 2000) ^ 2 :=
    pow_le_pow_left₀ hC_nn hC2 2
  have hC_ge_lo_sq : ((b.cLo : ℝ) / 2000) ^ 2 ≤ C ^ 2 :=
    pow_le_pow_left₀ (by positivity) hC1 2
  have hsLo_sqR : (b.sLo : ℝ) ^ 2 ≤ 3 * (2000 ^ 2 - (b.cHi : ℝ) ^ 2) := by
    exact_mod_cast hsLo_sq
  have hsHi_sqR : 3 * (2000 ^ 2 - (b.cLo : ℝ) ^ 2) ≤ (b.sHi : ℝ) ^ 2 := by
    exact_mod_cast hsHi_sq
  have hS1 : (b.sLo : ℝ) / 2000 ≤ σ := by
    have hsq : ((b.sLo : ℝ) / 2000) ^ 2 ≤ σ ^ 2 := by
      have hsig : σ ^ 2 = 3 * (1 - C ^ 2) := by linarith
      rw [hsig]; nlinarith
    nlinarith [sq_nonneg (σ - (b.sLo : ℝ) / 2000)]
  have hS2 : σ ≤ (b.sHi : ℝ) / 2000 := by
    have hsq : σ ^ 2 ≤ ((b.sHi : ℝ) / 2000) ^ 2 := by
      have hsig : σ ^ 2 = 3 * (1 - C ^ 2) := by linarith
      rw [hsig]; nlinarith
    nlinarith [sq_nonneg ((b.sHi : ℝ) / 2000 - σ)]
  have hf {u : R4} (hu : InBalls u)
      (hup : ∀ j, shiftedScore C σ 1 j u ≤ shiftedScore C σ 1 cid u)
      (hun : ∀ j, shiftedScore C σ (-1) j u ≤ shiftedScore C σ (-1) cid u) :
      ∀ h ∈ (b.polyCert cid).facets.toList, h.holds u := by
    intro h hh
    change h ∈ (b.cuts.map (angularFacet cid b.cLo b.cHi b.sLo b.sHi)).toList at hh
    rw [BTree.toList_map, List.mem_map] at hh
    obtain ⟨c, _, rfl⟩ := hh
    cases c with
    | wall idx mult bump =>
        exact relaxHalfspace_holds (rawWall_holds hu hC1 hC2 hS1 hS2 hup hun idx) mult bump
    | tangent m u0 v0 w0 t0 mult bump =>
        exact relaxHalfspace_holds (rawTangent_holds hu m u0 v0 w0 t0) mult bump
  have hd := (b.polyCert cid).diam_le hchk (hf hz hzp hzn) (hf hw hwp hwn)
  simpa [AngularBox.polyCert, metricFull, MetricBoundZ.D2] using hd

private lemma boxesCover_exists (cid : Fin 5) :
    ∀ (bs : List AngularBox) (cur top : Int) {C : ℝ},
      boxesCover cid cur top bs = true →
      (cur : ℝ) / 2000 ≤ C → C ≤ (top : ℝ) / 2000 →
      ∃ b ∈ bs, b.valid cid = true ∧ (b.cLo : ℝ) / 2000 ≤ C ∧ C ≤ (b.cHi : ℝ) / 2000
  | [], _, _, _, h, _, _ => by simp [boxesCover] at h
  | [b], cur, top, C, h, hcur, htop => by
      simp only [boxesCover, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hlo, hhi⟩, hv⟩
      have hloR : (b.cLo : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hlo
      have hhiR : (top : ℝ) ≤ (b.cHi : ℝ) := by exact_mod_cast hhi
      exact ⟨b, List.Mem.head _, hv, by linarith, by linarith⟩
  | b :: b' :: bs, cur, top, C, h, hcur, htop => by
      simp only [boxesCover, Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with ⟨⟨hlo, hv⟩, hrest⟩
      have hloR : (b.cLo : ℝ) ≤ (cur : ℝ) := by exact_mod_cast hlo
      rcases le_total C ((b.cHi : ℝ) / 2000) with hle | hge
      · exact ⟨b, List.Mem.head _, hv, by linarith, hle⟩
      · obtain ⟨b0, hb0, hv0, h1, h2⟩ :=
          boxesCover_exists cid (b' :: bs) b.cHi top hrest hge htop
        exact ⟨b0, List.Mem.tail _ hb0, hv0, h1, h2⟩

/-! ## Mid-angle trigonometric reduction and connection to `frameCoords` -/

private lemma frameCoords_add_two_pi (k : Fin 3) (θ : ℝ) (x : E) :
    frameCoords k (θ + 2 * Real.pi) x = frameCoords k θ x := by
  ext j; fin_cases j <;> simp [frameCoords, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma cell_add_two_pi (k : Fin 3) (θ : ℝ) (j : Fin 5) :
    cell k (θ + 2 * Real.pi) j = cell k θ j := by
  ext x; simp only [cell, score, frameCoords_add_two_pi]

private lemma exists_mid_angle (θ₁ θ₂ : ℝ) :
    ∃ φ η : ℝ, 0 ≤ Real.cos η ∧ 0 ≤ Real.sin η ∧
      2 * Real.cos η ^ 2 - 1 = Real.cos (θ₂ - θ₁) ∧
      ((∀ k j, cell k (φ + η) j = cell k θ₂ j ∧ cell k (φ - η) j = cell k θ₁ j) ∨
       (∀ k j, cell k (φ + η) j = cell k θ₁ j ∧ cell k (φ - η) j = cell k θ₂ j)) := by
  let φ₀ : ℝ := (θ₁ + θ₂) / 2
  let η₀ : ℝ := (θ₂ - θ₁) / 2
  have hsum : φ₀ + η₀ = θ₂ := by dsimp [φ₀, η₀]; ring
  have hdiff : φ₀ - η₀ = θ₁ := by dsimp [φ₀, η₀]; ring
  have htwo : 2 * Real.cos η₀ ^ 2 - 1 = Real.cos (θ₂ - θ₁) := by
    rw [← Real.cos_two_mul, show 2 * η₀ = θ₂ - θ₁ by dsimp [η₀]; ring]
  rcases le_total 0 (Real.cos η₀) with hc | hc
  · rcases le_total 0 (Real.sin η₀) with hs | hs
    · refine ⟨φ₀, η₀, hc, hs, htwo, Or.inl fun k j => ?_⟩
      rw [hsum, hdiff]; exact ⟨rfl, rfl⟩
    · refine ⟨φ₀, -η₀, by rwa [Real.cos_neg], by rw [Real.sin_neg]; linarith,
        by rwa [Real.cos_neg], Or.inr fun k j => ?_⟩
      rw [show φ₀ + -η₀ = θ₁ by linarith, show φ₀ - -η₀ = θ₂ by linarith]
      exact ⟨rfl, rfl⟩
  · let φ₁ : ℝ := φ₀ + Real.pi
    let η₁ : ℝ := η₀ + Real.pi
    have hc1 : 0 ≤ Real.cos η₁ := by dsimp [η₁]; rw [Real.cos_add_pi]; linarith
    have hsq1 : Real.cos η₁ ^ 2 = Real.cos η₀ ^ 2 := by
      dsimp [η₁]; rw [Real.cos_add_pi]; ring
    rcases le_total 0 (Real.sin η₁) with hs1 | hs1
    · refine ⟨φ₁, η₁, hc1, hs1, by rw [hsq1]; exact htwo, Or.inl fun k j => ?_⟩
      have hp : φ₁ + η₁ = θ₂ + 2 * Real.pi := by dsimp [φ₁, η₁]; linarith
      have hm : φ₁ - η₁ = θ₁ := by dsimp [φ₁, η₁]; linarith
      rw [hp, hm, cell_add_two_pi]; exact ⟨rfl, rfl⟩
    · refine ⟨φ₁, -η₁, by rwa [Real.cos_neg], by rw [Real.sin_neg]; linarith,
        by rw [Real.cos_neg, hsq1]; exact htwo, Or.inr fun k j => ?_⟩
      have hp : φ₁ + -η₁ = θ₁ := by dsimp [φ₁, η₁]; linarith
      have hm : φ₁ - -η₁ = θ₂ + 2 * Real.pi := by dsimp [φ₁, η₁]; linarith
      rw [hp, hm, cell_add_two_pi]; exact ⟨rfl, rfl⟩

private lemma frameCoords_zero_eq (θ : ℝ) (x : E) :
    frameCoords 0 θ x =
      ![2 * Real.sqrt 3 * x 0, 2 * x 1,
        2 * Real.sqrt 3 * (Real.cos θ * x 2 + Real.sin θ * x 3),
        2 * (-Real.sin θ * x 2 + Real.cos θ * x 3)] := by
  ext j; fin_cases j <;> simp [frameCoords]

lemma frameCoords_zero_inBalls {x : E} (hx : InEquilateralHull x) (θ : ℝ) :
    InBalls (frameCoords 0 θ x) := by
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hp2 : (2 * Real.sqrt 3 * (Real.cos θ * x 2 + Real.sin θ * x 3)) ^ 2 +
      3 * (2 * (-Real.sin θ * x 2 + Real.cos θ * x 3)) ^ 2 =
      12 * (x 2 ^ 2 + x 3 ^ 2) := by
    ring_nf; rw [root_sq]
    linear_combination 12 * (x 2 ^ 2 + x 3 ^ 2) * hsc
  have hnorm : ‖x‖ ^ 2 ≤ 1 / 3 := hx.1
  rw [norm_sq_eq_four] at hnorm
  have hd : ∀ i : Fin 3, dist x (contact false i) ^ 2 ≤ 1 := fun i => by
    have h1 := hx.2 i
    nlinarith [dist_nonneg (x := x) (y := contact false i)]
  rw [frameCoords_zero_eq]
  intro m
  fin_cases m
  · simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0) ^ 2 + 3 * (2 * x 1) ^ 2 = 12 * (x 0 ^ 2 + x 1 ^ 2) := by
      ring_nf; rw [root_sq]; ring
    linarith
  · have h0 := hd 0
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h0; simp [contact] at h0
    simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0 - 2) ^ 2 + 3 * (2 * x 1) ^ 2 =
        12 * ((x 0 - Real.sqrt 3 / 3) ^ 2 + x 1 ^ 2) := by
      ring_nf; rw [root_sq]; ring
    linarith
  · have h1 := hd 1
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h1; simp [contact] at h1
    simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0 - -1) ^ 2 + 3 * (2 * x 1 - 1) ^ 2 =
        12 * ((x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - 1 / 2) ^ 2) := by
      ring_nf; rw [root_sq]; ring
    have h1' : (x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - 1 / 2) ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by
      convert h1 using 3; ring
    linarith
  · have h2 := hd 2
    rw [dist_eq_norm_sub, norm_sq_eq_four] at h2; simp [contact] at h2
    simp [ballValue, site, HalfspaceZ.normalR]
    have hp1 : (2 * Real.sqrt 3 * x 0 - -1) ^ 2 + 3 * (2 * x 1 - -1) ^ 2 =
        12 * ((x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - -(1 / 2)) ^ 2) := by
      ring_nf; rw [root_sq]; ring
    have h2' : (x 0 - -(Real.sqrt 3 / 6)) ^ 2 + (x 1 - -(1 / 2)) ^ 2 + x 2 ^ 2 + x 3 ^ 2 ≤ 1 := by
      convert h2 using 3; ring
    linarith

lemma dist_sq_eq_metricFull (φ : ℝ) (x y : E) :
    dist x y ^ 2 = distSqG metricFull.gR4 (frameCoords 0 φ x) (frameCoords 0 φ y) := by
  have hsc : Real.sin φ ^ 2 + Real.cos φ ^ 2 = 1 := Real.sin_sq_add_cos_sq φ
  rw [frameCoords_zero_eq φ x, frameCoords_zero_eq φ y, dist_eq_norm_sub, norm_sq_eq_four]
  simp only [PiLp.sub_apply, distSqG, metricFull, MetricBoundZ.gR4,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Nat.cast_one, Nat.cast_ofNat]
  ring_nf; rw [root_sq]
  linear_combination -(((x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2)) * hsc

lemma score_zero_add_eta (φ η : ℝ) (x : E) (j : Fin 5) :
    score 0 (φ + η) x j =
      shiftedScore (Real.cos η) (Real.sqrt 3 * Real.sin η) 1 j (frameCoords 0 φ x) := by
  have h2 : frameCoords 0 (φ + η) x 2 =
      Real.cos η * frameCoords 0 φ x 2 + (Real.sqrt 3 * Real.sin η) * frameCoords 0 φ x 3 := by
    rw [frameCoords_zero_eq (φ + η) x, frameCoords_zero_eq φ x]
    simp only [Matrix.cons_val, Real.cos_add, Real.sin_add]
    ring
  have h3 : frameCoords 0 (φ + η) x 3 =
      -((Real.sqrt 3 * Real.sin η) / 3) * frameCoords 0 φ x 2 +
        Real.cos η * frameCoords 0 φ x 3 := by
    rw [frameCoords_zero_eq (φ + η) x, frameCoords_zero_eq φ x]
    simp only [Matrix.cons_val, Real.cos_add, Real.sin_add]
    ring_nf; rw [root_sq]; ring
  have h0 : frameCoords 0 (φ + η) x 0 = frameCoords 0 φ x 0 := by simp [frameCoords]
  have h1 : frameCoords 0 (φ + η) x 1 = frameCoords 0 φ x 1 := by simp [frameCoords]
  fin_cases j <;> simp [score, shiftedScore, h0, h1, h2, h3]

lemma score_zero_sub_eta (φ η : ℝ) (x : E) (j : Fin 5) :
    score 0 (φ - η) x j =
      shiftedScore (Real.cos η) (Real.sqrt 3 * Real.sin η) (-1) j (frameCoords 0 φ x) := by
  have h := score_zero_add_eta φ (-η) x j
  rw [show φ + -η = φ - η by ring, Real.cos_neg, Real.sin_neg] at h
  rw [h]
  fin_cases j <;> simp [shiftedScore]

def flipSecond (z : R4) : R4 := ![z 0, -z 1, z 2, z 3]

lemma flipSecond_inBalls {z : R4} (hz : InBalls z) : InBalls (flipSecond z) := by
  intro m
  fin_cases m
  · have h := hz 0; simp [flipSecond, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith
  · have h := hz 1; simp [flipSecond, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith
  · have h := hz 3; simp [flipSecond, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith
  · have h := hz 2; simp [flipSecond, ballValue, site, HalfspaceZ.normalR] at h ⊢; linarith

lemma flipSecond_distSqG (z w : R4) :
    distSqG metricFull.gR4 (flipSecond z) (flipSecond w) = distSqG metricFull.gR4 z w := by
  simp [distSqG, flipSecond, metricFull, MetricBoundZ.gR4]; ring

private def flipFourth (z : R4) : R4 := ![z 0, z 1, z 2, -z 3]

private lemma flipFourth_inBalls {z : R4} (hz : InBalls z) : InBalls (flipFourth z) := by
  intro m
  have h := hz m
  fin_cases m <;> simp [flipFourth, ballValue, site, HalfspaceZ.normalR] at h ⊢ <;> linarith

private lemma flipFourth_distSqG (z w : R4) :
    distSqG metricFull.gR4 (flipFourth z) (flipFourth w) = distSqG metricFull.gR4 z w := by
  simp [distSqG, flipFourth, metricFull, MetricBoundZ.gR4]; ring

lemma inEquilateralHull_rot (m : Fin 3) {x : E} (hx : InEquilateralHull x) :
    InEquilateralHull (rotFirstPlane m x) := by
  refine ⟨by rw [rotFirstPlane_norm]; exact hx.1, fun i => ?_⟩
  have hc : contact false i = rotFirstPlane m (contact false (i - m)) := by
    rw [rotFirstPlane_contact, sub_add_cancel]
  rw [hc, (rotFirstPlane m).dist_eq]
  exact hx.2 (i - m)

/-! ## Main universal continuous angular-span theorems -/

/-- Any unit chord `(p, q)` in `H₃(1/3)` blocking the middle cell (`j = 4`) at both
`(k, θ₁)` and `(k, θ₂)` satisfies `49 / 50 < Real.cos (θ₂ - θ₁)`
(angular span strictly less than `arccos(49/50) ≈ 11.48°`). -/
theorem middle_cell_cos_sub_gt (k : Fin 3) {θ₁ θ₂ : ℝ} {p q : E}
    (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (hpc1 : p ∈ cell k θ₁ 4) (hqc1 : q ∈ cell k θ₁ 4)
    (hpc2 : p ∈ cell k θ₂ 4) (hqc2 : q ∈ cell k θ₂ 4)
    (hd : dist p q = 1) :
    49 / 50 < Real.cos (θ₂ - θ₁) := by
  by_contra hle
  push Not at hle
  let p' : E := rotFirstPlane (-k) p
  let q' : E := rotFirstPlane (-k) q
  have hp' : InEquilateralHull p' := inEquilateralHull_rot (-k) hp
  have hq' : InEquilateralHull q' := inEquilateralHull_rot (-k) hq
  have hd' : dist p' q' = 1 := by rw [(rotFirstPlane (-k)).dist_eq]; exact hd
  have hrot_cell : ∀ θ : ℝ, ∀ x : E, x ∈ cell k θ 4 → rotFirstPlane (-k) x ∈ cell 0 θ 4 := by
    intro θ x hx
    have : rotFirstPlane (-k) x ∈ cell (k + (-k)) θ 4 :=
      (mem_cell_rotFirstPlane_iff k (-k) θ 4 x).mpr hx
    simpa only [add_neg_cancel] using this
  have hp'1 := hrot_cell θ₁ p hpc1
  have hq'1 := hrot_cell θ₁ q hqc1
  have hp'2 := hrot_cell θ₂ p hpc2
  have hq'2 := hrot_cell θ₂ q hqc2
  obtain ⟨φ, η, hC_nn, hS_nn0, hcos2, hcells⟩ := exists_mid_angle θ₁ θ₂
  have hpp : p' ∈ cell 0 (φ + η) 4 ∧ p' ∈ cell 0 (φ - η) 4 ∧
      q' ∈ cell 0 (φ + η) 4 ∧ q' ∈ cell 0 (φ - η) 4 := by
    rcases hcells with h1 | h2
    · rw [(h1 0 4).1, (h1 0 4).2]; exact ⟨hp'2, hp'1, hq'2, hq'1⟩
    · rw [(h2 0 4).1, (h2 0 4).2]; exact ⟨hp'1, hp'2, hq'1, hq'2⟩
  let C : ℝ := Real.cos η
  let σ : ℝ := Real.sqrt 3 * Real.sin η
  have hS_nn : 0 ≤ σ := mul_nonneg (Real.sqrt_nonneg 3) hS_nn0
  have hE : C ^ 2 + σ ^ 2 / 3 = 1 := by
    dsimp [C, σ]; rw [mul_pow, root_sq]
    have := Real.sin_sq_add_cos_sq η; linarith
  have hC_top : C ≤ (1990 : Int) / 2000 := by
    have hCsq : C ^ 2 ≤ 99 / 100 := by dsimp [C]; linarith
    have htop_sq : (99 / 100 : ℝ) ≤ ((1990 : ℝ) / 2000) ^ 2 := by norm_num
    nlinarith [sq_nonneg ((1990 : ℝ) / 2000 - C)]
  obtain ⟨b, _, hv, hC1, hC2⟩ :=
    boxesCover_exists 4 middleBoxes 0 1990 middleBoxes_checked
      (by simpa using hC_nn) hC_top
  let z := frameCoords 0 φ p'
  let w := frameCoords 0 φ q'
  have hzp : ∀ j, shiftedScore C σ 1 j z ≤ shiftedScore C σ 1 4 z := fun j => by
    rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.1 j
  have hzn : ∀ j, shiftedScore C σ (-1) j z ≤ shiftedScore C σ (-1) 4 z := fun j => by
    rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.1 j
  have hwp : ∀ j, shiftedScore C σ 1 j w ≤ shiftedScore C σ 1 4 w := fun j => by
    rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.2.2.1 j
  have hwn : ∀ j, shiftedScore C σ (-1) j w ≤ shiftedScore C σ (-1) 4 w := fun j => by
    rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.2.2 j
  have hdiam := angularBox_diam_le hv hS_nn hE hC1 hC2
    (frameCoords_zero_inBalls hp' φ) (frameCoords_zero_inBalls hq' φ) hzp hzn hwp hwn
  rw [← dist_sq_eq_metricFull φ p' q', hd'] at hdiam
  norm_num at hdiam

/-- Any unit chord `(p, q)` in `H₃(1/3)` blocking a second-plane side cell (`j = 2 ∨ j = 3`)
at both `(k, θ₁)` and `(k, θ₂)` satisfies `7 / 8 < Real.cos (θ₂ - θ₁)`
(angular span strictly less than `arccos(7/8) ≈ 28.96° < π/6`). -/
theorem second_plane_cell_cos_sub_gt (k : Fin 3) {j : Fin 5} (hj : j = 2 ∨ j = 3)
    {θ₁ θ₂ : ℝ} {p q : E}
    (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (hpc1 : p ∈ cell k θ₁ j) (hqc1 : q ∈ cell k θ₁ j)
    (hpc2 : p ∈ cell k θ₂ j) (hqc2 : q ∈ cell k θ₂ j)
    (hd : dist p q = 1) :
    7 / 8 < Real.cos (θ₂ - θ₁) := by
  by_contra hle
  push Not at hle
  let p' : E := rotFirstPlane (-k) p
  let q' : E := rotFirstPlane (-k) q
  have hp' : InEquilateralHull p' := inEquilateralHull_rot (-k) hp
  have hq' : InEquilateralHull q' := inEquilateralHull_rot (-k) hq
  have hd' : dist p' q' = 1 := by rw [(rotFirstPlane (-k)).dist_eq]; exact hd
  have hrot_cell : ∀ θ : ℝ, ∀ x : E, x ∈ cell k θ j → rotFirstPlane (-k) x ∈ cell 0 θ j := by
    intro θ x hx
    have : rotFirstPlane (-k) x ∈ cell (k + (-k)) θ j :=
      (mem_cell_rotFirstPlane_iff k (-k) θ j x).mpr hx
    simpa only [add_neg_cancel] using this
  have hp'1 := hrot_cell θ₁ p hpc1
  have hq'1 := hrot_cell θ₁ q hqc1
  have hp'2 := hrot_cell θ₂ p hpc2
  have hq'2 := hrot_cell θ₂ q hqc2
  obtain ⟨φ, η, hC_nn, hS_nn0, hcos2, hcells⟩ := exists_mid_angle θ₁ θ₂
  have hpp : p' ∈ cell 0 (φ + η) j ∧ p' ∈ cell 0 (φ - η) j ∧
      q' ∈ cell 0 (φ + η) j ∧ q' ∈ cell 0 (φ - η) j := by
    rcases hcells with h1 | h2
    · rw [(h1 0 j).1, (h1 0 j).2]; exact ⟨hp'2, hp'1, hq'2, hq'1⟩
    · rw [(h2 0 j).1, (h2 0 j).2]; exact ⟨hp'1, hp'2, hq'1, hq'2⟩
  let C : ℝ := Real.cos η
  let σ : ℝ := Real.sqrt 3 * Real.sin η
  have hS_nn : 0 ≤ σ := mul_nonneg (Real.sqrt_nonneg 3) hS_nn0
  have hE : C ^ 2 + σ ^ 2 / 3 = 1 := by
    dsimp [C, σ]; rw [mul_pow, root_sq]
    have := Real.sin_sq_add_cos_sq η; linarith
  have hC_top : C ≤ (1937 : Int) / 2000 := by
    have hCsq : C ^ 2 ≤ 15 / 16 := by dsimp [C]; linarith
    have htop_sq : (15 / 16 : ℝ) ≤ ((1937 : ℝ) / 2000) ^ 2 := by norm_num
    nlinarith [sq_nonneg ((1937 : ℝ) / 2000 - C)]
  obtain ⟨b, _, hv, hC1, hC2⟩ :=
    boxesCover_exists 2 secondSideBoxes 0 1937 secondSideBoxes_checked
      (by simpa using hC_nn) hC_top
  let z := frameCoords 0 φ p'
  let w := frameCoords 0 φ q'
  rcases hj with rfl | rfl
  · have hzp : ∀ l, shiftedScore C σ 1 l z ≤ shiftedScore C σ 1 2 z := fun l => by
      rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.1 l
    have hzn : ∀ l, shiftedScore C σ (-1) l z ≤ shiftedScore C σ (-1) 2 z := fun l => by
      rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.1 l
    have hwp : ∀ l, shiftedScore C σ 1 l w ≤ shiftedScore C σ 1 2 w := fun l => by
      rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.2.2.1 l
    have hwn : ∀ l, shiftedScore C σ (-1) l w ≤ shiftedScore C σ (-1) 2 w := fun l => by
      rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.2.2 l
    have hdiam := angularBox_diam_le hv hS_nn hE hC1 hC2
      (frameCoords_zero_inBalls hp' φ) (frameCoords_zero_inBalls hq' φ) hzp hzn hwp hwn
    rw [← dist_sq_eq_metricFull φ p' q', hd'] at hdiam
    norm_num at hdiam
  · let perm : Fin 5 → Fin 5 := ![0, 1, 3, 2, 4]
    have hflip : ∀ (u : R4) (s : Int) (l : Fin 5),
        shiftedScore C σ s l (flipFourth u) = shiftedScore C σ (-s) (perm l) u := by
      intro u s l; fin_cases l <;> (simp [perm, flipFourth, shiftedScore]; try ring)
    have hzp : ∀ l, shiftedScore C σ 1 l (flipFourth z) ≤ shiftedScore C σ 1 2 (flipFourth z) := by
      intro l; rw [hflip z 1 l, hflip z 1 2]
      change shiftedScore C σ (-1) (perm l) z ≤ shiftedScore C σ (-1) 3 z
      rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.1 (perm l)
    have hzn : ∀ l, shiftedScore C σ (-1) l (flipFourth z) ≤
        shiftedScore C σ (-1) 2 (flipFourth z) := by
      intro l; rw [hflip z (-1) l, hflip z (-1) 2, neg_neg]
      change shiftedScore C σ 1 (perm l) z ≤ shiftedScore C σ 1 3 z
      rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.1 (perm l)
    have hwp : ∀ l, shiftedScore C σ 1 l (flipFourth w) ≤ shiftedScore C σ 1 2 (flipFourth w) := by
      intro l; rw [hflip w 1 l, hflip w 1 2]
      change shiftedScore C σ (-1) (perm l) w ≤ shiftedScore C σ (-1) 3 w
      rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.2.2 (perm l)
    have hwn : ∀ l, shiftedScore C σ (-1) l (flipFourth w) ≤
        shiftedScore C σ (-1) 2 (flipFourth w) := by
      intro l; rw [hflip w (-1) l, hflip w (-1) 2, neg_neg]
      change shiftedScore C σ 1 (perm l) w ≤ shiftedScore C σ 1 3 w
      rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.2.2.1 (perm l)
    have hdiam := angularBox_diam_le hv hS_nn hE hC1 hC2
      (flipFourth_inBalls (frameCoords_zero_inBalls hp' φ))
      (flipFourth_inBalls (frameCoords_zero_inBalls hq' φ)) hzp hzn hwp hwn
    rw [flipFourth_distSqG, ← dist_sq_eq_metricFull φ p' q', hd'] at hdiam
    norm_num at hdiam

/-- Any unit chord `(p, q)` in `H₃(1/3)` blocking a first-plane side cell (`j = 0 ∨ j = 1`)
at both `(k, θ₁)` and `(k, θ₂)` satisfies `-4999 / 5000 < Real.cos (θ₂ - θ₁)`. -/
theorem first_plane_cell_cos_sub_gt (k : Fin 3) {j : Fin 5} (hj : j = 0 ∨ j = 1)
    {θ₁ θ₂ : ℝ} {p q : E}
    (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (hpc1 : p ∈ cell k θ₁ j) (hqc1 : q ∈ cell k θ₁ j)
    (hpc2 : p ∈ cell k θ₂ j) (hqc2 : q ∈ cell k θ₂ j)
    (hd : dist p q = 1) :
    -4999 / 5000 < Real.cos (θ₂ - θ₁) := by
  by_contra hle
  push Not at hle
  let p' : E := rotFirstPlane (-k) p
  let q' : E := rotFirstPlane (-k) q
  have hp' : InEquilateralHull p' := inEquilateralHull_rot (-k) hp
  have hq' : InEquilateralHull q' := inEquilateralHull_rot (-k) hq
  have hd' : dist p' q' = 1 := by rw [(rotFirstPlane (-k)).dist_eq]; exact hd
  have hrot_cell : ∀ θ : ℝ, ∀ x : E, x ∈ cell k θ j → rotFirstPlane (-k) x ∈ cell 0 θ j := by
    intro θ x hx
    have : rotFirstPlane (-k) x ∈ cell (k + (-k)) θ j :=
      (mem_cell_rotFirstPlane_iff k (-k) θ j x).mpr hx
    simpa only [add_neg_cancel] using this
  have hp'1 := hrot_cell θ₁ p hpc1
  have hq'1 := hrot_cell θ₁ q hqc1
  have hp'2 := hrot_cell θ₂ p hpc2
  have hq'2 := hrot_cell θ₂ q hqc2
  obtain ⟨φ, η, hC_nn, hS_nn0, hcos2, hcells⟩ := exists_mid_angle θ₁ θ₂
  have hpp : p' ∈ cell 0 (φ + η) j ∧ p' ∈ cell 0 (φ - η) j ∧
      q' ∈ cell 0 (φ + η) j ∧ q' ∈ cell 0 (φ - η) j := by
    rcases hcells with h1 | h2
    · rw [(h1 0 j).1, (h1 0 j).2]; exact ⟨hp'2, hp'1, hq'2, hq'1⟩
    · rw [(h2 0 j).1, (h2 0 j).2]; exact ⟨hp'1, hp'2, hq'1, hq'2⟩
  let C : ℝ := Real.cos η
  let σ : ℝ := Real.sqrt 3 * Real.sin η
  have hS_nn : 0 ≤ σ := mul_nonneg (Real.sqrt_nonneg 3) hS_nn0
  have hE : C ^ 2 + σ ^ 2 / 3 = 1 := by
    dsimp [C, σ]; rw [mul_pow, root_sq]
    have := Real.sin_sq_add_cos_sq η; linarith
  have hC1 : (firstSideAntipodal.cLo : ℝ) / 2000 ≤ C := by
    change (0 : Int) / (2000 : ℝ) ≤ C; simpa using hC_nn
  have hC2 : C ≤ (firstSideAntipodal.cHi : ℝ) / 2000 := by
    change C ≤ (20 : Int) / (2000 : ℝ)
    have hCsq : C ^ 2 ≤ ((20 : ℝ) / 2000) ^ 2 := by dsimp [C]; linarith
    nlinarith [sq_nonneg ((20 : ℝ) / 2000 - C)]
  let z := frameCoords 0 φ p'
  let w := frameCoords 0 φ q'
  rcases hj with rfl | rfl
  · have hzp : ∀ l, shiftedScore C σ 1 l z ≤ shiftedScore C σ 1 0 z := fun l => by
      rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.1 l
    have hzn : ∀ l, shiftedScore C σ (-1) l z ≤ shiftedScore C σ (-1) 0 z := fun l => by
      rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.1 l
    have hwp : ∀ l, shiftedScore C σ 1 l w ≤ shiftedScore C σ 1 0 w := fun l => by
      rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.2.2.1 l
    have hwn : ∀ l, shiftedScore C σ (-1) l w ≤ shiftedScore C σ (-1) 0 w := fun l => by
      rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.2.2 l
    have hdiam := angularBox_diam_le firstSideAntipodal_valid hS_nn hE hC1 hC2
      (frameCoords_zero_inBalls hp' φ) (frameCoords_zero_inBalls hq' φ) hzp hzn hwp hwn
    rw [← dist_sq_eq_metricFull φ p' q', hd'] at hdiam
    norm_num at hdiam
  · let perm : Fin 5 → Fin 5 := ![1, 0, 2, 3, 4]
    have hflip : ∀ (u : R4) (s : Int) (l : Fin 5),
        shiftedScore C σ s l (flipSecond u) = shiftedScore C σ s (perm l) u := by
      intro u s l; fin_cases l <;> (simp [perm, flipSecond, shiftedScore]; try ring)
    have hzp : ∀ l, shiftedScore C σ 1 l (flipSecond z) ≤ shiftedScore C σ 1 0 (flipSecond z) := by
      intro l; rw [hflip z 1 l, hflip z 1 0]
      change shiftedScore C σ 1 (perm l) z ≤ shiftedScore C σ 1 1 z
      rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.1 (perm l)
    have hzn : ∀ l, shiftedScore C σ (-1) l (flipSecond z) ≤
        shiftedScore C σ (-1) 0 (flipSecond z) := by
      intro l; rw [hflip z (-1) l, hflip z (-1) 0]
      change shiftedScore C σ (-1) (perm l) z ≤ shiftedScore C σ (-1) 1 z
      rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.1 (perm l)
    have hwp : ∀ l, shiftedScore C σ 1 l (flipSecond w) ≤ shiftedScore C σ 1 0 (flipSecond w) := by
      intro l; rw [hflip w 1 l, hflip w 1 0]
      change shiftedScore C σ 1 (perm l) w ≤ shiftedScore C σ 1 1 w
      rw [← score_zero_add_eta, ← score_zero_add_eta]; exact hpp.2.2.1 (perm l)
    have hwn : ∀ l, shiftedScore C σ (-1) l (flipSecond w) ≤
        shiftedScore C σ (-1) 0 (flipSecond w) := by
      intro l; rw [hflip w (-1) l, hflip w (-1) 0]
      change shiftedScore C σ (-1) (perm l) w ≤ shiftedScore C σ (-1) 1 w
      rw [← score_zero_sub_eta, ← score_zero_sub_eta]; exact hpp.2.2.2 (perm l)
    have hdiam := angularBox_diam_le firstSideAntipodal_valid hS_nn hE hC1 hC2
      (flipSecond_inBalls (frameCoords_zero_inBalls hp' φ))
      (flipSecond_inBalls (frameCoords_zero_inBalls hq' φ)) hzp hzn hwp hwn
    rw [flipSecond_distSqG, ← dist_sq_eq_metricFull φ p' q', hd'] at hdiam
    norm_num at hdiam

/-- Universal antipodal exclusion: for *every* contact `k : Fin 3`, *every* angle `θ : ℝ`,
and *every* cell `j : Fin 5` (including the wide first-plane side cells `0` and `1`),
no unit chord `(p, q)` in `H₃(1/3)` can belong to `cell k θ j` and `cell k (θ + π) j`
simultaneously. -/
theorem no_unit_chord_blocks_antipodal_cell (k : Fin 3) (θ : ℝ) (j : Fin 5) {p q : E}
    (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (hpc1 : p ∈ cell k θ j) (hqc1 : q ∈ cell k θ j)
    (hpc2 : p ∈ cell k (θ + Real.pi) j) (hqc2 : q ∈ cell k (θ + Real.pi) j) :
    dist p q ≠ 1 := by
  intro hd
  have hcos : Real.cos ((θ + Real.pi) - θ) = -1 := by
    rw [show (θ + Real.pi) - θ = Real.pi by ring, Real.cos_pi]
  fin_cases j
  · have h := first_plane_cell_cos_sub_gt k (Or.inl rfl) hp hq hpc1 hqc1 hpc2 hqc2 hd
    linarith
  · have h := first_plane_cell_cos_sub_gt k (Or.inr rfl) hp hq hpc1 hqc1 hpc2 hqc2 hd
    linarith
  · have h := second_plane_cell_cos_sub_gt k (Or.inl rfl) hp hq hpc1 hqc1 hpc2 hqc2 hd
    linarith
  · have h := second_plane_cell_cos_sub_gt k (Or.inr rfl) hp hq hpc1 hqc1 hpc2 hqc2 hd
    linarith
  · have h := middle_cell_cos_sub_gt k hp hq hpc1 hqc1 hpc2 hqc2 hd
    linarith

/-- Whenever `Real.cos (θ₂ - θ₁) ≤ 7 / 8` (for instance on any angular separation of at least
`π/6 = 30°` up to `11π/6 = 330°`), any unit chord `(p, q)` in `H₃(1/3)` blocking the same
closed cell `j` at both `(k, θ₁)` and `(k, θ₂)` must belong to the first-plane side cells
`j = 0 ∨ j = 1`, and therefore has second-plane squared span at least `11/25`. -/
theorem wide_arc_chord_mem_first_plane_side_cells (k : Fin 3) (j : Fin 5) {θ₁ θ₂ : ℝ}
    (hcos : Real.cos (θ₂ - θ₁) ≤ 7 / 8) {p q : E}
    (hp : InEquilateralHull p) (hq : InEquilateralHull q)
    (hpc1 : p ∈ cell k θ₁ j) (hqc1 : q ∈ cell k θ₁ j)
    (hpc2 : p ∈ cell k θ₂ j) (hqc2 : q ∈ cell k θ₂ j)
    (hd : dist p q = 1) :
    (j = 0 ∨ j = 1) ∧ 11 / 25 ≤ (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 := by
  have hj01 : j = 0 ∨ j = 1 := by
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (second_plane_cell_cos_sub_gt k (Or.inl rfl) hp hq hpc1 hqc1 hpc2 hqc2 hd)
        (not_lt.mpr hcos)
    · exact absurd (second_plane_cell_cos_sub_gt k (Or.inr rfl) hp hq hpc1 hqc1 hpc2 hqc2 hd)
        (not_lt.mpr hcos)
    · have h4 := middle_cell_cos_sub_gt k hp hq hpc1 hqc1 hpc2 hqc2 hd
      linarith
  refine ⟨hj01, ?_⟩
  have hside : j = 0 ∨ j = 1 ∨ j = 4 := by
    rcases hj01 with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
  exact blocking_chord_secondPlane_span_ge_of_side_or_mid hside hp hq hpc1 hqc1 hd

end

end TruthMines.BorsukLowDimension.ThreeContactAngularSpan
