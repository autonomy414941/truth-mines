import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TruthMines.LebesgueUniversalCovering.Defs

/-!
# Rational Half-Plane Polygons and Exact Star-Triangulation Area Bound

This module defines planar convex polygons cut out by finite lists of rational half-planes
`nx * x + ny * y ≤ rhs` and proves an exact rational strict upper bound on their planar Lebesgue
measure `MeasureTheory.volume` via certified star-triangulation from the origin.
-/

set_option autoImplicit false

namespace TruthMines.LebesgueUniversalCovering

open MeasureTheory Set Finset

/-- A closed planar half-plane `nx * x + ny * y ≤ rhs` with rational coefficients. -/
structure RatHalfPlane where
  nx : ℚ
  ny : ℚ
  rhs : ℚ
  deriving DecidableEq, Repr

/-- Evaluate the linear functional of `h` at `p : Plane`. -/
noncomputable def evalHalfPlane (h : RatHalfPlane) (p : Plane) : ℝ :=
  (h.nx : ℝ) * p 0 + (h.ny : ℝ) * p 1

/-- The closed convex polygon defined as the intersection of a list of rational half-planes. -/
def polyOfHalfPlanes (hs : List RatHalfPlane) : Set Plane :=
  {p : Plane | ∀ h ∈ hs, evalHalfPlane h p ≤ (h.rhs : ℝ)}

theorem convex_polyOfHalfPlanes (hs : List RatHalfPlane) :
    Convex ℝ (polyOfHalfPlanes hs) := by
  intro p hp q hq a b ha hb hab h hh
  have hp' := hp h hh
  have hq' := hq h hh
  unfold evalHalfPlane at *
  have hid : (h.nx : ℝ) * (a • p + b • q) 0 + (h.ny : ℝ) * (a • p + b • q) 1 =
      a * ((h.nx : ℝ) * p 0 + (h.ny : ℝ) * p 1) +
      b * ((h.nx : ℝ) * q 0 + (h.ny : ℝ) * q 1) := by
    simp; ring
  rw [hid]
  have h1 : a * ((h.nx : ℝ) * p 0 + (h.ny : ℝ) * p 1) ≤ a * (h.rhs : ℝ) := mul_le_mul_of_nonneg_left hp' ha
  have h2 : b * ((h.nx : ℝ) * q 0 + (h.ny : ℝ) * q 1) ≤ b * (h.rhs : ℝ) := mul_le_mul_of_nonneg_left hq' hb
  linarith [show a * (h.rhs : ℝ) + b * (h.rhs : ℝ) = (h.rhs : ℝ) by linear_combination (h.rhs : ℝ) * hab]

theorem isClosed_polyOfHalfPlanes (hs : List RatHalfPlane) :
    IsClosed (polyOfHalfPlanes hs) := by
  have hEq : polyOfHalfPlanes hs =
      ⋂ h ∈ hs, {p : Plane | (h.nx : ℝ) * p 0 + (h.ny : ℝ) * p 1 ≤ (h.rhs : ℝ)} := by
    ext p; simp [polyOfHalfPlanes, evalHalfPlane]
  rw [hEq]
  refine isClosed_biInter fun h _ => ?_
  have hc0 : Continuous (fun p : Plane => p 0) :=
    (continuous_apply 0).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  have hc1 : Continuous (fun p : Plane => p 1) :=
    (continuous_apply 1).comp (EuclideanSpace.equiv (Fin 2) ℝ).continuous
  exact isClosed_le ((continuous_const.mul hc0).add (continuous_const.mul hc1)) continuous_const

/-! ## Two-Dimensional Determinant and Standard Right Triangle in `ℝ × ℝ` -/

/-- Two-dimensional determinant on `ℝ × ℝ`. -/
def det2 (u v : ℝ × ℝ) : ℝ :=
  u.1 * v.2 - u.2 * v.1

/-- Rational two-dimensional determinant on `ℚ × ℚ`. -/
def ratDet2 (u v : ℚ × ℚ) : ℚ :=
  u.1 * v.2 - u.2 * v.1

lemma cast_ratDet2 (u v : ℚ × ℚ) :
    ((ratDet2 u v : ℚ) : ℝ) = det2 ((u.1 : ℝ), (u.2 : ℝ)) ((v.1 : ℝ), (v.2 : ℝ)) := by
  unfold ratDet2 det2; push_cast; ring

/-- Standard unit right triangle `{(x, y) | 0 ≤ x ∧ 0 ≤ y ∧ x + y ≤ 1}` in `ℝ × ℝ`. -/
def stdTri : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | 0 ≤ q.1 ∧ 0 ≤ q.2 ∧ q.1 + q.2 ≤ 1}

lemma measurableSet_stdTri : MeasurableSet stdTri := by
  have h1 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.1} :=
    (isClosed_le continuous_const continuous_fst).measurableSet
  have h2 : MeasurableSet {q : ℝ × ℝ | 0 ≤ q.2} :=
    (isClosed_le continuous_const continuous_snd).measurableSet
  have h3 : MeasurableSet {q : ℝ × ℝ | q.1 + q.2 ≤ 1} :=
    (isClosed_le (continuous_fst.add continuous_snd) continuous_const).measurableSet
  have hEq : stdTri = {q : ℝ × ℝ | 0 ≤ q.1} ∩ ({q : ℝ × ℝ | 0 ≤ q.2} ∩ {q : ℝ × ℝ | q.1 + q.2 ≤ 1}) := by
    ext q; rfl
  rw [hEq]
  exact h1.inter (h2.inter h3)

theorem volume_stdTri : volume stdTri = ENNReal.ofReal (1 / 2) := by
  rw [Measure.volume_eq_prod, Measure.prod_apply measurableSet_stdTri]
  have hfiber : ∀ x : ℝ, volume (Prod.mk x ⁻¹' stdTri) =
      Set.indicator (Set.Icc (0 : ℝ) 1) (fun x => ENNReal.ofReal (1 - x)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hset : Prod.mk x ⁻¹' stdTri = Set.Icc 0 (1 - x) := by
        ext y
        simp only [Set.mem_preimage, stdTri, Set.mem_ofPred, Set.mem_Icc]
        constructor
        · rintro ⟨_, hy, hxy⟩; exact ⟨hy, by linarith⟩
        · rintro ⟨hy, hyx⟩; exact ⟨hx.1, hy, by linarith⟩
      rw [hset, Real.volume_Icc, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hset : Prod.mk x ⁻¹' stdTri = ∅ := by
        ext y
        simp only [Set.mem_preimage, stdTri, Set.mem_ofPred, Set.mem_empty_iff_false, iff_false]
        rintro ⟨hx0, hy0, hxy⟩
        exact hx ⟨hx0, by linarith⟩
      rw [hset, measure_empty]
  simp_rw [hfiber]
  rw [lintegral_indicator measurableSet_Icc]
  have hint : IntegrableOn (fun x : ℝ => 1 - x) (Set.Icc 0 1) volume :=
    (continuous_const.sub continuous_id).continuousOn.integrableOn_Icc
  have hnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ 1 - x := fun x hx => by linarith [hx.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Icc hnonneg)]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  congr 1
  have hsub : ∫ x in (0 : ℝ)..1, (1 - x) = (∫ _x in (0 : ℝ)..1, (1 : ℝ)) - ∫ x in (0 : ℝ)..1, x :=
    intervalIntegral.integral_sub intervalIntegrable_const (continuous_id.intervalIntegrable 0 1)
  rw [hsub, intervalIntegral.integral_const, integral_id]
  norm_num

/-- Linear map on `ℝ × ℝ` sending `(1, 0) ↦ u` and `(0, 1) ↦ v`. -/
def mkLin2 (u v : ℝ × ℝ) : (ℝ × ℝ) →ₗ[ℝ] (ℝ × ℝ) where
  toFun q := (q.1 * u.1 + q.2 * v.1, q.1 * u.2 + q.2 * v.2)
  map_add' p q := by ext <;> simp <;> ring
  map_smul' c p := by ext <;> simp <;> ring

lemma det_mkLin2 (u v : ℝ × ℝ) : LinearMap.det (mkLin2 u v) = det2 u v := by
  let b : Module.Basis (Fin 2) ℝ (ℝ × ℝ) :=
    Module.Basis.ofEquivFun
      { toFun := fun p => ![p.1, p.2]
        invFun := fun f => (f 0, f 1)
        left_inv := fun p => by ext <;> simp
        right_inv := fun f => by ext i; fin_cases i <;> simp
        map_add' := fun p q => by ext i; fin_cases i <;> simp
        map_smul' := fun c p => by ext i; fin_cases i <;> simp }
  rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
  have hb0 : b 0 = (1, 0) := by
    apply b.equivFun.injective; ext i; fin_cases i <;> simp [b]
  have hb1 : b 1 = (0, 1) := by
    apply b.equivFun.injective; ext i; fin_cases i <;> simp [b]
  have h00 : b.equivFun (mkLin2 u v (b 0)) 0 = u.1 := by rw [hb0]; simp [b, mkLin2]
  have h10 : b.equivFun (mkLin2 u v (b 0)) 1 = u.2 := by rw [hb0]; simp [b, mkLin2]
  have h01 : b.equivFun (mkLin2 u v (b 1)) 0 = v.1 := by rw [hb1]; simp [b, mkLin2]
  have h11 : b.equivFun (mkLin2 u v (b 1)) 1 = v.2 := by rw [hb1]; simp [b, mkLin2]
  simp only [LinearMap.toMatrix_apply] at *
  change b.equivFun (mkLin2 u v (b 0)) 0 * b.equivFun (mkLin2 u v (b 1)) 1 -
      b.equivFun (mkLin2 u v (b 1)) 0 * b.equivFun (mkLin2 u v (b 0)) 1 = det2 u v
  rw [h00, h11, h01, h10]; unfold det2; ring

theorem volume_sector_stdTri (u v : ℝ × ℝ) (hdet : 0 ≤ det2 u v) :
    volume (mkLin2 u v '' stdTri) = ENNReal.ofReal (det2 u v / 2) := by
  rw [Measure.addHaar_image_linearMap volume (mkLin2 u v) stdTri, det_mkLin2,
    abs_of_nonneg hdet, volume_stdTri, ← ENNReal.ofReal_mul hdet]
  congr 1; ring

/-! ## Cyclic Sign-Change Lemma and Certified Rational Star-Triangulation -/

private lemma exists_cyclic_step_nonpos {n : ℕ} (hn : 0 < n) (s : ℕ → ℝ)
    {i₀ : ℕ} (hi₀ : i₀ < n) (hpos : 0 ≤ s i₀)
    {j₀ : ℕ} (hj₀ : j₀ < n) (hneg : s j₀ ≤ 0) :
    ∃ i < n, 0 ≤ s i ∧ s ((i + 1) % n) ≤ 0 := by
  let K := j₀ + n - i₀
  have hKpos : 0 < K := by omega
  have hend : (i₀ + K) % n = j₀ := by
    have h1 : i₀ + K = j₀ + n := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj₀]
  have hwalk : ∀ k, 0 ≤ s ((i₀ + k) % n) ∨ ∃ i < n, 0 ≤ s i ∧ s ((i + 1) % n) ≤ 0 := by
    intro k
    induction k with
    | zero =>
      left
      have : (i₀ + 0) % n = i₀ := by simp [Nat.mod_eq_of_lt hi₀]
      rwa [this]
    | succ k ih =>
      rcases ih with hprev | hex
      · by_cases hnext : s ((i₀ + (k + 1)) % n) ≤ 0
        · right
          refine ⟨(i₀ + k) % n, Nat.mod_lt _ hn, hprev, ?_⟩
          have hmod : ((i₀ + k) % n + 1) % n = (i₀ + (k + 1)) % n := by
            rw [Nat.mod_add_mod, Nat.add_assoc]
          rwa [hmod]
        · push Not at hnext
          exact Or.inl hnext.le
      · exact Or.inr hex
  rcases hwalk (K - 1) with hprev | hex
  · refine ⟨(i₀ + (K - 1)) % n, Nat.mod_lt _ hn, hprev, ?_⟩
    have hmod : ((i₀ + (K - 1)) % n + 1) % n = j₀ := by
      rw [Nat.mod_add_mod, Nat.add_assoc]
      have hk : K - 1 + 1 = K := by omega
      rw [hk, hend]
    rwa [hmod]
  · exact hex

/-- Certificate witnessing that a rational half-plane polygon `polyOfHalfPlanes hs` is enclosed
by a counterclockwise star-fan of rational vertices around the origin with total area `< bound`. -/
structure StarPolygonCert where
  verts : Array (ℚ × ℚ)
  edgePlaneIdx : Array Nat
  ia : Nat
  ib : Nat
  ic : Nat
  wa : ℚ
  wb : ℚ
  wc : ℚ
  deriving Repr

/-- Decidable rational verifier for `StarPolygonCert`. -/
def verifyStarPolygon (hs : Array RatHalfPlane) (cert : StarPolygonCert) (areaBound : ℚ) : Bool :=
  let n := cert.verts.size
  (3 ≤ n) &&
  (cert.edgePlaneIdx.size == n) &&
  (cert.ia < n) && (cert.ib < n) && (cert.ic < n) &&
  (0 < cert.wa) && (0 < cert.wb) && (0 < cert.wc) &&
  (let va := cert.verts[cert.ia]?.getD (0, 0)
   let vb := cert.verts[cert.ib]?.getD (0, 0)
   let vc := cert.verts[cert.ic]?.getD (0, 0)
   (cert.wa * va.1 + cert.wb * vb.1 + cert.wc * vc.1 == 0) &&
   (cert.wa * va.2 + cert.wb * vb.2 + cert.wc * vc.2 == 0)) &&
  (List.range n).all (fun i =>
    let j := (i + 1) % n
    let vi := cert.verts[i]?.getD (0, 0)
    let vj := cert.verts[j]?.getD (0, 0)
    let k := cert.edgePlaneIdx[i]?.getD hs.size
    match hs[k]? with
    | none => false
    | some h =>
      (0 < ratDet2 vi vj) &&
      (0 < h.rhs) &&
      (h.nx * vi.1 + h.ny * vi.2 == h.rhs) &&
      (h.nx * vj.1 + h.ny * vj.2 == h.rhs)) &&
  (let twoArea := (List.range n).foldl
      (fun acc i =>
        let vi := cert.verts[i]?.getD (0, 0)
        let vj := cert.verts[(i + 1) % n]?.getD (0, 0)
        acc + ratDet2 vi vj) 0
   twoArea < 2 * areaBound)

private lemma foldl_add_rat_eq_sum {α : Type*} (l : List α) (f : α → ℚ) (init : ℚ) :
    l.foldl (fun acc x => acc + f x) init = init + (l.map f).sum := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (init + f a)]
    ring

/-- **Certified Rational Star-Polygon Area Theorem**:
If `verifyStarPolygon hs cert areaBound = true`, then the planar Lebesgue measure of
`polyOfHalfPlanes hs.toList` is strictly less than `ENNReal.ofReal (areaBound : ℝ)`,
and `0 < areaBound`. -/
theorem volume_polyOfHalfPlanes_lt_of_cert (hs : Array RatHalfPlane)
    (cert : StarPolygonCert) (areaBound : ℚ)
    (hok : verifyStarPolygon hs cert areaBound = true) :
    volume (polyOfHalfPlanes hs.toList) < ENNReal.ofReal (areaBound : ℝ) := by
  unfold verifyStarPolygon at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true] at hok
  rcases hok with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hn3, hsize⟩, hia⟩, hib⟩, hic⟩, hwa⟩, hwb⟩, hwc⟩, horig1, horig2⟩, hall⟩, harea⟩
  set n := cert.verts.size
  have hn0 : 0 < n := by omega
  let vR (i : ℕ) : ℝ × ℝ :=
    let vi := cert.verts[i]?.getD (0, 0)
    ((vi.1 : ℝ), (vi.2 : ℝ))
  -- Every point in `euc2EquivProd '' polyOfHalfPlanes hs.toList` lies in one of the `n` triangles.
  have hcov : euc2EquivProd '' polyOfHalfPlanes hs.toList ⊆
      ⋃ i ∈ Finset.range n, mkLin2 (vR i) (vR ((i + 1) % n)) '' stdTri := by
    rintro q ⟨p, hp, rfl⟩
    let s : ℕ → ℝ := fun i => det2 (vR i) (euc2EquivProd p)
    have hcomb : (cert.wa : ℝ) * s cert.ia + (cert.wb : ℝ) * s cert.ib +
        (cert.wc : ℝ) * s cert.ic = 0 := by
      have hx0 : ((cert.wa * (cert.verts[cert.ia]?.getD (0, 0)).1 +
          cert.wb * (cert.verts[cert.ib]?.getD (0, 0)).1 +
          cert.wc * (cert.verts[cert.ic]?.getD (0, 0)).1 : ℚ) : ℝ) = 0 := by
        exact_mod_cast horig1
      have hy0 : ((cert.wa * (cert.verts[cert.ia]?.getD (0, 0)).2 +
          cert.wb * (cert.verts[cert.ib]?.getD (0, 0)).2 +
          cert.wc * (cert.verts[cert.ic]?.getD (0, 0)).2 : ℚ) : ℝ) = 0 := by
        exact_mod_cast horig2
      push_cast at hx0 hy0
      dsimp [s, vR, det2]
      linear_combination (p 1) * hx0 - (p 0) * hy0
    have hwaR : (0 : ℝ) < cert.wa := by exact_mod_cast hwa
    have hwbR : (0 : ℝ) < cert.wb := by exact_mod_cast hwb
    have hwcR : (0 : ℝ) < cert.wc := by exact_mod_cast hwc
    have hex_pos : ∃ i₀ < n, 0 ≤ s i₀ := by
      by_contra hnone
      push Not at hnone
      have ha := hnone cert.ia hia
      have hb := hnone cert.ib hib
      have hc := hnone cert.ic hic
      nlinarith
    have hex_neg : ∃ j₀ < n, s j₀ ≤ 0 := by
      by_contra hnone
      push Not at hnone
      have ha := hnone cert.ia hia
      have hb := hnone cert.ib hib
      have hc := hnone cert.ic hic
      nlinarith
    rcases hex_pos with ⟨i₀, hi₀, hpos⟩
    rcases hex_neg with ⟨j₀, hj₀, hneg⟩
    rcases exists_cyclic_step_nonpos hn0 s hi₀ hpos hj₀ hneg with ⟨i, hi, hsi, hsj⟩
    have hedge := hall i (List.mem_range.mpr hi)
    set k := cert.edgePlaneIdx[i]?.getD hs.size
    cases hget : hs[k]? with
    | none => simp [hget] at hedge
    | some h =>
      simp only [hget, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hedge
      rcases hedge with ⟨⟨⟨hdet_pos, hrhs_pos⟩, hvi_eq⟩, hvj_eq⟩
      set vi := cert.verts[i]?.getD (0, 0)
      set vj := cert.verts[(i + 1) % n]?.getD (0, 0)
      have hdetR : 0 < det2 (vR i) (vR ((i + 1) % n)) := by
        have : (0 : ℝ) < (ratDet2 vi vj : ℝ) := by exact_mod_cast hdet_pos
        rwa [cast_ratDet2] at this
      let d := det2 (vR i) (vR ((i + 1) % n))
      let α := det2 (euc2EquivProd p) (vR ((i + 1) % n)) / d
      let β := det2 (vR i) (euc2EquivProd p) / d
      have hα0 : 0 ≤ α := by
        apply div_nonneg _ hdetR.le
        have : det2 (euc2EquivProd p) (vR ((i + 1) % n)) = -s ((i + 1) % n) := by
          dsimp [s, det2]; ring
        linarith
      have hβ0 : 0 ≤ β := div_nonneg hsi hdetR.le
      have hlin : mkLin2 (vR i) (vR ((i + 1) % n)) (α, β) = euc2EquivProd p := by
        have hdne : d ≠ 0 := ne_of_gt hdetR
        dsimp [mkLin2, α, β]
        ext
        · calc det2 (euc2EquivProd p) (vR ((i + 1) % n)) / d * (vR i).1 +
                det2 (vR i) (euc2EquivProd p) / d * (vR ((i + 1) % n)).1
            _ = (p 0 * d) / d := by dsimp [d, det2, euc2EquivProd_apply]; ring
            _ = p 0 := mul_div_cancel_right₀ _ hdne
        · calc det2 (euc2EquivProd p) (vR ((i + 1) % n)) / d * (vR i).2 +
                det2 (vR i) (euc2EquivProd p) / d * (vR ((i + 1) % n)).2
            _ = (p 1 * d) / d := by dsimp [d, det2, euc2EquivProd_apply]; ring
            _ = p 1 := mul_div_cancel_right₀ _ hdne
      have hmem_hs : h ∈ hs.toList := by
        rcases Array.getElem?_eq_some_iff.mp hget with ⟨hklt, rfl⟩
        exact Array.getElem_mem_toList hklt
      have hp_le : evalHalfPlane h p ≤ (h.rhs : ℝ) := hp h hmem_hs
      have hviR : (h.nx : ℝ) * (vR i).1 + (h.ny : ℝ) * (vR i).2 = (h.rhs : ℝ) := by
        dsimp [vR]; exact_mod_cast hvi_eq
      have hvjR : (h.nx : ℝ) * (vR ((i + 1) % n)).1 + (h.ny : ℝ) * (vR ((i + 1) % n)).2 = (h.rhs : ℝ) := by
        dsimp [vR]; exact_mod_cast hvj_eq
      have hsum_rhs : (α + β) * (h.rhs : ℝ) ≤ (h.rhs : ℝ) := by
        have h1 : (h.nx : ℝ) * (euc2EquivProd p).1 + (h.ny : ℝ) * (euc2EquivProd p).2 =
            α * ((h.nx : ℝ) * (vR i).1 + (h.ny : ℝ) * (vR i).2) +
            β * ((h.nx : ℝ) * (vR ((i + 1) % n)).1 + (h.ny : ℝ) * (vR ((i + 1) % n)).2) := by
          rw [← hlin]; dsimp [mkLin2]; ring
        rw [hviR, hvjR] at h1
        unfold evalHalfPlane at hp_le
        have h2 : (h.nx : ℝ) * p 0 + (h.ny : ℝ) * p 1 = (α + β) * (h.rhs : ℝ) := by
          simpa [euc2EquivProd_apply] using h1.trans (by ring)
        linarith
      have hrhsR : (0 : ℝ) < (h.rhs : ℝ) := by exact_mod_cast hrhs_pos
      have hαβ1 : α + β ≤ 1 := by
        by_contra hgt
        push Not at hgt
        have : (h.rhs : ℝ) < (α + β) * (h.rhs : ℝ) := by nlinarith
        linarith
      simp only [Set.mem_iUnion]
      exact ⟨i, Finset.mem_range.mpr hi, ⟨(α, β), ⟨hα0, hβ0, hαβ1⟩, hlin⟩⟩
  -- Bound the measure by summing over the `n` triangles.
  rw [← volume_image_euc2EquivProd]
  calc volume (euc2EquivProd '' polyOfHalfPlanes hs.toList)
    _ ≤ volume (⋃ i ∈ Finset.range n, mkLin2 (vR i) (vR ((i + 1) % n)) '' stdTri) :=
      measure_mono hcov
    _ ≤ ∑ i ∈ Finset.range n, volume (mkLin2 (vR i) (vR ((i + 1) % n)) '' stdTri) :=
      measure_biUnion_finset_le (Finset.range n) _
    _ = ∑ i ∈ Finset.range n, ENNReal.ofReal (det2 (vR i) (vR ((i + 1) % n)) / 2) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hi' := Finset.mem_range.mp hi
      have hedge := hall i (List.mem_range.mpr hi')
      cases hget : hs[cert.edgePlaneIdx[i]?.getD hs.size]? with
      | none => simp [hget] at hedge
      | some h =>
        simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hedge
        have hdet_pos := hedge.1.1.1
        have hdetR : 0 < det2 (vR i) (vR ((i + 1) % n)) := by
          have : (0 : ℝ) < (ratDet2 (cert.verts[i]?.getD (0, 0)) (cert.verts[(i + 1) % n]?.getD (0, 0)) : ℝ) := by
            exact_mod_cast hdet_pos
          rwa [cast_ratDet2] at this
        exact volume_sector_stdTri _ _ hdetR.le
    _ = ENNReal.ofReal (∑ i ∈ Finset.range n, det2 (vR i) (vR ((i + 1) % n)) / 2) := by
      rw [ENNReal.ofReal_sum_of_nonneg]
      intro i hi
      have hi' := Finset.mem_range.mp hi
      have hedge := hall i (List.mem_range.mpr hi')
      cases hget : hs[cert.edgePlaneIdx[i]?.getD hs.size]? with
      | none => simp [hget] at hedge
      | some h =>
        simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hedge
        have hdetR : 0 < det2 (vR i) (vR ((i + 1) % n)) := by
          have : (0 : ℝ) < (ratDet2 (cert.verts[i]?.getD (0, 0)) (cert.verts[(i + 1) % n]?.getD (0, 0)) : ℝ) := by
            exact_mod_cast hedge.1.1.1
          rwa [cast_ratDet2] at this
        linarith
    _ < ENNReal.ofReal (areaBound : ℝ) := by
      let fQ (i : ℕ) : ℚ :=
        ratDet2 (cert.verts[i]?.getD (0, 0)) (cert.verts[(i + 1) % n]?.getD (0, 0))
      have hfold : (List.range n).foldl (fun acc i => acc + fQ i) 0 =
          ∑ i ∈ Finset.range n, fQ i := by
        rw [foldl_add_rat_eq_sum, zero_add]
        rfl
      have hltQ : ∑ i ∈ Finset.range n, fQ i < 2 * areaBound := by
        simpa [fQ, hfold] using harea
      have hltR : (∑ i ∈ Finset.range n, (fQ i : ℝ)) < 2 * (areaBound : ℝ) := by
        exact_mod_cast hltQ
      have hsum_eq : (∑ i ∈ Finset.range n, det2 (vR i) (vR ((i + 1) % n)) / 2) =
          (∑ i ∈ Finset.range n, (fQ i : ℝ)) / 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp [fQ, vR]
        rw [cast_ratDet2]
      have hpos_sum : 0 < ∑ i ∈ Finset.range n, (fQ i : ℝ) := by
        apply Finset.sum_pos
        · intro i hi
          have hi' := Finset.mem_range.mp hi
          have hedge := hall i (List.mem_range.mpr hi')
          cases hget : hs[cert.edgePlaneIdx[i]?.getD hs.size]? with
          | none => simp [hget] at hedge
          | some h =>
            simp only [hget, Bool.and_eq_true, decide_eq_true_eq] at hedge
            exact_mod_cast hedge.1.1.1
        · exact Finset.nonempty_range_iff.mpr (by omega)
      have hbnd_pos : 0 < (areaBound : ℝ) := by linarith
      rw [ENNReal.ofReal_lt_ofReal_iff hbnd_pos, hsum_eq]
      linarith

end TruthMines.LebesgueUniversalCovering
