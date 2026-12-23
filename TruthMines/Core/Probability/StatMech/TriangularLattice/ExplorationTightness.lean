module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import TruthMines.Core.Probability.StatMech.TriangularLattice.ExplorationPath
public import TruthMines.Core.Probability.StatMech.TriangularLattice.MultiArm

/-!
# Tightness of the exploration path of critical percolation

For site percolation at `p = 1 / 2` on the triangular lattice, consider the exploration paths in
triangles of size `N`, rescaled by `1 / N`.

* `measureReal_crosses_explorationCurve_le`: the probability of many crossings of an annulus away
  from the two ends of the path;
* `isTightMeasureSet_explorationCurve`: the laws of these paths modulo reparametrization are tight;
* `exists_tendsto_explorationLaw`: so every sequence of sizes has a subsequence along which the laws
  converge weakly.

Each crossing of an annulus by the exploration path gives a chain of sites of any given colour. Away
from the ends of the path, only one colour occurs on the boundary of the triangle inside a small
annulus, so the chains of the other colour consist of interior sites. They use each site at most `6`
times, and the estimate for many arms applies.

References: M. Aizenman, A. Burchard, *Hölder regularity and dimension bounds for random curves*,
Duke Math. J. 99 (1999) 419–453; F. Camia, C. M. Newman, *Critical percolation exploration path and
SLE₆: a proof of convergence*, Probab. Theory Related Fields 139 (2007) 473–519.
-/

@[expose] public section

namespace TruthMines.Core.Probability.StatMech.TriangularLattice

open MeasureTheory ProbabilityTheory unitInterval Face Filter Topology

variable {N : ℤ} {i : ZMod 3} {ω : Set (ℤ × ℤ)} {f g : Face} {c x y : ℤ × ℤ} {p : I}

/-! ## Distances in the plane -/

theorem sitePoint_sub (x y : ℤ × ℤ) : sitePoint (x - y) = sitePoint x - sitePoint y := by
  simp only [sitePoint, Prod.fst_sub, Prod.snd_sub, Int.cast_sub]
  ring

theorem norm_sitePoint_le (x : ℤ × ℤ) : ‖sitePoint x‖ ≤ 2 * hexNorm x := by
  have h := hexNorm_le_iff.1 (le_refl (hexNorm x))
  have h₁ : |(x.1 : ℝ)| ≤ hexNorm x := by exact_mod_cast abs_le.2 (by omega)
  have h₂ : |(x.2 : ℝ)| ≤ hexNorm x := by exact_mod_cast abs_le.2 (by omega)
  calc ‖sitePoint x‖ ≤ ‖(x.1 : ℂ)‖ + ‖(x.2 : ℂ) * cubeRoot‖ := norm_add_le _ _
    _ = |(x.1 : ℝ)| + |(x.2 : ℝ)| := by
        rw [norm_mul, norm_cubeRoot, mul_one, Complex.norm_intCast, Complex.norm_intCast]
    _ ≤ 2 * hexNorm x := by linarith

theorem hexNorm_le_norm (x : ℤ × ℤ) : (hexNorm x : ℝ) ≤ 2 * ‖sitePoint x‖ := by
  have h₁ : coordX (sitePoint x) = x.1 := by exact_mod_cast coordX_point x.1 x.2
  have h₂ : coordY (sitePoint x) = x.2 := by exact_mod_cast coordY_point x.1 x.2
  have h₃ : |coordX (sitePoint x) - coordY (sitePoint x)| ≤ 2 * ‖sitePoint x‖ := by
    have h : coordX (sitePoint x) - coordY (sitePoint x) =
        (sitePoint x).re - (sitePoint x).im / √3 := by
      unfold coordX coordY
      ring
    have h₄ : |(sitePoint x).im / √3| ≤ |(sitePoint x).im| := by
      rw [abs_div, abs_of_pos (by positivity : 0 < √3)]
      exact div_le_self (abs_nonneg _) one_le_sqrt_three
    have h₅ := abs_sub (sitePoint x).re ((sitePoint x).im / √3)
    have h₆ := Complex.abs_re_le_norm (sitePoint x)
    have h₇ := Complex.abs_im_le_norm (sitePoint x)
    rw [h]
    linarith
  have h₄ := abs_coordX_le (sitePoint x)
  have h₅ := abs_coordY_le (sitePoint x)
  rw [h₁, h₂] at h₃
  rw [h₁] at h₄
  rw [h₂] at h₅
  unfold hexNorm
  push_cast
  exact max_le h₄ (max_le h₅ h₃)

theorem dist_vert_le (f : Face) (k l : ZMod 3) :
    dist (sitePoint (f.vert k)) (sitePoint (f.vert l)) ≤ 2 := by
  by_cases h : k = l
  · simp [h]
  rw [dist_eq_norm, ← sitePoint_sub]
  refine (norm_sitePoint_le _).trans ?_
  have : hexNorm (f.vert k - f.vert l) ≤ 1 := by
    have h₁ := hexNorm_sub_le_of_adj (c := f.vert l) (adj_of_ne (f := f) (Ne.symm h))
    simpa [hexNorm] using h₁
  have : (hexNorm (f.vert k - f.vert l) : ℝ) ≤ 1 := by exact_mod_cast this
  linarith

theorem dist_facePoint_le (f : Face) (k : ZMod 3) :
    dist (facePoint f) (sitePoint (f.vert k)) ≤ 2 := by
  have h : facePoint f - sitePoint (f.vert k) =
      (∑ l, (sitePoint (f.vert l) - sitePoint (f.vert k))) / 3 := by
    rw [facePoint, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card]
    simp only [nsmul_eq_mul, Nat.cast_ofNat]
    ring
  rw [dist_eq_norm, h, norm_div, div_le_iff₀ (by simp)]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦
    (dist_eq_norm _ _).symm.trans_le (dist_vert_le f l k)).trans_eq ?_)
  simp [ZMod.card]
  norm_num

/-- Every point of the plane is close to a site. -/
theorem exists_dist_sitePoint_le (z : ℂ) : ∃ c, dist z (sitePoint c) ≤ 1 := by
  refine ⟨(round (coordX z), round (coordY z)), ?_⟩
  have h : z - sitePoint (round (coordX z), round (coordY z)) =
      ((coordX z - round (coordX z) : ℝ) : ℂ) +
        ((coordY z - round (coordY z) : ℝ) : ℂ) * cubeRoot := by
    conv_lhs => rw [← coord_eq z]
    simp only [sitePoint, coordX_point, coordY_point]
    push_cast
    ring
  rw [dist_eq_norm, h]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_cubeRoot, mul_one, Complex.norm_real, Complex.norm_real]
  have h₁ := abs_sub_round (coordX z)
  have h₂ := abs_sub_round (coordY z)
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  linarith

/-! ## The boundary colours near a point -/

/-- The corners of the triangle of size `N`. The corner `j` lies at the gate `j`. -/
def cornerSite (N : ℤ) : ZMod 3 → ℤ × ℤ := ![(0, 0), (N, 0), (N, N)]

/-- The corners of the rescaled triangle. -/
noncomputable def cornerPoint : ZMod 3 → ℂ := ![0, 1, 1 + cubeRoot]

theorem sitePoint_cornerSite (N : ℤ) (j : ZMod 3) :
    sitePoint (cornerSite N j) = N * cornerPoint j := by
  obtain rfl | rfl | rfl := zmod_three_eq j <;>
    simp [cornerSite, cornerPoint, sitePoint, mul_add]

theorem exists_mem_arc (hN : 0 < N) (hx : x ∈ triangleSites N) (hx' : x ∉ innerSites N) :
    ∃ j, x ∈ arc N j := by
  rw [mem_triangleSites] at hx
  rw [mem_innerSites] at hx'
  by_cases h₀ : x.1 = N ∧ 1 ≤ x.2
  · exact ⟨0, h₀⟩
  by_cases h₁ : x.1 = x.2 ∧ x.1 < N
  · exact ⟨1, h₁⟩
  · exact ⟨2, mem_arc_two.2 (by omega)⟩

/-- If boundary sites of both colours are close to `c`, then `c` is close to an end of the
exploration path. -/
theorem exists_corner {s : ℤ} (hN : 0 < N) (hx : x ∈ triangleSites N) (hx' : x ∉ innerSites N)
    (hy : y ∈ triangleSites N) (hy' : y ∉ innerSites N) (hxc : arcColour N i x = 1)
    (hyc : arcColour N i y = 0) (hxs : hexNorm (x - c) ≤ s) (hys : hexNorm (y - c) ≤ s) :
    ∃ j, (j = i + 1 ∨ j = i + 2) ∧ hexNorm (c - cornerSite N j) ≤ 3 * s := by
  obtain ⟨a, ha⟩ := exists_mem_arc hN hx hx'
  obtain ⟨b, hb⟩ := exists_mem_arc hN hy hy'
  rw [arcColour_of_mem ha] at hxc
  rw [arcColour_of_mem hb] at hyc
  have hai : a = i := by
    by_contra h
    simp [h] at hxc
  subst hai
  have hba : b ≠ a := by
    rintro rfl
    simp at hyc
  rw [hexNorm_le_iff, Prod.fst_sub, Prod.snd_sub] at hxs hys
  rw [mem_triangleSites] at hx hy
  obtain ⟨x₁, x₂⟩ := x
  obtain ⟨y₁, y₂⟩ := y
  obtain ⟨c₁, c₂⟩ := c
  simp only at hxs hys hx hy
  have h₁ : (1 + 1 : ZMod 3) = 2 := rfl
  have h₂ : (2 + 1 : ZMod 3) = 0 := rfl
  have h₃ : (1 + 2 : ZMod 3) = 0 := rfl
  have h₄ : (2 + 2 : ZMod 3) = 1 := rfl
  obtain rfl | rfl | rfl := zmod_three_eq a <;> obtain rfl | rfl | rfl := zmod_three_eq b <;>
    first
    | exact absurd rfl hba
    | (simp only [mem_arc_zero, mem_arc_one, mem_arc_two] at ha hb
       first
       | refine ⟨0, by decide, ?_⟩
         rw [hexNorm_le_iff]
         simp [cornerSite]
         omega
       | refine ⟨1, by decide, ?_⟩
         rw [hexNorm_le_iff]
         simp [cornerSite]
         omega
       | refine ⟨2, by decide, ?_⟩
         rw [hexNorm_le_iff]
         simp [cornerSite]
         omega)

/-! ## Crossings by the exploration path -/

theorem dist_facePoint_scaled (hN : 0 < N) (f : Face) (z : ℂ) :
    dist (facePoint f) (N * z) = N * dist (facePoint f / N) z := by
  have h : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [dist_eq_norm, dist_eq_norm, show facePoint f - N * z = N * (facePoint f / N - z) by
    field_simp, norm_mul, Complex.norm_intCast, abs_of_pos (by exact_mod_cast hN)]

/-- Let the exploration path cross an annulus about `z` in `k` separate segments. For each colour
`ε` there are `k` connected sets of sites of this colour which cross an annulus about a site `c`
close to `z`, and each site belongs to at most `6` of them. -/
theorem exists_chains_of_crosses (hN : 0 < N) {z : ℂ} {r R : ℝ} {k : ℕ}
    (h : Crosses (explorationCurve N i ω) z r R k) (hc : dist (N * z) (sitePoint c) ≤ 1)
    (hr : 14 ≤ N * r) (hrR : ⌈3 * (N * r)⌉ ≤ ⌊N * R / 3⌋) (ε : ZMod 2) :
    ∃ T : Fin k → Set (ℤ × ℤ), (∀ x, {l | x ∈ T l}.ncard ≤ 6) ∧ ∀ l, (T l).Finite ∧
      (∀ v ∈ T l, v ∈ triangleSites N ∧ colouring N (arcColour N i) ω v = ε ∧
        hexNorm (v - c) ≤ ⌊N * R / 3⌋) ∧
      ∃ y y', hexNorm (y - c) ≤ ⌈3 * (N * r)⌉ ∧ ⌊N * R / 3⌋ ≤ hexNorm (y' - c) ∧
        Joined (T l) y y' := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  obtain ⟨u, hu⟩ := exists_sites_along hN i ω ε
  have hinj : Set.InjOn (contourPath N i (arcInterface N i ω)).1
      (Set.Iio (contourPath N i (arcInterface N i ω)).2) := by
    obtain ⟨w, hw, h⟩ := contourPath_arcInterface hN i ω
    rw [h]
    exact hw.getVert_injOn.mono fun j hj ↦ (Set.mem_Iio.1 hj).le
  unfold explorationCurve at h
  generalize (contourPath N i (arcInterface N i ω)).1 = g at h hu hinj
  generalize (contourPath N i (arcInterface N i ω)).2 = n at h hu hinj
  -- The steps of the path are short.
  have hstep : ∀ j < n, dist (facePoint (g j) / N) (facePoint (g (j + 1)) / N) ≤ 4 / N := by
    intro j hj
    obtain ⟨-, -, ⟨k₁, hk₁⟩, k₂, hk₂⟩ := hu j hj
    have h₁ := dist_facePoint_le (g j) k₁
    have h₂ := dist_facePoint_le (g (j + 1)) k₂
    rw [hk₁] at h₁
    rw [hk₂, dist_comm] at h₂
    have h₃ := dist_facePoint_scaled hN (g j) (facePoint (g (j + 1)) / N)
    rw [mul_div_cancel₀ _ (by exact_mod_cast hN.ne' : (N : ℂ) ≠ 0)] at h₃
    rw [le_div_iff₀' hN', ← h₃]
    linarith [dist_triangle (facePoint (g j)) (sitePoint (u j)) (facePoint (g (j + 1)))]
  obtain ⟨a, b, hab, hbn, hba, hcross⟩ := h.exists_indices (by positivity) hstep
  -- The radii of the annuli.
  have hrR' : 3 * (N * r) ≤ N * R / 3 :=
    (Int.le_ceil _).trans ((Int.cast_le.2 hrR).trans (Int.floor_le _))
  have hsite {j : ℕ} {v : ℤ × ℤ} (hv : ∃ k, (g j).vert k = v) :
      |N * dist (facePoint (g j) / N) z - ‖sitePoint (v - c)‖| ≤ 3 := by
    obtain ⟨k, rfl⟩ := hv
    rw [← dist_facePoint_scaled hN, sitePoint_sub, ← dist_eq_norm, abs_le]
    have h₁ := dist_facePoint_le (g j) k
    have h₂ := dist_triangle4 (facePoint (g j)) (sitePoint ((g j).vert k)) (sitePoint c) (N * z)
    have h₃ := dist_triangle4 (sitePoint ((g j).vert k)) (facePoint (g j)) (N * z) (sitePoint c)
    rw [dist_comm (sitePoint c)] at h₂
    rw [dist_comm (sitePoint ((g j).vert k)) (facePoint (g j))] at h₃
    constructor <;> linarith
  have hnear {j : ℕ} {v : ℤ × ℤ} (hv : ∃ k, (g j).vert k = v)
      (hj : dist (facePoint (g j) / N) z ≤ r + 4 / N) : hexNorm (v - c) ≤ ⌈3 * (N * r)⌉ := by
    have h₁ := (abs_le.1 (hsite hv)).1
    have h₂ := mul_le_mul_of_nonneg_left hj hN'.le
    rw [mul_add, mul_div_cancel₀ _ hN'.ne'] at h₂
    have h₃ := hexNorm_le_norm (v - c)
    exact Int.cast_le.1 ((show (hexNorm (v - c) : ℝ) ≤ 3 * (N * r) by linarith).trans
      (Int.le_ceil _))
  have hfar {j : ℕ} {v : ℤ × ℤ} (hv : ∃ k, (g j).vert k = v)
      (hj : R - 4 / N ≤ dist (facePoint (g j) / N) z) : ⌊N * R / 3⌋ ≤ hexNorm (v - c) := by
    have h₁ := (abs_le.1 (hsite hv)).2
    have h₂ := mul_le_mul_of_nonneg_left hj hN'.le
    rw [mul_sub, mul_div_cancel₀ _ hN'.ne'] at h₂
    have h₃ := norm_sitePoint_le (v - c)
    exact Int.cast_le.1 ((Int.floor_le _).trans
      (show N * R / 3 ≤ (hexNorm (v - c) : ℝ) by linarith))
  have hlt (l : Fin k) : a l < b l := by
    refine lt_of_le_of_ne (hab l) fun h ↦ ?_
    have h₁ : R - 4 / N ≤ r + 4 / N := by
      rcases hcross l with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rw [h] at * <;> exact h₂.trans h₁
    have h₂ := mul_le_mul_of_nonneg_left h₁ hN'.le
    rw [mul_add, mul_sub, mul_div_cancel₀ _ hN'.ne'] at h₂
    linarith
  -- The sites along each segment, inside the annulus.
  refine ⟨fun l ↦ u '' Set.Ico (a l) (b l) ∩
    {v | ⌈3 * (N * r)⌉ ≤ hexNorm (v - c) ∧ hexNorm (v - c) ≤ ⌊N * R / 3⌋}, fun x ↦ ?_, fun l ↦
      ⟨((Set.finite_Ico _ _).image u).inter_of_left _, ?_, ?_⟩⟩
  · exact (Set.ncard_le_ncard (fun l hl ↦ hl.1) (Set.toFinite _)).trans
      (ncard_segments_le hinj (fun j hj ↦ (hu j hj).2.2.1) hbn hba x)
  · rintro _ ⟨⟨j, hj, rfl⟩, -, hv⟩
    have := hu j (hj.2.trans_le (hbn l))
    exact ⟨this.1, this.2.1, hv⟩
  · have hb : b l - 1 < n := by have := hlt l; have := hbn l; omega
    have hb' : b l - 1 + 1 = b l := by have := hlt l; omega
    have h₁ := joined_sites (fun j hj ↦ (hu j hj).2.2) (Nat.le_sub_one_of_lt (hlt l)) hb
    have h₂ : Set.Icc (a l) (b l - 1) = Set.Ico (a l) (b l) := by
      ext j
      have := hlt l
      simp only [Set.mem_Icc, Set.mem_Ico]
      omega
    rw [h₂] at h₁
    have h₃ := (hu (a l) ((hlt l).trans_le (hbn l))).2.2.1
    have h₄ := (hu _ hb).2.2.2
    rw [hb'] at h₄
    rcases hcross l with ⟨h₅, h₆⟩ | ⟨h₅, h₆⟩
    · obtain ⟨y, y', hy, hy', h⟩ := h₁.exists_slab (φ := fun v ↦ hexNorm (v - c))
        (fun _ _ ↦ hexNorm_sub_le_of_adj) (hnear h₃ h₅) hrR (hfar h₄ h₆)
      exact ⟨y, y', hy.le, hy'.ge, h⟩
    · obtain ⟨y, y', hy, hy', h⟩ := Joined.exists_slab h₁.symm (φ := fun v ↦ hexNorm (v - c))
        (fun _ _ ↦ hexNorm_sub_le_of_adj) (hnear h₄ h₅) hrR (hfar h₃ h₆)
      exact ⟨y, y', hy.le, hy'.ge, h⟩

/-- **Crossings by the exploration path.** At `p = 1 / 2`, the probability that `6 j` segments of
the exploration path cross the annulus with the radii `r` and `R` about a point at distance at least
`3 R` from the ends of the path is at most the `j`-th power of a one-arm probability. -/
theorem measureReal_crosses_explorationCurve_le (hp : (p : ℝ) = 1 / 2) (hN : 0 < N) {z : ℂ}
    {r R : ℝ} (hz : ∀ l, l = i + 1 ∨ l = i + 2 → 3 * R ≤ dist z (cornerPoint l))
    (hr : 14 ≤ N * r) (hrR : ⌈3 * (N * r)⌉ ≤ ⌊N * R / 3⌋) (j : ℕ) :
    setBer(Set.univ, p).real {ω | Crosses (explorationCurve N i ω) z r R (6 * j)} ≤
      setBer(Set.univ, p).real (arm ⌈3 * (N * r)⌉ ⌊N * R / 3⌋) ^ j := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hrR' : 3 * (N * r) ≤ N * R / 3 :=
    (Int.le_ceil _).trans ((Int.cast_le.2 hrR).trans (Int.floor_le _))
  obtain ⟨c, hc⟩ := exists_dist_sitePoint_le (N * z)
  -- Boundary sites of both colours cannot be close to `c`.
  have hno {x y : ℤ × ℤ} (hx : x ∈ triangleSites N) (hx' : x ∉ innerSites N)
      (hy : y ∈ triangleSites N) (hy' : y ∉ innerSites N) (hxc : arcColour N i x = 1)
      (hyc : arcColour N i y = 0) (hxs : hexNorm (x - c) ≤ ⌊N * R / 3⌋)
      (hys : hexNorm (y - c) ≤ ⌊N * R / 3⌋) : False := by
    obtain ⟨l, hl, h⟩ := exists_corner hN hx hx' hy hy' hxc hyc hxs hys
    have h₁ : (hexNorm (c - cornerSite N l) : ℝ) ≤ 3 * (N * R / 3) :=
      (show (hexNorm (c - cornerSite N l) : ℝ) ≤ 3 * (⌊N * R / 3⌋ : ℤ) by exact_mod_cast h).trans
        (mul_le_mul_of_nonneg_left (Int.floor_le _) (by norm_num))
    have h₂ := norm_sitePoint_le (c - cornerSite N l)
    rw [sitePoint_sub, sitePoint_cornerSite, ← dist_eq_norm] at h₂
    have h₃ := dist_triangle (N * z) (sitePoint c) (N * cornerPoint l)
    have h₄ : dist (N * z) (N * cornerPoint l) = N * dist z (cornerPoint l) := by
      rw [dist_eq_norm, ← mul_sub, norm_mul, Complex.norm_intCast, abs_of_pos hN', dist_eq_norm]
    have h₅ := mul_le_mul_of_nonneg_left (hz l hl) hN'.le
    linarith
  by_cases hb : ∃ x ∈ triangleSites N, x ∉ innerSites N ∧ arcColour N i x = 1 ∧
      hexNorm (x - c) ≤ ⌊N * R / 3⌋
  · -- There are no boundary sites of the colour `0` close to `c`, so use closed paths.
    obtain ⟨x, hx, hx', hxc, hxs⟩ := hb
    refine (measureReal_mono fun ω hω ↦ ?_).trans
      (measureReal_overlappingArms_compl_le_pow hp c hrR j)
    obtain ⟨T, hT, h⟩ := exists_chains_of_crosses hN hω hc hr hrR 0
    refine ⟨T, hT, fun l ↦ ⟨fun v hv ↦ ?_, (h l).1, (h l).2.2⟩⟩
    obtain ⟨hvT, hvc, hvs⟩ := (h l).2.1 v hv
    have hv' : v ∈ innerSites N := by
      by_contra hv'
      rw [colouring_of_notMem hv'] at hvc
      exact hno hx hx' hvT hv' hxc hvc hxs hvs
    exact (colouring_eq_zero hv').1 hvc
  · -- There are no boundary sites of the colour `1` close to `c`, so use open paths.
    push Not at hb
    refine (measureReal_mono fun ω hω ↦ ?_).trans (measureReal_overlappingArms_le_pow c hrR j)
    obtain ⟨T, hT, h⟩ := exists_chains_of_crosses hN hω hc hr hrR 1
    refine ⟨T, hT, fun l ↦ ⟨fun v hv ↦ ?_, (h l).1, (h l).2.2⟩⟩
    obtain ⟨hvT, hvc, hvs⟩ := (h l).2.1 v hv
    have hv' : v ∈ innerSites N := by
      by_contra hv'
      rw [colouring_of_notMem hv'] at hvc
      exact not_lt.2 hvs (hb v hvT hv' hvc)
    exact (colouring_eq_one hv').1 hvc

/-- For some number of crossings, the crossing probabilities away from the ends of the path are at
most `(144 r / R) ^ 3`, if the size of the triangle is large. -/
theorem exists_crosses_explorationCurve_le (hp : (p : ℝ) = 1 / 2) (i : ZMod 3) : ∃ k : ℕ,
    ∀ r R : ℝ, 0 < r → 0 < R → ∀ᶠ n : ℕ in atTop, ∀ z : ℂ,
      (∀ l, l = i + 1 ∨ l = i + 2 → 3 * R ≤ dist z (cornerPoint l)) →
        setBer(Set.univ, p).real {ω | Crosses (explorationCurve (n + 1) i ω) z r R k} ≤
          (144 * r / R) ^ 3 := by
  obtain ⟨q, hq, hq₁, harm⟩ := measureReal_arm_le_pow
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / 27 by norm_num) hq₁
  refine ⟨6 * j, fun r R hr hR ↦ ?_⟩
  rcases lt_or_ge R (48 * r) with hrR | hrR
  · -- The bound is trivial unless `r` is much smaller than `R`.
    refine .of_forall fun n z _ ↦ measureReal_le_one.trans (one_le_pow₀ ?_)
    rw [one_le_div hR]
    linarith
  obtain ⟨κ, hκ, hκ'⟩ := exists_nat_pow_near (x := R / (48 * r)) (y := 3)
    ((one_le_div (by positivity)).2 hrR) (by norm_num)
  rw [le_div_iff₀ (by positivity)] at hκ
  rw [div_lt_iff₀ (by positivity)] at hκ'
  have hlarge : ∀ᶠ n : ℕ in atTop, 14 / r ≤ n :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  refine hlarge.mono fun n hn z hz ↦ ?_
  have hN : (0 : ℤ) < n + 1 := by positivity
  set N : ℤ := n + 1 with hNdef
  have hNr : 14 ≤ N * r := by
    rw [div_le_iff₀ hr] at hn
    rw [hNdef]
    push_cast
    linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  -- The ratio of the radii of the discrete annulus.
  have hratio : 3 ^ (κ + 1) * ⌈3 * (N * r)⌉ ≤ ⌊N * R / 3⌋ := by
    rw [Int.le_floor]
    push_cast
    have h₁ := (Int.ceil_lt_add_one (3 * (N * r))).le
    have h₂ : (3 : ℝ) ^ (κ + 1) * ⌈3 * (N * r)⌉ ≤ 3 ^ (κ + 1) * (4 * (N * r)) := by
      gcongr
      linarith
    have h₃ := mul_le_mul_of_nonneg_left hκ hN'.le
    have h₄ : (3 : ℝ) ^ (κ + 1) * (4 * (N * r)) = N * (3 ^ κ * (48 * r)) / 4 := by ring
    have h₅ : 0 < N * R := mul_pos hN' hR
    linarith
  have hpos : 0 < ⌈3 * (N * r)⌉ := Int.ceil_pos.2 (by linarith)
  have hle : ⌈3 * (N * r)⌉ ≤ ⌊N * R / 3⌋ :=
    (le_mul_of_one_le_left hpos.le (one_le_pow₀ (by norm_num))).trans hratio
  refine (measureReal_crosses_explorationCurve_le hp hN hz hNr hle j).trans ?_
  calc setBer(Set.univ, p).real (arm ⌈3 * (N * r)⌉ ⌊N * R / 3⌋) ^ j ≤ (q ^ κ) ^ j :=
        pow_le_pow_left₀ measureReal_nonneg (harm p hp κ _ _ hpos hratio) j
    _ = (q ^ j) ^ κ := pow_right_comm q κ j
    _ ≤ (1 / 27) ^ κ := pow_le_pow_left₀ (by positivity) hj.le κ
    _ = ((1 / 3) ^ κ) ^ 3 := by rw [pow_right_comm]; norm_num
    _ ≤ (144 * r / R) ^ 3 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        rw [le_div_iff₀ hR, one_div, inv_pow, inv_mul_le_iff₀ (by positivity)]
        rw [pow_succ] at hκ'
        linarith

/-! ## Tightness -/

/-- The exploration path stays in a bounded set. -/
theorem explorationCurve_mem (hN : 0 < N) (i : ZMod 3) (ω : Set (ℤ × ℤ)) (t : I) :
    explorationCurve N i ω t ∈ Metric.closedBall (0 : ℂ) 4 := by
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine polygon_mem (convex_closedBall 0 4) (fun j hj ↦ ?_) t
  obtain ⟨u, hu⟩ := exists_sites_along hN i ω 0
  -- Every face of the path contains a site of the triangle.
  obtain ⟨v, hv, k, hk⟩ : ∃ v ∈ triangleSites N, ∃ k,
      ((contourPath N i (arcInterface N i ω)).1 j).vert k = v := by
    rcases hj.lt_or_eq with hj | hj
    · exact ⟨u j, (hu j hj).1, (hu j hj).2.2.1⟩
    · have hpos := contourPath_length_pos hN i ω
      have h := hu (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at h
      exact ⟨u (j - 1), h.1, h.2.2.2⟩
  have h₁ := dist_facePoint_le ((contourPath N i (arcInterface N i ω)).1 j) k
  have h₂ : (hexNorm v : ℝ) ≤ N := by
    rw [mem_triangleSites] at hv
    exact_mod_cast hexNorm_le_iff.2 (by omega)
  have h₃ := norm_sitePoint_le v
  rw [hk, dist_eq_norm] at h₁
  have h₄ := norm_sub_norm_le (facePoint ((contourPath N i (arcInterface N i ω)).1 j)) (sitePoint v)
  rw [mem_closedBall_zero_iff, norm_div, Complex.norm_intCast, abs_of_pos (by linarith),
    div_le_iff₀ (by linarith)]
  linarith

/-- **Tightness of the exploration path** (Aizenman–Burchard, Camia–Newman). Consider critical site
percolation on the triangular lattice in triangles of size `N ≥ 1`, with the boundary colour `1` on
the arc `i` and `0` on the two other arcs. The laws of the exploration paths, rescaled by `1 / N`
and taken modulo reparametrization, are tight. -/
theorem isTightMeasureSet_explorationCurve (hp : (p : ℝ) = 1 / 2) (i : ZMod 3) :
    IsTightMeasureSet (Set.range fun n : ℕ ↦
      setBer(Set.univ, p).map fun ω ↦ CurveSpace.mk (explorationCurve (n + 1) i ω)) := by
  classical
  obtain ⟨k, hk⟩ := exists_crosses_explorationCurve_le hp i
  obtain ⟨C, hcov⟩ := exists_net_of_isBounded (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 4))
  refine isTightMeasureSet_of_crosses_away
    (fun n ↦ (measurable_explorationCurve (n + 1) i).aemeasurable) Metric.isBounded_closedBall
    (fun n ω ↦ explorationCurve_mem (by positivity) i ω) hcov
    {cornerPoint (i + 1), cornerPoint (i + 2)} fun ρ hρ ↦ ?_
  refine ⟨k, (144 / (ρ / 3)) ^ 3, 3, ρ / 3, by positivity, ?_, by positivity, by linarith,
    fun r hr _ ↦ (hk r (ρ / 3) hr (by positivity)).mono fun n hn z hz ↦ ?_⟩
  · rw [Complex.finrank_real_complex]
    norm_num
  · rw [← ofReal_measureReal]
    refine ENNReal.ofReal_le_ofReal ((hn z fun l hl ↦ ?_).trans_eq ?_)
    · have := hz (cornerPoint l) (by rcases hl with rfl | rfl <;> simp)
      linarith
    · rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
      ring

/-- The law of the exploration path in the triangle of size `N`, rescaled by `1 / N`, on the space
of curves modulo reparametrization. -/
noncomputable def explorationLaw (p : I) (N : ℤ) (i : ZMod 3) :
    ProbabilityMeasure (CurveSpace ℂ) :=
  ⟨setBer(Set.univ, p).map fun ω ↦ CurveSpace.mk (explorationCurve N i ω),
    (Measure.isProbabilityMeasure_map_iff (measurable_explorationCurve N i).aemeasurable).2
      inferInstance⟩

/-- **Subsequential scaling limits.** At `p = 1 / 2`, every sequence of sizes has a subsequence
along which the laws of the rescaled exploration paths converge weakly to a probability measure on
the space of curves. -/
theorem exists_tendsto_explorationLaw (hp : (p : ℝ) = 1 / 2) (i : ZMod 3) (N : ℕ → ℕ) :
    ∃ (μ : ProbabilityMeasure (CurveSpace ℂ)) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun n ↦ explorationLaw p (N (φ n) + 1) i) atTop (𝓝 μ) := by
  have h : IsCompact (closure (Set.range fun n : ℕ ↦ explorationLaw p (n + 1) i)) := by
    refine isCompact_closure_of_isTightMeasureSet ?_
    convert isTightMeasureSet_explorationCurve hp i using 1
    ext ν
    constructor
    · rintro ⟨_, ⟨n, rfl⟩, rfl⟩
      exact ⟨n, rfl⟩
    · rintro ⟨n, rfl⟩
      exact ⟨_, ⟨n, rfl⟩, rfl⟩
  obtain ⟨μ, -, φ, hφ, hμ⟩ := h.tendsto_subseq
    (x := fun n ↦ explorationLaw p (N n + 1) i) fun n ↦ subset_closure ⟨N n, rfl⟩
  exact ⟨μ, φ, hφ, hμ⟩

end TruthMines.Core.Probability.StatMech.TriangularLattice
