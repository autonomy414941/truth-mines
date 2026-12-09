module

public import Mathlib.Topology.Sequences
public import TruthMines.HadwigerCoveringFourDim.IlluminationAndHomothets
public import TruthMines.HadwigerCoveringFourDim.SymmetricQuarterBoxCover

/-!
# Chord-Box Shadows and 2-Skeleton-to-Frontier Illumination Filling

Given a compact convex body `K ⊆ [0, 1]^4` with nonempty interior and four axis-parallel unit
chords `[a_k, a_k + e_k] ⊆ K` (`k : Fin 4`):

1. **Chord-box illumination (`chordBoxDir_illuminates_box`)**: For any closed axis-parallel box
   `∏_k [lo_k, hi_k]` whose widths `w_k = hi_k - lo_k ≥ 0` satisfy `∑_k w_k < 1`, a single
   explicit nonzero direction `chordBoxDir o a lo hi` illuminates every point of that box
   (including points outside `K`).
2. **Orthotope ray-exit (`ray_exit_orthotope`)**: Any ray inside `Q_r = ∏_k [0, r_k]` from `p`
   through `z ≠ p` exits `Q_r` at `p + t • (z - p)` (`t ≥ 1`) hitting `{0, r_{k*}}` on some
   moving coordinate `k*`, while preserving every stationary coordinate `z_i = p_i`.
3. **Non-exceptional facet filling (`facet_illuminated_of_twoSkeleton_cover`)**: Whenever open
   illumination shadows cover `InTwoSkeleton r`, every point of a non-exceptional facet
   `{z ∈ Q_r | z_i = b}` (`b ∈ {0, r_i}`) with nonempty `K`-contact is illuminated by the same
   directions — proved via opposite-ray shooting along a subsequential tangent limit on `S^3`.
4. **Full orthotope filling (`orthotope_illuminated_of_boundary_cover`)**: Once every boundary
   point of `∂Q_r` is illuminated and `K ∩ Q_r` touches `{z_0 = 0}`, every point of `Q_r` is
   illuminated.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open Set Metric Filter
open scoped BigOperators Topology

/-- Standard basis vector `e_k` in `ℝ^4`. -/
def stdBasis (k : Fin 4) : Fin 4 → ℝ :=
  fun j => if j = k then 1 else 0

theorem stdBasis_ne_zero (k : Fin 4) : stdBasis k ≠ 0 := by
  intro h
  have hk : stdBasis k k = 0 := congrFun h k
  simp [stdBasis] at hk

/-- A facet `{x ∈ Q_r | x_i = b}` is exceptional for `K` if `K` meets `{x_i = b}` in a unique
point `c` strictly inside the facet's relative interior `(0, r_k)` (`k ≠ i`), and `K` is
strictly conical along coordinate `i` at `c`: `ε * ‖y - c‖ ≤ |y_i - c_i|` for all `y ∈ K`. -/
def IsExceptionalFacet (K : Set (Fin 4 → ℝ)) (r : Fin 4 → ℝ) (i : Fin 4) (b : ℝ) : Prop :=
  ∃ c ∈ K, c i = b ∧ (∀ k : Fin 4, k ≠ i → 0 < c k ∧ c k < r k) ∧
    (∀ y ∈ K, y i = b → y = c) ∧
    ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ K, ε * ‖y - c‖ ≤ |y i - c i|

theorem not_isExceptionalFacet_of_le {K : Set (Fin 4 → ℝ)} {r R : Fin 4 → ℝ}
    (hrR : ∀ k, r k ≤ R k) {i : Fin 4} {b : ℝ}
    (hnot : ¬ IsExceptionalFacet K R i b) :
    ¬ IsExceptionalFacet K r i b := by
  intro ⟨c, hcK, hci, hcrel, huniq, hcone⟩
  exact hnot ⟨c, hcK, hci, fun k hk => ⟨(hcrel k hk).1, (hcrel k hk).2.trans_le (hrR k)⟩,
    huniq, hcone⟩

/-- Nonzero illuminating direction transporting the center of `∏_k [lo_k, hi_k]` to the shrunk
interior chord-box center `(1 - ∑ w_k) • o + ∑ w_k • (a_k + (1/2) e_k)`. -/
noncomputable def chordBoxDir (o : Fin 4 → ℝ) (a : Fin 4 → (Fin 4 → ℝ))
    (lo hi : Fin 4 → ℝ) : Fin 4 → ℝ :=
  let w : Fin 4 → ℝ := fun k => hi k - lo k
  let η : ℝ := 1 - ∑ k : Fin 4, w k
  let pIn : Fin 4 → ℝ := fun j =>
    η * o j + ∑ k : Fin 4, w k * (a k j + (1 / 2 : ℝ) * stdBasis k j)
  let pBox : Fin 4 → ℝ := fun j => (lo j + hi j) / 2
  if pIn - pBox = 0 then stdBasis 0 else pIn - pBox

theorem chordBoxDir_ne_zero (o : Fin 4 → ℝ) (a : Fin 4 → (Fin 4 → ℝ))
    (lo hi : Fin 4 → ℝ) : chordBoxDir o a lo hi ≠ 0 := by
  unfold chordBoxDir
  dsimp only
  split_ifs with h
  · exact stdBasis_ne_zero 0
  · exact h

/-- Convex combination of 4 points in a convex set `K` with nonnegative weights summing to `1`. -/
private theorem convex_sum4_mem {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {q : Fin 4 → (Fin 4 → ℝ)} (hq : ∀ k, q k ∈ K)
    {μ : Fin 4 → ℝ} (hμ0 : ∀ k, 0 ≤ μ k) (hμ1 : (∑ k : Fin 4, μ k) = 1) :
    (fun j => ∑ k : Fin 4, μ k * q k j) ∈ K := by
  have hsum4 : μ 0 + μ 1 + μ 2 + μ 3 = 1 := by simpa [Fin.sum_univ_four] using hμ1
  have h0 : 0 ≤ μ 0 := hμ0 0
  have h1 : 0 ≤ μ 1 := hμ0 1
  have h2 : 0 ≤ μ 2 := hμ0 2
  have h3 : 0 ≤ μ 3 := hμ0 3
  by_cases h01 : μ 0 + μ 1 = 0
  · have hm0 : μ 0 = 0 := by linarith
    have hm1 : μ 1 = 0 := by linarith
    have h23 : μ 2 + μ 3 = 1 := by linarith
    have hmem := hconv (hq 2) (hq 3) h2 h3 h23
    convert hmem using 1
    ext j; simp [Fin.sum_univ_four, hm0, hm1]
  · have h01_pos : 0 < μ 0 + μ 1 := lt_of_le_of_ne (by linarith) (Ne.symm h01)
    let p01 : Fin 4 → ℝ := (μ 0 / (μ 0 + μ 1)) • q 0 + (μ 1 / (μ 0 + μ 1)) • q 1
    have hp01 : p01 ∈ K := hconv (hq 0) (hq 1)
      (div_nonneg h0 (le_of_lt h01_pos)) (div_nonneg h1 (le_of_lt h01_pos))
      (by rw [← add_div, div_self h01])
    by_cases h23 : μ 2 + μ 3 = 0
    · have hm2 : μ 2 = 0 := by linarith
      have hm3 : μ 3 = 0 := by linarith
      have h01_one : μ 0 + μ 1 = 1 := by linarith
      convert hp01 using 1
      ext j; simp [p01, Fin.sum_univ_four, hm2, hm3, h01_one]
    · have h23_pos : 0 < μ 2 + μ 3 := lt_of_le_of_ne (by linarith) (Ne.symm h23)
      let p23 : Fin 4 → ℝ := (μ 2 / (μ 2 + μ 3)) • q 2 + (μ 3 / (μ 2 + μ 3)) • q 3
      have hp23 : p23 ∈ K := hconv (hq 2) (hq 3)
        (div_nonneg h2 (le_of_lt h23_pos)) (div_nonneg h3 (le_of_lt h23_pos))
        (by rw [← add_div, div_self h23])
      have hmem := hconv hp01 hp23 (le_of_lt h01_pos) (le_of_lt h23_pos) (by linarith)
      convert hmem using 1
      ext j
      simp only [p01, p23, Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [h01, h23]
      ring

/-- Every point `x ∈ ∏_k [lo_k, hi_k]` is illuminated by `chordBoxDir o a lo hi` whenever
`o ∈ interior K`, `[a_k, a_k + e_k] ⊆ K`, `lo_k ≤ hi_k`, and `∑_k (hi_k - lo_k) < 1`. -/
theorem chordBoxDir_illuminates_box {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {o : Fin 4 → ℝ} (ho : o ∈ interior K)
    {a : Fin 4 → (Fin 4 → ℝ)} (ha0 : ∀ k, a k ∈ K) (ha1 : ∀ k, a k + stdBasis k ∈ K)
    {lo hi : Fin 4 → ℝ} (hlohi : ∀ k, lo k ≤ hi k)
    (hsum : (∑ k : Fin 4, (hi k - lo k)) < 1)
    {x : Fin 4 → ℝ} (hx : ∀ k, lo k ≤ x k ∧ x k ≤ hi k) :
    Illuminates K (chordBoxDir o a lo hi) x := by
  let w : Fin 4 → ℝ := fun k => hi k - lo k
  let S : ℝ := ∑ k : Fin 4, w k
  let η : ℝ := 1 - S
  have hw0 : ∀ k, 0 ≤ w k := fun k => sub_nonneg.mpr (hlohi k)
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun k _ => hw0 k
  have hη_pos : 0 < η := sub_pos.mpr hsum
  have hη_le1 : η ≤ 1 := by dsimp [η]; linarith
  let τ : Fin 4 → ℝ := fun k => if w k = 0 then (1 / 2 : ℝ) else (x k - lo k) / w k
  have hτ01 : ∀ k, 0 ≤ τ k ∧ τ k ≤ 1 := by
    intro k; dsimp [τ]
    split_ifs with hk0
    · constructor <;> norm_num
    · have hwk_pos : 0 < w k := lt_of_le_of_ne (hw0 k) (Ne.symm hk0)
      exact ⟨div_nonneg (sub_nonneg.mpr (hx k).1) (le_of_lt hwk_pos),
        (div_le_one hwk_pos).mpr (by dsimp [w]; linarith [(hx k).2])⟩
  have hτ_shift : ∀ k, w k * (τ k - 1 / 2) = x k - (lo k + hi k) / 2 := by
    intro k; dsimp [τ]
    split_ifs with hk0
    · have hlo_hi : hi k = lo k := by dsimp [w] at hk0; linarith
      have hx_lo : x k = lo k := by linarith [(hx k).1, (hx k).2]
      rw [hk0, hlo_hi, hx_lo]; ring
    · have h1 : w k * ((x k - lo k) / w k - 1 / 2) = (x k - lo k) - w k / 2 := by
        field_simp [hk0]
      rw [h1]; dsimp [w]; ring
  let q : Fin 4 → (Fin 4 → ℝ) := fun k => a k + τ k • stdBasis k
  have hq_mem : ∀ k, q k ∈ K := by
    intro k
    have hcomb := hconv (ha0 k) (ha1 k) (sub_nonneg.mpr (hτ01 k).2) (hτ01 k).1
      (sub_add_cancel 1 (τ k))
    convert hcomb using 1
    ext j; simp only [q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  let pIn : Fin 4 → ℝ := fun j =>
    η * o j + ∑ k : Fin 4, w k * (a k j + (1 / 2 : ℝ) * stdBasis k j)
  let pBox : Fin 4 → ℝ := fun j => (lo j + hi j) / 2
  have hx_step_eq : x + (pIn - pBox) = fun j => η * o j + ∑ k : Fin 4, w k * q k j := by
    ext j
    simp only [pIn, pBox, q, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hbasis_sum : (∑ k : Fin 4, w k * ((τ k - 1 / 2) * stdBasis k j)) =
        x j - (lo j + hi j) / 2 := by
      have hterm : ∀ k : Fin 4, w k * ((τ k - 1 / 2) * stdBasis k j) =
          if j = k then w k * (τ k - 1 / 2) else 0 := by
        intro k; dsimp [stdBasis]; split_ifs <;> ring
      simp_rw [hterm]
      rw [Finset.sum_ite_eq Finset.univ j (fun k => w k * (τ k - 1 / 2))]
      simp only [Finset.mem_univ, ↓reduceIte]
      exact hτ_shift j
    have hsplit : (∑ k : Fin 4, w k * (a k j + τ k * stdBasis k j)) =
        (∑ k : Fin 4, w k * (a k j + (1 / 2 : ℝ) * stdBasis k j)) +
        (∑ k : Fin 4, w k * ((τ k - 1 / 2) * stdBasis k j)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit, hbasis_sum]; ring
  have hx_step_int : x + (pIn - pBox) ∈ interior K := by
    rw [hx_step_eq]
    by_cases hS_zero : S = 0
    · have hw_all0 : ∀ k : Fin 4, w k = 0 := by
        have h4 : w 0 + w 1 + w 2 + w 3 = 0 := by simpa [S, Fin.sum_univ_four] using hS_zero
        have := hw0 0; have := hw0 1; have := hw0 2; have := hw0 3
        intro k; fin_cases k <;> dsimp <;> linarith
      have hη1 : η = 1 := by dsimp [η]; linarith
      convert ho using 1
      ext j; simp [hη1, hw_all0]
    · have hS_pos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS_zero)
      let μ : Fin 4 → ℝ := fun k => w k / S
      have hμ0 : ∀ k, 0 ≤ μ k := fun k => div_nonneg (hw0 k) (le_of_lt hS_pos)
      have hμ1 : (∑ k : Fin 4, μ k) = 1 := by
        have h4 : S = w 0 + w 1 + w 2 + w 3 := by simp [S, Fin.sum_univ_four]
        simp only [μ, Fin.sum_univ_four]
        rw [← add_div, ← add_div, ← add_div, ← h4, div_self hS_zero]
      let qBar : Fin 4 → ℝ := fun j => ∑ k : Fin 4, μ k * q k j
      have hqBar_mem : qBar ∈ K := convex_sum4_mem hconv hq_mem hμ0 hμ1
      have hcomb := combo_mem_interior_of_mem_left hconv hqBar_mem ho hη_pos hη_le1
      convert hcomb using 1
      ext j
      simp only [qBar, μ, η, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_sub_cancel]
      rw [Finset.mul_sum]
      have hmul : ∀ k : Fin 4, w k * q k j = S * (w k / S * q k j) := fun k => by
        field_simp [hS_zero]
      simp_rw [hmul]
      ring
  unfold chordBoxDir
  change Illuminates K (if pIn - pBox = 0 then stdBasis 0 else pIn - pBox) x
  split_ifs with hzero
  · have hx_int : x ∈ interior K := by simpa [hzero] using hx_step_int
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hx_int)
    refine ⟨ε / 2, half_pos hε, hball ?_⟩
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, stdBasis, Real.dist_eq,
      add_sub_cancel_left]
    split_ifs <;> simp [abs_of_pos (half_pos hε), half_lt_self hε, hε]
  · exact ⟨1, one_pos, by simpa using hx_step_int⟩
/-- Convex-ray backpropagation of illumination: if `p ∈ K`, `1 ≤ t`, and `p + t • (z - p)` is
illuminated by `u`, then `z` itself is illuminated by `u`. -/
theorem illuminates_of_ray_mem {K : Set (Fin 4 → ℝ)} (hconv : Convex ℝ K)
    {p z y u : Fin 4 → ℝ} (hp : p ∈ K) {t : ℝ} (ht : 1 ≤ t)
    (hy : y = p + t • (z - p)) (hill : Illuminates K u y) :
    Illuminates K u z := by
  obtain ⟨s, hs, hmem⟩ := hill
  have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht
  let θ : ℝ := 1 / t
  have hθ0 : 0 < θ := one_div_pos.mpr ht_pos
  have hθ1 : θ ≤ 1 := (div_le_one ht_pos).mpr ht
  have hc := combo_mem_interior_of_mem_left hconv hp hmem hθ0 hθ1
  refine ⟨θ * s, mul_pos hθ0 hs, ?_⟩
  convert hc using 1
  ext k
  subst hy
  simp only [θ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have htnz : t ≠ 0 := ne_of_gt ht_pos
  field_simp [htnz]
  ring

/-- Shooting a ray inside `Q_r = ∏_k [0, r_k]` from `p ∈ Q_r` through `z ∈ Q_r` (`z k0 ≠ p k0`)
exits `Q_r` at some `t ≥ 1` where a moving coordinate `kStar` hits `0` or `r kStar`. -/
theorem ray_exit_orthotope {r p z : Fin 4 → ℝ}
    (hp : ∀ k, 0 ≤ p k ∧ p k ≤ r k) (hz : ∀ k, 0 ≤ z k ∧ z k ≤ r k)
    {k0 : Fin 4} (hk0 : z k0 ≠ p k0) :
    ∃ t : ℝ, 1 ≤ t ∧
      (∀ k, 0 ≤ (p + t • (z - p)) k ∧ (p + t • (z - p)) k ≤ r k) ∧
      ∃ kStar : Fin 4, z kStar ≠ p kStar ∧
        ((p + t • (z - p)) kStar = 0 ∨ (p + t • (z - p)) kStar = r kStar) := by
  classical
  let S : Finset (Fin 4) := Finset.univ.filter (fun k => z k ≠ p k)
  have hSne : S.Nonempty := ⟨k0, Finset.mem_filter.mpr ⟨Finset.mem_univ k0, hk0⟩⟩
  let τ : Fin 4 → ℝ := fun k =>
    if p k < z k then (r k - p k) / (z k - p k) else -p k / (z k - p k)
  have hτ_ge1 : ∀ k ∈ S, 1 ≤ τ k := by
    intro k hkS
    have hne : z k ≠ p k := (Finset.mem_filter.mp hkS).2
    dsimp [τ]
    split_ifs with hlt
    · exact (one_le_div (sub_pos.mpr hlt)).mpr (by linarith [(hz k).2])
    · have hgt : z k < p k := lt_of_le_of_ne (le_of_not_gt hlt) hne
      have hpos : 0 < p k - z k := sub_pos.mpr hgt
      have heq : -p k / (z k - p k) = p k / (p k - z k) := by
        have h1 : z k - p k ≠ 0 := sub_ne_zero.mpr hne
        have h2 : p k - z k ≠ 0 := ne_of_gt hpos
        field_simp [h1, h2]; ring
      rw [heq]
      exact (one_le_div hpos).mpr (by linarith [(hz k).1])
  obtain ⟨kStar, hkStarS, hkStar_min⟩ := Finset.exists_min_image S τ hSne
  let t : ℝ := τ kStar
  have ht1 : 1 ≤ t := hτ_ge1 kStar hkStarS
  have ht0 : 0 ≤ t := le_trans zero_le_one ht1
  refine ⟨t, ht1, fun k => ?_, kStar, (Finset.mem_filter.mp hkStarS).2, ?_⟩
  · simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hne : z k = p k
    · rw [hne, sub_self, mul_zero, add_zero]; exact hp k
    · have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩
      have htle : t ≤ τ k := hkStar_min k hkS
      dsimp [τ] at htle
      split_ifs at htle with hlt
      · have hpos : 0 < z k - p k := sub_pos.mpr hlt
        have hmul : t * (z k - p k) ≤ r k - p k := (le_div_iff₀ hpos).mp htle
        exact ⟨by linarith [(hp k).1, mul_nonneg ht0 (le_of_lt hpos)], by linarith⟩
      · have hgt : z k < p k := lt_of_le_of_ne (le_of_not_gt hlt) hne
        have hpos : 0 < p k - z k := sub_pos.mpr hgt
        have heq : -p k / (z k - p k) = p k / (p k - z k) := by
          have h1 : z k - p k ≠ 0 := sub_ne_zero.mpr hne
          have h2 : p k - z k ≠ 0 := ne_of_gt hpos
          field_simp [h1, h2]; ring
        rw [heq] at htle
        have hmul : t * (p k - z k) ≤ p k := (le_div_iff₀ hpos).mp htle
        exact ⟨by linarith, by linarith [(hp k).2, mul_nonneg ht0 (le_of_lt hpos)]⟩
  · have hne : z kStar ≠ p kStar := (Finset.mem_filter.mp hkStarS).2
    have hsub_ne : z kStar - p kStar ≠ 0 := sub_ne_zero.mpr hne
    simp only [t, τ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    split_ifs with hlt
    · refine Or.inr ?_
      field_simp [hsub_ne]; ring
    · refine Or.inl ?_
      field_simp [hsub_ne]; ring

/-- Helper: if `p ∈ K ∩ F` and `z ∈ F` with `z ≠ p` on a facet `F = {x ∈ Q_r | x_i = b}`
(`b = 0 ∨ b = r_i`), and `InTwoSkeleton r` is illuminated by `u`, then `z` is illuminated by `u`. -/
theorem facet_point_illuminated_of_ne_contact {n : ℕ} {K : Set (Fin 4 → ℝ)}
    (hconv : Convex ℝ K) {r : Fin 4 → ℝ} {u : Fin n → (Fin 4 → ℝ)}
    (hsk : ∀ w, InTwoSkeleton r w → ∃ j : Fin n, Illuminates K (u j) w)
    {i : Fin 4} {b : ℝ} (hb : b = 0 ∨ b = r i)
    {p z : Fin 4 → ℝ} (hpK : p ∈ K)
    (hpQ : ∀ k, 0 ≤ p k ∧ p k ≤ r k) (hpi : p i = b)
    (hzQ : ∀ k, 0 ≤ z k ∧ z k ≤ r k) (hzi : z i = b) (hne : z ≠ p) :
    ∃ j : Fin n, Illuminates K (u j) z := by
  have hex_k0 : ∃ k0 : Fin 4, z k0 ≠ p k0 := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  obtain ⟨k0, hk0⟩ := hex_k0
  obtain ⟨t, ht1, hwQ, kStar, hkStar_ne, hkStar_bd⟩ := ray_exit_orthotope hpQ hzQ hk0
  let w : Fin 4 → ℝ := p + t • (z - p)
  have hwi : w i = b := by
    simp [w, hpi, hzi]
  have hikStar : i ≠ kStar := by
    intro heq; subst heq; exact hkStar_ne (hzi.trans hpi.symm)
  have hw_sk : InTwoSkeleton r w := ⟨hwQ, i, kStar, hikStar,
    by rcases hb with h0 | hr_i <;> [exact Or.inl (hwi.trans h0); exact Or.inr (hwi.trans hr_i)],
    hkStar_bd⟩
  obtain ⟨j, hj⟩ := hsk w hw_sk
  exact ⟨j, illuminates_of_ray_mem hconv hpK ht1 rfl hj⟩

/-- **Non-Exceptional Facet Filling Theorem**:
On a facet `F = {z ∈ Q_r | z_i = b}` (`b = 0 ∨ b = r_i`), if `K ∩ F` is nonempty and EITHER
`K ∩ F` contains two distinct points OR (`∀ y ∈ K, y_i = b → y ∈ Q_r` and
`¬ IsExceptionalFacet K r i b`), then illumination of `InTwoSkeleton r` implies illumination of
every point `z ∈ F` (both inside and outside `K`). -/
theorem facet_illuminated_of_twoSkeleton_cover {n : ℕ} {K : Set (Fin 4 → ℝ)}
    (hconv : Convex ℝ K) {r : Fin 4 → ℝ}
    {u : Fin n → (Fin 4 → ℝ)}
    (hsk : ∀ w, InTwoSkeleton r w → ∃ j : Fin n, Illuminates K (u j) w)
    {i : Fin 4} {b : ℝ} (hb : b = 0 ∨ b = r i)
    {p0 : Fin 4 → ℝ} (hp0K : p0 ∈ K)
    (hp0Q : ∀ k, 0 ≤ p0 k ∧ p0 k ≤ r k) (hp0i : p0 i = b)
    (hcase : (∃ p1 ∈ K, (∀ k, 0 ≤ p1 k ∧ p1 k ≤ r k) ∧ p1 i = b ∧ p1 ≠ p0) ∨
      ((∀ y ∈ K, y i = b → ∀ k, 0 ≤ y k ∧ y k ≤ r k) ∧ ¬ IsExceptionalFacet K r i b))
    {z : Fin 4 → ℝ} (hzQ : ∀ k, 0 ≤ z k ∧ z k ≤ r k) (hzi : z i = b) :
    ∃ j : Fin n, Illuminates K (u j) z := by
  by_cases hne0 : z ≠ p0
  · exact facet_point_illuminated_of_ne_contact hconv hsk hb hp0K hp0Q hp0i hzQ hzi hne0
  · have hzp0 : z = p0 := not_ne_iff.mp hne0
    rw [hzp0]
    rcases hcase with ⟨p1, hp1K, hp1Q, hp1i, hp1_ne⟩ | ⟨hKinQ, hnot_exc⟩
    · exact facet_point_illuminated_of_ne_contact hconv hsk hb hp1K hp1Q hp1i
        hp0Q hp0i hp1_ne.symm
    · by_cases huniq : ∃ y ∈ K, y i = b ∧ y ≠ p0
      · obtain ⟨y, hyK, hyi, hy_ne⟩ := huniq
        exact facet_point_illuminated_of_ne_contact hconv hsk hb hyK (hKinQ y hyK hyi) hyi
          hp0Q hp0i hy_ne.symm
      · push Not at huniq
        by_cases hrel : ∃ k : Fin 4, k ≠ i ∧ (p0 k = 0 ∨ p0 k = r k)
        · obtain ⟨k, hki, hk_bd⟩ := hrel
          have hsk_p0 : InTwoSkeleton r p0 := ⟨hp0Q, i, k, hki.symm,
            by rcases hb with h0 | hri <;>
              [exact Or.inl (hp0i.trans h0); exact Or.inr (hp0i.trans hri)], hk_bd⟩
          exact hsk p0 hsk_p0
        · push Not at hrel
          have hp0_int : ∀ k : Fin 4, k ≠ i → 0 < p0 k ∧ p0 k < r k := fun k hk =>
            ⟨lt_of_le_of_ne (hp0Q k).1 (Ne.symm (hrel k hk).1),
             lt_of_le_of_ne (hp0Q k).2 (hrel k hk).2⟩
          have hno_cone : ∀ ε : ℝ, 0 < ε → ∃ y ∈ K, |y i - p0 i| < ε * ‖y - p0‖ := by
            intro ε hε
            by_contra hall
            push Not at hall
            exact hnot_exc ⟨p0, hp0K, hp0i, hp0_int, huniq, ε, hε, hall⟩
          have hseq : ∀ m : ℕ, ∃ y ∈ K, |y i - p0 i| < (1 / ((m : ℝ) + 1)) * ‖y - p0‖ :=
            fun m => hno_cone (1 / ((m : ℝ) + 1)) (by positivity)
          choose y hyK hy_lt using hseq
          have hnorm_pos : ∀ m : ℕ, 0 < ‖y m - p0‖ := by
            intro m
            by_contra hle
            have h0 : ‖y m - p0‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg _)
            have hlt := hy_lt m
            rw [h0, mul_zero] at hlt
            exact not_lt_of_ge (abs_nonneg _) hlt
          let v : ℕ → (Fin 4 → ℝ) := fun m => (‖y m - p0‖⁻¹) • (y m - p0)
          have hv_sphere : ∀ m : ℕ, v m ∈ Metric.sphere (0 : Fin 4 → ℝ) 1 := by
            intro m
            rw [mem_sphere_zero_iff_norm]
            dsimp [v]
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hnorm_pos m)),
              inv_mul_cancel₀ (ne_of_gt (hnorm_pos m))]
          obtain ⟨w, hw_sphere, φ, hφ_mono, hφ_tend⟩ :=
            (isCompact_sphere (0 : Fin 4 → ℝ) 1).tendsto_subseq hv_sphere
          have hw_norm : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw_sphere
          have hw_ne0 : w ≠ 0 := by
            intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm
          -- Coordinate `i` of `v (φ m)` tends to both `w i` and `0`, hence `w i = 0`.
          have hvi_bound : ∀ m : ℕ, |v m i| ≤ 1 / ((m : ℝ) + 1) := by
            intro m
            have hpos := hnorm_pos m
            have hlt := hy_lt m
            dsimp [v]
            rw [abs_mul, abs_of_pos (inv_pos.mpr hpos), inv_mul_le_iff₀ hpos, mul_comm]
            exact le_of_lt hlt
          have hwi_zero : w i = 0 := by
            have htend_wi : Tendsto (fun m => v (φ m) i) atTop (𝓝 (w i)) :=
              ((continuous_apply i).tendsto w).comp hφ_tend
            have htend_abs : Tendsto (fun m => |v (φ m) i|) atTop (𝓝 |w i|) :=
              htend_wi.abs
            have hinv_zero : Tendsto (fun m : ℕ => (1 : ℝ) / ((φ m : ℝ) + 1)) atTop (𝓝 0) := by
              have hnat : Tendsto (fun m : ℕ => ((φ m : ℝ) + 1)) atTop atTop :=
                (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
              exact (tendsto_inv_atTop_zero.comp hnat).congr fun _ => by simp [one_div]
            have habs_zero : Tendsto (fun m => |v (φ m) i|) atTop (𝓝 0) :=
              squeeze_zero (fun _ => abs_nonneg _)
                (fun m => hvi_bound (φ m)) hinv_zero
            have heq : |w i| = 0 := tendsto_nhds_unique htend_abs habs_zero
            exact abs_eq_zero.mp heq
          -- Find a nonzero coordinate `k0 ≠ i` of `w` and step slightly along `-w` inside `F`.
          have hex_wk0 : ∃ k0 : Fin 4, w k0 ≠ 0 := by
            by_contra hall; push Not at hall; exact hw_ne0 (funext hall)
          obtain ⟨k0, hwk0⟩ := hex_wk0
          have hk0_ne_i : k0 ≠ i := fun h => hwk0 (h ▸ hwi_zero)
          -- Pick small `α > 0` so `zStep := p0 - α • w ∈ Q_r` (`‖w‖ = 1` implies `|w k| ≤ 1`).
          have hwk_le1 : ∀ k : Fin 4, |w k| ≤ 1 := fun k => by
            calc |w k| = ‖w k‖ := (Real.norm_eq_abs _).symm
              _ ≤ ‖w‖ := norm_le_pi_norm w k
              _ = 1 := hw_norm
          let margin : Fin 4 → ℝ := fun k => if k = i then 1 else min (p0 k) (r k - p0 k)
          have hmargin_pos : ∀ k : Fin 4, 0 < margin k := by
            intro k; dsimp [margin]
            split_ifs with hki
            · exact one_pos
            · exact lt_min (hp0_int k hki).1 (sub_pos.mpr (hp0_int k hki).2)
          let α : ℝ := (1 / 2 : ℝ) * min (min (margin 0) (margin 1)) (min (margin 2) (margin 3))
          have hα_pos : 0 < α := by
            dsimp [α]
            exact mul_pos (by norm_num) (lt_min
              (lt_min (hmargin_pos 0) (hmargin_pos 1))
              (lt_min (hmargin_pos 2) (hmargin_pos 3)))
          have hα_le : ∀ k : Fin 4, α ≤ margin k := by
            intro k
            have hmin_le : min (min (margin 0) (margin 1)) (min (margin 2) (margin 3)) ≤ margin k := by
              fin_cases k
              · exact (min_le_left _ _).trans (min_le_left _ _)
              · exact (min_le_left _ _).trans (min_le_right _ _)
              · exact (min_le_right _ _).trans (min_le_left _ _)
              · exact (min_le_right _ _).trans (min_le_right _ _)
            have hpos := hmargin_pos k
            dsimp [α]; linarith
          let zStep : Fin 4 → ℝ := p0 - α • w
          have hzStepQ : ∀ k : Fin 4, 0 ≤ zStep k ∧ zStep k ≤ r k := by
            intro k
            by_cases hki : k = i
            · subst hki; simp [zStep, hwi_zero]; exact hp0Q k
            · have hm : α ≤ min (p0 k) (r k - p0 k) := by
                simpa [margin, hki] using hα_le k
              have habs : |α * w k| ≤ α := by
                rw [abs_mul, abs_of_pos hα_pos]
                exact mul_le_of_le_one_right (le_of_lt hα_pos) (hwk_le1 k)
              have hbounds := abs_le.mp habs
              have hm1 : α ≤ p0 k := hm.trans (min_le_left _ _)
              have hm2 : α ≤ r k - p0 k := hm.trans (min_le_right _ _)
              dsimp [zStep]
              exact ⟨by linarith, by linarith⟩
          have hzStep_ne : zStep k0 ≠ p0 k0 := by
            dsimp [zStep]
            intro heq
            have : α * w k0 = 0 := by linarith
            exact (mul_ne_zero (ne_of_gt hα_pos) hwk0) this
          obtain ⟨tRay, htRay1, hzBdQ, kStar, hkStar_ne, hkStar_bd⟩ :=
            ray_exit_orthotope hp0Q hzStepQ hzStep_ne
          let β : ℝ := tRay * α
          have hβ_pos : 0 < β := mul_pos (lt_of_lt_of_le one_pos htRay1) hα_pos
          let zBd : Fin 4 → ℝ := p0 - β • w
          have hzBd_eq : p0 + tRay • (zStep - p0) = zBd := by
            ext k; simp [zStep, zBd, β]; ring
          rw [hzBd_eq] at hzBdQ hkStar_bd
          have hzBd_i : zBd i = b := by simp [zBd, hp0i, hwi_zero]
          have hikStar : i ≠ kStar := by
            intro heq; subst heq
            apply hkStar_ne
            simp [zStep, hwi_zero]
          have hzBd_sk : InTwoSkeleton r zBd := ⟨hzBdQ,
            i, kStar, hikStar,
            by rcases hb with h0 | hri <;>
              [exact Or.inl (hzBd_i.trans h0); exact Or.inr (hzBd_i.trans hri)],
            hkStar_bd⟩
          obtain ⟨j, tIll, htIll_pos, hzBd_int⟩ := hsk zBd hzBd_sk
          -- Opposite-ray convergence: `p0 - β • v (φ m) + tIll • u j → zBd + tIll • u j ∈ interior K`.
          let qSeq : ℕ → (Fin 4 → ℝ) := fun m => p0 - β • v (φ m) + tIll • u j
          have hq_tend : Tendsto qSeq atTop (𝓝 (zBd + tIll • u j)) := by
            have h1 : Tendsto (fun m => p0 - β • v (φ m)) atTop (𝓝 (p0 - β • w)) :=
              tendsto_const_nhds.sub (hφ_tend.const_smul β)
            exact h1.add tendsto_const_nhds
          have hq_ev : ∀ᶠ m in atTop, qSeq m ∈ interior K :=
            hq_tend.eventually (isOpen_interior.mem_nhds hzBd_int)
          obtain ⟨m0, hm0_int⟩ := hq_ev.exists
          let lam : ℝ := ‖y (φ m0) - p0‖⁻¹
          have hlam_pos : 0 < lam := inv_pos.mpr (hnorm_pos (φ m0))
          have hβlam_pos : 0 < β * lam := mul_pos hβ_pos hlam_pos
          let θ : ℝ := 1 / (1 + β * lam)
          have hθ0 : 0 < θ := div_pos one_pos (by linarith)
          have hθ1 : θ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
          have hcomb := combo_mem_interior_of_mem_left hconv (hyK (φ m0)) hm0_int hθ0 hθ1
          refine ⟨j, θ * tIll, mul_pos hθ0 htIll_pos, ?_⟩
          convert hcomb using 1
          ext k
          simp only [qSeq, v, lam, θ, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          have hden_ne : 1 + β * ‖y (φ m0) - p0‖⁻¹ ≠ 0 := ne_of_gt (by dsimp [lam] at hβlam_pos; linarith)
          field_simp [hden_ne]
          ring

/-- **Full Orthotope Filling Theorem**:
If every boundary point of `∂Q_r` (`∃ i, y_i = 0 ∨ y_i = r_i`) is illuminated by `u`, and
`K ∩ Q_r` contains at least one point `a0` on the lower facet `{z_0 = 0}`, then every point
`x ∈ Q_r` is illuminated by `u`. -/
theorem orthotope_illuminated_of_boundary_cover {n : ℕ} {K : Set (Fin 4 → ℝ)}
    (hconv : Convex ℝ K) {r : Fin 4 → ℝ} {u : Fin n → (Fin 4 → ℝ)}
    (hbd : ∀ y, (∀ k, 0 ≤ y k ∧ y k ≤ r k) → (∃ i : Fin 4, y i = 0 ∨ y i = r i) →
      ∃ j : Fin n, Illuminates K (u j) y)
    {a0 : Fin 4 → ℝ} (ha0K : a0 ∈ K) (ha0Q : ∀ k, 0 ≤ a0 k ∧ a0 k ≤ r k) (ha00 : a0 0 = 0)
    {x : Fin 4 → ℝ} (hxQ : ∀ k, 0 ≤ x k ∧ x k ≤ r k) :
    ∃ j : Fin n, Illuminates K (u j) x := by
  by_cases hx0 : x 0 = 0
  · exact hbd x hxQ ⟨0, Or.inl hx0⟩
  · have hne0 : x 0 ≠ a0 0 := by rw [ha00]; exact hx0
    obtain ⟨t, ht1, hyQ, kStar, _, hkStar_bd⟩ := ray_exit_orthotope ha0Q hxQ hne0
    obtain ⟨j, hj⟩ := hbd (a0 + t • (x - a0)) hyQ ⟨kStar, hkStar_bd⟩
    exact ⟨j, illuminates_of_ray_mem hconv ha0K ht1 rfl hj⟩

end TruthMines.HadwigerCoveringFourDim
