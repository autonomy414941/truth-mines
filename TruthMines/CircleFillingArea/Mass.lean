module

public import TruthMines.CircleFillingArea.Patch
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The cost of an affine triangle in a space of profiles

For two profile differences `u` and `v`, take a Euclidean triangle with
edges `x` and `y`. An affine map carrying the edges to `u` and `v` has norm at
most one in every coordinate precisely when the two columns of the map
can be chosen with each row in the unit disk. We minimize the absolute
determinant of the edges, twice the area. Degenerate triangles are allowed.
-/

@[expose] public noncomputable section

open Set Filter Topology

namespace TruthMines.CircleFillingArea

variable {ι : Type*}

def areaOptions (u v : ι → ℝ) : Set ℝ :=
  {s | ∃ (x y : Plane) (p q : ι → ℝ), (∀ i, p i ^ 2 + q i ^ 2 ≤ 1) ∧
    u = x.1 • p + x.2 • q ∧ v = y.1 • p + y.2 • q ∧ s = |x.1 * y.2 - x.2 * y.1|}

def mass (u v : ι → ℝ) : ℝ := sInf (areaOptions u v)

private lemma option_nonneg (u v : ι → ℝ) : ∀ s ∈ areaOptions u v, 0 ≤ s := by
  rintro _ ⟨x, y, p, q, -, -, -, rfl⟩
  exact abs_nonneg _

theorem mass_nonneg (u v : ι → ℝ) : 0 ≤ mass u v := Real.sInf_nonneg (option_nonneg u v)

theorem mass_le {u v : ι → ℝ} {s : ℝ} (h : s ∈ areaOptions u v) : mass u v ≤ s :=
  csInf_le ⟨0, option_nonneg u v⟩ h

private theorem scale_option {u v : ι → ℝ} {s : ℝ} (h : s ∈ areaOptions u v) (r : ℝ) :
    r ^ 2 * s ∈ areaOptions (r • u) (r • v) := by
  obtain ⟨x, y, p, q, hp, rfl, rfl, rfl⟩ := h
  refine ⟨r • x, r • y, p, q, hp, ?_, ?_, ?_⟩
  · simp [smul_add, smul_smul]
  · simp [smul_add, smul_smul]
  · rw [← abs_of_nonneg (sq_nonneg r), ← abs_mul]
    congr 1
    simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

private lemma scaled_disk_option {u v p q : ι → ℝ} (x y : Plane)
    (hu : u = x.1 • p + x.2 • q) (hv : v = y.1 • p + y.2 • q)
    {r : ℝ} (hr : 0 < r) (hd : ∀ i, p i ^ 2 + q i ^ 2 ≤ r ^ 2) :
    r ^ 2 * |x.1 * y.2 - x.2 * y.1| ∈ areaOptions u v := by
  have h : |x.1 * y.2 - x.2 * y.1| ∈ areaOptions (r⁻¹ • u) (r⁻¹ • v) := by
    refine ⟨x, y, r⁻¹ • p, r⁻¹ • q, ?_, ?_, ?_, rfl⟩
    · intro i
      simp only [Pi.smul_apply, smul_eq_mul, inv_mul_eq_div, div_pow, ← add_div]
      exact div_le_one_of_le₀ (hd i) (sq_nonneg _)
    · rw [hu, smul_add, smul_comm r⁻¹, smul_comm r⁻¹]
    · rw [hv, smul_add, smul_comm r⁻¹, smul_comm r⁻¹]
  simpa only [smul_inv_smul₀ hr.ne'] using scale_option h r

variable [Fintype ι]

private lemma square_option {u v : ι → ℝ} {K : ℝ} (hK : 0 < K) (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) :
    (2 * K) ^ 2 ∈ areaOptions u v := by
  have aux {w : ι → ℝ} (hw : ‖w‖ ≤ K) (i : ι) : w i ^ 2 ≤ K ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hK, ← Real.norm_eq_abs]; exact (norm_le_pi_norm w i).trans hw)
  have h := scaled_disk_option (u := u) (v := v) (p := u) (q := v) (1, 0) (0, 1)
    (by simp) (by simp) (r := 2 * K) (by positivity)
    (fun i ↦ by nlinarith [aux hu i, aux hv i])
  simpa using h

lemma mass_le_square {u v : ι → ℝ} {K : ℝ} (hK : 0 < K) (hu : ‖u‖ ≤ K) (hv : ‖v‖ ≤ K) :
    mass u v ≤ (2 * K) ^ 2 := mass_le (square_option hK hu hv)

lemma areaOptions_nonempty (u v : ι → ℝ) : (areaOptions u v).Nonempty := by
  refine ⟨_, square_option (K := ‖u‖ + ‖v‖ + 1) (by positivity) ?_ ?_⟩
  · linarith [norm_nonneg v]
  · linarith [norm_nonneg u]

private lemma mass_scale_le {r : ℝ} (hr : r ≠ 0) (u v : ι → ℝ) :
    mass (r • u) (r • v) ≤ r ^ 2 * mass u v := by
  rw [← div_le_iff₀' (by positivity : 0 < r ^ 2)]
  refine le_csInf (areaOptions_nonempty u v) fun s hs ↦ ?_
  exact (div_le_iff₀' (by positivity : 0 < r ^ 2)).mpr (mass_le (scale_option hs r))

lemma mass_scale {r : ℝ} (hr : r ≠ 0) (u v : ι → ℝ) :
    mass (r • u) (r • v) = r ^ 2 * mass u v := by
  apply le_antisymm (mass_scale_le hr u v)
  have h := mass_scale_le (inv_ne_zero hr) (r • u) (r • v)
  rw [inv_smul_smul₀ hr, inv_smul_smul₀ hr, inv_pow, inv_mul_eq_div] at h
  exact (le_div_iff₀' (by positivity : 0 < r ^ 2)).mp h

lemma mass_neg (u v : ι → ℝ) : mass (-u) (-v) = mass u v := by
  simpa using mass_scale (by norm_num : (-1 : ℝ) ≠ 0) u v

omit [Fintype ι] in
private lemma mass_le_frame (A : Plane ≃ₗ[ℝ] Plane) (L : Plane →L[ℝ] (ι → ℝ))
    {r : ℝ} (hr : 0 < r)
    (hd : ∀ i, (L (A.symm (1, 0)) i) ^ 2 + (L (A.symm (0, 1)) i) ^ 2 ≤ r ^ 2) :
    mass (L (1, 0)) (L (0, 1)) ≤ r ^ 2 * |frameDet A| := by
  have formula (w : Plane) :
      L w = (A w).1 • L (A.symm (1, 0)) + (A w).2 • L (A.symm (0, 1)) := by
    simpa only [A.symm_apply_apply] using frame_expansion A L (A w)
  exact mass_le (scaled_disk_option _ _ (formula (1, 0)) (formula (0, 1)) hr hd)

/-- A slight enlargement of any admissible nonsingular frame at the limit
is admissible for all sufficiently late pairs. No choice of a minimizing
ellipse at a singular pair is required. -/
theorem mass_eventually_lt {u v : ℕ → ι → ℝ} {L : Plane →L[ℝ] (ι → ℝ)}
    (hu : Tendsto u atTop (𝓝 (L (1, 0)))) (hv : Tendsto v atTop (𝓝 (L (0, 1))))
    {A : Plane ≃ₗ[ℝ] Plane} (hL : ∀ w i, (L w i) ^ 2 ≤ lengthSq (A w))
    {b : ℝ} (hb : |frameDet A| < b) :
    ∀ᶠ n in atTop, mass (u n) (v n) < b := by
  have ht : Tendsto (fun r : ℝ ↦ r ^ 2 * |frameDet A|) (𝓝[>] 1) (𝓝 |frameDet A|) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).pow 2).mul_const |frameDet A|
  obtain ⟨r, hr, hrb⟩ := ((show ∀ᶠ r : ℝ in 𝓝[>] 1, 1 < r from self_mem_nhdsWithin).and
    (ht.eventually_lt_const hb)).exists
  let T (n : ℕ) : Plane →L[ℝ] (ι → ℝ) :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (u n) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (v n)
  have he (n : ℕ) (w : Plane) : T n w = w.1 • u n + w.2 • v n := rfl
  have hlim (w : Plane) : Tendsto (fun n ↦ T n w) atTop (𝓝 (L w)) := by
    have hw : w.1 • ((1, 0) : Plane) + w.2 • ((0, 1) : Plane) = w := by ext <;> simp
    have h := (tendsto_const_nhds (x := w.1) |>.smul hu).add (tendsto_const_nhds (x := w.2) |>.smul hv)
    rw [← map_smul, ← map_smul, ← map_add, hw] at h
    exact h
  have hd : ∀ᶠ n in atTop, ∀ i,
      (T n (A.symm (1, 0)) i) ^ 2 + (T n (A.symm (0, 1)) i) ^ 2 ≤ r ^ 2 := by
    refine eventually_all.mpr fun i ↦ ?_
    have h := (((hlim (A.symm (1, 0))).apply_nhds i).pow 2).add
      (((hlim (A.symm (0, 1))).apply_nhds i).pow 2)
    exact (h.eventually_lt_const ((frame_disk A L hL i).trans_lt
      (show 1 < r ^ 2 by nlinarith))).mono fun _ hh ↦ hh.le
  filter_upwards [hd] with n hn
  simpa only [he, one_smul, zero_smul, zero_add, add_zero] using
    (mass_le_frame A (T n) (by linarith : 0 < r) hn).trans_lt hrb

end TruthMines.CircleFillingArea
