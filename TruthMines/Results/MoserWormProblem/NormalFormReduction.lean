module

public import TruthMines.Results.MoserWormProblem.FiniteWitnessAndNormalForm
public import Mathlib.Topology.MetricSpace.Sequences
public import Mathlib.Analysis.Convex.Caratheodory

set_option autoImplicit false

@[expose] public section

/-!
# Normal Form Reduction for Moser's Worm Problem

Reduces coverage of arbitrary `w ∈ Worms` (`1`-Lipschitz curves `[0, 1] → Plane`) by a
closed, bounded convex set `K` containing a unit segment to a finite non-collinear
polygon `Q : Fin m → Plane` (`m ≥ 3`) with visiting path length `≤ 1` and
boundary-interval prefixes in rotating-calipers normal form.
-/

noncomputable section

namespace TruthMines.Results.MoserWormProblem

/-- Compactness reduction: if `K` is closed and bounded and `w ∈ Worms` is not covered by `K`
under `E(2)`, then some finite polygonal sampling `f_pts : Fin N → Plane` of `w` with
path length `≤ 1` is also not covered by `K` under `E(2)`. -/
theorem compactness_finite_witness
    (K : Set Plane) (hK_closed : IsClosed K) (hK_bdd : ∃ R : ℝ, ∀ x ∈ K, ‖x‖ ≤ R)
    (f : Set.Icc (0 : ℝ) 1 → Plane) (hf : LipschitzWith 1 f)
    (huncov : ¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      Set.range f ⊆ (fun x => e x + v) '' K) :
    ∃ (N : ℕ) (hN : 0 < N) (f_pts : Fin N → Plane),
      Set.range f_pts ⊆ Set.range f ∧
      (∑ j : Fin (N - 1), ‖f_pts ⟨j.1 + 1, by omega⟩ - f_pts ⟨j.1, by omega⟩‖ ≤ 1) ∧
      (¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
        Set.range f_pts ⊆ (fun x => e x + v) '' K) := by
  by_contra hcontra
  push Not at hcontra
  obtain ⟨R, hR⟩ := hK_bdd
  have hcover_N : ∀ N : ℕ, ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      ∀ k : Fin (N + 1), f ⟨(k.1 : ℝ) / ((N : ℝ) + 1), by positivity,
        div_le_one_of_le₀ (by exact_mod_cast (Nat.le_of_lt_succ k.2).trans (Nat.le_succ N)) (by positivity)⟩ ∈
        (fun x => e x + v) '' K := by
    intro N
    let t : Fin (N + 1) → Set.Icc (0 : ℝ) 1 := fun k =>
      ⟨(k.1 : ℝ) / ((N : ℝ) + 1), by positivity,
        div_le_one_of_le₀ (by exact_mod_cast (Nat.le_of_lt_succ k.2).trans (Nat.le_succ N)) (by positivity)⟩
    let f_pts : Fin (N + 1) → Plane := fun k => f (t k)
    have hrange : Set.range f_pts ⊆ Set.range f := by
      rintro _ ⟨k, rfl⟩; exact ⟨t k, rfl⟩
    have hlen : ∑ j : Fin (N + 1 - 1), ‖f_pts ⟨j.1 + 1, by omega⟩ - f_pts ⟨j.1, by omega⟩‖ ≤ 1 := by
      have hstep : ∀ j : Fin N, ‖f_pts ⟨j.1 + 1, by omega⟩ - f_pts ⟨j.1, by omega⟩‖ ≤
          1 / ((N : ℝ) + 1) := by
        intro j
        have hlip := hf.dist_le_mul (t ⟨j.1 + 1, by omega⟩) (t ⟨j.1, by omega⟩)
        simp only [NNReal.coe_one, one_mul, dist_eq_norm, Subtype.dist_eq] at hlip
        have hdiff : (t ⟨j.1 + 1, by omega⟩).1 - (t ⟨j.1, by omega⟩).1 = 1 / ((N : ℝ) + 1) := by
          simp only [t, Nat.cast_add, Nat.cast_one]; ring
        rw [Real.norm_eq_abs, hdiff, abs_of_nonneg (by positivity)] at hlip
        exact hlip
      calc ∑ j : Fin (N + 1 - 1), ‖f_pts ⟨j.1 + 1, by omega⟩ - f_pts ⟨j.1, by omega⟩‖
          = ∑ j : Fin N, ‖f_pts ⟨j.1 + 1, by omega⟩ - f_pts ⟨j.1, by omega⟩‖ := by rfl
        _ ≤ ∑ _j : Fin N, (1 : ℝ) / ((N : ℝ) + 1) := Finset.sum_le_sum fun j _ => hstep j
        _ = (N : ℝ) / ((N : ℝ) + 1) := by simp [div_eq_mul_inv]
        _ ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    obtain ⟨e, v, hsub⟩ := hcontra (N + 1) (Nat.succ_pos N) f_pts hrange hlen
    exact ⟨e, v, fun k => hsub ⟨k, rfl⟩⟩
  choose e_seq v_seq hev_seq using hcover_N
  -- Extract rotation angle u_N ∈ sphere 0 1 and sign b_N : Bool
  have hdecomp : ∀ N : ℕ, ∃ (b : Bool) (u : Plane) (hu : u ∈ Metric.sphere (0 : Plane) 1),
      e_seq N = if b then rotIso (u 0) (u 1) (by
        have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
        have := congrArg (fun x => x ^ 2) hu'
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this)
      else (rotIso (u 0) (u 1) (by
        have hu' : ‖u‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu
        have := congrArg (fun x => x ^ 2) hu'
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this)).trans reflectX := by
    intro N
    rcases linearIsometryEquiv_det_sq (e_seq N) with hdet | hdet
    · obtain ⟨c, s, hcs, he⟩ := det_one_eq_rotIso (e_seq N) hdet
      refine ⟨true, pt c s, ?_, ?_⟩
      · simp only [Metric.mem_sphere, dist_zero_right]
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, pt] using hcs
      · simpa using he
    · have hdet' : ((e_seq N).trans reflectX).toLinearEquiv.det = 1 := by
        change ((e_seq N).toLinearEquiv.trans reflectX.toLinearEquiv).det = 1
        rw [LinearEquiv.det_trans, hdet, reflectX_det]; norm_num
      obtain ⟨c, s, hcs, he⟩ := det_one_eq_rotIso ((e_seq N).trans reflectX) hdet'
      refine ⟨false, pt c s, ?_, ?_⟩
      · simp only [Metric.mem_sphere, dist_zero_right]
        rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
        simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, pt] using hcs
      · simp only [Bool.false_eq_true, ↓reduceIte]
        ext p i
        have := congrArg (fun z => reflectX (z p) i) he
        simpa [LinearIsometryEquiv.trans_apply] using this
  choose b_seq u_seq hu_sphere he_eq using hdecomp
  have hv_bdd : ∀ N : ℕ, v_seq N ∈ Metric.closedBall (0 : Plane) (‖f ⟨0, le_rfl, zero_le_one⟩‖ + R) := by
    intro N
    obtain ⟨x₀, hx₀K, hx₀eq⟩ := hev_seq N 0
    have hf0 : f ⟨0, le_rfl, zero_le_one⟩ = e_seq N x₀ + v_seq N := by
      simp only [Fin.val_zero, Nat.cast_zero, zero_div] at hx₀eq
      exact hx₀eq.symm
    have hv_eq : v_seq N = f ⟨0, le_rfl, zero_le_one⟩ - e_seq N x₀ := eq_sub_of_add_eq' hf0.symm
    simp only [Metric.mem_closedBall, dist_zero_right]
    rw [hv_eq]
    calc ‖f ⟨0, le_rfl, zero_le_one⟩ - e_seq N x₀‖
        ≤ ‖f ⟨0, le_rfl, zero_le_one⟩‖ + ‖e_seq N x₀‖ := norm_sub_le _ _
      _ = ‖f ⟨0, le_rfl, zero_le_one⟩‖ + ‖x₀‖ := by rw [(e_seq N).norm_map]
      _ ≤ ‖f ⟨0, le_rfl, zero_le_one⟩‖ + R := by gcongr; exact hR x₀ hx₀K
  -- Compactness of Bool × sphere 0 1 × closedBall 0 (‖f 0‖ + R)
  let S_comp : Set (Bool × Plane × Plane) :=
    Set.univ ×ˢ (Metric.sphere (0 : Plane) 1 ×ˢ Metric.closedBall (0 : Plane) (‖f ⟨0, le_rfl, zero_le_one⟩‖ + R))
  have hS_comp : IsCompact S_comp :=
    isCompact_univ.prod ((isCompact_sphere (0 : Plane) 1).prod (isCompact_closedBall _ _))
  let seq : ℕ → Bool × Plane × Plane := fun N => (b_seq N, u_seq N, v_seq N)
  have hseq_mem : ∀ N, seq N ∈ S_comp := fun N => ⟨Set.mem_univ _, hu_sphere N, hv_bdd N⟩
  obtain ⟨⟨b₀, u₀, v₀⟩, ⟨_, hu₀_sphere, _⟩, φ, hφ_mono, hφ_lim⟩ :=
    hS_comp.tendsto_subseq hseq_mem
  have hcs₀ : u₀ 0 ^ 2 + u₀ 1 ^ 2 = 1 := by
    have hu : ‖u₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hu₀_sphere
    have := congrArg (fun x => x ^ 2) hu
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
  let e₀ : Plane ≃ₗᵢ[ℝ] Plane :=
    if b₀ then rotIso (u₀ 0) (u₀ 1) hcs₀ else (rotIso (u₀ 0) (u₀ 1) hcs₀).trans reflectX
  have hb_ev : ∀ᶠ j in Filter.atTop, b_seq (φ j) = b₀ := by
    have hlim_b := (continuous_fst.continuousAt.tendsto.comp hφ_lim)
    exact (tendsto_nhds.mp hlim_b) {b₀} (isOpen_discrete _) rfl
  have hu_lim : Filter.Tendsto (fun j => u_seq (φ j)) Filter.atTop (nhds u₀) :=
    (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  have hv_lim : Filter.Tendsto (fun j => v_seq (φ j)) Filter.atTop (nhds v₀) :=
    (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hφ_lim
  refine huncov ⟨e₀, v₀, ?_⟩
  rintro _ ⟨s, rfl⟩
  -- Approximate s by k_j / (φ j + 1)
  have hk_exists : ∀ j : ℕ, ∃ k : Fin (φ j + 1),
      |(k.1 : ℝ) / ((φ j : ℝ) + 1) - s.1| ≤ 1 / ((φ j : ℝ) + 1) := by
    intro j
    let n := min (φ j) (Nat.floor (s.1 * ((φ j : ℝ) + 1)))
    have hn_le : n ≤ φ j := min_le_left _ _
    refine ⟨⟨n, Nat.lt_succ_of_le hn_le⟩, ?_⟩
    have hden : (0 : ℝ) < (φ j : ℝ) + 1 := by positivity
    have hn1 : (n : ℝ) ≤ s.1 * ((φ j : ℝ) + 1) := by
      refine le_trans (Nat.cast_le.mpr (min_le_right _ _)) ?_
      exact Nat.floor_le (mul_nonneg s.2.1 hden.le)
    have hn2 : s.1 * ((φ j : ℝ) + 1) ≤ (n : ℝ) + 1 := by
      rcases le_total (φ j) (Nat.floor (s.1 * ((φ j : ℝ) + 1))) with hle | hle
      · rw [Nat.cast_min, min_eq_left (by exact_mod_cast hle)]
        nlinarith [s.2.2]
      · rw [Nat.cast_min, min_eq_right (by exact_mod_cast hle)]
        exact (Nat.lt_floor_add_one _).le
    rw [abs_le]
    dsimp only
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hden]
      have hmul : (-(1 / ((φ j : ℝ) + 1)) + s.1) * ((φ j : ℝ) + 1) = -1 + s.1 * ((φ j : ℝ) + 1) := by
        field_simp [hden.ne']
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hden]
      have hmul : (1 / ((φ j : ℝ) + 1) + s.1) * ((φ j : ℝ) + 1) = 1 + s.1 * ((φ j : ℝ) + 1) := by
        field_simp [hden.ne']
      linarith
  choose k_seq hk_dist using hk_exists
  let t_seq : ℕ → Set.Icc (0 : ℝ) 1 := fun j =>
    ⟨((k_seq j).1 : ℝ) / ((φ j : ℝ) + 1), by positivity,
      div_le_one_of_le₀ (by exact_mod_cast (Nat.le_of_lt_succ (k_seq j).2).trans (Nat.le_succ _)) (by positivity)⟩
  have ht_lim : Filter.Tendsto t_seq Filter.atTop (nhds s) := by
    rw [tendsto_subtype_rng]
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hinv : Filter.Tendsto (fun j : ℕ => 1 / ((φ j : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
    filter_upwards [(Metric.tendsto_nhds.mp hinv) ε hε] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hj
    rw [Real.dist_eq]
    exact (hk_dist j).trans_lt hj
  have hf_lim : Filter.Tendsto (fun j => f (t_seq j)) Filter.atTop (nhds (f s)) :=
    (hf.continuous.tendsto s).comp ht_lim
  -- Show e_seq (φ j).symm (f (t_seq j) - v_seq (φ j)) → e₀.symm (f s - v₀)
  let x_seq : ℕ → Plane := fun j => (e_seq (φ j)).symm (f (t_seq j) - v_seq (φ j))
  have hx_mem : ∀ j, x_seq j ∈ K := by
    intro j
    obtain ⟨x, hxK, hxeq⟩ := hev_seq (φ j) (k_seq j)
    have hxeq' : f (t_seq j) = e_seq (φ j) x + v_seq (φ j) := hxeq.symm
    have : x = x_seq j := by
      dsimp [x_seq]; rw [hxeq', add_sub_cancel_right, LinearIsometryEquiv.symm_apply_apply]
    rwa [← this]
  have hx_lim : Filter.Tendsto x_seq Filter.atTop (nhds (e₀.symm (f s - v₀))) := by
    let d_seq : ℕ → Plane := fun j => f (t_seq j) - v_seq (φ j)
    have hd_lim : Filter.Tendsto d_seq Filter.atTop (nhds (f s - v₀)) := hf_lim.sub hv_lim
    have he_lim : ∀ j, b_seq (φ j) = b₀ →
        (e_seq (φ j)).symm (d_seq j) =
          let u := u_seq (φ j)
          let p := if b₀ then d_seq j else reflectX (d_seq j)
          pt (u 0 * p 0 + u 1 * p 1) (-u 1 * p 0 + u 0 * p 1) := by
      intro j hb
      dsimp only
      rw [he_eq (φ j), hb]
      cases b₀ <;> rfl
    have hcont : Filter.Tendsto (fun j =>
        let u := u_seq (φ j)
        let p := if b₀ then d_seq j else reflectX (d_seq j)
        pt (u 0 * p 0 + u 1 * p 1) (-u 1 * p 0 + u 0 * p 1)) Filter.atTop
        (nhds (e₀.symm (f s - v₀))) := by
      have he₀_eq : e₀.symm (f s - v₀) =
          let p := if b₀ then (f s - v₀) else reflectX (f s - v₀)
          pt (u₀ 0 * p 0 + u₀ 1 * p 1) (-u₀ 1 * p 0 + u₀ 0 * p 1) := by
        dsimp [e₀]; cases b₀ <;> rfl
      rw [he₀_eq]
      have hu0 : Filter.Tendsto (fun j => u_seq (φ j) 0) Filter.atTop (nhds (u₀ 0)) :=
        (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hu_lim
      have hu1 : Filter.Tendsto (fun j => u_seq (φ j) 1) Filter.atTop (nhds (u₀ 1)) :=
        (PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hu_lim
      have hp_lim : Filter.Tendsto (fun j => if b₀ then d_seq j else reflectX (d_seq j))
          Filter.atTop (nhds (if b₀ then (f s - v₀) else reflectX (f s - v₀))) := by
        cases b₀
        · exact reflectX.continuous.continuousAt.tendsto.comp hd_lim
        · exact hd_lim
      have hp0 : Filter.Tendsto (fun j => (if b₀ then d_seq j else reflectX (d_seq j)) 0)
          Filter.atTop (nhds ((if b₀ then (f s - v₀) else reflectX (f s - v₀)) 0)) :=
        (PiLp.continuous_apply 2 _ 0).continuousAt.tendsto.comp hp_lim
      have hp1 : Filter.Tendsto (fun j => (if b₀ then d_seq j else reflectX (d_seq j)) 1)
          Filter.atTop (nhds ((if b₀ then (f s - v₀) else reflectX (f s - v₀)) 1)) :=
        (PiLp.continuous_apply 2 _ 1).continuousAt.tendsto.comp hp_lim
      have h0 := (hu0.mul hp0).add (hu1.mul hp1)
      have h1 := ((hu1.neg).mul hp0).add (hu0.mul hp1)
      rw [Metric.tendsto_nhds]
      intro ε hε
      have h0' := (Metric.tendsto_nhds.mp h0) (ε / 2) (half_pos hε)
      have h1' := (Metric.tendsto_nhds.mp h1) (ε / 2) (half_pos hε)
      filter_upwards [h0', h1'] with j hj0 hj1
      rw [dist_eq_norm]
      have hnorm : ‖pt (u_seq (φ j) 0 * (if b₀ then d_seq j else reflectX (d_seq j)) 0 +
            u_seq (φ j) 1 * (if b₀ then d_seq j else reflectX (d_seq j)) 1)
            (-(u_seq (φ j) 1) * (if b₀ then d_seq j else reflectX (d_seq j)) 0 +
            u_seq (φ j) 0 * (if b₀ then d_seq j else reflectX (d_seq j)) 1) -
            pt (u₀ 0 * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 0 +
            u₀ 1 * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 1)
            (-(u₀ 1) * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 0 +
            u₀ 0 * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 1)‖ ≤
          |u_seq (φ j) 0 * (if b₀ then d_seq j else reflectX (d_seq j)) 0 +
            u_seq (φ j) 1 * (if b₀ then d_seq j else reflectX (d_seq j)) 1 -
            (u₀ 0 * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 0 +
            u₀ 1 * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 1)| +
          |-(u_seq (φ j) 1) * (if b₀ then d_seq j else reflectX (d_seq j)) 0 +
            u_seq (φ j) 0 * (if b₀ then d_seq j else reflectX (d_seq j)) 1 -
            (-(u₀ 1) * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 0 +
            u₀ 0 * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 1)| := by
        rw [← sq_le_sq₀ (norm_nonneg _) (by positivity)]
        simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, PiLp.sub_apply, pt_apply_zero,
          pt_apply_one, Real.norm_eq_abs, sq_abs]
        rw [add_sq, sq_abs, sq_abs]
        nlinarith [abs_nonneg (u_seq (φ j) 0 * (if b₀ then d_seq j else reflectX (d_seq j)) 0 +
            u_seq (φ j) 1 * (if b₀ then d_seq j else reflectX (d_seq j)) 1 -
            (u₀ 0 * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 0 +
            u₀ 1 * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 1)),
          abs_nonneg (-(u_seq (φ j) 1) * (if b₀ then d_seq j else reflectX (d_seq j)) 0 +
            u_seq (φ j) 0 * (if b₀ then d_seq j else reflectX (d_seq j)) 1 -
            (-(u₀ 1) * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 0 +
            u₀ 0 * (if b₀ then f s - v₀ else reflectX (f s - v₀)) 1))]
      rw [Real.dist_eq] at hj0 hj1
      linarith
    refine hcont.congr' ?_
    filter_upwards [hb_ev] with j hb
    exact (he_lim j hb).symm
  have hx₀K : e₀.symm (f s - v₀) ∈ K :=
    hK_closed.mem_of_tendsto hx_lim (Filter.Eventually.of_forall hx_mem)
  exact ⟨e₀.symm (f s - v₀), hx₀K, by simp⟩

/-- Any finite set in `Plane` has a subset `V` with the same convex hull such that
no point of `V` lies in the convex hull of the remaining points. -/
lemma exists_minimal_hull_finset (S : Finset Plane) :
    ∃ V : Finset Plane, V ⊆ S ∧
      (S : Set Plane) ⊆ convexHull ℝ (V : Set Plane) ∧
      ∀ x ∈ V, x ∉ convexHull ℝ ((V.erase x : Finset Plane) : Set Plane) := by
  induction hn : S.card using Nat.strong_induction_on generalizing S with
  | h n ih =>
    by_cases hmin : ∀ x ∈ S, x ∉ convexHull ℝ ((S.erase x : Finset Plane) : Set Plane)
    · exact ⟨S, Finset.Subset.rfl, subset_convexHull ℝ _, hmin⟩
    · push Not at hmin
      obtain ⟨x, hxS, hxin⟩ := hmin
      have hcard : (S.erase x).card < n := by
        rw [← hn]; exact Finset.card_erase_lt_of_mem hxS
      obtain ⟨V, hVsub, hVhull, hVmin⟩ := ih (S.erase x).card hcard (S.erase x) rfl
      refine ⟨V, hVsub.trans (Finset.erase_subset x S), ?_, hVmin⟩
      intro y hyS
      by_cases hyx : y = x
      · subst hyx
        exact convexHull_min hVhull (convex_convexHull ℝ _) hxin
      · exact hVhull (Finset.mem_erase.mpr ⟨hyx, hyS⟩)

/-- Cross product of two vectors in `Plane`. -/
def cross2 (u v : Plane) : ℝ := u 0 * v 1 - u 1 * v 0

/-- If no point of `V` lies in the convex hull of `V.erase x`, then no three distinct points
of `V` are collinear (`cross2 (b - a) (c - a) ≠ 0`). -/
lemma no_three_collinear_of_minimal {V : Finset Plane}
    (hV : ∀ x ∈ V, x ∉ convexHull ℝ ((V.erase x : Finset Plane) : Set Plane))
    {a b c : Plane} (ha : a ∈ V) (hb : b ∈ V) (hc : c ∈ V)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    cross2 (b - a) (c - a) ≠ 0 := by
  intro hcross
  have hba : b - a ≠ 0 := sub_ne_zero.mpr hab.symm
  have hcol : ∃ t : ℝ, c - a = t • (b - a) := by
    dsimp [cross2] at hcross
    by_cases hx : b 0 - a 0 ≠ 0
    · refine ⟨(c 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i; fin_cases i
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; field_simp [hx]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; field_simp [hx]; linarith
    · push Not at hx
      have hy : b 1 - a 1 ≠ 0 := by
        intro hy; apply hba; ext i; fin_cases i <;> simp_all [PiLp.sub_apply]
      refine ⟨(c 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i; fin_cases i
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; dsimp
        rw [hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hcross
        rcases hcross with h | h
        · exact absurd h hy
        · simp [h, hx]
      · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; dsimp; field_simp [hy]
  obtain ⟨t, ht⟩ := hcol
  have mem_hull_of_seg : ∀ {x y z : Plane}, x ∈ V → z ∈ V → x ≠ y → z ≠ y →
      y ∈ segment ℝ x z → y ∈ convexHull ℝ ((V.erase y : Finset Plane) : Set Plane) := by
    intro x y z hx hz hxy hzy hyseg
    exact (convex_convexHull ℝ ((V.erase y : Finset Plane) : Set Plane)).segment_subset
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hxy, hx⟩)))
      (subset_convexHull ℝ _ (Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hzy, hz⟩))) hyseg
  rcases le_or_gt t 0 with ht0 | ht0
  · apply hV a ha
    refine mem_hull_of_seg hc hb hac.symm hab.symm ⟨1 / (1 - t), (-t) / (1 - t),
      div_nonneg zero_le_one (by linarith), div_nonneg (by linarith) (by linarith),
      by field_simp [show (1 : ℝ) - t ≠ 0 by linarith]; ring, ?_⟩
    have hc_eq : c = a + t • (b - a) := eq_add_of_sub_eq' ht
    rw [hc_eq]
    ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    field_simp [show (1 : ℝ) - t ≠ 0 by linarith]; ring
  · rcases le_or_gt t 1 with ht1 | ht1
    · apply hV c hc
      refine mem_hull_of_seg ha hb hac hbc ⟨1 - t, t, by linarith, ht0.le, by ring, ?_⟩
      have hc_eq : c = a + t • (b - a) := eq_add_of_sub_eq' ht
      rw [hc_eq]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    · apply hV b hb
      refine mem_hull_of_seg ha hc hab hbc.symm ⟨1 - 1 / t, 1 / t,
        by rw [sub_nonneg, div_le_one ht0]; exact ht1.le,
        div_nonneg zero_le_one ht0.le, by ring, ?_⟩
      have hc_eq : c = a + t • (b - a) := eq_add_of_sub_eq' ht
      rw [hc_eq]
      ext i; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [ht0.ne']; ring

/-- Any subsequence of a finite path has length at most the original path length. -/
lemma subseq_path_length_le {N m : ℕ} (f_pts : Fin N → Plane) (σ : Fin m → Fin N)
    (hσ : StrictMono σ) :
    ∑ j : Fin (m - 1), ‖f_pts (σ ⟨j.1 + 1, by omega⟩) - f_pts (σ ⟨j.1, by omega⟩)‖ ≤
      ∑ k : Fin (N - 1), ‖f_pts ⟨k.1 + 1, by omega⟩ - f_pts ⟨k.1, by omega⟩‖ := by
  let step : ℕ → ℝ := fun k => if h : k + 1 < N then ‖f_pts ⟨k + 1, h⟩ - f_pts ⟨k, by omega⟩‖ else 0
  have hstep_nonneg : ∀ k, 0 ≤ step k := fun k => by
    dsimp [step]; split_ifs <;> [exact norm_nonneg _; exact le_rfl]
  have hseg_le : ∀ (a b : ℕ) (hb : b < N) (hab : a ≤ b),
      ‖f_pts ⟨b, hb⟩ - f_pts ⟨a, by omega⟩‖ ≤ ∑ k ∈ Finset.Ico a b, step k := by
    intro a b hb hab
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      rw [Finset.sum_Ico_succ_top hab]
      have hsb : step b = ‖f_pts ⟨b + 1, hb⟩ - f_pts ⟨b, by omega⟩‖ := by
        dsimp [step]; simp [hb]
      rw [hsb]
      calc ‖f_pts ⟨b + 1, hb⟩ - f_pts ⟨a, by omega⟩‖
          = ‖(f_pts ⟨b + 1, hb⟩ - f_pts ⟨b, by omega⟩) + (f_pts ⟨b, by omega⟩ - f_pts ⟨a, by omega⟩)‖ := by
            congr 1; abel
        _ ≤ ‖f_pts ⟨b + 1, hb⟩ - f_pts ⟨b, by omega⟩‖ + ‖f_pts ⟨b, by omega⟩ - f_pts ⟨a, by omega⟩‖ :=
            norm_add_le _ _
        _ ≤ ‖f_pts ⟨b + 1, hb⟩ - f_pts ⟨b, by omega⟩‖ + ∑ k ∈ Finset.Ico a b, step k := by
            gcongr; exact ih (by omega)
        _ = (∑ k ∈ Finset.Ico a b, step k) + ‖f_pts ⟨b + 1, hb⟩ - f_pts ⟨b, by omega⟩‖ := add_comm _ _
  have h1 : ∀ j : Fin (m - 1),
      ‖f_pts (σ ⟨j.1 + 1, by omega⟩) - f_pts (σ ⟨j.1, by omega⟩)‖ ≤
        ∑ k ∈ Finset.Ico (σ ⟨j.1, by omega⟩).1 (σ ⟨j.1 + 1, by omega⟩).1, step k := by
    intro j
    have hlt : (σ ⟨j.1, by omega⟩).1 < (σ ⟨j.1 + 1, by omega⟩).1 := hσ (by simp [Fin.lt_def])
    exact hseg_le _ _ (σ ⟨j.1 + 1, by omega⟩).2 hlt.le
  calc ∑ j : Fin (m - 1), ‖f_pts (σ ⟨j.1 + 1, by omega⟩) - f_pts (σ ⟨j.1, by omega⟩)‖
      ≤ ∑ j : Fin (m - 1), ∑ k ∈ Finset.Ico (σ ⟨j.1, by omega⟩).1 (σ ⟨j.1 + 1, by omega⟩).1, step k :=
        Finset.sum_le_sum fun j _ => h1 j
    _ = ∑ k ∈ Finset.biUnion (Finset.univ : Finset (Fin (m - 1)))
          (fun j => Finset.Ico (σ ⟨j.1, by omega⟩).1 (σ ⟨j.1 + 1, by omega⟩).1), step k := by
        symm
        refine Finset.sum_biUnion fun j₁ _ j₂ _ hj => ?_
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_Ico] at hk1 hk2
        rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hlt
        · have : (σ ⟨j₁.1 + 1, by omega⟩).1 ≤ (σ ⟨j₂.1, by omega⟩).1 :=
            hσ.monotone (by simp [Fin.le_def]; omega)
          omega
        · have : (σ ⟨j₂.1 + 1, by omega⟩).1 ≤ (σ ⟨j₁.1, by omega⟩).1 :=
            hσ.monotone (by simp [Fin.le_def]; omega)
          omega
    _ ≤ ∑ k ∈ Finset.range (N - 1), step k := by
        refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hstep_nonneg _)
        intro k hk
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_Ico] at hk
        obtain ⟨j, hj1, hj2⟩ := hk
        simp only [Finset.mem_range]
        have := (σ ⟨j.1 + 1, by omega⟩).2
        omega
    _ = ∑ k : Fin (N - 1), ‖f_pts ⟨k.1 + 1, by omega⟩ - f_pts ⟨k.1, by omega⟩‖ := by
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [step]; simp [show k.1 + 1 < N by omega]

/-- Path length of a finite sequence `Q : Fin m → Plane`. -/
def pathLen {m : ℕ} (Q : Fin m → Plane) : ℝ :=
  ∑ j : Fin (m - 1), ‖Q ⟨j.1 + 1, by omega⟩ - Q ⟨j.1, by omega⟩‖

/-- Two segments of equal length `≤ 1` in `Plane` can be mapped into any convex set `K`
containing a unit segment by an `SE(2)` rigid motion. -/
lemma segment_covered_of_unit_segment
    (K : Set Plane) (hK_conv : Convex ℝ K)
    (a b : Plane) (ha : a ∈ K) (hb : b ∈ K) (hab : ‖b - a‖ = 1)
    (p q : Plane) (hpq : ‖q - p‖ ≤ 1) :
    ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane), p ∈ (fun x => e x + v) '' K ∧ q ∈ (fun x => e x + v) '' K := by
  let d := ‖q - p‖
  have hd0 : 0 ≤ d := norm_nonneg _
  have hd1 : d ≤ 1 := hpq
  let b' : Plane := (1 - d) • a + d • b
  have hb'K : b' ∈ K := hK_conv ha hb (by linarith) hd0 (by ring)
  have hb'a : b' - a = d • (b - a) := by
    dsimp [b']; ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  by_cases hd_eq : d = 0
  · have hpq_eq : q = p := by
      rw [← sub_eq_zero, ← norm_eq_zero]; exact hd_eq
    refine ⟨LinearIsometryEquiv.refl ℝ Plane, p - a, ⟨a, ha, by simp⟩, ⟨a, ha, by simp [hpq_eq]⟩⟩
  · have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hd_eq)
    let u : Plane := (1 / d) • (q - p)
    let w : Plane := b - a
    have hu_cs : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      have hu_norm : ‖u‖ = 1 := by
        dsimp [u]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
        change (1 / d) * d = 1; field_simp [hd_pos.ne']
      have := congrArg (fun x => x ^ 2) hu_norm
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using this
    have hw_cs : w 0 ^ 2 + w 1 ^ 2 = 1 := by
      have := congrArg (fun x => x ^ 2) hab
      simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, w] using this
    let e : Plane ≃ₗᵢ[ℝ] Plane := (rotIso (w 0) (w 1) hw_cs).symm.trans (rotIso (u 0) (u 1) hu_cs)
    have he_w : e w = u := by
      have hw_eq : rotIso (w 0) (w 1) hw_cs (pt 1 0) = w := by
        ext i; fin_cases i <;> simp [rotIso, pt]
      have hu_eq : rotIso (u 0) (u 1) hu_cs (pt 1 0) = u := by
        ext i; fin_cases i <;> simp [rotIso, pt]
      have h1 : (rotIso (w 0) (w 1) hw_cs).symm w = pt 1 0 :=
        (rotIso (w 0) (w 1) hw_cs).symm_apply_eq.mpr hw_eq.symm
      dsimp [e]; rw [h1, hu_eq]
    refine ⟨e, p - e a, ⟨a, ha, by simp⟩, ⟨b', hb'K, ?_⟩⟩
    have hdiff : e b' - e a = q - p := by
      rw [← map_sub, hb'a, map_smul, he_w]
      dsimp [u]; rw [smul_smul, mul_one_div_cancel hd_pos.ne', one_smul]
    calc e b' + (p - e a) = (e b' - e a) + p := by abel
      _ = (q - p) + p := by rw [hdiff]
      _ = q := by abel

/-- From an uncovered `w ∈ Worms`, we obtain a minimal-hull, non-collinear finite polygon
`Q : Fin m → Plane` (`3 ≤ m`) in shortest-visiting-path order with `pathLen Q ≤ 1`
that is not covered by `K` under `E(2)`. -/
theorem minimal_hull_noncollinear_path
    (K : Set Plane) (hK_closed : IsClosed K) (hK_bdd : ∃ R : ℝ, ∀ x ∈ K, ‖x‖ ≤ R)
    (hK_conv : Convex ℝ K) (hK_seg : ∃ a b, a ∈ K ∧ b ∈ K ∧ ‖b - a‖ = 1)
    (f : Set.Icc (0 : ℝ) 1 → Plane) (hf : LipschitzWith 1 f)
    (huncov : ¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      Set.range f ⊆ (fun x => e x + v) '' K) :
    ∃ (m : ℕ) (_ : 3 ≤ m) (Q : Fin m → Plane),
      Function.Injective Q ∧
      (∀ x ∈ Finset.image Q Finset.univ,
        x ∉ convexHull ℝ (((Finset.image Q Finset.univ).erase x : Finset Plane) : Set Plane)) ∧
      (∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k → cross2 (Q j - Q i) (Q k - Q i) ≠ 0) ∧
      pathLen Q ≤ 1 ∧
      (∀ π : Equiv.Perm (Fin m), pathLen Q ≤ pathLen (Q ∘ π)) ∧
      (¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
        Set.range Q ⊆ (fun x => e x + v) '' K) := by
  obtain ⟨N, hN, f_pts, _, hlen, hf_uncov⟩ := compactness_finite_witness K hK_closed hK_bdd f hf huncov
  obtain ⟨V, hVsub, hVhull, hVmin⟩ := exists_minimal_hull_finset (Finset.image f_pts Finset.univ)
  have hV_uncov : ¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      (V : Set Plane) ⊆ (fun x => e x + v) '' K := by
    rintro ⟨e, v, hsub⟩
    apply hf_uncov
    refine ⟨e, v, ?_⟩
    have himg_conv : Convex ℝ ((fun x => e x + v) '' K) := by
      have himg : (fun x => e x + v) '' K = (fun x => v + x) '' (e.toLinearMap '' K) := by
        ext y; simp only [Set.mem_image, LinearIsometryEquiv.coe_toLinearEquiv,
          LinearEquiv.coe_coe, exists_exists_and_eq_and]
        exact exists_congr fun x => and_congr_right fun _ => by simp [add_comm]
      rw [himg]
      exact (hK_conv.linear_image e.toLinearMap).translate v
    intro y hy
    exact convexHull_min hsub himg_conv (hVhull (Finset.mem_coe.mpr (Finset.mem_image.mpr (by
      obtain ⟨k, rfl⟩ := hy; exact ⟨k, Finset.mem_univ k, rfl⟩))))
  have hV_nonempty : V.Nonempty := by
    by_contra hne
    rw [Finset.not_nonempty_iff_eq_empty] at hne
    apply hV_uncov
    obtain ⟨a, _, haK, _, _⟩ := hK_seg
    exact ⟨LinearIsometryEquiv.refl ℝ Plane, 0, by simp [hne]⟩
  -- Pick index in Fin N for each v ∈ V
  have hidx : ∀ v ∈ V, ∃ k : Fin N, f_pts k = v := by
    intro v hv
    have hv' := Finset.mem_image.mp (hVsub hv)
    obtain ⟨k, _, hk⟩ := hv'
    exact ⟨k, hk⟩
  choose idx hidx_eq using fun v : {x // x ∈ V} => hidx v.1 v.2
  let Kidx : Finset (Fin N) := V.attach.image idx
  have hKidx_card : Kidx.card = V.card := by
    rw [Finset.card_image_of_injective]
    · exact Finset.card_attach
    · intro x y hxy
      ext1
      have hx := hidx_eq x
      have hy := hidx_eq y
      rw [← hx, ← hy, hxy]
  let m := V.card
  have hm_pos : 0 < m := hV_nonempty.card_pos
  let iso := Kidx.orderIsoOfFin hKidx_card
  let Q₀ : Fin m → Plane := fun j => f_pts (iso j).1
  have hQ₀_inj : Function.Injective Q₀ := by
    intro i j hij
    have hi : (iso i).1 ∈ Kidx := (iso i).2
    have hj : (iso j).1 ∈ Kidx := (iso j).2
    rw [Finset.mem_image] at hi hj
    obtain ⟨xi, _, hxi⟩ := hi
    obtain ⟨xj, _, hxj⟩ := hj
    have heq : xi.1 = xj.1 := by
      have := hidx_eq xi; have := hidx_eq xj
      dsimp [Q₀] at hij
      rw [← hxi, ← hxj] at hij
      rw [← hidx_eq xi, ← hidx_eq xj, hij]
    have hsub : xi = xj := Subtype.ext heq
    have hiso : iso i = iso j := Subtype.ext (by rw [← hxi, ← hxj, hsub])
    exact iso.injective hiso
  have hQ₀_range : Finset.image Q₀ Finset.univ = V := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      have hj := (iso j).2
      rw [Finset.mem_image] at hj
      obtain ⟨v, _, hv⟩ := hj
      dsimp [Q₀]; rw [← hv, hidx_eq v]; exact v.2
    · intro hx
      let v : {y // y ∈ V} := ⟨x, hx⟩
      have hv : idx v ∈ Kidx := Finset.mem_image_of_mem _ (Finset.mem_attach _ v)
      refine ⟨iso.symm ⟨idx v, hv⟩, ?_⟩
      dsimp [Q₀]
      have : (iso (iso.symm ⟨idx v, hv⟩)).1 = idx v := by simp
      rw [this, hidx_eq v]
  have hQ₀_len : pathLen Q₀ ≤ 1 := by
    dsimp [pathLen, Q₀]
    refine (subseq_path_length_le f_pts (fun j => (iso j).1) ?_).trans hlen
    intro i j hij
    exact iso.strictMono hij
  -- Minimize pathLen over all permutations Equiv.Perm (Fin m)
  obtain ⟨π₀, _, hπ₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm (Fin m))) (fun π => pathLen (Q₀ ∘ π))
      ⟨Equiv.refl _, Finset.mem_univ _⟩
  let Q : Fin m → Plane := Q₀ ∘ π₀
  have hQ_inj : Function.Injective Q := hQ₀_inj.comp π₀.injective
  have hQ_range : Finset.image Q Finset.univ = V := by
    rw [← hQ₀_range]
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨π₀ j, rfl⟩
    · rintro ⟨j, rfl⟩; exact ⟨π₀.symm j, by simp [Q]⟩
  have hQ_len : pathLen Q ≤ 1 := (hπ₀_min (Equiv.refl _) (Finset.mem_univ _)).trans hQ₀_len
  have hQ_min : ∀ π : Equiv.Perm (Fin m), pathLen Q ≤ pathLen (Q ∘ π) := by
    intro π
    simpa [Q, Function.comp_assoc] using hπ₀_min (π₀ * π) (Finset.mem_univ _)
  have hQ_uncov : ¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      Set.range Q ⊆ (fun x => e x + v) '' K := by
    intro hcov; apply hV_uncov
    rwa [← hQ_range, Finset.coe_image, Finset.coe_univ, Set.image_univ]
  have hm3 : 3 ≤ m := by
    by_contra hm_lt
    have hm_le : m ≤ 2 := by omega
    obtain ⟨a, b, ha, hb, hab⟩ := hK_seg
    apply hQ_uncov
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp (show m - 1 ≤ 1 by omega) with hm1 | hm1
    · have hm_eq : m = 1 := by omega
      refine ⟨LinearIsometryEquiv.refl ℝ Plane, Q ⟨0, by omega⟩ - a, ?_⟩
      rintro _ ⟨j, rfl⟩
      have hj : j = ⟨0, by omega⟩ := Fin.ext (by omega)
      rw [hj]
      exact ⟨a, ha, by simp⟩
    · have hm_eq : m = 2 := by omega
      have h01 : ‖Q ⟨1, by omega⟩ - Q ⟨0, by omega⟩‖ ≤ 1 := by
        have hlen' : pathLen Q ≤ 1 := hQ_len
        dsimp [pathLen] at hlen'
        have hsum : ∑ j : Fin (m - 1), ‖Q ⟨j.1 + 1, by omega⟩ - Q ⟨j.1, by omega⟩‖ =
            ‖Q ⟨1, by omega⟩ - Q ⟨0, by omega⟩‖ := by
          have : m - 1 = 1 := by omega
          rw [← Equiv.sum_comp (finCongr this.symm), Fin.sum_univ_one]
          rfl
        linarith
      obtain ⟨e, v, h0, h1⟩ :=
        segment_covered_of_unit_segment K hK_conv a b ha hb hab (Q ⟨0, by omega⟩) (Q ⟨1, by omega⟩) h01
      refine ⟨e, v, ?_⟩
      rintro _ ⟨j, rfl⟩
      have hj2 : j.1 < 2 := j.2.trans_eq hm_eq
      by_cases hj0 : j.1 = 0
      · convert h0 using 2; exact Fin.ext hj0
      · have hj1 : j.1 = 1 := by omega
        convert h1 using 2; exact Fin.ext hj1
  refine ⟨m, hm3, Q, hQ_inj, ?_, ?_, hQ_len, hQ_min, hQ_uncov⟩
  · rw [hQ_range]; exact hVmin
  · intro i j k hij hik hjk
    exact no_three_collinear_of_minimal hVmin
      (hQ_range ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
      (hQ_range ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j))
      (hQ_range ▸ Finset.mem_image_of_mem _ (Finset.mem_univ k))
      (hQ_inj.ne hij) (hQ_inj.ne hik) (hQ_inj.ne hjk)

/-- Isometric invariance of non-collinearity (`cross2 u v ≠ 0`). -/
lemma cross2_linearIsometryEquiv_ne_zero (e : Plane ≃ₗᵢ[ℝ] Plane) {u v : Plane}
    (h : cross2 u v ≠ 0) : cross2 (e u) (e v) ≠ 0 := by
  rcases linearIsometryEquiv_det_sq e with hdet | hdet
  · obtain ⟨c, s, hcs, he⟩ := det_one_eq_rotIso e hdet
    rw [he]
    intro h0; apply h
    dsimp [cross2, rotIso] at h0 ⊢
    have h1 : (c ^ 2 + s ^ 2) * (u 0 * v 1 - u 1 * v 0) = 0 := by
      calc (c ^ 2 + s ^ 2) * (u 0 * v 1 - u 1 * v 0)
          = (c * u 0 - s * u 1) * (s * v 0 + c * v 1) - (s * u 0 + c * u 1) * (c * v 0 - s * v 1) := by ring
        _ = 0 := h0
    rw [hcs, one_mul] at h1; exact h1
  · have hdet' : (e.trans reflectX).toLinearEquiv.det = 1 := by
      change (e.toLinearEquiv.trans reflectX.toLinearEquiv).det = 1
      rw [LinearEquiv.det_trans, hdet, reflectX_det]; norm_num
    obtain ⟨c, s, hcs, he⟩ := det_one_eq_rotIso (e.trans reflectX) hdet'
    have he_app : ∀ p, e p = reflectX (rotIso c s hcs p) := fun p => by
      ext i
      have := congrArg (fun z => reflectX (z p) i) he
      simpa [LinearIsometryEquiv.trans_apply] using this
    rw [he_app u, he_app v]
    intro h0; apply h
    simp only [cross2, rotIso, reflectX, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, pt_apply_zero, pt_apply_one] at h0 ⊢
    have h1 : (c ^ 2 + s ^ 2) * (u 0 * v 1 - u 1 * v 0) = 0 := by
      calc (c ^ 2 + s ^ 2) * (u 0 * v 1 - u 1 * v 0)
          = -((c * u 0 - s * u 1) * -(s * v 0 + c * v 1) - -(s * u 0 + c * u 1) * (c * v 0 - s * v 1)) := by ring
        _ = 0 := by rw [h0, neg_zero]
    rw [hcs, one_mul] at h1; exact h1

/-- Pigeonhole principle for sequences `ℕ → α` into a finite nonempty type. -/
lemma exists_frequently_fintype {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (f : ℕ → α) : ∃ a : α, ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ f n = a := by
  by_contra h
  push Not at h
  choose N hN using h
  let M := Finset.univ.sup N
  have hM : N (f M) ≤ M := Finset.le_sup (Finset.mem_univ (f M))
  exact hN (f M) M hM rfl

/-- If `g : ℕ → ℝ` tends to `L` and `g n ≤ 0` for arbitrarily large `n`, then `L ≤ 0`. -/
lemma le_zero_of_tendsto_frequently {g : ℕ → ℝ} {L : ℝ}
    (hg : Filter.Tendsto g Filter.atTop (nhds L))
    (hfreq : ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ g n ≤ 0) : L ≤ 0 := by
  by_contra hpos
  push Not at hpos
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hg (L / 2) (half_pos hpos)
  obtain ⟨n, hnN, hgn⟩ := hfreq N
  have hdist := hN n hnN
  rw [Real.dist_eq, abs_lt] at hdist
  linarith

/-- Rotating-calipers normal form: after an `E(2)` rigid motion, any minimal-hull
non-collinear shortest-path polygon `Q : Fin m → Plane` (`3 ≤ m`) has a bottom edge
`[Q' p_minus, Q' p_plus]` on the `x`-axis (`y = 0`, `x(p_minus) < x(p_plus)`), all other
vertices in the open upper half-plane `y > 0`, and a topmost vertex `Q' p_zero` visited
strictly between them (`p_minus < p_zero < p_plus`). -/
theorem rotating_calipers_normal_form
    {m : ℕ} (hm3 : 3 ≤ m) (Q : Fin m → Plane) (K : Set Plane)
    (hQ_inj : Function.Injective Q)
    (hQ_minhull : ∀ x ∈ Finset.image Q Finset.univ,
      x ∉ convexHull ℝ (((Finset.image Q Finset.univ).erase x : Finset Plane) : Set Plane))
    (hQ_nocol : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k → cross2 (Q j - Q i) (Q k - Q i) ≠ 0)
    (hQ_len : pathLen Q ≤ 1)
    (hQ_min : ∀ π : Equiv.Perm (Fin m), pathLen Q ≤ pathLen (Q ∘ π))
    (hQ_uncov : ¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
      Set.range Q ⊆ (fun x => e x + v) '' K) :
    ∃ (Q' : Fin m → Plane) (p_minus p_zero p_plus : Fin m),
      Function.Injective Q' ∧
      (∀ x ∈ Finset.image Q' Finset.univ,
        x ∉ convexHull ℝ (((Finset.image Q' Finset.univ).erase x : Finset Plane) : Set Plane)) ∧
      (∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k → cross2 (Q' j - Q' i) (Q' k - Q' i) ≠ 0) ∧
      pathLen Q' ≤ 1 ∧
      (∀ π : Equiv.Perm (Fin m), pathLen Q' ≤ pathLen (Q' ∘ π)) ∧
      (¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane),
        Set.range Q' ⊆ (fun x => e x + v) '' K) ∧
      p_minus.1 < p_zero.1 ∧ p_zero.1 < p_plus.1 ∧
      (Q' p_minus) 1 = 0 ∧ (Q' p_plus) 1 = 0 ∧ (Q' p_minus) 0 < (Q' p_plus) 0 ∧
      (∀ i : Fin m, 0 ≤ (Q' i) 1) ∧
      (∀ i : Fin m, i ≠ p_minus → i ≠ p_plus → 0 < (Q' i) 1) ∧
      (∀ i : Fin m, (Q' i) 1 ≤ (Q' p_zero) 1) := by
  classical
  have hm_pos : 0 < m := by omega
  have : Nonempty (Fin m) := ⟨⟨0, hm_pos⟩⟩
  let term : Fin m × Fin m → ℝ := fun p =>
    |(Q p.2 - Q p.1) 0| / (if (Q p.2 - Q p.1) 1 = 0 then 1 else |(Q p.2 - Q p.1) 1|)
  let T : ℝ := 1 + ∑ p : Fin m × Fin m, term p
  have hterm_nonneg : ∀ p, 0 ≤ term p := fun p => by
    dsimp [term]; split_ifs <;> positivity
  let u_raw : Plane := pt 1 T
  have hu_raw_distinct : ∀ i j : Fin m, i ≠ j → inner ℝ u_raw (Q i) ≠ inner ℝ u_raw (Q j) := by
    intro i j hij heq
    have hsub : inner ℝ u_raw (Q j - Q i) = 0 := by rw [inner_sub_right, sub_eq_zero]; exact heq.symm
    simp only [u_raw, PiLp.inner_apply, Fin.sum_univ_two, pt_apply_zero, pt_apply_one,
      PiLp.sub_apply, RCLike.inner_apply, conj_trivial] at hsub
    by_cases hy : Q j 1 - Q i 1 = 0
    · rw [hy] at hsub
      have hx : Q j 0 - Q i 0 = 0 := by linarith
      apply hQ_inj.ne hij
      ext k; fin_cases k <;> dsimp <;> linarith
    · have hle : term (i, j) ≤ ∑ p : Fin m × Fin m, term p :=
        Finset.single_le_sum (fun p _ => hterm_nonneg p) (Finset.mem_univ (i, j))
      have hterm_ij : term (i, j) = |Q j 0 - Q i 0| / |Q j 1 - Q i 1| := by
        dsimp [term]; simp [hy]
      have hT_gt : |Q j 0 - Q i 0| / |Q j 1 - Q i 1| < T := by
        dsimp [T]; linarith
      have habs_y : 0 < |Q j 1 - Q i 1| := abs_pos.mpr hy
      rw [div_lt_iff₀ habs_y] at hT_gt
      have hT_pos : 0 < T := by
        dsimp [T]; linarith [Finset.sum_nonneg fun p (_ : p ∈ Finset.univ) => hterm_nonneg p]
      have heq_abs : T * |Q j 1 - Q i 1| = |Q j 0 - Q i 0| := by
        rw [← abs_of_pos hT_pos, ← abs_mul]
        have : T * (Q j 1 - Q i 1) = -(Q j 0 - Q i 0) := by linarith
        rw [this, abs_neg]
      linarith
  obtain ⟨p_raw, _, hp_raw⟩ := Finset.exists_max_image Finset.univ (fun i => inner ℝ u_raw (Q i))
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  obtain ⟨q_raw, _, hq_raw⟩ := Finset.exists_max_image Finset.univ (fun i => inner ℝ (-u_raw) (Q i))
    ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
  have hpq_raw_ne : p_raw ≠ q_raw := by
    intro h; subst h
    let k : Fin m := if p_raw.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hk : k ≠ p_raw := by
      dsimp [k]; split_ifs with h0 <;> [exact Fin.ne_of_val_ne (by dsimp; omega); exact Fin.ne_of_val_ne (by dsimp; omega)]
    have h1 := hp_raw k (Finset.mem_univ k)
    have h2 := hq_raw k (Finset.mem_univ k)
    simp only [inner_neg_left, neg_le_neg_iff] at h2
    exact hu_raw_distinct k p_raw hk (le_antisymm h1 h2)
  let flip_init : Bool := decide (p_raw.1 < q_raw.1)
  let u_start : Plane := if flip_init then u_raw else -u_raw
  let p₀ : Fin m := if flip_init then p_raw else q_raw
  let q₀ : Fin m := if flip_init then q_raw else p_raw
  have hp₀_lt_q₀ : p₀.1 < q₀.1 := by
    dsimp [p₀, q₀, flip_init]
    split_ifs with h
    · exact of_decide_eq_true h
    · simp only [decide_eq_true_eq] at h
      exact lt_of_le_of_ne (not_lt.mp h) (Fin.val_ne_of_ne hpq_raw_ne.symm)
  have hu_start_distinct : ∀ i j : Fin m, i ≠ j → inner ℝ u_start (Q i) ≠ inner ℝ u_start (Q j) := by
    intro i j hij; dsimp [u_start]; split_ifs
    · exact hu_raw_distinct i j hij
    · simp only [inner_neg_left, neg_inj]; exact hu_raw_distinct i j hij
  have hp₀_max : ∀ i : Fin m, inner ℝ u_start (Q i) ≤ inner ℝ u_start (Q p₀) := by
    intro i; dsimp [u_start, p₀]; split_ifs
    · exact hp_raw i (Finset.mem_univ i)
    · exact hq_raw i (Finset.mem_univ i)
  have hq₀_max : ∀ i : Fin m, inner ℝ (-u_start) (Q i) ≤ inner ℝ (-u_start) (Q q₀) := by
    intro i; dsimp [u_start, q₀]; split_ifs
    · exact hq_raw i (Finset.mem_univ i)
    · simpa using hp_raw i (Finset.mem_univ i)
  have hu_start_ne : u_start ≠ 0 := by
    dsimp [u_start]; split_ifs <;>
    · intro h; have := congrArg (fun x => x 0) h; simp [u_raw] at this
  let u_perp : Plane := pt (-u_start 1) (u_start 0)
  let γ : ℝ → Plane := fun t => (1 - t) • u_start + (t * (2 - t)) • u_perp
  have hγ_cont : Continuous γ :=
    (Continuous.smul (continuous_const.sub continuous_id) continuous_const).add
      (Continuous.smul (continuous_id.mul (continuous_const.sub continuous_id)) continuous_const)
  have hγ_ne : ∀ t : ℝ, γ t ≠ 0 := by
    intro t ht
    have h0 := congrArg (fun x => x 0) ht
    have h1 := congrArg (fun x => x 1) ht
    simp only [γ, u_perp, PiLp.add_apply, PiLp.smul_apply, pt_apply_zero, pt_apply_one,
      smul_eq_mul, PiLp.zero_apply] at h0 h1
    have hsq : ((1 - t) ^ 2 + (t * (2 - t)) ^ 2) * (u_start 0 ^ 2 + u_start 1 ^ 2) = 0 := by
      nlinarith
    rcases mul_eq_zero.mp hsq with hA | hB
    · nlinarith [sq_nonneg (1 - t), sq_nonneg (t * (2 - t))]
    · apply hu_start_ne; ext k; fin_cases k <;> dsimp <;>
        nlinarith [sq_nonneg (u_start 0), sq_nonneg (u_start 1)]
  let inS : ℝ → Prop := fun t =>
    ∃ p q : Fin m, (∀ i, inner ℝ (γ t) (Q i) ≤ inner ℝ (γ t) (Q p)) ∧
      (∀ i, inner ℝ (-γ t) (Q i) ≤ inner ℝ (-γ t) (Q q)) ∧ p.1 < q.1
  have h0_inS : inS 0 :=
    ⟨p₀, q₀, fun i => by simpa [γ] using hp₀_max i, fun i => by simpa [γ] using hq₀_max i, hp₀_lt_q₀⟩
  have h2_notinS : ¬ inS 2 := by
    rintro ⟨p, q, hp, hq, hlt⟩
    have hγ2 : γ 2 = -u_start := by
      dsimp [γ]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    rw [hγ2] at hp hq; rw [neg_neg] at hq
    have hp_eq : p = q₀ := by
      by_contra hne
      have h1 := hp q₀; have h2 := hq₀_max p
      simp only [inner_neg_left] at h1 h2
      exact hu_start_distinct p q₀ hne (by linarith)
    have hq_eq : q = p₀ := by
      by_contra hne
      exact hu_start_distinct q p₀ hne (le_antisymm (hp₀_max q) (hq p₀))
    rw [hp_eq, hq_eq] at hlt; omega
  let stepPair : ℝ × ℝ → ℝ × ℝ := fun ab =>
    if inS ((ab.1 + ab.2) / 2) then ((ab.1 + ab.2) / 2, ab.2) else (ab.1, (ab.1 + ab.2) / 2)
  let bisect : ℕ → ℝ × ℝ := fun n => stepPair^[n] (0, 2)
  have hbisect_inv : ∀ n : ℕ,
      0 ≤ (bisect n).1 ∧ (bisect n).1 ≤ (bisect n).2 ∧ (bisect n).2 ≤ 2 ∧
      (bisect n).2 - (bisect n).1 = 2 / (2 : ℝ) ^ n ∧
      inS (bisect n).1 ∧ ¬ inS (bisect n).2 := by
    intro n
    induction n with
    | zero =>
      dsimp [bisect]; refine ⟨le_rfl, by norm_num, le_rfl, by norm_num, h0_inS, h2_notinS⟩
    | succ n ih =>
      obtain ⟨ha0, hab, hb2, hdiff, haS, hbS⟩ := ih
      have hrec : bisect (n + 1) = stepPair (bisect n) := Function.iterate_succ_apply' stepPair n (0, 2)
      rw [hrec]; dsimp only [stepPair]
      split_ifs with hm
      · refine ⟨by linarith, by linarith, hb2, ?_, hm, hbS⟩
        dsimp; rw [pow_succ, ← div_div, ← hdiff]; ring
      · refine ⟨ha0, by linarith, by linarith, ?_, haS, hm⟩
        dsimp; rw [pow_succ, ← div_div, ← hdiff]; ring
  have ha_mem : ∀ n : ℕ, (bisect n).1 ∈ Set.Icc (0 : ℝ) 2 := fun n =>
    ⟨(hbisect_inv n).1, (hbisect_inv n).2.1.trans (hbisect_inv n).2.2.1⟩
  obtain ⟨t_star, _, φ, hφ_mono, ha_lim⟩ := isCompact_Icc.tendsto_subseq ha_mem
  have hdiff_lim : Filter.Tendsto (fun j : ℕ => (bisect (φ j)).2 - (bisect (φ j)).1)
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hinv : Filter.Tendsto (fun j : ℕ => 2 * (1 / ((φ j : ℝ) + 1))) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop).const_mul (2 : ℝ)
    filter_upwards [(Metric.tendsto_nhds.mp hinv) ε hε] with j hj
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at hj
    rw [Real.dist_eq, sub_zero, (hbisect_inv (φ j)).2.2.2.1, abs_of_pos (by positivity)]
    have hpow : ((φ j : ℝ) + 1) ≤ (2 : ℝ) ^ (φ j) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := φ j))
    have hle : 2 / (2 : ℝ) ^ (φ j) ≤ 2 * (1 / ((φ j : ℝ) + 1)) := by
      rw [mul_one_div]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hpow
    exact hle.trans_lt hj
  have hb_lim : Filter.Tendsto (fun j : ℕ => (bisect (φ j)).2) Filter.atTop (nhds t_star) := by
    have := ha_lim.add hdiff_lim
    simpa using this
  have ha_wit : ∀ j : ℕ, ∃ pq : Fin m × Fin m,
      (∀ i, inner ℝ (γ (bisect (φ j)).1) (Q i) ≤ inner ℝ (γ (bisect (φ j)).1) (Q pq.1)) ∧
      (∀ i, inner ℝ (-γ (bisect (φ j)).1) (Q i) ≤ inner ℝ (-γ (bisect (φ j)).1) (Q pq.2)) ∧
      pq.1.1 < pq.2.1 := by
    intro j
    obtain ⟨p, q, hp, hq, hlt⟩ := (hbisect_inv (φ j)).2.2.2.2.1
    exact ⟨(p, q), hp, hq, hlt⟩
  choose pq_a hpq_a using ha_wit
  obtain ⟨⟨p₁, q₁⟩, hfreq_a⟩ := exists_frequently_fintype pq_a
  have hp₁_max : ∀ i : Fin m, inner ℝ (γ t_star) (Q i) ≤ inner ℝ (γ t_star) (Q p₁) := by
    intro i; rw [← sub_nonpos]
    refine le_zero_of_tendsto_frequently (g := fun j =>
        inner ℝ (γ (bisect (φ j)).1) (Q i) - inner ℝ (γ (bisect (φ j)).1) (Q p₁))
      ((((hγ_cont.tendsto t_star).comp ha_lim).inner tendsto_const_nhds).sub
        (((hγ_cont.tendsto t_star).comp ha_lim).inner tendsto_const_nhds)) fun N => ?_
    obtain ⟨j, hjN, hjeq⟩ := hfreq_a N
    refine ⟨j, hjN, sub_nonpos.mpr ?_⟩
    have := (hpq_a j).1 i; rwa [hjeq] at this
  have hq₁_max : ∀ i : Fin m, inner ℝ (-γ t_star) (Q i) ≤ inner ℝ (-γ t_star) (Q q₁) := by
    intro i; rw [← sub_nonpos]
    refine le_zero_of_tendsto_frequently (g := fun j =>
        inner ℝ (-γ (bisect (φ j)).1) (Q i) - inner ℝ (-γ (bisect (φ j)).1) (Q q₁))
      (((((hγ_cont.neg).tendsto t_star).comp ha_lim).inner tendsto_const_nhds).sub
        ((((hγ_cont.neg).tendsto t_star).comp ha_lim).inner tendsto_const_nhds)) fun N => ?_
    obtain ⟨j, hjN, hjeq⟩ := hfreq_a N
    refine ⟨j, hjN, sub_nonpos.mpr ?_⟩
    have := (hpq_a j).2.1 i; rwa [hjeq] at this
  have hp₁_lt_q₁ : p₁.1 < q₁.1 := by
    obtain ⟨j, _, hjeq⟩ := hfreq_a 0
    have := (hpq_a j).2.2; rwa [hjeq] at this
  have hb_wit : ∀ j : ℕ, ∃ pq : Fin m × Fin m,
      (∀ i, inner ℝ (γ (bisect (φ j)).2) (Q i) ≤ inner ℝ (γ (bisect (φ j)).2) (Q pq.1)) ∧
      (∀ i, inner ℝ (-γ (bisect (φ j)).2) (Q i) ≤ inner ℝ (-γ (bisect (φ j)).2) (Q pq.2)) ∧
      ¬ pq.1.1 < pq.2.1 := by
    intro j
    obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ
      (fun i => inner ℝ (γ (bisect (φ j)).2) (Q i)) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    obtain ⟨q, _, hq⟩ := Finset.exists_max_image Finset.univ
      (fun i => inner ℝ (-γ (bisect (φ j)).2) (Q i)) ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    refine ⟨(p, q), fun i => hp i (Finset.mem_univ i), fun i => hq i (Finset.mem_univ i), ?_⟩
    intro hlt
    exact (hbisect_inv (φ j)).2.2.2.2.2 ⟨p, q, fun i => hp i (Finset.mem_univ i),
      fun i => hq i (Finset.mem_univ i), hlt⟩
  choose pq_b hpq_b using hb_wit
  obtain ⟨⟨p₂, q₂⟩, hfreq_b⟩ := exists_frequently_fintype pq_b
  have hp₂_max : ∀ i : Fin m, inner ℝ (γ t_star) (Q i) ≤ inner ℝ (γ t_star) (Q p₂) := by
    intro i; rw [← sub_nonpos]
    refine le_zero_of_tendsto_frequently (g := fun j =>
        inner ℝ (γ (bisect (φ j)).2) (Q i) - inner ℝ (γ (bisect (φ j)).2) (Q p₂))
      ((((hγ_cont.tendsto t_star).comp hb_lim).inner tendsto_const_nhds).sub
        (((hγ_cont.tendsto t_star).comp hb_lim).inner tendsto_const_nhds)) fun N => ?_
    obtain ⟨j, hjN, hjeq⟩ := hfreq_b N
    refine ⟨j, hjN, sub_nonpos.mpr ?_⟩
    have := (hpq_b j).1 i; rwa [hjeq] at this
  have hq₂_max : ∀ i : Fin m, inner ℝ (-γ t_star) (Q i) ≤ inner ℝ (-γ t_star) (Q q₂) := by
    intro i; rw [← sub_nonpos]
    refine le_zero_of_tendsto_frequently (g := fun j =>
        inner ℝ (-γ (bisect (φ j)).2) (Q i) - inner ℝ (-γ (bisect (φ j)).2) (Q q₂))
      (((((hγ_cont.neg).tendsto t_star).comp hb_lim).inner tendsto_const_nhds).sub
        ((((hγ_cont.neg).tendsto t_star).comp hb_lim).inner tendsto_const_nhds)) fun N => ?_
    obtain ⟨j, hjN, hjeq⟩ := hfreq_b N
    refine ⟨j, hjN, sub_nonpos.mpr ?_⟩
    have := (hpq_b j).2.1 i; rwa [hjeq] at this
  have hnot_p₂_lt_q₂ : ¬ p₂.1 < q₂.1 := by
    obtain ⟨j, _, hjeq⟩ := hfreq_b 0
    have := (hpq_b j).2.2; rwa [hjeq] at this
  have hdisj_max : ∀ p q : Fin m,
      (∀ i, inner ℝ (γ t_star) (Q i) ≤ inner ℝ (γ t_star) (Q p)) →
      (∀ i, inner ℝ (-γ t_star) (Q i) ≤ inner ℝ (-γ t_star) (Q q)) → p ≠ q := by
    intro p q hp hq heq
    subst heq
    have hconst : ∀ i : Fin m, inner ℝ (γ t_star) (Q i) = inner ℝ (γ t_star) (Q p) := by
      intro i
      have h1 := hp i; have h2 := hq i
      simp only [inner_neg_left, neg_le_neg_iff] at h2
      exact le_antisymm h1 h2
    let i0 : Fin m := ⟨0, by omega⟩
    let i1 : Fin m := ⟨1, by omega⟩
    let i2 : Fin m := ⟨2, by omega⟩
    have hc1 : inner ℝ (γ t_star) (Q i1 - Q i0) = 0 := by
      rw [inner_sub_right, hconst i1, hconst i0, sub_self]
    have hc2 : inner ℝ (γ t_star) (Q i2 - Q i0) = 0 := by
      rw [inner_sub_right, hconst i2, hconst i0, sub_self]
    simp only [PiLp.inner_apply, Fin.sum_univ_two, PiLp.sub_apply, RCLike.inner_apply,
      conj_trivial] at hc1 hc2
    have hcr := hQ_nocol i0 i1 i2 (Fin.ne_of_val_ne (by dsimp [i0, i1]; omega))
      (Fin.ne_of_val_ne (by dsimp [i0, i2]; omega)) (Fin.ne_of_val_ne (by dsimp [i1, i2]; omega))
    have hzero : ((γ t_star) 0 ^ 2 + (γ t_star) 1 ^ 2) * cross2 (Q i1 - Q i0) (Q i2 - Q i0) = 0 := by
      dsimp [cross2]
      calc ((γ t_star) 0 ^ 2 + (γ t_star) 1 ^ 2) *
            ((Q i1 0 - Q i0 0) * (Q i2 1 - Q i0 1) - (Q i1 1 - Q i0 1) * (Q i2 0 - Q i0 0))
          = (γ t_star) 0 * ((Q i2 1 - Q i0 1) * ((Q i1 0 - Q i0 0) * (γ t_star) 0 + (Q i1 1 - Q i0 1) * (γ t_star) 1) -
              (Q i1 1 - Q i0 1) * ((Q i2 0 - Q i0 0) * (γ t_star) 0 + (Q i2 1 - Q i0 1) * (γ t_star) 1)) +
            (γ t_star) 1 * ((Q i1 0 - Q i0 0) * ((Q i2 0 - Q i0 0) * (γ t_star) 0 + (Q i2 1 - Q i0 1) * (γ t_star) 1) -
              (Q i2 0 - Q i0 0) * ((Q i1 0 - Q i0 0) * (γ t_star) 0 + (Q i1 1 - Q i0 1) * (γ t_star) 1)) := by ring
        _ = 0 := by rw [hc1, hc2]; ring
    rcases mul_eq_zero.mp hzero with hγ0 | hcr0
    · apply hγ_ne t_star; ext k; fin_cases k <;> dsimp <;>
        nlinarith [sq_nonneg ((γ t_star) 0), sq_nonneg ((γ t_star) 1)]
    · exact hcr hcr0
  have hp₁q₁ : p₁.1 ≠ q₁.1 := Fin.val_ne_of_ne (hdisj_max p₁ q₁ hp₁_max hq₁_max)
  have hp₁q₂ : p₁.1 ≠ q₂.1 := Fin.val_ne_of_ne (hdisj_max p₁ q₂ hp₁_max hq₂_max)
  have hp₂q₁ : p₂.1 ≠ q₁.1 := Fin.val_ne_of_ne (hdisj_max p₂ q₁ hp₂_max hq₁_max)
  have hp₂q₂ : p₂.1 ≠ q₂.1 := Fin.val_ne_of_ne (hdisj_max p₂ q₂ hp₂_max hq₂_max)
  have hex_triple : ∃ (u_bot : Plane) (p_minus p_zero p_plus : Fin m),
      u_bot ≠ 0 ∧ p_minus.1 < p_zero.1 ∧ p_zero.1 < p_plus.1 ∧
      (∀ i, inner ℝ u_bot (Q i) ≤ inner ℝ u_bot (Q p_minus)) ∧
      (∀ i, inner ℝ u_bot (Q i) ≤ inner ℝ u_bot (Q p_plus)) ∧
      (∀ i, inner ℝ (-u_bot) (Q i) ≤ inner ℝ (-u_bot) (Q p_zero)) := by
    let p_lo : Fin m := if p₁.1 ≤ p₂.1 then p₁ else p₂
    let p_hi : Fin m := if p₁.1 ≤ p₂.1 then p₂ else p₁
    let q_lo : Fin m := if q₁.1 ≤ q₂.1 then q₁ else q₂
    let q_hi : Fin m := if q₁.1 ≤ q₂.1 then q₂ else q₁
    have hplo_max : ∀ i, inner ℝ (γ t_star) (Q i) ≤ inner ℝ (γ t_star) (Q p_lo) := by
      intro i; dsimp [p_lo]; split_ifs <;> [exact hp₁_max i; exact hp₂_max i]
    have hphi_max : ∀ i, inner ℝ (γ t_star) (Q i) ≤ inner ℝ (γ t_star) (Q p_hi) := by
      intro i; dsimp [p_hi]; split_ifs <;> [exact hp₂_max i; exact hp₁_max i]
    have hqlo_max : ∀ i, inner ℝ (-γ t_star) (Q i) ≤ inner ℝ (-γ t_star) (Q q_lo) := by
      intro i; dsimp [q_lo]; split_ifs <;> [exact hq₁_max i; exact hq₂_max i]
    have hqhi_max : ∀ i, inner ℝ (-γ t_star) (Q i) ≤ inner ℝ (-γ t_star) (Q q_hi) := by
      intro i; dsimp [q_hi]; split_ifs <;> [exact hq₂_max i; exact hq₁_max i]
    by_cases hcmp : p_lo.1 < q_lo.1
    · refine ⟨γ t_star, p_lo, q_lo, p_hi, hγ_ne t_star, hcmp, ?_, hplo_max, hphi_max, hqlo_max⟩
      dsimp [p_lo, p_hi, q_lo] at hcmp ⊢
      split_ifs at hcmp ⊢ <;> omega
    · refine ⟨-γ t_star, q_lo, p_lo, q_hi, neg_ne_zero.mpr (hγ_ne t_star), ?_, ?_, hqlo_max, hqhi_max,
        fun i => by simpa using hplo_max i⟩
      · dsimp [p_lo, q_lo] at hcmp ⊢
        split_ifs at hcmp ⊢ <;> omega
      · dsimp [p_lo, q_lo, q_hi] at hcmp ⊢
        split_ifs at hcmp ⊢ <;> omega
  obtain ⟨u_bot, p_minus, p_zero, p_plus, hub_ne, hpm_lt_pz, hpz_lt_pp, hpm_max, hpp_max, hpz_max⟩ :=
    hex_triple
  have hub_norm_pos : 0 < ‖u_bot‖ := norm_pos_iff.mpr hub_ne
  let ν : Plane := (1 / ‖u_bot‖) • u_bot
  have hν_cs : (-ν 1) ^ 2 + (-ν 0) ^ 2 = 1 := by
    have hnorm : ‖ν‖ = 1 := by
      dsimp [ν]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp [hub_norm_pos.ne']
    have := congrArg (fun x => x ^ 2) hnorm
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, one_pow] at this
    linarith
  let e_rot : Plane ≃ₗᵢ[ℝ] Plane := rotIso (-ν 1) (-ν 0) hν_cs
  have he_rot_y : ∀ x : Plane, (e_rot x) 1 = - ((1 / ‖u_bot‖) * inner ℝ u_bot x) := by
    intro x
    simp only [e_rot, rotIso, ν, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk,
      AddHom.coe_mk, pt_apply_one, PiLp.smul_apply, smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two,
      RCLike.inner_apply, conj_trivial]
    ring
  let reflectY : Plane ≃ₗᵢ[ℝ] Plane := reflectX.trans (rotIso (-1) 0 (by norm_num))
  have hrefY_0 : ∀ x : Plane, (reflectY x) 0 = - x 0 := fun x => by
    simp [reflectY, LinearIsometryEquiv.trans_apply, rotIso]
  have hrefY_1 : ∀ x : Plane, (reflectY x) 1 = x 1 := fun x => by
    simp [reflectY, LinearIsometryEquiv.trans_apply, rotIso]
  let e_fin : Plane ≃ₗᵢ[ℝ] Plane :=
    if (e_rot (Q p_minus)) 0 ≤ (e_rot (Q p_plus)) 0 then e_rot else e_rot.trans reflectY
  have he_fin_y : ∀ x : Plane, (e_fin x) 1 = (e_rot x) 1 := by
    intro x; dsimp [e_fin]; split_ifs
    · rfl
    · simp [LinearIsometryEquiv.trans_apply, hrefY_1]
  let v_fin : Plane := pt 0 (- (e_fin (Q p_minus)) 1)
  let Q' : Fin m → Plane := fun i => e_fin (Q i) + v_fin
  have hQ'_inj : Function.Injective Q' := fun i j hij =>
    hQ_inj (e_fin.injective (add_right_cancel hij))
  have hpm_pp_eq : inner ℝ u_bot (Q p_minus) = inner ℝ u_bot (Q p_plus) :=
    le_antisymm (hpp_max p_minus) (hpm_max p_plus)
  have hQ'_pm_y : (Q' p_minus) 1 = 0 := by
    simp [Q', v_fin]
  have hQ'_pp_y : (Q' p_plus) 1 = 0 := by
    simp only [Q', v_fin, PiLp.add_apply, pt_apply_one, he_fin_y, he_rot_y, hpm_pp_eq]
    ring
  have hQ'_x_lt : (Q' p_minus) 0 < (Q' p_plus) 0 := by
    have hne : Q' p_minus ≠ Q' p_plus := hQ'_inj.ne (Fin.ne_of_val_ne (by omega))
    have hx_ne : (Q' p_minus) 0 ≠ (Q' p_plus) 0 := by
      intro hxeq; apply hne
      ext k; fin_cases k
      · exact hxeq
      · dsimp; rw [hQ'_pm_y, hQ'_pp_y]
    have hx_le : (Q' p_minus) 0 ≤ (Q' p_plus) 0 := by
      simp only [Q', v_fin, PiLp.add_apply, pt_apply_zero, add_zero]
      dsimp [e_fin]; split_ifs with h
      · exact h
      · simp only [LinearIsometryEquiv.trans_apply, hrefY_0]; linarith
    exact lt_of_le_of_ne hx_le hx_ne
  have hQ'_y_nonneg : ∀ i : Fin m, 0 ≤ (Q' i) 1 := by
    intro i
    simp only [Q', v_fin, PiLp.add_apply, pt_apply_one, he_fin_y, he_rot_y]
    have hle := hpm_max i
    have hmul : (1 / ‖u_bot‖) * inner ℝ u_bot (Q i) ≤ (1 / ‖u_bot‖) * inner ℝ u_bot (Q p_minus) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  have hQ'_nocol : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k → cross2 (Q' j - Q' i) (Q' k - Q' i) ≠ 0 := by
    intro i j k hij hik hjk
    have hsub1 : Q' j - Q' i = e_fin (Q j - Q i) := by
      dsimp [Q']; rw [add_sub_add_right_eq_sub, map_sub]
    have hsub2 : Q' k - Q' i = e_fin (Q k - Q i) := by
      dsimp [Q']; rw [add_sub_add_right_eq_sub, map_sub]
    rw [hsub1, hsub2]
    exact cross2_linearIsometryEquiv_ne_zero e_fin (hQ_nocol i j k hij hik hjk)
  have hQ'_y_pos : ∀ i : Fin m, i ≠ p_minus → i ≠ p_plus → 0 < (Q' i) 1 := by
    intro i hipm hipp
    refine lt_of_le_of_ne (hQ'_y_nonneg i) fun hy0 => ?_
    have hcr := hQ'_nocol p_minus p_plus i (Fin.ne_of_val_ne (by omega)) hipm.symm hipp.symm
    apply hcr
    dsimp [cross2]; simp only [hQ'_pm_y, hQ'_pp_y, ← hy0]; ring
  have hQ'_y_le_pz : ∀ i : Fin m, (Q' i) 1 ≤ (Q' p_zero) 1 := by
    intro i
    simp only [Q', v_fin, PiLp.add_apply, pt_apply_one, he_fin_y, he_rot_y]
    have hle := hpz_max i
    simp only [inner_neg_left] at hle
    have hmul : (1 / ‖u_bot‖) * (- inner ℝ u_bot (Q i)) ≤ (1 / ‖u_bot‖) * (- inner ℝ u_bot (Q p_zero)) :=
      mul_le_mul_of_nonneg_left hle (by positivity)
    linarith
  have hQ'_len_eq : ∀ π : Equiv.Perm (Fin m), pathLen (Q' ∘ π) = pathLen (Q ∘ π) := by
    intro π
    dsimp [pathLen, Q']
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [add_sub_add_right_eq_sub, ← map_sub, e_fin.norm_map]
  refine ⟨Q', p_minus, p_zero, p_plus, hQ'_inj, ?_, hQ'_nocol, ?_, ?_, ?_,
    hpm_lt_pz, hpz_lt_pp, hQ'_pm_y, hQ'_pp_y, hQ'_x_lt, hQ'_y_nonneg, hQ'_y_pos, hQ'_y_le_pz⟩
  · let aff : Plane →ᵃ[ℝ] Plane :=
      { toFun := fun x => e_fin x + v_fin
        linear := e_fin.toLinearMap
        map_vadd' := fun p x => by
          simp only [vadd_eq_add, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
          rw [map_add]; abel }
    have haff_inj : Function.Injective aff := fun x y hxy =>
      e_fin.injective (add_right_cancel hxy)
    intro y hy hconv
    rw [Finset.mem_image] at hy
    obtain ⟨i, _, rfl⟩ := hy
    have herase : (((Finset.image Q' Finset.univ).erase (Q' i) : Finset Plane) : Set Plane) =
        aff '' (((Finset.image Q Finset.univ).erase (Q i) : Finset Plane) : Set Plane) := by
      ext z
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_image, Finset.mem_univ, true_and,
        Set.mem_image]
      constructor
      · rintro ⟨hne, j, rfl⟩
        exact ⟨Q j, ⟨fun h => hne (by dsimp [Q']; rw [h]), j, rfl⟩, rfl⟩
      · rintro ⟨w, ⟨hwne, j, rfl⟩, rfl⟩
        exact ⟨fun h => hwne (haff_inj h), j, rfl⟩
    rw [herase, ← AffineMap.image_convexHull] at hconv
    obtain ⟨w, hw, hw_eq⟩ := hconv
    have hwi : w = Q i := haff_inj hw_eq
    rw [hwi] at hw
    exact hQ_minhull (Q i) (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hw
  · simpa using (hQ'_len_eq (Equiv.refl _)).le.trans hQ_len
  · intro π
    rw [hQ'_len_eq π]
    exact (hQ'_len_eq (Equiv.refl _)).le.trans (hQ_min π)
  · rintro ⟨e, v, hsub⟩
    apply hQ_uncov
    refine ⟨e.trans e_fin.symm, e_fin.symm (v - v_fin), ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨x, hxK, hxeq⟩ := hsub ⟨i, rfl⟩
    refine ⟨x, hxK, ?_⟩
    have h1 : e_fin (Q i) = e x + (v - v_fin) := by
      dsimp [Q'] at hxeq
      calc e_fin (Q i) = (e_fin (Q i) + v_fin) - v_fin := by abel
        _ = (e x + v) - v_fin := by rw [hxeq]
        _ = e x + (v - v_fin) := by abel
    have h2 := congrArg e_fin.symm h1
    simpa [LinearIsometryEquiv.trans_apply, map_add] using h2.symm

/-- Strict triangle inequality for non-collinear vectors in `Plane` (`cross2 u v ≠ 0`). -/
lemma norm_add_lt_of_cross2_ne_zero {u v : Plane} (h : cross2 u v ≠ 0) :
    ‖u + v‖ < ‖u‖ + ‖v‖ := by
  have hsum_nonneg : 0 ≤ ‖u‖ + ‖v‖ := by positivity
  rw [← sq_lt_sq₀ (norm_nonneg _) hsum_nonneg]
  have huv_sq : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + 2 * inner ℝ u v + ‖v‖ ^ 2 := by
    simpa [add_assoc, add_left_comm, add_comm] using norm_add_sq_real u v
  rw [huv_sq]
  have hlagrange : (‖u‖ * ‖v‖) ^ 2 - (inner ℝ u v) ^ 2 = (cross2 u v) ^ 2 := by
    rw [mul_pow]
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      PiLp.inner_apply, RCLike.inner_apply, conj_trivial, cross2]
    ring
  have hcs_strict : inner ℝ u v < ‖u‖ * ‖v‖ := by
    have hsq_lt : (inner ℝ u v) ^ 2 < (‖u‖ * ‖v‖) ^ 2 := by
      have : 0 < (cross2 u v) ^ 2 := sq_pos_of_ne_zero h
      linarith
    by_contra hge
    push Not at hge
    have hnn : 0 ≤ ‖u‖ * ‖v‖ := by positivity
    nlinarith
  nlinarith

/-- In a strictly convex quadrilateral `(Va, Vb, Vc, Vd)` in CCW order, the sum of the two
diagonals strictly exceeds the sum of either pair of opposite sides. -/
lemma convex_quad_diagonals_gt_sides {Va Vb Vc Vd : Plane}
    (habc : 0 < cross2 (Vb - Va) (Vc - Va))
    (hacd : 0 < cross2 (Vc - Va) (Vd - Va))
    (habd : 0 < cross2 (Vb - Va) (Vd - Va))
    (hbcd : 0 < cross2 (Vc - Vb) (Vd - Vb)) :
    ‖Vb - Va‖ + ‖Vd - Vc‖ < ‖Vc - Va‖ + ‖Vd - Vb‖ ∧
    ‖Vd - Va‖ + ‖Vc - Vb‖ < ‖Vc - Va‖ + ‖Vd - Vb‖ := by
  let α₁ := cross2 (Vb - Va) (Vd - Va)
  let α₂ := cross2 (Vc - Vb) (Vd - Vb)
  let β₁ := cross2 (Vb - Va) (Vc - Va)
  let β₂ := cross2 (Vc - Va) (Vd - Va)
  have hden_pos : 0 < α₁ + α₂ := by dsimp [α₁, α₂]; linarith
  have hden_eq : β₁ + β₂ = α₁ + α₂ := by
    dsimp [α₁, α₂, β₁, β₂, cross2]; ring
  let s := α₁ / (α₁ + α₂)
  let t := β₁ / (α₁ + α₂)
  have hs0 : 0 < s := div_pos habd hden_pos
  have hs1 : 0 < 1 - s := by
    have : 1 - s = α₂ / (α₁ + α₂) := by dsimp [s]; field_simp [hden_pos.ne']; ring
    rw [this]; exact div_pos hbcd hden_pos
  have ht0 : 0 < t := div_pos habc hden_pos
  have ht1 : 0 < 1 - t := by
    have : 1 - t = β₂ / (α₁ + α₂) := by
      dsimp [t]; rw [← hden_eq]; field_simp [(hden_eq ▸ hden_pos).ne']; ring
    rw [this]; exact div_pos hacd hden_pos
  let X : Plane := (1 - s) • Va + s • Vc
  have hX_alt : X = (1 - t) • Vb + t • Vd := by
    ext k; fin_cases k <;>
    · dsimp only [X, s, t]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      field_simp [hden_pos.ne']
      dsimp [α₁, α₂, β₁, cross2]; ring
  have hX_a : X - Va = s • (Vc - Va) := by
    dsimp [X]; ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hX_c : Vc - X = (1 - s) • (Vc - Va) := by
    dsimp [X]; ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hX_b : X - Vb = t • (Vd - Vb) := by
    rw [hX_alt]; ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hX_d : Vd - X = (1 - t) • (Vd - Vb) := by
    rw [hX_alt]; ext k; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
  have hdiag_ac : ‖Vc - Va‖ = ‖X - Va‖ + ‖Vc - X‖ := by
    rw [hX_a, hX_c, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hs0, abs_of_pos hs1]; ring
  have hdiag_bd : ‖Vd - Vb‖ = ‖X - Vb‖ + ‖Vd - X‖ := by
    rw [hX_b, hX_d, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht0, abs_of_pos ht1]; ring
  have hcr_diag : cross2 (Vc - Va) (Vd - Vb) = α₁ + α₂ := by
    dsimp [α₁, α₂, cross2]; ring
  constructor
  · have h1 : ‖Vb - Va‖ < ‖X - Va‖ + ‖X - Vb‖ := by
      have heq : Vb - Va = (X - Va) + (Vb - X) := by abel
      rw [heq, ← norm_neg (X - Vb), neg_sub]
      refine norm_add_lt_of_cross2_ne_zero ?_
      have hvb : Vb - X = (-t) • (Vd - Vb) := by
        rw [← neg_sub, hX_b, neg_smul]
      rw [hX_a, hvb]
      have hcr : cross2 (s • (Vc - Va)) ((-t) • (Vd - Vb)) = (- (s * t)) * cross2 (Vc - Va) (Vd - Vb) := by
        dsimp [cross2]; ring
      rw [hcr, hcr_diag]
      exact mul_ne_zero (neg_ne_zero.mpr (mul_pos hs0 ht0).ne') hden_pos.ne'
    have h2 : ‖Vd - Vc‖ ≤ ‖Vd - X‖ + ‖Vc - X‖ := by
      have heq : Vd - Vc = (Vd - X) + (X - Vc) := by abel
      rw [heq, ← norm_neg (Vc - X), neg_sub]
      exact norm_add_le _ _
    linarith
  · have h1 : ‖Vd - Va‖ < ‖X - Va‖ + ‖Vd - X‖ := by
      have heq : Vd - Va = (X - Va) + (Vd - X) := by abel
      rw [heq]
      refine norm_add_lt_of_cross2_ne_zero ?_
      rw [hX_a, hX_d]
      have hcr : cross2 (s • (Vc - Va)) ((1 - t) • (Vd - Vb)) = (s * (1 - t)) * cross2 (Vc - Va) (Vd - Vb) := by
        dsimp [cross2]; ring
      rw [hcr, hcr_diag]
      exact mul_ne_zero (mul_pos hs0 ht1).ne' hden_pos.ne'
    have h2 : ‖Vc - Vb‖ ≤ ‖Vc - X‖ + ‖X - Vb‖ := by
      have heq : Vc - Vb = (Vc - X) + (X - Vb) := by abel
      rw [heq]; exact norm_add_le _ _
    linarith

/-- CCW boundary order construction for a polygon `Q'` in normal form:
returns `B : Equiv.Perm (Fin m)` with `B 0 = p_minus`, `B 1 = p_plus`, and
`0 < cross2 (Q' (B b) - Q' (B a)) (Q' (B c) - Q' (B a))` for all `a < b < c`. -/
lemma exists_ccw_boundary_perm
    {m : ℕ} (hm3 : 3 ≤ m) (Q' : Fin m → Plane) (p_minus p_plus : Fin m)
    (hpm_ne_pp : p_minus ≠ p_plus)
    (hQ'_minhull : ∀ x ∈ Finset.image Q' Finset.univ,
      x ∉ convexHull ℝ (((Finset.image Q' Finset.univ).erase x : Finset Plane) : Set Plane))
    (hQ'_nocol : ∀ i j k : Fin m, i ≠ j → i ≠ k → j ≠ k → cross2 (Q' j - Q' i) (Q' k - Q' i) ≠ 0)
    (hpm_y : (Q' p_minus) 1 = 0) (hpp_y : (Q' p_plus) 1 = 0)
    (hx_lt : (Q' p_minus) 0 < (Q' p_plus) 0)
    (hy_pos : ∀ i : Fin m, i ≠ p_minus → i ≠ p_plus → 0 < (Q' i) 1) :
    ∃ B : Equiv.Perm (Fin m),
      B ⟨0, by omega⟩ = p_minus ∧
      B ⟨1, by omega⟩ = p_plus ∧
      ∀ a b c : Fin m, a.1 < b.1 → b.1 < c.1 →
        0 < cross2 (Q' (B b) - Q' (B a)) (Q' (B c) - Q' (B a)) := by
  classical
  let S : Finset (Fin m) := Finset.univ.erase p_minus
  have hS_card : Fintype.card {x : Fin m // x ∈ S} = m - 1 := by
    rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_fin]
  let ltRay : {x : Fin m // x ∈ S} → {x : Fin m // x ∈ S} → Prop :=
    fun x y => 0 < cross2 (Q' x.1 - Q' p_minus) (Q' y.1 - Q' p_minus)
  have hlt_irrefl : ∀ x, ¬ ltRay x x := fun x h => by
    dsimp [ltRay, cross2] at h; linarith
  have hlt_trich : ∀ x y, x ≠ y → ltRay x y ∨ ltRay y x := by
    intro x y hxy
    have hne : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
    have hxm : x.1 ≠ p_minus := (Finset.mem_erase.mp x.2).1
    have hym : y.1 ≠ p_minus := (Finset.mem_erase.mp y.2).1
    have hcr := hQ'_nocol p_minus x.1 y.1 hxm.symm hym.symm hne
    rcases lt_or_gt_of_ne hcr with hlt | hgt
    · right; dsimp [ltRay, cross2] at hlt ⊢; linarith
    · left; exact hgt
  have hpp_lt_all : ∀ y : {x : Fin m // x ∈ S}, y.1 ≠ p_plus →
      ltRay ⟨p_plus, Finset.mem_erase.mpr ⟨hpm_ne_pp.symm, Finset.mem_univ _⟩⟩ y := by
    intro y hy
    have hym : y.1 ≠ p_minus := (Finset.mem_erase.mp y.2).1
    have hy1 : 0 < (Q' y.1) 1 := hy_pos y.1 hym hy
    dsimp [ltRay, cross2]
    rw [hpm_y, hpp_y]
    nlinarith
  have hlt_trans : ∀ x y z, ltRay x y → ltRay y z → ltRay x z := by
    intro x y z hxy hyz
    have hxm : x.1 ≠ p_minus := (Finset.mem_erase.mp x.2).1
    have hym : y.1 ≠ p_minus := (Finset.mem_erase.mp y.2).1
    have hzm : z.1 ≠ p_minus := (Finset.mem_erase.mp z.2).1
    have hy_ne_pp : y.1 ≠ p_plus := by
      intro hypp
      have : ltRay y x := by
        have hx_ne_pp : x.1 ≠ p_plus := by
          intro hxpp; apply hlt_irrefl x
          have : x = y := Subtype.ext (hxpp.trans hypp.symm)
          rwa [← this] at hxy
        have h1 := hpp_lt_all x hx_ne_pp
        have heq : (⟨p_plus, Finset.mem_erase.mpr ⟨hpm_ne_pp.symm, Finset.mem_univ _⟩⟩ : {w // w ∈ S}) = y :=
          Subtype.ext hypp.symm
        rwa [heq] at h1
      dsimp [ltRay, cross2] at hxy this; linarith
    have hz_ne_pp : z.1 ≠ p_plus := by
      intro hzpp
      have : ltRay z y := by
        have h1 := hpp_lt_all y hy_ne_pp
        have heq : (⟨p_plus, Finset.mem_erase.mpr ⟨hpm_ne_pp.symm, Finset.mem_univ _⟩⟩ : {w // w ∈ S}) = z :=
          Subtype.ext hzpp.symm
        rwa [heq] at h1
      dsimp [ltRay, cross2] at hyz this; linarith
    have hy1 : 0 < (Q' y.1 - Q' p_minus) 1 := by simp [hpm_y, hy_pos y.1 hym hy_ne_pp]
    have hz1 : 0 < (Q' z.1 - Q' p_minus) 1 := by simp [hpm_y, hy_pos z.1 hzm hz_ne_pp]
    have hx1 : 0 ≤ (Q' x.1 - Q' p_minus) 1 := by
      by_cases hxpp : x.1 = p_plus
      · simp [hxpp, hpm_y, hpp_y]
      · exact (by simp [hpm_y, hy_pos x.1 hxm hxpp] : 0 < (Q' x.1 - Q' p_minus) 1).le
    have hid : (Q' y.1 - Q' p_minus) 1 * cross2 (Q' x.1 - Q' p_minus) (Q' z.1 - Q' p_minus) =
        (Q' z.1 - Q' p_minus) 1 * cross2 (Q' x.1 - Q' p_minus) (Q' y.1 - Q' p_minus) +
        (Q' x.1 - Q' p_minus) 1 * cross2 (Q' y.1 - Q' p_minus) (Q' z.1 - Q' p_minus) := by
      dsimp [cross2]; ring
    dsimp [ltRay] at hxy hyz ⊢
    nlinarith
  -- Rank map into Fin (m - 1)
  let rk : {x : Fin m // x ∈ S} → Fin (m - 1) := fun x =>
    ⟨(Finset.univ.filter (fun y => ltRay y x)).card, by
      have hsub : Finset.univ.filter (fun y => ltRay y x) ⊆ Finset.univ.erase x := by
        intro y hy
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
        exact Finset.mem_erase.mpr ⟨fun h => hlt_irrefl x (h ▸ hy), Finset.mem_univ _⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, hS_card] at hle
      omega⟩
  have hrk_lt : ∀ x y, ltRay x y → (rk x).1 < (rk y).1 := by
    intro x y hxy
    have hsub : insert x (Finset.univ.filter (fun z => ltRay z x)) ⊆
        Finset.univ.filter (fun z => ltRay z y) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      rcases hz with rfl | hzx
      · exact hxy
      · exact hlt_trans z x y hzx hxy
    have hx_notin : x ∉ Finset.univ.filter (fun z => ltRay z x) := by
      simp [hlt_irrefl x]
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hx_notin] at hle
    simpa [rk] using Nat.lt_of_succ_le hle
  have hrk_inj : Function.Injective rk := by
    intro x y hxy
    by_contra hne
    rcases hlt_trich x y hne with h | h
    · have := hrk_lt x y h; rw [hxy] at this; exact lt_irrefl _ this
    · have := hrk_lt y x h; rw [hxy] at this; exact lt_irrefl _ this
  have hrk_bij : Function.Bijective rk :=
    (Fintype.bijective_iff_injective_and_card rk).mpr ⟨hrk_inj, by rw [hS_card, Fintype.card_fin]⟩
  let eS : Fin (m - 1) ≃ {x : Fin m // x ∈ S} := (Equiv.ofBijective rk hrk_bij).symm
  have heS_mono : ∀ i j : Fin (m - 1), i.1 < j.1 → ltRay (eS i) (eS j) := by
    intro i j hij
    have hne : eS i ≠ eS j := eS.injective.ne (Fin.ne_of_val_ne (by omega))
    rcases hlt_trich (eS i) (eS j) hne with h | h
    · exact h
    · have := hrk_lt (eS j) (eS i) h
      have hi : rk (eS i) = i := Equiv.ofBijective_apply_symm_apply rk hrk_bij i
      have hj : rk (eS j) = j := Equiv.ofBijective_apply_symm_apply rk hrk_bij j
      rw [hi, hj] at this; omega
  let B_fun : Fin m → Fin m := fun k =>
    if hk0 : k.1 = 0 then p_minus else (eS ⟨k.1 - 1, by omega⟩).1
  have hB_inj : Function.Injective B_fun := by
    intro i j hij
    dsimp [B_fun] at hij
    split_ifs at hij with hi0 hj0
    · exact Fin.ext (by omega)
    · exfalso; exact (Finset.mem_erase.mp (eS ⟨j.1 - 1, by omega⟩).2).1 hij.symm
    · exfalso; exact (Finset.mem_erase.mp (eS ⟨i.1 - 1, by omega⟩).2).1 hij
    · have hsub : eS ⟨i.1 - 1, by omega⟩ = eS ⟨j.1 - 1, by omega⟩ := Subtype.ext hij
      have hfin := eS.injective hsub
      have := congrArg Fin.val hfin; dsimp at this
      exact Fin.ext (by omega)
  let B : Equiv.Perm (Fin m) := Equiv.ofBijective B_fun
    ((Fintype.bijective_iff_injective_and_card B_fun).mpr ⟨hB_inj, rfl⟩)
  have hB_apply : ∀ k : Fin m, B k = B_fun k := fun _ => rfl
  have hB0 : B ⟨0, by omega⟩ = p_minus := by simp [hB_apply, B_fun]
  have hB1 : B ⟨1, by omega⟩ = p_plus := by
    let ppS : {x : Fin m // x ∈ S} :=
      ⟨p_plus, Finset.mem_erase.mpr ⟨hpm_ne_pp.symm, Finset.mem_univ _⟩⟩
    have hrk_pp : rk ppS = ⟨0, by omega⟩ := by
      ext; dsimp [rk]
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro y _ hy
      by_cases hypp : y.1 = p_plus
      · have hy_eq : y = ppS := Subtype.ext hypp; exact hlt_irrefl ppS (hy_eq ▸ hy)
      · have h1 := hpp_lt_all y hypp
        dsimp [ltRay, cross2] at hy h1; linarith
    have heS0 : eS ⟨0, by omega⟩ = ppS := by
      rw [← hrk_pp]; exact (Equiv.ofBijective rk hrk_bij).symm_apply_apply ppS
    simp only [hB_apply, B_fun, one_ne_zero, ↓reduceDIte, Nat.sub_self]
    exact congrArg Subtype.val heS0
  refine ⟨B, hB0, hB1, ?_⟩
  intro a b c hab hbc
  have h0_lt : ∀ x y : Fin m, 0 < x.1 → x.1 < y.1 →
      0 < cross2 (Q' (B x) - Q' p_minus) (Q' (B y) - Q' p_minus) := by
    intro x y hx hy
    have hBx : B x = (eS ⟨x.1 - 1, by omega⟩).1 := by
      rw [hB_apply]; dsimp [B_fun]; split_ifs with h0 <;> [omega; rfl]
    have hBy : B y = (eS ⟨y.1 - 1, by omega⟩).1 := by
      rw [hB_apply]; dsimp [B_fun]; split_ifs with h0 <;> [omega; rfl]
    rw [hBx, hBy]
    exact heS_mono ⟨x.1 - 1, by omega⟩ ⟨y.1 - 1, by omega⟩ (by dsimp; omega)
  by_cases ha0 : a.1 = 0
  · have ha_eq : a = ⟨0, by omega⟩ := Fin.ext ha0
    rw [ha_eq, hB0]
    exact h0_lt b c (by omega) hbc
  · have ha_pos : 0 < a.1 := by omega
    have huv : 0 < cross2 (Q' (B a) - Q' p_minus) (Q' (B b) - Q' p_minus) := h0_lt a b ha_pos hab
    have hvw : 0 < cross2 (Q' (B b) - Q' p_minus) (Q' (B c) - Q' p_minus) := h0_lt b c (by omega) hbc
    have huw : 0 < cross2 (Q' (B a) - Q' p_minus) (Q' (B c) - Q' p_minus) := h0_lt a c ha_pos (hab.trans hbc)
    have hne_ab : B a ≠ B b := B.injective.ne (Fin.ne_of_val_ne (by omega))
    have hne_ac : B a ≠ B c := B.injective.ne (Fin.ne_of_val_ne (by omega))
    have hne_bc : B b ≠ B c := B.injective.ne (Fin.ne_of_val_ne (by omega))
    have hcr_ne := hQ'_nocol (B a) (B b) (B c) hne_ab hne_ac hne_bc
    rcases lt_or_gt_of_ne hcr_ne with hneg | hpos
    · exfalso
      let u := Q' (B a) - Q' p_minus
      let v := Q' (B b) - Q' p_minus
      let w := Q' (B c) - Q' p_minus
      have hrel : cross2 (Q' (B b) - Q' (B a)) (Q' (B c) - Q' (B a)) =
          cross2 u v + cross2 v w - cross2 u w := by
        dsimp [u, v, w, cross2]; ring
      have hsum_lt : cross2 u v + cross2 v w < cross2 u w := by linarith
      let α := cross2 v w / cross2 u w
      let β := cross2 u v / cross2 u w
      have hα : 0 < α := div_pos hvw huw
      have hβ : 0 < β := div_pos huv huw
      have hγ : 0 < 1 - α - β := by
        have h1 : (1 - α - β) * cross2 u w = cross2 u w - (cross2 v w + cross2 u v) := by
          dsimp only [α, β]
          rw [sub_mul, sub_mul, one_mul, div_mul_cancel₀ _ huw.ne', div_mul_cancel₀ _ huw.ne']
          ring
        nlinarith
      have hcomb_coord : ∀ idx : Fin 2,
          (Q' (B b)) idx = (1 - α - β) * (Q' p_minus) idx + α * (Q' (B a)) idx + β * (Q' (B c)) idx := by
        intro idx
        obtain ⟨D, hD⟩ : ∃ D : ℝ, D = cross2 u w := ⟨cross2 u w, rfl⟩
        have hD_ne : D ≠ 0 := hD ▸ huw.ne'
        have hcalc : (1 - α - β) * (Q' p_minus) idx + α * (Q' (B a)) idx + β * (Q' (B c)) idx =
            ((Q' p_minus) idx * (D - cross2 v w - cross2 u v) +
              cross2 v w * (Q' (B a)) idx + cross2 u v * (Q' (B c)) idx) / D := by
          dsimp only [α, β]; rw [← hD]; field_simp [hD_ne]
        rw [hcalc, eq_div_iff hD_ne, hD]
        fin_cases idx <;> (dsimp [u, v, w, cross2]; ring)
      have hcomb : Q' (B b) = (1 - α - β) • Q' p_minus + α • Q' (B a) + β • Q' (B c) := by
        ext idx; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; exact hcomb_coord idx
      let E := (Finset.image Q' Finset.univ).erase (Q' (B b))
      have hpm_E : Q' p_minus ∈ (E : Set Plane) := by
        have hne_a0 : p_minus ≠ B a := by
          rw [← hB0]; exact B.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
        have hne_b0 : p_minus ≠ B b := by
          rw [← hB0]; exact B.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
        refine Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => ?_,
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
        have hcr0 := hQ'_nocol p_minus (B a) (B b) hne_a0 hne_b0 hne_ab
        apply hcr0; rw [h]; dsimp [cross2]; ring
      have ha_E : Q' (B a) ∈ (E : Set Plane) :=
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hcr_ne (by rw [h]; dsimp [cross2]; ring),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      have hc_E : Q' (B c) ∈ (E : Set Plane) :=
        Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨fun h => hcr_ne (by rw [← h]; dsimp [cross2]; ring),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
      have hconvE := convex_convexHull ℝ (E : Set Plane)
      have hmid : (α / (α + β)) • Q' (B a) + (β / (α + β)) • Q' (B c) ∈ convexHull ℝ (E : Set Plane) :=
        hconvE (subset_convexHull ℝ _ ha_E) (subset_convexHull ℝ _ hc_E)
          (by positivity) (by positivity) (by field_simp [(add_pos hα hβ).ne'])
      have htot : (1 - (α + β)) • Q' p_minus + (α + β) • ((α / (α + β)) • Q' (B a) + (β / (α + β)) • Q' (B c)) ∈
          convexHull ℝ (E : Set Plane) :=
        hconvE (subset_convexHull ℝ _ hpm_E) hmid (by linarith) (by positivity) (by ring)
      have heq_tot : (1 - (α + β)) • Q' p_minus + (α + β) • ((α / (α + β)) • Q' (B a) + (β / (α + β)) • Q' (B c)) =
          Q' (B b) := by
        rw [hcomb]; ext k; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        field_simp [(add_pos hα hβ).ne']; ring
      rw [heq_tot] at htot
      exact hQ'_minhull (Q' (B b)) (Finset.mem_image_of_mem _ (Finset.mem_univ _)) htot
    · exact hpos

/-- 2-opt non-crossing lemma for a shortest visiting path `Q'`: no two non-adjacent edges
`(i, i + 1)` and `(j, j + 1)` (`i + 1 < j`) have interleaving cyclic boundary indices. -/
lemma shortest_path_no_crossing
    {m : ℕ} (Q' : Fin m → Plane) (B : Equiv.Perm (Fin m))
    (hB_ccw : ∀ a b c : Fin m, a.1 < b.1 → b.1 < c.1 →
      0 < cross2 (Q' (B b) - Q' (B a)) (Q' (B c) - Q' (B a)))
    (hQ'_min : ∀ π : Equiv.Perm (Fin m), pathLen Q' ≤ pathLen (Q' ∘ π))
    {i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < m)
    {a b c d : Fin m} (hab : a.1 < b.1) (hbc : b.1 < c.1) (hcd : c.1 < d.1)
    (hi_pair : (B.symm ⟨i, by omega⟩ = a ∧ B.symm ⟨i + 1, by omega⟩ = c) ∨
               (B.symm ⟨i, by omega⟩ = c ∧ B.symm ⟨i + 1, by omega⟩ = a))
    (hj_pair : (B.symm ⟨j, by omega⟩ = b ∧ B.symm ⟨j + 1, by omega⟩ = d) ∨
               (B.symm ⟨j, by omega⟩ = d ∧ B.symm ⟨j + 1, by omega⟩ = b)) : False := by
  let revNat : ℕ → ℕ := fun n => if i + 1 ≤ n ∧ n ≤ j then i + 1 + j - n else n
  have hrevNat_lt : ∀ n < m, revNat n < m := fun n hn => by dsimp [revNat]; split_ifs <;> omega
  have hrevNat_inv : ∀ n, revNat (revNat n) = n := fun n => by dsimp [revNat]; split_ifs <;> omega
  let revFun : Fin m → Fin m := fun k => ⟨revNat k.1, hrevNat_lt k.1 k.2⟩
  have hrev_inv : Function.Involutive revFun := fun k => Fin.ext (hrevNat_inv k.1)
  let π : Equiv.Perm (Fin m) := hrev_inv.toPerm
  have hπ_app : ∀ k : Fin m, π k = revFun k := fun k => congrFun hrev_inv.coe_toPerm k
  let edgeNat : ℕ → ℕ := fun n => if i + 1 ≤ n ∧ n < j then i + j - n else n
  have hedgeNat_lt : ∀ n < m - 1, edgeNat n < m - 1 := fun n hn => by dsimp [edgeNat]; split_ifs <;> omega
  have hedgeNat_inv : ∀ n, edgeNat (edgeNat n) = n := fun n => by dsimp [edgeNat]; split_ifs <;> omega
  let edgeFun : Fin (m - 1) → Fin (m - 1) := fun k => ⟨edgeNat k.1, hedgeNat_lt k.1 k.2⟩
  have hedge_inv : Function.Involutive edgeFun := fun k => Fin.ext (hedgeNat_inv k.1)
  let π_e : Equiv.Perm (Fin (m - 1)) := hedge_inv.toPerm
  have hπe_app : ∀ k : Fin (m - 1), π_e k = edgeFun k := fun k => congrFun hedge_inv.coe_toPerm k
  let termQ : Fin (m - 1) → ℝ := fun k => ‖Q' ⟨k.1 + 1, by omega⟩ - Q' ⟨k.1, by omega⟩‖
  let termπ : Fin (m - 1) → ℝ := fun k => ‖Q' (π ⟨k.1 + 1, by omega⟩) - Q' (π ⟨k.1, by omega⟩)‖
  let ei : Fin (m - 1) := ⟨i, by omega⟩
  let ej : Fin (m - 1) := ⟨j, by omega⟩
  have hei_ne_ej : ei ≠ ej := Fin.ne_of_val_ne (by dsimp [ei, ej]; omega)
  let Rest : Finset (Fin (m - 1)) := (Finset.univ.erase ej).erase ei
  have hsum_split : ∀ g : Fin (m - 1) → ℝ,
      ∑ k : Fin (m - 1), g k = g ei + g ej + ∑ k ∈ Rest, g k := by
    intro g
    have h1 : ei ∈ Finset.univ.erase ej := Finset.mem_erase.mpr ⟨hei_ne_ej, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase Finset.univ g (Finset.mem_univ ej),
        ← Finset.add_sum_erase (Finset.univ.erase ej) g h1]
    dsimp [Rest]; ring
  have hrest_eq : ∑ k ∈ Rest, termπ k = ∑ k ∈ Rest, termQ k := by
    have hmap : Finset.image π_e Rest = Rest := by
      ext k
      simp only [Finset.mem_image, Rest, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · rintro ⟨x, ⟨hxei, hxej⟩, rfl⟩
        rw [hπe_app]; dsimp [edgeFun, edgeNat]
        split_ifs
        · exact ⟨Fin.ne_of_val_ne (by dsimp [ei]; omega), Fin.ne_of_val_ne (by dsimp [ej]; omega)⟩
        · exact ⟨hxei, hxej⟩
      · intro ⟨hkei, hkej⟩
        refine ⟨π_e k, ?_, hedge_inv k⟩
        rw [hπe_app]; dsimp [edgeFun, edgeNat]
        split_ifs
        · exact ⟨Fin.ne_of_val_ne (by dsimp [ei]; omega), Fin.ne_of_val_ne (by dsimp [ej]; omega)⟩
        · exact ⟨hkei, hkej⟩
    conv_rhs => rw [← hmap, Finset.sum_image (fun x _ y _ h => π_e.injective h)]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Rest, Finset.mem_erase, Finset.mem_univ, and_true] at hk
    have hki : k.1 ≠ i := fun h => hk.1 (Fin.ext h)
    have hkj : k.1 ≠ j := fun h => hk.2 (Fin.ext h)
    dsimp [termπ, termQ]
    rw [hπ_app, hπ_app, hπe_app]
    dsimp [revFun, edgeFun]
    by_cases hmid : i + 1 ≤ k.1 ∧ k.1 < j
    · have hr1 : revNat (k.1 + 1) = i + j - k.1 := by dsimp [revNat]; split_ifs <;> omega
      have hr0 : revNat k.1 = i + j - k.1 + 1 := by dsimp [revNat]; split_ifs <;> omega
      have he0 : edgeNat k.1 = i + j - k.1 := by dsimp [edgeNat]; split_ifs; omega
      have hf1 : (⟨revNat (k.1 + 1), hrevNat_lt _ (by omega)⟩ : Fin m) = ⟨edgeNat k.1, by omega⟩ :=
        Fin.ext (hr1.trans he0.symm)
      have hf0 : (⟨revNat k.1, hrevNat_lt _ (by omega)⟩ : Fin m) = ⟨edgeNat k.1 + 1, by omega⟩ :=
        Fin.ext (hr0.trans (congrArg (· + 1) he0.symm))
      rw [hf1, hf0, norm_sub_rev]
    · have hr1 : revNat (k.1 + 1) = k.1 + 1 := by dsimp [revNat]; split_ifs <;> omega
      have hr0 : revNat k.1 = k.1 := by dsimp [revNat]; split_ifs <;> omega
      have he0 : edgeNat k.1 = k.1 := by dsimp [edgeNat]; split_ifs; omega
      have hf1 : (⟨revNat (k.1 + 1), hrevNat_lt _ (by omega)⟩ : Fin m) = ⟨edgeNat k.1 + 1, by omega⟩ :=
        Fin.ext (hr1.trans (congrArg (· + 1) he0.symm))
      have hf0 : (⟨revNat k.1, hrevNat_lt _ (by omega)⟩ : Fin m) = ⟨edgeNat k.1, by omega⟩ :=
        Fin.ext (hr0.trans he0.symm)
      rw [hf1, hf0]
  have hlen_Q : pathLen Q' = termQ ei + termQ ej + ∑ k ∈ Rest, termQ k := hsum_split termQ
  have hlen_π : pathLen (Q' ∘ π) = termπ ei + termπ ej + ∑ k ∈ Rest, termπ k := hsum_split termπ
  have h_ei_π : termπ ei = ‖Q' ⟨j, by omega⟩ - Q' ⟨i, by omega⟩‖ := by
    dsimp [termπ, ei]; rw [hπ_app, hπ_app]; dsimp [revFun]
    have hr1 : revNat (i + 1) = j := by dsimp [revNat]; rw [ite_eq_left_iff.mpr fun h => absurd ⟨le_rfl, hij.le⟩ h]; omega
    have hr0 : revNat i = i := by dsimp [revNat]; rw [ite_eq_right_iff.mpr fun h => by omega]
    congr 1; congr 1
    · congr 1; exact Fin.ext hr1
    · congr 1; exact Fin.ext hr0
  have h_ej_π : termπ ej = ‖Q' ⟨j + 1, by omega⟩ - Q' ⟨i + 1, by omega⟩‖ := by
    dsimp [termπ, ej]; rw [hπ_app, hπ_app]; dsimp [revFun]
    have hr1 : revNat (j + 1) = j + 1 := by dsimp [revNat]; rw [ite_eq_right_iff.mpr fun h => by omega]
    have hr0 : revNat j = i + 1 := by dsimp [revNat]; rw [ite_eq_left_iff.mpr fun h => absurd ⟨hij.le, le_rfl⟩ h]; omega
    congr 1; congr 1
    · congr 1; exact Fin.ext hr1
    · congr 1; exact Fin.ext hr0
  have hquad := convex_quad_diagonals_gt_sides
    (hB_ccw a b c hab hbc) (hB_ccw a c d (hab.trans hbc) hcd)
    (hB_ccw a b d hab (hbc.trans hcd)) (hB_ccw b c d hbc hcd)
  have hlt_two : termπ ei + termπ ej < termQ ei + termQ ej := by
    rw [h_ei_π, h_ej_π]; dsimp [termQ, ei, ej]
    rcases hi_pair with ⟨hia, hic⟩ | ⟨hic, hia⟩ <;> rcases hj_pair with ⟨hjb, hjd⟩ | ⟨hjd, hjb⟩
    · have hi : (⟨i, by omega⟩ : Fin m) = B a := (B.eq_symm_apply.mp hia.symm).symm
      have hi1 : (⟨i + 1, by omega⟩ : Fin m) = B c := (B.eq_symm_apply.mp hic.symm).symm
      have hj0 : (⟨j, by omega⟩ : Fin m) = B b := (B.eq_symm_apply.mp hjb.symm).symm
      have hj1 : (⟨j + 1, by omega⟩ : Fin m) = B d := (B.eq_symm_apply.mp hjd.symm).symm
      rw [hi, hi1, hj0, hj1]; exact hquad.1
    · have hi : (⟨i, by omega⟩ : Fin m) = B a := (B.eq_symm_apply.mp hia.symm).symm
      have hi1 : (⟨i + 1, by omega⟩ : Fin m) = B c := (B.eq_symm_apply.mp hic.symm).symm
      have hj0 : (⟨j, by omega⟩ : Fin m) = B d := (B.eq_symm_apply.mp hjd.symm).symm
      have hj1 : (⟨j + 1, by omega⟩ : Fin m) = B b := (B.eq_symm_apply.mp hjb.symm).symm
      rw [hi, hi1, hj0, hj1, norm_sub_rev (Q' (B b)) (Q' (B c)), norm_sub_rev (Q' (B b)) (Q' (B d))]
      exact hquad.2
    · have hi : (⟨i, by omega⟩ : Fin m) = B c := (B.eq_symm_apply.mp hic.symm).symm
      have hi1 : (⟨i + 1, by omega⟩ : Fin m) = B a := (B.eq_symm_apply.mp hia.symm).symm
      have hj0 : (⟨j, by omega⟩ : Fin m) = B b := (B.eq_symm_apply.mp hjb.symm).symm
      have hj1 : (⟨j + 1, by omega⟩ : Fin m) = B d := (B.eq_symm_apply.mp hjd.symm).symm
      rw [hi, hi1, hj0, hj1, norm_sub_rev (Q' (B b)) (Q' (B c)), norm_sub_rev (Q' (B a)) (Q' (B c))]
      linarith [hquad.2]
    · have hi : (⟨i, by omega⟩ : Fin m) = B c := (B.eq_symm_apply.mp hic.symm).symm
      have hi1 : (⟨i + 1, by omega⟩ : Fin m) = B a := (B.eq_symm_apply.mp hia.symm).symm
      have hj0 : (⟨j, by omega⟩ : Fin m) = B d := (B.eq_symm_apply.mp hjd.symm).symm
      have hj1 : (⟨j + 1, by omega⟩ : Fin m) = B b := (B.eq_symm_apply.mp hjb.symm).symm
      rw [hi, hi1, hj0, hj1,
          norm_sub_rev (Q' (B a)) (Q' (B c)),
          norm_sub_rev (Q' (B b)) (Q' (B d))]
      linarith [hquad.1]
  have hmin := hQ'_min π
  linarith

/-- Discrete intermediate value lemma for `ℕ → Bool`: if `P a ≠ P b` with `a ≤ b`,
there exists `j` with `a ≤ j ∧ j < b ∧ P j ≠ P (j + 1)`. -/
lemma exists_bool_jump (P : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) (hne : P a ≠ P b) :
    ∃ j : ℕ, a ≤ j ∧ j < b ∧ P j ≠ P (j + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact absurd rfl hne
  | succ b hab ih =>
    by_cases hpb : P a = P b
    · exact ⟨b, hab, Nat.lt_succ_self b, hpb ▸ hne⟩
    · obtain ⟨j, haj, hjb, hjne⟩ := ih hpb
      exact ⟨j, haj, Nat.lt_succ_of_lt hjb, hjne⟩

/-- Piecewise modular distance `(x - s) mod m` for `0 ≤ s < m` and `0 ≤ x < m`. -/
def ccwDist (m s x : ℕ) : ℕ :=
  if s = 0 then x else if x < s then x + m - s else x - s

lemma ccwDist_lt {m s x : ℕ} (hs : s < m) (hx : x < m) : ccwDist m s x < m := by
  dsimp [ccwDist]; split_ifs <;> omega

def ccwDist_compl_start (m s L : ℕ) : ℕ :=
  if L = 0 then s else if s + L < m then s + L else s + L - m

lemma ccwDist_compl {m s L x : ℕ} (hs : s < m) (hL : L ≤ m) (hx : x < m) :
    ccwDist_compl_start m s L < m ∧
    (¬ ccwDist m s x < L ↔ ccwDist m (ccwDist_compl_start m s L) x < m - L) := by
  dsimp [ccwDist, ccwDist_compl_start]; split_ifs <;> omega

def ccwDist_next (m s : ℕ) : ℕ :=
  if s + 1 < m then s + 1 else 0

lemma ccwDist_erase_left {m s L x : ℕ} (hs : s < m) (hL0 : 0 < L) (hL : L ≤ m) (hx : x < m) :
    ccwDist_next m s < m ∧ ((ccwDist m s x < L ∧ x ≠ s) ↔ ccwDist m (ccwDist_next m s) x < L - 1) := by
  by_cases hs1 : s + 1 < m
  · have hn : ccwDist_next m s = s + 1 := by simp [ccwDist_next, hs1]
    rw [hn]; dsimp [ccwDist]; split_ifs <;> omega
  · have hn : ccwDist_next m s = 0 := by simp [ccwDist_next, hs1]
    rw [hn]; dsimp [ccwDist]; split_ifs <;> omega

def ccwDist_last (m s L : ℕ) : ℕ :=
  if s + L - 1 < m then s + L - 1 else s + L - 1 - m

lemma ccwDist_erase_right {m s L x : ℕ} (hs : s < m) (hL0 : 0 < L) (hL : L ≤ m) (hx : x < m) :
    ccwDist_last m s L < m ∧
    ccwDist m s (ccwDist_last m s L) = L - 1 ∧
    ((ccwDist m s x < L ∧ x ≠ ccwDist_last m s L) ↔ ccwDist m s x < L - 1) := by
  dsimp [ccwDist, ccwDist_last]; split_ifs <;> omega

lemma ccwDist_interleave {m s L u v w₁ w₂ : ℕ} (hs : s < m) (_hLm : L < m)
    (hu : u < m) (hv : v < m) (_hw₁ : w₁ < m) (hw₂ : w₂ < m)
    (hdu : L ≤ ccwDist m s u)
    (hdv0 : 0 < ccwDist m s v) (hdvL : ccwDist m s v + 1 < L)
    (hdw₁ : ccwDist m s w₁ < ccwDist m s v)
    (hdw₂_lo : ccwDist m s v < ccwDist m s w₂) (hdw₂_hi : ccwDist m s w₂ < L) :
    (w₁ < v ∧ v < w₂ ∧ w₂ < u) ∨ (v < w₂ ∧ w₂ < u ∧ u < w₁) ∨
    (w₂ < u ∧ u < w₁ ∧ w₁ < v) ∨ (u < w₁ ∧ w₁ < v ∧ v < w₂) := by
  dsimp [ccwDist] at hdu hdv0 hdvL hdw₁ hdw₂_lo hdw₂_hi
  split_ifs at hdu hdv0 hdvL hdw₁ hdw₂_lo hdw₂_hi <;> omega

/-- Symmetric wrapper around `shortest_path_no_crossing` allowing `(i, j)` to match either
diagonal of `(a, b, c, d)`. -/
lemma shortest_path_no_crossing_both
    {m : ℕ} (Q' : Fin m → Plane) (B : Equiv.Perm (Fin m))
    (hB_ccw : ∀ a b c : Fin m, a.1 < b.1 → b.1 < c.1 →
      0 < cross2 (Q' (B b) - Q' (B a)) (Q' (B c) - Q' (B a)))
    (hQ'_min : ∀ π : Equiv.Perm (Fin m), pathLen Q' ≤ pathLen (Q' ∘ π))
    {i j : ℕ} (hij : i + 1 < j) (hj : j + 1 < m)
    {u v w₁ w₂ : Fin m}
    (hint : (w₁.1 < v.1 ∧ v.1 < w₂.1 ∧ w₂.1 < u.1) ∨ (v.1 < w₂.1 ∧ w₂.1 < u.1 ∧ u.1 < w₁.1) ∨
            (w₂.1 < u.1 ∧ u.1 < w₁.1 ∧ w₁.1 < v.1) ∨ (u.1 < w₁.1 ∧ w₁.1 < v.1 ∧ v.1 < w₂.1))
    (hi_uv : (B.symm ⟨i, by omega⟩ = u ∧ B.symm ⟨i + 1, by omega⟩ = v) ∨
             (B.symm ⟨i, by omega⟩ = v ∧ B.symm ⟨i + 1, by omega⟩ = u))
    (hj_w : (B.symm ⟨j, by omega⟩ = w₁ ∧ B.symm ⟨j + 1, by omega⟩ = w₂) ∨
            (B.symm ⟨j, by omega⟩ = w₂ ∧ B.symm ⟨j + 1, by omega⟩ = w₁)) : False := by
  -- Notice if i has {b, d} and j has {a, c}, we just shift? No: shortest_path_no_crossing only used
  -- that {i, i+1} and {j, j+1} are the two diagonals of (a, b, c, d)! Let's check all 4 cyclic orders:
  -- Actually in `shortest_path_no_crossing`, we only needed `i + 1 < j`, NOT `i < j` in any asymmetric way:
  -- Wait: if i has {b, d} and j has {a, c}, edge i+1..j reversal replaces {b,d} & {a,c} with
  -- (B_i, B_j) and (B_{i+1}, B_{j+1}), which are STILL two opposite sides of (a, b, c, d)!
  rcases hint with ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩ | ⟨c1, c2, c3⟩
  · -- w₁ < v < w₂ < u: i has {v, u} = {b, d}! Wait: let's handle {b, d} on i directly via reverse path Q'_rev!
    -- Even simpler: reverse the whole path Q'_rev(t) = Q'(m - 1 - t), which swaps i and m - 2 - j!
    let revAllNat : ℕ → ℕ := fun n => m - 1 - n
    have hrevAll_inv : Function.Involutive (fun k : Fin m => (⟨m - 1 - k.1, by omega⟩ : Fin m)) :=
      fun k => Fin.ext (by dsimp; omega)
    let ρ : Equiv.Perm (Fin m) := hrevAll_inv.toPerm
    have hρ_app : ∀ k : Fin m, ρ k = ⟨m - 1 - k.1, by omega⟩ := fun k => congrFun hrevAll_inv.coe_toPerm k
    let Q_rev : Fin m → Plane := Q' ∘ ρ
    have hlen_rev : ∀ σ : Equiv.Perm (Fin m), pathLen (Q_rev ∘ σ) = pathLen (Q' ∘ (ρ * σ)) := fun _ => rfl
    have hpath_rev_eq : ∀ f : Fin m → Plane, pathLen (f ∘ ρ) = pathLen f := by
      intro f
      dsimp [pathLen]
      let eEdge : Fin (m - 1) ≃ Fin (m - 1) :=
        { toFun := fun k => ⟨m - 2 - k.1, by omega⟩
          invFun := fun k => ⟨m - 2 - k.1, by omega⟩
          left_inv := fun k => Fin.ext (by dsimp; omega)
          right_inv := fun k => Fin.ext (by dsimp; omega) }
      conv_rhs => rw [← Equiv.sum_comp eEdge]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [eEdge]
      rw [hρ_app, hρ_app]
      have h1 : (⟨m - 1 - (k.1 + 1), by omega⟩ : Fin m) = ⟨m - 2 - k.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨m - 1 - k.1, by omega⟩ : Fin m) = ⟨m - 2 - k.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2, norm_sub_rev]
    have hQ_rev_min : ∀ σ : Equiv.Perm (Fin m), pathLen Q_rev ≤ pathLen (Q_rev ∘ σ) := by
      intro σ
      change pathLen (Q' ∘ ρ) ≤ pathLen (Q' ∘ (ρ * σ))
      rw [hpath_rev_eq Q']
      exact hQ'_min (ρ * σ)
    let B_rev : Equiv.Perm (Fin m) := B.trans ρ.symm
    have hB_rev_ccw : ∀ a b c : Fin m, a.1 < b.1 → b.1 < c.1 →
        0 < cross2 (Q_rev (B_rev b) - Q_rev (B_rev a)) (Q_rev (B_rev c) - Q_rev (B_rev a)) := by
      intro a b c hab hbc
      have hBa : Q_rev (B_rev a) = Q' (B a) := by dsimp [Q_rev, B_rev]; simp
      have hBb : Q_rev (B_rev b) = Q' (B b) := by dsimp [Q_rev, B_rev]; simp
      have hBc : Q_rev (B_rev c) = Q' (B c) := by dsimp [Q_rev, B_rev]; simp
      rw [hBa, hBb, hBc]; exact hB_ccw a b c hab hbc
    have hsymm_rev : ∀ t : Fin m, B_rev.symm t = B.symm (ρ t) := fun _ => rfl
    let i' := m - 2 - j
    let j' := m - 2 - i
    have hij' : i' + 1 < j' := by omega
    have hj' : j' + 1 < m := by omega
    have hi'0 : ρ ⟨i', by omega⟩ = ⟨j + 1, by omega⟩ := by rw [hρ_app]; exact Fin.ext (by dsimp [i']; omega)
    have hi'1 : ρ ⟨i' + 1, by omega⟩ = ⟨j, by omega⟩ := by rw [hρ_app]; exact Fin.ext (by dsimp [i']; omega)
    have hj'0 : ρ ⟨j', by omega⟩ = ⟨i + 1, by omega⟩ := by rw [hρ_app]; exact Fin.ext (by dsimp [j']; omega)
    have hj'1 : ρ ⟨j' + 1, by omega⟩ = ⟨i, by omega⟩ := by rw [hρ_app]; exact Fin.ext (by dsimp [j']; omega)
    refine shortest_path_no_crossing Q_rev B_rev hB_rev_ccw hQ_rev_min hij' hj' c1 c2 c3 ?_ ?_
    · rw [hsymm_rev, hsymm_rev, hi'0, hi'1]
      rcases hj_w with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
    · rw [hsymm_rev, hsymm_rev, hj'0, hj'1]
      rcases hi_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
  · exact shortest_path_no_crossing Q' B hB_ccw hQ'_min hij hj c1 c2 c3
      (hi_uv.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2⟩))
      (hj_w.elim (fun ⟨h1, h2⟩ => Or.inr ⟨h1, h2⟩) (fun ⟨h1, h2⟩ => Or.inl ⟨h1, h2⟩))
  · -- w₂ < u < w₁ < v: same reversal trick as case 1!
    have hrevAll_inv : Function.Involutive (fun k : Fin m => (⟨m - 1 - k.1, by omega⟩ : Fin m)) :=
      fun k => Fin.ext (by dsimp; omega)
    let ρ : Equiv.Perm (Fin m) := hrevAll_inv.toPerm
    have hρ_app : ∀ k : Fin m, ρ k = ⟨m - 1 - k.1, by omega⟩ := fun k => congrFun hrevAll_inv.coe_toPerm k
    let Q_rev : Fin m → Plane := Q' ∘ ρ
    have hpath_rev_eq : ∀ f : Fin m → Plane, pathLen (f ∘ ρ) = pathLen f := by
      intro f; dsimp [pathLen]
      let eEdge : Fin (m - 1) ≃ Fin (m - 1) :=
        { toFun := fun k => ⟨m - 2 - k.1, by omega⟩
          invFun := fun k => ⟨m - 2 - k.1, by omega⟩
          left_inv := fun k => Fin.ext (by dsimp; omega)
          right_inv := fun k => Fin.ext (by dsimp; omega) }
      conv_rhs => rw [← Equiv.sum_comp eEdge]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [eEdge]; rw [hρ_app, hρ_app]
      have h1 : (⟨m - 1 - (k.1 + 1), by omega⟩ : Fin m) = ⟨m - 2 - k.1, by omega⟩ := Fin.ext (by dsimp; omega)
      have h2 : (⟨m - 1 - k.1, by omega⟩ : Fin m) = ⟨m - 2 - k.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [h1, h2, norm_sub_rev]
    have hQ_rev_min : ∀ σ : Equiv.Perm (Fin m), pathLen Q_rev ≤ pathLen (Q_rev ∘ σ) := by
      intro σ; change pathLen (Q' ∘ ρ) ≤ pathLen (Q' ∘ (ρ * σ)); rw [hpath_rev_eq Q']; exact hQ'_min (ρ * σ)
    let B_rev : Equiv.Perm (Fin m) := B.trans ρ.symm
    have hB_rev_ccw : ∀ a b c : Fin m, a.1 < b.1 → b.1 < c.1 →
        0 < cross2 (Q_rev (B_rev b) - Q_rev (B_rev a)) (Q_rev (B_rev c) - Q_rev (B_rev a)) := by
      intro a b c hab hbc
      have hBa : Q_rev (B_rev a) = Q' (B a) := by dsimp [Q_rev, B_rev]; simp
      have hBb : Q_rev (B_rev b) = Q' (B b) := by dsimp [Q_rev, B_rev]; simp
      have hBc : Q_rev (B_rev c) = Q' (B c) := by dsimp [Q_rev, B_rev]; simp
      rw [hBa, hBb, hBc]; exact hB_ccw a b c hab hbc
    have hsymm_rev : ∀ t : Fin m, B_rev.symm t = B.symm (ρ t) := fun _ => rfl
    let i' := m - 2 - j
    let j' := m - 2 - i
    have hij' : i' + 1 < j' := by omega
    have hj' : j' + 1 < m := by omega
    have hi'0 : ρ ⟨i', by omega⟩ = ⟨j + 1, by omega⟩ := by rw [hρ_app]; exact Fin.ext (by dsimp [i']; omega)
    have hi'1 : ρ ⟨i' + 1, by omega⟩ = ⟨j, by omega⟩ := by rw [hρ_app]; exact Fin.ext (by dsimp [i']; omega)
    have hj'0 : ρ ⟨j', by omega⟩ = ⟨i + 1, by omega⟩ := by rw [hρ_app]; exact Fin.ext (by dsimp [j']; omega)
    have hj'1 : ρ ⟨j' + 1, by omega⟩ = ⟨i, by omega⟩ := by rw [hρ_app]; exact Fin.ext (by dsimp [j']; omega)
    refine shortest_path_no_crossing Q_rev B_rev hB_rev_ccw hQ_rev_min hij' hj' c1 c2 c3 ?_ ?_
    · rw [hsymm_rev, hsymm_rev, hi'0, hi'1]
      rcases hj_w with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h2, h1⟩
      · exact Or.inr ⟨h2, h1⟩
    · rw [hsymm_rev, hsymm_rev, hj'0, hj'1]
      rcases hi_uv with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩
  · exact shortest_path_no_crossing Q' B hB_ccw hQ'_min hij hj c1 c2 c3 hi_uv hj_w

/-- Every visited prefix `{x | (B x).1 ≤ r}` (`r < m`) of a shortest visiting path `Q'`
is a cyclic interval in `Fin m`. -/
lemma shortest_path_cyclic_prefixes
    {m : ℕ} (_hm3 : 3 ≤ m) (Q' : Fin m → Plane) (B : Equiv.Perm (Fin m))
    (hB_ccw : ∀ a b c : Fin m, a.1 < b.1 → b.1 < c.1 →
      0 < cross2 (Q' (B b) - Q' (B a)) (Q' (B c) - Q' (B a)))
    (hQ'_min : ∀ π : Equiv.Perm (Fin m), pathLen Q' ≤ pathLen (Q' ∘ π)) :
    ∀ r : ℕ, r < m → ∃ s L : ℕ, s < m ∧ L ≤ m ∧
      ∀ x : Fin m, (B x).1 ≤ r ↔ ccwDist m s x.1 < L := by
  have hsuffix : ∀ k : ℕ, (hk : k < m) →
      ∃ s : ℕ, s < m ∧
        (∀ x : Fin m, k ≤ (B x).1 ↔ ccwDist m s x.1 < m - k) ∧
        (ccwDist m s (B.symm ⟨k, hk⟩).1 = 0 ∨ ccwDist m s (B.symm ⟨k, hk⟩).1 = m - k - 1) := by
    intro k
    induction k with
    | zero =>
      intro hk0
      refine ⟨(B.symm ⟨0, hk0⟩).1, (B.symm ⟨0, hk0⟩).2, ?_, Or.inl ?_⟩
      · intro x; simp only [Nat.zero_le, Nat.sub_zero, true_iff]
        exact ccwDist_lt (B.symm ⟨0, hk0⟩).2 x.2
      · dsimp [ccwDist]; split_ifs <;> omega
    | succ k ih =>
      intro hk1
      obtain ⟨s, hs, hmem, hend⟩ := ih (by omega)
      set bk : Fin m := B.symm ⟨k, by omega⟩
      set bk1 : Fin m := B.symm ⟨k + 1, hk1⟩
      have hbk_lt_m : bk.1 < m := bk.2
      have hbk1_lt_m : bk1.1 < m := bk1.2
      have hstep : ∃ s' : ℕ, s' < m ∧
          (∀ x : Fin m, k + 1 ≤ (B x).1 ↔ ccwDist m s' x.1 < m - (k + 1)) ∧
          m - (k + 1) ≤ ccwDist m s' bk.1 := by
        have hmem_succ : ∀ x : Fin m, k + 1 ≤ (B x).1 ↔ (ccwDist m s x.1 < m - k ∧ x.1 ≠ bk.1) := by
          intro x
          rw [← hmem x]
          constructor
          · intro h; refine ⟨by omega, fun hxeq => ?_⟩
            have hx_bk : x = bk := Fin.ext hxeq
            have hBx_k : (B x).1 = k := by rw [hx_bk]; simp [bk]
            omega
          · rintro ⟨hle, hne⟩
            rcases Nat.eq_or_lt_of_le hle with hBx_eq | hBx_gt
            · exfalso
              have hBx : B x = ⟨k, by omega⟩ := Fin.ext hBx_eq.symm
              have hx_bk : x = bk := B.eq_symm_apply.mpr hBx
              exact hne (congrArg Fin.val hx_bk)
            · exact hBx_gt
        rcases hend with hleft | hright
        · have heq_s : bk.1 = s := by
            dsimp [ccwDist] at hleft; split_ifs at hleft <;> omega
          have hs₁ : ccwDist_next m s < m := (ccwDist_erase_left hs (L := m - k) (by omega) (by omega) bk.2).1
          refine ⟨ccwDist_next m s, hs₁, fun x => ?_, ?_⟩
          · rw [hmem_succ x, heq_s]
            have h := (ccwDist_erase_left hs (L := m - k) (by omega) (by omega) x.2).2
            rwa [show m - k - 1 = m - (k + 1) by omega] at h
          · rw [heq_s]
            by_cases hs1 : s + 1 < m
            · have hn : ccwDist_next m s = s + 1 := by simp [ccwDist_next, hs1]
              rw [hn]; dsimp [ccwDist]; split_ifs <;> omega
            · have hn : ccwDist_next m s = 0 := by simp [ccwDist_next, hs1]
              rw [hn]; dsimp [ccwDist]; omega
        · have he_prop := ccwDist_erase_right hs (L := m - k) (by omega) (by omega) bk.2
          have heq_e : bk.1 = ccwDist_last m s (m - k) := by
            have h1 : ccwDist m s (ccwDist_last m s (m - k)) = m - k - 1 := he_prop.2.1
            have he_lt : ccwDist_last m s (m - k) < m := he_prop.1
            dsimp [ccwDist] at hright h1; split_ifs at hright h1 <;> omega
          refine ⟨s, hs, fun x => ?_, ?_⟩
          · rw [hmem_succ x, heq_e]
            have h := (ccwDist_erase_right hs (L := m - k) (by omega) (by omega) x.2).2.2
            rwa [show m - k - 1 = m - (k + 1) by omega] at h
          · rw [heq_e]; have h1 := he_prop.2.1; omega
      obtain ⟨s', hs', hmem', hbk_out⟩ := hstep
      refine ⟨s', hs', hmem', ?_⟩
      have hbk1_in : ccwDist m s' bk1.1 < m - (k + 1) := by
        rw [← hmem' bk1]; simp [bk1]
      by_contra hmid
      have hmid1 : ccwDist m s' bk1.1 ≠ 0 := fun h => hmid (Or.inl h)
      have hmid2 : ccwDist m s' bk1.1 ≠ m - (k + 1) - 1 := fun h => hmid (Or.inr h)
      have hd_pos : 0 < ccwDist m s' bk1.1 := by omega
      have hd_hi : ccwDist m s' bk1.1 + 1 < m - (k + 1) := by omega
      let x_first : Fin m := ⟨s', hs'⟩
      have hel_prop := ccwDist_erase_right hs' (L := m - (k + 1)) (by omega) (by omega) bk1.2
      let x_last : Fin m := ⟨ccwDist_last m s' (m - (k + 1)), hel_prop.1⟩
      have hdf : ccwDist m s' x_first.1 = 0 := by dsimp [x_first, ccwDist]; split_ifs <;> omega
      have hdl : ccwDist m s' x_last.1 = m - (k + 1) - 1 := hel_prop.2.1
      have htf_ge : k + 2 ≤ (B x_first).1 := by
        have h1 : k + 1 ≤ (B x_first).1 := (hmem' x_first).mpr (by rw [hdf]; omega)
        have hne : (B x_first).1 ≠ k + 1 := by
          intro heq
          have : x_first = bk1 := B.eq_symm_apply.mpr (Fin.ext heq)
          rw [this] at hdf; exact hmid1 hdf
        omega
      have htl_ge : k + 2 ≤ (B x_last).1 := by
        have h1 : k + 1 ≤ (B x_last).1 := (hmem' x_last).mpr (by rw [hdl]; omega)
        have hne : (B x_last).1 ≠ k + 1 := by
          intro heq
          have : x_last = bk1 := B.eq_symm_apply.mpr (Fin.ext heq)
          rw [this] at hdl; exact hmid2 hdl
        omega
      let P : ℕ → Bool := fun t =>
        if ht : t < m then decide (ccwDist m s' (B.symm ⟨t, ht⟩).1 < ccwDist m s' bk1.1) else false
      have hPf : P (B x_first).1 = true := by
        dsimp [P]; split_ifs with hlt
        · simp [hdf, hd_pos]
        · exfalso; exact hlt (B x_first).2
      have hPl : P (B x_last).1 = false := by
        dsimp [P]; split_ifs with hlt
        · simp [hdl]; omega
        · rfl
      obtain ⟨j, hj_ge, hj1, hj_jump⟩ : ∃ j : ℕ, k + 2 ≤ j ∧ j + 1 < m ∧ P j ≠ P (j + 1) := by
        rcases le_total (B x_first).1 (B x_last).1 with hle | hle
        · obtain ⟨j, h1, h2, h3⟩ := exists_bool_jump P hle (by rw [hPf, hPl]; decide)
          have hblt := (B x_last).2
          exact ⟨j, by omega, by omega, h3⟩
        · obtain ⟨j, h1, h2, h3⟩ := exists_bool_jump P hle (by rw [hPl, hPf]; decide)
          have hbft := (B x_first).2
          exact ⟨j, by omega, by omega, h3⟩
      have hside : ∀ (t : ℕ) (ht : t < m), k + 2 ≤ t →
          ccwDist m s' (B.symm ⟨t, ht⟩).1 < ccwDist m s' bk1.1 ∨
          (ccwDist m s' bk1.1 < ccwDist m s' (B.symm ⟨t, ht⟩).1 ∧
           ccwDist m s' (B.symm ⟨t, ht⟩).1 < m - (k + 1)) := by
        intro t ht htk
        have hin : ccwDist m s' (B.symm ⟨t, ht⟩).1 < m - (k + 1) := by
          rw [← hmem' (B.symm ⟨t, ht⟩)]; simp; omega
        have hne_val : (B.symm ⟨t, ht⟩).1 ≠ bk1.1 :=
          Fin.val_ne_of_ne (B.symm.injective.ne (Fin.ne_of_val_ne (by dsimp; omega)))
        have hne_d : ccwDist m s' (B.symm ⟨t, ht⟩).1 ≠ ccwDist m s' bk1.1 := by
          have hbt := (B.symm ⟨t, ht⟩).2
          dsimp [ccwDist]; split_ifs <;> omega
        omega
      have hj_lt_m : j < m := by omega
      have hPj_def : P j = decide (ccwDist m s' (B.symm ⟨j, hj_lt_m⟩).1 < ccwDist m s' bk1.1) := by
        simp only [P, hj_lt_m, ↓reduceDIte]
      have hPj1_def : P (j + 1) = decide (ccwDist m s' (B.symm ⟨j + 1, hj1⟩).1 < ccwDist m s' bk1.1) := by
        simp only [P, hj1, ↓reduceDIte]
      rw [hPj_def, hPj1_def] at hj_jump
      rcases hside j (by omega) hj_ge with hj_lo | ⟨hj_hi1, hj_hi2⟩ <;>
        rcases hside (j + 1) hj1 (by omega) with hj1_lo | ⟨hj1_hi1, hj1_hi2⟩
      · exfalso; simp [hj_lo, hj1_lo] at hj_jump
      · have hint := ccwDist_interleave hs' (L := m - (k + 1)) (by omega)
          bk.2 bk1.2 (B.symm ⟨j, by omega⟩).2 (B.symm ⟨j + 1, hj1⟩).2
          hbk_out hd_pos hd_hi hj_lo hj1_hi1 hj1_hi2
        exact shortest_path_no_crossing_both Q' B hB_ccw hQ'_min (i := k) (j := j) (by omega) hj1
          (u := bk) (v := bk1) (w₁ := B.symm ⟨j, by omega⟩) (w₂ := B.symm ⟨j + 1, hj1⟩)
          hint (Or.inl ⟨rfl, rfl⟩) (Or.inl ⟨rfl, rfl⟩)
      · have hint := ccwDist_interleave hs' (L := m - (k + 1)) (by omega)
          bk.2 bk1.2 (B.symm ⟨j + 1, hj1⟩).2 (B.symm ⟨j, by omega⟩).2
          hbk_out hd_pos hd_hi hj1_lo hj_hi1 hj_hi2
        exact shortest_path_no_crossing_both Q' B hB_ccw hQ'_min (i := k) (j := j) (by omega) hj1
          (u := bk) (v := bk1) (w₁ := B.symm ⟨j + 1, hj1⟩) (w₂ := B.symm ⟨j, by omega⟩)
          hint (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
      · exfalso; simp [not_lt.mpr hj_hi1.le, not_lt.mpr hj1_hi1.le] at hj_jump
  intro r hr
  by_cases hlast : r + 1 = m
  · refine ⟨0, m, by omega, le_rfl, fun x => ?_⟩
    have hx := (B x).2
    have hccw := ccwDist_lt (s := 0) (by omega) x.2
    omega
  · have hr1 : r + 1 < m := by omega
    obtain ⟨s, hs, hmem, _⟩ := hsuffix (r + 1) hr1
    have hc0 := ccwDist_compl hs (L := m - (r + 1)) (by omega) (x := 0) (by omega)
    refine ⟨ccwDist_compl_start m s (m - (r + 1)), r + 1, hc0.1, by omega, fun x => ?_⟩
    have hBx := (B x).2
    have hnot : (B x).1 ≤ r ↔ ¬ (r + 1 ≤ (B x).1) := by omega
    rw [hnot, hmem x]
    have hc := (ccwDist_compl hs (L := m - (r + 1)) (by omega) x.2).2
    rwa [show m - (m - (r + 1)) = r + 1 by omega] at hc

/-- Threshold cut index in a monotone list `pos : ℕ → ℕ` of length `K`. -/
def monoCut (pos : ℕ → ℕ) (K c : ℕ) : ℕ :=
  ((Finset.range K).filter (fun t => pos t < c)).card

lemma monoCut_le (pos : ℕ → ℕ) (K c : ℕ) : monoCut pos K c ≤ K := by
  simpa [monoCut] using Finset.card_filter_le (Finset.range K) (fun t => pos t < c)

lemma monoCut_mono (pos : ℕ → ℕ) (K : ℕ) {c₁ c₂ : ℕ} (hc : c₁ ≤ c₂) :
    monoCut pos K c₁ ≤ monoCut pos K c₂ := by
  refine Finset.card_le_card fun t ht => ?_
  simp only [Finset.mem_filter, Finset.mem_range] at ht ⊢
  exact ⟨ht.1, ht.2.trans_le hc⟩

lemma lt_monoCut_iff {pos : ℕ → ℕ} {K : ℕ}
    (hmono : ∀ i j : ℕ, i ≤ j → j < K → pos i ≤ pos j) (c : ℕ) {t : ℕ} (ht : t < K) :
    t < monoCut pos K c ↔ pos t < c := by
  constructor
  · intro hlt
    by_contra hge
    have hsub : (Finset.range K).filter (fun s => pos s < c) ⊆ Finset.range t := by
      intro s hs
      simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
      by_contra hst
      have hle := hmono t s (by omega) hs.1
      omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    dsimp [monoCut] at hlt; omega
  · intro hpos
    have hsub : Finset.range (t + 1) ⊆ (Finset.range K).filter (fun s => pos s < c) := by
      intro s hs
      simp only [Finset.mem_range, Finset.mem_filter] at hs ⊢
      exact ⟨by omega, (hmono s t (by omega) ht).trans_lt hpos⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    dsimp [monoCut]; omega

lemma ccwDist_no_zero {m s L : ℕ} (hs : s < m) (_hL : L ≤ m)
    (h0 : ¬ ccwDist m s 0 < L) :
    L = 0 ∨ (0 < s ∧ s + L ≤ m ∧ ∀ x < m, (ccwDist m s x < L ↔ s ≤ x ∧ x < s + L)) := by
  by_cases hL0 : L = 0
  · exact Or.inl hL0
  · right
    by_cases hs0 : s = 0
    · simp [ccwDist, hs0] at h0; omega
    · have h0s : 0 < s := by omega
      simp only [ccwDist, hs0, h0s, ↓reduceIte] at h0
      refine ⟨h0s, by omega, fun x hx => ?_⟩
      simp only [ccwDist, hs0, ↓reduceIte]; split_ifs <;> omega

lemma ccwDist_zero_not_one {m s L : ℕ} (hm3 : 3 ≤ m) (hs : s < m) (_hL : L ≤ m)
    (h0 : ccwDist m s 0 < L) (h1 : ¬ ccwDist m s 1 < L) :
    ∃ s₀ : ℕ, 2 ≤ s₀ ∧ s₀ ≤ m ∧ ∀ x < m, (ccwDist m s x < L ↔ x = 0 ∨ s₀ ≤ x) := by
  by_cases hs0 : s = 0
  · simp only [ccwDist, hs0, ↓reduceIte] at h0 h1
    refine ⟨m, by omega, le_rfl, fun x hx => ?_⟩
    simp only [ccwDist, hs0, ↓reduceIte]; omega
  · have h0s : 0 < s := by omega
    simp only [ccwDist, hs0, h0s, ↓reduceIte] at h0 h1
    by_cases h1s : 1 < s
    · simp only [h1s, ↓reduceIte] at h1
      refine ⟨s, by omega, by omega, fun x hx => ?_⟩
      simp only [ccwDist, hs0, ↓reduceIte]; split_ifs <;> omega
    · simp only [h1s, ↓reduceIte] at h1; omega

lemma right_semicircle_cross_pos {u u' : Plane}
    (hu_x : 0 < u 0) (hu'_x : 0 < u' 0)
    (hu_u : u 0 ^ 2 + u 1 ^ 2 = 1) (hu'_u : u' 0 ^ 2 + u' 1 ^ 2 = 1)
    (h1_lt : u 1 < u' 1) : u' 0 * u 1 < u 0 * u' 1 := by
  rcases le_or_gt 0 (u 1) with hu1 | hu1
  · have hsq1 : u 1 ^ 2 < u' 1 ^ 2 := by nlinarith
    have hsq0 : u' 0 ^ 2 < u 0 ^ 2 := by linarith
    have hx_lt : u' 0 < u 0 := by nlinarith
    nlinarith
  · rcases le_or_gt 0 (u' 1) with hu'1 | hu'1
    · nlinarith
    · have hsq1 : u' 1 ^ 2 < u 1 ^ 2 := by nlinarith
      have hsq0 : u 0 ^ 2 < u' 0 ^ 2 := by linarith
      have hx_lt : u 0 < u' 0 := by nlinarith
      nlinarith

/-- Helper contradiction when `C` has strictly smaller `u 0 * x` than a convex combination
of `(A, B)` with `A 1 = 0`, `0 < C 1 ≤ B 1`, and `C` maximizes `inner ℝ u`. -/
lemma ccw_support_contra_pos {u A B C : Plane}
    (hux : 0 < u 0) (hAy : A 1 = 0) (hCy : 0 < C 1) (hCB : C 1 ≤ B 1)
    (hccw : 0 < cross2 (B - A) (C - A))
    (hA_le : inner ℝ u A ≤ inner ℝ u C) (hB_le : inner ℝ u B ≤ inner ℝ u C) : False := by
  have hBy : 0 < B 1 := hCy.trans_le hCB
  let lam := C 1 / B 1
  have hlam0 : 0 < lam := div_pos hCy hBy
  have hlam1 : 0 ≤ 1 - lam := by dsimp [lam]; rw [sub_nonneg, div_le_one hBy]; exact hCB
  dsimp [cross2] at hccw
  rw [hAy] at hccw
  have hx_lt : C 0 < (1 - lam) * A 0 + lam * B 0 := by
    dsimp [lam]; rw [← sub_pos]
    have : (1 - C 1 / B 1) * A 0 + (C 1 / B 1) * B 0 - C 0 =
        ((B 0 - A 0) * C 1 - B 1 * (C 0 - A 0)) / B 1 := by
      field_simp [hBy.ne']; ring
    rw [this]; exact div_pos (by linarith) hBy
  have hy_eq : C 1 = lam * B 1 := by dsimp [lam]; field_simp [hBy.ne']
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, hAy] at hA_le hB_le
  nlinarith

lemma ccw_support_contra_neg {u A C B : Plane}
    (hux : u 0 < 0) (hAy : A 1 = 0) (hCy : 0 < C 1) (hCB : C 1 ≤ B 1)
    (hccw : 0 < cross2 (C - A) (B - A))
    (hA_le : inner ℝ u A ≤ inner ℝ u C) (hB_le : inner ℝ u B ≤ inner ℝ u C) : False := by
  have hBy : 0 < B 1 := hCy.trans_le hCB
  let lam := C 1 / B 1
  have hlam0 : 0 < lam := div_pos hCy hBy
  have hlam1 : 0 ≤ 1 - lam := by dsimp [lam]; rw [sub_nonneg, div_le_one hBy]; exact hCB
  dsimp [cross2] at hccw
  rw [hAy] at hccw
  have hx_gt : (1 - lam) * A 0 + lam * B 0 < C 0 := by
    dsimp [lam]; rw [← sub_pos]
    have : C 0 - ((1 - C 1 / B 1) * A 0 + (C 1 / B 1) * B 0) =
        ((C 0 - A 0) * B 1 - C 1 * (B 0 - A 0)) / B 1 := by
      field_simp [hBy.ne']; ring
    rw [this]; exact div_pos (by linarith) hBy
  have hy_eq : C 1 = lam * B 1 := by dsimp [lam]; field_simp [hBy.ne']
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial, hAy] at hA_le hB_le
  nlinarith

lemma split_contact_sum {kR kL : ℕ} (f : Fin (3 + kR + kL) → Plane)
    (P : Fin (3 + kR + kL) → Prop) [DecidablePred P] :
    ∑ l ∈ Finset.univ.filter P, f l =
      (if P ⟨0, by omega⟩ then f ⟨0, by omega⟩ else 0) +
      (if P ⟨1, by omega⟩ then f ⟨1, by omega⟩ else 0) +
      (if P ⟨2, by omega⟩ then f ⟨2, by omega⟩ else 0) +
      ∑ t ∈ Finset.range kR,
        (if ht : t < kR then (if P ⟨3 + t, by omega⟩ then f ⟨3 + t, by omega⟩ else 0) else 0) +
      ∑ t ∈ Finset.range kL,
        (if ht : t < kL then (if P ⟨3 + kR + t, by omega⟩ then f ⟨3 + kR + t, by omega⟩ else 0) else 0) := by
  rw [Finset.sum_filter]
  let g : ℕ → Plane := fun n =>
    if hn : n < 3 + kR + kL then (if P ⟨n, hn⟩ then f ⟨n, hn⟩ else 0) else 0
  have h1 : (∑ l : Fin (3 + kR + kL), if P l then f l else 0) =
      ∑ n ∈ Finset.range (3 + kR + kL), g n := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp [g]; simp [l.2]
  rw [h1, Finset.sum_range_add g (3 + kR) kL, Finset.sum_range_add g 3 kR]
  have h0_lt : 0 < 3 + kR + kL := by omega
  have h1_lt : 1 < 3 + kR + kL := by omega
  have h2_lt : 2 < 3 + kR + kL := by omega
  have hbase : ∑ n ∈ Finset.range 3, g n =
      (if P ⟨0, h0_lt⟩ then f ⟨0, h0_lt⟩ else 0) +
      (if P ⟨1, h1_lt⟩ then f ⟨1, h1_lt⟩ else 0) +
      (if P ⟨2, h2_lt⟩ then f ⟨2, h2_lt⟩ else 0) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    simp only [g, h0_lt, h1_lt, h2_lt, ↓reduceDIte]
  have hR_eq : ∑ t ∈ Finset.range kR, g (3 + t) =
      ∑ t ∈ Finset.range kR,
        (if ht : t < kR then (if P ⟨3 + t, by omega⟩ then f ⟨3 + t, by omega⟩ else 0) else 0) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    have h3t : 3 + t < 3 + kR + kL := by omega
    simp only [g, h3t, ht, ↓reduceDIte]
  have hL_eq : ∑ t ∈ Finset.range kL, g (3 + kR + t) =
      ∑ t ∈ Finset.range kL,
        (if ht : t < kL then (if P ⟨3 + kR + t, by omega⟩ then f ⟨3 + kR + t, by omega⟩ else 0) else 0) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    have h3kt : 3 + kR + t < 3 + kR + kL := by omega
    simp only [g, h3kt, ht, ↓reduceDIte]
  rw [hbase, hR_eq, hL_eq, add_assoc]

lemma sum_range_interval_eq_Ico {K i j : ℕ} (_hij : i ≤ j) (hj : j ≤ K)
    (g : (t : ℕ) → t < K → Plane) (P : ℕ → Prop) [DecidablePred P]
    (hiff : ∀ t < K, (P t ↔ i ≤ t ∧ t < j)) :
    ∑ t ∈ Finset.range K, (if ht : t < K then (if P t then g t ht else 0) else 0) =
      ∑ t ∈ Finset.Ico i j, (if ht : t < K then g t ht else 0) := by
  have hrew : ∑ t ∈ Finset.range K, (if ht : t < K then (if P t then g t ht else 0) else 0) =
      ∑ t ∈ Finset.range K, (if (i ≤ t ∧ t < j) then (if ht : t < K then g t ht else 0) else 0) := by
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.mem_range] at ht
    have hP := hiff t ht
    by_cases h : i ≤ t ∧ t < j
    · have hp : P t := hP.mpr h
      simp [ht, hp, h]
    · have hp : ¬ P t := fun hp => h (hP.mp hp)
      simp [ht, hp, h]
  rw [hrew, ← Finset.sum_filter]
  congr 1
  ext t
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- Monotone support contact selection along the CCW boundary `V k = Q (B k)`. -/
lemma exists_monotone_boundary_contacts
    {m kR kL : ℕ} (hm3 : 3 ≤ m) (Q : Fin m → Plane) (p_minus p_zero p_plus : Fin m)
    (B : Equiv.Perm (Fin m))
    (hB0 : B ⟨0, by omega⟩ = p_minus) (hB1 : B ⟨1, by omega⟩ = p_plus)
    (hB_ccw : ∀ a b c : Fin m, a.1 < b.1 → b.1 < c.1 →
      0 < cross2 (Q (B b) - Q (B a)) (Q (B c) - Q (B a)))
    (hpm_y : (Q p_minus) 1 = 0) (hpp_y : (Q p_plus) 1 = 0)
    (hx_lt : (Q p_minus) 0 < (Q p_plus) 0)
    (hy_pos : ∀ i : Fin m, i ≠ p_minus → i ≠ p_plus → 0 < (Q i) 1)
    (hy_le_pz : ∀ i : Fin m, (Q i) 1 ≤ (Q p_zero) 1)
    (hk0_ge2 : 2 ≤ (B.symm p_zero).1)
    (u : Fin (3 + kR + kL) → Plane)
    (huR_x : ∀ i : ℕ, (hi : i < kR) → 0 < (u ⟨3 + i, by omega⟩) 0)
    (huR_unit : ∀ i : ℕ, (hi : i < kR) →
      (u ⟨3 + i, by omega⟩) 0 ^ 2 + (u ⟨3 + i, by omega⟩) 1 ^ 2 = 1)
    (huR_mono : ∀ i j : ℕ, (hij : i < j) → (hj : j < kR) →
      (u ⟨3 + i, by omega⟩) 1 < (u ⟨3 + j, by omega⟩) 1)
    (huL_x : ∀ i : ℕ, (hi : i < kL) → (u ⟨3 + kR + i, by omega⟩) 0 < 0)
    (huL_unit : ∀ i : ℕ, (hi : i < kL) →
      (u ⟨3 + kR + i, by omega⟩) 0 ^ 2 + (u ⟨3 + kR + i, by omega⟩) 1 ^ 2 = 1)
    (huL_anti : ∀ i j : ℕ, (hij : i < j) → (hj : j < kL) →
      (u ⟨3 + kR + j, by omega⟩) 1 < (u ⟨3 + kR + i, by omega⟩) 1) :
    ∃ (r_fin : Fin kR → Fin m) (l_fin : Fin kL → Fin m),
      (∀ (i : Fin kR) (x : Fin m),
        inner ℝ (u ⟨3 + i.1, by omega⟩) (Q (B x)) ≤ inner ℝ (u ⟨3 + i.1, by omega⟩) (Q (B (r_fin i)))) ∧
      (∀ i : Fin kR, 1 ≤ (r_fin i).1 ∧ (r_fin i).1 ≤ (B.symm p_zero).1) ∧
      (∀ i j : Fin kR, i.1 < j.1 → (r_fin i).1 ≤ (r_fin j).1) ∧
      (∀ (i : Fin kL) (x : Fin m),
        inner ℝ (u ⟨3 + kR + i.1, by omega⟩) (Q (B x)) ≤ inner ℝ (u ⟨3 + kR + i.1, by omega⟩) (Q (B (l_fin i)))) ∧
      (∀ i : Fin kL, (B.symm p_zero).1 ≤ (if (l_fin i).1 = 0 then m else (l_fin i).1)) ∧
      (∀ i j : Fin kL, i.1 < j.1 →
        (if (l_fin i).1 = 0 then m else (l_fin i).1) ≤ (if (l_fin j).1 = 0 then m else (l_fin j).1)) := by
  classical
  have hm : 0 < m := by omega
  let V : Fin m → Plane := fun k => Q (B k)
  let k0 : Fin m := B.symm p_zero
  have hVk0 : V k0 = Q p_zero := by simp [V, k0]
  have hV0_y : (V ⟨0, hm⟩) 1 = 0 := by simp [V, hB0, hpm_y]
  have hV1_y : (V ⟨1, by omega⟩) 1 = 0 := by simp [V, hB1, hpp_y]
  have hVy_pos : ∀ k : Fin m, 2 ≤ k.1 → 0 < (V k) 1 := by
    intro k hk2
    refine hy_pos (B k) ?_ ?_
    · rw [← hB0]; exact B.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
    · rw [← hB1]; exact B.injective.ne (Fin.ne_of_val_ne (by dsimp; omega))
  have hr_ex : ∀ i : Fin kR, ∃ k : Fin m, ∀ x : Fin m,
      inner ℝ (u ⟨3 + i.1, by omega⟩) (V x) ≤ inner ℝ (u ⟨3 + i.1, by omega⟩) (V k) := by
    intro i
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
      (fun x => inner ℝ (u ⟨3 + i.1, by omega⟩) (V x)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact ⟨k, fun x => hk x (Finset.mem_univ x)⟩
  choose r_fin hr_max using hr_ex
  have hr_range : ∀ i : Fin kR, 1 ≤ (r_fin i).1 ∧ (r_fin i).1 ≤ k0.1 := by
    intro i
    have huix : 0 < (u ⟨3 + i.1, by omega⟩) 0 := huR_x i.1 i.2
    constructor
    · by_contra hlt
      have heq0 : r_fin i = ⟨0, hm⟩ := Fin.ext (show (r_fin i).1 = 0 by omega)
      have hcmp := hr_max i ⟨1, by omega⟩
      rw [heq0] at hcmp
      simp only [V, hB0, hB1, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        conj_trivial, hpm_y, hpp_y] at hcmp
      nlinarith
    · by_contra hgt; push Not at hgt
      have h0_lt : (⟨0, hm⟩ : Fin m).1 < k0.1 := by show 0 < k0.1; omega
      exact ccw_support_contra_pos huix hV0_y (hVy_pos (r_fin i) (by omega))
        (by dsimp [V, k0]; rw [B.apply_symm_apply]; exact hy_le_pz (B (r_fin i))) (hB_ccw ⟨0, hm⟩ k0 (r_fin i) h0_lt hgt)
        (hr_max i ⟨0, hm⟩) (hr_max i k0)
  have hr_mono_fin : ∀ i j : Fin kR, i.1 < j.1 → (r_fin i).1 ≤ (r_fin j).1 := by
    intro i j hij
    by_contra hgt; push Not at hgt
    have huix : 0 < (u ⟨3 + i.1, by omega⟩) 0 := huR_x i.1 i.2
    have hujx : 0 < (u ⟨3 + j.1, by omega⟩) 0 := huR_x j.1 j.2
    have hb_ge1 : 1 ≤ (r_fin j).1 := (hr_range j).1
    have hy_a_pos : 0 < (V (r_fin i)) 1 := hVy_pos (r_fin i) (by omega)
    have hy_lt : (V (r_fin j)) 1 < (V (r_fin i)) 1 := by
      by_cases hb1 : (r_fin j).1 = 1
      · have hjeq : r_fin j = ⟨1, by omega⟩ := Fin.ext hb1
        rw [hjeq, hV1_y]; exact hy_a_pos
      · by_contra hge; push Not at hge
        have h1_lt : (⟨1, by omega⟩ : Fin m).1 < (r_fin j).1 := by show 1 < (r_fin j).1; omega
        exact ccw_support_contra_pos huix hV1_y hy_a_pos hge
          (hB_ccw ⟨1, by omega⟩ (r_fin j) (r_fin i) h1_lt hgt)
          (hr_max i ⟨1, by omega⟩) (hr_max i (r_fin j))
    have hi_ge := hr_max i (r_fin j)
    have hj_ge := hr_max j (r_fin i)
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hi_ge hj_ge
    have hslope := right_semicircle_cross_pos huix hujx (huR_unit i.1 i.2) (huR_unit j.1 j.2)
      (huR_mono i.1 j.1 hij j.2)
    nlinarith
  have hl_ex : ∀ i : Fin kL, ∃ k : Fin m, ∀ x : Fin m,
      inner ℝ (u ⟨3 + kR + i.1, by omega⟩) (V x) ≤ inner ℝ (u ⟨3 + kR + i.1, by omega⟩) (V k) := by
    intro i
    obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ
      (fun x => inner ℝ (u ⟨3 + kR + i.1, by omega⟩) (V x)) ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    exact ⟨k, fun x => hk x (Finset.mem_univ x)⟩
  choose l_fin hl_max using hl_ex
  have hl_range : ∀ i : Fin kL, k0.1 ≤ (if (l_fin i).1 = 0 then m else (l_fin i).1) := by
    intro i
    have huix : (u ⟨3 + kR + i.1, by omega⟩) 0 < 0 := huL_x i.1 i.2
    split_ifs with h0
    · omega
    · by_contra hlt; push Not at hlt
      by_cases h1 : (l_fin i).1 = 1
      · have heq1 : l_fin i = ⟨1, by omega⟩ := Fin.ext h1
        have hcmp := hl_max i ⟨0, hm⟩
        rw [heq1] at hcmp
        simp only [V, hB0, hB1, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
          conj_trivial, hpm_y, hpp_y] at hcmp
        nlinarith
      · have h1_lt : (⟨1, by omega⟩ : Fin m).1 < (l_fin i).1 := by show 1 < (l_fin i).1; omega
        exact ccw_support_contra_neg huix hV1_y (hVy_pos (l_fin i) (by omega))
          (by dsimp [V, k0]; rw [B.apply_symm_apply]; exact hy_le_pz (B (l_fin i))) (hB_ccw ⟨1, by omega⟩ (l_fin i) k0 h1_lt hlt)
          (hl_max i ⟨1, by omega⟩) (hl_max i k0)
  have hl_mono_fin : ∀ i j : Fin kL, i.1 < j.1 →
      (if (l_fin i).1 = 0 then m else (l_fin i).1) ≤ (if (l_fin j).1 = 0 then m else (l_fin j).1) := by
    intro i j hij
    by_contra hgt; push Not at hgt
    have huix : (u ⟨3 + kR + i.1, by omega⟩) 0 < 0 := huL_x i.1 i.2
    have hujx : (u ⟨3 + kR + j.1, by omega⟩) 0 < 0 := huL_x j.1 j.2
    have hjb_ge := hl_range j
    have hj_ne0 : (l_fin j).1 ≠ 0 := by
      intro h0; simp only [h0, ↓reduceIte] at hgt
      split_ifs at hgt <;> [omega; exact absurd (l_fin i).2 (not_lt.mpr hgt.le)]
    simp only [hj_ne0, ↓reduceIte] at hjb_ge hgt
    have hy_b_pos : 0 < (V (l_fin j)) 1 := hVy_pos (l_fin j) (by omega)
    have hy_lt : (V (l_fin i)) 1 < (V (l_fin j)) 1 := by
      by_cases hi0 : (l_fin i).1 = 0
      · have hieq : l_fin i = ⟨0, hm⟩ := Fin.ext hi0
        rw [hieq, hV0_y]; exact hy_b_pos
      · simp only [hi0, ↓reduceIte] at hgt
        by_contra hge; push Not at hge
        have h0_lt : (⟨0, hm⟩ : Fin m).1 < (l_fin j).1 := by show 0 < (l_fin j).1; omega
        exact ccw_support_contra_neg hujx hV0_y hy_b_pos hge
          (hB_ccw ⟨0, hm⟩ (l_fin j) (l_fin i) h0_lt hgt)
          (hl_max j ⟨0, hm⟩) (hl_max j (l_fin i))
    have hi_ge := hl_max i (l_fin j)
    have hj_ge := hl_max j (l_fin i)
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial] at hi_ge hj_ge
    let wj : Plane := pt (- (u ⟨3 + kR + j.1, by omega⟩) 0) ((u ⟨3 + kR + j.1, by omega⟩) 1)
    let wi : Plane := pt (- (u ⟨3 + kR + i.1, by omega⟩) 0) ((u ⟨3 + kR + i.1, by omega⟩) 1)
    have hslope := right_semicircle_cross_pos (u := wj) (u' := wi)
      (by simp [wj]; linarith) (by simp [wi]; linarith)
      (by simp only [wj, pt_apply_zero, pt_apply_one]; linarith [huL_unit j.1 j.2])
      (by simp only [wi, pt_apply_zero, pt_apply_one]; linarith [huL_unit i.1 i.2])
      (by simp only [wj, wi, pt_apply_one]; exact huL_anti i.1 j.1 hij j.2)
    simp only [wj, wi, pt_apply_zero, pt_apply_one] at hslope
    nlinarith
  exact ⟨r_fin, l_fin, hr_max, hr_range, hr_mono_fin, hl_max, hl_range, hl_mono_fin⟩

/-- Full normal-form and 4-stage contact reduction for Moser's worm problem. -/
theorem normal_form_contact_reduction
    (K : Set Plane) (hK_closed : IsClosed K) (hK_bdd : ∃ R : ℝ, ∀ x ∈ K, ‖x‖ ≤ R)
    (hK_conv : Convex ℝ K) (hK_seg : ∃ a b, a ∈ K ∧ b ∈ K ∧ ‖b - a‖ = 1)
    {w : Set Plane} (hw : w ∈ Worms)
    (huncov : ¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane), w ⊆ (fun x => e x + v) '' K)
    {kR kL : ℕ} (u : Fin (3 + kR + kL) → Plane)
    (hu0 : u ⟨0, by omega⟩ = pt 0 (-1))
    (hu1 : u ⟨1, by omega⟩ = pt 0 (-1))
    (hu2 : u ⟨2, by omega⟩ = pt 0 1)
    (huR_x : ∀ i : ℕ, (hi : i < kR) → 0 < (u ⟨3 + i, by omega⟩) 0)
    (huR_unit : ∀ i : ℕ, (hi : i < kR) →
      (u ⟨3 + i, by omega⟩) 0 ^ 2 + (u ⟨3 + i, by omega⟩) 1 ^ 2 = 1)
    (huR_mono : ∀ i j : ℕ, (hij : i < j) → (hj : j < kR) →
      (u ⟨3 + i, by omega⟩) 1 < (u ⟨3 + j, by omega⟩) 1)
    (huL_x : ∀ i : ℕ, (hi : i < kL) → (u ⟨3 + kR + i, by omega⟩) 0 < 0)
    (huL_unit : ∀ i : ℕ, (hi : i < kL) →
      (u ⟨3 + kR + i, by omega⟩) 0 ^ 2 + (u ⟨3 + kR + i, by omega⟩) 1 ^ 2 = 1)
    (huL_anti : ∀ i j : ℕ, (hij : i < j) → (hj : j < kL) →
      (u ⟨3 + kR + j, by omega⟩) 1 < (u ⟨3 + kR + i, by omega⟩) 1) :
    ∃ (m : ℕ) (hm : 0 < m) (Q : Fin m → Plane) (τ : Fin (3 + kR + kL) → Fin m) (p q : ℕ),
      pathLen Q ≤ 1 ∧
      (¬ ∃ (e : Plane ≃ₗᵢ[ℝ] Plane) (v : Plane), Set.range Q ⊆ (fun x => e x + v) '' K) ∧
      p ≤ kR ∧ q ≤ kL ∧
      (∀ d : Fin (3 + kR + kL), inner ℝ (u d) (Q (τ d)) = suppFun hm Q (u d)) ∧
      0 ≤ (Q (τ ⟨1, by omega⟩)) 0 - (Q (τ ⟨0, by omega⟩)) 0 ∧
      ∀ (f : Fin (3 + kR + kL) → Plane), ∑ l : Fin (3 + kR + kL), f l = 0 →
        ∀ r : ℕ, r < m →
          let S_r := ∑ l ∈ Finset.univ.filter (fun l : Fin (3 + kR + kL) => (τ l).1 ≤ r), f l
          S_r = 0 ∨
          (∃ i j : ℕ, q ≤ i ∧ i < j ∧ j ≤ kL ∧
            S_r = ∑ t ∈ Finset.Ico i j,
              (if ht : t < kL then f ⟨3 + kR + t, by omega⟩ else 0)) ∨
          (∃ j : ℕ, j ≤ q ∧
            S_r = f ⟨0, by omega⟩ + ∑ t ∈ Finset.Ico j kL,
              (if ht : t < kL then f ⟨3 + kR + t, by omega⟩ else 0)) ∨
          (∃ j : ℕ, p ≤ j ∧ j ≤ kR ∧
            S_r = - (f ⟨1, by omega⟩ + ∑ t ∈ Finset.Ico 0 j,
              (if ht : t < kR then f ⟨3 + t, by omega⟩ else 0))) ∨
          (∃ i j : ℕ, i ≤ j ∧ j ≤ p ∧
            S_r = - ∑ t ∈ Finset.Ico i j,
              (if ht : t < kR then f ⟨3 + t, by omega⟩ else 0)) := by
  classical
  obtain ⟨f_worm, hf_lip, rfl⟩ := hw
  obtain ⟨m, hm3, Q₀, hQ₀_inj, hQ₀_minhull, hQ₀_nocol, hQ₀_len, hQ₀_min, hQ₀_uncov⟩ :=
    minimal_hull_noncollinear_path K hK_closed hK_bdd hK_conv hK_seg f_worm hf_lip huncov
  obtain ⟨Q, p_minus, p_zero, p_plus, _hQ_inj, hQ_minhull, hQ_nocol, hQ_len, hQ_min, hQ_uncov,
    hpm_lt_pz, hpz_lt_pp, hpm_y, hpp_y, hx_lt, hy_nonneg, hy_pos, hy_le_pz⟩ :=
    rotating_calipers_normal_form hm3 Q₀ K hQ₀_inj hQ₀_minhull hQ₀_nocol hQ₀_len hQ₀_min hQ₀_uncov
  have hm : 0 < m := by omega
  have hpm_ne_pp : p_minus ≠ p_plus := Fin.ne_of_val_ne (by omega)
  obtain ⟨B, hB0, hB1, hB_ccw⟩ := exists_ccw_boundary_perm hm3 Q p_minus p_plus hpm_ne_pp
    hQ_minhull hQ_nocol hpm_y hpp_y hx_lt hy_pos
  have hprefixes := shortest_path_cyclic_prefixes hm3 Q B hB_ccw hQ_min
  let k0 : Fin m := B.symm p_zero
  have hk0_ge2 : 2 ≤ k0.1 := by
    have h0 : k0 ≠ ⟨0, by omega⟩ := fun h => by
      have : p_zero = p_minus := by rw [← hB0, ← h]; simp [k0]
      exact Fin.ne_of_val_ne (by omega) this
    have h1 : k0 ≠ ⟨1, by omega⟩ := fun h => by
      have : p_zero = p_plus := by rw [← hB1, ← h]; simp [k0]
      exact Fin.ne_of_val_ne (by omega) this
    have hv0 := Fin.val_ne_of_ne h0
    have hv1 := Fin.val_ne_of_ne h1
    dsimp at hv0 hv1; omega
  obtain ⟨r_fin, l_fin, hr_max, hr_range, hr_mono_fin, hl_max, hl_range, hl_mono_fin⟩ :=
    exists_monotone_boundary_contacts hm3 Q p_minus p_zero p_plus B hB0 hB1 hB_ccw
      hpm_y hpp_y hx_lt hy_pos hy_le_pz hk0_ge2 u
      huR_x huR_unit huR_mono huL_x huL_unit huL_anti
  have hmax_iff_supp : ∀ (v : Plane) (k : Fin m),
      (∀ x : Fin m, inner ℝ v (Q (B x)) ≤ inner ℝ v (Q (B k))) →
      inner ℝ v (Q (B k)) = suppFun hm Q v := by
    intro v k hk
    apply le_antisymm (le_suppFun hm Q v (B k))
    obtain ⟨j, hj⟩ := exists_suppFun_eq hm Q v
    rw [hj]
    simpa using hk (B.symm j)
  let τ : Fin (3 + kR + kL) → Fin m := fun l =>
    if _ : l.1 = 0 then p_minus
    else if _ : l.1 = 1 then p_plus
    else if _ : l.1 = 2 then p_zero
    else if hR : l.1 < 3 + kR then B (r_fin ⟨l.1 - 3, by omega⟩)
    else B (l_fin ⟨l.1 - (3 + kR), by omega⟩)
  have hτ0 : τ ⟨0, by omega⟩ = p_minus := by simp [τ]
  have hτ1 : τ ⟨1, by omega⟩ = p_plus := by simp [τ]
  have hτ2 : τ ⟨2, by omega⟩ = p_zero := by simp [τ]
  have hτR : ∀ (t : ℕ) (ht : t < kR), τ ⟨3 + t, by omega⟩ = B (r_fin ⟨t, ht⟩) := by
    intro t ht; dsimp [τ]; split_ifs
    · omega
    · omega
    · omega
    · exact congrArg B (congrArg r_fin (Fin.ext (by dsimp; omega)))
    · omega
  have hτL : ∀ (t : ℕ) (ht : t < kL), τ ⟨3 + kR + t, by omega⟩ = B (l_fin ⟨t, ht⟩) := by
    intro t ht; dsimp [τ]; split_ifs
    · omega
    · omega
    · omega
    · omega
    · exact congrArg B (congrArg l_fin (Fin.ext (by dsimp; omega)))
  let idxL : Fin m → ℕ := fun k => if k.1 = 0 then m else k.1
  let r_pos : ℕ → ℕ := fun t => if ht : t < kR then (r_fin ⟨t, ht⟩).1 else k0.1
  let l_pos : ℕ → ℕ := fun t => if ht : t < kL then idxL (l_fin ⟨t, ht⟩) else m
  have hr_pos_mono : ∀ i j : ℕ, i ≤ j → j < kR → r_pos i ≤ r_pos j := by
    intro i j hij hj
    have hi : i < kR := by omega
    simp only [r_pos, hi, hj, ↓reduceDIte]
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hr_mono_fin ⟨i, hi⟩ ⟨j, hj⟩ hlt
  have hl_pos_mono : ∀ i j : ℕ, i ≤ j → j < kL → l_pos i ≤ l_pos j := by
    intro i j hij hj
    have hi : i < kL := by omega
    simp only [l_pos, hi, hj, ↓reduceDIte, idxL]
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact hl_mono_fin ⟨i, hi⟩ ⟨j, hj⟩ hlt
  have hmid_char : ∀ r : ℕ, p_minus.1 ≤ r → r < p_plus.1 →
      ∃ s₀ : ℕ, 2 ≤ s₀ ∧ s₀ ≤ m ∧ ∀ x : Fin m, ((B x).1 ≤ r ↔ x.1 = 0 ∨ s₀ ≤ x.1) := by
    intro r hlo hhi
    obtain ⟨sr, Lr, hsr, hLr, hmemr⟩ := hprefixes r (by omega)
    have h0r : ccwDist m sr 0 < Lr := by
      have := (hmemr ⟨0, hm⟩).mp (by rw [hB0]; exact hlo); simpa using this
    have h1r : ¬ ccwDist m sr 1 < Lr := by
      have := (hmemr ⟨1, by omega⟩).not.mp (by rw [hB1]; omega); simpa using this
    obtain ⟨s₀, hs₀2, hs₀m, hchar⟩ := ccwDist_zero_not_one hm3 hsr hLr h0r h1r
    exact ⟨s₀, hs₀2, hs₀m, fun x => (hmemr x).trans (hchar x.1 x.2)⟩
  obtain ⟨s_minus, _hs_minus2, hs_minus_m, hpm_char⟩ := hmid_char p_minus.1 le_rfl (by omega)
  obtain ⟨s_pz, _hs_pz2, _hs_pz_m, hpz_char⟩ := hmid_char p_zero.1 (by omega) (by omega)
  obtain ⟨s_plus, _hs_plus2, _hs_plus_m, hpp_char⟩ := hmid_char (p_plus.1 - 1) (by omega) (by omega)
  have hs_pz_le_k0 : s_pz ≤ k0.1 := by
    have hk0_in : (B k0).1 ≤ p_zero.1 := by
      have : B k0 = p_zero := B.apply_symm_apply p_zero; rw [this]
    rw [hpz_char k0] at hk0_in; omega
  let p := monoCut r_pos kR s_plus
  let q := monoCut l_pos kL s_minus
  have hL_le_pz : ∀ (t : ℕ) (ht : t < kL), (τ ⟨3 + kR + t, by omega⟩).1 ≤ p_zero.1 := by
    intro t ht
    rw [hτL t ht, hpz_char (l_fin ⟨t, ht⟩)]
    have hlr := hl_range ⟨t, ht⟩
    split_ifs at hlr with h0 <;> omega
  have hR_ge_pz : ∀ (t : ℕ) (ht : t < kR), p_zero.1 ≤ (τ ⟨3 + t, by omega⟩).1 := by
    intro t ht
    by_contra hlt; push Not at hlt
    let r' := max (τ ⟨3 + t, by omega⟩).1 p_minus.1
    obtain ⟨sr', _hsr'2, _hsr'm, hchar'⟩ := hmid_char r' (le_max_right _ _) (by omega)
    have hk0_not : ¬ (B k0).1 ≤ r' := by
      have : B k0 = p_zero := B.apply_symm_apply p_zero; rw [this]; omega
    rw [hchar' k0] at hk0_not
    have hr_in : (B (r_fin ⟨t, ht⟩)).1 ≤ r' := by
      rw [← hτR t ht]; exact le_max_left _ _
    rw [hchar' (r_fin ⟨t, ht⟩)] at hr_in
    have hrr := hr_range ⟨t, ht⟩
    omega
  have hL_char_mid : ∀ {s₀ : ℕ}, k0.1 < s₀ → s₀ ≤ m → ∀ (t : ℕ) (ht : t < kL),
      (((l_fin ⟨t, ht⟩).1 = 0 ∨ s₀ ≤ (l_fin ⟨t, ht⟩).1) ↔ monoCut l_pos kL s₀ ≤ t) := by
    intro s₀ hs₀k hs₀m t ht
    rw [← not_iff_not, not_le, lt_monoCut_iff hl_pos_mono s₀ ht]
    simp only [l_pos, ht, ↓reduceDIte, idxL]
    have hlr := (l_fin ⟨t, ht⟩).2
    split_ifs with h0 <;> omega
  have hR_char_mid : ∀ {s₀ : ℕ}, 2 ≤ s₀ → s₀ ≤ k0.1 → ∀ (t : ℕ) (ht : t < kR),
      (¬ ((r_fin ⟨t, ht⟩).1 = 0 ∨ s₀ ≤ (r_fin ⟨t, ht⟩).1) ↔ t < monoCut r_pos kR s₀) := by
    intro s₀ hs₀2 hs₀k t ht
    rw [lt_monoCut_iff hr_pos_mono s₀ ht]
    simp only [r_pos, ht, ↓reduceDIte]
    have hrr := hr_range ⟨t, ht⟩
    omega
  have hsupp : ∀ d : Fin (3 + kR + kL), inner ℝ (u d) (Q (τ d)) = suppFun hm Q (u d) := by
    intro d
    by_cases hd0 : d.1 = 0
    · have hdeq : d = ⟨0, by omega⟩ := Fin.ext hd0
      rw [hdeq, hu0, hτ0, ← hB0]
      refine hmax_iff_supp (pt 0 (-1)) ⟨0, hm⟩ fun x => ?_
      simp [hB0, hpm_y, PiLp.inner_apply, Fin.sum_univ_two, hy_nonneg (B x)]
    · by_cases hd1 : d.1 = 1
      · have hdeq : d = ⟨1, by omega⟩ := Fin.ext hd1
        rw [hdeq, hu1, hτ1, ← hB1]
        refine hmax_iff_supp (pt 0 (-1)) ⟨1, by omega⟩ fun x => ?_
        simp [hB1, hpp_y, PiLp.inner_apply, Fin.sum_univ_two, hy_nonneg (B x)]
      · by_cases hd2 : d.1 = 2
        · have hdeq : d = ⟨2, by omega⟩ := Fin.ext hd2
          rw [hdeq, hu2, hτ2]
          have hBk0 : p_zero = B k0 := (B.apply_symm_apply p_zero).symm
          rw [hBk0]
          refine hmax_iff_supp (pt 0 1) k0 fun x => ?_
          simp [← hBk0, PiLp.inner_apply, Fin.sum_univ_two, hy_le_pz (B x)]
        · by_cases hdR : d.1 < 3 + kR
          · let t := d.1 - 3
            have ht : t < kR := by omega
            have hdeq : d = ⟨3 + t, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            rw [hdeq, hτR t ht]
            exact hmax_iff_supp _ (r_fin ⟨t, ht⟩) (hr_max ⟨t, ht⟩)
          · let t := d.1 - (3 + kR)
            have ht : t < kL := by omega
            have hdeq : d = ⟨3 + kR + t, by omega⟩ := Fin.ext (by dsimp [t]; omega)
            rw [hdeq, hτL t ht]
            exact hmax_iff_supp _ (l_fin ⟨t, ht⟩) (hl_max ⟨t, ht⟩)
  refine ⟨m, hm, Q, τ, p, q, hQ_len, hQ_uncov, monoCut_le _ _ _, monoCut_le _ _ _, hsupp, ?_, ?_⟩
  · rw [hτ1, hτ0]; linarith
  · intro f hf_zero r hr
    dsimp only
    by_cases hst1 : r < p_minus.1
    · rw [split_contact_sum f (fun l => (τ l).1 ≤ r)]
      have hn0 : ¬ (τ ⟨0, by omega⟩).1 ≤ r := by rw [hτ0]; omega
      have hn1 : ¬ (τ ⟨1, by omega⟩).1 ≤ r := by rw [hτ1]; omega
      have hn2 : ¬ (τ ⟨2, by omega⟩).1 ≤ r := by rw [hτ2]; omega
      have hR0 : ∑ t ∈ Finset.range kR,
          (if ht : t < kR then (if (τ ⟨3 + t, by omega⟩).1 ≤ r then f ⟨3 + t, by omega⟩ else 0) else 0) = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hr_ge := hR_ge_pz t ht
        have hnot : ¬ (τ ⟨3 + t, by omega⟩).1 ≤ r := by omega
        simp [ht, hnot]
      simp only [hn0, hn1, hn2, ↓reduceIte, add_zero, zero_add, hR0]
      obtain ⟨sr, Lr, hsr, hLr, hmemr⟩ := hprefixes r hr
      have h0_not : ¬ ccwDist m sr 0 < Lr := by
        have := (hmemr ⟨0, hm⟩).not.mp (by rw [hB0]; omega); simpa using this
      rcases ccwDist_no_zero hsr hLr h0_not with rfl | ⟨_hsr_pos, hsrL_m, hchar1⟩
      · left
        refine Finset.sum_eq_zero fun t ht => ?_
        rw [Finset.mem_range] at ht
        have hn : ¬ (τ ⟨3 + kR + t, by omega⟩).1 ≤ r := by
          rw [hτL t ht, hmemr]; omega
        simp [ht, hn]
      · by_cases hex : ∃ (t : ℕ) (ht : t < kL), (τ ⟨3 + kR + t, by omega⟩).1 ≤ r
        · obtain ⟨t₀, ht₀, ht₀_in⟩ := hex
          have hk0_not : ¬ (B k0).1 ≤ r := by
            have : B k0 = p_zero := B.apply_symm_apply p_zero; rw [this]; omega
          rw [hmemr k0, hchar1 k0.1 k0.2] at hk0_not
          have ht0_rng := hl_range ⟨t₀, ht₀⟩
          have ht0_mem : sr ≤ (l_fin ⟨t₀, ht₀⟩).1 ∧ (l_fin ⟨t₀, ht₀⟩).1 < sr + Lr := by
            rw [hτL t₀ ht₀, hmemr, hchar1 _ (l_fin ⟨t₀, ht₀⟩).2] at ht₀_in; exact ht₀_in
          have ht0_ne0 : (l_fin ⟨t₀, ht₀⟩).1 ≠ 0 := by omega
          simp only [ht0_ne0, ↓reduceIte] at ht0_rng
          have hsminus_le_sr : s_minus ≤ sr := by
            have hsr_in_r : (B ⟨sr, hsr⟩).1 ≤ r := by
              rw [hmemr, hchar1 sr hsr]; omega
            have hsr_in_pm : (B ⟨sr, hsr⟩).1 ≤ p_minus.1 := by omega
            rw [hpm_char ⟨sr, hsr⟩] at hsr_in_pm
            dsimp at hsr_in_pm; omega
          let i_cut := monoCut l_pos kL sr
          let j_cut := monoCut l_pos kL (sr + Lr)
          have hq_le_i : q ≤ i_cut := monoCut_mono l_pos kL hsminus_le_sr
          have hi_le_j : i_cut ≤ j_cut := monoCut_mono l_pos kL (by omega)
          have hj_le_kL : j_cut ≤ kL := monoCut_le _ _ _
          have hiff_L : ∀ (t : ℕ) (ht : t < kL), ((τ ⟨3 + kR + t, by omega⟩).1 ≤ r ↔ i_cut ≤ t ∧ t < j_cut) := by
            intro t ht
            rw [hτL t ht, hmemr, hchar1 _ (l_fin ⟨t, ht⟩).2]
            have h1 : i_cut ≤ t ↔ sr ≤ l_pos t := by
              rw [← not_lt, lt_monoCut_iff hl_pos_mono sr ht, not_lt]
            have h2 : t < j_cut ↔ l_pos t < sr + Lr := lt_monoCut_iff hl_pos_mono (sr + Lr) ht
            rw [h1, h2]
            simp only [l_pos, ht, ↓reduceDIte, idxL]
            have hlt_m := (l_fin ⟨t, ht⟩).2
            split_ifs with h0 <;> omega
          have ht0_ij : i_cut ≤ t₀ ∧ t₀ < j_cut := (hiff_L t₀ ht₀).mp ht₀_in
          right; left
          refine ⟨i_cut, j_cut, hq_le_i, by omega, hj_le_kL, ?_⟩
          have hsum := sum_range_interval_eq_Ico hi_le_j hj_le_kL
            (fun t ht => f ⟨3 + kR + t, by omega⟩)
            (fun t => if ht : t < kL then (τ ⟨3 + kR + t, by omega⟩).1 ≤ r else False)
            (fun t ht => by split_ifs; exact hiff_L t ht)
          rw [← hsum]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht; simp [ht]
        · left
          push Not at hex
          refine Finset.sum_eq_zero fun t ht => ?_
          rw [Finset.mem_range] at ht
          simp [ht, hex t ht]
    · by_cases hst2 : r < p_zero.1
      · rw [split_contact_sum f (fun l => (τ l).1 ≤ r)]
        have hy0 : (τ ⟨0, by omega⟩).1 ≤ r := by rw [hτ0]; omega
        have hn1 : ¬ (τ ⟨1, by omega⟩).1 ≤ r := by rw [hτ1]; omega
        have hn2 : ¬ (τ ⟨2, by omega⟩).1 ≤ r := by rw [hτ2]; omega
        have hR0 : ∑ t ∈ Finset.range kR,
            (if ht : t < kR then (if (τ ⟨3 + t, by omega⟩).1 ≤ r then f ⟨3 + t, by omega⟩ else 0) else 0) = 0 := by
          refine Finset.sum_eq_zero fun t ht => ?_
          rw [Finset.mem_range] at ht
          have hr_ge := hR_ge_pz t ht
          have hnot : ¬ (τ ⟨3 + t, by omega⟩).1 ≤ r := by omega
          simp [ht, hnot]
        simp only [hy0, hn1, hn2, ↓reduceIte, add_zero, hR0]
        obtain ⟨sr, _hsr2, hsrm, hcharr⟩ := hmid_char r (by omega) (by omega)
        have hk0_lt_sr : k0.1 < sr := by
          have hk0_not : ¬ (B k0).1 ≤ r := by
            have : B k0 = p_zero := B.apply_symm_apply p_zero; rw [this]; omega
          rw [hcharr k0] at hk0_not; omega
        have hsr_le_sminus : sr ≤ s_minus := by
          by_cases hsm_lt : s_minus < m
          · have h_in_pm : (B ⟨s_minus, hsm_lt⟩).1 ≤ p_minus.1 := by
              rw [hpm_char ⟨s_minus, hsm_lt⟩]; dsimp; omega
            have h_in_r : (B ⟨s_minus, hsm_lt⟩).1 ≤ r := by omega
            rw [hcharr ⟨s_minus, hsm_lt⟩] at h_in_r; dsimp at h_in_r; omega
          · omega
        let j_cut := monoCut l_pos kL sr
        have hj_le_q : j_cut ≤ q := monoCut_mono l_pos kL hsr_le_sminus
        have hj_le_kL : j_cut ≤ kL := monoCut_le _ _ _
        right; right; left
        refine ⟨j_cut, hj_le_q, ?_⟩
        congr 1
        have hiff_L : ∀ (t : ℕ) (ht : t < kL), ((τ ⟨3 + kR + t, by omega⟩).1 ≤ r ↔ j_cut ≤ t ∧ t < kL) := by
          intro t ht
          rw [hτL t ht, hcharr (l_fin ⟨t, ht⟩), hL_char_mid hk0_lt_sr hsrm t ht]
          exact ⟨fun h => ⟨h, ht⟩, fun h => h.1⟩
        have hsum := sum_range_interval_eq_Ico hj_le_kL le_rfl
          (fun t ht => f ⟨3 + kR + t, by omega⟩)
          (fun t => if ht : t < kL then (τ ⟨3 + kR + t, by omega⟩).1 ≤ r else False)
          (fun t ht => by split_ifs; exact hiff_L t ht)
        rw [← hsum]
        refine Finset.sum_congr rfl fun t ht => ?_
        rw [Finset.mem_range] at ht; simp [ht]
      · have hcompl_sum : ∑ l ∈ Finset.univ.filter (fun l : Fin (3 + kR + kL) => (τ l).1 ≤ r), f l =
            - ∑ l ∈ Finset.univ.filter (fun l : Fin (3 + kR + kL) => ¬ (τ l).1 ≤ r), f l := by
          have htot := Finset.sum_filter_add_sum_filter_not
            (Finset.univ : Finset (Fin (3 + kR + kL))) (fun l => (τ l).1 ≤ r) f
          rw [hf_zero] at htot
          exact eq_neg_of_add_eq_zero_left htot
        rw [hcompl_sum]
        by_cases hst3 : r < p_plus.1
        · rw [split_contact_sum f (fun l => ¬ (τ l).1 ≤ r)]
          have hy0 : (τ ⟨0, by omega⟩).1 ≤ r := by rw [hτ0]; omega
          have hn1 : ¬ (τ ⟨1, by omega⟩).1 ≤ r := by rw [hτ1]; omega
          have hy2 : (τ ⟨2, by omega⟩).1 ≤ r := by rw [hτ2]; omega
          have hL0 : ∑ t ∈ Finset.range kL,
              (if ht : t < kL then (if ¬ (τ ⟨3 + kR + t, by omega⟩).1 ≤ r then f ⟨3 + kR + t, by omega⟩ else 0) else 0) = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            rw [Finset.mem_range] at ht
            have hl_le := hL_le_pz t ht
            have hle_r : (τ ⟨3 + kR + t, by omega⟩).1 ≤ r := by omega
            simp [ht, hle_r]
          simp only [hy0, not_true_eq_false, ↓reduceIte, zero_add, hn1, not_false_eq_true,
            hy2, add_zero, hL0]
          obtain ⟨sr, hsr2, _hsrm, hcharr⟩ := hmid_char r (by omega) hst3
          have hsr_le_k0 : sr ≤ k0.1 := by
            have hk0_in : (B k0).1 ≤ r := by
              have : B k0 = p_zero := B.apply_symm_apply p_zero; rw [this]; omega
            rw [hcharr k0] at hk0_in; omega
          have hsplus_le_sr : s_plus ≤ sr := by
            have hsr_lt : sr < m := by omega
            have h_in_r : (B ⟨sr, hsr_lt⟩).1 ≤ r := by
              rw [hcharr ⟨sr, hsr_lt⟩]; dsimp; omega
            have h_in_pp : (B ⟨sr, hsr_lt⟩).1 ≤ p_plus.1 - 1 := by omega
            rw [hpp_char ⟨sr, hsr_lt⟩] at h_in_pp; dsimp at h_in_pp; omega
          let j_cut := monoCut r_pos kR sr
          have hp_le_j : p ≤ j_cut := monoCut_mono r_pos kR hsplus_le_sr
          have hj_le_kR : j_cut ≤ kR := monoCut_le _ _ _
          right; right; right; left
          refine ⟨j_cut, hp_le_j, hj_le_kR, ?_⟩
          congr 2
          have hiff_R : ∀ (t : ℕ) (ht : t < kR), (¬ (τ ⟨3 + t, by omega⟩).1 ≤ r ↔ 0 ≤ t ∧ t < j_cut) := by
            intro t ht
            rw [hτR t ht, hcharr (r_fin ⟨t, ht⟩), hR_char_mid hsr2 hsr_le_k0 t ht]
            exact ⟨fun h => ⟨Nat.zero_le t, h⟩, fun h => h.2⟩
          have hsum := sum_range_interval_eq_Ico (Nat.zero_le j_cut) hj_le_kR
            (fun t ht => f ⟨3 + t, by omega⟩)
            (fun t => if ht : t < kR then ¬ (τ ⟨3 + t, by omega⟩).1 ≤ r else False)
            (fun t ht => by simp only [ht, ↓reduceDIte]; exact hiff_R t ht)
          rw [← hsum]
          refine Finset.sum_congr rfl fun t ht => ?_
          rw [Finset.mem_range] at ht; simp [ht]
        · rw [split_contact_sum f (fun l => ¬ (τ l).1 ≤ r)]
          have hy0 : (τ ⟨0, by omega⟩).1 ≤ r := by rw [hτ0]; omega
          have hy1 : (τ ⟨1, by omega⟩).1 ≤ r := by rw [hτ1]; omega
          have hy2 : (τ ⟨2, by omega⟩).1 ≤ r := by rw [hτ2]; omega
          have hL0 : ∑ t ∈ Finset.range kL,
              (if ht : t < kL then (if ¬ (τ ⟨3 + kR + t, by omega⟩).1 ≤ r then f ⟨3 + kR + t, by omega⟩ else 0) else 0) = 0 := by
            refine Finset.sum_eq_zero fun t ht => ?_
            rw [Finset.mem_range] at ht
            have hl_le := hL_le_pz t ht
            have hle_r : (τ ⟨3 + kR + t, by omega⟩).1 ≤ r := by omega
            simp [ht, hle_r]
          simp only [hy0, hy1, hy2, not_true_eq_false, ↓reduceIte, add_zero, zero_add, hL0]
          obtain ⟨sr, Lr, hsr, hLr, hmemr⟩ := hprefixes r hr
          let sc := ccwDist_compl_start m sr Lr
          let Lc := m - Lr
          have hsc : sc < m := (ccwDist_compl hsr hLr (x := 0) hm).1
          have hLc : Lc ≤ m := by dsimp [Lc]; omega
          have hmemc : ∀ x : Fin m, ¬ (B x).1 ≤ r ↔ ccwDist m sc x.1 < Lc := fun x =>
            (not_congr (hmemr x)).trans (ccwDist_compl hsr hLr x.2).2
          have h0_notc : ¬ ccwDist m sc 0 < Lc := by
            rw [← hmemc ⟨0, hm⟩, hB0]; omega
          rcases ccwDist_no_zero hsc hLc h0_notc with hLc0 | ⟨_hsc_pos, _hscL_m, hchar4⟩
          · left
            rw [neg_eq_zero]
            refine Finset.sum_eq_zero fun t ht => ?_
            rw [Finset.mem_range] at ht
            have hn : (τ ⟨3 + t, by omega⟩).1 ≤ r := by
              by_contra hnot; rw [hτR t ht, hmemc] at hnot; omega
            simp [ht, hn]
          · by_cases hex : ∃ (t : ℕ) (ht : t < kR), ¬ (τ ⟨3 + t, by omega⟩).1 ≤ r
            · obtain ⟨t₀, ht₀, ht₀_in⟩ := hex
              let i_cut := monoCut r_pos kR sc
              let j_cut := monoCut r_pos kR (sc + Lc)
              have hi_le_j : i_cut ≤ j_cut := monoCut_mono r_pos kR (by omega)
              have hj_le_kR : j_cut ≤ kR := monoCut_le _ _ _
              have hk0_notc : ¬ (B k0).1 ≤ r → False := by
                have : B k0 = p_zero := B.apply_symm_apply p_zero; rw [this]; omega
              have hk0_out : ¬ (sc ≤ k0.1 ∧ k0.1 < sc + Lc) := by
                rw [← hchar4 k0.1 k0.2, ← hmemc k0]; exact hk0_notc
              have ht0_sc : sc ≤ (r_fin ⟨t₀, ht₀⟩).1 ∧ (r_fin ⟨t₀, ht₀⟩).1 < sc + Lc := by
                rw [hτR t₀ ht₀, hmemc, hchar4 _ (r_fin ⟨t₀, ht₀⟩).2] at ht₀_in; exact ht₀_in
              have ht0_rng := hr_range ⟨t₀, ht₀⟩
              have hscL_le_k0 : sc + Lc ≤ k0.1 := by omega
              have hscL_le_splus : sc + Lc ≤ s_plus := by
                let x_last : Fin m := ⟨sc + Lc - 1, by omega⟩
                have hx_val : x_last.1 = sc + Lc - 1 := rfl
                have hlast_in : ¬ (B x_last).1 ≤ r := by
                  rw [hmemc x_last, hx_val, hchar4 _ (by omega)]; omega
                have hnot_pp : ¬ (B x_last).1 ≤ p_plus.1 - 1 := by omega
                rw [hpp_char x_last, hx_val] at hnot_pp; omega
              have hj_le_p : j_cut ≤ p := monoCut_mono r_pos kR hscL_le_splus
              have hiff_R : ∀ (t : ℕ) (ht : t < kR), (¬ (τ ⟨3 + t, by omega⟩).1 ≤ r ↔ i_cut ≤ t ∧ t < j_cut) := by
                intro t ht
                rw [hτR t ht, hmemc, hchar4 _ (r_fin ⟨t, ht⟩).2]
                have h1 : i_cut ≤ t ↔ sc ≤ r_pos t := by
                  rw [← not_lt, lt_monoCut_iff hr_pos_mono sc ht, not_lt]
                have h2 : t < j_cut ↔ r_pos t < sc + Lc := lt_monoCut_iff hr_pos_mono (sc + Lc) ht
                rw [h1, h2]
                simp only [r_pos, ht, ↓reduceDIte]
              right; right; right; right
              refine ⟨i_cut, j_cut, hi_le_j, hj_le_p, ?_⟩
              congr 1
              have hsum := sum_range_interval_eq_Ico hi_le_j hj_le_kR
                (fun t ht => f ⟨3 + t, by omega⟩)
                (fun t => if ht : t < kR then ¬ (τ ⟨3 + t, by omega⟩).1 ≤ r else False)
                (fun t ht => by simp only [ht, ↓reduceDIte]; exact hiff_R t ht)
              rw [← hsum]
              refine Finset.sum_congr rfl fun t ht => ?_
              rw [Finset.mem_range] at ht; simp [ht]
            · left
              push Not at hex
              rw [neg_eq_zero]
              refine Finset.sum_eq_zero fun t ht => ?_
              rw [Finset.mem_range] at ht
              simp [ht, hex t ht]

end TruthMines.Results.MoserWormProblem
