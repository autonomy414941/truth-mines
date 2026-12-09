module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-!
# Boltjanski Illumination and Covering by Smaller Positive Homothets

For any compact convex body `K ⊆ ℝ^d` with nonempty interior:
1. Illumination of `frontier K` is invariant under invertible affine equivalences.
2. Every ray from an interior point `o ∈ interior K` along a nonzero vector exits `K` at
   `frontier K`.
3. Illumination of `frontier K` by `n` nonzero directions implies covering of `K` by `n`
   strictly smaller positive homothets `(fun x => lam • x + v i) '' K` with a single uniform
   contraction ratio `0 < lam < 1`.
4. Two boundary points `x, y ∈ K` cannot share a common illuminating direction whenever
   `x - y` is separated from `interior K - interior K` by a width-`1` linear functional.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.HadwigerCoveringFourDim

open Set Metric

/-- Direction `u` illuminates `x` relative to `K` if moving positively along `u` enters `interior K`. -/
def Illuminates {d : ℕ} (K : Set (Fin d → ℝ)) (u x : Fin d → ℝ) : Prop :=
  ∃ t : ℝ, 0 < t ∧ x + t • u ∈ interior K

/-- A family of `n` nonzero directions illuminates `frontier K`. -/
def IlluminatedBy {d n : ℕ} (K : Set (Fin d → ℝ)) (u : Fin n → (Fin d → ℝ)) : Prop :=
  (∀ i, u i ≠ 0) ∧ ∀ x ∈ frontier K, ∃ i, Illuminates K (u i) x

/-- `K` is covered by `n` strictly smaller positive homothets sharing a common ratio `0 < lam < 1`. -/
def CoveredBySmallerHomothets {d : ℕ} (K : Set (Fin d → ℝ)) (n : ℕ) : Prop :=
  ∃ lam : ℝ, 0 < lam ∧ lam < 1 ∧ ∃ v : Fin n → (Fin d → ℝ),
    K ⊆ ⋃ i, (fun x => lam • x + v i) '' K

/-- Open-convex combination lemma: if `x ∈ K`, `y ∈ interior K`, and `0 < θ ≤ 1`, then
`(1 - θ) • x + θ • y ∈ interior K`. -/
theorem combo_mem_interior_of_mem_left {d : ℕ} {K : Set (Fin d → ℝ)} (hconv : Convex ℝ K)
    {x y : Fin d → ℝ} (hx : x ∈ K) (hy : y ∈ interior K) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 - θ) • x + θ • y ∈ interior K := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy)
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
  refine ⟨θ * ε, mul_pos hθ0 hε, fun z hz => ?_⟩
  rw [mem_ball_iff_norm] at hz
  let y' : Fin d → ℝ := y + (1 / θ) • (z - ((1 - θ) • x + θ • y))
  have hy'_mem : y' ∈ interior K := by
    apply hball
    rw [mem_ball_iff_norm]
    have hdiff : y' - y = (1 / θ) • (z - ((1 - θ) • x + θ • y)) := add_sub_cancel_left _ _
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hθ0)]
    rw [one_div_mul_eq_div, div_lt_iff₀ hθ0]
    linarith
  have hcomb := hconv hx (interior_subset hy'_mem) (sub_nonneg.mpr hθ1) (le_of_lt hθ0)
    (sub_add_cancel 1 θ)
  have heq : (1 - θ) • x + θ • y' = z := by
    ext k
    simp only [y', Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    have hθnz : θ ≠ 0 := ne_of_gt hθ0
    field_simp [hθnz]
    ring
  rwa [heq] at hcomb

/-- Monotonicity of illumination step size along a ray from `x ∈ K`: if `x + t • u ∈ interior K`
with `0 < s ≤ t`, then `x + s • u ∈ interior K`. -/
theorem illuminates_step_le {d : ℕ} {K : Set (Fin d → ℝ)} (hconv : Convex ℝ K)
    {x u : Fin d → ℝ} (hx : x ∈ K) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (ht : x + t • u ∈ interior K) : x + s • u ∈ interior K := by
  have htpos : 0 < t := hs.trans_le hst
  have hmem := combo_mem_interior_of_mem_left hconv hx ht (div_pos hs htpos)
    ((div_le_one htpos).mpr hst)
  have heq : (1 - s / t) • x + (s / t) • (x + t • u) = x + s • u := by
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have htnz : t ≠ 0 := ne_of_gt htpos
    field_simp [htnz]
    ring
  rwa [heq] at hmem

/-- Affine invariance of `IlluminatedBy` under any invertible affine equivalence on `ℝ^d`. -/
theorem illuminatedBy_of_affineEquiv {d n : ℕ} {K : Set (Fin d → ℝ)}
    (T : (Fin d → ℝ) ≃ᵃ[ℝ] (Fin d → ℝ))
    {u : Fin n → (Fin d → ℝ)} (hu : IlluminatedBy (T '' K) u) :
    IlluminatedBy K (fun i => T.linear.symm (u i)) := by
  let H : (Fin d → ℝ) ≃ₜ (Fin d → ℝ) := T.toContinuousAffineEquiv.toHomeomorph
  have hTH : (T : (Fin d → ℝ) → (Fin d → ℝ)) = H := rfl
  have hint : T '' interior K = interior (T '' K) := by
    simpa [hTH] using H.image_interior K
  have hfront : ∀ x ∈ frontier K, T x ∈ frontier (T '' K) := by
    intro x hx
    have hfr : H '' frontier K = frontier (H '' K) := H.image_frontier K
    have hmem : H x ∈ H '' frontier K := mem_image_of_mem H hx
    rw [hfr] at hmem
    simpa [hTH] using hmem
  refine ⟨fun i hi => hu.1 i (by simpa using congrArg T.linear hi), fun x hx => ?_⟩
  obtain ⟨i, t, ht, hmem⟩ := hu.2 (T x) (hfront x hx)
  refine ⟨i, t, ht, ?_⟩
  have heq : T (x + t • T.linear.symm (u i)) = T x + t • u i := by
    have h1 : T ((t • T.linear.symm (u i)) +ᵥ x) =
        T.linear (t • T.linear.symm (u i)) +ᵥ T x := T.map_vadd x _
    simpa [vadd_eq_add, add_comm, map_smul] using h1
  rw [← heq, ← hint] at hmem
  exact T.injective.mem_set_image.mp hmem

/-- Every ray from `o ∈ interior K` in a nonzero direction `w ≠ 0` exits a compact set `K` at
some positive multiple `t ≥ t0` lying in `frontier K` whenever `o + t0 • w ∈ K` and `0 ≤ t0`. -/
theorem ray_exit_frontier {d : ℕ} {K : Set (Fin d → ℝ)} (hcomp : IsCompact K)
    {o w : Fin d → ℝ} (ho : o ∈ interior K) (hw : w ≠ 0)
    {t0 : ℝ} (ht0 : 0 ≤ t0) (hmem0 : o + t0 • w ∈ K) :
    ∃ t : ℝ, 0 < t ∧ t0 ≤ t ∧ o + t • w ∈ frontier K := by
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ o + t • w ∈ K}
  have hS_ne : S.Nonempty := ⟨t0, ht0, hmem0⟩
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_closedBall o
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hS_bdd : BddAbove S := by
    refine ⟨max R 0 / ‖w‖, fun t ht => ?_⟩
    have hdist : ‖(o + t • w) - o‖ ≤ R := mem_closedBall_iff_norm.mp (hR ht.2)
    simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1] at hdist
    exact (le_div_iff₀ hw_pos).mpr (hdist.trans (le_max_left R 0))
  have hS_closed : IsClosed S := by
    refine isClosed_Ici.inter ?_
    exact hcomp.isClosed.preimage (continuous_const.add (continuous_id.smul continuous_const))
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have ht0_le : t0 ≤ tStar := le_csSup hS_bdd ⟨ht0, hmem0⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ho)
  have htStar_pos : 0 < tStar := by
    let ε : ℝ := δ / (2 * ‖w‖)
    have hε_pos : 0 < ε := div_pos hδ_pos (mul_pos two_pos hw_pos)
    have hε_mem : ε ∈ S := by
      refine ⟨le_of_lt hε_pos, interior_subset (hball ?_)⟩
      rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos hε_pos]
      have : ε * ‖w‖ = δ / 2 := by
        dsimp [ε]
        field_simp [ne_of_gt hw_pos]
      linarith
    exact lt_of_lt_of_le hε_pos (le_csSup hS_bdd hε_mem)
  have hnot_int : o + tStar • w ∉ interior K := by
    intro hint_star
    obtain ⟨η, hη_pos, hball_star⟩ :=
      Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hint_star)
    let δ' : ℝ := η / (2 * ‖w‖)
    have hδ'_pos : 0 < δ' := div_pos hη_pos (mul_pos two_pos hw_pos)
    have hmore : tStar + δ' ∈ S := by
      refine ⟨by linarith [htStar_mem.1], interior_subset (hball_star ?_)⟩
      rw [mem_ball_iff_norm]
      have heq : (o + (tStar + δ') • w) - (o + tStar • w) = δ' • w := by
        rw [add_smul]
        abel
      rw [heq, norm_smul, Real.norm_eq_abs, abs_of_pos hδ'_pos]
      have : δ' * ‖w‖ = η / 2 := by
        dsimp [δ']
        field_simp [ne_of_gt hw_pos]
      linarith
    have hle : tStar + δ' ≤ tStar := le_csSup hS_bdd hmore
    linarith
  exact ⟨tStar, htStar_pos, ht0_le, subset_closure htStar_mem.2, hnot_int⟩

/-- Boltjanski's covering-by-illumination theorem: if `n` nonzero directions illuminate
`frontier K` of a compact convex body `K ⊆ ℝ^d` (`d ≥ 1`) with nonempty interior, then `K`
is covered by `n` positive smaller homothets of `K` with a single uniform ratio `0 < lam < 1`. -/
theorem coveredBySmallerHomothets_of_illuminatedBy {d n : ℕ} (hd : 0 < d)
    {K : Set (Fin d → ℝ)} (hcomp : IsCompact K) (hconv : Convex ℝ K)
    (hint : (interior K).Nonempty)
    {u : Fin n → (Fin d → ℝ)} (hu : IlluminatedBy K u) :
    CoveredBySmallerHomothets K n := by
  obtain ⟨o, ho⟩ := hint
  let e0 : Fin d → ℝ := Pi.single ⟨0, hd⟩ 1
  have he0_ne : e0 ≠ 0 := by
    intro h
    have := congrFun h ⟨0, hd⟩
    simp [e0] at this
  have ho_zero : o + (0 : ℝ) • e0 ∈ K := by simpa using interior_subset ho
  obtain ⟨_, _, _, hb_exit⟩ := ray_exit_frontier hcomp ho he0_ne le_rfl ho_zero
  obtain ⟨i0, _⟩ := hu.2 _ hb_exit
  have hcomp_fr : IsCompact (frontier K) :=
    hcomp.of_isClosed_subset isClosed_frontier hcomp.isClosed.frontier_subset
  let U : ℕ → Set (Fin d → ℝ) := fun m =>
    ⋃ i : Fin n, {x : Fin d → ℝ | x + (1 / ((m : ℝ) + 1)) • u i ∈ interior K}
  have hU_open : ∀ m, IsOpen (U m) := fun m =>
    isOpen_iUnion fun i => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hU_cov : frontier K ⊆ ⋃ m : ℕ, U m := by
    intro x hx
    obtain ⟨i, t, ht, hmem⟩ := hu.2 x hx
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / t)
    have hm1 : 0 < (m : ℝ) + 1 := by positivity
    have hstep : 1 / ((m : ℝ) + 1) ≤ t := by
      rw [div_le_iff₀ hm1]
      have h1 : 1 < (m : ℝ) * t := (div_lt_iff₀ ht).mp hm
      linarith
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨i, ?_⟩⟩
    exact illuminates_step_le hconv (hcomp.isClosed.frontier_subset hx)
      (div_pos one_pos hm1) hstep hmem
  obtain ⟨F_m, hF_cov⟩ := hcomp_fr.elim_finite_subcover U hU_open hU_cov
  let M : ℕ := F_m.sup id
  have hs0_pos : 0 < 1 / ((M : ℝ) + 1) := by positivity
  have hfr_unif : ∀ x ∈ frontier K, ∀ s : ℝ, 0 < s → s ≤ 1 / ((M : ℝ) + 1) →
      ∃ i : Fin n, x + s • u i ∈ interior K := by
    intro x hx s hs_pos hs_le
    obtain ⟨m, hmF, hxUm⟩ := mem_iUnion₂.mp (hF_cov hx)
    obtain ⟨i, hmem_m⟩ := mem_iUnion.mp hxUm
    have hm_le : m ≤ M := Finset.le_sup (f := id) hmF
    have hstep_le : s ≤ 1 / ((m : ℝ) + 1) := by
      refine hs_le.trans ?_
      exact one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm_le 1)
    exact ⟨i, illuminates_step_le hconv (hcomp.isClosed.frontier_subset hx) hs_pos hstep_le hmem_m⟩
  obtain ⟨δ, hδ_pos, hball_o⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds ho)
  let B_norm : ℝ := 1 + Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ (fun i => ‖u i‖)
  have hB_pos : 0 < B_norm := by
    have : 0 ≤ Finset.univ.sup' ⟨i0, Finset.mem_univ i0⟩ (fun i => ‖u i‖) :=
      le_trans (norm_nonneg (u i0)) (Finset.le_sup' (fun i => ‖u i‖) (Finset.mem_univ i0))
    dsimp [B_norm]; linarith
  let s1 : ℝ := min (1 / ((M : ℝ) + 1)) (δ / (2 * B_norm))
  have hs1_pos : 0 < s1 := lt_min hs0_pos (div_pos hδ_pos (mul_pos two_pos hB_pos))
  have ho_shift : ∀ i : Fin n, o + s1 • u i ∈ interior K := by
    intro i
    apply hball_o
    rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs1_pos]
    have hle1 : s1 ≤ δ / (2 * B_norm) := min_le_right _ _
    have hle2 : ‖u i‖ < B_norm := by
      have := Finset.le_sup' (fun j => ‖u j‖) (Finset.mem_univ i)
      dsimp [B_norm]; linarith
    have hmul : s1 * ‖u i‖ ≤ (δ / (2 * B_norm)) * B_norm :=
      mul_le_mul hle1 (le_of_lt hle2) (norm_nonneg _)
        (le_of_lt (div_pos hδ_pos (mul_pos two_pos hB_pos)))
    have hsimp : (δ / (2 * B_norm)) * B_norm = δ / 2 := by
      field_simp [ne_of_gt hB_pos]
    linarith
  have hK_unif : ∀ x ∈ K, ∃ i : Fin n, x + s1 • u i ∈ interior K := by
    intro x hx
    by_cases hxo : x = o
    · subst hxo
      exact ⟨i0, ho_shift i0⟩
    · have hsub : x - o ≠ 0 := sub_ne_zero.mpr hxo
      have hmem1 : o + (1 : ℝ) • (x - o) ∈ K := by simpa using hx
      obtain ⟨tStar, htStar_pos, ht1_le, hb_fr⟩ :=
        ray_exit_frontier hcomp ho hsub zero_le_one hmem1
      obtain ⟨i, hb_shift⟩ := hfr_unif _ hb_fr s1 hs1_pos (min_le_left _ _)
      refine ⟨i, ?_⟩
      let α : ℝ := 1 / tStar
      have hα_pos : 0 < α := div_pos one_pos htStar_pos
      have hα_le : α ≤ 1 := (div_le_one htStar_pos).mpr ht1_le
      have hcomb := hconv.interior (ho_shift i) hb_shift (sub_nonneg.mpr hα_le)
        (le_of_lt hα_pos) (sub_add_cancel 1 α)
      have heq : (1 - α) • (o + s1 • u i) + α • ((o + tStar • (x - o)) + s1 • u i) =
          x + s1 • u i := by
        ext k
        simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
        have htnz : tStar ≠ 0 := ne_of_gt htStar_pos
        dsimp [α]
        field_simp [htnz]
        ring
      rwa [heq] at hcomb
  let lamOf : ℕ → ℝ := fun m => ((m : ℝ) + 1) / ((m : ℝ) + 2)
  let W : ℕ → Set (Fin d → ℝ) := fun m =>
    ⋃ i : Fin n, {x : Fin d → ℝ | (1 / lamOf m) • (x + s1 • u i - (1 - lamOf m) • o) ∈ interior K}
  have hW_open : ∀ m, IsOpen (W m) := by
    intro m
    refine isOpen_iUnion fun i => ?_
    have hcont : Continuous (fun x : Fin d → ℝ =>
        (1 / lamOf m) • (x + s1 • u i - (1 - lamOf m) • o)) :=
      ((continuous_id.add continuous_const).sub continuous_const).const_smul (1 / lamOf m)
    exact isOpen_interior.preimage hcont
  have hW_cov : K ⊆ ⋃ m : ℕ, W m := by
    intro x hx
    obtain ⟨i, hxi⟩ := hK_unif x hx
    obtain ⟨ε, hε_pos, hball_x⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hxi)
    let D : ℝ := ‖x + s1 • u i - o‖
    obtain ⟨m, hm⟩ := exists_nat_gt (D / ε)
    refine mem_iUnion.mpr ⟨m, mem_iUnion.mpr ⟨i, hball_x ?_⟩⟩
    have hm1_pos : 0 < (m : ℝ) + 1 := by positivity
    rw [mem_ball_iff_norm]
    have hdiff : (1 / lamOf m) • (x + s1 • u i - (1 - lamOf m) • o) - (x + s1 • u i) =
        (1 / ((m : ℝ) + 1)) • (x + s1 • u i - o) := by
      ext k
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [lamOf]
      have h1 : (m : ℝ) + 1 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 2 ≠ 0 := by positivity
      field_simp [h1, h2]
      ring
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos one_pos hm1_pos)]
    have hlt1 : D < (m : ℝ) * ε := (div_lt_iff₀ hε_pos).mp hm
    rw [one_div_mul_eq_div, div_lt_iff₀ hm1_pos]
    linarith
  obtain ⟨F_w, hFw_cov⟩ := hcomp.elim_finite_subcover W hW_open hW_cov
  let Mw : ℕ := F_w.sup id
  let lamStar : ℝ := lamOf Mw
  have hlam_pos : 0 < lamStar := by dsimp [lamStar, lamOf]; positivity
  have hlam_lt : lamStar < 1 := by
    dsimp [lamStar, lamOf]
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨lamStar, hlam_pos, hlam_lt, fun i => (1 - lamStar) • o - s1 • u i, fun x hx => ?_⟩
  obtain ⟨m, hmF, hxWm⟩ := mem_iUnion₂.mp (hFw_cov hx)
  obtain ⟨i, hmem_m⟩ := mem_iUnion.mp hxWm
  have hm_le : m ≤ Mw := Finset.le_sup (f := id) hmF
  let lam_m : ℝ := lamOf m
  have hlam_m_pos : 0 < lam_m := by dsimp [lam_m, lamOf]; positivity
  have hlam_m_le : lam_m ≤ lamStar := by
    dsimp [lam_m, lamStar, lamOf]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hcast : (m : ℝ) ≤ (Mw : ℝ) := by exact_mod_cast hm_le
    nlinarith
  let θ : ℝ := lam_m / lamStar
  have hθ_nonneg : 0 ≤ θ := le_of_lt (div_pos hlam_m_pos hlam_pos)
  have hθ_le : θ ≤ 1 := (div_le_one hlam_pos).mpr hlam_m_le
  have hz_star : (1 / lamStar) • (x + s1 • u i - (1 - lamStar) • o) ∈ interior K := by
    have hcomb := hconv.interior ho hmem_m (sub_nonneg.mpr hθ_le) hθ_nonneg (sub_add_cancel 1 θ)
    have heq : (1 - θ) • o + θ • ((1 / lam_m) • (x + s1 • u i - (1 - lam_m) • o)) =
        (1 / lamStar) • (x + s1 • u i - (1 - lamStar) • o) := by
      ext k
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      dsimp [θ]
      have h1 : lam_m ≠ 0 := ne_of_gt hlam_m_pos
      have h2 : lamStar ≠ 0 := ne_of_gt hlam_pos
      field_simp [h1, h2]
      ring
    rwa [heq] at hcomb
  refine mem_iUnion.mpr ⟨i, (1 / lamStar) • (x + s1 • u i - (1 - lamStar) • o),
    interior_subset hz_star, ?_⟩
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  have h2 : lamStar ≠ 0 := ne_of_gt hlam_pos
  field_simp [h2]
  ring

/-- Width-`1` obstruction to shared illumination: if a linear functional `f` satisfies
`∑ k, f k * (p k - q k) < 1` for all `p, q ∈ interior K` while `∑ k, f k * (x k - y k) = 1`
for two points `x, y ∈ K`, then no direction `u` simultaneously illuminates `x` and `y`. -/
theorem no_common_illuminating_direction_of_width_one {d : ℕ} {K : Set (Fin d → ℝ)}
    (hconv : Convex ℝ K) {x y : Fin d → ℝ} (hx : x ∈ K) (hy : y ∈ K)
    (f : Fin d → ℝ)
    (hsep : ∀ p ∈ interior K, ∀ q ∈ interior K, (∑ k, f k * (p k - q k)) < 1)
    (hext : (∑ k, f k * (x k - y k)) = 1) :
    ¬ ∃ u : Fin d → ℝ, Illuminates K u x ∧ Illuminates K u y := by
  rintro ⟨u, ⟨tx, htx_pos, htx_mem⟩, ⟨ty, hty_pos, hty_mem⟩⟩
  let t : ℝ := min tx ty
  have ht_pos : 0 < t := lt_min htx_pos hty_pos
  have hpx : x + t • u ∈ interior K :=
    illuminates_step_le hconv hx ht_pos (min_le_left tx ty) htx_mem
  have hpy : y + t • u ∈ interior K :=
    illuminates_step_le hconv hy ht_pos (min_le_right tx ty) hty_mem
  have hlt := hsep _ hpx _ hpy
  have hdiff : (∑ k, f k * ((x + t • u) k - (y + t • u) k)) = ∑ k, f k * (x k - y k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  rw [hdiff, hext] at hlt
  exact lt_irrefl 1 hlt

end TruthMines.HadwigerCoveringFourDim
