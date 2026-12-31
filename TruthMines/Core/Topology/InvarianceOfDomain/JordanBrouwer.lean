/- SPDX-License-Identifier: MIT -/
module

public import Mathlib.Analysis.Complex.Circle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.Homeomorph.Defs
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.MetricSpace.ProperSpace
import TruthMines.Core.Topology.BrouwerDegree.BrouwerDegree
import TruthMines.Core.Topology.InvarianceOfDomain.ProductFormula

/-!
# Non-Separation Invariance and the Jordan–Brouwer Separation Theorem

This module proves **Brouwer's Non-Separation Invariance Theorem**, the **Jordan–Brouwer
Separation Theorem** for topological `(n - 1)`-spheres embedded in `ℝⁿ` (`n ≥ 2`), and the
**Jordan Curve Theorem** in `ℝ²` and `ℂ` (Brouwer 1911; Fonseca–Gangbo, Theorem 3.29;
Deimling, Chapter 1, Section 5.3; Outerelo–Ruiz, Chapter IV, Section 7), building directly
on Leray's product formula (`ProductFormula.lean`).

## Main results

- `existsUnique_unbounded_connectedComponentIn_compl_of_isCompact`: for `n ≥ 2` and any compact
  `K ⊆ ℝⁿ`, `Kᶜ` has a unique unbounded connected component.
- `isConnected_compl_of_homeomorph_isConnected_compl`: if compact `K₁, K₂ ⊆ ℝⁿ` (`n ≥ 2`) are
  homeomorphic and `K₁ᶜ` is connected, then `K₂ᶜ` is connected.
- `isConnected_compl_of_homeomorph_closedBall` and
  `isConnected_compl_of_homeomorph_puncturedSphere`: embedded closed balls and punctured spheres
  do not separate `ℝⁿ` (`n ≥ 2`).
- `jordanBrouwer_separation`: for `n ≥ 2` and continuous injective `h : S^{n-1} → ℝⁿ`, `(range h)ᶜ`
  decomposes into exactly two connected components `V_int` (bounded) and `V_ext` (unbounded), both
  open, nonempty, and connected, with common boundary `frontier V_int = range h = frontier V_ext`.
- `jordan_curve_theorem` and `jordan_curve_theorem_complex`: the classical Jordan Curve Theorem
  in `EuclideanSpace ℝ (Fin 2)` and `ℂ`.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Core.Topology.InvarianceOfDomain

open Set Metric Bornology
open TruthMines.Core.Topology.BrouwerDegree

/-! ### Path-connectivity of sphere exteriors and unique unbounded component -/

private lemma one_lt_rank_euclidean {n : ℕ} (hn : 2 ≤ n) :
    1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n)) := by
  rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]
  exact_mod_cast (by omega : 1 < n)

private lemma exists_unit_vector {n : ℕ} (hn : 0 < n) :
    ∃ u : EuclideanSpace ℝ (Fin n), ‖u‖ = 1 :=
  ⟨EuclideanSpace.basisFun (Fin n) ℝ ⟨0, hn⟩,
    (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.1 ⟨0, hn⟩⟩

/-- For `n ≥ 2` and `R > 0`, the complement of an open ball `{x ∈ ℝⁿ | R ≤ ‖x‖}` is
path-connected. -/
theorem isPathConnected_compl_ball {n : ℕ} (hn : 2 ≤ n) {R : ℝ} (hR : 0 < R) :
    IsPathConnected (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R)ᶜ := by
  obtain ⟨u, hu_norm⟩ := exists_unit_vector (by omega : 0 < n)
  let S_ext : Set (EuclideanSpace ℝ (Fin n)) := (Metric.ball 0 R)ᶜ
  let x₀ : EuclideanSpace ℝ (Fin n) := R • u
  have hx₀_norm : ‖x₀‖ = R := by
    simp [x₀, norm_smul, Real.norm_of_nonneg hR.le, hu_norm]
  have hx₀_sphere : x₀ ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
    simp [hx₀_norm]
  have hx₀_mem : x₀ ∈ S_ext := by
    simp [S_ext, Metric.mem_ball, hx₀_norm]
  have hsph_pc : IsPathConnected (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R) :=
    isPathConnected_sphere (one_lt_rank_euclidean hn) 0 hR.le
  have hsph_sub : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R ⊆ S_ext := by
    intro z hz
    simp only [Metric.mem_sphere, dist_zero_right] at hz
    simp [S_ext, Metric.mem_ball, hz]
  refine ⟨x₀, hx₀_mem, fun y hy => ?_⟩
  have hy_ge : R ≤ ‖y‖ := by
    simpa [S_ext, Metric.mem_ball, dist_zero_right] using hy
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hR hy_ge
  let y' : EuclideanSpace ℝ (Fin n) := (R / ‖y‖) • y
  have hy'_norm : ‖y'‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR.le hy_pos.le), div_mul_cancel₀ _ hy_pos.ne']
  have hy'_sphere : y' ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) R := by
    simp [hy'_norm]
  -- Radial segment from y' to y stays in S_ext
  have hseg_joined : JoinedIn S_ext y' y := by
    refine ⟨{
      toFun := fun t => ((1 - (t : ℝ)) * (R / ‖y‖) + (t : ℝ)) • y
      continuous_toFun := by fun_prop
      source' := by simp [y']
      target' := by simp }, fun t => ?_⟩
    simp only [S_ext, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt]
    change R ≤ ‖((1 - (t : ℝ)) * (R / ‖y‖) + (t : ℝ)) • y‖
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hcoeff_nn : 0 ≤ (1 - (t : ℝ)) * (R / ‖y‖) + (t : ℝ) :=
      add_nonneg (mul_nonneg (by linarith) (div_nonneg hR.le hy_pos.le)) ht0
    rw [norm_smul, Real.norm_of_nonneg hcoeff_nn]
    have hcalc : ((1 - (t : ℝ)) * (R / ‖y‖) + (t : ℝ)) * ‖y‖ = (1 - (t : ℝ)) * R + (t : ℝ) * ‖y‖ := by
      field_simp [hy_pos.ne']
    rw [hcalc]
    nlinarith
  have hsph_joined : JoinedIn S_ext x₀ y' :=
    (hsph_pc.joinedIn x₀ hx₀_sphere y' hy'_sphere).mono hsph_sub
  exact hsph_joined.trans hseg_joined

/-- For `n ≥ 2` and `R > 0`, the complement of any closed ball `(Metric.closedBall c R)ᶜ` in `ℝⁿ`
is path-connected. -/
theorem isPathConnected_compl_closedBall {n : ℕ} (hn : 2 ≤ n)
    (c : EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 < R) :
    IsPathConnected (Metric.closedBall c R)ᶜ := by
  obtain ⟨u, hu_norm⟩ := exists_unit_vector (by omega : 0 < n)
  let x₀ : EuclideanSpace ℝ (Fin n) := c + (R + 1) • u
  have hx₀_dist : dist x₀ c = R + 1 := by
    rw [dist_eq_norm]
    have hsub : x₀ - c = (R + 1) • u := by simp [x₀]
    rw [hsub, norm_smul, Real.norm_of_nonneg (by linarith), hu_norm, mul_one]
  have hx₀_mem : x₀ ∈ (Metric.closedBall c R)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_closedBall, hx₀_dist, not_le]
    linarith
  refine ⟨x₀, hx₀_mem, fun y hy => ?_⟩
  have hy_gt : R < dist y c := by simpa [Metric.mem_closedBall] using hy
  have hx₀_gt : R < dist x₀ c := by rw [hx₀_dist]; linarith
  let r : ℝ := min (dist x₀ c) (dist y c)
  have hr_gt : R < r := lt_min hx₀_gt hy_gt
  have hr_pos : 0 < r := lt_trans hR hr_gt
  have hpc := isPathConnected_compl_ball hn hr_pos
  have hx₀' : x₀ - c ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, ← dist_eq_norm]
    exact min_le_left _ _
  have hy' : y - c ∈ (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)ᶜ := by
    simp only [mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, ← dist_eq_norm]
    exact min_le_right _ _
  obtain ⟨γ, hγ⟩ := hpc.joinedIn (x₀ - c) hx₀' (y - c) hy'
  refine ⟨{
    toFun := fun t => γ t + c
    continuous_toFun := γ.continuous.add continuous_const
    source' := by simp
    target' := by simp }, fun t => ?_⟩
  have ht : r ≤ ‖γ t‖ := by
    simpa [Metric.mem_ball, dist_zero_right] using hγ t
  simp only [mem_compl_iff, Metric.mem_closedBall, dist_eq_norm, not_le]
  change R < ‖γ t + c - c‖
  rw [add_sub_cancel_right]
  linarith

/-- For `n ≥ 2` and any compact `K ⊆ ℝⁿ`, `Kᶜ` has a **unique unbounded connected component**. -/
theorem existsUnique_unbounded_connectedComponentIn_compl_of_isCompact {n : ℕ} (hn : 2 ≤ n)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K) :
    ∃! U : Set (EuclideanSpace ℝ (Fin n)),
      (∃ y ∈ Kᶜ, U = connectedComponentIn Kᶜ y) ∧ ¬ IsBounded U := by
  obtain ⟨u, hu_norm⟩ := exists_unit_vector (by omega : 0 < n)
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
  let R : ℝ := max R₀ 0 + 1
  have hR_pos : 0 < R := by dsimp [R]; linarith [le_max_right R₀ 0]
  have hK_sub_ball : K ⊆ Metric.ball 0 R :=
    hR₀.trans (Metric.closedBall_subset_ball (by dsimp [R]; linarith [le_max_left R₀ 0]))
  let E_R : Set (EuclideanSpace ℝ (Fin n)) := (Metric.ball 0 R)ᶜ
  have hER_sub : E_R ⊆ Kᶜ := compl_subset_compl.mpr hK_sub_ball
  have hER_conn : IsConnected E_R := (isPathConnected_compl_ball hn hR_pos).isConnected
  obtain ⟨y₀, hy₀_ER⟩ := hER_conn.nonempty
  have hy₀_Kc : y₀ ∈ Kᶜ := hER_sub hy₀_ER
  let U₀ : Set (EuclideanSpace ℝ (Fin n)) := connectedComponentIn Kᶜ y₀
  have hER_sub_U₀ : E_R ⊆ U₀ :=
    hER_conn.isPreconnected.subset_connectedComponentIn hy₀_ER hER_sub
  have hU₀_unbdd : ¬ IsBounded U₀ := by
    intro hbdd
    obtain ⟨M, hM⟩ := (hbdd.subset hER_sub_U₀).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let p : EuclideanSpace ℝ (Fin n) := (max M R + 1) • u
    have hp_norm : ‖p‖ = max M R + 1 := by
      have hpos : 0 ≤ max M R + 1 := by linarith [le_max_right M R]
      simp [p, norm_smul, Real.norm_of_nonneg hpos, hu_norm]
    have hp_ER : p ∈ E_R := by
      simp only [E_R, mem_compl_iff, Metric.mem_ball, dist_zero_right, not_lt, hp_norm]
      linarith [le_max_right M R]
    have hp_le : ‖p‖ ≤ M := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hM hp_ER
    linarith [le_max_left M R]
  refine ⟨U₀, ⟨⟨y₀, hy₀_Kc, rfl⟩, hU₀_unbdd⟩, ?_⟩
  rintro U ⟨⟨y, hyKc, rfl⟩, hU_unbdd⟩
  by_contra hne
  have hdisj : Disjoint (connectedComponentIn Kᶜ y) U₀ :=
    disjoint_connectedComponentIn_of_ne hne
  have hsub_ball : connectedComponentIn Kᶜ y ⊆ Metric.ball 0 R := by
    intro w hw
    by_contra hw_not
    have hw_U₀ : w ∈ U₀ := hER_sub_U₀ hw_not
    exact Set.disjoint_left.mp hdisj hw hw_U₀
  exact hU_unbdd (isBounded_ball.subset hsub_ball)

/-! ### Non-Separation Invariance -/

/-- **Brouwer's Non-Separation Invariance Theorem**: for `n ≥ 2` and compact `K₁, K₂ ⊆ ℝⁿ` with
`K₁ ≃ₜ K₂`, if `K₁ᶜ` is connected then `K₂ᶜ` is connected. -/
theorem isConnected_compl_of_homeomorph_isConnected_compl {n : ℕ} (hn : 2 ≤ n)
    {K₁ K₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hK₁ : IsCompact K₁) (hK₂ : IsCompact K₂)
    (e : K₁ ≃ₜ K₂) (hconn₁ : IsConnected K₁ᶜ) :
    IsConnected K₂ᶜ := by
  classical
  -- Obtain the unique unbounded connected component U_∞ of K₂ᶜ
  obtain ⟨U_inf, ⟨⟨y_inf, hy_inf_Kc, hU_inf_eq⟩, hU_inf_unbdd⟩, hU_inf_uniq⟩ :=
    existsUnique_unbounded_connectedComponentIn_compl_of_isCompact hn hK₂
  -- If every y ∈ K₂ᶜ lies in U_inf, then K₂ᶜ = U_inf is connected
  by_cases hall : ∀ y ∈ K₂ᶜ, y ∈ U_inf
  · have hEq : K₂ᶜ = U_inf := subset_antisymm hall (hU_inf_eq ▸ connectedComponentIn_subset K₂ᶜ y_inf)
    rw [hEq, hU_inf_eq]
    exact ⟨⟨y_inf, mem_connectedComponentIn hy_inf_Kc⟩, isPreconnected_connectedComponentIn⟩
  -- Otherwise there exists a bounded connected component V of K₂ᶜ
  push Not at hall
  obtain ⟨y₀, hy₀_Kc, hy₀_not_inf⟩ := hall
  let V : Set (EuclideanSpace ℝ (Fin n)) := connectedComponentIn K₂ᶜ y₀
  have hV_open : IsOpen V := hK₂.isClosed.isOpen_compl.connectedComponentIn
  have hy₀_V : y₀ ∈ V := mem_connectedComponentIn hy₀_Kc
  have hV_ne_inf : V ≠ U_inf := fun heq => hy₀_not_inf (heq ▸ hy₀_V)
  have hV_bdd : IsBounded V := by
    by_contra hunbdd
    exact hV_ne_inf (hU_inf_uniq V ⟨⟨y₀, hy₀_Kc, rfl⟩, hunbdd⟩)
  have hfrV_sub : frontier V ⊆ K₂ := frontier_connectedComponentIn_compl_subset hK₂.isClosed y₀
  -- Extend e : K₁ → K₂ and e.symm : K₂ → K₁ to globally continuous F, G : ℝⁿ → ℝⁿ via Tietze
  let f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => if hx : x ∈ K₁ then (e ⟨x, hx⟩).1 else 0
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => if hy : y ∈ K₂ then (e.symm ⟨y, hy⟩).1 else 0
  have hf₀_cont : ContinuousOn f₀ K₁ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun x => by
      change (e x).1 = f₀ x.1; simp [f₀, x.2]
  have hg₀_cont : ContinuousOn g₀ K₂ := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun y => by
      change (e.symm y).1 = g₀ y.1; simp [g₀, y.2]
  obtain ⟨F, hF_cont, hF_eq⟩ := exists_continuous_eqOn_of_isClosed hK₁.isClosed hf₀_cont
  obtain ⟨G, hG_cont, hG_eq⟩ := exists_continuous_eqOn_of_isClosed hK₂.isClosed hg₀_cont
  have hF_maps : ∀ x ∈ K₁, F x ∈ K₂ := by
    intro x hx
    rw [hF_eq hx]
    simp only [f₀, dite_eq_left_of_eq_true (eq_true hx)]
    exact (e ⟨x, hx⟩).2
  have hG_maps : ∀ y ∈ K₂, G y ∈ K₁ := by
    intro y hy
    rw [hG_eq hy]
    simp only [g₀, dite_eq_left_of_eq_true (eq_true hy)]
    exact (e.symm ⟨y, hy⟩).2
  have hFG_id : ∀ y ∈ K₂, F (G y) = y := by
    intro y hy
    have hGy : G y = (e.symm ⟨y, hy⟩).1 := by
      rw [hG_eq hy]; simp only [g₀, dite_eq_left_of_eq_true (eq_true hy)]
    have hGy_K₁ : G y ∈ K₁ := hG_maps y hy
    rw [hF_eq hGy_K₁]
    simp only [f₀, dite_eq_left_of_eq_true (eq_true hGy_K₁)]
    have hsub : (⟨G y, hGy_K₁⟩ : K₁) = e.symm ⟨y, hy⟩ := Subtype.ext hGy
    rw [hsub, e.apply_symm_apply]
  -- On frontier V ⊆ K₂, (F ∘ G) y = y, so deg(F ∘ G, V, y₀) = deg(id, V, y₀) = 1
  have hy₀_not_fr : y₀ ∉ (F ∘ G) '' frontier V := by
    rintro ⟨y, hyfr, hFGy⟩
    simp only [Function.comp] at hFGy
    rw [hFG_id y (hfrV_sub hyfr)] at hFGy
    exact hy₀_Kc (hFGy ▸ hfrV_sub hyfr)
  have hdeg_one : brouwerDegree (F ∘ G) V y₀ = 1 := by
    have heq := brouwerDegree_eq_of_eqOn_frontier hV_open hV_bdd
      (hF_cont.comp hG_cont).continuousOn continuous_id.continuousOn hy₀_not_fr
      (fun y hy => hFG_id y (hfrV_sub hy))
    rw [heq, brouwerDegree_id_of_mem hV_open hV_bdd hy₀_V]
  -- On the other hand, K₁ᶜ is connected, unbounded, and contained in (G '' frontier V)ᶜ,
  -- and every x with F x = y₀ lies in K₁ᶜ (since F(K₁) ⊆ K₂ and y₀ ∉ K₂)
  have hK₁c_unbdd : ¬ IsBounded K₁ᶜ := by
    obtain ⟨U₁, ⟨⟨y₁, hy₁, hU₁eq⟩, hU₁_unbdd⟩, _⟩ :=
      existsUnique_unbounded_connectedComponentIn_compl_of_isCompact hn hK₁
    exact fun hbdd => hU₁_unbdd (hbdd.subset (hU₁eq ▸ connectedComponentIn_subset K₁ᶜ y₁))
  have hK₁c_sub : K₁ᶜ ⊆ (G '' frontier V)ᶜ := by
    rintro x hxK₁ ⟨y, hyfr, rfl⟩
    exact hxK₁ (hG_maps y (hfrV_sub hyfr))
  have hdeg_zero : brouwerDegree (F ∘ G) V y₀ = 0 := by
    refine brouwerDegree_comp_eq_zero_of_no_bounded_component hV_open hV_bdd
      hG_cont.continuousOn hF_cont hy₀_not_fr fun x _ hFx => ?_
    have hx_K₁c : x ∈ K₁ᶜ := fun hxK₁ => hy₀_Kc (hFx ▸ hF_maps x hxK₁)
    have hsub_comp : K₁ᶜ ⊆ connectedComponentIn (G '' frontier V)ᶜ x :=
      hconn₁.isPreconnected.subset_connectedComponentIn hx_K₁c hK₁c_sub
    exact fun hbdd => hK₁c_unbdd (hbdd.subset hsub_comp)
  omega

/-- Any compact subset `K ⊆ ℝⁿ` (`n ≥ 2`) homeomorphic to a closed ball has connected
complement. -/
theorem isConnected_compl_of_homeomorph_closedBall {n : ℕ} (hn : 2 ≤ n)
    {c : EuclideanSpace ℝ (Fin n)} {r : ℝ} (hr : 0 < r)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (e : Metric.closedBall c r ≃ₜ K) :
    IsConnected Kᶜ :=
  isConnected_compl_of_homeomorph_isConnected_compl hn (isCompact_closedBall c r) hK e
    (isPathConnected_compl_closedBall hn c hr).isConnected

/-- Any compact subset `K ⊆ ℝⁿ` (`n ≥ 2`) homeomorphic to a punctured sphere
`Metric.sphere 0 1 \ Metric.ball p δ` (with `p ∈ sphere 0 1`, `δ > 0`) has connected
complement. -/
theorem isConnected_compl_of_homeomorph_puncturedSphere {n : ℕ} (hn : 2 ≤ n)
    {p : EuclideanSpace ℝ (Fin n)} (hp : p ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1)
    {δ : ℝ} (hδ : 0 < δ)
    {K : Set (EuclideanSpace ℝ (Fin n))} (hK : IsCompact K)
    (e : (Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 \ Metric.ball p δ : Set _) ≃ₜ K) :
    IsConnected Kᶜ := by
  let A : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1 \ Metric.ball p δ
  have hA_compact : IsCompact A :=
    (isCompact_sphere 0 1).of_isClosed_subset
      (isClosed_sphere.sdiff isOpen_ball) sdiff_subset
  have hAc_pc : IsPathConnected Aᶜ := by
    have h0_mem : (0 : EuclideanSpace ℝ (Fin n)) ∈ Aᶜ := by
      intro h0A
      have h0s : (0 : EuclideanSpace ℝ (Fin n)) ∈ Metric.sphere 0 1 := h0A.1
      simp at h0s
    refine ⟨0, h0_mem, fun x hx => ?_⟩
    have hp_norm : ‖p‖ = 1 := by simpa [Metric.mem_sphere] using hp
    -- Segment from 0 to 2 • p stays in Aᶜ (hits sphere 0 1 only at p ∈ ball p δ)
    have h0_to_2p : JoinedIn Aᶜ 0 ((2 : ℝ) • p) := by
      refine ⟨{
        toFun := fun t => ((2 : ℝ) * (t : ℝ)) • p
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }, fun t => ?_⟩
      intro htA
      have hnorm : ‖((2 : ℝ) * (t : ℝ)) • p‖ = 1 := by
        simpa [Metric.mem_sphere] using htA.1
      rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by norm_num) t.2.1), hp_norm, mul_one] at hnorm
      have hpt : ((2 : ℝ) * (t : ℝ)) • p = p := by rw [hnorm, one_smul]
      have ht_ball : ((2 : ℝ) * (t : ℝ)) • p ∈ Metric.ball p δ := by
        rw [hpt]; exact mem_ball_self hδ
      exact htA.2 ht_ball
    by_cases hnorm : ‖x‖ ≤ 1
    · -- Straight radial segment from 0 to x stays in Aᶜ
      refine ⟨{
        toFun := fun t => (t : ℝ) • x
        continuous_toFun := by fun_prop
        source' := by simp
        target' := by simp }, fun t => ?_⟩
      intro htA
      by_cases ht1 : (t : ℝ) = 1
      · have htx : (t : ℝ) • x = x := by rw [ht1, one_smul]
        exact hx (htx ▸ htA)
      · have ht_lt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 ht1
        have htx_norm : ‖(t : ℝ) • x‖ = 1 := by simpa [Metric.mem_sphere] using htA.1
        rw [norm_smul, Real.norm_of_nonneg t.2.1] at htx_norm
        nlinarith [norm_nonneg x, t.2.1]
    · -- ‖x‖ > 1: connect 2 • p to x inside (closedBall 0 1)ᶜ ⊆ Aᶜ
      push Not at hnorm
      have h2p_out : (2 : ℝ) • p ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
        simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), hp_norm, mul_one, not_le]
        norm_num
      have hx_out : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hnorm
      have hout_sub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ⊆ Aᶜ := by
        intro z hz hzA
        have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hzA.1
        have hzgt : 1 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
        linarith
      have h2p_to_x : JoinedIn Aᶜ ((2 : ℝ) • p) x :=
        ((isPathConnected_compl_closedBall hn 0 zero_lt_one).joinedIn _ h2p_out x hx_out).mono hout_sub
      exact h0_to_2p.trans h2p_to_x
  exact isConnected_compl_of_homeomorph_isConnected_compl hn hA_compact hK e hAc_pc.isConnected

/-! ### Jordan–Brouwer Separation Theorem -/

/-- **Jordan–Brouwer Separation Theorem**: for `n ≥ 2` and any continuous injective
`h : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)`, the complement
of `K := Set.range h` decomposes into **exactly two** connected components `V_int` (bounded) and
`V_ext` (unbounded), both open, nonempty, and connected, with common boundary
`frontier V_int = K` and `frontier V_ext = K`. -/
theorem jordanBrouwer_separation {n : ℕ} (hn : 2 ≤ n)
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)}
    (hh_cont : Continuous h) (hh_inj : Function.Injective h) :
    ∃ V_int V_ext : Set (EuclideanSpace ℝ (Fin n)),
      IsOpen V_int ∧ IsOpen V_ext ∧
      V_int.Nonempty ∧ V_ext.Nonempty ∧
      IsConnected V_int ∧ IsConnected V_ext ∧
      IsBounded V_int ∧ ¬ IsBounded V_ext ∧
      Disjoint V_int V_ext ∧
      V_int ∪ V_ext = (Set.range h)ᶜ ∧
      frontier V_int = Set.range h ∧
      frontier V_ext = Set.range h := by
  classical
  obtain ⟨u_unit, hu_unit_norm⟩ := exists_unit_vector (by omega : 0 < n)
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  let K : Set (EuclideanSpace ℝ (Fin n)) := Set.range h
  have hS_compact : IsCompact S := isCompact_sphere 0 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp hS_compact
  have hK_compact : IsCompact K := isCompact_range hh_cont
  -- Homeomorphism e : S ≃ₜ K induced by continuous injection h
  let eEquiv : S ≃ K := Equiv.ofBijective (fun s => ⟨h s, ⟨s, rfl⟩⟩)
    ⟨fun s₁ s₂ heq => hh_inj (congr_arg Subtype.val heq),
      fun ⟨y, s, hs⟩ => ⟨s, Subtype.ext hs⟩⟩
  let e : S ≃ₜ K := (hh_cont.subtype_mk _).homeoOfEquivCompactToT2 (f := eEquiv)
  -- Extend e and e.symm via Tietze to globally continuous F, G : ℝⁿ → ℝⁿ
  let f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun x => if hx : x ∈ S then (e ⟨x, hx⟩).1 else 0
  let g₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    fun y => if hy : y ∈ K then (e.symm ⟨y, hy⟩).1 else 0
  have hf₀_cont : ContinuousOn f₀ S := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.continuous).congr fun x => by
      change (e x).1 = f₀ x.1; simp [f₀, x.2]
  have hg₀_cont : ContinuousOn g₀ K := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp e.symm.continuous).congr fun y => by
      change (e.symm y).1 = g₀ y.1; simp [g₀, y.2]
  obtain ⟨F, hF_cont, hF_eq⟩ := exists_continuous_eqOn_of_isClosed hS_compact.isClosed hf₀_cont
  obtain ⟨G, hG_cont, hG_eq⟩ := exists_continuous_eqOn_of_isClosed hK_compact.isClosed hg₀_cont
  have hF_on_S : ∀ x (hx : x ∈ S), F x = h ⟨x, hx⟩ := by
    intro x hx
    rw [hF_eq hx]
    simp only [f₀, dite_eq_left_of_eq_true (eq_true hx)]
    rfl
  have hF_img_S : F '' S = K := by
    ext y
    constructor
    · rintro ⟨x, hxS, rfl⟩
      rw [hF_on_S x hxS]
      exact ⟨⟨x, hxS⟩, rfl⟩
    · rintro ⟨⟨x, hxS⟩, rfl⟩
      exact ⟨x, hxS, hF_on_S x hxS⟩
  have hG_img_K : G '' K = S := by
    ext x
    constructor
    · rintro ⟨y, hyK, rfl⟩
      rw [hG_eq hyK]
      simp only [g₀, dite_eq_left_of_eq_true (eq_true hyK)]
      exact (e.symm ⟨y, hyK⟩).2
    · intro hxS
      refine ⟨h ⟨x, hxS⟩, ⟨⟨x, hxS⟩, rfl⟩, ?_⟩
      have hyK : h ⟨x, hxS⟩ ∈ K := ⟨⟨x, hxS⟩, rfl⟩
      rw [hG_eq hyK]
      simp only [g₀, dite_eq_left_of_eq_true (eq_true hyK)]
      have heq : (⟨h ⟨x, hxS⟩, hyK⟩ : K) = e ⟨x, hxS⟩ := rfl
      rw [heq, e.symm_apply_apply]
  have hGF_id : ∀ x ∈ S, G (F x) = x := by
    intro x hxS
    rw [hF_on_S x hxS]
    have hyK : h ⟨x, hxS⟩ ∈ K := ⟨⟨x, hxS⟩, rfl⟩
    rw [hG_eq hyK]
    simp only [g₀, dite_eq_left_of_eq_true (eq_true hyK)]
    have heq : (⟨h ⟨x, hxS⟩, hyK⟩ : K) = e ⟨x, hxS⟩ := rfl
    rw [heq, e.symm_apply_apply]
  have hFG_id : ∀ y ∈ K, F (G y) = y := by
    intro y hyK
    have hGy : G y = (e.symm ⟨y, hyK⟩).1 := by
      rw [hG_eq hyK]; simp only [g₀, dite_eq_left_of_eq_true (eq_true hyK)]
    have hGy_S : G y ∈ S := by rw [hGy]; exact (e.symm ⟨y, hyK⟩).2
    rw [hF_on_S (G y) hGy_S]
    have hsub : (⟨G y, hGy_S⟩ : S) = e.symm ⟨y, hyK⟩ := Subtype.ext hGy
    change (e ⟨G y, hGy_S⟩).1 = y
    rw [hsub, e.apply_symm_apply]
  -- Unit ball B = ball 0 1 has frontier B = S (since n ≥ 2 > 0)
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball 0 1
  have hB_open : IsOpen B := isOpen_ball
  have hB_bdd : IsBounded B := isBounded_ball
  have hfrB_eq : frontier B = S := by
    have hclB : closure B = Metric.closedBall 0 1 := closure_ball 0 one_ne_zero
    rw [frontier, hclB, hB_open.interior_eq]
    exact Metric.closedBall_sdiff_ball
  -- Unique unbounded connected component V_ext of Kᶜ
  obtain ⟨V_ext, ⟨⟨y_ext, hy_ext_Kc, hV_ext_eq⟩, hV_ext_unbdd⟩, hV_ext_uniq⟩ :=
    existsUnique_unbounded_connectedComponentIn_compl_of_isCompact hn hK_compact
  -- Part 1: Kᶜ has at least one bounded connected component V_int
  have hex_bdd : ∃ y₀ ∈ Kᶜ, IsBounded (connectedComponentIn Kᶜ y₀) := by
    by_contra hno
    push Not at hno
    have h0_not_fr : (0 : EuclideanSpace ℝ (Fin n)) ∉ (G ∘ F) '' frontier B := by
      rintro ⟨x, hxfr, hGFx⟩
      rw [hfrB_eq] at hxfr
      simp only [Function.comp] at hGFx
      rw [hGF_id x hxfr] at hGFx
      have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hGFx ▸ hxfr
      simp [S] at h0S
    have hdeg_one : brouwerDegree (G ∘ F) B 0 = 1 := by
      have heq := brouwerDegree_eq_of_eqOn_frontier hB_open hB_bdd
        (hG_cont.comp hF_cont).continuousOn continuous_id.continuousOn h0_not_fr
        (fun x hx => hGF_id x (hfrB_eq ▸ hx))
      rw [heq, brouwerDegree_id_of_mem hB_open hB_bdd (mem_ball_self zero_lt_one)]
    have hdeg_zero : brouwerDegree (G ∘ F) B 0 = 0 := by
      refine brouwerDegree_comp_eq_zero_of_no_bounded_component hB_open hB_bdd
        hF_cont.continuousOn hG_cont h0_not_fr fun y _ hGy => ?_
      rw [hfrB_eq, hF_img_S]
      have hyKc : y ∈ Kᶜ := by
        intro hyK
        have h0S : (0 : EuclideanSpace ℝ (Fin n)) ∈ S := hGy ▸ (hG_img_K ▸ ⟨y, hyK, rfl⟩)
        simp [S] at h0S
      exact hno y hyKc
    omega
  obtain ⟨y_int, hy_int_Kc, hV_int_bdd⟩ := hex_bdd
  let V_int : Set (EuclideanSpace ℝ (Fin n)) := connectedComponentIn Kᶜ y_int
  -- Part 2: Every connected component V of Kᶜ satisfies frontier V = K
  have hfr_comp_eq : ∀ y ∈ Kᶜ, frontier (connectedComponentIn Kᶜ y) = K := by
    intro y hyKc
    let V := connectedComponentIn Kᶜ y
    have hV_open : IsOpen V := hK_compact.isClosed.isOpen_compl.connectedComponentIn
    have hsub : frontier V ⊆ K := frontier_connectedComponentIn_compl_subset hK_compact.isClosed y
    refine subset_antisymm hsub ?_
    intro q hqK
    by_contra hq_not_fr
    obtain ⟨s, rfl⟩ := hqK
    -- Pick a point b ∈ Kᶜ \ V (exists because V_int and V_ext are distinct components)
    have hex_other : ∃ b ∈ Kᶜ, b ∉ V := by
      by_cases hy_bdd : IsBounded V
      · refine ⟨y_ext, hy_ext_Kc, fun hy_ext_V => hV_ext_unbdd ?_⟩
        have hcomp : V = V_ext := by
          rw [hV_ext_eq]; exact connectedComponentIn_eq hy_ext_V
        exact hcomp ▸ hy_bdd
      · refine ⟨y_int, hy_int_Kc, fun hy_int_V => hy_bdd ?_⟩
        have hcomp : V = V_int := connectedComponentIn_eq hy_int_V
        exact hcomp ▸ hV_int_bdd
    obtain ⟨b, hbKc, hb_not_V⟩ := hex_other
    -- Separate h s from closed frontier V by a ball, then puncture S around s
    obtain ⟨ε, hε_pos, hball_disj⟩ :=
      Metric.isOpen_iff.mp isClosed_frontier.isOpen_compl (h s) hq_not_fr
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hh_cont s ε hε_pos
    let A : Set (EuclideanSpace ℝ (Fin n)) := S \ Metric.ball s.1 δ
    let K_A : Set (EuclideanSpace ℝ (Fin n)) := h '' (Subtype.val ⁻¹' A)
    have hA_compact : IsCompact A :=
      hS_compact.of_isClosed_subset (isClosed_sphere.sdiff isOpen_ball) sdiff_subset
    have hKA_compact : IsCompact K_A := by
      have hsub_compact : IsCompact ((Subtype.val : S → EuclideanSpace ℝ (Fin n)) ⁻¹' A) :=
        (isCompact_univ : IsCompact (Set.univ : Set S)).of_isClosed_subset
          (hA_compact.isClosed.preimage continuous_subtype_val) (subset_univ _)
      exact hsub_compact.image hh_cont
    -- A ≃ₜ K_A via h
    let eA_equiv : A ≃ K_A :=
      { toFun := fun x => ⟨h ⟨x.1, x.2.1⟩, ⟨⟨x.1, x.2.1⟩, x.2, rfl⟩⟩
        invFun := fun y =>
          ⟨(e.symm ⟨y.1, by obtain ⟨t, _, ht⟩ := y.2; exact ⟨t, ht⟩⟩).1, by
            obtain ⟨t, htA, hty⟩ := y.2
            have hyK : y.1 ∈ K := ⟨t, hty⟩
            have heq : e.symm ⟨y.1, hyK⟩ = t := by
              apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext hty.symm
            rw [heq]; exact htA⟩
        left_inv := fun x => by
          apply Subtype.ext
          dsimp
          have heq : e.symm ⟨h ⟨x.1, x.2.1⟩, ⟨⟨x.1, x.2.1⟩, rfl⟩⟩ = ⟨x.1, x.2.1⟩ := by
            apply e.injective; rw [e.apply_symm_apply]; rfl
          exact congr_arg Subtype.val heq
        right_inv := fun y => by
          apply Subtype.ext
          obtain ⟨t, htA, hty⟩ := y.2
          have hyK : y.1 ∈ K := ⟨t, hty⟩
          have heq : e.symm ⟨y.1, hyK⟩ = t := by
            apply e.injective; rw [e.apply_symm_apply]; exact Subtype.ext hty.symm
          dsimp
          have hsub : (⟨(e.symm ⟨y.1, hyK⟩).1, (e.symm ⟨y.1, hyK⟩).2⟩ : S) = t := by
            rw [← heq]
          rw [hsub, hty] }
    have : CompactSpace A := isCompact_iff_compactSpace.mp hA_compact
    have heA_cont : Continuous eA_equiv := by
      refine Continuous.subtype_mk ?_ _
      exact hh_cont.comp (continuous_subtype_val.subtype_mk _)
    let eA : A ≃ₜ K_A := heA_cont.homeoOfEquivCompactToT2
    -- By Non-Separation for punctured spheres, K_Aᶜ is connected
    have hKAc_conn : IsConnected K_Aᶜ :=
      isConnected_compl_of_homeomorph_puncturedSphere hn s.2 hδ_pos hKA_compact eA
    -- K_Aᶜ is disjoint from frontier V
    have hKAc_sub : K_Aᶜ ⊆ (frontier V)ᶜ := by
      intro w hwKAc hw_fr
      have hwK : w ∈ K := hsub hw_fr
      obtain ⟨t, rfl⟩ := hwK
      by_cases ht_ball : t.1 ∈ Metric.ball s.1 δ
      · have hdist : dist (h t) (h s) < ε := hδ t (Metric.mem_ball.mp ht_ball)
        exact hball_disj (Metric.mem_ball.mpr hdist) hw_fr
      · exact hwKAc ⟨t, ⟨t.2, ht_ball⟩, rfl⟩
    -- Connected K_Aᶜ cannot split across the disjoint open sets V and (closure V)ᶜ
    have hKA_sub_K : K_A ⊆ K := by rintro _ ⟨t, _, rfl⟩; exact ⟨t, rfl⟩
    have hy_KAc : y ∈ K_Aᶜ := fun hmem => hyKc (hKA_sub_K hmem)
    have hb_KAc : b ∈ K_Aᶜ := fun hmem => hbKc (hKA_sub_K hmem)
    have hb_not_clV : b ∉ closure V := by
      intro hb_clV
      have hCb_open : IsOpen (connectedComponentIn Kᶜ b) :=
        hK_compact.isClosed.isOpen_compl.connectedComponentIn
      obtain ⟨w, hwCb, hwV⟩ :=
        (_root_.mem_closure_iff.mp hb_clV) (connectedComponentIn Kᶜ b) hCb_open
          (mem_connectedComponentIn hbKc)
      have heq : V = connectedComponentIn Kᶜ b := by
        dsimp only [V]
        rw [connectedComponentIn_eq hwV, ← connectedComponentIn_eq hwCb]
      exact hb_not_V (heq ▸ mem_connectedComponentIn hbKc)
    have hcover : K_Aᶜ ⊆ V ∪ (closure V)ᶜ := by
      intro w hw
      by_cases hwV : w ∈ V
      · exact Or.inl hwV
      · refine Or.inr (fun hwcl => hKAc_sub hw ⟨hwcl, ?_⟩)
        rwa [hV_open.interior_eq]
    have hne1 : (K_Aᶜ ∩ V).Nonempty := ⟨y, hy_KAc, mem_connectedComponentIn hyKc⟩
    have hne2 : (K_Aᶜ ∩ (closure V)ᶜ).Nonempty := ⟨b, hb_KAc, hb_not_clV⟩
    obtain ⟨w, _, hwV, hwNotCl⟩ :=
      hKAc_conn.isPreconnected V (closure V)ᶜ hV_open isClosed_closure.isOpen_compl hcover hne1 hne2
    exact hwNotCl (subset_closure hwV)
  -- Part 3: Uniqueness of the bounded connected component of Kᶜ via Leray's product formula
  have hB_comp_Sc : B = connectedComponentIn Sᶜ 0 := by
    have h0Sc : (0 : EuclideanSpace ℝ (Fin n)) ∈ Sᶜ := by simp [S]
    have hB_sub_Sc : B ⊆ Sᶜ := by
      intro x hx hxS
      have h1 : ‖x‖ < 1 := by simpa [B, Metric.mem_ball] using hx
      have h2 : ‖x‖ = 1 := by simpa [S, Metric.mem_sphere] using hxS
      linarith
    refine subset_antisymm
      ((convex_ball (0 : EuclideanSpace ℝ (Fin n)) 1).isPreconnected.subset_connectedComponentIn
        (mem_ball_self zero_lt_one) hB_sub_Sc) ?_
    intro x hx
    by_contra hx_notB
    have hx_out : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
      have hxSc : x ∈ Sᶜ := connectedComponentIn_subset Sᶜ 0 hx
      have hge : 1 ≤ ‖x‖ := by simpa [B, Metric.mem_ball] using hx_notB
      have hne1 : ‖x‖ ≠ 1 := by simpa [S, Metric.mem_sphere] using hxSc
      have hgt : 1 < ‖x‖ := lt_of_le_of_ne hge (Ne.symm hne1)
      simpa [Metric.mem_closedBall] using hgt
    have hcover : connectedComponentIn Sᶜ 0 ⊆ B ∪ (Metric.closedBall 0 1)ᶜ := by
      intro w hw
      by_cases hwB : w ∈ B
      · exact Or.inl hwB
      · right
        have hwSc : w ∈ Sᶜ := connectedComponentIn_subset Sᶜ 0 hw
        have hge : 1 ≤ ‖w‖ := by simpa [B, Metric.mem_ball] using hwB
        have hne1 : ‖w‖ ≠ 1 := by simpa [S, Metric.mem_sphere] using hwSc
        simpa [Metric.mem_closedBall] using lt_of_le_of_ne hge (Ne.symm hne1)
    obtain ⟨w, _, hwB, hwOut⟩ :=
      isPreconnected_connectedComponentIn B (Metric.closedBall 0 1)ᶜ hB_open
        isClosed_closedBall.isOpen_compl hcover
        ⟨0, mem_connectedComponentIn h0Sc, mem_ball_self zero_lt_one⟩
        ⟨x, hx, hx_out⟩
    exact hwOut (ball_subset_closedBall hwB)
  have hSc_bdd_eq_B : ∀ x ∈ Sᶜ, IsBounded (connectedComponentIn Sᶜ x) → x ∈ B := by
    intro x hxSc hbdd
    by_contra hx_notB
    have hge : 1 ≤ ‖x‖ := by simpa [B, Metric.mem_ball] using hx_notB
    have hne1 : ‖x‖ ≠ 1 := by simpa [S, Metric.mem_sphere] using hxSc
    have hx_out : x ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
      simpa [Metric.mem_closedBall] using lt_of_le_of_ne hge (Ne.symm hne1)
    have hout_sub : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ⊆ Sᶜ := by
      intro w hw hwS
      have hgt : 1 < ‖w‖ := by simpa [Metric.mem_closedBall] using hw
      have h1 : ‖w‖ = 1 := by simpa [S, Metric.mem_sphere] using hwS
      linarith
    have hout_sub_comp : (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ⊆
        connectedComponentIn Sᶜ x :=
      (isPathConnected_compl_closedBall hn 0 zero_lt_one).isConnected.isPreconnected.subset_connectedComponentIn
        hx_out hout_sub
    obtain ⟨M, hM⟩ := (hbdd.subset hout_sub_comp).subset_closedBall (0 : EuclideanSpace ℝ (Fin n))
    let p : EuclideanSpace ℝ (Fin n) := (max M 1 + 1) • u_unit
    have hp_norm : ‖p‖ = max M 1 + 1 := by
      simp [p, norm_smul, Real.norm_of_nonneg (by linarith [le_max_right M 1] : 0 ≤ max M 1 + 1),
        hu_unit_norm]
    have hp_out : p ∈ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ := by
      simp only [mem_compl_iff, Metric.mem_closedBall, dist_zero_right, hp_norm, not_le]
      linarith [le_max_right M 1]
    have hp_le : ‖p‖ ≤ M := by simpa [Metric.mem_closedBall] using hM hp_out
    linarith [le_max_left M 1]
  -- Leray product formula for any bounded component V = connectedComponentIn Kᶜ y and any y' ∈ Kᶜ
  have hleray_V : ∀ y ∈ Kᶜ, IsBounded (connectedComponentIn Kᶜ y) → ∀ y' ∈ Kᶜ,
      brouwerDegree (F ∘ G) (connectedComponentIn Kᶜ y) y' =
        brouwerDegree F B y' * brouwerDegree G (connectedComponentIn Kᶜ y) 0 := by
    intro y hyKc hVb y' hy'Kc
    let V := connectedComponentIn Kᶜ y
    have hV_open : IsOpen V := hK_compact.isClosed.isOpen_compl.connectedComponentIn
    have hfrV : frontier V = K := hfr_comp_eq y hyKc
    have hG_frV : G '' frontier V = S := by rw [hfrV, hG_img_K]
    have hy'_not_fr : y' ∉ (F ∘ G) '' frontier V := by
      rintro ⟨w, hwfr, hFGw⟩
      rw [hfrV] at hwfr
      simp only [Function.comp] at hFGw
      rw [hFG_id w hwfr] at hFGw
      exact hy'Kc (hFGw ▸ hwfr)
    have h0Sc : (0 : EuclideanSpace ℝ (Fin n)) ∈ (G '' frontier V)ᶜ := by
      rw [hG_frV]; simp [S]
    refine brouwerDegree_comp_of_single_component hV_open hVb hG_cont.continuousOn hF_cont
      hy'_not_fr ⟨0, h0Sc, by rw [hG_frV]; exact hB_comp_Sc⟩ hB_bdd (mem_ball_self zero_lt_one) ?_
    intro x _ hFx hxbdd
    rw [hG_frV] at hxbdd
    have hxSc : x ∈ Sᶜ := by
      intro hxS
      have hFxK : F x ∈ K := hF_img_S ▸ ⟨x, hxS, rfl⟩
      exact hy'Kc (hFx ▸ hFxK)
    exact hSc_bdd_eq_B x hxSc hxbdd
  -- For any bounded component V = connectedComponentIn Kᶜ y, taking y' = y gives deg(F,B,y)*deg(G,V,0) = 1
  have hprod_self : ∀ y ∈ Kᶜ, IsBounded (connectedComponentIn Kᶜ y) →
      brouwerDegree F B y * brouwerDegree G (connectedComponentIn Kᶜ y) 0 = 1 := by
    intro y hyKc hVb
    let V := connectedComponentIn Kᶜ y
    have hV_open : IsOpen V := hK_compact.isClosed.isOpen_compl.connectedComponentIn
    have hfrV : frontier V = K := hfr_comp_eq y hyKc
    have hy_not_fr : y ∉ (F ∘ G) '' frontier V := by
      rintro ⟨w, hwfr, hFGw⟩
      rw [hfrV] at hwfr; simp only [Function.comp] at hFGw; rw [hFG_id w hwfr] at hFGw
      exact hyKc (hFGw ▸ hwfr)
    have hlhs : brouwerDegree (F ∘ G) V y = 1 := by
      have heq := brouwerDegree_eq_of_eqOn_frontier hV_open hVb
        (hF_cont.comp hG_cont).continuousOn continuous_id.continuousOn hy_not_fr
        (fun w hw => hFG_id w (hfrV ▸ hw))
      rw [heq, brouwerDegree_id_of_mem hV_open hVb (mem_connectedComponentIn hyKc)]
    rw [← hleray_V y hyKc hVb y hyKc, hlhs]
  -- Every bounded component of Kᶜ equals V_int
  have hall_two : V_int ∪ V_ext = Kᶜ := by
    refine subset_antisymm
      (union_subset (connectedComponentIn_subset Kᶜ y_int)
        (hV_ext_eq ▸ connectedComponentIn_subset Kᶜ y_ext)) ?_
    intro y hyKc
    by_cases hy_bdd : IsBounded (connectedComponentIn Kᶜ y)
    · left
      by_contra hy_not_Vint
      have hne_comp : connectedComponentIn Kᶜ y ≠ V_int :=
        fun heq => hy_not_Vint (heq ▸ mem_connectedComponentIn hyKc)
      have hVint_open : IsOpen V_int := hK_compact.isClosed.isOpen_compl.connectedComponentIn
      have hy_not_clVint : y ∉ closure V_int := by
        intro hy_cl
        have hCy_open : IsOpen (connectedComponentIn Kᶜ y) :=
          hK_compact.isClosed.isOpen_compl.connectedComponentIn
        obtain ⟨w, hwCy, hwVint⟩ :=
          (_root_.mem_closure_iff.mp hy_cl) (connectedComponentIn Kᶜ y) hCy_open
            (mem_connectedComponentIn hyKc)
        exact hne_comp (by rw [connectedComponentIn_eq hwCy, ← connectedComponentIn_eq hwVint])
      have hfrVint : frontier V_int = K := hfr_comp_eq y_int hy_int_Kc
      have hy_not_fr : y ∉ (F ∘ G) '' frontier V_int := by
        rintro ⟨w, hwfr, hFGw⟩
        rw [hfrVint] at hwfr; simp only [Function.comp] at hFGw; rw [hFG_id w hwfr] at hFGw
        exact hyKc (hFGw ▸ hwfr)
      have hzero : brouwerDegree F B y * brouwerDegree G V_int 0 = 0 := by
        rw [← hleray_V y_int hy_int_Kc hV_int_bdd y hyKc]
        have heq := brouwerDegree_eq_of_eqOn_frontier hVint_open hV_int_bdd
          (hF_cont.comp hG_cont).continuousOn continuous_id.continuousOn hy_not_fr
          (fun w hw => hFG_id w (hfrVint ▸ hw))
        rw [heq, brouwerDegree_id_of_not_mem hVint_open hV_int_bdd hy_not_clVint]
      have h1 := hprod_self y hyKc hy_bdd
      have h2 := hprod_self y_int hy_int_Kc hV_int_bdd
      have hFy_ne : brouwerDegree F B y ≠ 0 := left_ne_zero_of_mul (by rw [h1]; exact one_ne_zero)
      have hGV_ne : brouwerDegree G V_int 0 ≠ 0 := right_ne_zero_of_mul (by rw [h2]; exact one_ne_zero)
      exact mul_ne_zero hFy_ne hGV_ne hzero
    · right
      have heq : connectedComponentIn Kᶜ y = V_ext :=
        hV_ext_uniq (connectedComponentIn Kᶜ y) ⟨⟨y, hyKc, rfl⟩, hy_bdd⟩
      exact heq ▸ mem_connectedComponentIn hyKc
  -- Assemble all conclusions
  have hV_int_open : IsOpen V_int := hK_compact.isClosed.isOpen_compl.connectedComponentIn
  have hV_ext_open : IsOpen V_ext := hV_ext_eq ▸ hK_compact.isClosed.isOpen_compl.connectedComponentIn
  have hV_int_ne : V_int.Nonempty := ⟨y_int, mem_connectedComponentIn hy_int_Kc⟩
  have hV_ext_ne : V_ext.Nonempty := ⟨y_ext, hV_ext_eq ▸ mem_connectedComponentIn hy_ext_Kc⟩
  have hV_int_conn : IsConnected V_int := ⟨hV_int_ne, isPreconnected_connectedComponentIn⟩
  have hV_ext_conn : IsConnected V_ext :=
    ⟨hV_ext_ne, hV_ext_eq ▸ isPreconnected_connectedComponentIn⟩
  have hdisj : Disjoint V_int V_ext := by
    rw [hV_ext_eq]
    refine disjoint_connectedComponentIn_of_ne fun heq => hV_ext_unbdd ?_
    rw [hV_ext_eq, ← heq]
    exact hV_int_bdd
  exact ⟨V_int, V_ext, hV_int_open, hV_ext_open, hV_int_ne, hV_ext_ne,
    hV_int_conn, hV_ext_conn, hV_int_bdd, hV_ext_unbdd, hdisj, hall_two,
    hfr_comp_eq y_int hy_int_Kc, hV_ext_eq ▸ hfr_comp_eq y_ext hy_ext_Kc⟩

/-! ### The Jordan Curve Theorem -/

/-- **Jordan Curve Theorem** in `EuclideanSpace ℝ (Fin 2)`: the complement of any simple closed
curve (image of a continuous injection `S¹ → ℝ²`) has exactly two connected components, one bounded
and one unbounded, both open and connected, with the curve as their common boundary. -/
theorem jordan_curve_theorem
    {h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2)}
    (hh_cont : Continuous h) (hh_inj : Function.Injective h) :
    ∃ V_int V_ext : Set (EuclideanSpace ℝ (Fin 2)),
      IsOpen V_int ∧ IsOpen V_ext ∧
      V_int.Nonempty ∧ V_ext.Nonempty ∧
      IsConnected V_int ∧ IsConnected V_ext ∧
      IsBounded V_int ∧ ¬ IsBounded V_ext ∧
      Disjoint V_int V_ext ∧
      V_int ∪ V_ext = (Set.range h)ᶜ ∧
      frontier V_int = Set.range h ∧
      frontier V_ext = Set.range h :=
  jordanBrouwer_separation (le_refl 2) hh_cont hh_inj

/-- **Jordan Curve Theorem** in `ℂ`: the complement of any simple closed curve
`γ : Circle → ℂ` (continuous and injective) decomposes into exactly two connected components
`V_int` (bounded) and `V_ext` (unbounded), both open, nonempty, and connected, with common
boundary `frontier V_int = Set.range γ` and `frontier V_ext = Set.range γ`. -/
theorem jordan_curve_theorem_complex
    {γ : Circle → ℂ} (hγ_cont : Continuous γ) (hγ_inj : Function.Injective γ) :
    ∃ V_int V_ext : Set ℂ,
      IsOpen V_int ∧ IsOpen V_ext ∧
      V_int.Nonempty ∧ V_ext.Nonempty ∧
      IsConnected V_int ∧ IsConnected V_ext ∧
      IsBounded V_int ∧ ¬ IsBounded V_ext ∧
      Disjoint V_int V_ext ∧
      V_int ∪ V_ext = (Set.range γ)ᶜ ∧
      frontier V_int = Set.range γ ∧
      frontier V_ext = Set.range γ := by
  let Φ : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let Φh : ℂ ≃ₜ EuclideanSpace ℝ (Fin 2) := Φ.toHomeomorph
  -- Map S¹ ⊆ ℝ² to Circle ⊆ ℂ via Φ.symm
  let toCircle : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → Circle := fun s =>
    ⟨Φ.symm s.1, mem_sphere_zero_iff_norm.mpr (by
      rw [Φ.symm.norm_map]
      exact mem_sphere_zero_iff_norm.mp s.2)⟩
  have htoCircle_cont : Continuous toCircle :=
    (Φ.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have htoCircle_bij : Function.Bijective toCircle := by
    constructor
    · intro s₁ s₂ heq
      exact Subtype.ext (Φ.symm.injective (congr_arg Subtype.val heq))
    · intro c
      refine ⟨⟨Φ c.1, by rw [mem_sphere_zero_iff_norm, Φ.norm_map]; exact Circle.norm_coe c⟩,
        Subtype.ext (Φ.symm_apply_apply c.1)⟩
  let h : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun s => Φ (γ (toCircle s))
  have hh_cont : Continuous h := Φ.continuous.comp (hγ_cont.comp htoCircle_cont)
  have hh_inj : Function.Injective h :=
    Φ.injective.comp (hγ_inj.comp htoCircle_bij.1)
  have hrange : Set.range h = Φ '' Set.range γ := by
    ext y
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨γ (toCircle s), ⟨toCircle s, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨c, rfl⟩, rfl⟩
      obtain ⟨s, rfl⟩ := htoCircle_bij.2 c
      exact ⟨s, rfl⟩
  obtain ⟨W_int, W_ext, hWi_open, hWe_open, hWi_ne, hWe_ne, hWi_conn, hWe_conn,
    hWi_bdd, hWe_unbdd, hdisj, hunion, hfr_i, hfr_e⟩ :=
    jordan_curve_theorem hh_cont hh_inj
  refine ⟨Φh.symm '' W_int, Φh.symm '' W_ext,
    Φh.symm.isOpenMap _ hWi_open, Φh.symm.isOpenMap _ hWe_open,
    hWi_ne.image _, hWe_ne.image _,
    hWi_conn.image _ Φh.symm.continuous.continuousOn,
    hWe_conn.image _ Φh.symm.continuous.continuousOn, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact Φ.symm.isometry.lipschitzWith.isBounded_image hWi_bdd
  · intro hbdd
    have h1 : IsBounded (Φ '' (Φh.symm '' W_ext)) := Φ.isometry.lipschitzWith.isBounded_image hbdd
    have h2 : Φ '' (Φh.symm '' W_ext) = W_ext := by
      ext y; simp [Φh]
    exact hWe_unbdd (h2 ▸ h1)
  · exact Set.disjoint_image_of_injective Φh.symm.injective hdisj
  · rw [← Set.image_union, hunion, hrange]
    ext z
    simp only [mem_image, mem_compl_iff, Φh]
    constructor
    · rintro ⟨y, hy, rfl⟩ hmem
      exact hy ⟨Φ.symm y, hmem, Φ.apply_symm_apply y⟩
    · intro hz
      refine ⟨Φ z, ?_, Φ.symm_apply_apply z⟩
      rintro ⟨w, hw, hwz⟩
      exact hz (Φ.injective hwz ▸ hw)
  · rw [← Φh.symm.image_frontier, hfr_i, hrange]
    ext z; simp [Φh]
  · rw [← Φh.symm.image_frontier, hfr_e, hrange]
    ext z; simp [Φh]

end TruthMines.Core.Topology.InvarianceOfDomain
