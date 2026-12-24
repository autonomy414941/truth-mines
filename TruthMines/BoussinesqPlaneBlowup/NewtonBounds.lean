import TruthMines.BoussinesqPlaneBlowup.NewtonAlgebra
import TruthMines.BoussinesqPlaneBlowup.OrbitNear

/-!
# Estimates for the Newton step

Analytic norms of the quantities in the Newton step, and the distance of the coefficients of the
linearized equation from fixed coefficients.
-/

set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal NNReal ContDiff

namespace TruthMines.BoussinesqPlaneBlowup

variable {τ : ℝ} {d : Fin 2 → Shifts}

theorem anorm_d0_le (ρ : ℝ≥0) {a : Jet τ} (ha : IsSmooth a) : anorm ρ (d0 a) ≤ anorm ρ a :=
  anorm_map_le_one ρ d0 d0_shift norm_d0_le ha

theorem anorm_d2_le (ρ : ℝ≥0) {a : Jet τ} (ha : IsSmooth a) : anorm ρ (d2 a) ≤ anorm ρ a :=
  anorm_map_le_one ρ d2 d2_shift norm_d2_le ha

theorem enorm_tmul_le : ‖tmul τ‖ₑ ≤ 1 := by
  rw [enorm_eq_nnnorm]; exact_mod_cast (show ‖tmul τ‖₊ ≤ 1 from norm_tmul_le)

theorem enorm_jmul_le : ‖jmul τ‖ₑ ≤ 4 := by
  rw [enorm_eq_nnnorm]; exact_mod_cast (show ‖jmul τ‖₊ ≤ 4 from norm_jmul_le)

theorem anorm_tmul_le (ρ : ℝ≥0) {a b : TF τ} (ha : IsSmooth a) (hb : IsSmooth b) :
    anorm ρ (a ⋆ b) ≤ anorm ρ a * anorm ρ b := by
  refine (anorm_map₂_le ρ (tmul τ) tmul_shift ha hb).trans ?_
  calc _ ≤ 1 * anorm ρ a * anorm ρ b := by gcongr; exact enorm_tmul_le
    _ = _ := by rw [one_mul]

theorem anorm_jmul_le (ρ : ℝ≥0) {a b : Jet τ} (ha : IsSmooth a) (hb : IsSmooth b) :
    anorm ρ (jmul τ a b) ≤ 4 * anorm ρ a * anorm ρ b := by
  refine (anorm_map₂_le ρ (jmul τ) jmul_shift ha hb).trans ?_
  gcongr; exact enorm_jmul_le

theorem near_map_le_one {B₁ B₂ : Type*} [NormedAddCommGroup B₁] [NormedSpace ℝ B₁] [Shift B₁]
    [NormedAddCommGroup B₂] [NormedSpace ℝ B₂] [Shift B₂] (ρ : ℝ≥0) (L : B₁ →L[ℝ] B₂)
    (hL : ∀ v x, L (shift v x) = shift v (L x)) (h1 : ∀ x, ‖L x‖ ≤ ‖x‖) {x : B₁}
    (hx : IsSmooth x) (x₀ : B₁) : near ρ (L x) (L x₀) ≤ near ρ x x₀ := by
  refine (near_map_le ρ L hL hx x₀).trans ?_
  refine (mul_le_mul' ?_ le_rfl).trans (one_mul _).le
  rw [enorm_eq_nnnorm]
  exact_mod_cast (show ‖L‖₊ ≤ 1 from
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => (h1 x).trans (one_mul _).ge)

/-- Distance of a product from a product of fixed fields. -/
theorem near_tmul_le {ρ : ℝ≥0} {a b a₀ b₀ : TF τ} (ha : IsSmooth a) (hb : IsSmooth b)
    {p δ : ℝ≥0∞} (hp : 1 ≤ p) (hδ : δ ≤ 1) (ha₀ : ‖a₀‖ₑ ≤ p) (hb₀ : ‖b₀‖ₑ ≤ p)
    (hna : near ρ a a₀ ≤ δ) (hnb : near ρ b b₀ ≤ δ) :
    near ρ (a ⋆ b) (a₀ ⋆ b₀) ≤ 3 * p * δ := by
  have h1 : anorm ρ b ≤ 2 * p := by
    refine (anorm_le_near_add ρ hb b₀).trans ?_
    calc _ ≤ p + p := add_le_add (hnb.trans (hδ.trans hp)) hb₀
      _ = 2 * p := by ring
  refine (near_map₂_le ρ (tmul τ) tmul_shift ha hb a₀ b₀).trans ?_
  calc _ ≤ 1 * δ * (2 * p) + 1 * p * δ := by
        gcongr
        exacts [enorm_tmul_le, enorm_tmul_le]
    _ = 3 * p * δ := by ring

/-- The coefficients of the linearized equation stay close to fixed ones. -/
theorem near_coef_le {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ξ ξ₀ : Fin 2 → Jet τ}
    (hξ : ∀ i, IsSmooth (ξ i)) {ρ : ℝ≥0} {p δ : ℝ≥0∞} (hp : 1 ≤ p) (hδ : δ ≤ 1)
    (h₀ : ∀ i j, ‖grad d ξ₀ i j‖ₑ ≤ p) (h₀' : ∀ i j, ‖dir (d i) (force ϑ ξ₀ j)‖ₑ ≤ p)
    (h : ∀ i j, near ρ (grad d ξ i j) (grad d ξ₀ i j) ≤ δ)
    (h' : ∀ i j, near ρ (dir (d i) (force ϑ ξ j)) (dir (d i) (force ϑ ξ₀ j)) ≤ δ)
    (k : Fin 3) (i j : Fin 2) :
    near ρ (coef d ϑ ξ k i j) (coef d ϑ ξ₀ k i j) ≤ 14 * p * δ := by
  have hg := fun i j => isSmooth_grad (d := d) hξ i j
  have hf : ∀ i j, IsSmooth (dir (d i) (force ϑ ξ j)) := fun i j =>
    (isSmooth_force hϑ hξ j).dir _
  have e0 : ∀ i j, ‖d0 (grad d ξ₀ i j)‖ₑ ≤ p := fun i j =>
    (enorm_le_iff_norm_le.mpr (norm_d0_le _)).trans (h₀ i j)
  have e1 : ∀ i j, ‖d1 (grad d ξ₀ i j)‖ₑ ≤ p := fun i j =>
    (enorm_le_iff_norm_le.mpr (norm_d1_le _)).trans (h₀ i j)
  have e2 : ∀ i j, ‖d2 (grad d ξ₀ i j)‖ₑ ≤ p := fun i j =>
    (enorm_le_iff_norm_le.mpr (norm_d2_le _)).trans (h₀ i j)
  have n0 : ∀ i j, near ρ (d0 (grad d ξ i j)) (d0 (grad d ξ₀ i j)) ≤ δ := fun i j =>
    (near_map_le_one ρ d0 d0_shift norm_d0_le (hg i j) _).trans (h i j)
  have n1 : ∀ i j, near ρ (d1 (grad d ξ i j)) (d1 (grad d ξ₀ i j)) ≤ δ := fun i j =>
    (near_map_le_one ρ d1 d1_shift norm_d1_le (hg i j) _).trans (h i j)
  have n2 : ∀ i j, near ρ (d2 (grad d ξ i j)) (d2 (grad d ξ₀ i j)) ≤ δ := fun i j =>
    (near_map_le_one ρ d2 d2_shift norm_d2_le (hg i j) _).trans (h i j)
  have hs : ∀ {f f₀ : Fin 2 → TF τ}, (∀ l, IsSmooth (f l)) →
      (∀ l, near ρ (f l) (f₀ l) ≤ 3 * p * δ) → near ρ (∑ l, f l) (∑ l, f₀ l) ≤ 6 * p * δ := by
    intro f f₀ hf hn
    refine (near_sum_le ρ Finset.univ fun l _ => hf l).trans ?_
    rw [Fin.sum_univ_two]
    calc _ ≤ 3 * p * δ + 3 * p * δ := add_le_add (hn 0) (hn 1)
      _ = _ := by ring
  have hδp : δ ≤ p * δ := le_mul_of_one_le_left zero_le hp
  unfold coef
  split_ifs
  · have s1 : IsSmooth (∑ l, d0 (grad d ξ l i) ⋆ d0 (grad d ξ l j)) :=
      isSmooth_sum _ fun l _ => (hg l i).d0.tmul (hg l j).d0
    refine (near_add_le ρ ((hg i j).d0.add (hg j i).d0) s1 _ _).trans ?_
    refine (add_le_add (near_add_le ρ (hg i j).d0 (hg j i).d0 _ _)
      (hs (fun l => (hg l i).d0.tmul (hg l j).d0) fun l =>
        near_tmul_le (hg l i).d0 (hg l j).d0 hp hδ (e0 l i) (e0 l j) (n0 l i) (n0 l j))).trans ?_
    calc _ ≤ (p * δ + p * δ) + 6 * p * δ := by
          gcongr
          exacts [(n0 i j).trans hδp, (n0 j i).trans hδp]
      _ = 8 * p * δ := by ring
      _ ≤ _ := by gcongr; norm_num
  · have s1 : IsSmooth (∑ l, d0 (grad d ξ l i) ⋆ d1 (grad d ξ l j)) :=
      isSmooth_sum _ fun l _ => (hg l i).d0.tmul (hg l j).d1
    refine (near_add_le ρ (hg i j).d1 s1 _ _).trans ?_
    calc _ ≤ p * δ + 6 * p * δ := add_le_add ((n1 i j).trans hδp)
          (hs (fun l => (hg l i).d0.tmul (hg l j).d1) fun l =>
            near_tmul_le (hg l i).d0 (hg l j).d1 hp hδ (e0 l i) (e1 l j) (n0 l i) (n1 l j))
      _ = 7 * p * δ := by ring
      _ ≤ _ := by gcongr; norm_num
  · have s1 : IsSmooth (∑ l, d0 (grad d ξ l i) ⋆ d2 (grad d ξ l j)) :=
      isSmooth_sum _ fun l _ => (hg l i).d0.tmul (hg l j).d2
    have s2 : IsSmooth (∑ l, dir (d i) (force ϑ ξ l) ⋆ d0 (grad d ξ l j)) :=
      isSmooth_sum _ fun l _ => (hf i l).tmul (hg l j).d0
    refine (near_add_le ρ ((hg i j).d2.add s1) ((hf i j).add s2) _ _).trans ?_
    calc _ ≤ (p * δ + 6 * p * δ) + (p * δ + 6 * p * δ) := by
          refine add_le_add ((near_add_le ρ (hg i j).d2 s1 _ _).trans (add_le_add
            ((n2 i j).trans hδp) ?_)) ((near_add_le ρ (hf i j) s2 _ _).trans (add_le_add
            ((h' i j).trans hδp) ?_))
          · exact hs (fun l => (hg l i).d0.tmul (hg l j).d2) fun l =>
              near_tmul_le (hg l i).d0 (hg l j).d2 hp hδ (e0 l i) (e2 l j) (n0 l i) (n2 l j)
          · exact hs (fun l => (hf i l).tmul (hg l j).d0) fun l =>
              near_tmul_le (hf i l) (hg l j).d0 hp hδ (h₀' i l) (e0 l j) (h' i l) (n0 l j)
      _ = _ := by ring

theorem anorm_actF_le {ρ : ℝ≥0} {ξ v : Fin 2 → Jet τ} (hξ : ∀ i, IsSmooth (ξ i))
    (hv : ∀ i, IsSmooth (v i)) {p V : ℝ≥0∞} (hp : 1 ≤ p) (h : ∀ i j, anorm ρ (grad d ξ i j) ≤ p)
    (hV : ∀ i, anorm ρ (v i) ≤ V) (i : Fin 2) : anorm ρ (actF d ξ v i) ≤ 9 * p * V := by
  have hs := fun j => (isSmooth_grad (d := d) hξ i j).jmul (hv j)
  refine (anorm_add_le ρ (hv i) (isSmooth_sum _ fun j _ => hs j)).trans ?_
  have h1 : ∀ j, anorm ρ (jmul τ (grad d ξ i j) (v j)) ≤ 4 * p * V := fun j => by
    refine (anorm_jmul_le ρ (isSmooth_grad hξ i j) (hv j)).trans ?_
    gcongr
    exacts [h i j, hV j]
  calc _ ≤ p * V + (4 * p * V + 4 * p * V) := by
        refine add_le_add ((hV i).trans (le_mul_of_one_le_left zero_le hp)) ?_
        refine (anorm_sum_le ρ _ fun j _ => hs j).trans ?_
        rw [Fin.sum_univ_two]
        exact add_le_add (h1 0) (h1 1)
    _ = _ := by ring

theorem anorm_linE_le {ϑ : Fin 2 → TF τ} (hϑ : ∀ i, IsSmooth (ϑ i)) {ρ : ℝ≥0} {ξ Y : Fin 2 → Jet τ}
    (hξ : ∀ i, IsSmooth (ξ i)) (hY : ∀ i, IsSmooth (Y i)) {p V : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ∀ i j, anorm ρ (grad d ξ i j) ≤ p)
    (h' : ∀ i j, anorm ρ (dir (d i) (force ϑ ξ j)) ≤ p)
    (hV : ∀ i, anorm ρ (Y i) ≤ V) (i : Fin 2) : anorm ρ (linE d ϑ ξ Y i) ≤ 5 * p * V := by
  have hg := fun i j => isSmooth_grad (d := d) hξ i j
  have hf : ∀ i j, IsSmooth (dir (d i) (force ϑ ξ j)) := fun i j =>
    (isSmooth_force hϑ hξ j).dir _
  have s1 := fun k => (hg k i).d0.tmul (hY k).d2
  have s2 := fun k => (hf i k).tmul (hY k).d0
  have b1 : ∀ k, anorm ρ (d0 (grad d ξ k i) ⋆ d2 (Y k)) ≤ p * V := fun k =>
    (anorm_tmul_le ρ (hg k i).d0 (hY k).d2).trans (mul_le_mul'
      ((anorm_d0_le ρ (hg k i)).trans (h k i)) ((anorm_d2_le ρ (hY k)).trans (hV k)))
  have b2 : ∀ k, anorm ρ (dir (d i) (force ϑ ξ k) ⋆ d0 (Y k)) ≤ p * V := fun k =>
    (anorm_tmul_le ρ (hf i k) (hY k).d0).trans (mul_le_mul' (h' i k)
      ((anorm_d0_le ρ (hY k)).trans (hV k)))
  refine (anorm_add_le ρ ((hY i).d2.add (isSmooth_sum _ fun k _ => s1 k))
    (isSmooth_sum _ fun k _ => s2 k)).trans ?_
  calc _ ≤ (p * V + (p * V + p * V)) + (p * V + p * V) := by
        refine add_le_add ((anorm_add_le ρ (hY i).d2 (isSmooth_sum _ fun k _ => s1 k)).trans
          (add_le_add (((anorm_d2_le ρ (hY i)).trans (hV i)).trans
            (le_mul_of_one_le_left zero_le hp)) ?_)) ?_
        · refine (anorm_sum_le ρ _ fun k _ => s1 k).trans ?_
          rw [Fin.sum_univ_two]
          exact add_le_add (b1 0) (b1 1)
        · refine (anorm_sum_le ρ _ fun k _ => s2 k).trans ?_
          rw [Fin.sum_univ_two]
          exact add_le_add (b2 0) (b2 1)
    _ = _ := by ring

theorem anorm_newG_le {ρ : ℝ≥0} {Y : Fin 2 → Jet τ} (hY : ∀ i, IsSmooth (Y i)) {V W : ℝ≥0∞}
    (hV : ∀ i, anorm ρ (Y i) ≤ V) (hW : ∀ i j, anorm ρ (grad d Y i j) ≤ W) (i : Fin 2) :
    anorm ρ (newG d Y i) ≤ 2 * (W * V) := by
  have s1 := fun k => (isSmooth_grad (d := d) hY k i).d0.tmul (hY k).d2
  refine (anorm_sum_le ρ _ fun k _ => s1 k).trans ?_
  have b1 : ∀ k, anorm ρ (d0 (grad d Y k i) ⋆ d2 (Y k)) ≤ W * V := fun k =>
    (anorm_tmul_le ρ (isSmooth_grad hY k i).d0 (hY k).d2).trans (mul_le_mul'
      ((anorm_d0_le ρ (isSmooth_grad hY k i)).trans (hW k i))
      ((anorm_d2_le ρ (hY k)).trans (hV k)))
  rw [Fin.sum_univ_two, two_mul]
  exact add_le_add (b1 0) (b1 1)

theorem anorm_newR_le {ρ : ℝ≥0} {r v Y : Fin 2 → Jet τ} (hr : ∀ i, IsSmooth (r i))
    (hv : ∀ i, IsSmooth (v i)) (hY : ∀ i, IsSmooth (Y i)) {V W : ℝ≥0∞}
    (hv' : ∀ i, anorm ρ (v i) ≤ V) (hV : ∀ i, anorm ρ (Y i) ≤ V)
    (hW : ∀ i j, anorm ρ (grad d Y i j) ≤ W) (hR : anorm ρ (divJ d r) ≤ 2 * W) (i : Fin 2) :
    anorm ρ (newR d r v Y i) ≤ 12 * (W * V) := by
  have hq : ∀ a b k l, anorm ρ (jmul τ (dir (d a) (Y b)) (Y k) - jmul τ (dir (d a) (Y k)) (Y l)) ≤
      8 * (W * V) := fun a b k l => by
    refine (anorm_sub_le ρ (((hY b).dir _).jmul (hY k)) (((hY k).dir _).jmul (hY l))).trans ?_
    calc _ ≤ 4 * W * V + 4 * W * V := by
          refine add_le_add ((anorm_jmul_le ρ ((hY b).dir _) (hY k)).trans ?_)
            ((anorm_jmul_le ρ ((hY k).dir _) (hY l)).trans ?_)
          · gcongr; exacts [hW b a, hV k]
          · gcongr; exacts [hW k a, hV l]
      _ = _ := by ring
  have hs : IsSmooth (if i = 0 then
      jmul τ (dir (d 1) (Y 1)) (Y 0) - jmul τ (dir (d 1) (Y 0)) (Y 1) else
      jmul τ (dir (d 0) (Y 0)) (Y 1) - jmul τ (dir (d 0) (Y 1)) (Y 0)) := by
    split_ifs
    exacts [(((hY 1).dir _).jmul (hY 0)).sub (((hY 0).dir _).jmul (hY 1)),
      (((hY 0).dir _).jmul (hY 1)).sub (((hY 1).dir _).jmul (hY 0))]
  refine (anorm_add_le ρ ((isSmooth_divJ hr).jmul (hv i)) (hs.smul _)).trans ?_
  calc _ ≤ 4 * (2 * W) * V + 2⁻¹ * (8 * (W * V)) := by
        refine add_le_add ((anorm_jmul_le ρ (isSmooth_divJ hr) (hv i)).trans ?_)
          ((anorm_smul_le ρ _ hs).trans ?_)
        · gcongr; exact hv' i
        · refine mul_le_mul' (le_of_eq ?_) ?_
          · rw [enorm_eq_nnnorm, nnnorm_inv, Real.nnnorm_ofNat, ENNReal.coe_inv two_ne_zero]
            norm_num
          · split_ifs
            exacts [hq _ _ _ _, hq _ _ _ _]
    _ = _ := by
        have h8 : (2⁻¹ : ℝ≥0∞) * 8 = 4 := by
          rw [show (8 : ℝ≥0∞) = 2 * 4 by norm_num, ← mul_assoc,
            ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
        rw [← mul_assoc 2⁻¹, h8]; ring

end TruthMines.BoussinesqPlaneBlowup
