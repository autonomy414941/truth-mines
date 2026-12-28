module

public import TruthMines.Results.FiveBody.ClusterSpin

/-!
# Tidal torque from all exterior sources

The bound is linear in the cluster inertia and inverse cubic in the
distance from the moving center to the exterior sources.
-/

@[expose] public section

noncomputable section

namespace TruthMines.FiveBody

open Set MeasureTheory Filter
open scoped RealInnerProductSpace Topology

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {m : ι → ℝ} {w : κ → ℝ}
    {Q : Config κ} {c x : Space} {d : ℝ}

lemma tidal_field (hw : ∀ i, 0 < w i) (hd : 0 < d) (hs : ∀ j, d ≤ ‖Q j-c‖)
    (hx : ‖x-c‖ ≤ d/2) :
    ‖field w Q x - field w Q c‖ ≤ (∑ j, w j) * (22*‖x-c‖/d^3) := by
  rw [field,field,← Finset.sum_sub_distrib,Finset.sum_mul]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← smul_sub,norm_smul,Real.norm_of_nonneg (hw j).le]
  have hj := hs j
  have he := grav_variation (norm_pos_iff.mp (hd.trans_le hj))
    (show ‖c-x‖ ≤ ‖Q j-c‖/2 by rw [norm_sub_rev]; linarith)
  rw [sub_add_sub_cancel,norm_sub_rev c x] at he
  exact mul_le_mul_of_nonneg_left (he.trans (by gcongr)) (hw j).le

lemma tidal_torque (hm : ∀ i, 0 < m i) (hw : ∀ i, 0 < w i)
    (hd : 0 < d) (hs : ∀ j, d ≤ ‖Q j-c‖) {q : Config ι} (hx : ∀ i, ‖q i-c‖ ≤ d/2) :
    ‖∑ i, m i • spin (q i-c) (field w Q (q i)-field w Q c)‖ ≤
      (22*(∑ j, w j)/d^3) * inertia m (fun i => q i-c) := by
  unfold inertia
  rw [Finset.mul_sum]
  apply (norm_sum_le _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_of_nonneg (hm i).le]
  refine (mul_le_mul_of_nonneg_left ((norm_spin_le _ _).trans
    (mul_le_mul_of_nonneg_left (tidal_field hw hd hs (hx i)) (norm_nonneg _))) (hm i).le).trans_eq ?_
  ring

theorem cluster_torque {q u : ℝ → Config ι} {t M : ℝ} {b : ℝ → Space} {v : Space}
    (hm : ∀ i, 0 < m i) (hw : ∀ j, 0 < w j) (hd : 0 < d)
    (hs : ∀ j, d ≤ ‖Q j-b t‖) (hx : ∀ i, ‖q t i-b t‖ ≤ d/2)
    (hp : ∀ i, HasDerivAt (fun s => q s i) (u t i) t)
    (hu : ∀ i, HasDerivAt (fun s => u s i) (force m (q t) i+field w Q (q t i)) t)
    (hc : HasDerivAt b v t) (hq : moment m (q t) = M • b t)
    (hv : moment m (u t) = M • v) (hM : ∑ i, m i = M) :
    ∃ a, HasDerivAt (fun s => clusterSpin m (q s) (u s) (b s)) a t ∧
      ‖a‖ ≤ (22*(∑ j, w j)/d^3)*inertia m (fun i => q t i-b t) :=
  ⟨_,cluster_deriv (q := q) (u := u) (a := fun i => field w Q (q t i))
    hp hu hc hq hv hM (field w Q (b t)),tidal_torque hm hw hd hs hx⟩

end TruthMines.FiveBody
