module

public import TruthMines.Results.WeakNullPatchEnergy.Ricci
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-! # Component estimates for the moving physical screen -/

@[expose] public noncomputable section

open MeasureTheory Set Function Metric Filter
open scoped ContDiff Topology

namespace TruthMines.Results.WeakNullPatchEnergy

open Optical Chart

variable {g : Optical} {p : Event} {C H : ℝ} {i j : Plane}

lemma coords (x : Plane) : x = x.1 • ex + x.2 • ey := by ext <;> simp [ex,ey]
lemma angle_coords (x : Plane) : ang x = x.1 • ang ex + x.2 • ang ey := by
  ext <;> simp [ex,ey,ang]

private lemma coeff_bound {a b M : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (x : Plane) :
    |x.1 * a + x.2 * b| ≤ 2 * M * ‖x‖ := by
  have h1 : |x.1| ≤ ‖x‖ := norm_fst_le x
  have h2 : |x.2| ≤ ‖x‖ := norm_snd_le x
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  exact (add_le_add (mul_le_mul h1 ha (abs_nonneg _) (norm_nonneg _))
    (mul_le_mul h2 hb (abs_nonneg _) (norm_nonneg _))).trans_eq (by ring)

lemma axis_Q (hr : g.RegularAt p) (hi : i ∈ ({ex,ey} : Set Plane))
    (hj : j ∈ ({ex,ey} : Set Plane)) : |g.Q p i j| ≤ g.size p := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp only [size, hr.q_symm ey ex] <;>
    linarith [abs_nonneg (g.Q p ex ex),abs_nonneg (g.Q p ex ey),abs_nonneg (g.Q p ey ey)]

lemma axis_gamma (hr : g.RegularAt p) (hg : g.BoundedAt C H p)
    (hi : i ∈ ({ex,ey} : Set Plane)) (hj : j ∈ ({ex,ey} : Set Plane)) :
    |g.γ p i j| ≤ 2 := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
  rcases hi with rfl|rfl <;> rcases hj with rfl|rfl <;>
    simp only [hr.symm ey ex, abs_le] <;>
    constructor <;> linarith [abs_le.mp hg.xx, abs_le.mp hg.xy, abs_le.mp hg.yy]

lemma Q_apply (hr : g.RegularAt p) (hi : i ∈ ({ex,ey} : Set Plane)) (x : Plane) :
    |g.Q p i x| ≤ 2 * g.size p * ‖x‖ := by
  have h := coeff_bound (axis_Q hr hi (show ex ∈ ({ex,ey} : Set Plane) by simp))
    (axis_Q hr hi (show ey ∈ ({ex,ey} : Set Plane) by simp)) x
  rw [Q,angle_coords x]
  simpa only [Q,map_add,map_smul,Prod.snd_add,Prod.smul_snd,smul_eq_mul] using h

lemma gamma_apply (hr : g.RegularAt p) (hg : g.BoundedAt C H p)
    (hi : i ∈ ({ex,ey} : Set Plane)) (x : Plane) :
    |g.γ p x i| ≤ 4 * ‖x‖ := by
  have h := coeff_bound (axis_gamma hr hg hi (show ex ∈ ({ex,ey} : Set Plane) by simp))
    (axis_gamma hr hg hi (show ey ∈ ({ex,ey} : Set Plane) by simp)) x
  rw [hr.symm x i]
  conv_lhs => rw [coords x]
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,show (4:ℝ)=2*2 by norm_num]
  exact h

lemma screen_mixed (hr : g.regular) (hp : p ∈ interior slab)
    (hg : g.BoundedAt C H p) (hc : 1 ≤ C) (hi : i ∈ ({ex,ey} : Set Plane)) :
    ‖g.screen p (g.Γ p (g.L p) (ang i))‖ ≤ 4*C^2 * g.size p + C := by
  let X := g.screen p (g.Γ p (g.L p) (ang i))
  let B := fderiv ℝ g.b p (ang i)
  have hb : ‖B‖ ≤ C := by simpa [B,axis_unit hi] using hg.db i
  let Z := X+B
  have he : g.γ p Z Z = 2*g.a p*g.Q p i Z := by
    change g.γ p (X+B) Z = _
    rw [map_add (g.γ p) X B,add_apply,show g.γ p X Z = _ from raised_Q hr hp i Z, sub_add_cancel]
  have hs := size_nonneg g p
  have hc' := zero_lt_one.trans_le hc
  have ha := hg.apos hc
  have hZ : ‖Z‖ ≤ 4*C^2*g.size p := by
    rcases (norm_nonneg Z).eq_or_lt with hz|hz
    · rw [← hz]
      positivity
    apply le_of_mul_le_mul_right _ hz
    refine ((sq _).symm.le.trans (hg.coercive Z)).trans ?_
    rw [he]
    calc
      _ ≤ C * (2 * g.a p * (2 * g.size p * ‖Z‖)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          ((le_abs_self _).trans (Q_apply (hr _ (interior_subset hp)) hi Z)) (by positivity)) hc'.le
      _ ≤ C * (2 * C * (2 * g.size p * ‖Z‖)) := by gcongr; exact hg.upper
      _ = _ := by ring
  change ‖X‖ ≤ _
  rw [show X = Z - B by unfold Z; abel]
  exact (norm_sub_le _ _).trans (add_le_add hZ hb)

lemma gamma_deriv_bound (hr : g.regular) (hp : p ∈ interior slab)
    (hg : g.BoundedAt C H p) (hc : 1 ≤ C) (hi : i ∈ ({ex,ey} : Set Plane))
    (hj : j ∈ ({ex,ey} : Set Plane)) :
    |fderiv ℝ g.γ p (g.L p) i j| ≤ 8*C * (1 + g.size p) := by
  have h := hr _ (interior_subset hp)
  have hc' := zero_lt_one.trans_le hc
  have ha := hg.apos hc
  have hs := size_nonneg g p
  have h1 : |4 * g.a p * g.Q p i j| ≤ 4*C*g.size p := by
    rw [abs_mul, abs_of_pos (by positivity : 0 < 4 * g.a p)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left hg.upper (by norm_num))
      (axis_Q h hi hj) (abs_nonneg _) (by positivity)
  have h2 (i j : Plane) (hi : i ∈ ({ex,ey} : Set Plane)) (hj : j ∈ ({ex,ey} : Set Plane)) :
      |g.γ p (fderiv ℝ g.b p (ang i)) j| ≤ 4*C := by
    have hh := hg.db i
    rw [axis_unit hi,mul_one] at hh
    exact (gamma_apply h hg hj _).trans (mul_le_mul_of_nonneg_left hh (by norm_num))
  rw [gamma_transport hr hp]
  refine (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans (add_le_add h1 (h2 i j hi hj)))
    (h2 j i hj hi)).trans ?_)
  linarith only [mul_nonneg hc'.le hs]

lemma curvature_lower_order (hr : g.regular) (hl : g.nullIdentities)
    (hp : p ∈ interior slab) (hg : g.BoundedAt C H p) (hc : 1 ≤ C)
    (hi : i ∈ ({ex,ey} : Set Plane)) (hj : j ∈ ({ex,ey} : Set Plane)) :
    |(g.curvature p (g.L p) (ang i) (ang j)).2.2 -
      fderiv ℝ (fun z => g.Q z i j) p (g.L p)| ≤
      (4*C + 8*C^2) * (1 + g.size p ^ 2) := by
  have h := hr _ (interior_subset hp)
  have hs := size_nonneg g p
  have hc' := zero_lt_one.trans_le hc
  rw [tidal_Riccati hr hl hp, sub_right_comm, add_sub_cancel_left,
    h.q_symm _ j]
  have hb := hg.db i
  rw [axis_unit hi, mul_one] at hb
  refine (abs_sub _ _).trans ((add_le_add
    ((Q_apply h hj _).trans (mul_le_mul_of_nonneg_left hb (by positivity)))
    ((Q_apply h hi _).trans (mul_le_mul_of_nonneg_left
      (screen_mixed hr hp hg hc hj) (by positivity)))).trans ?_)
  nlinarith only [sq_nonneg C,
    mul_nonneg hc'.le (show 0 ≤ 1 + g.size p ^ 2 - g.size p by nlinarith [sq_nonneg (g.size p - 1)])]

end TruthMines.Results.WeakNullPatchEnergy
