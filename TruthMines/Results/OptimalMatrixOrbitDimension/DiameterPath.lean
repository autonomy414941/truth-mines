module

public import TruthMines.Results.OptimalMatrixOrbitDimension.AngularLength

/-! # Rigidity along each great projective circle -/

@[expose] public section

open Filter Real InnerProductGeometry
open scoped Topology RealInnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

noncomputable def diameterPath (g : ℝ → H) (t : ℝ) : H := g (t + π/2) - g t

omit [InnerProductSpace ℝ H] in
theorem diameterPath_step (g : ℝ → H) (t d C : ℝ)
    (h : ∀ s, ‖g s - g (s+d)‖ ≤ C) :
    ‖diameterPath g t - diameterPath g (t+d)‖ ≤ 2*C := by
  have hp : t + d + π/2 = t + π/2 + d := by ring
  unfold diameterPath
  rw [hp, show (g (t+π/2)-g t) - (g (t+π/2+d)-g (t+d)) =
      (g (t+π/2)-g (t+π/2+d)) - (g t-g (t+d)) by abel]
  exact (norm_sub_le _ _).trans (by linarith [h (t+π/2), h t])

omit [InnerProductSpace ℝ H] in
theorem diameterPath_half {g : ℝ → H} (hπ : Function.Periodic g π) (t : ℝ) :
    diameterPath g (t+π/2) = -diameterPath g t := by
  unfold diameterPath
  rw [show t+π/2+π/2=t+π by ring, hπ t]; abel

theorem diameterPath_angle_bound {g : ℝ → H} {e : ℝ} (he : 0 ≤ e)
    (hπ : Function.Periodic g π) (hLip : ∀ t d, 0 ≤ d → ‖g t - g (t+d)‖ ≤ d)
    (hdiam : ∀ t, 1/(1+e) ≤ ‖diameterPath g t‖) (t d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ π/2) :
    2*d - π*e ≤ angle (diameterPath g t) (diameterPath g (t+d)) ∧
      angle (diameterPath g t) (diameterPath g (t+d)) ≤ 2*d + π*e := by
  let q : ℝ := 1/(1+e)
  have hq : 0 < q := by dsimp [q]; positivity
  have divided (s d : ℝ) (hd : 0 ≤ d) :
      angle (diameterPath g s) (diameterPath g (s+d)) ≤ 2*(1+e)*d := by
    let Hq := fun z : ℝ => diameterPath g (q*z)
    have hn : ∀ z, q ≤ ‖Hq z‖ := fun z => hdiam (q*z)
    have hc (z a : ℝ) (ha : 0 ≤ a) : ‖Hq z - Hq (z+a)‖ ≤ 2*q*a := by
      dsimp [Hq]
      rw [mul_add]
      simpa [mul_assoc] using diameterPath_step g (q*z) (q*a) (q*a)
        (fun u => hLip u (q*a) (mul_nonneg hq.le ha))
    have hh := angle_le_of_chords hq Hq hn hc (s/q) (d/q) (div_nonneg hd hq.le)
    dsimp [Hq] at hh
    rw [mul_add, show q*(s/q)=s by field_simp, show q*(d/q)=d by field_simp] at hh
    convert hh using 1; dsimp [q]; field_simp
  have hrem := divided (t+d) (π/2-d) (by linarith)
  rw [show t+d+(π/2-d)=t+π/2 by ring] at hrem
  have ht := angle_le_angle_add_angle (diameterPath g t)
    (diameterPath g (t+d)) (diameterPath g (t+π/2))
  have hne : diameterPath g t ≠ 0 := norm_pos_iff.mp (hq.trans_le (hdiam t))
  rw [diameterPath_half hπ t, angle_self_neg_of_nonzero hne] at ht
  rw [diameterPath_half hπ t] at hrem
  constructor
  · nlinarith [mul_nonneg he hd]
  · nlinarith [divided t d hd, mul_nonneg he (show 0 ≤ π/2 - d by linarith)]

end TruthMines.Results.OptimalMatrixOrbitDimension
