module

public import TruthMines.Results.OptimalMatrixOrbitDimension.ShellMidpoint

/-! # Stability of all chord lengths on each rank-one projective circle -/

@[expose] public section

open Real InnerProductGeometry NormedSpace
open scoped RealInnerProductSpace

namespace TruthMines.Results.OptimalMatrixOrbitDimension

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PlaneBounds.midpoint_global {g : ℝ → H} {a : ℝ} (p : PlaneBounds g (a^3))
    (ha : 0 < a) (ha' : a ≤ 1/16) (t d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ π/2) :
    ‖midpointSum g t-midpointSum g (t+d)‖ ≤ 13*a := by
  let N : ℕ := ⌈2/a⌉₊
  have hN : 2/a ≤ (N : ℝ) := Nat.le_ceil _
  have hN' : (N : ℝ) < 2/a+1 := Nat.ceil_lt_add_one (by positivity)
  have hpos : 0 < (N : ℝ) := (by positivity : 0 < 2/a).trans_le hN
  let x := d/(N : ℝ)
  have hx : 0 ≤ x := div_nonneg hd hpos.le
  have hxa : x ≤ a := by
    dsimp [x]
    apply (div_le_iff₀ hpos).mpr
    have := (div_le_iff₀ ha).mp hN
    linarith [pi_lt_four]
  have step (n : ℕ) : ‖midpointSum g t-midpointSum g (t+n*x)‖ ≤ n*(6*a^2) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hl := p.midpoint_step ha ha' (t+n*x) x hx hxa
      have ht := norm_sub_le_norm_sub_add_norm_sub (midpointSum g t) (midpointSum g (t+n*x))
        (midpointSum g (t+n*x+x))
      simp only [Nat.cast_succ,add_mul,one_mul,← add_assoc]
      linarith
  have hlast := step N
  have hdN : (N : ℝ)*x = d := by dsimp [x]; field_simp
  rw [hdN] at hlast
  refine hlast.trans ?_
  have ht := (lt_div_iff₀ ha).mp (show (N:ℝ)-1 < 2/a by linarith)
  nlinarith [mul_nonneg ha.le (le_of_lt (show 0 < 2-((N:ℝ)-1)*a by linarith)),
    mul_nonneg ha.le (sub_nonneg.mpr ha')]

private theorem norm_to_unit {x : H} (hx : x ≠ 0) :
    ‖x - normalize x‖ = |‖x‖-1| := by
  calc
    _ = ‖‖x‖ • normalize x - normalize x‖ := by rw [norm_smul_normalize]
    _ = ‖(‖x‖ - 1) • normalize x‖ := by rw [sub_smul, one_smul]
    _ = _ := by rw [norm_smul, Real.norm_eq_abs, norm_normalize_eq_one_iff.mpr hx, mul_one]

private theorem normalized_chord {x y : H} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖normalize x - normalize y‖ = 2*sin (angle x y/2) := by
  have ha : 0 ≤ sin (angle x y/2) := sin_nonneg_of_nonneg_of_le_pi
    (by linarith [angle_nonneg x y]) (by linarith [angle_le_pi x y,pi_pos])
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [polar_chord_sq, norm_normalize_eq_one_iff.mpr hx, norm_normalize_eq_one_iff.mpr hy,
    angle_normalize_left, angle_normalize_right]; ring

theorem PlaneBounds.chord_sq_error {g : ℝ → H} {a : ℝ} (p : PlaneBounds g (a^3))
    (ha : 0 < a) (ha' : a ≤ 1/16) (t d : ℝ) (hd : 0 ≤ d) (hd' : d ≤ π/2) :
    |‖g t - g (t+d)‖^2 - sin d^2| ≤ 128*a := by
  let h := diameterPath g
  have h0 (u : ℝ) : h u ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (p.diameter u))
  have rad (u : ℝ) : ‖h u-normalize (h u)‖ ≤ 12*a^2 := by
    rw [norm_to_unit (h0 u)]
    refine abs_le.mpr ⟨?_,by linarith [p.diameter_size ha ha' u]⟩
    have hq : 1-a^3 ≤ 1/(1+a^3) := by
      apply (le_div_iff₀ (by positivity)).mpr; nlinarith [sq_nonneg (a^3)]
    have hpow := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha')
    have hlow := p.diameter u
    change 1/(1+a^3) ≤ ‖h u‖ at hlow
    nlinarith
  have ha1 := p.sine_error (by positivity) t d hd hd'
  have hmid := p.midpoint_global ha ha' t d hd hd'
  let u := t+d
  have hv := normalized_chord (h0 t) (h0 u)
  have herr : |‖h t-h u‖ - ‖normalize (h t)-normalize (h u)‖| ≤ 24*a^2 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [show (h t-h u)-(normalize (h t)-normalize (h u)) =
        (h t-normalize (h t))-(h u-normalize (h u)) by abel]
    exact (norm_sub_le _ _).trans (by linarith [rad t,rad u])
  have hmid' : |2*‖g t-g u‖ - ‖h u-h t‖| ≤ 13*a := by
    rw [show 2*‖g t-g u‖ = ‖(2:ℝ) • (g t-g u)‖ by rw [norm_smul]; norm_num]
    refine (abs_norm_sub_norm_le _ _).trans ?_
    have he : (2:ℝ) • (g t-g u) - (h u-h t) = midpointSum g t - midpointSum g u := by
      dsimp [h,diameterPath,midpointSum]; rw [two_smul]; abel
    rw [he]; exact hmid
  rw [norm_sub_rev (h u) (h t)] at hmid'
  rw [hv] at herr
  change |sin (angle (h t) (h u)/2)-sin d| ≤ 2*a^3 at ha1
  have hpow := mul_nonneg ha.le (sub_nonneg.mpr ha')
  have hpow' := mul_nonneg (sq_nonneg a) (sub_nonneg.mpr ha')
  have hlen : |‖g t-g u‖ - sin d| ≤ 8*a := abs_le.mpr (by
    constructor <;> nlinarith [(abs_le.mp ha1).1,(abs_le.mp ha1).2,
      (abs_le.mp herr).1,(abs_le.mp herr).2,(abs_le.mp hmid').1,(abs_le.mp hmid').2])
  have hsin := sin_nonneg_of_nonneg_of_le_pi hd (by linarith [pi_pos])
  have size : |‖g t-g u‖+sin d| ≤ 3 := by
    rw [abs_of_nonneg (add_nonneg (norm_nonneg _) hsin)]
    linarith [p.speed t d hd, sin_le_one d, pi_lt_four]
  change |‖g t-g u‖^2 - sin d^2| ≤ 128*a
  calc
    _ = |‖g t-g u‖-sin d| * |‖g t-g u‖+sin d| := by rw [← abs_mul]; congr 1; ring
    _ ≤ (8*a)*3 := mul_le_mul hlen size (abs_nonneg _) (by positivity)
    _ ≤ _ := by linarith

end TruthMines.Results.OptimalMatrixOrbitDimension
