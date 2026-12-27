/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Results.FiveDimDegenerateHawkingRigidity.BackwardRiccatiAnalytic3

@[expose] public noncomputable section

open Set MeasureTheory Filter
open scoped Interval NNReal ContDiff Topology Asymptotics

namespace TruthMines.Results.FiveDimDegenerateHawkingRigidity

namespace BackwardRiccati

/-- True integer rounding for the torus lattice, not a real-frequency
substitute. -/
def roundedMode (N : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) : ℤ := round (N*v i)

theorem roundedMode_error (N : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) :
    |(roundedMode N v i : ℝ)-N*v i| ≤ 1/2 := by
  rw [abs_sub_comm]
  exact abs_sub_round _

theorem roundedMode_dot_error (N : ℝ) (v w : Fin 2 → ℝ) :
    |∑ i, w i*((roundedMode N v i : ℝ)-N*v i)| ≤ (|w 0| + |w 1|)/2 := by
  rw [Fin.sum_univ_two]
  calc
    |w 0 * ((roundedMode N v 0 : ℝ)-N*v 0) +
      w 1 * ((roundedMode N v 1 : ℝ)-N*v 1)|
      ≤ |w 0 * ((roundedMode N v 0 : ℝ)-N*v 0)|+
        |w 1 * ((roundedMode N v 1 : ℝ)-N*v 1)| := abs_add_le _ _
    _ ≤ |w 0| * (1/2)+|w 1| * (1/2) := by
      simp only [abs_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left (roundedMode_error N v 0) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left (roundedMode_error N v 1) (abs_nonneg _))
    _ = _ := by ring

/-- A positive limiting decay profile on the full mode interval, together
with a strict reversal at the switch, gives a single positive overlap width
and uniform margins for both inequalities. -/
theorem profile_gap_neighborhood {L ρ : ℝ} {k : ℝ → ℝ}
    (hL : 0 < L) (hk : Continuous k)
    (hpos : ∀ s ∈ Icc (-L) 0, 0 < k s)
    (hrev : ρ*k (-L) < k 0) :
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      (∀ s ∈ Icc (-L-h) h, c ≤ k s) ∧
      (∀ s ∈ Icc (-h) h, c ≤ k s-ρ*k (s-L)) := by
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn
    (show (Icc (-L) (0:ℝ)).Nonempty from ⟨0, by constructor <;> linarith⟩) hk.continuousOn
  have hxpos := hpos x hx
  let G : ℝ → ℝ := fun s => k s-ρ*k (s-L)
  have hG : Continuous G := hk.sub (continuous_const.mul
    (hk.comp (continuous_id.sub continuous_const)))
  have hG0 : 0 < G 0 := by simpa [G] using sub_pos.mpr hrev
  let c := min (k x/2) (G 0/2)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hcx : c < k x := (min_le_left _ _).trans_lt (by linarith)
  have hcG : c < G 0 := (min_le_right _ _).trans_lt (by linarith)
  have hsubset : Icc (-L) (0:ℝ) ⊆ {s | c < k s} := fun s hs =>
    hcx.trans_le (hmin hs)
  obtain ⟨ε,hε,hthick⟩ := isCompact_Icc.exists_thickening_subset_open
    (isOpen_lt continuous_const hk) hsubset
  obtain ⟨δ,hδ,hδsub⟩ := Metric.mem_nhds_iff.mp
    ((isOpen_lt continuous_const hG).mem_nhds hcG)
  let h := min (min ε δ/2) (L/8)
  have hh : 0 < h := lt_min (by positivity) (by positivity)
  have hmpos : 0 < min ε δ := lt_min hε hδ
  have hε' : h < ε := by
    exact (min_le_left _ _).trans_lt (by linarith [min_le_left ε δ, hmpos])
  have hδ' : h < δ := by
    exact (min_le_left _ _).trans_lt (by linarith [min_le_right ε δ, hmpos])
  refine ⟨h,c,hh,(min_le_right _ _).trans_lt (by linarith),hc,?_,?_⟩
  · intro s hs
    apply le_of_lt
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    by_cases hs₁ : s < -L
    · refine ⟨-L, ⟨le_rfl, by linarith⟩,?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith [hs.1,hε']
    · by_cases hs₂ : 0 < s
      · refine ⟨0, ⟨by linarith, le_rfl⟩,?_⟩
        rw [Real.dist_eq, sub_zero, abs_of_pos hs₂]
        exact hs.2.trans_lt hε'
      · exact ⟨s,⟨le_of_not_gt hs₁,le_of_not_gt hs₂⟩,by simpa using hε⟩
  · intro s hs
    apply le_of_lt
    apply hδsub
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (abs_le.mpr hs).trans_lt hδ'

/-- Supercritical profile: the negative-time endpoint and the strict
decay-rate reversal suffice, since the radicand is positive throughout
the closed underlying mode interval. -/
theorem supercritical_profile_gap {q β L ρ : ℝ} (_hq : 0 < q) (hL : 0 < L)
    (hleft : 0 < q-β^2*(1-Real.exp (-L))^2)
    (hrev : ρ*Real.sqrt (q-β^2*(1-Real.exp (-L))^2) < Real.sqrt q) :
    let k : ℝ → ℝ := fun s => Real.sqrt (q-β^2*(1-Real.exp s)^2)
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      (∀ s ∈ Icc (-L-h) h, c ≤ k s) ∧
      (∀ s ∈ Icc (-h) h, c ≤ k s-ρ*k (s-L)) := by
  intro k
  have hk : Continuous k := Real.continuous_sqrt.comp
    (continuous_const.sub (continuous_const.mul
      ((continuous_const.sub Real.continuous_exp).pow 2)))
  apply profile_gap_neighborhood hL hk
  · intro s hs
    have h1 : 0 ≤ 1-Real.exp s := by
      have := Real.exp_le_exp.mpr hs.2
      rw [Real.exp_zero] at this
      linarith
    have h2 : 1-Real.exp s ≤ 1-Real.exp (-L) :=
      sub_le_sub_left (Real.exp_le_exp.mpr hs.1) _
    have hp : (1-Real.exp s)^2 ≤ (1-Real.exp (-L))^2 :=
      pow_le_pow_left₀ h1 h2 2
    have hmul := mul_le_mul_of_nonneg_left hp (sq_nonneg β)
    exact Real.sqrt_pos.2 (by linarith)
  · simpa [k] using hrev

/-- Explicit critical limiting profile. The effective frequency ratio after
the square-root degeneracy is 8/√2. Choosing C=33/8 gives endpoint gaps
k(-log 2)=√2/4 and k(0)=5/2, so the reversal margin is exactly 1/2. -/
theorem critical_profile_gap :
    let L := Real.log 2
    let ρ := 8/Real.sqrt 2
    let k : ℝ → ℝ := fun s => Real.sqrt (2*((33/8:ℝ)*Real.exp s-Real.exp (-s)))
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      (∀ s ∈ Icc (-L-h) h, c ≤ k s) ∧
      (∀ s ∈ Icc (-h) h, c ≤ k s-ρ*k (s-L)) := by
  intro L ρ k
  have hL : 0 < L := Real.log_pos (by norm_num)
  have he : Real.exp L = 2 := Real.exp_log (by norm_num)
  have he' : Real.exp (-L) = 1/2 := by rw [Real.exp_neg, he, one_div]
  have hk : Continuous k := Real.continuous_sqrt.comp
    (continuous_const.mul ((continuous_const.mul Real.continuous_exp).sub
      (Real.continuous_exp.comp continuous_id.neg)))
  apply profile_gap_neighborhood hL hk
  · intro s hs
    have hs₁ := Real.exp_le_exp.mpr hs.1
    have hs₂ : Real.exp (-s) ≤ Real.exp L := Real.exp_le_exp.mpr (by linarith [hs.1])
    rw [he'] at hs₁
    rw [he] at hs₂
    exact Real.sqrt_pos.2 (by linarith)
  · have h0 : k 0 = 5/2 := by
      have hp : 0 ≤ (25/4:ℝ) := by norm_num
      dsimp [k]
      simp only [Real.exp_zero, neg_zero]
      have heq : 2*((33/8:ℝ)*1-1)=25/4 := by norm_num
      rw [heq]
      have hsq := Real.sq_sqrt hp
      nlinarith [Real.sqrt_nonneg (25/4:ℝ)]
    have h1 : k (-L) = Real.sqrt 2/4 := by
      dsimp [k]
      rw [neg_neg,he,he']
      have heq : 2*((33/8:ℝ)*(1/2)-2)=1/8 := by norm_num
      rw [heq]
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/8),
        Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg (1/8:ℝ),
        Real.sqrt_nonneg 2]
    rw [h0,h1]
    dsimp [ρ]
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.2 (by norm_num)
    field_simp [hne]
    nlinarith [Real.sqrt_pos.2 (by norm_num : (0:ℝ) < 2)]

/-- Explicit two-dimensional Euclidean dot product for the mode lattice. -/
def dot2 (x y : Fin 2 → ℝ) : ℝ := x 0 * y 0 + x 1 * y 1

/-- The integer center is shifted in the nonzero stationary direction. -/
def shiftedCenter (Ω e : Fin 2 → ℝ) (η : ℝ) : Fin 2 → ℝ :=
  fun i => e i - η*Ω i/dot2 Ω Ω

theorem dot_shiftedCenter (Ω e : Fin 2 → ℝ) (η : ℝ)
    (hΩ : dot2 Ω Ω ≠ 0) (hoc : dot2 Ω e = 0) :
    dot2 Ω (shiftedCenter Ω e η) = -η := by
  dsimp [dot2, shiftedCenter] at *
  generalize hW : Ω 0*Ω 0+Ω 1*Ω 1 = W at hΩ ⊢
  field_simp [hΩ]
  linear_combination W*hoc-η*hW

theorem shiftedCenter_square (Ω e : Fin 2 → ℝ) (η : ℝ)
    (hΩ : dot2 Ω Ω ≠ 0) (hoc : dot2 Ω e = 0) :
    dot2 (shiftedCenter Ω e η) (shiftedCenter Ω e η) =
      dot2 e e + η^2/dot2 Ω Ω := by
  dsimp [dot2, shiftedCenter] at *
  generalize hW : Ω 0*Ω 0+Ω 1*Ω 1 = W at hΩ ⊢
  field_simp [hΩ]
  linear_combination -2*η*W*hoc+η^2*hW

/-- The normalized genuine lattice center is accurate to a half integer
in each coordinate. -/
def normalizedRounded (N : ℝ) (v : Fin 2 → ℝ) (i : Fin 2) : ℝ :=
  (roundedMode N v i : ℝ)/N

theorem normalizedRounded_error {N : ℝ} (hN : 0 < N) (v : Fin 2 → ℝ) (i : Fin 2) :
    |normalizedRounded N v i-v i| ≤ 1/(2*N) := by
  have hEq : normalizedRounded N v i-v i =
    ((roundedMode N v i : ℝ)-N*v i)/N := by
    dsimp [normalizedRounded]
    field_simp [hN.ne']
  rw [hEq, abs_div, abs_of_pos hN]
  exact (div_le_div_iff_of_pos_right hN).2 (roundedMode_error N v i) |>.trans_eq (by ring)

theorem normalizedRounded_dot_error {N : ℝ} (hN : 0 < N) (v w : Fin 2 → ℝ) :
    |dot2 w (normalizedRounded N v)-dot2 w v| ≤ (|w 0| + |w 1|)/(2*N) := by
  have hEq : dot2 w (normalizedRounded N v)-dot2 w v =
      (∑ i, w i*((roundedMode N v i : ℝ)-N*v i))/N := by
    simp only [dot2, normalizedRounded, Fin.sum_univ_two]
    field_simp [hN.ne']
    ring
  rw [hEq, abs_div, abs_of_pos hN]
  exact (div_le_div_iff_of_pos_right hN).2 (roundedMode_dot_error N v w) |>.trans_eq (by ring)

/-- Quantitative cancellation of the fast stationary frequency for true
rounded lattice modes, uniformly for any radial frequency E and any drift
vector b. -/
theorem rounded_phase_error {N : ℝ} (hN : 0 < N)
    (Ω e b : Fin 2 → ℝ) (η E : ℝ) (hΩ : dot2 Ω Ω ≠ 0) (hoc : dot2 Ω e = 0) :
    let w : Fin 2 → ℝ := fun i => E*Ω i+b i
    |dot2 w (normalizedRounded N (shiftedCenter Ω e η)) -
      (dot2 b e - η*(E+dot2 b Ω/dot2 Ω Ω))|
      ≤ (|w 0| + |w 1|)/(2*N) := by
  intro w
  have hEq : dot2 w (shiftedCenter Ω e η) =
      dot2 b e - η*(E+dot2 b Ω/dot2 Ω Ω) := by
    dsimp [dot2,shiftedCenter,w] at *
    generalize hW : Ω 0*Ω 0+Ω 1*Ω 1 = W at hΩ ⊢
    field_simp [hΩ]
    linear_combination E*W*hoc-E*η*hW
  rw [← hEq]
  exact normalizedRounded_dot_error hN _ _

/-- The actual normalized quadratic symbol is close to its shifted center.
This bound is uniform in the direction and uses the genuine lattice
rounding, including critical small transverse scales. -/
theorem normalizedRounded_quadratic_error {N : ℝ} (hN : 0 < N) (v : Fin 2 → ℝ) :
    |dot2 (normalizedRounded N v) (normalizedRounded N v)-dot2 v v|
      ≤ (2*|v 0|+2*|v 1|+2*(1/(2*N)))/(2*N) := by
  have hp : 0 ≤ 1/(2*N) := by positivity
  have hterm (i : Fin 2) :
      |(normalizedRounded N v i)^2-(v i)^2| ≤
        (1/(2*N))*(2*|v i|+1/(2*N)) := by
    rw [show (normalizedRounded N v i)^2-(v i)^2 =
      (normalizedRounded N v i-v i)*(normalizedRounded N v i+v i) by ring,abs_mul]
    apply mul_le_mul (normalizedRounded_error hN v i) _ (abs_nonneg _) hp
    have h := abs_add_le (normalizedRounded N v i-v i) (2*v i)
    rw [show normalizedRounded N v i-v i+2*v i = normalizedRounded N v i+v i by ring,
      abs_mul, abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at h
    linarith [normalizedRounded_error hN v i]
  rw [show dot2 (normalizedRounded N v) (normalizedRounded N v)-dot2 v v =
      ((normalizedRounded N v 0)^2-(v 0)^2)+((normalizedRounded N v 1)^2-(v 1)^2) by
        simp [dot2]; ring]
  exact (abs_add_le _ _).trans ((add_le_add (hterm 0) (hterm 1)).trans_eq (by ring))

/-- Algebraic separation of the critical normalized squared decay gap.
The first order perturbation is A and the error terms contain one extra
power of r or a rounding error; no cancellation of the leading positive
quantity has been assumed. -/
theorem critical_gap_expansion {r A E F : ℝ} (hr : r ≠ 0) :
    ((1+F)-(1-r*A+E)^2)/r =
      2*A-r*A^2+(F-2*(1-r*A)*E-E^2)/r := by
  field_simp [hr]
  ring

/-- Uniform convergence of a genuine squared gap on a domain where the
limiting square root has a strictly positive lower bound. -/
theorem positive_sqrt_uniform_limit {J : Set ℝ} {R : ℝ → ℝ} {Rₙ : ℕ → ℝ → ℝ}
    {c : ℝ} (hc : 0 < c) (hR : ∀ s ∈ J, c ≤ Real.sqrt (R s))
    (hlim : TendstoUniformlyOn Rₙ R atTop J) :
    (∀ᶠ n in atTop, ∀ s ∈ J, 0 < Rₙ n s) ∧
    TendstoUniformlyOn (fun n s => Real.sqrt (Rₙ n s)) (fun s => Real.sqrt (R s)) atTop J := by
  have hRpos (s : ℝ) (hs : s ∈ J) : 0 < R s :=
    Real.sqrt_pos.mp (hc.trans_le (hR s hs))
  have hRsq (s : ℝ) (hs : s ∈ J) : c^2 ≤ R s := by
    have h := pow_le_pow_left₀ hc.le (hR s hs) 2
    rwa [Real.sq_sqrt (hRpos s hs).le] at h
  have he := Metric.tendstoUniformlyOn_iff.mp hlim (c^2/2) (by positivity)
  have he' : ∀ᶠ n in atTop, ∀ s ∈ J, 0 < Rₙ n s := he.mono fun n hn s hs => by
    have h := hn s hs
    rw [Real.dist_eq] at h
    have h' := (abs_lt.mp h).2
    nlinarith [hRsq s hs]
  refine ⟨he', Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  have heps := Metric.tendstoUniformlyOn_iff.mp hlim (ε*c) (mul_pos hε hc)
  filter_upwards [he', heps] with n hn hn'
  intro s hs
  have h_err := hn' s hs
  rw [Real.dist_eq] at h_err ⊢
  have hq : Real.sqrt (R s)^2 = R s := Real.sq_sqrt (hRpos s hs).le
  have hq' : Real.sqrt (Rₙ n s)^2 = Rₙ n s := Real.sq_sqrt (hn s hs).le
  have hc' : c ≤ Real.sqrt (R s)+Real.sqrt (Rₙ n s) :=
    (hR s hs).trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have heq : |Real.sqrt (R s)-Real.sqrt (Rₙ n s)| *
      (Real.sqrt (R s)+Real.sqrt (Rₙ n s)) = |R s-Rₙ n s| := by
    rw [← abs_of_nonneg (show 0 ≤ Real.sqrt (R s)+Real.sqrt (Rₙ n s) by positivity),
      ← abs_mul]
    congr 1
    linear_combination hq-hq'
  have hmul : |Real.sqrt (R s)-Real.sqrt (Rₙ n s)| * c ≤ |R s-Rₙ n s| :=
    (mul_le_mul_of_nonneg_left hc' (abs_nonneg _)).trans_eq heq
  exact (mul_lt_mul_iff_of_pos_right hc).mp (hmul.trans_lt h_err)

/-- A uniform normalized limiting gap implies actual positive mode gaps
on all late slabs and a strict decay-rate reversal on every overlap.
The scale recurrence is exact; neither an irrationality assumption nor a
fixed low-frequency truncation is used. -/
theorem actual_mode_gap_of_uniform_limit {L h c ρ : ℝ} {k : ℝ → ℝ}
    {K : ℕ → ℝ → ℝ} {S : ℕ → ℝ}
    (hL : 0 < L) (_hh : 0 < h) (hc : 0 < c) (hρ : 0 < ρ)
    (hS : ∀ n, 0 < S n) (hSrec : ∀ n, S (n+1) = ρ*S n)
    (hprofile : ∀ s ∈ Icc (-L-h) h, c ≤ k s)
    (hrev : ∀ s ∈ Icc (-h) h, c ≤ k s-ρ*k (s-L))
    (hlim : TendstoUniformlyOn (fun n s => K n s/S n) k atTop (Icc (-L-h) h)) :
    ∀ᶠ n in atTop,
      (∀ s ∈ Icc (-L-h) h, (c/2)*S n ≤ K n s) ∧
      (∀ s ∈ Icc (-h) h, (c/2)*S n ≤ K n s-K (n+1) (s-L)) := by
  let ε : ℝ := c/(2*(1+ρ))
  have hε : 0 < ε := by dsimp [ε]; positivity
  have hεc : ε*(1+ρ) = c/2 := by dsimp [ε]; field_simp [show 1+ρ ≠ 0 by positivity]
  have hεhalf : ε ≤ c/2 := by nlinarith [mul_nonneg hε.le hρ.le]
  have he := Metric.tendstoUniformlyOn_iff.mp hlim ε hε
  have hsucc : ∀ᶠ n in atTop, ∀ s ∈ Icc (-L-h) h, dist (k s) (K (n+1) s/S (n+1)) < ε := by
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    exact eventually_atTop.2 ⟨N,fun n hn => hN (n+1) (by omega)⟩
  filter_upwards [he,hsucc] with n hn hns
  have hposS := hS n
  have hposS' := hS (n+1)
  have hlow (s : ℝ) (hs : s ∈ Icc (-L-h) h) : k s-ε ≤ K n s/S n := by
    have h' := hn s hs
    rw [Real.dist_eq] at h'
    linarith [(abs_lt.mp h').2]
  constructor
  · intro s hs
    apply (le_div_iff₀ hposS).mp
    linarith [hlow s hs,hprofile s hs]
  · intro s hs
    have hJ : s ∈ Icc (-L-h) h := ⟨by linarith [hs.1],hs.2⟩
    have hJ' : s-L ∈ Icc (-L-h) h := ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hu := hns (s-L) hJ'
    rw [Real.dist_eq] at hu
    have hUpper : K (n+1) (s-L)/S (n+1) ≤ k (s-L)+ε := by
      linarith [(abs_lt.mp hu).1]
    have h₁ := (le_div_iff₀ hposS).mp (hlow s hJ)
    have h₂ := (div_le_iff₀ hposS').mp hUpper
    rw [hSrec n] at h₂
    have h3 : c/2 ≤ (k s-ε)-ρ*(k (s-L)+ε) := by nlinarith [hrev s hs]
    have h4 := mul_le_mul_of_nonneg_right h3 hposS.le
    nlinarith


/-- Explicit uniform error estimate for the critical first-order squared gap. -/
theorem critical_gap_error_bound {r A E F X Y Z : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) (hX : 0 ≤ X) (_hY : 0 ≤ Y) (hZ : 0 ≤ Z)
    (hA : |A| ≤ X) (hE : |E| ≤ Y*r^2) (hF : |F| ≤ Z*r^3) :
    |((1+F)-(1-r*A+E)^2)/r-2*A| ≤
      (X^2+Z+2*(1+X)*Y+Y^2)*r := by
  have hA2 : A^2 ≤ X^2 := by
    rw [← sq_abs A]
    exact pow_le_pow_left₀ (abs_nonneg _) hA 2
  have hE2 : E^2 ≤ (Y*r^2)^2 := by
    rw [← sq_abs E]
    exact pow_le_pow_left₀ (abs_nonneg _) hE 2
  have hXr : |1-r*A| ≤ 1+X := by
    have h := norm_sub_le (1:ℝ) (r*A)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_one,
      abs_mul, abs_of_pos hr] at h
    exact h.trans (add_le_add le_rfl ((mul_le_mul_of_nonneg_left hA hr.le).trans
      (mul_le_of_le_one_left hX hr1)))
  have hterm : |F-2*(1-r*A)*E-E^2| ≤ |F|+2*|1-r*A| *|E|+E^2 := by
    calc
      |F-2*(1-r*A)*E-E^2| ≤ |F-2*(1-r*A)*E| + |E^2| := by
        simpa only [Real.norm_eq_abs] using norm_sub_le (F-2*(1-r*A)*E) (E^2)
      _ ≤ |F| + |2*(1-r*A)*E| + |E^2| := by
        exact add_le_add (by simpa only [Real.norm_eq_abs] using norm_sub_le F (2*(1-r*A)*E)) le_rfl
      _ = _ := by rw [abs_mul,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
        abs_of_nonneg (sq_nonneg E)]
  rw [critical_gap_expansion hr.ne',
    show 2*A-r*A^2+(F-2*(1-r*A)*E-E^2)/r-2*A =
      -(r*A^2)+(F-2*(1-r*A)*E-E^2)/r by ring]
  calc
    |-(r*A^2)+(F-2*(1-r*A)*E-E^2)/r|
      ≤ |-(r*A^2)| + |(F-2*(1-r*A)*E-E^2)/r| := abs_add_le _ _
    _ ≤ r*X^2+(Z*r^3+2*(1+X)*(Y*r^2)+(Y*r^2)^2)/r := by
      rw [abs_neg,abs_mul,abs_of_pos hr,abs_of_nonneg (sq_nonneg A),abs_div,abs_of_pos hr]
      apply add_le_add (mul_le_mul_of_nonneg_left hA2 hr.le)
      apply (div_le_div_iff_of_pos_right hr).2
      apply hterm.trans
      exact add_le_add (add_le_add hF (by gcongr)) hE2
    _ = X^2*r+Z*r^2+2*(1+X)*Y*r+Y^2*r^3 := by field_simp [hr.ne']; ring
    _ ≤ (X^2+Z+2*(1+X)*Y+Y^2)*r := by
      have hp2 : r^2 ≤ r := by nlinarith
      have hp3 : r^3 ≤ r := by
        calc
          r^3 = r*r^2 := by ring
          _ ≤ r := mul_le_of_le_one_right hr.le (by nlinarith)
      have h₂ := mul_le_mul_of_nonneg_left hp2 hZ
      have h₃ := mul_le_mul_of_nonneg_left hp3 (sq_nonneg Y)
      linarith

private theorem dot2_smul_left (r : ℝ) (v w : Fin 2 → ℝ) :
    dot2 (fun i => r*v i) w = r*dot2 v w := by simp only [dot2]; ring

private theorem dot2_comm (v w : Fin 2 → ℝ) :
    dot2 v w = dot2 w v := by simp only [dot2]; ring

/-- The critical mode's frequency and quadratic symbol after normalization
by N = r⁻³. The angular b-vector is (1+r exp(-s))e/|e|² and
the stationary part is exp(s)Ω/r, so the underlying smooth horizon
model has twist ratio exactly one. -/
def critNormalizedDrift (Ω e : Fin 2 → ℝ) (r s : ℝ) : ℝ :=
  dot2 (fun i => Real.exp s/r*Ω i + ((1+r*Real.exp (-s))/dot2 e e)*e i)
    (normalizedRounded (1/r^3) (shiftedCenter Ω e ((33/8:ℝ)*r^2)))

def critNormalizedQuad (Ω e : Fin 2 → ℝ) (r : ℝ) : ℝ :=
  let v := normalizedRounded (1/r^3) (shiftedCenter Ω e ((33/8:ℝ)*r^2))
  dot2 v v/dot2 e e

/-- Quantitative control of the critical mode profile on any fixed bounded
offset interval. The genuine rounded mode leaves an O(r) error in the
rescaled squared gap. -/
theorem critical_mode_gap_quantitative
    (Ω e : Fin 2 → ℝ) (l u : ℝ)
    (ho : 0 < dot2 Ω Ω) (he : 0 < dot2 e e) (hoc : dot2 Ω e = 0) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ r ∈ Ioc (0:ℝ) 1, ∀ s ∈ Icc l u,
      |(critNormalizedQuad Ω e r-(critNormalizedDrift Ω e r s)^2)/r -
        2*((33/8:ℝ)*Real.exp s-Real.exp (-s))| ≤ B*r := by
  let O := |Ω 0| + |Ω 1|
  let P := |e 0| + |e 1|
  let C : ℝ := 33/8
  let V := P+C*O/dot2 Ω Ω
  let X := C*Real.exp u+Real.exp (-l)
  let Y := (Real.exp u*O+(1+Real.exp (-l))*P/dot2 e e)/2
  let Z := (V+1/2+C^2/dot2 Ω Ω)/dot2 e e
  have hC : 0 < C := by norm_num [C]
  have hO : 0 ≤ O := by positivity
  have hP : 0 ≤ P := by positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hX : 0 ≤ X := by dsimp [X]; positivity
  have hY : 0 ≤ Y := by dsimp [Y]; positivity
  have hZ : 0 ≤ Z := by dsimp [Z]; positivity
  refine ⟨X^2+Z+2*(1+X)*Y+Y^2,by positivity,?_⟩
  intro r hr s hs
  have hrp := hr.1
  have hr1 := hr.2
  let N := 1/r^3
  let η := C*r^2
  let A := C*Real.exp s-Real.exp (-s)
  let E := critNormalizedDrift Ω e r s-(1-r*A)
  let F := critNormalizedQuad Ω e r-1
  have hN : 0 < N := by dsimp [N]; positivity
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hr2 : r^2 ≤ 1 := pow_le_one₀ hrp.le hr1
  have hr3 : r^3 ≤ 1 := pow_le_one₀ hrp.le hr1
  have hr32 : r^3 ≤ r^2 := by
    rw [show r^3=r*r^2 by ring]
    exact mul_le_of_le_one_left (by positivity) hr1
  have hr43 : r^4 ≤ r^3 := by
    rw [show r^4=r*r^3 by ring]
    exact mul_le_of_le_one_left (by positivity) hr1
  have hNinv : 1/(2*N) = r^3/2 := by dsimp [N]; field_simp [hrp.ne']
  have hηC : η ≤ C := mul_le_of_le_one_right hC.le hr2
  have hes := Real.exp_le_exp.mpr hs.2
  have hens : Real.exp (-s) ≤ Real.exp (-l) :=
    Real.exp_le_exp.mpr (by linarith [hs.1])
  have hA : |A| ≤ X := by
    dsimp [A,X]
    have h := norm_sub_le (C*Real.exp s) (Real.exp (-s))
    simp only [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),
      abs_of_pos (mul_pos hC (Real.exp_pos _))] at h
    exact h.trans (by gcongr)
  have hE : |E| ≤ Y*r^2 := by
    let b : Fin 2 → ℝ := fun i => ((1+r*Real.exp (-s))/dot2 e e)*e i
    let w : Fin 2 → ℝ := fun i => Real.exp s/r*Ω i+b i
    have hb₁ : dot2 b e = 1+r*Real.exp (-s) := by
      change dot2 (fun i => ((1+r*Real.exp (-s))/dot2 e e)*e i) e = _
      rw [dot2_smul_left,div_mul_cancel₀ _ he.ne']
    have hb₂ : dot2 b Ω = 0 := by
      change dot2 (fun i => ((1+r*Real.exp (-s))/dot2 e e)*e i) Ω = _
      rw [dot2_smul_left,dot2_comm e Ω,hoc,mul_zero]
    have hq := rounded_phase_error hN Ω e b η (Real.exp s/r) ho.ne' hoc
    dsimp only at hq
    change |critNormalizedDrift Ω e r s -
      (dot2 b e - η*(Real.exp s/r + dot2 b Ω/dot2 Ω Ω))| ≤ (|w 0| + |w 1|)/(2*N) at hq
    rw [hb₁,hb₂,zero_div,add_zero] at hq
    have hcenter : 1+r*Real.exp (-s)-η*(Real.exp s/r) = 1-r*A := by
      dsimp [η,A]; field_simp [hrp.ne']; ring
    rw [hcenter] at hq
    have hwb (i : Fin 2) :
      |w i| ≤ (Real.exp u/r)*|Ω i|+((1+Real.exp (-l))/dot2 e e)*|e i| := by
      dsimp [w,b]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ Real.exp s/r),
        abs_of_nonneg (by positivity : 0 ≤ (1+r*Real.exp (-s))/dot2 e e)]
      gcongr
      exact (mul_le_of_le_one_left (Real.exp_pos _).le hr1).trans hens
    have hsum : |w 0| + |w 1| ≤ Real.exp u/r*O+((1+Real.exp (-l))/dot2 e e)*P := by
      dsimp [O,P]; linarith [hwb 0,hwb 1]
    change |E| ≤ Y*r^2
    calc
      |E| ≤ (|w 0| + |w 1|)/(2*N) := hq
      _ ≤ (Real.exp u/r*O+((1+Real.exp (-l))/dot2 e e)*P)/(2*N) :=
        (div_le_div_iff_of_pos_right (by positivity)).2 hsum
      _ = (Real.exp u*O*r^2+((1+Real.exp (-l))/dot2 e e)*P*r^3)/2 := by
        dsimp [N]; field_simp [hrp.ne']
      _ ≤ Y*r^2 := by
        have hh := mul_le_mul_of_nonneg_left hr32
          (show 0 ≤ ((1+Real.exp (-l))/dot2 e e)*P by positivity)
        calc
          _ ≤ (Real.exp u*O*r^2+((1+Real.exp (-l))/dot2 e e)*P*r^2)/2 := by linarith
          _ = Y*r^2 := by dsimp [Y]; ring
  have hF : |F| ≤ Z*r^3 := by
    let v := shiftedCenter Ω e η
    let w := normalizedRounded N v
    have hvb (i : Fin 2) : |v i| ≤ |e i|+(C/dot2 Ω Ω)*|Ω i| := by
      dsimp [v,shiftedCenter]
      have h := norm_sub_le (e i) (η*Ω i/dot2 Ω Ω)
      rw [Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_mul,
        abs_of_nonneg hη,abs_of_pos ho] at h
      exact h.trans (by
        have hh := mul_le_mul_of_nonneg_right hηC (abs_nonneg (Ω i))
        have hh' := (div_le_div_iff_of_pos_right ho).2 hh
        linarith [show C*|Ω i|/dot2 Ω Ω=(C/dot2 Ω Ω)*|Ω i| by ring])
    have hVsum : |v 0| + |v 1| ≤ V := by
      calc
        _ ≤ (|e 0|+(C/dot2 Ω Ω)*|Ω 0|)+(|e 1|+(C/dot2 Ω Ω)*|Ω 1|) :=
          add_le_add (hvb 0) (hvb 1)
        _ = V := by dsimp [V,P,O]; ring
    have hw := normalizedRounded_quadratic_error hN v
    change |dot2 w w-dot2 v v| ≤ (2*|v 0|+2*|v 1|+2*(1/(2*N)))/(2*N) at hw
    have hwb : |dot2 w w-dot2 v v| ≤ (V+1/2)*r^3 := by
      rw [div_eq_mul_one_div,hNinv] at hw
      have hterm : 2*|v 0|+2*|v 1|+2*(r^3/2) ≤ 2*V+1 := by linarith
      exact hw.trans ((mul_le_mul_of_nonneg_right hterm (by positivity)).trans_eq (by ring))
    have hvq := shiftedCenter_square Ω e η ho.ne' hoc
    change dot2 v v = dot2 e e + η^2/dot2 Ω Ω at hvq
    have hηr : η^2 ≤ C^2*r^3 := by
      rw [show η^2=C^2*r^4 by dsimp [η]; ring]
      exact mul_le_mul_of_nonneg_left hr43 (sq_nonneg C)
    have hFeq : F=(dot2 w w-dot2 v v+η^2/dot2 Ω Ω)/dot2 e e := by
      change dot2 w w/dot2 e e-1 = _
      rw [hvq]
      field_simp [he.ne']
      ring
    rw [hFeq,abs_div,abs_of_pos he]
    have hden : Z*r^3 = ((V+1/2+C^2/dot2 Ω Ω)*r^3)/dot2 e e := by dsimp [Z]; ring
    rw [hden]
    refine (div_le_div_iff_of_pos_right he).mpr ?_
    calc
      |dot2 w w-dot2 v v+η^2/dot2 Ω Ω| ≤ |dot2 w w-dot2 v v| + |η^2/dot2 Ω Ω| :=
        abs_add_le _ _
      _ ≤ (V+1/2)*r^3+C^2*r^3/dot2 Ω Ω := by
        rw [abs_of_nonneg (by positivity : 0≤η^2/dot2 Ω Ω)]
        exact add_le_add hwb ((div_le_div_iff_of_pos_right ho).2 hηr)
      _ = (V+1/2+C^2/dot2 Ω Ω)*r^3 := by ring
  have hb := critical_gap_error_bound hrp hr1 hX hY hZ hA hE hF
  convert hb using 2; dsimp [E,F,A,C]; ring


/-- The explicit critical radial scale and its (large) gap scale. -/
def criticalRadialScale (n : ℕ) : ℝ := (1/2:ℝ)^n

def criticalGapScale (n : ℕ) : ℝ :=
  Real.sqrt (criticalRadialScale n)/(criticalRadialScale n)^3

def criticalRadicand (Ω e : Fin 2 → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  let r := criticalRadialScale n
  (critNormalizedQuad Ω e r-(critNormalizedDrift Ω e r s)^2)/r

theorem criticalRadialScale_mem (n : ℕ) : criticalRadialScale n ∈ Ioc (0:ℝ) 1 :=
  ⟨by unfold criticalRadialScale; positivity,
    pow_le_one₀ (by norm_num) (by norm_num)⟩

theorem criticalGapScale_pos (n : ℕ) : 0 < criticalGapScale n := by
  unfold criticalGapScale
  exact div_pos (Real.sqrt_pos.2 (criticalRadialScale_mem n).1)
    (pow_pos (criticalRadialScale_mem n).1 3)

theorem criticalGapScale_succ (n : ℕ) :
    criticalGapScale (n+1) = (8/Real.sqrt 2)*criticalGapScale n := by
  have h : criticalRadialScale (n+1) = criticalRadialScale n/2 := by
    simp [criticalRadialScale,pow_succ,div_eq_mul_inv]
  unfold criticalGapScale
  rw [h,Real.sqrt_div (criticalRadialScale_mem n).1.le]
  field_simp [(criticalRadialScale_mem n).1.ne',Real.sqrt_ne_zero'.2 (by norm_num : (0:ℝ)<2)]
  ring

theorem criticalRadicand_uniform (Ω e : Fin 2 → ℝ) (l u : ℝ)
    (ho : 0 < dot2 Ω Ω) (he : 0 < dot2 e e) (hoc : dot2 Ω e = 0) :
    TendstoUniformlyOn (criticalRadicand Ω e)
      (fun s => 2*((33/8:ℝ)*Real.exp s-Real.exp (-s))) atTop (Icc l u) := by
  obtain ⟨B,hB,hbound⟩ := critical_mode_gap_quantitative Ω e l u ho he hoc
  have hlim : Tendsto (fun n : ℕ => B*criticalRadialScale n) atTop (𝓝 0) := by
    simpa [criticalRadialScale] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2)
        (by norm_num : (1/2:ℝ)<1)).const_mul B
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  have heps := hlim.eventually_lt_const hε
  filter_upwards [heps] with n hn
  intro s hs
  rw [Real.dist_eq,abs_sub_comm]
  exact (hbound _ (criticalRadialScale_mem n) s hs).trans_lt hn

/-- Eventual true critical gaps and reversal, with all lattice frequencies
rounded and all estimates on the entire moving mode interval. -/
theorem critical_gap_eventually (Ω e : Fin 2 → ℝ)
    (ho : 0 < dot2 Ω Ω) (he : 0 < dot2 e e) (hoc : dot2 Ω e = 0) :
    let L := Real.log 2
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      ∀ᶠ n in atTop,
        (∀ s ∈ Icc (-L-h) h, 0 < criticalRadicand Ω e n s ∧
          (c/2)*criticalGapScale n ≤
            criticalGapScale n*Real.sqrt (criticalRadicand Ω e n s)) ∧
        (∀ s ∈ Icc (-h) h, (c/2)*criticalGapScale n ≤
          criticalGapScale n*Real.sqrt (criticalRadicand Ω e n s)-
          criticalGapScale (n+1)*Real.sqrt (criticalRadicand Ω e (n+1) (s-L))) := by
  intro L
  obtain ⟨h,c,hh,hhL,hc,hgap,hrev⟩ := critical_profile_gap
  obtain ⟨hpos,huniform⟩ := positive_sqrt_uniform_limit hc hgap
    (criticalRadicand_uniform Ω e (-L-h) h ho he hoc)
  let K : ℕ → ℝ → ℝ := fun n s =>
    criticalGapScale n*Real.sqrt (criticalRadicand Ω e n s)
  have hlim : TendstoUniformlyOn (fun n s => K n s/criticalGapScale n)
      (fun s => Real.sqrt (2*((33/8:ℝ)*Real.exp s-Real.exp (-s)))) atTop (Icc (-L-h) h) := by
    simp only [K]
    simp_rw [mul_comm (criticalGapScale _) (Real.sqrt _),
      mul_div_cancel_right₀ _ (criticalGapScale_pos _).ne']
    exact huniform
  have hL : 0 < L := Real.log_pos (by norm_num)
  have hρ : 0 < 8/Real.sqrt 2 := by positivity
  have hActual := actual_mode_gap_of_uniform_limit hL hh hc hρ criticalGapScale_pos
    criticalGapScale_succ hgap hrev hlim
  refine ⟨h,c,hh,hhL,hc,?_⟩
  filter_upwards [hpos,hActual] with n hn hn'
  exact ⟨fun s hs => ⟨hn s hs,hn'.1 s hs⟩,hn'.2⟩


/-- The stationary angular vector and its exact perpendicular in the genuine
two-generator integer lattice coordinates. -/
def omegaPair (Ω₁ Ω₂ : ℝ) : Fin 2 → ℝ := ![Ω₁,Ω₂]

def perpendicularPair (Ω₁ Ω₂ : ℝ) : Fin 2 → ℝ := ![-Ω₂,Ω₁]

private theorem omega_sq_pos {Ω₁ Ω₂ : ℝ} (h : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    0 < Ω₁^2+Ω₂^2 := by
  rcases h with h|h
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg Ω₂]
  · nlinarith [sq_pos_of_ne_zero h,sq_nonneg Ω₁]

theorem omegaPair_pos {Ω₁ Ω₂ : ℝ} (h : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    0 < dot2 (omegaPair Ω₁ Ω₂) (omegaPair Ω₁ Ω₂) := by
  simpa [dot2,omegaPair,pow_two] using omega_sq_pos h

theorem perpendicularPair_pos {Ω₁ Ω₂ : ℝ} (h : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    0 < dot2 (perpendicularPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) := by
  have hp := omega_sq_pos h
  simp [dot2,perpendicularPair]
  nlinarith

theorem pair_orthogonal (Ω₁ Ω₂ : ℝ) :
    dot2 (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)=0 := by
  simp [dot2,omegaPair,perpendicularPair]; ring

/-- Actual critical member of the frozen scalar model class, for every
nonzero stationary angular pair. The lower-order coefficient is chosen to
cancel the cylinder first-order radial drift. -/
def criticalModel3 (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    DegenerateHorizonModelOpData where
  r₀ := 1
  Ω₁ := Ω₁
  Ω₂ := Ω₂
  a := fun _ => 1
  c₀ := fun _ => 1
  b₁ := fun r => ((1+r)/(Ω₁^2+Ω₂^2))*(-Ω₂)
  b₂ := fun r => ((1+r)/(Ω₁^2+Ω₂^2))*Ω₁
  γInv := fun _ => Matrix.diagonal (fun _ => 1/(Ω₁^2+Ω₂^2))
  hr₀ := by norm_num
  nonzero_Ω := hΩ
  smooth_a := contDiffOn_const
  smooth_c₀ := contDiffOn_const
  smooth_b₁ := (((contDiff_const.add contDiff_id).div_const _).mul contDiff_const).contDiffOn
  smooth_b₂ := (((contDiff_const.add contDiff_id).div_const _).mul contDiff_const).contDiffOn
  smooth_γInv := fun _ _ => contDiffOn_const
  a_pos := by norm_num
  γInv_symm := fun _ _ => Matrix.isSymm_diagonal _
  γInv_pos := by
    intro v hv
    norm_num [Fin.sum_univ_two]
    have hp := omega_sq_pos hv
    have hΩp := omega_sq_pos hΩ
    have h := div_pos hp hΩp
    convert h using 1
    ring

theorem criticalModel3_twist (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    (criticalModel3 Ω₁ Ω₂ hΩ).twistRatioSq=1 := by
  have h := omega_sq_pos hΩ
  unfold DegenerateHorizonModelOpData.twistRatioSq
  norm_num [criticalModel3]
  have h₂ : (Ω₁^2+Ω₂^2)⁻¹*Ω₂^2+(Ω₁^2+Ω₂^2)⁻¹*Ω₁^2=1 := by
    field_simp [h.ne']
    ring
  have h₁ : (Ω₁^2+Ω₂^2)⁻¹*Ω₂*Ω₂+(Ω₁^2+Ω₂^2)⁻¹*Ω₁*Ω₁ = 1 := by
    convert h₂ using 1
    ring
  rw [h₁,h₂]
  norm_num

def criticalTime (n : ℕ) : ℝ := -Real.log (criticalRadialScale n)

def criticalFrequency (n : ℕ) : ℝ := 1/(criticalRadialScale n)^3

def criticalMode (Ω₁ Ω₂ : ℝ) (n : ℕ) : Fin 2 → ℤ :=
  roundedMode (criticalFrequency n)
    (shiftedCenter (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)
      ((33/8:ℝ)*(criticalRadialScale n)^2))

theorem criticalTime_succ (n : ℕ) :
    criticalTime (n+1)=criticalTime n+Real.log 2 := by
  have h : criticalRadialScale (n+1)=criticalRadialScale n/2 := by
    simp [criticalRadialScale,pow_succ,div_eq_mul_inv]
  unfold criticalTime
  rw [h,Real.log_div (criticalRadialScale_mem n).1.ne' (by norm_num)]
  ring

theorem criticalTime_exp (n : ℕ) (s : ℝ) :
    Real.exp (criticalTime n+s)=Real.exp s/criticalRadialScale n := by
  rw [Real.exp_add,criticalTime,Real.exp_neg,Real.exp_log (criticalRadialScale_mem n).1]
  ring

theorem criticalTime_exp_neg (n : ℕ) (s : ℝ) :
    Real.exp (-(criticalTime n+s))=criticalRadialScale n*Real.exp (-s) := by
  rw [neg_add,Real.exp_add,criticalTime,neg_neg,Real.exp_log (criticalRadialScale_mem n).1]

theorem criticalModel3_normalized_drift (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0)
    (n : ℕ) (s : ℝ) :
    (criticalModel3 Ω₁ Ω₂ hΩ).cylDrift (criticalMode Ω₁ Ω₂ n 0) (criticalMode Ω₁ Ω₂ n 1)
        (criticalTime n+s)/criticalFrequency n =
      critNormalizedDrift (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)
        (criticalRadialScale n) s := by
  have hDen : dot2 (perpendicularPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)=Ω₁^2+Ω₂^2 := by
    simp [dot2,perpendicularPair]; ring
  unfold DegenerateHorizonModelOpData.cylDrift critNormalizedDrift
  rw [criticalTime_exp,criticalTime_exp_neg,hDen]
  simp [criticalModel3,dot2,normalizedRounded,omegaPair,perpendicularPair,
    criticalMode,criticalFrequency]
  ring

theorem criticalModel3_normalized_quad (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0)
    (n : ℕ) (s : ℝ) :
    (criticalModel3 Ω₁ Ω₂ hΩ).cylQuad (criticalMode Ω₁ Ω₂ n 0) (criticalMode Ω₁ Ω₂ n 1)
        (criticalTime n+s)/(criticalFrequency n)^2 =
      critNormalizedQuad (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)
        (criticalRadialScale n) := by
  have hDen : dot2 (perpendicularPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂)=Ω₁^2+Ω₂^2 := by
    simp [dot2,perpendicularPair]; ring
  unfold DegenerateHorizonModelOpData.cylQuad critNormalizedQuad
  rw [hDen]
  norm_num [criticalModel3,dot2,normalizedRounded,omegaPair,perpendicularPair,
    criticalMode,criticalFrequency,Fin.sum_univ_two]
  ring

/-- The exact positive-imaginary-frequency gap for a native cylindrical mode. -/
def nativeGap (M : DegenerateHorizonModelOpData) (m : Fin 2 → ℤ) (t : ℝ) : ℝ :=
  Real.sqrt (M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2)

theorem criticalMode_native_radicand (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0)
    (n : ℕ) (s : ℝ) :
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    let m := criticalMode Ω₁ Ω₂ n
    let t := criticalTime n+s
    M.cylQuad (m 0) (m 1) t-(M.cylDrift (m 0) (m 1) t)^2 =
      (criticalFrequency n)^2*criticalRadialScale n*
        criticalRadicand (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) n s := by
  intro M m t
  have hn : 0 < criticalFrequency n := by
    unfold criticalFrequency
    positivity [criticalRadialScale_mem n |>.1]
  have hD := (div_eq_iff hn.ne').mp (criticalModel3_normalized_drift Ω₁ Ω₂ hΩ n s)
  have hQ := (div_eq_iff (pow_ne_zero 2 hn.ne')).mp (criticalModel3_normalized_quad Ω₁ Ω₂ hΩ n s)
  change M.cylDrift (m 0) (m 1) t = _ at hD
  change M.cylQuad (m 0) (m 1) t = _ at hQ
  rw [hD,hQ]
  unfold criticalRadicand
  field_simp [(criticalRadialScale_mem n).1.ne']

theorem criticalMode_native_gap (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0)
    (n : ℕ) (s : ℝ) :
    nativeGap (criticalModel3 Ω₁ Ω₂ hΩ) (criticalMode Ω₁ Ω₂ n) (criticalTime n+s) =
      criticalGapScale n*
        Real.sqrt (criticalRadicand (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) n s) := by
  have hr := (criticalRadialScale_mem n).1
  have hf : 0 ≤ criticalFrequency n := by unfold criticalFrequency; positivity
  rw [nativeGap,criticalMode_native_radicand,Real.sqrt_mul (by positivity : 0 ≤
    criticalFrequency n ^ 2*criticalRadialScale n),Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq hf]
  unfold criticalGapScale criticalFrequency
  ring

/-- Every nonzero stationary two-vector has a genuine critical scalar model
whose rounded integer modes exhibit positive real gap and strict rate reversal
on the entire moving intervals (not merely in the continuous-frequency limit). -/
theorem criticalModel_native_gap_eventually (Ω₁ Ω₂ : ℝ) (hΩ : Ω₁ ≠ 0 ∨ Ω₂ ≠ 0) :
    let L := Real.log 2
    let M := criticalModel3 Ω₁ Ω₂ hΩ
    ∃ h c : ℝ, 0 < h ∧ h < L/4 ∧ 0 < c ∧
      ∀ᶠ n in atTop,
        (∀ s ∈ Icc (-L-h) h, (c/2)*criticalGapScale n ≤
          nativeGap M (criticalMode Ω₁ Ω₂ n) (criticalTime n+s)) ∧
        (∀ s ∈ Icc (-h) h, (c/2)*criticalGapScale n ≤
          nativeGap M (criticalMode Ω₁ Ω₂ n) (criticalTime n+s)-
          nativeGap M (criticalMode Ω₁ Ω₂ (n+1)) (criticalTime n+s)) := by
  intro L M
  have hp := omega_sq_pos hΩ
  have hO : 0 < dot2 (omegaPair Ω₁ Ω₂) (omegaPair Ω₁ Ω₂) := by
    simpa [dot2,omegaPair,pow_two] using hp
  have he : 0 < dot2 (perpendicularPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) := by
    simp [dot2,perpendicularPair]
    nlinarith
  obtain ⟨h,c,hh,hhL,hc,hgap⟩ := critical_gap_eventually
    (omegaPair Ω₁ Ω₂) (perpendicularPair Ω₁ Ω₂) hO he (pair_orthogonal Ω₁ Ω₂)
  refine ⟨h,c,hh,hhL,hc,?_⟩
  filter_upwards [hgap] with n hn
  constructor
  · intro s hs
    rw [show M=criticalModel3 Ω₁ Ω₂ hΩ from rfl,criticalMode_native_gap]
    exact (hn.1 s hs).2
  · intro s hs
    have heq : criticalTime n+s=criticalTime (n+1)+(s-L) := by
      rw [criticalTime_succ]
      dsimp [L]
      ring
    rw [show M=criticalModel3 Ω₁ Ω₂ hΩ from rfl,criticalMode_native_gap,heq,
      criticalMode_native_gap]
    exact hn.2 s hs

end BackwardRiccati

end TruthMines.Results.FiveDimDegenerateHawkingRigidity
