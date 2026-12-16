module

public import TruthMines.AnisotropicTrappedSurfaces.PolarReductionAndKLRDeformation
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Unified `C²(S²)` Spherical Cap-Liouville Profile

This module constructs the exact closed-form `C²` axisymmetric cap-Liouville profile
`capBarrierProfile σ u_in u_out : ℝ → ℝ` on `(-1/2, 5/2)` by gluing:
1. the exact spherical cap-Liouville logarithm
   `(σ + 2) log(2 - u) - 2 log(2 - (1 + λ) u)` on `(-1/2, u_in]`,
2. the exact quadratic-`F` linear-ramp antiderivative on `[u_in, u_out]`, and
3. the harmonic-shift tail `h(u_out) + σ log(u / u_out)` on `[u_out, 5/2)`,
via the unique positive quadratic matching root `w = capRootW σ u_in u_out ∈ (0, 2 - u_in)`.

Both the single-cap optimal `ε⁴` barrier and the `n`-cap `ε^{2 + 2/n}` super- and sub-barriers
instantiate this single `C²(S²)` profile.
-/

@[expose] public section

namespace TruthMines.AnisotropicTrappedSurfaces

/-- Half-linear coefficient `b_half = u_in (2 - u_in) - (u_out - u_in)` in the `C²` matching
quadratic for `w = 2 - (1 + λ) u_in`. -/
def capBHalf (u_in u_out : ℝ) : ℝ :=
  u_in * (2 - u_in) - (u_out - u_in)

/-- Closed-form positive root `w ∈ (0, 2 - u_in)` of the `C²` flux-matching quadratic
`(σ + 2) u_in w² - 2 b_half w - 2 (u_out - u_in) (2 - u_in) = 0`. -/
noncomputable def capRootW (σ u_in u_out : ℝ) : ℝ :=
  let b := capBHalf u_in u_out
  let L := u_out - u_in
  (b + Real.sqrt (b ^ 2 + 2 * (σ + 2) * u_in * L * (2 - u_in))) / ((σ + 2) * u_in)

/-- Concentration parameter `λ = (2 - u_in - w) / u_in > 0` of the cap-Liouville core. -/
noncomputable def capLambda (σ u_in u_out : ℝ) : ℝ :=
  (2 - u_in - capRootW σ u_in u_out) / u_in

lemma capDisc_pos {σ u_in u_out : ℝ} (hσ : 0 < σ) (hu_in : 0 < u_in)
    (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    0 < (capBHalf u_in u_out) ^ 2 + 2 * (σ + 2) * u_in * (u_out - u_in) * (2 - u_in) := by
  have h1 : 0 < 2 * (σ + 2) * u_in * (u_out - u_in) * (2 - u_in) := by
    have : 0 < u_out - u_in := by linarith
    have : 0 < 2 - u_in := by linarith
    positivity
  nlinarith [sq_nonneg (capBHalf u_in u_out)]

lemma capRootW_quad {σ u_in u_out : ℝ} (hσ : 0 < σ) (hu_in : 0 < u_in)
    (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    (σ + 2) * u_in * (capRootW σ u_in u_out) ^ 2 -
      2 * capBHalf u_in u_out * capRootW σ u_in u_out -
      2 * (u_out - u_in) * (2 - u_in) = 0 := by
  unfold capRootW
  set b := capBHalf u_in u_out
  set L := u_out - u_in
  set D := b ^ 2 + 2 * (σ + 2) * u_in * L * (2 - u_in)
  have hD : 0 ≤ D := le_of_lt (capDisc_pos hσ hu_in hu_lt hu_out)
  have hsq : Real.sqrt D ^ 2 = D := Real.sq_sqrt hD
  have hden : (σ + 2) * u_in ≠ 0 := by positivity
  field_simp [hden]
  nlinarith [hsq]

lemma two_mul_div_lt_capRootW {σ u_in u_out : ℝ} (hσ : 0 < σ) (hu_in : 0 < u_in)
    (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    2 * (2 - u_in) / (σ + 2) < capRootW σ u_in u_out := by
  unfold capRootW
  set b := capBHalf u_in u_out
  set L := u_out - u_in
  set D := b ^ 2 + 2 * (σ + 2) * u_in * L * (2 - u_in)
  have hden : 0 < (σ + 2) * u_in := by positivity
  have hσ2 : 0 < σ + 2 := by linarith
  rw [div_lt_div_iff₀ hσ2 hden]
  have htarget : 2 * (2 - u_in) * ((σ + 2) * u_in) =
      (σ + 2) * (b + (u_in * (2 - u_in) + L)) := by
    simp only [b, L, capBHalf]; ring
  rw [htarget]
  suffices hlt : u_in * (2 - u_in) + L < Real.sqrt D by nlinarith
  have hpos : 0 < u_in * (2 - u_in) + L := by
    have : 0 < 2 - u_in := by linarith
    have : 0 < L := by simp [L]; linarith
    positivity
  have hsq_lt : (u_in * (2 - u_in) + L) ^ 2 < D := by
    have hdiff : D - (u_in * (2 - u_in) + L) ^ 2 =
        2 * σ * u_in * L * (2 - u_in) := by
      simp only [D, b, L, capBHalf]; ring
    have : 0 < 2 * σ * u_in * L * (2 - u_in) := by
      have : 0 < 2 - u_in := by linarith
      have : 0 < L := by simp [L]; linarith
      positivity
    linarith
  exact (Real.lt_sqrt (le_of_lt hpos)).mpr hsq_lt

lemma capRootW_pos {σ u_in u_out : ℝ} (hσ : 0 < σ) (hu_in : 0 < u_in)
    (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    0 < capRootW σ u_in u_out := by
  have h0 : 0 < 2 * (2 - u_in) / (σ + 2) := by
    have : 0 < 2 - u_in := by linarith
    positivity
  exact lt_trans h0 (two_mul_div_lt_capRootW hσ hu_in hu_lt hu_out)

lemma capRootW_lt_two_sub {σ u_in u_out : ℝ} (hσ : 0 < σ) (hu_in : 0 < u_in)
    (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    capRootW σ u_in u_out < 2 - u_in := by
  unfold capRootW
  set b := capBHalf u_in u_out
  set L := u_out - u_in
  set D := b ^ 2 + 2 * (σ + 2) * u_in * L * (2 - u_in)
  have hden : 0 < (σ + 2) * u_in := by positivity
  rw [div_lt_iff₀ hden]
  have hpos : 0 < (2 - u_in) * ((σ + 2) * u_in) - b := by
    have : (2 - u_in) * ((σ + 2) * u_in) - b =
        (σ + 1) * u_in * (2 - u_in) + L := by
      simp only [b, L, capBHalf]; ring
    rw [this]
    have : 0 < 2 - u_in := by linarith
    have : 0 < L := by simp [L]; linarith
    positivity
  suffices hlt : Real.sqrt D < (2 - u_in) * ((σ + 2) * u_in) - b by linarith
  have hD : 0 ≤ D := le_of_lt (capDisc_pos hσ hu_in hu_lt hu_out)
  rw [Real.sqrt_lt' hpos]
  have hdiff : ((2 - u_in) * ((σ + 2) * u_in) - b) ^ 2 - D =
      (σ + 2) * σ * u_in ^ 2 * (2 - u_in) ^ 2 := by
    simp only [D, b, L, capBHalf]; ring
  have : 0 < (σ + 2) * σ * u_in ^ 2 * (2 - u_in) ^ 2 := by
    have : 0 < 2 - u_in := by linarith
    positivity
  linarith

lemma capRootW_lt_rational {σ u_in u_out : ℝ} (hσ : 0 < σ) (hu_in : 0 < u_in)
    (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hb : 0 < capBHalf u_in u_out) :
    capRootW σ u_in u_out <
      2 * capBHalf u_in u_out / ((σ + 2) * u_in) +
        (u_out - u_in) * (2 - u_in) / capBHalf u_in u_out := by
  unfold capRootW
  set b := capBHalf u_in u_out
  set L := u_out - u_in
  set D := b ^ 2 + 2 * (σ + 2) * u_in * L * (2 - u_in)
  have hden : 0 < (σ + 2) * u_in := by positivity
  have hstep : Real.sqrt D < b + (σ + 2) * u_in * L * (2 - u_in) / b := by
    have hpos : 0 < b + (σ + 2) * u_in * L * (2 - u_in) / b := by
      have : 0 < 2 - u_in := by linarith
      have : 0 < L := by simp [L]; linarith
      positivity
    rw [Real.sqrt_lt' hpos]
    have hbnz : b ≠ 0 := ne_of_gt hb
    have hdiff : (b + (σ + 2) * u_in * L * (2 - u_in) / b) ^ 2 - D =
        ((σ + 2) * u_in * L * (2 - u_in) / b) ^ 2 := by
      simp only [D]
      field_simp [hbnz]
      ring
    have hsq_pos : 0 < ((σ + 2) * u_in * L * (2 - u_in) / b) ^ 2 := by
      have : 0 < 2 - u_in := by linarith
      have : 0 < L := by simp [L]; linarith
      positivity
    linarith
  have heq : (b + (b + (σ + 2) * u_in * L * (2 - u_in) / b)) / ((σ + 2) * u_in) =
      2 * b / ((σ + 2) * u_in) + L * (2 - u_in) / b := by
    have h1 : (σ + 2) * u_in ≠ 0 := ne_of_gt hden
    have h2 : b ≠ 0 := ne_of_gt hb
    field_simp [h1, h2]
    ring
  rw [← heq]
  exact div_lt_div_of_pos_right (by linarith) hden

lemma capRootW_lt_four_div {σ u_in u_out : ℝ} (hσ : 0 < σ) (hu_in : 0 < u_in)
    (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hL4 : (u_out - u_in) * (4 + σ * u_in) < 4 * (2 - u_in) ^ 2) :
    capRootW σ u_in u_out < 4 * (2 - u_in) / (4 + σ * u_in) := by
  unfold capRootW
  set b := capBHalf u_in u_out
  set L := u_out - u_in
  set D := b ^ 2 + 2 * (σ + 2) * u_in * L * (2 - u_in)
  have hden : 0 < (σ + 2) * u_in := by positivity
  have h4s : 0 < 4 + σ * u_in := by positivity
  rw [div_lt_div_iff₀ hden h4s]
  have hpos : 0 < 4 * (2 - u_in) * ((σ + 2) * u_in) - b * (4 + σ * u_in) := by
    have heq : 4 * (2 - u_in) * ((σ + 2) * u_in) - b * (4 + σ * u_in) =
        u_in * (2 - u_in) * (4 + σ * (4 - u_in)) + L * (4 + σ * u_in) := by
      simp only [b, L, capBHalf]; ring
    rw [heq]
    have : 0 < 2 - u_in := by linarith
    have : 0 < 4 - u_in := by linarith
    have : 0 < L := by simp [L]; linarith
    positivity
  suffices hlt : Real.sqrt D * (4 + σ * u_in) <
      4 * (2 - u_in) * ((σ + 2) * u_in) - b * (4 + σ * u_in) by linarith
  have hmul_sqrt : Real.sqrt D * (4 + σ * u_in) = Real.sqrt (D * (4 + σ * u_in) ^ 2) := by
    rw [Real.sqrt_mul (le_of_lt (capDisc_pos hσ hu_in hu_lt hu_out)),
      Real.sqrt_sq (le_of_lt h4s)]
  rw [hmul_sqrt, Real.sqrt_lt' hpos]
  have hdiff : (4 * (2 - u_in) * ((σ + 2) * u_in) - b * (4 + σ * u_in)) ^ 2 -
      D * (4 + σ * u_in) ^ 2 =
      2 * (σ + 2) * σ * u_in ^ 2 * (2 - u_in) *
        (4 * (2 - u_in) ^ 2 - L * (4 + σ * u_in)) := by
    simp only [D, b, L, capBHalf]; ring
  have : 0 < 2 * (σ + 2) * σ * u_in ^ 2 * (2 - u_in) *
      (4 * (2 - u_in) ^ 2 - L * (4 + σ * u_in)) := by
    have : 0 < 2 - u_in := by linarith
    have : 0 < 4 * (2 - u_in) ^ 2 - L * (4 + σ * u_in) := by simp [L]; linarith
    positivity
  linarith

lemma capLambda_pos {σ u_in u_out : ℝ} (hσ : 0 < σ) (hu_in : 0 < u_in)
    (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    0 < capLambda σ u_in u_out := by
  unfold capLambda
  have hw := capRootW_lt_two_sub hσ hu_in hu_lt hu_out
  exact div_pos (by linarith) hu_in

lemma two_sub_one_add_capLambda_mul_eq {σ u_in u_out : ℝ} (hu_in : 0 < u_in) :
    2 - (1 + capLambda σ u_in u_out) * u_in = capRootW σ u_in u_out := by
  unfold capLambda
  have hne : u_in ≠ 0 := ne_of_gt hu_in
  field_simp [hne]
  ring

/-! ## Three-Piece Elementary `C²` Profile and Its Exact First and Second Derivatives -/

/-- Quadratic flux `F_mid(u)` on `[u_in, u_out]` with linear derivative from `F'_cap(u_in)` to `-σ`. -/
noncomputable def capFluxMid (σ u_in u_out u : ℝ) : ℝ :=
  let w := capRootW σ u_in u_out
  let L := u_out - u_in
  let F0 := 4 * (2 - u_in) / w - (4 + σ * u_in)
  let Fp0 := 8 * capLambda σ u_in u_out / w ^ 2 - σ
  F0 + Fp0 * (u - u_in) + (-σ - Fp0) * (u - u_in) ^ 2 / (2 * L)

/-- Elementary partial-fraction antiderivative `∫_{u_in}^u F_mid(s) / (s (2 - s)) ds`. -/
noncomputable def capRampAntideriv (σ u_in u_out u : ℝ) : ℝ :=
  let w := capRootW σ u_in u_out
  let L := u_out - u_in
  let F0 := 4 * (2 - u_in) / w - (4 + σ * u_in)
  let Fp0 := 8 * capLambda σ u_in u_out / w ^ 2 - σ
  let a2 := (-σ - Fp0) / (2 * L)
  let c2 := a2
  let c1 := Fp0 - 2 * a2 * u_in
  let c0 := F0 - Fp0 * u_in + a2 * u_in ^ 2;
  (-c2) * (u - u_in) + (c0 / 2) * Real.log (u / u_in) -
    ((c0 + 2 * c1 + 4 * c2) / 2) * Real.log ((2 - u) / (2 - u_in))

/-- Unified globally `C²` profile `h(u)` on `(-1/2, 5/2)`. -/
noncomputable def capBarrierProfile (σ u_in u_out u : ℝ) : ℝ :=
  let lam := capLambda σ u_in u_out
  let h_in := (σ + 2) * Real.log (2 - u_in) - 2 * Real.log (capRootW σ u_in u_out)
  if u ≤ u_in then
    (σ + 2) * Real.log (2 - u) - 2 * Real.log (2 - (1 + lam) * u)
  else if u ≤ u_out then
    h_in + capRampAntideriv σ u_in u_out u
  else
    h_in + capRampAntideriv σ u_in u_out u_out + σ * Real.log (u / u_out)

/-- Exact first derivative `h'(u)` on `(-1/2, 5/2)`. -/
noncomputable def capBarrierDeriv1 (σ u_in u_out u : ℝ) : ℝ :=
  let lam := capLambda σ u_in u_out
  if u ≤ u_in then
    -(σ + 2) / (2 - u) + 2 * (1 + lam) / (2 - (1 + lam) * u)
  else if u ≤ u_out then
    capFluxMid σ u_in u_out u / (u * (2 - u))
  else
    σ / u

/-- Exact second derivative `h''(u)` on `(-1/2, 5/2)`. -/
noncomputable def capBarrierDeriv2 (σ u_in u_out u : ℝ) : ℝ :=
  let lam := capLambda σ u_in u_out
  let w := capRootW σ u_in u_out
  let L := u_out - u_in
  let Fp0 := 8 * lam / w ^ 2 - σ
  if u ≤ u_in then
    -(σ + 2) / (2 - u) ^ 2 + 2 * (1 + lam) ^ 2 / (2 - (1 + lam) * u) ^ 2
  else if u ≤ u_out then
    let Fp := Fp0 + (-σ - Fp0) * (u - u_in) / L
    (Fp - (2 - 2 * u) * (capFluxMid σ u_in u_out u / (u * (2 - u)))) / (u * (2 - u))
  else
    -σ / u ^ 2

lemma two_sub_one_add_capLambda_pos {σ u_in u_out u : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hu : u ≤ u_in) :
    0 < 2 - (1 + capLambda σ u_in u_out) * u := by
  have hlpos := capLambda_pos hσ hu_in hu_lt hu_out
  have hwpos := capRootW_pos hσ hu_in hu_lt hu_out
  have heq := two_sub_one_add_capLambda_mul_eq (σ := σ) (u_out := u_out) hu_in
  nlinarith

lemma capFluxMid_u_out {σ u_in u_out : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    capFluxMid σ u_in u_out u_out = σ * (2 - u_out) := by
  have hw_ne : capRootW σ u_in u_out ≠ 0 := ne_of_gt (capRootW_pos hσ hu_in hu_lt hu_out)
  have huin_ne : u_in ≠ 0 := ne_of_gt hu_in
  have hL_ne : u_out - u_in ≠ 0 := by linarith
  have hquad := capRootW_quad hσ hu_in hu_lt hu_out
  unfold capBHalf at hquad
  unfold capFluxMid capLambda
  dsimp only
  have hzero :
      (4 * (2 - u_in) / capRootW σ u_in u_out - (4 + σ * u_in) +
        (8 * ((2 - u_in - capRootW σ u_in u_out) / u_in) / capRootW σ u_in u_out ^ 2 - σ) *
          (u_out - u_in) +
        (-σ - (8 * ((2 - u_in - capRootW σ u_in u_out) / u_in) / capRootW σ u_in u_out ^ 2 - σ)) *
          (u_out - u_in) ^ 2 / (2 * (u_out - u_in)) -
        σ * (2 - u_out)) * (u_in * capRootW σ u_in u_out ^ 2) = 0 := by
    field_simp [hw_ne, huin_ne, hL_ne]
    nlinarith [hquad]
  exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_right (by positivity))

lemma hasDerivAt_if_le_glue (f g f' g' : ℝ → ℝ) {a x : ℝ}
    (hfg : f a = g a) (hf'g' : f' a = g' a)
    (hf : x ≤ a → HasDerivAt f (f' x) x)
    (hg : a ≤ x → HasDerivAt g (g' x) x) :
    HasDerivAt (fun u => if u ≤ a then f u else g u)
      (if x ≤ a then f' x else g' x) x := by
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · have hle : x ≤ a := le_of_lt hlt
    simp only [hle, ite_true]
    refine (hf hle).congr_of_eventuallyEq ?_
    filter_upwards [gt_mem_nhds hlt] with u hu
    simp [le_of_lt hu]
  · simp only [le_refl, ite_true]
    rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
    refine HasDerivWithinAt.union ?_ ?_
    · refine (hf le_rfl).hasDerivWithinAt.congr (fun u hu => ?_) (by simp)
      simp [Set.mem_Iic.mp hu]
    · have hg' : HasDerivWithinAt g (f' x) (Set.Ici x) x := by
        rw [hf'g']; exact (hg le_rfl).hasDerivWithinAt
      refine hg'.congr (fun u hu => ?_) (by simp [hfg])
      by_cases hux : u ≤ x
      · have : u = x := le_antisymm hux (Set.mem_Ici.mp hu)
        subst this; simp [hfg]
      · simp [hux]
  · have hnot : ¬ x ≤ a := not_le.mpr hgt
    simp only [hnot, ite_false]
    refine (hg (le_of_lt hgt)).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds hgt] with u hu
    have : ¬ u ≤ a := not_le.mpr hu
    simp [this]

lemma hasDerivAt_capRampAntideriv {σ u_in u_out u : ℝ}
    (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hu0 : 0 < u) (hu2 : u < 2) :
    HasDerivAt (capRampAntideriv σ u_in u_out)
      (capFluxMid σ u_in u_out u / (u * (2 - u))) u := by
  unfold capRampAntideriv capFluxMid
  set w := capRootW σ u_in u_out
  set L := u_out - u_in
  set F0 := 4 * (2 - u_in) / w - (4 + σ * u_in)
  set Fp0 := 8 * capLambda σ u_in u_out / w ^ 2 - σ
  set a2 := (-σ - Fp0) / (2 * L)
  set c2 := a2
  set c1 := Fp0 - 2 * a2 * u_in
  set c0 := F0 - Fp0 * u_in + a2 * u_in ^ 2
  have hu_ne : u ≠ 0 := ne_of_gt hu0
  have huin_ne : u_in ≠ 0 := ne_of_gt hu_in
  have h2u_ne : 2 - u ≠ 0 := by linarith
  have h2uin_ne : 2 - u_in ≠ 0 := by linarith
  have hL_ne : L ≠ 0 := by simp [L]; linarith
  have hd1 : HasDerivAt (fun s => (-c2) * (s - u_in)) (-c2) u := by
    simpa using ((hasDerivAt_id u).sub_const u_in).const_mul (-c2)
  have hd2 : HasDerivAt (fun s => (c0 / 2) * Real.log (s / u_in))
      ((c0 / 2) * (1 / u)) u := by
    have hq : HasDerivAt (fun s => s / u_in) (1 / u_in) u := by
      simpa [div_eq_mul_inv] using (hasDerivAt_id u).div_const u_in
    have hl := (hq.log (div_ne_zero hu_ne huin_ne)).const_mul (c0 / 2)
    exact hl.congr_deriv (by field_simp [hu_ne, huin_ne])
  have hd3 : HasDerivAt (fun s => ((c0 + 2 * c1 + 4 * c2) / 2) * Real.log ((2 - s) / (2 - u_in)))
      (((c0 + 2 * c1 + 4 * c2) / 2) * (-1 / (2 - u))) u := by
    have hq : HasDerivAt (fun s => (2 - s) / (2 - u_in)) (-1 / (2 - u_in)) u := by
      simpa [neg_div] using ((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).div_const (2 - u_in)
    have hl := (hq.log (div_ne_zero h2u_ne h2uin_ne)).const_mul ((c0 + 2 * c1 + 4 * c2) / 2)
    exact hl.congr_deriv (by field_simp [h2u_ne, h2uin_ne])
  have htot : HasDerivAt (capRampAntideriv σ u_in u_out)
      (-c2 + (c0 / 2) * (1 / u) - ((c0 + 2 * c1 + 4 * c2) / 2) * (-1 / (2 - u))) u := by
    exact (hd1.add hd2).sub hd3
  refine htot.congr_deriv ?_
  dsimp only [c0, c1, c2, a2, F0, Fp0, L, w]
  field_simp [hu_ne, h2u_ne, hL_ne]
  ring

lemma hasDerivAt_capBarrierProfile {σ u_in u_out u : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2)) :
    HasDerivAt (capBarrierProfile σ u_in u_out) (capBarrierDeriv1 σ u_in u_out u) u := by
  set lam := capLambda σ u_in u_out
  set w := capRootW σ u_in u_out
  set h_in := (σ + 2) * Real.log (2 - u_in) - 2 * Real.log w
  set g_mid : ℝ → ℝ := fun s =>
    if s ≤ u_out then h_in + capRampAntideriv σ u_in u_out s
    else h_in + capRampAntideriv σ u_in u_out u_out + σ * Real.log (s / u_out)
  set gp_mid : ℝ → ℝ := fun s =>
    if s ≤ u_out then capFluxMid σ u_in u_out s / (s * (2 - s)) else σ / s
  have hw_eq : 2 - (1 + lam) * u_in = w :=
    two_sub_one_add_capLambda_mul_eq hu_in
  have hw_ne : w ≠ 0 := ne_of_gt (capRootW_pos hσ hu_in hu_lt hu_out)
  have huin_ne : u_in ≠ 0 := ne_of_gt hu_in
  have huout_ne : u_out ≠ 0 := by linarith
  have h2uin_ne : 2 - u_in ≠ 0 := by linarith
  have h2uout_ne : 2 - u_out ≠ 0 := by linarith
  have hF_out := capFluxMid_u_out hσ hu_in hu_lt hu_out
  have hglue_out : ∀ s, u_in / 2 < s → s < 5 / 2 →
      HasDerivAt g_mid (gp_mid s) s := by
    intro s hs_low hs_high
    refine hasDerivAt_if_le_glue
      (fun t => h_in + capRampAntideriv σ u_in u_out t)
      (fun t => h_in + capRampAntideriv σ u_in u_out u_out + σ * Real.log (t / u_out))
      (fun t => capFluxMid σ u_in u_out t / (t * (2 - t)))
      (fun t => σ / t)
      (by simp [huout_ne]) ?_ (fun hs_le => ?_) (fun hs_ge => ?_)
    · rw [hF_out]; field_simp [huout_ne, h2uout_ne]
    · have hs0 : 0 < s := by linarith
      have hs2 : s < 2 := by linarith
      simpa using (hasDerivAt_capRampAntideriv hu_in hu_lt hu_out hs0 hs2).const_add h_in
    · have hs0 : 0 < s := by linarith
      have hq : HasDerivAt (fun t => t / u_out) (1 / u_out) s := by
        simpa [div_eq_mul_inv] using (hasDerivAt_id s).div_const u_out
      have hl := ((hq.log (div_ne_zero (ne_of_gt hs0) huout_ne)).const_mul σ).const_add
        (h_in + capRampAntideriv σ u_in u_out u_out)
      exact hl.congr_deriv (by field_simp [ne_of_gt hs0, huout_ne])
  change HasDerivAt (fun s => if s ≤ u_in then
      (σ + 2) * Real.log (2 - s) - 2 * Real.log (2 - (1 + lam) * s) else g_mid s)
    (if u ≤ u_in then -(σ + 2) / (2 - u) + 2 * (1 + lam) / (2 - (1 + lam) * u) else gp_mid u) u
  rcases lt_or_ge u (u_in + (u_out - u_in) / 2) with hu_left_dom | hu_right_dom
  · refine hasDerivAt_if_le_glue
      (fun s => (σ + 2) * Real.log (2 - s) - 2 * Real.log (2 - (1 + lam) * s))
      g_mid
      (fun s => -(σ + 2) / (2 - s) + 2 * (1 + lam) / (2 - (1 + lam) * s))
      gp_mid
      ?_ ?_ (fun hu_le => ?_) (fun hu_ge => ?_)
    · simp only [g_mid, le_of_lt hu_lt, ite_true, capRampAntideriv, sub_self, mul_zero,
        div_self huin_ne, div_self h2uin_ne, Real.log_one, add_zero, hw_eq, h_in]
    · simp only [gp_mid, le_of_lt hu_lt, ite_true]
      have hF_in : capFluxMid σ u_in u_out u_in =
          4 * (2 - u_in) / capRootW σ u_in u_out - (4 + σ * u_in) := by
        unfold capFluxMid; simp
      rw [hF_in, hw_eq]
      simp only [w, lam, capLambda] at hw_ne ⊢
      field_simp [h2uin_ne, hw_ne, huin_ne]
      ring
    · have h2u : 0 < 2 - u := by linarith
      have h2lu : 0 < 2 - (1 + lam) * u :=
        two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out hu_le
      have hd1 := (((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).log (ne_of_gt h2u)).const_mul
        (σ + 2)
      have hd2 := (((hasDerivAt_const u (2 : ℝ)).sub
        ((hasDerivAt_id u).const_mul (1 + lam))).log (ne_of_gt h2lu)).const_mul 2
      exact (hd1.sub hd2).congr_deriv
        (by simp only [Pi.sub_apply, id_eq]; field_simp [ne_of_gt h2u, ne_of_gt h2lu]; ring)
    · exact hglue_out u (by linarith) hu.2
  · have hnot : ¬ u ≤ u_in := by linarith
    simp only [hnot, ite_false]
    refine (hglue_out u (by linarith) hu.2).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show u_in < u by linarith)] with s hs
    have : ¬ s ≤ u_in := not_le.mpr hs
    simp [this]

lemma hasDerivAt_capBarrierDeriv1 {σ u_in u_out u : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2)) :
    HasDerivAt (capBarrierDeriv1 σ u_in u_out) (capBarrierDeriv2 σ u_in u_out u) u := by
  set lam := capLambda σ u_in u_out
  set w := capRootW σ u_in u_out
  set L := u_out - u_in
  set Fp0 := 8 * lam / w ^ 2 - σ
  set g_mid : ℝ → ℝ := fun s =>
    if s ≤ u_out then capFluxMid σ u_in u_out s / (s * (2 - s)) else σ / s
  set gp_mid : ℝ → ℝ := fun s =>
    if s ≤ u_out then
      ((Fp0 + (-σ - Fp0) * (s - u_in) / L) -
        (2 - 2 * s) * (capFluxMid σ u_in u_out s / (s * (2 - s)))) / (s * (2 - s))
    else -σ / s ^ 2
  have hw_eq : 2 - (1 + lam) * u_in = w :=
    two_sub_one_add_capLambda_mul_eq hu_in
  have hw_ne : w ≠ 0 := ne_of_gt (capRootW_pos hσ hu_in hu_lt hu_out)
  have huin_ne : u_in ≠ 0 := ne_of_gt hu_in
  have huout_ne : u_out ≠ 0 := by linarith
  have h2uin_ne : 2 - u_in ≠ 0 := by linarith
  have h2uout_ne : 2 - u_out ≠ 0 := by linarith
  have hL_ne : L ≠ 0 := by simp [L]; linarith
  have hF_out := capFluxMid_u_out hσ hu_in hu_lt hu_out
  have hglue_out : ∀ s, u_in / 2 < s → s < 5 / 2 →
      HasDerivAt g_mid (gp_mid s) s := by
    intro s hs_low hs_high
    refine hasDerivAt_if_le_glue
      (fun t => capFluxMid σ u_in u_out t / (t * (2 - t)))
      (fun t => σ / t)
      (fun t => ((Fp0 + (-σ - Fp0) * (t - u_in) / L) -
        (2 - 2 * t) * (capFluxMid σ u_in u_out t / (t * (2 - t)))) / (t * (2 - t)))
      (fun t => -σ / t ^ 2)
      ?_ ?_ (fun hs_le => ?_) (fun hs_ge => ?_)
    · simp only [hF_out]
      field_simp [huout_ne, h2uout_ne]
    · have hFp_out : Fp0 + (-σ - Fp0) * (u_out - u_in) / L = -σ := by
        have : u_out - u_in = L := rfl
        rw [this, mul_div_cancel_right₀ _ hL_ne]; ring
      rw [hFp_out, hF_out]
      field_simp [huout_ne, h2uout_ne]
      ring
    · have hs0 : 0 < s := by linarith
      have hs2 : s < 2 := by linarith
      have hdF : HasDerivAt (capFluxMid σ u_in u_out)
          (Fp0 + (-σ - Fp0) * (s - u_in) / L) s := by
        unfold capFluxMid
        set F0 := 4 * (2 - u_in) / capRootW σ u_in u_out - (4 + σ * u_in)
        have h1 : HasDerivAt (fun t => F0 + Fp0 * (t - u_in)) (0 + Fp0 * 1) s :=
          (hasDerivAt_const s F0).add (((hasDerivAt_id s).sub_const u_in).const_mul Fp0)
        have h2 : HasDerivAt (fun t => (-σ - Fp0) * (t - u_in) ^ 2 / (2 * L))
            ((-σ - Fp0) * (2 * (s - u_in) ^ (2 - 1) * 1) / (2 * L)) s := by
          simpa [mul_div_assoc] using
            ((((hasDerivAt_id s).sub_const u_in).pow 2).const_mul (-σ - Fp0)).div_const (2 * L)
        exact (h1.add h2).congr_deriv (by field_simp [hL_ne]; ring)
      have hdden : HasDerivAt (fun t => t * (2 - t)) (2 - 2 * s) s := by
        exact ((hasDerivAt_id s).mul ((hasDerivAt_const s (2 : ℝ)).sub (hasDerivAt_id s))).congr_deriv
          (by simp only [Pi.sub_apply, id_eq]; ring)
      have hquot := hdF.div hdden (mul_ne_zero (ne_of_gt hs0) (by linarith))
      refine hquot.congr_deriv ?_
      have hs_ne : s ≠ 0 := ne_of_gt hs0
      have h2s_ne : 2 - s ≠ 0 := by linarith
      field_simp [hs_ne, h2s_ne]
    · have hs0 : 0 < s := by linarith
      exact (((hasDerivAt_id s).inv (ne_of_gt hs0)).const_mul σ).congr_deriv
        (by simp only [id_eq]; ring)
  change HasDerivAt (fun s => if s ≤ u_in then
      -(σ + 2) / (2 - s) + 2 * (1 + lam) / (2 - (1 + lam) * s) else g_mid s)
    (if u ≤ u_in then -(σ + 2) / (2 - u) ^ 2 + 2 * (1 + lam) ^ 2 / (2 - (1 + lam) * u) ^ 2
      else gp_mid u) u
  rcases lt_or_ge u (u_in + (u_out - u_in) / 2) with hu_left_dom | hu_right_dom
  · refine hasDerivAt_if_le_glue
      (fun s => -(σ + 2) / (2 - s) + 2 * (1 + lam) / (2 - (1 + lam) * s))
      g_mid
      (fun s => -(σ + 2) / (2 - s) ^ 2 + 2 * (1 + lam) ^ 2 / (2 - (1 + lam) * s) ^ 2)
      gp_mid
      ?_ ?_ (fun hu_le => ?_) (fun hu_ge => ?_)
    · simp only [g_mid, le_of_lt hu_lt, ite_true]
      have hF_in : capFluxMid σ u_in u_out u_in =
          4 * (2 - u_in) / capRootW σ u_in u_out - (4 + σ * u_in) := by
        unfold capFluxMid; simp
      rw [hF_in, hw_eq]
      simp only [w, lam, capLambda] at hw_ne ⊢
      field_simp [h2uin_ne, hw_ne, huin_ne]; ring
    · simp only [gp_mid, le_of_lt hu_lt, ite_true, sub_self, mul_zero, zero_div, add_zero]
      have hF_in : capFluxMid σ u_in u_out u_in =
          4 * (2 - u_in) / capRootW σ u_in u_out - (4 + σ * u_in) := by
        unfold capFluxMid; simp
      rw [hF_in, hw_eq]
      simp only [Fp0, w, lam, capLambda] at hw_ne ⊢
      field_simp [h2uin_ne, hw_ne, huin_ne]; ring
    · have h2u : 0 < 2 - u := by linarith
      have h2lu : 0 < 2 - (1 + lam) * u :=
        two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out hu_le
      have hd1 : HasDerivAt (fun s => -(σ + 2) / (2 - s)) (-(σ + 2) / (2 - u) ^ 2) u := by
        exact ((((hasDerivAt_const u (2 : ℝ)).sub (hasDerivAt_id u)).inv (ne_of_gt h2u)).const_mul
          (-(σ + 2))).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
      have hd2 : HasDerivAt (fun s => 2 * (1 + lam) / (2 - (1 + lam) * s))
          (2 * (1 + lam) ^ 2 / (2 - (1 + lam) * u) ^ 2) u := by
        exact (((((hasDerivAt_const u (2 : ℝ)).sub
          ((hasDerivAt_id u).const_mul (1 + lam)))).inv (ne_of_gt h2lu)).const_mul
          (2 * (1 + lam))).congr_deriv (by simp only [Pi.sub_apply, id_eq]; ring)
      exact hd1.add hd2
    · exact hglue_out u (by linarith) hu.2
  · have hnot : ¬ u ≤ u_in := by linarith
    simp only [hnot, ite_false]
    refine (hglue_out u (by linarith) hu.2).congr_of_eventuallyEq ?_
    filter_upwards [lt_mem_nhds (show u_in < u by linarith)] with s hs
    have : ¬ s ≤ u_in := not_le.mpr hs
    simp [this]

lemma continuousAt_if_le_glue {f g : ℝ → ℝ} {a x : ℝ}
    (hfg : f a = g a)
    (hf : x ≤ a → ContinuousAt f x)
    (hg : a ≤ x → ContinuousAt g x) :
    ContinuousAt (fun u => if u ≤ a then f u else g u) x := by
  rcases lt_trichotomy x a with hlt | rfl | hgt
  · refine (hf (le_of_lt hlt)).congr ?_
    filter_upwards [gt_mem_nhds hlt] with u hu
    simp [le_of_lt hu]
  · rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := x), continuousWithinAt_union]
    refine ⟨?_, ?_⟩
    · refine (hf le_rfl).continuousWithinAt.congr (fun u hu => ?_) (by simp)
      simp [Set.mem_Iic.mp hu]
    · refine (hg le_rfl).continuousWithinAt.congr (fun u hu => ?_) (by simp [hfg])
      by_cases hux : u ≤ x
      · have : u = x := le_antisymm hux (Set.mem_Ici.mp hu)
        subst this; simp [hfg]
      · simp [hux]
  · refine (hg (le_of_lt hgt)).congr ?_
    filter_upwards [lt_mem_nhds hgt] with u hu
    have : ¬ u ≤ a := not_le.mpr hu
    simp [this]

lemma continuousOn_capBarrierDeriv2 {σ u_in u_out : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    ContinuousOn (capBarrierDeriv2 σ u_in u_out) (Set.Ioo (-1 / 2 : ℝ) (5 / 2)) := by
  intro u hu
  refine ( ?_ : ContinuousAt (capBarrierDeriv2 σ u_in u_out) u).continuousWithinAt
  set lam := capLambda σ u_in u_out
  set w := capRootW σ u_in u_out
  set L := u_out - u_in
  set Fp0 := 8 * lam / w ^ 2 - σ
  have hw_eq : 2 - (1 + lam) * u_in = w := two_sub_one_add_capLambda_mul_eq hu_in
  have hw_ne : w ≠ 0 := ne_of_gt (capRootW_pos hσ hu_in hu_lt hu_out)
  have huin_ne : u_in ≠ 0 := ne_of_gt hu_in
  have huout_ne : u_out ≠ 0 := by linarith
  have h2uin_ne : 2 - u_in ≠ 0 := by linarith
  have h2uout_ne : 2 - u_out ≠ 0 := by linarith
  have hL_ne : L ≠ 0 := by simp [L]; linarith
  have hF_out := capFluxMid_u_out hσ hu_in hu_lt hu_out
  set g_mid : ℝ → ℝ := fun s =>
    if s ≤ u_out then
      ((Fp0 + (-σ - Fp0) * (s - u_in) / L) -
        (2 - 2 * s) * (capFluxMid σ u_in u_out s / (s * (2 - s)))) / (s * (2 - s))
    else -σ / s ^ 2
  have hcont_mid : ∀ s, u_in / 2 < s → s < 5 / 2 → ContinuousAt g_mid s := by
    intro s hs_low hs_high
    refine continuousAt_if_le_glue ?_ (fun hs_le => ?_) (fun hs_ge => ?_)
    · have hFp_out : Fp0 + (-σ - Fp0) * (u_out - u_in) / L = -σ := by
        have : u_out - u_in = L := rfl
        rw [this, mul_div_cancel_right₀ _ hL_ne]; ring
      rw [hFp_out, hF_out]
      field_simp [huout_ne, h2uout_ne]; ring
    · have hs_ne : s ≠ 0 := by linarith
      have h2s_ne : 2 - s ≠ 0 := by linarith
      have hF_cont : ContinuousAt (capFluxMid σ u_in u_out) s := by
        unfold capFluxMid; fun_prop
      have hden_cont : ContinuousAt (fun t => t * (2 - t)) s := by fun_prop
      have hlin_cont : ContinuousAt (fun t => Fp0 + (-σ - Fp0) * (t - u_in) / L) s := by fun_prop
      have h2t_cont : ContinuousAt (fun t => 2 - 2 * t) s := by fun_prop
      exact (hlin_cont.sub (h2t_cont.mul (hF_cont.div hden_cont (mul_ne_zero hs_ne h2s_ne)))).div
        hden_cont (mul_ne_zero hs_ne h2s_ne)
    · have hs_ne : s ≠ 0 := by linarith
      have : ContinuousAt (fun t => -σ / t ^ 2) s :=
        continuousAt_const.div (continuousAt_id.pow 2) (pow_ne_zero 2 hs_ne)
      exact this
  change ContinuousAt (fun s => if s ≤ u_in then
      -(σ + 2) / (2 - s) ^ 2 + 2 * (1 + lam) ^ 2 / (2 - (1 + lam) * s) ^ 2
      else g_mid s) u
  rcases lt_or_ge u (u_in + (u_out - u_in) / 2) with hu_left_dom | hu_right_dom
  · refine continuousAt_if_le_glue ?_ (fun hu_le => ?_) (fun hu_ge => ?_)
    · simp only [g_mid, le_of_lt hu_lt, ite_true, sub_self, mul_zero, zero_div, add_zero]
      have hF_in : capFluxMid σ u_in u_out u_in =
          4 * (2 - u_in) / capRootW σ u_in u_out - (4 + σ * u_in) := by
        unfold capFluxMid; simp
      rw [hF_in, hw_eq]
      simp only [Fp0, w, lam, capLambda] at hw_ne ⊢
      field_simp [h2uin_ne, hw_ne, huin_ne]; ring
    · have h2u_ne : 2 - u ≠ 0 := by linarith
      have h2lu_ne : 2 - (1 + lam) * u ≠ 0 :=
        ne_of_gt (two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out hu_le)
      have hc1 : ContinuousAt (fun s => -(σ + 2) / (2 - s) ^ 2) u :=
        continuousAt_const.div ((continuousAt_const.sub continuousAt_id).pow 2)
          (pow_ne_zero 2 h2u_ne)
      have hc2 : ContinuousAt (fun s => 2 * (1 + lam) ^ 2 / (2 - (1 + lam) * s) ^ 2) u :=
        continuousAt_const.div
          ((continuousAt_const.sub (continuousAt_const.mul continuousAt_id)).pow 2)
          (pow_ne_zero 2 h2lu_ne)
      exact hc1.add hc2
    · exact hcont_mid u (by linarith) hu.2
  · have hnot : ¬ u ≤ u_in := by linarith
    refine (hcont_mid u (by linarith) hu.2).congr ?_
    filter_upwards [lt_mem_nhds (show u_in < u by linarith)] with s hs
    have : ¬ s ≤ u_in := not_le.mpr hs
    simp [this]

lemma deriv_capBarrierProfile {σ u_in u_out u : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2)) :
    deriv (capBarrierProfile σ u_in u_out) u = capBarrierDeriv1 σ u_in u_out u :=
  (hasDerivAt_capBarrierProfile hσ hu_in hu_lt hu_out hu).deriv

lemma deriv2_capBarrierProfile {σ u_in u_out u : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hu : u ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2)) :
    deriv (deriv (capBarrierProfile σ u_in u_out)) u = capBarrierDeriv2 σ u_in u_out u := by
  have heq : deriv (capBarrierProfile σ u_in u_out) =ᶠ[nhds u] capBarrierDeriv1 σ u_in u_out := by
    filter_upwards [isOpen_Ioo.mem_nhds hu] with s hs
    exact deriv_capBarrierProfile hσ hu_in hu_lt hu_out hs
  exact ((hasDerivAt_capBarrierDeriv1 hσ hu_in hu_lt hu_out hu).congr_of_eventuallyEq heq).deriv

open scoped ContDiff in
theorem contDiffOn_capBarrierProfile {σ u_in u_out : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    ContDiffOn ℝ 2 (capBarrierProfile σ u_in u_out) (Set.Ioo (-1 / 2 : ℝ) (5 / 2)) := by
  set s := Set.Ioo (-1 / 2 : ℝ) (5 / 2)
  have hd1 : DifferentiableOn ℝ (capBarrierProfile σ u_in u_out) s := fun u hu =>
    (hasDerivAt_capBarrierProfile hσ hu_in hu_lt hu_out hu).differentiableAt.differentiableWithinAt
  have hd2 : DifferentiableOn ℝ (deriv (capBarrierProfile σ u_in u_out)) s := by
    intro u hu
    have heq : deriv (capBarrierProfile σ u_in u_out) =ᶠ[nhds u] capBarrierDeriv1 σ u_in u_out := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with s' hs'
      exact deriv_capBarrierProfile hσ hu_in hu_lt hu_out hs'
    exact ((hasDerivAt_capBarrierDeriv1 hσ hu_in hu_lt hu_out hu).congr_of_eventuallyEq
      heq).differentiableAt.differentiableWithinAt
  have hc2 : ContinuousOn (deriv (deriv (capBarrierProfile σ u_in u_out))) s :=
    (continuousOn_capBarrierDeriv2 hσ hu_in hu_lt hu_out).congr fun u hu =>
      deriv2_capBarrierProfile hσ hu_in hu_lt hu_out hu
  have h1 : ContDiffOn ℝ 1 (deriv (capBarrierProfile σ u_in u_out)) s := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ∞ω) + 1 from rfl,
      contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨hd2, fun h => by simp at h, contDiffOn_zero.mpr hc2⟩
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ∞ω) + 1 from rfl,
    contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
  exact ⟨hd1, fun h => by simp at h, h1⟩

theorem isC2OnSphere_capBarrier (p : UnitSphere2) {σ u_in u_out : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2) :
    IsC2OnSphere (polarProfile p (capBarrierProfile σ u_in u_out)) :=
  isC2OnSphere_polarProfile p (contDiffOn_capBarrierProfile hσ hu_in hu_lt hu_out)

/-- Exact piecewise formula for `Δ_{S²}(polarProfile p (capBarrierProfile σ u_in u_out))`. -/
theorem sphereLaplacian_capBarrier (p : UnitSphere2) {σ u_in u_out : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (ω : UnitSphere2) :
    sphereLaplacian (polarProfile p (capBarrierProfile σ u_in u_out)) ω =
      if 1 - dot3 p.1 ω.1 ≤ u_in then
        8 * capLambda σ u_in u_out /
            (2 - (1 + capLambda σ u_in u_out) * (1 - dot3 p.1 ω.1)) ^ 2 - σ
      else if 1 - dot3 p.1 ω.1 ≤ u_out then
        (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ) +
          (-σ - (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2 - σ)) *
            ((1 - dot3 p.1 ω.1) - u_in) / (u_out - u_in)
      else
        -σ := by
  have hc2 := contDiffOn_capBarrierProfile hσ hu_in hu_lt hu_out
  rw [sphereLaplacian_polarProfile p hc2 ω]
  set u := 1 - dot3 p.1 ω.1
  have hu_mem : u ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2) := by
    have hm := dot3_unit_mem_Icc p ω
    exact ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have h1p : 1 + dot3 p.1 ω.1 = 2 - u := by simp [u]; ring
  have h2d : 2 * dot3 p.1 ω.1 = 2 - 2 * u := by simp [u]; ring
  rw [h1p, h2d,
    deriv_capBarrierProfile hσ hu_in hu_lt hu_out hu_mem,
    deriv2_capBarrierProfile hσ hu_in hu_lt hu_out hu_mem]
  unfold capBarrierDeriv1 capBarrierDeriv2
  dsimp only
  by_cases hle1 : u ≤ u_in
  · simp only [hle1, ite_true]
    have h2u_ne : 2 - u ≠ 0 := by linarith
    have h2lu_ne : 2 - (1 + capLambda σ u_in u_out) * u ≠ 0 :=
      ne_of_gt (two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out hle1)
    set A := 2 - u
    set B := 2 - (1 + capLambda σ u_in u_out) * u
    have hAB : B = A - capLambda σ u_in u_out * u := by simp [A, B]; ring
    have hA_eq : u = 2 - A := by simp [A]
    field_simp [h2u_ne, h2lu_ne]
    simp only [A, B]
    ring
  · simp only [hle1, ite_false]
    have hu_gt : u_in < u := not_le.mp hle1
    by_cases hle2 : u ≤ u_out
    · simp only [hle2, ite_true]
      have hu_ne : u ≠ 0 := by linarith
      have h2u_ne : 2 - u ≠ 0 := by linarith
      field_simp [hu_ne, h2u_ne]
      ring
    · simp only [hle2, ite_false]
      have hu_ne : u ≠ 0 := by linarith
      field_simp [hu_ne]
      ring

/-! ## Value, Ramp-Integral, and Global Maximum Estimates -/

lemma exp_capBarrierProfile_of_le {σ u_in u_out u : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hu : u ≤ u_in) :
    Real.exp (capBarrierProfile σ u_in u_out u) =
      (2 - u) ^ (σ + 2) / (2 - (1 + capLambda σ u_in u_out) * u) ^ 2 := by
  unfold capBarrierProfile
  dsimp only
  simp only [hu, ite_true]
  have h2u : 0 < 2 - u := by linarith
  have h2lu : 0 < 2 - (1 + capLambda σ u_in u_out) * u :=
    two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out hu
  rw [Real.exp_sub, mul_comm (σ + 2), ← Real.rpow_def_of_pos h2u,
    show 2 * Real.log (2 - (1 + capLambda σ u_in u_out) * u) =
      Real.log ((2 - (1 + capLambda σ u_in u_out) * u) ^ 2) by
      rw [Real.log_pow]; push_cast; ring,
    Real.exp_log (sq_pos_of_pos h2lu)]

lemma capFluxMid_pos_and_le {σ u_in u_out u : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hL4 : (u_out - u_in) * (4 + σ * u_in) < 4 * (2 - u_in) ^ 2)
    (hu1 : u_in ≤ u) (hu2 : u ≤ u_out) :
    0 < capFluxMid σ u_in u_out u ∧
      capFluxMid σ u_in u_out u ≤
        4 * (2 - u_in) / capRootW σ u_in u_out +
          (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) * (u_out - u_in) := by
  set w := capRootW σ u_in u_out
  set lam := capLambda σ u_in u_out
  set L := u_out - u_in
  set F0 := 4 * (2 - u_in) / w - (4 + σ * u_in)
  set Fp0 := 8 * lam / w ^ 2 - σ
  have hw_pos : 0 < w := capRootW_pos hσ hu_in hu_lt hu_out
  have hlam_pos : 0 < lam := capLambda_pos hσ hu_in hu_lt hu_out
  have hw_lt : w < 4 * (2 - u_in) / (4 + σ * u_in) :=
    capRootW_lt_four_div hσ hu_in hu_lt hu_out hL4
  have hF0_pos : 0 < F0 := by
    have h4s : 0 < 4 + σ * u_in := by positivity
    have hmul : w * (4 + σ * u_in) < 4 * (2 - u_in) := (lt_div_iff₀ h4s).mp hw_lt
    have : 4 + σ * u_in < 4 * (2 - u_in) / w := (lt_div_iff₀ hw_pos).mpr (by linarith)
    simp only [F0]; linarith
  have hF_out_pos : 0 < capFluxMid σ u_in u_out u_out := by
    rw [capFluxMid_u_out hσ hu_in hu_lt hu_out]
    have : 0 < 2 - u_out := by linarith
    positivity
  have hFp0_add : 0 < σ + Fp0 := by
    simp only [Fp0]
    have : σ + (8 * lam / w ^ 2 - σ) = 8 * lam / w ^ 2 := by ring
    rw [this]; positivity
  -- Concave quadratic on `[u_in, u_out]` lies above the chord between `u_in` and `u_out`
  have hchord : (1 - (u - u_in) / L) * F0 + ((u - u_in) / L) * capFluxMid σ u_in u_out u_out ≤
      capFluxMid σ u_in u_out u := by
    have hL_pos : 0 < L := by simp [L]; linarith
    have hL_ne : L ≠ 0 := ne_of_gt hL_pos
    have hdiff : capFluxMid σ u_in u_out u -
        ((1 - (u - u_in) / L) * F0 + ((u - u_in) / L) * capFluxMid σ u_in u_out u_out) =
        (σ + Fp0) * (u - u_in) * (u_out - u) / (2 * L) := by
      unfold capFluxMid
      dsimp only
      change F0 + Fp0 * (u - u_in) + (-σ - Fp0) * (u - u_in) ^ 2 / (2 * L) -
        ((1 - (u - u_in) / L) * F0 + ((u - u_in) / L) *
          (F0 + Fp0 * (u_out - u_in) + (-σ - Fp0) * (u_out - u_in) ^ 2 / (2 * L))) = _
      have : u_out - u_in = L := rfl
      rw [this]
      field_simp [hL_ne]
      ring
    have hnonneg : 0 ≤ (σ + Fp0) * (u - u_in) * (u_out - u) / (2 * L) := by
      have : 0 ≤ u - u_in := by linarith
      have : 0 ≤ u_out - u := by linarith
      positivity
    linarith
  have hlow : 0 < capFluxMid σ u_in u_out u := by
    have hL_pos : 0 < L := by simp [L]; linarith
    by_cases h_eq : u = u_in
    · rw [h_eq]
      have : capFluxMid σ u_in u_out u_in = F0 := by unfold capFluxMid; simp [F0, w]
      linarith
    · have hu_gt : u_in < u := lt_of_le_of_ne hu1 (Ne.symm h_eq)
      have ht_pos : 0 < (u - u_in) / L := div_pos (by linarith) hL_pos
      have ht1 : 0 ≤ 1 - (u - u_in) / L := by
        rw [sub_nonneg, div_le_one hL_pos]; simp [L]; linarith
      have : 0 < (1 - (u - u_in) / L) * F0 + ((u - u_in) / L) * capFluxMid σ u_in u_out u_out := by
        have h1 : 0 ≤ (1 - (u - u_in) / L) * F0 := mul_nonneg ht1 (le_of_lt hF0_pos)
        have h2 : 0 < ((u - u_in) / L) * capFluxMid σ u_in u_out u_out := mul_pos ht_pos hF_out_pos
        linarith
      linarith
  refine ⟨hlow, ?_⟩
  unfold capFluxMid
  dsimp only
  change F0 + Fp0 * (u - u_in) + (-σ - Fp0) * (u - u_in) ^ 2 / (2 * L) ≤ _
  have hquad_nonpos : (-σ - Fp0) * (u - u_in) ^ 2 / (2 * L) ≤ 0 := by
    have hL_pos : 0 < L := by simp [L]; linarith
    have hnum : (-σ - Fp0) * (u - u_in) ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
    exact div_nonpos_of_nonpos_of_nonneg hnum (by positivity)
  have hF0_le : F0 ≤ 4 * (2 - u_in) / w := by
    simp only [F0]
    have : 0 < σ * u_in := mul_pos hσ hu_in
    linarith
  have hFp_le : Fp0 * (u - u_in) ≤ (8 * lam / w ^ 2) * L := by
    have h1 : Fp0 ≤ 8 * lam / w ^ 2 := by simp only [Fp0]; linarith
    have h2 : 0 ≤ u - u_in := by linarith
    have h3 : u - u_in ≤ L := by simp [L]; linarith
    have h4 : 0 ≤ 8 * lam / w ^ 2 := by positivity
    nlinarith
  linarith

lemma capRampAntideriv_bounds {σ u_in u_out u : ℝ}
    (hσ : 0 < σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out : u_out < 2)
    (hL4 : (u_out - u_in) * (4 + σ * u_in) < 4 * (2 - u_in) ^ 2)
    (hu1 : u_in ≤ u) (hu2 : u ≤ u_out) :
    0 ≤ capRampAntideriv σ u_in u_out u ∧
      capRampAntideriv σ u_in u_out u ≤
        (u_out - u_in) *
          (4 * (2 - u_in) / capRootW σ u_in u_out +
            (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) * (u_out - u_in)) /
          (u_in * (2 - u_out)) := by
  have hzero : capRampAntideriv σ u_in u_out u_in = 0 := by
    unfold capRampAntideriv
    have h1 : u_in ≠ 0 := ne_of_gt hu_in
    have h2 : 2 - u_in ≠ 0 := by linarith
    simp [div_self h1, div_self h2]
  set M := 4 * (2 - u_in) / capRootW σ u_in u_out +
    (8 * capLambda σ u_in u_out / (capRootW σ u_in u_out) ^ 2) * (u_out - u_in)
  have hM_nonneg : 0 ≤ M := by
    have hw : 0 < capRootW σ u_in u_out := capRootW_pos hσ hu_in hu_lt hu_out
    have hl : 0 < capLambda σ u_in u_out := capLambda_pos hσ hu_in hu_lt hu_out
    have : 0 < 2 - u_in := by linarith
    have : 0 < u_out - u_in := by linarith
    positivity
  rcases eq_or_lt_of_le hu1 with h_eq | hlt
  · rw [← h_eq, hzero]
    refine ⟨le_rfl, ?_⟩
    have : 0 < u_out - u_in := by linarith
    have : 0 < u_in * (2 - u_out) := mul_pos hu_in (by linarith)
    positivity
  · have hcont : ContinuousOn (capRampAntideriv σ u_in u_out) (Set.Icc u_in u) := fun s hs =>
      (hasDerivAt_capRampAntideriv hu_in hu_lt hu_out
        (lt_of_lt_of_le hu_in hs.1) (by linarith [hs.2])).continuousAt.continuousWithinAt
    have hderiv : ∀ s ∈ Set.Ioo u_in u,
        HasDerivAt (capRampAntideriv σ u_in u_out)
          (capFluxMid σ u_in u_out s / (s * (2 - s))) s := fun s hs =>
      hasDerivAt_capRampAntideriv hu_in hu_lt hu_out
        (lt_of_lt_of_le hu_in (le_of_lt hs.1)) (by linarith [hs.2])
    rcases exists_hasDerivAt_eq_slope (capRampAntideriv σ u_in u_out)
        (fun s => capFluxMid σ u_in u_out s / (s * (2 - s))) hlt hcont hderiv with
      ⟨c, hc, hslope⟩
    rw [hzero, sub_zero] at hslope
    have hc_bds := capFluxMid_pos_and_le hσ hu_in hu_lt hu_out hL4
      (le_of_lt hc.1) (le_trans (le_of_lt hc.2) hu2)
    have hc_den : u_in * (2 - u_out) ≤ c * (2 - c) := by
      have h1 : u_in ≤ c := le_of_lt hc.1
      have h2 : 2 - u_out ≤ 2 - c := by linarith [hc.2]
      exact mul_le_mul h1 h2 (by linarith) (le_of_lt (lt_trans hu_in hc.1))
    have hc_den_pos : 0 < c * (2 - c) :=
      mul_pos (lt_trans hu_in hc.1) (by linarith [hc.2])
    have hu_pos : 0 < u - u_in := sub_pos.mpr hlt
    have hval : capRampAntideriv σ u_in u_out u =
        (u - u_in) * (capFluxMid σ u_in u_out c / (c * (2 - c))) := by
      exact ((eq_div_iff (ne_of_gt hu_pos)).mp hslope).symm |>.trans (mul_comm _ _)
    rw [hval]
    refine ⟨mul_nonneg (le_of_lt hu_pos) (div_nonneg (le_of_lt hc_bds.1) (le_of_lt hc_den_pos)), ?_⟩
    have hquot_le : capFluxMid σ u_in u_out c / (c * (2 - c)) ≤
        M / (u_in * (2 - u_out)) := by
      have h1 : capFluxMid σ u_in u_out c / (c * (2 - c)) ≤ M / (c * (2 - c)) :=
        div_le_div_of_nonneg_right hc_bds.2 (le_of_lt hc_den_pos)
      have h2 : M / (c * (2 - c)) ≤ M / (u_in * (2 - u_out)) :=
        div_le_div_of_nonneg_left hM_nonneg (mul_pos hu_in (by linarith)) hc_den
      exact le_trans h1 h2
    have hlen_le : u - u_in ≤ u_out - u_in := by linarith
    calc (u - u_in) * (capFluxMid σ u_in u_out c / (c * (2 - c)))
        ≤ (u - u_in) * (M / (u_in * (2 - u_out))) :=
          mul_le_mul_of_nonneg_left hquot_le (le_of_lt hu_pos)
      _ ≤ (u_out - u_in) * (M / (u_in * (2 - u_out))) :=
          mul_le_mul_of_nonneg_right hlen_le
            (div_nonneg hM_nonneg (le_of_lt (mul_pos hu_in (by linarith))))
      _ = (u_out - u_in) * M / (u_in * (2 - u_out)) := by ring

lemma capBarrierProfile_le_at_two {σ u_in u_out u : ℝ}
    (hσ1 : 1 ≤ σ) (hu_in : 0 < u_in) (hu_lt : u_in < u_out) (hu_out1 : u_out ≤ 1)
    (hL4 : (u_out - u_in) * (4 + σ * u_in) < 4 * (2 - u_in) ^ 2)
    (hu0 : 0 ≤ u) (hu2 : u ≤ 2) :
    capBarrierProfile σ u_in u_out u ≤ capBarrierProfile σ u_in u_out 2 := by
  have hσ : 0 < σ := by linarith
  have hu_out : u_out < 2 := by linarith
  set h := capBarrierProfile σ u_in u_out
  have h_two : h 2 = ((σ + 2) * Real.log (2 - u_in) - 2 * Real.log (capRootW σ u_in u_out)) +
      capRampAntideriv σ u_in u_out u_out + σ * Real.log (2 / u_out) := by
    unfold h capBarrierProfile
    have h1 : ¬ (2 : ℝ) ≤ u_in := by linarith
    have h2 : ¬ (2 : ℝ) ≤ u_out := by linarith
    simp [h1, h2]
  have h_uin : h u_in = (σ + 2) * Real.log (2 - u_in) - 2 * Real.log (capRootW σ u_in u_out) := by
    unfold h capBarrierProfile
    simp [two_sub_one_add_capLambda_mul_eq hu_in]
  have h_uin_le_two : h u_in ≤ h 2 := by
    rw [h_uin, h_two]
    have hr := (capRampAntideriv_bounds hσ hu_in hu_lt hu_out hL4 le_rfl (le_of_lt hu_lt)).1
    -- wait: at u = u_out:
    have hr_out := (capRampAntideriv_bounds hσ hu_in hu_lt hu_out hL4 (le_of_lt hu_lt) le_rfl).1
    have hlog : 0 ≤ σ * Real.log (2 / u_out) :=
      mul_nonneg (le_of_lt hσ) (Real.log_nonneg (by rw [one_le_div (by linarith)]; linarith))
    linarith
  have h_zero_le_two : h 0 ≤ h 2 := by
    rw [ ← Real.exp_le_exp ]
    rw [exp_capBarrierProfile_of_le hσ hu_in hu_lt hu_out (le_of_lt hu_in)]
    simp only [mul_zero, sub_zero]
    have hexp_uin := exp_capBarrierProfile_of_le hσ hu_in hu_lt hu_out le_rfl
    rw [two_sub_one_add_capLambda_mul_eq hu_in] at hexp_uin
    have hr_out := (capRampAntideriv_bounds hσ hu_in hu_lt hu_out hL4 (le_of_lt hu_lt) le_rfl).1
    have hexp2 : (2 - u_in) ^ (σ + 2) / (capRootW σ u_in u_out) ^ 2 * (2 / u_out) ^ σ ≤
        Real.exp (h 2) := by
      rw [h_two, ← h_uin, Real.exp_add, Real.exp_add, hexp_uin,
        mul_comm σ, ← Real.rpow_def_of_pos (div_pos two_pos (by linarith))]
      have h1 : 1 ≤ Real.exp (capRampAntideriv σ u_in u_out u_out) := Real.one_le_exp hr_out
      have hpos1 : 0 < (2 - u_in) ^ (σ + 2) / (capRootW σ u_in u_out) ^ 2 := by
        have : 0 < 2 - u_in := by linarith
        have := capRootW_pos hσ hu_in hu_lt hu_out
        positivity
      have hpos2 : 0 < (2 / u_out) ^ σ := Real.rpow_pos_of_pos (div_pos two_pos (by linarith)) σ
      have hpos12 : 0 < ((2 - u_in) ^ (σ + 2) / (capRootW σ u_in u_out) ^ 2) * (2 / u_out) ^ σ :=
        mul_pos hpos1 hpos2
      nlinarith
    suffices hlt : (2 : ℝ) ^ (σ + 2) / 2 ^ 2 ≤
        (2 - u_in) ^ (σ + 2) / (capRootW σ u_in u_out) ^ 2 * (2 / u_out) ^ σ by linarith
    have hw_lt1 : capRootW σ u_in u_out < 2 - u_in :=
      capRootW_lt_two_sub hσ hu_in hu_lt hu_out
    have hw_pos : 0 < capRootW σ u_in u_out := capRootW_pos hσ hu_in hu_lt hu_out
    have h_lhs : (2 : ℝ) ^ (σ + 2) / 2 ^ 2 = 2 ^ σ := by
      rw [Real.rpow_add two_pos, Real.rpow_two]; ring
    rw [h_lhs, Real.div_rpow two_pos.le (by linarith)]
    have hw_sq : (capRootW σ u_in u_out) ^ 2 ≤ (2 - u_in) ^ 2 := by nlinarith
    have hdiv1 : 1 ≤ (2 - u_in) ^ 2 / (capRootW σ u_in u_out) ^ 2 :=
      (one_le_div (sq_pos_of_pos hw_pos)).mpr hw_sq
    have hrpow_ge : (1 : ℝ) ≤ ((2 - u_in) / u_out) ^ σ :=
      Real.one_le_rpow (by rw [one_le_div (by linarith)]; linarith) (by linarith)
    have hsplit : (2 - u_in) ^ (σ + 2) / (capRootW σ u_in u_out) ^ 2 * (2 ^ σ / u_out ^ σ) =
        ((2 - u_in) ^ 2 / (capRootW σ u_in u_out) ^ 2) * (((2 - u_in) / u_out) ^ σ) * 2 ^ σ := by
      rw [Real.rpow_add (by linarith), Real.rpow_two, Real.div_rpow (by linarith) (by linarith)]
      ring
    rw [hsplit]
    have hprod : 1 ≤ ((2 - u_in) ^ 2 / (capRootW σ u_in u_out) ^ 2) *
        (((2 - u_in) / u_out) ^ σ) :=
      one_le_mul_of_one_le_of_one_le hdiv1 hrpow_ge
    have h2s : 0 < (2 : ℝ) ^ σ := Real.rpow_pos_of_pos two_pos σ
    nlinarith
  by_cases hle1 : u ≤ u_in
  · -- Quasiconvexity on `[0, u_in]`: `h'(s)` has sign `(1 + λ) σ s + (4 λ - 2 σ)`, increasing in `s`
    by_cases hsign : ∀ s ∈ Set.Ioo 0 u, deriv h s ≤ 0
    · rcases eq_or_lt_of_le hu0 with rfl | hu_pos
      · exact h_zero_le_two
      · have hcont : ContinuousOn h (Set.Icc 0 u) := fun s hs =>
          (hasDerivAt_capBarrierProfile hσ hu_in hu_lt hu_out
            ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
        have hd : ∀ s ∈ Set.Ioo 0 u, HasDerivAt h (deriv h s) s := fun s hs => by
          have hm : s ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          rw [deriv_capBarrierProfile hσ hu_in hu_lt hu_out hm]
          exact hasDerivAt_capBarrierProfile hσ hu_in hu_lt hu_out hm
        rcases exists_hasDerivAt_eq_slope h (deriv h) hu_pos hcont hd with ⟨c, hc, hslope⟩
        have hnonpos : deriv h c ≤ 0 := hsign c hc
        have : h u - h 0 ≤ 0 := by
          have hdiv := hslope
          rw [sub_zero, eq_div_iff (ne_of_gt hu_pos)] at hdiv
          nlinarith
        linarith
    · simp only [not_forall, not_le] at hsign
      rcases hsign with ⟨s₀, hs₀, hpos₀⟩
      rcases eq_or_lt_of_le hle1 with rfl | hu_lt_in
      · exact h_uin_le_two
      · have hpos_above : ∀ s ∈ Set.Ioo u u_in, 0 < deriv h s := by
          intro s hs
          have hm₀ : s₀ ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2) :=
            ⟨by linarith [hs₀.1], by linarith [hs₀.2]⟩
          have hms : s ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2) :=
            ⟨by linarith [hs₀.1, hs₀.2, hs.1], by linarith [hs.2]⟩
          rw [deriv_capBarrierProfile hσ hu_in hu_lt hu_out hm₀] at hpos₀
          rw [deriv_capBarrierProfile hσ hu_in hu_lt hu_out hms]
          unfold capBarrierDeriv1 at hpos₀ ⊢
          dsimp only at hpos₀ ⊢
          have hs₀_le : s₀ ≤ u_in := by linarith [hs₀.2]
          have hs_le : s ≤ u_in := le_of_lt hs.2
          simp only [hs₀_le, hs_le, ite_true] at hpos₀ ⊢
          have h2s₀ : 0 < 2 - s₀ := by linarith
          have h2ls₀ : 0 < 2 - (1 + capLambda σ u_in u_out) * s₀ :=
            two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out hs₀_le
          have h2s : 0 < 2 - s := by linarith
          have h2ls : 0 < 2 - (1 + capLambda σ u_in u_out) * s :=
            two_sub_one_add_capLambda_pos hσ hu_in hu_lt hu_out hs_le
          have hnum₀ : 0 < (1 + capLambda σ u_in u_out) * σ * s₀ +
              4 * capLambda σ u_in u_out - 2 * σ := by
            have heq : -(σ + 2) / (2 - s₀) +
                2 * (1 + capLambda σ u_in u_out) / (2 - (1 + capLambda σ u_in u_out) * s₀) =
                ((1 + capLambda σ u_in u_out) * σ * s₀ + 4 * capLambda σ u_in u_out - 2 * σ) /
                  ((2 - s₀) * (2 - (1 + capLambda σ u_in u_out) * s₀)) := by
              rw [div_add_div _ _ (ne_of_gt h2s₀) (ne_of_gt h2ls₀)]
              congr 1; ring
            rw [heq, div_pos_iff_of_pos_right (mul_pos h2s₀ h2ls₀)] at hpos₀
            exact hpos₀
          have hlam_pos : 0 < capLambda σ u_in u_out := capLambda_pos hσ hu_in hu_lt hu_out
          have hnums : 0 < (1 + capLambda σ u_in u_out) * σ * s +
              4 * capLambda σ u_in u_out - 2 * σ := by
            have : s₀ < s := lt_trans hs₀.2 hs.1
            have : 0 < (1 + capLambda σ u_in u_out) * σ := by positivity
            nlinarith
          have heqs : -(σ + 2) / (2 - s) +
              2 * (1 + capLambda σ u_in u_out) / (2 - (1 + capLambda σ u_in u_out) * s) =
              ((1 + capLambda σ u_in u_out) * σ * s + 4 * capLambda σ u_in u_out - 2 * σ) /
                ((2 - s) * (2 - (1 + capLambda σ u_in u_out) * s)) := by
            rw [div_add_div _ _ (ne_of_gt h2s) (ne_of_gt h2ls)]
            congr 1; ring
          rw [heqs]
          exact div_pos hnums (mul_pos h2s h2ls)
        have hcont : ContinuousOn h (Set.Icc u u_in) := fun s hs =>
          (hasDerivAt_capBarrierProfile hσ hu_in hu_lt hu_out
            ⟨by linarith [hu0, hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
        have hd : ∀ s ∈ Set.Ioo u u_in, HasDerivAt h (deriv h s) s := fun s hs => by
          have hm : s ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2) :=
            ⟨by linarith [hu0, hs.1], by linarith [hs.2]⟩
          rw [deriv_capBarrierProfile hσ hu_in hu_lt hu_out hm]
          exact hasDerivAt_capBarrierProfile hσ hu_in hu_lt hu_out hm
        rcases exists_hasDerivAt_eq_slope h (deriv h) hu_lt_in hcont hd with ⟨c, hc, hslope⟩
        have hc_pos : 0 < deriv h c := hpos_above c hc
        have : 0 < h u_in - h u := by
          rw [eq_div_iff (ne_of_gt (sub_pos.mpr hu_lt_in))] at hslope
          nlinarith
        linarith
  · -- On `(u_in, 2]`, `h` is strictly increasing
    have hu_gt : u_in < u := not_le.mp hle1
    rcases eq_or_lt_of_le hu2 with rfl | hu_lt2
    · exact le_rfl
    · have hcont : ContinuousOn h (Set.Icc u 2) := fun s hs =>
        (hasDerivAt_capBarrierProfile hσ hu_in hu_lt hu_out
          ⟨by linarith [hs.1], by linarith [hs.2]⟩).continuousAt.continuousWithinAt
      have hd : ∀ s ∈ Set.Ioo u 2, HasDerivAt h (deriv h s) s := fun s hs => by
        have hm : s ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2) :=
          ⟨by linarith [hs.1], by linarith [hs.2]⟩
        rw [deriv_capBarrierProfile hσ hu_in hu_lt hu_out hm]
        exact hasDerivAt_capBarrierProfile hσ hu_in hu_lt hu_out hm
      rcases exists_hasDerivAt_eq_slope h (deriv h) hu_lt2 hcont hd with ⟨c, hc, hslope⟩
      have hc_pos : 0 < deriv h c := by
        have hm : c ∈ Set.Ioo (-1 / 2 : ℝ) (5 / 2) := ⟨by linarith [hc.1], by linarith [hc.2]⟩
        rw [deriv_capBarrierProfile hσ hu_in hu_lt hu_out hm]
        unfold capBarrierDeriv1
        dsimp only
        have hnot1 : ¬ c ≤ u_in := not_le.mpr (lt_trans hu_gt hc.1)
        simp only [hnot1, ite_false]
        by_cases hle2 : c ≤ u_out
        · simp only [hle2, ite_true]
          have hFpos := (capFluxMid_pos_and_le hσ hu_in hu_lt hu_out hL4
            (le_of_lt (lt_trans hu_gt hc.1)) hle2).1
          have hc0 : 0 < c := lt_trans hu_in (lt_trans hu_gt hc.1)
          have h2c : 0 < 2 - c := by linarith [hc.2]
          exact div_pos hFpos (mul_pos hc0 h2c)
        · simp only [hle2, ite_false]
          exact div_pos hσ (lt_trans hu_in (lt_trans hu_gt hc.1))
      have : 0 < h 2 - h u := by
        rw [eq_div_iff (ne_of_gt (sub_pos.mpr hu_lt2))] at hslope
        nlinarith
      linarith

end TruthMines.AnisotropicTrappedSurfaces
