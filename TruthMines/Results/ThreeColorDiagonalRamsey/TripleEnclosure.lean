module

public import TruthMines.Results.DiagonalRamsey.Enclosure

/-!
# Symmetric three-color Schur–Gram correlation enclosure

On `[-1024, 1024]³`, we bound the symmetric degree-18 polynomial
`P.C + P.A * s + P.B * (1 + P.w * s)^16 * (x * y + y * z + z * x)`
(`s = x + y + z`) below `0.99998 * (exp (x + P.z * (y + z)) + 10⁻¹¹ * exp (-0.19 * s))`.

Because `x * y + y * z + z * x = s² / 3 - 3 * d² / 4 - (y - z)² / 4 ≤ s² / 3 - 3 * d² / 4`
for `d = x - s / 3`, and `x + P.z * (y + z) = (1 + 2 * P.z) * s / 3 + (1 - P.z) * d`,
the three-dimensional check collapses to one-dimensional rational intervals in
`s ∈ [-3072, 512]` plus an elementary power bound for `s ≥ 512` when `P.z > 1 / 4`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Results.ThreeColorDiagonalRamsey

open Finset Real
open TruthMines.Results.DiagonalRamsey.Cert
open TruthMines.Results.DiagonalRamsey.Twin

/-- Symmetric combination of the active-color move and six single-layer plus one
all-negative unrestricted column perturbations. -/
def tripleCombine (z : ℝ) (f : ℝ → ℝ → ℝ → ℝ) (x y u : ℝ) : ℝ :=
  f x (z * y) (z * u) +
  1e-11 * (f x 0 0 + f 0 y 0 + f 0 0 u +
           f (-0.19 * x) 0 0 + f 0 (-0.19 * y) 0 + f 0 0 (-0.19 * u)) +
  1e-11 * f (-0.19 * x) (-0.19 * y) (-0.19 * u)

def tripleEnvelope (z x y u : ℝ) : ℝ :=
  0.99998 * (exp (x + z * (y + u)) + 1e-11 * exp (-0.19 * (x + y + u)))

/-- Elementary symmetric quadratic form `x y + y z + z x`. -/
def e2 (x y z : ℝ) : ℝ := x * y + y * z + z * x

theorem e2_le_quad (x y z : ℝ) :
    e2 x y z ≤ (x + y + z) ^ 2 / 3 - 3 * (x - (x + y + z) / 3) ^ 2 / 4 := by
  have hsq : 0 ≤ (y - z) ^ 2 / 4 := by positivity
  unfold e2
  linarith only [hsq, show ((x + y + z) ^ 2 / 3 - 3 * (x - (x + y + z) / 3) ^ 2 / 4) -
    (x * y + y * z + z * x) = (y - z) ^ 2 / 4 by ring]

/-- Coefficients of the symmetric three-color Schur–Gram polynomial. -/
structure TripleProfile where
  z : ℚ
  C : ℚ
  A : ℚ
  B : ℚ
  w : ℚ

namespace TripleProfile

def factor (P : TripleProfile) (s : ℝ) : ℝ := P.B * (1 + P.w * s) ^ 16

def poly (P : TripleProfile) (x y z : ℝ) : ℝ :=
  P.A * (x + y + z) + P.factor (x + y + z) * e2 x y z

theorem poly_rot1 (P : TripleProfile) (x y z : ℝ) :
    P.poly x y z = P.poly y z x := by
  have hs : x + y + z = y + z + x := by ring
  have he : e2 x y z = e2 y z x := by unfold e2; ring
  simp only [poly, hs, he]

theorem poly_rot2 (P : TripleProfile) (x y z : ℝ) :
    P.poly x y z = P.poly z x y := by
  have hs : x + y + z = z + x + y := by ring
  have he : e2 x y z = e2 z x y := by unfold e2; ring
  simp only [poly, hs, he]

theorem factor_nonneg {P : TripleProfile} (hb : (0 : ℝ) ≤ P.B) (s : ℝ) :
    0 ≤ P.factor s :=
  mul_nonneg hb (Even.pow_nonneg (by decide : Even 16) _)

/-- Every monomial of `P.poly` has nonnegative mean against three PSD Gram kernels. -/
theorem poly_mean {ι : Type} {S : Finset ι} (P : TripleProfile)
    (ha : (0 : ℝ) ≤ P.A) (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w)
    {R₀ R₁ R₂ : ι → ι → ℝ}
    (h₀ : Kernel S R₀) (h₁ : Kernel S R₁) (h₂ : Kernel S R₂) (μ : ι → ℝ) :
    0 ≤ ∑ v ∈ S, μ v * ∑ i ∈ S, μ i * P.poly (R₀ v i) (R₁ v i) (R₂ v i) := by
  have one : Kernel S (fun _ _ ↦ 1) := by simpa only [pow_zero] using h₀.pow 0
  have sum3 := (h₀.add h₁).add h₂
  have term := ((one.add (sum3.scale hw)).pow 16).scale hb
  have linPos := (sum3.scale ha).positive μ
  have p01 := h₀.schur h₁.positive
  have p12 := h₁.schur h₂.positive
  have p20 := h₂.schur h₀.positive
  have pairPos : Positive S (fun v i ↦ R₀ v i * R₁ v i + R₁ v i * R₂ v i + R₂ v i * R₀ v i) := by
    intro f
    have h01 := p01 f
    have h12 := p12 f
    have h20 := p20 f
    have heq : ∑ v ∈ S, ∑ i ∈ S, f v * f i *
        (R₀ v i * R₁ v i + R₁ v i * R₂ v i + R₂ v i * R₀ v i) =
        (∑ v ∈ S, ∑ i ∈ S, f v * f i * (R₀ v i * R₁ v i)) +
        (∑ v ∈ S, ∑ i ∈ S, f v * f i * (R₁ v i * R₂ v i)) +
        (∑ v ∈ S, ∑ i ∈ S, f v * f i * (R₂ v i * R₀ v i)) := by
      simp only [mul_add, sum_add_distrib]
    linarith
  have quadPos := term.schur pairPos μ
  refine (add_nonneg linPos quadPos).trans_eq ?_
  simp only [← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun v _ ↦ sum_congr rfl fun i _ ↦ ?_
  have haux (a b x y z f16 : ℝ) :
      μ v * μ i * ((x + y + z) * a) +
        μ v * μ i * (f16 * b * (x * y + y * z + z * x)) =
      μ v * (μ i * (a * (x + y + z) + b * f16 * (x * y + y * z + z * x))) := by ring
  have hs_comm : (1 : ℝ) + (R₀ v i + R₁ v i + R₂ v i) * (P.w : ℝ) =
      1 + (P.w : ℝ) * (R₀ v i + R₁ v i + R₂ v i) := by ring
  simpa only [poly, factor, e2, hs_comm] using
    haux (P.A : ℝ) (P.B : ℝ) (R₀ v i) (R₁ v i) (R₂ v i)
      ((1 + (P.w : ℝ) * (R₀ v i + R₁ v i + R₂ v i)) ^ 16)

private def mixR (t a b : ℝ) : ℝ := t * a + (1 - t) * b

private lemma mixR_of_between {x a b : ℝ} (ha : a ≤ x) (hb : x ≤ b) :
    ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ x = mixR t a b := by
  rcases (ha.trans hb).eq_or_lt with he | he
  · exact ⟨1, zero_le_one, le_rfl, by simp [mixR, ha.antisymm (hb.trans he.ge)]⟩
  have h := sub_pos.mpr he
  refine ⟨(b - x) / (b - a), div_nonneg (sub_nonneg.mpr hb) h.le,
    (div_le_one h).mpr (by linarith), ?_⟩
  unfold mixR; field_simp; ring

private lemma expQ_le_exp (t : ℚ) : (expQ t : ℝ) ≤ exp t := by
  let k := ⌊(prec : ℚ) + t * scale⌋
  have he : expQ t = (power k.toNat 11 : ℚ) / prec := rfl
  rw [he, Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast]
  rcases le_total 0 k with hk | hk
  · have hh : (k.toNat : ℝ) ≤ (prec : ℝ) + (t : ℝ) * scale := by
      have hp : (k.toNat : ℚ) ≤ (prec : ℚ) + t * scale := by
        have hcast : (k.toNat : ℚ) = (k : ℚ) := by exact_mod_cast Int.toNat_of_nonneg hk
        exact hcast.trans_le (Int.floor_le _)
      simpa using (Rat.cast_le (K := ℝ)).mpr hp
    have h : (k.toNat : ℝ) / prec ≤ 1 + (t : ℝ) / 16 ^ 11 := by
      apply (div_le_iff₀ prec_pos).mpr
      refine hh.trans_eq ?_
      unfold prec; push_cast; ring
    exact (power_le h 11).trans_eq (by congr 1; field_simp)
  have he0 : k.toNat = 0 := Int.toNat_eq_zero.mpr hk
  rw [he0, show power 0 11 = 0 by decide +kernel, Nat.cast_zero, zero_div]
  exact (exp_pos _).le

private def slack (P : TripleProfile) (c t y s k d : ℝ) : ℝ :=
  c * (1 - t + (1 + 2 * P.z) * s / 3) + y - P.C - P.A * s - k * s ^ 2 / 3 +
    c * (1 - P.z) * d + 3 * k * d ^ 2 / 4

private lemma between {P : TripleProfile} {c t y a b r u s k d : ℝ}
    (hs : a ≤ s) (hs' : s ≤ b) (hk : r ≤ k) (hk' : k ≤ u) (hp : 0 ≤ k)
    (h₁ : 0 ≤ P.slack c t y a r d) (h₂ : 0 ≤ P.slack c t y a u d)
    (h₃ : 0 ≤ P.slack c t y b r d) (h₄ : 0 ≤ P.slack c t y b u d) :
    0 ≤ P.slack c t y s k d := by
  obtain ⟨v, hv, hv', he⟩ := mixR_of_between hk hk'
  have step (x : ℝ) (h : 0 ≤ P.slack c t y x r d) (h' : 0 ≤ P.slack c t y x u d) :
      0 ≤ P.slack c t y x k d := by
    rw [he]
    refine (add_nonneg (mul_nonneg hv h) (mul_nonneg (sub_nonneg.mpr hv') h')).trans_eq ?_
    unfold slack mixR; ring
  obtain ⟨w, hw, hw', hsw⟩ := mixR_of_between hs hs'
  rw [hsw]
  have hi := add_nonneg (mul_nonneg hw (step a h₁ h₂))
    (mul_nonneg (sub_nonneg.mpr hw') (step b h₃ h₄))
  refine hi.trans ?_
  unfold slack mixR
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg hw (sub_nonneg.mpr hw')) hp)
    (sq_nonneg (a - b))]

def corner (P : TripleProfile) (c t y s k : ℚ) : Bool :=
  let u := c * (1 - t + (1 + 2 * P.z) * s / 3) + y - P.C - P.A * s - k * s ^ 2 / 3
  let v := c * (1 - P.z)
  decide (0 ≤ k ∧ 0 ≤ u ∧ v ^ 2 ≤ 3 * k * u)

private lemma quadratic3 {u k v : ℝ} (hk : 0 ≤ k) (hu : 0 ≤ u)
    (he : v ^ 2 ≤ 3 * k * u) (d : ℝ) : 0 ≤ u + v * d + 3 * k * d ^ 2 / 4 := by
  rcases hk.eq_or_lt with h | h
  · have hv : v = 0 := by rw [← h] at he; nlinarith
    simpa [← h, hv] using hu
  apply nonneg_of_mul_nonneg_right _ (show 0 < 3 * k by positivity)
  linarith only [he, sq_nonneg (3 * k * d / 2 + v)]

private lemma corner_le {P : TripleProfile} {c t y s k : ℚ} (h : P.corner c t y s k) (d : ℝ) :
    0 ≤ P.slack c t y s k d := by
  obtain ⟨hk, hu, he⟩ := of_decide_eq_true h
  have hh := (Rat.cast_le (K := ℝ)).mpr he
  have hp := (Rat.cast_le (K := ℝ)).mpr hu
  simp only [Rat.cast_zero, Rat.cast_one, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_add,
    Rat.cast_sub, Rat.cast_div, Rat.cast_pow] at hh hp
  exact quadratic3 (Rat.cast_nonneg.mpr hk) hp hh d

def factorQ (P : TripleProfile) (s : ℚ) : ℚ := P.B * (1 + P.w * s) ^ 16

def low (P : TripleProfile) (a : ℚ) : ℚ :=
  if 0 ≤ 1 + P.w * a then P.factorQ a else 0

def high (P : TripleProfile) (a b : ℚ) : ℚ := max (P.factorQ a) (P.factorQ b)

private lemma factor_cast (P : TripleProfile) (s : ℚ) : (P.factorQ s : ℝ) = P.factor s := by
  simp [factorQ, factor]

private lemma factor_range {P : TripleProfile} {a b : ℚ} {s : ℝ}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (hs : a ≤ s) (hs' : s ≤ b) :
    (P.low a : ℝ) ≤ P.factor s ∧ P.factor s ≤ P.high a b ∧ 0 ≤ P.factor s := by
  have hd' : 0 ≤ P.factor s := P.factor_nonneg hb s
  have he (x : ℝ) : P.factor x = (P.B : ℝ) * |1 + P.w * x| ^ 16 := by
    rw [factor, (show Even (16 : ℕ) by decide).pow_abs]
  have hl := add_le_add_right (mul_le_mul_of_nonneg_left hs hw) (1 : ℝ)
  have hr := add_le_add_right (mul_le_mul_of_nonneg_left hs' hw) (1 : ℝ)
  refine ⟨?_, ?_, hd'⟩
  · unfold low
    split
    · rename_i h
      rw [factor_cast, factor, factor]
      have h' := (Rat.cast_nonneg (K := ℝ)).mpr h
      push_cast at h'
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h' hl _) hb
    · simpa using hd'
  · rw [high, Rat.cast_max, factor_cast, factor_cast, he, he, he]
    rcases le_total 0 (1 + P.w * s) with h | h
    · apply le_max_of_le_right
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonneg h).le.trans (hr.trans (le_abs_self _))) _) hb
    · apply le_max_of_le_left
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (abs_nonneg _) ((abs_of_nonpos h).le.trans
          ((neg_le_neg hl).trans (neg_le_abs _))) _) hb

def pt3 (v : ℤ) : ℚ := v / 100000

def slope (t_int : ℤ) : ℚ :=
  if t_int ≤ -100000000 then 0 else (99998 / 100000) * expQ (pt3 t_int)

def error3 (b : ℚ) : ℚ := (99998 / 100000) * 1e-11 * expQ (-0.19 * b)

def patch (P : TripleProfile) (a b : ℚ) (t_int : ℤ) : Bool :=
  let c := slope t_int
  let t := pt3 t_int
  let test := P.corner c t (error3 b)
  test a (P.low a) && test a (P.high a b) && test b (P.low a) && test b (P.high a b)

private lemma tangent3 (t_int : ℤ) (u : ℝ) :
    (slope t_int : ℝ) * (1 - pt3 t_int + u) ≤ 0.99998 * exp u := by
  unfold slope
  split
  · rw [Rat.cast_zero, zero_mul]; positivity
  have hp : (0 : ℝ) ≤ expQ (pt3 t_int) := by unfold expQ; positivity
  have hcast : ((99998 / 100000 : ℚ) : ℝ) = 0.99998 := by norm_num
  rw [Rat.cast_mul, hcast, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  calc (expQ (pt3 t_int) : ℝ) * (1 - pt3 t_int + u)
      ≤ (expQ (pt3 t_int) : ℝ) * exp (u - pt3 t_int) :=
        mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp (u - pt3 t_int)]) hp
    _ ≤ exp (pt3 t_int) * exp (u - pt3 t_int) :=
        mul_le_mul_of_nonneg_right (expQ_le_exp _) (exp_pos _).le
    _ = exp u := by rw [← exp_add, add_sub_cancel]

private lemma error3_le {b : ℚ} {s : ℝ} (h : s ≤ b) :
    (error3 b : ℝ) ≤ 0.99998 * 1e-11 * exp (-0.19 * s) := by
  have hcast : ((99998 / 100000 : ℚ) : ℝ) = 0.99998 := by norm_num
  simp only [error3, Rat.cast_mul, hcast, Rat.cast_ofScientific]
  refine mul_le_mul_of_nonneg_left ((expQ_le_exp _).trans ?_) (by norm_num)
  rw [exp_le_exp, Rat.cast_mul, Rat.cast_neg, Rat.cast_ofScientific]
  linarith

private lemma patch_le {P : TripleProfile} {x y z : ℝ} {a b : ℚ} {t_int : ℤ}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (h : P.patch a b t_int)
    (hx : a ≤ x + y + z) (hy : x + y + z ≤ b) :
    P.C + P.poly x y z ≤ tripleEnvelope P.z x y z := by
  simp only [patch, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h₁, h₂⟩, h₃⟩, h₄⟩ := h
  let s := x + y + z
  let d := x - s / 3
  obtain ⟨hk, hk', hp⟩ := factor_range hb hw hx hy
  have hu := between hx hy hk hk' hp (corner_le h₁ d) (corner_le h₂ d)
    (corner_le h₃ d) (corner_le h₄ d)
  change 0 ≤ P.slack (slope t_int) (pt3 t_int) (error3 b) s (P.factor s) d at hu
  have he2 : P.factor s * e2 x y z ≤ P.factor s * s ^ 2 / 3 - 3 * P.factor s * d ^ 2 / 4 := by
    have hmul := mul_le_mul_of_nonneg_left (e2_le_quad x y z) hp
    have hdist (F : ℝ) : F * (s ^ 2 / 3 - 3 * d ^ 2 / 4) = F * s ^ 2 / 3 - 3 * F * d ^ 2 / 4 := by
      ring
    change P.factor s * e2 x y z ≤ P.factor s * (s ^ 2 / 3 - 3 * d ^ 2 / 4) at hmul
    linarith [hmul, hdist (P.factor s)]
  have hexp_dist :
      (slope t_int : ℝ) * (1 - pt3 t_int + (1 + 2 * (P.z : ℝ)) * s / 3) +
        (slope t_int : ℝ) * (1 - (P.z : ℝ)) * d =
      (slope t_int : ℝ) * (1 - pt3 t_int + (x + P.z * (y + z))) := by
    unfold s d; ring
  have htan := tangent3 t_int (x + P.z * (y + z))
  have herr : (error3 b : ℝ) ≤ 0.99998 * 1e-11 * exp (-0.19 * s) := error3_le hy
  unfold poly tripleEnvelope
  unfold slack at hu
  change (P.C : ℝ) + ((P.A : ℝ) * s + P.factor s * e2 x y z) ≤
    0.99998 * (exp (x + (P.z : ℝ) * (y + z)) + 1e-11 * exp (-0.19 * s))
  linarith only [hu, he2, hexp_dist, htan, herr]

def grid (P : TripleProfile) (a : ℚ) : List (ℤ × ℤ) → Bool
  | [] => false
  | v :: vs =>
    P.patch a (pt3 v.1) v.2 && (decide (512 ≤ pt3 v.1) || P.grid (pt3 v.1) vs)

private lemma grid_le {P : TripleProfile} {x y z : ℝ} {a : ℚ} {vs : List (ℤ × ℤ)}
    (hb : (0 : ℝ) ≤ P.B) (hw : (0 : ℝ) ≤ P.w) (h : P.grid a vs)
    (hx : a ≤ x + y + z) (hy : x + y + z ≤ 512) :
    P.C + P.poly x y z ≤ tripleEnvelope P.z x y z := by
  induction vs generalizing a with
  | nil => simp [grid] at h
  | cons v vs ih =>
    simp only [grid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp, ht⟩ := h
    rcases le_total (x + y + z) (pt3 v.1 : ℝ) with hle | hle
    · exact patch_le hb hw hp hx hle
    rcases ht with ht | ht
    · exact patch_le hb hw hp hx (hy.trans (by exact_mod_cast ht))
    exact ih ht hle

private lemma poly_up_aux {c a b k16 s e : ℝ}
    (hc : c ≤ 1) (ha : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hs : 512 ≤ s) (hk : 1 ≤ k16) (he : e ≤ s ^ 2 / 3) :
    c + (a * s + b * k16 * e) ≤ 10 * k16 * s ^ 2 := by
  have hk0 : 0 ≤ k16 := by linarith
  have h1 : a * s ≤ s := mul_le_of_le_one_left (by linarith) ha
  have h2 : b * k16 * e ≤ b * k16 * (s ^ 2 / 3) :=
    mul_le_mul_of_nonneg_left he (mul_nonneg hb0 hk0)
  have h3 : b * k16 * (s ^ 2 / 3) ≤ k16 * s ^ 2 := by
    have : b * (s ^ 2 / 3) ≤ s ^ 2 := by nlinarith
    calc b * k16 * (s ^ 2 / 3) = k16 * (b * (s ^ 2 / 3)) := by ring
      _ ≤ k16 * s ^ 2 := mul_le_mul_of_nonneg_left this hk0
  have h4 : 1 + s ≤ 9 * k16 * s ^ 2 := by
    have : 1 + s ≤ 9 * (1 * s ^ 2) := by nlinarith
    calc 1 + s ≤ 9 * (1 * s ^ 2) := this
      _ ≤ 9 * (k16 * s ^ 2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right hk (by positivity)) (by norm_num)
      _ = 9 * k16 * s ^ 2 := by ring
  linarith

/-- Analytic bound for the positive sum tail `512 ≤ x + y + z` when `P.z = 37 / 100`
and `P.w = 8 / 1000`. -/
private lemma positive_tail_le {P : TripleProfile} {x y z : ℝ}
    (hz : P.z = 37 / 100) (hw : P.w = 8 / 1000)
    (hc : (P.C : ℝ) ≤ 1) (ha : (P.A : ℝ) ≤ 1)
    (hblo : (1 / 10 : ℝ) ≤ P.B) (hbhi : (P.B : ℝ) ≤ 1)
    (hs : 512 ≤ x + y + z) :
    P.C + P.poly x y z ≤ tripleEnvelope P.z x y z := by
  let s := x + y + z
  let d := x - s / 3
  have hs512 : 512 ≤ s := hs
  have hzp : (P.z : ℝ) = 0.37 := by rw [hz]; norm_num
  have hwp : (P.w : ℝ) = 0.008 := by rw [hw]; norm_num
  have hfac_pos : 0 ≤ P.factor s := P.factor_nonneg (by linarith) s
  have h5 : (5 : ℝ) ≤ 1 + P.w * s := by rw [hwp]; linarith
  have hfac_big : 2 ≤ P.factor s := by
    unfold factor
    calc (2 : ℝ) ≤ (1 / 10 : ℝ) * 5 ^ 16 := by norm_num
      _ ≤ (P.B : ℝ) * (1 + P.w * s) ^ 16 :=
          mul_le_mul hblo (pow_le_pow_left₀ (by norm_num) h5 16) (by positivity) (by linarith)
  have he2 := e2_le_quad x y z
  change s ^ 2 / 3 - 3 * d ^ 2 / 4 ≥ e2 x y z at he2
  have hrhs_nn : 0 ≤ tripleEnvelope P.z x y z := by unfold tripleEnvelope; positivity
  rcases le_or_gt d (-2 * s / 3 - 1) with hd | hd
  · have hdsq : (2 * s / 3 + 1) ^ 2 ≤ d ^ 2 := by
      have hnd : 2 * s / 3 + 1 ≤ -d := by linarith
      have := pow_le_pow_left₀ (by linarith) hnd 2
      simpa using this
    have he2_neg : e2 x y z ≤ -s := by nlinarith
    have hfs : P.factor s * e2 x y z ≤ -2 * s := by
      have h1 : P.factor s * e2 x y z ≤ P.factor s * (-s) :=
        mul_le_mul_of_nonneg_left he2_neg hfac_pos
      have h2 : 2 * s ≤ P.factor s * s :=
        mul_le_mul_of_nonneg_right hfac_big (by linarith)
      linarith
    have has : (P.A : ℝ) * s ≤ s := mul_le_of_le_one_left (by linarith) ha
    unfold poly
    change (P.C : ℝ) + ((P.A : ℝ) * s + P.factor s * e2 x y z) ≤ _
    linarith
  · have hu_ge : 0.16 * s - 0.63 ≤ x + (P.z : ℝ) * (y + z) := by
      rw [hzp]
      have hid : x + 0.37 * (y + z) = 0.58 * s + 0.63 * d := by unfold s d; ring
      rw [hid]
      linarith
    let t := 1 + (0.16 * s - 0.63) / 36
    have ht_ge : 1 + 0.0043 * s ≤ t := by unfold t; linarith
    have ht_pos : 0 ≤ 1 + 0.0043 * s := by linarith
    have htsq1 : 2 * (1 + (P.w : ℝ) * s) ≤ t ^ 2 := by
      have h1 : (1 + 0.0043 * s) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht_pos ht_ge 2
      rw [hwp]
      nlinarith
    have htsq2 : 0.016 * s ≤ t ^ 2 := by
      have h1 : (1 + 0.0043 * s) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ ht_pos ht_ge 2
      nlinarith
    have hpow16 : (2 * (1 + (P.w : ℝ) * s)) ^ 16 ≤ (t ^ 2) ^ 16 :=
      pow_le_pow_left₀ (by rw [hwp]; positivity) htsq1 16
    have hpow2 : (0.016 * s) ^ 2 ≤ (t ^ 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) htsq2 2
    have hprod : 16 * ((1 + (P.w : ℝ) * s) ^ 16 * s ^ 2) ≤ t ^ 36 := by
      have halg (u16 t2_16 t2_2 : ℝ) (h1 : (2 : ℝ) ^ 16 * u16 ≤ t2_16)
          (h2 : (0.016 : ℝ) ^ 2 * s ^ 2 ≤ t2_2) (hu16 : 0 ≤ u16) :
          16 * (u16 * s ^ 2) ≤ t2_16 * t2_2 := by
        have ht16_nn : 0 ≤ t2_16 := (mul_nonneg (by norm_num) hu16).trans h1
        have hmul := mul_le_mul h1 h2 (by positivity) ht16_nn
        have hcoef : (16 : ℝ) ≤ (2 : ℝ) ^ 16 * (0.016 : ℝ) ^ 2 := by norm_num
        have hnn : 0 ≤ u16 * s ^ 2 := mul_nonneg hu16 (sq_nonneg s)
        exact (mul_le_mul_of_nonneg_right hcoef hnn).trans
          ((show ((2 : ℝ) ^ 16 * (0.016 : ℝ) ^ 2) * (u16 * s ^ 2) =
            ((2 : ℝ) ^ 16 * u16) * ((0.016 : ℝ) ^ 2 * s ^ 2) by ring).trans_le hmul)
      have hpow_eq : (t ^ 2) ^ 16 * (t ^ 2) ^ 2 = t ^ 36 := by
        rw [← pow_add, ← pow_mul]
      rw [← hpow_eq]
      have hp1 : (2 : ℝ) ^ 16 * (1 + (P.w : ℝ) * s) ^ 16 ≤ (t ^ 2) ^ 16 := by
        rwa [mul_pow] at hpow16
      have hp2 : (0.016 : ℝ) ^ 2 * s ^ 2 ≤ (t ^ 2) ^ 2 := by
        rwa [mul_pow] at hpow2
      exact halg ((1 + (P.w : ℝ) * s) ^ 16) ((t ^ 2) ^ 16) ((t ^ 2) ^ 2) hp1 hp2
        (Even.pow_nonneg (by decide : Even 16) _)
    have hexp : t ^ 36 ≤ exp (x + (P.z : ℝ) * (y + z)) := by
      calc t ^ 36
          ≤ (exp ((0.16 * s - 0.63) / 36)) ^ 36 := by
            apply pow_le_pow_left₀ (by linarith)
            unfold t; rw [add_comm]; exact add_one_le_exp _
        _ = exp (0.16 * s - 0.63) := by rw [← exp_nat_mul]; congr 1; ring
        _ ≤ exp (x + (P.z : ℝ) * (y + z)) := exp_le_exp.mpr hu_ge
    have he2_s : e2 x y z ≤ s ^ 2 / 3 := by
      have : 0 ≤ 3 * d ^ 2 / 4 := by positivity
      linarith
    have h16_one : (1 : ℝ) ≤ (1 + (P.w : ℝ) * s) ^ 16 := one_le_pow₀ (by linarith)
    have hpoly_up : (P.C : ℝ) + P.poly x y z ≤ 10 * ((1 + (P.w : ℝ) * s) ^ 16 * s ^ 2) := by
      unfold poly factor
      rw [← mul_assoc 10]
      exact poly_up_aux hc ha (by linarith : (0 : ℝ) ≤ P.B) hbhi hs512 h16_one he2_s
    have h16_ex : 16 * ((1 + (P.w : ℝ) * s) ^ 16 * s ^ 2) ≤ exp (x + (P.z : ℝ) * (y + z)) :=
      hprod.trans hexp
    have hfin (cp ks ex eg : ℝ) (h1 : cp ≤ 10 * ks)
        (h2 : 16 * ks ≤ ex) (h4 : 0 ≤ eg) (hks : 0 ≤ ks) :
        cp ≤ 0.99998 * (ex + eg) := by
      linarith only [h1, h2, h4, hks]
    exact hfin ((P.C : ℝ) + P.poly x y z) ((1 + (P.w : ℝ) * s) ^ 16 * s ^ 2)
      (exp (x + (P.z : ℝ) * (y + z))) (1e-11 * exp (-0.19 * s))
      hpoly_up h16_ex (by positivity)
      (mul_nonneg (Even.pow_nonneg (by decide : Even 16) _) (sq_nonneg s))

/-- Validity conditions for a symmetric three-color polynomial comparison. -/
structure Valid (P : TripleProfile) : Prop where
  zlo : (0.2 : ℝ) ≤ P.z
  zhi : (P.z : ℝ) < 1
  clo : (0 : ℝ) ≤ P.C
  chi : (P.C : ℝ) ≤ 1
  alo : (0 : ℝ) ≤ P.A
  ahi : (P.A : ℝ) ≤ 1
  blo : (0 : ℝ) ≤ P.B
  bhi : (P.B : ℝ) ≤ 1
  wlo : (0 : ℝ) ≤ P.w
  whi : (P.w : ℝ) ≤ 0.25
  compact : ∀ {x y z : ℝ}, |x| ≤ 1024 → |y| ≤ 1024 → |z| ≤ 1024 →
    P.C + P.poly x y z ≤ tripleEnvelope P.z x y z

def check (P : TripleProfile) (vs : List (ℤ × ℤ)) : Bool :=
  decide (P.z = 37 / 100 ∧ P.w = 8 / 1000 ∧
    0 ≤ P.C ∧ P.C ≤ 1 ∧ 0 ≤ P.A ∧ P.A ≤ 1 ∧
    (1 / 10 : ℚ) ≤ P.B ∧ P.B ≤ 1) && P.grid (-3072) vs

theorem check_sound {P : TripleProfile} {vs : List (ℤ × ℤ)} (h : P.check vs) : P.Valid := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hz, hw, hc, hc', ha, ha', hb10, hb'⟩, hgrid⟩ := h
  have hb₀ : (0 : ℝ) ≤ P.B := by
    have : (1 / 10 : ℝ) ≤ P.B := by simpa using (Rat.cast_le (K := ℝ)).mpr hb10
    linarith
  have hw₀ : (0 : ℝ) ≤ P.w := by rw [hw]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hb₀, ?_, hw₀, ?_, ?_⟩
  · rw [hz]; norm_num
  · rw [hz]; norm_num
  · exact_mod_cast hc
  · exact_mod_cast hc'
  · exact_mod_cast ha
  · exact_mod_cast ha'
  · exact_mod_cast hb'
  · rw [hw]; norm_num
  · intro x y z hx hy hz_abs
    obtain ⟨hxl, _⟩ := abs_le.mp hx
    obtain ⟨hyl, _⟩ := abs_le.mp hy
    obtain ⟨hzl, _⟩ := abs_le.mp hz_abs
    rcases le_or_gt (x + y + z) 512 with hle | hgt
    · apply grid_le hb₀ hw₀ hgrid _ hle
      push_cast; linarith
    · exact positive_tail_le hz hw (by exact_mod_cast hc') (by exact_mod_cast ha')
        (by simpa using (Rat.cast_le (K := ℝ)).mpr hb10) (by exact_mod_cast hb') hgt.le

end TripleProfile

end TruthMines.Results.ThreeColorDiagonalRamsey
