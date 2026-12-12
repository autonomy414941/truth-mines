import TruthMines.UnitDistanceDensity5D.HypermetricSamples
import TruthMines.UnitDistanceDensity5D.HypermetricPairs

/-!
# The angular minorant between radial grid points

For two fixed grid radii the cosine of their angle is affine in the squared distance.
A pair of rows therefore gives a quadratic minorant to check on an interval. We check the
endpoints and the multiples of 30 inside it, with squared distances scaled by 900.
-/

namespace TruthMines.UnitDistanceDensity5D.Hypermetric

noncomputable section

structure Feature where
  a : ℝ
  b : ℝ
  c : ℝ
  u : ℝ

def feature (i : ℕ) : Feature :=
  ⟨(row i).a/1000000, (row i).b/1000000, (row i).c/1000000, (row i).u/1000000⟩

def center : ℝ := 921193/1000000

def allowance (v : Feature) (k : ℝ) : ℝ :=
  (2-center^2)/(2*k) + (k-1)*v.u + center*v.a - (v.a^2 + v.b^2 + v.c^2)/2

def minor (v w : Feature) (t : ℝ) : ℝ :=
  v.u + w.u + v.a*w.a + v.b*w.b*t + v.c*w.c*((5*t^2-1)/4)

theorem minor_symm (v w : Feature) (t : ℝ) : minor v w t = minor w v t := by
  unfold minor
  ring

theorem single_bound {i k : ℕ} (hi : i ≤ 60) (hk : k ∈ Set.Icc 1 11) :
    (row i).hi/(1000000 : ℝ) + 50/100000 ≤ allowance (feature i) k := by
  have hc := List.all_eq_true.mp (List.all_eq_true.mp singles i (List.mem_range.mpr (by omega)))
    (k-1) (List.mem_range.mpr (by have := hk.2; omega))
  rw [Nat.sub_add_cancel hk.1] at hc
  have hc' := of_decide_eq_true hc
  let v := row i
  have h : 2 * (k : ℝ) * (1000000*(v.hi+500 : ℝ) - 921193*v.a - (k-1 : ℝ)*v.u*1000000) +
      k*((v.a : ℝ)^2+(v.b : ℝ)^2+(v.c : ℝ)^2) + 921193^2 ≤ 2000000000000 := by
    exact_mod_cast hc'
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk.1
  dsimp [v, allowance, feature, center] at h ⊢
  field_simp
  linarith

private def spanDen (i j : ℕ) : ℝ := ↑(max 1 (2*i*j : ℕ))
private def offset (i j : ℕ) : ℝ := ↑(i*i+j*j : ℕ)

private theorem span_pos (i j : ℕ) : 0 < spanDen i j := by
  unfold spanDen
  positivity

private theorem node_bound {i j z : ℕ} {lo : ℤ} (h : test i j z lo = true) :
    minor (feature i) (feature j) ((offset i j-z)/spanDen i j) + 16/10000 ≤
      (lo : ℝ)/1000000 := by
  let v := row i
  let w := row j
  let d := spanDen i j
  let e := offset i j
  have hd : 0 < d := span_pos i j
  have hc :
      (4 * ((v.a : ℝ)*w.a + (v.u+w.u+1600 : ℝ)*1000000) - v.c*w.c)*d*d +
        (4*v.b*w.b*d + 5*v.c*w.c*(e-z))*(e-z) ≤ 4000000*lo*d*d := by
    dsimp [d, e, spanDen, offset]
    exact_mod_cast of_decide_eq_true h
  change minor (feature i) (feature j) ((e-z)/d) + _ ≤ _
  dsimp [feature, minor, v, w] at hc ⊢
  field_simp
  linarith only [hc]

private theorem node {i j z : ℕ} {lo : ℤ} (h : test i j z lo = true)
    (hl : (lo : ℝ)/1000000 ≤ value (z/900)) :
    minor (feature i) (feature j) ((offset i j-z)/spanDen i j) + 16/10000 ≤
      value (z/900) := (node_bound h).trans hl

private theorem between {a b z d e : ℝ} (v w : Feature) (hd : 0 < d)
    (hc : -(v.c*w.c) ≤ d^2/5000000)
    (ha : 0 ≤ a) (haz : a ≤ z) (hzb : z ≤ b) (hw : b-a ≤ 30)
    (hl : minor v w ((e-a)/d) + 16/10000 ≤ value (a/900))
    (hr : minor v w ((e-b)/d) + 16/10000 ≤ value (b/900)) :
    minor v w ((e-z)/d) + 98/100000 ≤ value (z/900) := by
  rcases (haz.trans hzb).eq_or_lt with he | hab
  · have : a = z := by linarith
    subst z
    linarith
  let p := (z-a)/(b-a)
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr ((div_le_one (by linarith : 0 < b-a)).mpr (by linarith))
  have hz : (1-p)*a + p*b = z := by dsimp [p]; field_simp; ring
  have hv := value_concave.2 (show a/900 ∈ Set.Ici (0 : ℝ) by exact div_nonneg ha (by norm_num))
    (show b/900 ∈ Set.Ici (0 : ℝ) by exact Set.mem_Ici.mpr (by linarith))
    hp' hp (sub_add_cancel _ _)
  simp only [smul_eq_mul, show (1-p)*(a/900)+p*(b/900) = z/900 by linarith] at hv
  have hvar : (1-p)*a^2+p*b^2-z^2 = (z-a)*(b-z) := by
    linear_combination (a+b)*hz
  have hgap : (z-a)*(b-z) ≤ 225 := by
    nlinarith [sq_nonneg (a+b-2*z), mul_nonneg (by linarith : 0 ≤ b-a+30)
      (by linarith : 0 ≤ 30-(b-a))]
  have hlow : -(v.c*w.c)/d^2 ≤ 1/5000000 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have hq : minor v w ((e-z)/d) - ((1-p)*minor v w ((e-a)/d) + p*minor v w ((e-b)/d)) =
      5/4 * (-(v.c*w.c)/d^2) * ((z-a)*(b-z)) := by
    rw [← hvar]
    unfold minor
    field_simp
    linear_combination (4*v.b*w.b*d + 10*v.c*w.c*e)*hz
  have hq' := mul_le_mul_of_nonneg_right hlow
    (mul_nonneg (sub_nonneg.mpr haz) (sub_nonneg.mpr hzb))
  linarith only [hq, hq', hvar, hgap, hv, mul_le_mul_of_nonneg_left hl hp',
    mul_le_mul_of_nonneg_left hr hp]

private theorem on_interval {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 60)
    (h : check i j = true) {z : ℝ}
    (hl : (↑((j-i)^2 : ℕ) : ℝ) ≤ z) (hr : z ≤ (↑((i+j)^2 : ℕ) : ℝ)) :
    minor (feature i) (feature j) ((offset i j-z)/spanDen i j) + 98/100000 ≤ value (z/900) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc, hleft⟩, hright⟩, hmid⟩ := h
  let l := (j-i)^2
  let r := (i+j)^2
  let k := ⌊z/30⌋₊
  let a := max l (30*k)
  let b := min r (30*(k+1))
  have hz0 : 0 ≤ z := le_trans (Nat.cast_nonneg _) hl
  have hk : (↑(30*k : ℕ) : ℝ) ≤ z := by
    push_cast
    linarith [show (k : ℝ) ≤ z/30 from Nat.floor_le (by positivity)]
  have hk' : z ≤ (↑(30*(k+1) : ℕ) : ℝ) := by
    push_cast
    linarith [show z/30 < (k : ℝ)+1 from Nat.lt_floor_add_one _]
  have ha : (a : ℝ) ≤ z := by
    rw [show (a : ℝ) = max (l : ℝ) ↑(30*k : ℕ) by simp [a]]
    exact max_le hl hk
  have hb : z ≤ (b : ℝ) := by
    rw [show (b : ℝ) = min (r : ℝ) ↑(30*(k+1) : ℕ) by simp [b]]
    exact le_min hr hk'
  have hpoint (m : ℕ) (hm : l ≤ 30*m) (hm' : 30*m ≤ r) :
      minor (feature i) (feature j) ((offset i j-↑(30*m : ℕ))/spanDen i j) +
        16/10000 ≤ value ((30*m : ℕ)/900 : ℝ) := by
    have H := List.all_eq_true.mp hmid (m-l/30) (List.mem_range.mpr (by
      change m-l/30 < r/30+1-l/30
      omega))
    dsimp [l] at hm H
    simp only [show m-(j-i)^2/30+(j-i)^2/30 = m by omega, Bool.or_eq_true, decide_eq_true_eq,
      not_lt.mpr hm, false_or] at H
    exact node H (floor_le m)
  refine between (feature i) (feature j) (span_pos i j) ?_ (Nat.cast_nonneg a) ha hb ?_ ?_ ?_
  · have he : -((row i).c : ℝ) * (row j).c ≤ 200000 * (spanDen i j)^2 := by
      unfold spanDen
      rw [neg_mul]
      exact_mod_cast hc
    dsimp [feature]
    linarith
  · have hw : b ≤ a + 30 := by dsimp [b,a]; omega
    exact sub_le_iff_le_add'.mpr (by exact_mod_cast hw)
  · rcases max_choice l (30*k) with h | h
    · change a = l at h
      rw [h]
      have he := square_le (j-i)
      simp only [show j-i ≤ 60 by omega, ↓reduceIte] at he
      exact node hleft he
    · change a = 30*k at h
      rw [h]
      exact hpoint k (by dsimp [a] at h; omega) (by
        have hle : a ≤ r := by exact_mod_cast ha.trans hr
        omega)
  · rcases min_choice r (30*(k+1)) with h | h
    · change b = r at h
      rw [h]
      exact node hright (square_le (i+j))
    · change b = 30*(k+1) at h
      rw [h]
      exact hpoint (k+1) (by
        have hle : l ≤ b := by exact_mod_cast hl.trans hb
        omega) (by dsimp [b] at h; omega)

/-- Index 60 is the entire unbounded final interval. -/
def Grid (i : ℕ) (r : ℝ) : Prop :=
  i ≤ 60 ∧ (r = i/30 ∨ (i = 60 ∧ 2 ≤ r))

theorem Grid.lower {i : ℕ} {r : ℝ} (h : Grid i r) : (i : ℝ)/30 ≤ r := by
  rcases h.2 with he | ⟨rfl, hr⟩
  · exact he.ge
  · norm_num
    linarith

theorem Grid.nonneg {i : ℕ} {r : ℝ} (h : Grid i r) : 0 ≤ r :=
  le_trans (by positivity) h.lower

theorem grid_single {i k : ℕ} {r : ℝ} (h : Grid i r) (hk : k ∈ Set.Icc 1 11) :
    smooth r + 50/100000 ≤ allowance (feature i) k := by
  refine le_trans (add_le_add_left ?_ _) (single_bound h.1 hk)
  rcases h.1.eq_or_lt with he | hi
  · subst i
    have hr : 2 ≤ r := by have := h.lower; norm_num at this; linarith
    rw [show (row 60).hi = 56000 by decide]
    norm_num
    linarith [tail_upper hr]
  · rw [h.2.resolve_right (by omega)]
    exact smooth_le_hi i hi

private theorem far_const (i : ℕ) (t t' : ℝ) :
    minor (feature i) (feature 60) t = minor (feature i) (feature 60) t' := by
  simp [minor, feature, show (row 60).b = 0 by decide, show (row 60).c = 0 by decide]

theorem unit_scale {x : Space5} (hx : ‖x‖ = 1) {r : ℝ} (hr : 0 ≤ r) : ‖r • x‖ = r := by
  rw [norm_smul, hx, Real.norm_eq_abs, abs_of_nonneg hr, mul_one]

private theorem check_pair {i j : ℕ} (hij : i ≤ j) (hj : j ≤ 60) : check i j = true := by
  have h := List.all_eq_true.mp (pairs i (hij.trans hj)) j (List.mem_range.mpr (by omega))
  simpa only [Bool.or_eq_true, decide_eq_true_eq, not_lt.mpr hij, false_or] using h

theorem grid_pair {i j : ℕ} {r s : ℝ} (hr : Grid i r) (hs : Grid j s)
    {x y : Space5} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    minor (feature i) (feature j) (inner ℝ x y) + 98/100000 ≤
      smooth (dist (r • x) (s • y)) := by
  wlog hij : i ≤ j generalizing i j r s x y
  · rw [minor_symm, real_inner_comm, dist_comm]
    exact this hs hr hy hx (le_of_not_ge hij)
  have hc := check_pair hij hs.1
  have hjle := hs.1
  let R := dist (r • x) (s • y)
  let z := 900*R^2
  have hn : 0 ≤ R := dist_nonneg
  have hr' := unit_scale hx hr.nonneg
  have hs' := unit_scale hy hs.nonneg
  have hl : (↑((j-i)^2 : ℕ) : ℝ) ≤ z := by
    rw [Nat.cast_pow, Nat.cast_sub hij]
    have h : (j : ℝ) - i ≤ 30*R := by
      rcases hr.2 with he | ⟨hi, _⟩
      · have hb := dist_triangle (s • y) (r • x) 0
        rw [dist_zero_right, dist_zero_right, hr', hs', dist_comm] at hb
        change s ≤ R + r at hb
        linarith [hs.lower]
      · have : i = j := by have := hs.1; omega
        rw [this]
        linarith
    dsimp [z]
    nlinarith [sq_le_sq' (by linarith [show (i : ℝ) ≤ j by exact_mod_cast hij] :
      -(30*R) ≤ (j : ℝ) - i) h]
  by_cases hu : z ≤ (↑((i+j)^2 : ℕ) : ℝ)
  · have hb := on_interval hij hs.1 hc hl hu
    have hv : value (z/900) = smooth R := by
      rw [value, show z/900 = R^2 by dsimp [z]; ring, Real.sqrt_sq hn]
    rw [hv] at hb
    suffices he : minor (feature i) (feature j) (inner ℝ x y) =
        minor (feature i) (feature j) ((offset i j-z)/spanDen i j) by
      rw [he]
      exact hb
    by_cases hj : j = 60
    · subst j
      exact far_const _ _ _
    by_cases hi : i = 0
    · subst i
      simp [minor, feature, show (row 0).b = 0 by decide, show (row 0).c = 0 by decide]
    congr 1
    rw [eq_div_iff (span_pos i j).ne', spanDen, max_eq_right (by
      have : 0 < j := by omega
      exact Nat.succ_le_of_lt (by positivity)), offset]
    dsimp [z, R]
    rw [dist_eq_norm, norm_sub_sq_real, hr', hs', real_inner_smul_left, real_inner_smul_right,
      hr.2.resolve_right (by omega), hs.2.resolve_right (by omega)]
    push_cast
    ring
  have hfar : (↑(i+j : ℕ) : ℝ) < 30*R := by
    rw [Nat.cast_pow] at hu
    by_contra! h
    have hh := pow_le_pow_left₀ (by positivity) h 2
    dsimp [z] at hu
    nlinarith
  push_cast at hfar
  have hj : j = 60 := by
    by_contra hj
    have hb := dist_triangle (r • x) 0 (s • y)
    rw [dist_zero_right, dist_zero_left, hr', hs'] at hb
    change R ≤ r+s at hb
    linarith [hr.2.resolve_right (by omega), hs.2.resolve_right (by omega)]
  subst j
  have ht := (tail (show 9/5 ≤ R by norm_num at hfar; linarith [Nat.cast_nonneg (α := ℝ) i])).1
  simp only [check, Bool.and_eq_true] at hc
  have hb := node_bound hc.1.2
  rw [far_const _ _ (inner ℝ x y)] at hb
  have hlow : (if i + 60 ≤ 60 then (row (i+60)).lo else 26000) = 26000 := by
    split
    · have : i = 0 := by omega
      subst i
      decide
    · rfl
  rw [hlow] at hb
  norm_num at hb
  change _ ≤ smooth R
  linarith

end

end TruthMines.UnitDistanceDensity5D.Hypermetric
