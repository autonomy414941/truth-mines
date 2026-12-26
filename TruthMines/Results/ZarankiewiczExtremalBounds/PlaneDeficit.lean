module

public import TruthMines.Results.ZarankiewiczExtremalBounds.PlaneTangents

/-!
# Transferring the Roman bound to orders below a projective plane

Let `N = q²+q+1`. For `4 ≤ t` and `t² ≤ q`, the maximum weight at order
`N-t` is at most `(q+1)(N-2t)` plus the rounded-down Roman bound at order
`t`. No plane or prime power is assumed. The parameter `m+1` is the
discrete tangent index at order `t`.
-/

@[expose] public section

namespace TruthMines.Results.ZarankiewiczExtremalBounds

namespace PlaneDeficit

variable {q t m z : ℤ}

private theorem lower_end (ht : 4 ≤ t) (hm : 1 ≤ m) (hm₁ : m^2+m+1 ≤ t)
    (hz : t*(m^2+3*m+t+1) ≤ 2*(m+1)*z) :
    2*t ≤ z ∧ (m+2)*t - (m^2+m+1) ≤ z := by
  have ha : 2*m+2 ≤ t := by
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h
    · omega
    · nlinarith
  have hb : (m+2)*t - (m^2+m+1) ≤ z := by
    apply le_of_mul_le_mul_left _ (show 0 < 2*(m+1) by omega)
    linarith only [hz, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hm₁)]
  exact ⟨by nlinarith, hb⟩

/-- At the target excess, the residual quadratic has roots `(m+2)t`
and `(m+2)t-(m²+m+1)`. The Roman bound lies between them. -/
private theorem residual (ht : 4 ≤ t) (hq : t^2 ≤ q) (hm : 1 ≤ m)
    (hm₁ : m^2+m+1 ≤ t) (hm₂ : t ≤ m^2+3*m+3)
    (hz : t*(m^2+3*m+t+1) ≤ 2*(m+1)*z) (hz' : z ≤ t^2)
    (hinterior : t*(m^2+3*m+t+1) = 2*(m+1)*z →
      2*m+2 < t ∧ m^2+m+1 < t ∧ t < m^2+3*m+3) :
    (z-(m+2)*t)*(z-(m+2)*t+(m^2+m+1)) <
      (q+1-t+m)*(2*(m+1)*z-t*(m^2+3*m+t+1)) := by
  have hqt : 4*t ≤ q := by nlinarith
  rcases hz.eq_or_lt with he | hz
  · obtain ⟨hl, ha, hb⟩ := hinterior he
    have hu : z < (m+2)*t := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(m+1) by omega)
      linarith only [he, mul_pos (show 0 < t by omega) (sub_pos.mpr hb)]
    have hv : (m+2)*t-(m^2+m+1) < z := by
      apply lt_of_mul_lt_mul_left _ (show 0 ≤ 2*(m+1) by omega)
      linarith only [he, mul_pos (sub_pos.mpr ha) (sub_pos.mpr hl)]
    rw [he, sub_self, mul_zero]
    exact mul_neg_of_neg_of_pos (by omega) (by omega)
  rcases le_or_gt z ((m+2)*t) with h | h
  · have hl := (lower_end ht hm hm₁ hz.le).2
    exact lt_of_le_of_lt (mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega))
      (mul_pos (by omega) (by omega))
  · have hu : 2*(m+1)*(z-(m+2)*t) ≤ 2*(m+1)*z-t*(m^2+3*m+t+1) := by
      linarith only [mul_le_mul_of_nonneg_left hm₂ (show 0 ≤ t by omega)]
    have hv : z-(m+2)*t+(m^2+m+1) < (q+1-t+m)*(2*(m+1)) := by
      nlinarith [mul_nonneg (show 0 ≤ q+1-t+m by omega) (show 0 ≤ m by omega)]
    linarith only [mul_lt_mul_of_pos_left hv (sub_pos.mpr h),
      mul_le_mul_of_nonneg_left hu (show 0 ≤ q+1-t+m by omega)]

/-- Expand the one-sided incidence inequality around `h = n-t(q+1)+z`.
The actual count differs from this centre by `D-G`. The two degree
penalties absorb that error, including its square. -/
private theorem impossible {n h P G D : ℤ} (ht : 4 ≤ t) (hq : t^2 ≤ q)
    (hm : 1 ≤ m) (hm₁ : m^2+m+1 ≤ t) (hm₂ : t ≤ m^2+3*m+3)
    (hz : t*(m^2+3*m+t+1) ≤ 2*(m+1)*z)
    (hinterior : t*(m^2+3*m+t+1) = 2*(m+1)*z →
      2*m+2 < t ∧ m^2+m+1 < t ∧ t < m^2+3*m+3)
    (hn : n = q^2+q+1-t) (hp : P = n-t*(q+1)+z+D) (hh : h = P-G)
    (hd : 0 ≤ D) (hg : 0 ≤ G) (hp' : P + t*(q+1) ≤ n + t^2) (hg' : G ≤ t^2)
    (hi : let b := q+1-t
          (2*(b+m)+2*m*q)*(q*h+P) + m*(2*b+m+1)*h + m*(2*b-m+1)*G + h ≤
            h^2 + (b+m)*(b+m+1)*n + 2*m*(q-1)*D + 2*m*((n-1)*h+(q*h+P))) :
    False := by
  have hz' : z+D ≤ t^2 := by omega
  have hr := residual ht hq hm hm₁ hm₂ hz (by omega) hinterior
  have hzt := (lower_end ht hm hm₁ hz).1
  have hqt : 4*t ≤ q := by nlinarith
  have hmt : m^2+3*m ≤ 2*t := by nlinarith
  have hmt' : m ≤ t := by nlinarith
  let A := 2*z+D-G+1-m^2-3*m-4*t
  have hA : A ≤ 2*(q+1-t+m) := by unfold A; omega
  have hB : -A ≤ m*(2*(q+1-t)-m+1) := by
    have hu : 2*(q+1-t) ≤ m*(2*(q+1-t)-m+1) := by
      nlinarith [mul_nonneg (show 0 ≤ m-1 by omega) (show 0 ≤ 2*(q+1-t)-m by omega)]
    unfold A
    omega
  have hu := mul_le_mul_of_nonneg_right hA hd
  have hv := mul_le_mul_of_nonneg_right hB hg
  dsimp only [A] at hu hv
  dsimp only at hi
  rw [hh, hp, hn] at hi
  linarith only [hi, hr, hu, hv]

private theorem upper {q t m n z : ℕ} (ht : 4 ≤ t) (hq : t^2 ≤ q) (hm : 1 ≤ m)
    (hm₁ : m^2+m+1 ≤ t) (hm₂ : t ≤ m^2+3*m+3)
    (hn : n+t = q^2+q+1) (hz : t*(m^2+3*m+t+1) ≤ 2*(m+1)*z)
    (hinterior : t*(m^2+3*m+t+1) = 2*(m+1)*z →
      2*m+2 < t ∧ m^2+m+1 < t ∧ t < m^2+3*m+3) {M : BinaryMatrix n}
    (hM : RectangleFree M) (he : totalOnes M + t*(q+1) = (q+1)*n+z) : False := by
  have hqt : 4*t ≤ q := by nlinarith
  have hmn : m ≤ q+1-t := by omega
  have hw : (q+1)*n + 2*t ≤ totalOnes M + t*(q+1) := by
    rw [he]
    apply Nat.add_le_add_left
    zify at ht hm hm₁ hz ⊢
    exact (lower_end ht hm hm₁ hz).1
  obtain ⟨h, P, G, D, hh, hp, hp', hg', hi⟩ := one_side hM ht hq hn hw hmn
  have hs : h*(h-1)+h = h^2 := by cases h <;> simp; ring
  have hi' := Nat.add_le_add_right hi h
  have hu : (2*((q+1-t)+m)+2*m*q)*(q*h+P) + m*(2*(q+1-t)+m+1)*h +
      m*(2*(q+1-t)-m+1)*G + h ≤
      h^2 + ((q+1-t)+m)*((q+1-t)+m+1)*n + 2*m*(q-1)*D + 2*m*((n-1)*h+(q*h+P)) := by
    linarith only [hi', hs]
  zify [show t ≤ q+1 by omega, show 1 ≤ n by omega, show 1 ≤ q by omega,
    show m ≤ 2*(q+1-t) by omega] at hu ht hq hm hm₁ hm₂ hn hz hinterior he hh hp hp' hg'
  exact impossible ht hq hm hm₁ hm₂ hz hinterior (by linarith only [hn]) (by linarith only [hp, he])
    (by omega) (by omega) (by omega) hp' hg' hu

/-- Test a proposed integral additive term. The strict interior of a
tangent interval also excludes equality in the rational Roman bound. -/
theorem transfer {q t m B : ℕ} (ht : 4 ≤ t) (hq : t^2 ≤ q)
    (hm : 1 ≤ m) (hm₁ : m^2+m+1 ≤ t) (hm₂ : t ≤ m^2+3*m+3)
    (hB : t*(m^2+3*m+t+1) ≤ 2*(m+1)*(B+1))
    (hi : t*(m^2+3*m+t+1) = 2*(m+1)*(B+1) →
      2*m+2 < t ∧ m^2+m+1 < t ∧ t < m^2+3*m+3) :
    ZarankiewiczRectangleFreeUpper (q^2+q+1-t) ((q+1)*(q^2+q+1-2*t) + B) := by
  intro M hM
  by_contra! h
  have hqt : 4*t ≤ q := by nlinarith
  let z := totalOnes M - (q+1)*(q^2+q+1-2*t)
  have hz : B+1 ≤ z := by unfold z; omega
  have hz' := Nat.mul_le_mul_left (2*(m+1)) hz
  have he : (q^2+q+1-2*t)+t = q^2+q+1-t := by omega
  apply upper ht hq hm hm₁ hm₂ (by omega) (hB.trans hz') (fun hh => hi (by omega)) hM
  have hh := congrArg ((q+1) * ·) he
  rw [mul_add, mul_comm (q+1) t] at hh
  have haz : (q+1)*(q^2+q+1-2*t)+z = totalOnes M :=
    Nat.add_sub_of_le ((Nat.le_add_right _ _).trans h.le)
  linarith only [haz, hh]

end PlaneDeficit

/-- For every integer `q ≥ t²`, transfer the optimal discrete pair-count
bound at order `t` to order `q²+q+1-t`. -/
theorem zarankiewicz_below_plane {q t m : ℕ} (ht : 4 ≤ t) (hq : t^2 ≤ q)
    (hm : 1 ≤ m) (hm₁ : m^2+m+1 ≤ t) (hm₂ : t ≤ m^2+3*m+3) :
    ZarankiewiczRectangleFreeUpper (q^2+q+1-t)
      ((q+1)*(q^2+q+1-2*t) + t*(m^2+3*m+t+1)/(2*(m+1))) := by
  have hg (a b : ℕ) (hb : 0 < b) : a < b*(a/b+1) := by
    rw [mul_comm b, ← Nat.div_lt_iff_lt_mul hb]
    omega
  have h := hg (t*(m^2+3*m+t+1)) (2*(m+1)) (by omega)
  exact PlaneDeficit.transfer ht hq hm hm₁ hm₂ h.le (fun he => (h.ne he).elim)

/-- In an open tangent interval with `t > 4`, the rational bound is strict.
This saves one when the quotient is integral. -/
theorem zarankiewicz_below_plane_strict {q t m : ℕ} (ht : 4 < t) (hq : t^2 ≤ q)
    (hm : 1 ≤ m) (hm₁ : m^2+m+1 < t) (hm₂ : t < m^2+3*m+3) :
    ZarankiewiczRectangleFreeUpper (q^2+q+1-t)
      ((q+1)*(q^2+q+1-2*t) + (t*(m^2+3*m+t+1)-1)/(2*(m+1))) := by
  apply PlaneDeficit.transfer ht.le hq hm hm₁.le hm₂.le
  · have hg (a b : ℕ) (hb : 0 < b) : a ≤ b*((a-1)/b+1) := by
      have hh : a-1 < b*((a-1)/b+1) := by
        rw [mul_comm b, ← Nat.div_lt_iff_lt_mul hb]
        omega
      omega
    exact hg _ _ (by omega)
  · intro _
    refine ⟨?_, hm₁, hm₂⟩
    rcases (show m = 1 ∨ 2 ≤ m by omega) with rfl | h
    · omega
    · nlinarith

end TruthMines.Results.ZarankiewiczExtremalBounds
