module

public import TruthMines.Results.PolynomialPegs.Rates
public import TruthMines.Results.PolynomialPegs.Stretch

@[expose] public noncomputable section

namespace TruthMines.PolynomialPegs
open Set Filter Topology
open Real (exp)

variable {p q ρ N L μ : ℝ} {f : ℝ → ℝ}

theorem forceEarly (h : Slow f) (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    {γ : ℝ} (hg : 1 - γ + (1-μ) < p*(1-ρ)) (r : Rates p q γ) (s : Stretch f ρ N L) (hn : 10 < N)
    (hN : exp (-r.l * (N-2)) < exp (-r.l * 7) - γ)
    (hu : 0 < μ) (hu' : μ < 1)
    (hup : 1 < μ * (p*exp (r.l*(r.a-2*r.k)) + q*exp (r.l*(-(r.b+2*r.k))))) :
    ∃ t, s.u+(r.a-2*r.k) ≤ t ∧ t < s.b + N - 2 ∧
      f t < μ * (p * f (t-(r.a-2*r.k)) + q * f (t+(r.b+2*r.k))) := by
  let A := r.a - 2*r.k
  let B := r.b + 2*r.k
  have ha : 0 < A := sub_pos.mpr r.outer
  have hb : 0 < B := by unfold B; linarith [r.inner,r.small]
  have ha' : A < 3 := by unfold A; linarith [r.width,r.inner,r.small]
  let d := f (s.u+A) * exp (-r.l * (N-2))
  let w := shield (s.u) (f (s.u+A)) (-d) r.l
  have hwm : Antitone w := shield_le (h.pos _) r.pos _ _
  have hwc : Continuous w := by unfold w shield; fun_prop
  by_contra! hno
  have hle : w (s.u+7) ≤ f (s.u+7) := by
    refine compare hp hq hs ha hb hu hu'.le (show s.u + A ≤ s.b + N - 2 by linarith [s.start])
      hwc h.cont ?_ ?_ ?_ _ (by linarith) (by linarith [s.start])
    · intro t h1 h2
      have hd : 0 ≤ d := (mul_pos (h.pos _) (Real.exp_pos _)).le
      calc
        _ ≤ w (s.u) := hwm (by linarith)
        _ = f (s.u+A) - d := by simp [w, shield, sub_eq_add_neg]
        _ ≤ f t := by linarith [h.anti h2]
    · intro t h1 _
      have ht : s.u + (N-2) ≤ t := by linarith [s.start]
      calc
        _ ≤ w (s.u + (N-2)) := hwm ht
        _ = 0 := by simp [w, shield, d]
        _ ≤ f t := (h.pos _).le
    · intro t h1 h2
      have hpos := mul_pos (mul_pos (h.pos (s.u+A)) (Real.exp_pos (-r.l * (t-(s.u)))))
        (sub_pos.mpr hup)
      have e := shield_eq hs (s.u) (f (s.u+A)) (-d) r.l t A B
      change p * w _ + q * w _ - w _ = _ at e
      have hw : w t = f (s.u+A) * exp (-r.l * (t-s.u)) - d := by
        simp [w, shield, sub_eq_add_neg]
      have hd : 0 < d := mul_pos (h.pos _) (Real.exp_pos _)
      dsimp [A, B] at e hw ⊢
      linarith only [congrArg (μ * ·) e, congrArg (μ * ·) hw, hw, hpos,
        mul_pos (sub_pos.mpr hu') hd, hno t h1.le h2]
  have he : w (s.u+7) = f (s.u+A) * exp (-r.l * 7) - d := by
    unfold w shield
    rw [add_sub_cancel_left, sub_eq_add_neg]
  unfold d at he
  have hearly : γ * f (s.u+A) < f (s.u+7) := by
    linarith only [he, hle, mul_lt_mul_of_pos_left hN (h.pos (s.u+A))]
  have hh := hno (s.u+A) le_rfl (by linarith [s.start])
  change μ * (p * f (s.u + A - A) + q * f (s.u + A + B)) ≤ _ at hh
  rw [add_sub_cancel_right] at hh
  have h7 := h.anti (show s.u+A+B ≤ s.u+7 by
    unfold A B; linarith [r.width,r.small])
  have hm := mul_le_mul_of_nonneg_left (h.anti (show s.u ≤ s.u+A by linarith))
    (sub_nonneg.mpr (show γ ≤ 1 by
      by_contra! hbad
      nlinarith [h.anti (show s.u+A ≤ s.u+7 by linarith), h.pos (s.u+A)]))
  have hs7 := h.anti (show s.u+4 ≤ s.u+7 by linarith)
  have heq : p * (f s.u - f (s.u+7)) ≤ f (s.u+A) - f (s.u+7) + (1-μ)*f s.u := by
    have hu7 := h.anti (show s.u ≤ s.u+7 by linarith)
    linarith only [hh, mul_le_mul_of_nonneg_left h7 (mul_pos hu hq).le,
      congrArg (· * f (s.u+7)) hs, congrArg (· * f s.u) hs, congrArg (· * (μ*f s.u)) hs,
      mul_le_mul_of_nonneg_left hu7 (mul_pos (sub_pos.mpr hu') hq).le]
  linarith only [heq, hearly, hm, mul_lt_mul_of_pos_right hg (h.pos s.u),
    mul_le_mul_of_nonneg_left (hs7.trans s.left) hp.le]

theorem forceLate (h : Slow f) (hp : 0 < p) (hq : 0 < q) (hs : p+q=1)
    {γ : ℝ} (r : Rates p q γ) (s : Stretch f ρ N L) (hn : 10 < N)
    (hN : exp (-r.m * (N-4)) < (1-ρ)/2) (hu' : μ < 1)
    (hdn : 1-μ < exp (-r.m*L) *
      (1-(p*exp (r.m*(r.a+2*r.k)) + q*exp (r.m*(-(r.b-2*r.k)))))) :
    ∃ t, s.b + 4 < t ∧ t < s.v ∧
      p * f (t-(r.a+2*r.k)) + q * f (t+(r.b-2*r.k)) < μ * f t := by
  let A := r.a + 2*r.k
  let B := r.b - 2*r.k
  have ha : 0 < A := by unfold A; linarith [r.outer,r.small]
  have hb : 0 < B := sub_pos.mpr r.inner
  have ha' : A < 3 := by unfold A; linarith [r.width,r.inner,r.small]
  let w := shield (s.b + 4) (f s.b) (f s.v) r.m
  have hwm : Antitone w := shield_le (h.pos _) r.neg _ _
  have hwc : Continuous w := by unfold w shield; fun_prop
  by_contra! hno
  have hle : f (s.b+N) ≤ w (s.b+N) := by
    refine compare hp hq hs ha hb zero_lt_one le_rfl (show s.b+4 ≤ s.v by linarith [s.room])
      h.cont hwc ?_ ?_ ?_ _ (by linarith) s.room.le
    · intro t h1 h2
      calc
        _ ≤ f s.b := h.anti (by linarith)
        _ ≤ w (s.b+4) := by simpa [w, shield] using (h.pos s.v).le
        _ ≤ w t := hwm h2
    · intro t h1 _
      exact (h.anti h1).trans (le_add_of_nonneg_left (mul_pos (h.pos _) (Real.exp_pos _)).le)
    · intro t h1 h2
      have hl : exp (-r.m*L) ≤ exp (-r.m * (t-(s.b+4))) :=
        Real.exp_le_exp.mpr (by nlinarith [r.neg, s.bound])
      have hpos := hdn.trans_le (mul_le_mul_of_nonneg_right hl (sub_nonneg.mpr r.down.le))
      have e := shield_eq hs (s.b+4) (f s.b) (f s.v) r.m t A B
      change p * w _ + q * w _ - w _ = _ at e
      dsimp [A, B] at e ⊢
      linarith only [e,mul_lt_mul_of_pos_left hpos (h.pos s.b),hno t h1 h2,
        mul_le_mul_of_nonneg_left (h.anti (show s.b ≤ t by linarith)) (sub_nonneg.mpr hu'.le)]
  unfold w shield at hle
  rw [show s.b+N-(s.b+4) = N-4 by ring] at hle
  linarith only [hle, s.right, s.flat, mul_lt_mul_of_pos_left hN (h.pos s.b)]

end TruthMines.PolynomialPegs
