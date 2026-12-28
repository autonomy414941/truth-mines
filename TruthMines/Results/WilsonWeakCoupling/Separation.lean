module

public import TruthMines.Results.WilsonWeakCoupling.Signs

/-!
# Separation from an iterated transition bound on a high-row set
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.WilsonWeakCoupling

open MeasureTheory

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] (W : Weight X)

namespace Weight

private theorem sign_remainder
    {A h l : C(X, ℝ)} {p : ℕ} {B r c : ℝ}
    (hrow : ∀ x, W.step μ 1 x ≤ B + A x)
    (hc : 0 ≤ c) (ha : ∀ x, 0 ≤ A x)
    (hmin : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → ∀ x,
      c * A x * mass μ (A * g) ≤ (W.step μ ^ p) g x)
    (hh : ∀ x, 0 ≤ h x) (hl : ∀ x, 0 ≤ l x) (hd : ∀ x, h x = 0 ∨ l x = 0)
    (he : W.step μ (h - l) = r • (h - l))
    (hμ : mass μ h ≤ mass μ l) (hB : 0 ≤ B) (hr : 2 * B ≤ r) (x : X) :
    r^p * h x + (c * B * mass μ h) * A x ≤ (W.step μ ^ p) h x := by
  have hdiff (n : ℕ) (y : X) :
      (W.step μ ^ n) h y - (W.step μ ^ n) l y = r^n * (h y - l y) := by
    have he' := W.eigen_pow μ he n
    rw [map_sub] at he'
    exact congrArg (fun f : C(X, ℝ) => f y) he'
  have h₁ (y : X) := hdiff 1 y
  simp only [pow_one] at h₁
  have hm (g : C(X, ℝ)) (hg : ∀ y, 0 ≤ g y) (hs : ∀ y, r * g y ≤ W.step μ g y)
      (hle : mass μ h ≤ mass μ g) :
      (c * B * mass μ h) * A x ≤ (W.step μ ^ p) g x := by
    have hmg : 0 ≤ mass μ g := integral_nonneg hg
    have hb : B * mass μ h ≤ mass μ (A * g) := calc
      _ ≤ B * mass μ g := mul_le_mul_of_nonneg_left hle hB
      _ ≤ (r - B) * mass μ g := mul_le_mul_of_nonneg_right (by linarith) hmg
      _ ≤ _ := W.localization μ hrow hg hs
    calc
      _ = c * A x * (B * mass μ h) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hb (mul_nonneg hc (ha x))).trans (hmin g hg x)
  rcases hd x with hx|hx
  · rw [hx, mul_zero, zero_add]
    refine hm h hh (fun y => ?_) le_rfl
    rcases hd y with hy|hy
    · rw [hy, mul_zero]; exact W.step_nonneg μ hh y
    · have h' := h₁ y
      rw [hy, sub_zero] at h'
      linarith only [h', W.step_nonneg μ hl y]
  · have h' := hdiff p x
    rw [hx, sub_zero] at h'
    rw [← h']
    have hh' : (c * B * mass μ h) * A x ≤ (W.step μ ^ p) l x := by
      refine hm l hl (fun y => ?_) hμ
      rcases hd y with hy|hy
      · have e := h₁ y
        rw [hy, zero_sub, mul_neg] at e
        linarith only [e, W.step_nonneg μ hh y]
      · rw [hy, mul_zero]; exact W.step_nonneg μ hl y
    linarith

private theorem power_barrier
    {A Ω f : C(X, ℝ)} {p : ℕ} {v r B c : ℝ}
    [μ.IsOpenPosMeasure] (hΩ : ∀ x, 0 < Ω x) (he : W.step μ Ω = v • Ω)
    (hf : W.step μ f = r • f) (hn : ∃ x, f x ≠ 0) (hlt : r < v)
    (hrow : ∀ x, W.step μ 1 x ≤ B + A x)
    (hc : 0 ≤ c) (ha : ∀ x, 0 ≤ A x)
    (hmin : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → ∀ x,
      c * A x * mass μ (A * g) ≤ (W.step μ ^ p) g x)
    (hB : 0 < B) (hr : 2 * B ≤ r) :
    c * B^3 ≤ v^p - r^p := by
  obtain ⟨h,l,hh,hl,hd,he',hm,hμ⟩ := W.sign_parts μ hΩ he hlt hf hn
  obtain ⟨z, _, hz⟩ := isCompact_univ.exists_isMaxOn
    ⟨hn.choose, Set.mem_univ _⟩ Ω.continuous.continuousOn
  have hmax (x) : Ω x ≤ Ω z := hz (Set.mem_univ x)
  have hΩm : B * Ω z ≤ mass μ Ω := by
    have hv : W.step μ Ω z = v * Ω z := congrArg (fun g : C(X, ℝ) => g z) he
    exact (mul_le_mul_of_nonneg_right (by linarith : B ≤ v) (hΩ z).le).trans
      (hv.ge.trans (W.step_le_mass μ (fun x => (hΩ x).le) z))
  have hΩA : B^2 * Ω z ≤ mass μ (Ω * A) := by
    rw [mul_comm Ω A, pow_two, mul_assoc]
    have hv (x) : v * Ω x ≤ W.step μ Ω x :=
      (congrArg (fun g : C(X, ℝ) => g x) he).ge
    have h0 := mul_pos hB (hΩ z)
    exact (mul_le_mul_of_nonneg_left hΩm hB.le).trans (by
      have hb := W.localization μ hrow (fun x => (hΩ x).le) hv
      nlinarith only [h0, hΩm, hb, hr, hlt])
  have hΩh : mass μ (Ω * h) ≤ Ω z * mass μ h := by
    rw [← smul_eq_mul (Ω z), ← map_smul]
    exact mass_mono μ fun x => mul_le_mul_of_nonneg_right (hmax x) (hh x)
  have hstep := W.sign_remainder μ hrow hc ha hmin hh hl hd he' hμ hB.le hr
  have hi := mass_mono μ
    (f := (r^p) • (Ω * h) + (c * B * mass μ h) • (Ω * A))
    (g := Ω * (W.step μ ^ p) h) fun x => by
      change r^p * (Ω x * h x) + (c * B * mass μ h) * (Ω x * A x) ≤ Ω x * _
      convert mul_le_mul_of_nonneg_left (hstep x) (hΩ x).le using 1
      ring
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, W.paired_pow μ,
    W.eigen_pow μ he, smul_mul_assoc, map_smul, smul_eq_mul] at hi
  apply le_of_mul_le_mul_right _ (mul_pos (hΩ z) hm)
  calc
    _ = c * B * mass μ h * (B^2 * Ω z) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hΩA (by positivity : 0 ≤ c * B * mass μ h)
    _ ≤ (v^p - r^p) * mass μ (Ω * h) := by linarith only [hi]
    _ ≤ _ := mul_le_mul_of_nonneg_left hΩh
      (sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) hlt.le p))

private theorem power_loss {v r δ : ℝ} (hv : 0 < v) (hr : 0 ≤ r)
    (hlt : r < v) (hl : (1 - δ) * v < r) {p : ℕ} (hp : 0 < p) :
    v^p - r^p < p * δ * v^p := by
  induction p with
  | zero => exact (lt_irrefl _ hp).elim
  | succ p ih =>
    have hi : v^p - r^p ≤ p * δ * v^p := by
      rcases Nat.eq_zero_or_pos p with hz|hz
      · simp [hz]
      · exact (ih hz).le
    rw [pow_succ, pow_succ, Nat.cast_add, Nat.cast_one]
    have h₁ := mul_le_mul_of_nonneg_right hi hv.le
    have h₂ := mul_lt_mul_of_pos_right (show v-r < δ*v by linarith only [hl]) (pow_pos hv p)
    have h₃ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr hlt.le p)
      (sub_nonneg.mpr hlt.le)
    linarith only [h₁, h₂, h₃]

/-- A p-step lower bound only on the support of A suffices. The
denominator is the p-th power of an upper bound on the top eigenvalue. -/
theorem relative_gap
    {A Ω f : C(X, ℝ)} {p : ℕ} {v r B c J δ : ℝ}
    [μ.IsOpenPosMeasure] (hΩ : ∀ x, 0 < Ω x) (he : W.step μ Ω = v • Ω)
    (hf : W.step μ f = r • f) (hn : ∃ x, f x ≠ 0) (hlt : r < v)
    (hrow : ∀ x, W.step μ 1 x ≤ B + A x)
    (hc : 0 ≤ c) (ha : ∀ x, 0 ≤ A x)
    (hmin : ∀ g : C(X, ℝ), (∀ x, 0 ≤ g x) → ∀ x,
      c * A x * mass μ (A * g) ≤ (W.step μ ^ p) g x)
    (hB : 0 < B) (hv : 4 * B ≤ v) (hJ : v ≤ J) (hp : 0 < p)
    (hδ : 0 < δ) (hu : δ ≤ 1 / 2) (hl : p * δ * J^p ≤ c * B^3) :
    r ≤ (1 - δ) * v := by
  by_contra! h
  have hv' : 0 < v := by linarith
  have hr : 2 * B ≤ r := by nlinarith only [h, hv, mul_le_mul_of_nonneg_right hu hv'.le]
  have hm := W.power_barrier μ hΩ he hf hn hlt hrow hc ha hmin hB hr
  exact (power_loss hv' (by linarith) hlt h hp).not_ge
    ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv'.le hJ p) (by positivity)).trans
      (hl.trans hm))

end Weight

end TruthMines.WilsonWeakCoupling
