import TruthMines.BoussinesqPlaneBlowup.ImproveMean

/-!
# Bounds for all derivatives at one label

We fix a label `a` and a class of admissible bounds for functions of time. `Upto S P a k C f` says
that all derivatives of `f` up to order `k` have, at the label `a` and uniformly in the phase, a
bound of size `P ^ C` in the class `S`. Such statements are stable under sums, products with bounded
fields and means over the phase, and a field without its mean is controlled by its derivative in the
phase.
-/

set_option autoImplicit false

open MeasureTheory Set

namespace TruthMines.BoussinesqPlaneBlowup.Improve

/-- Classes of admissible bounds for functions of time, indexed by their size. -/
structure IsScale (S : ℝ → (ℝ → ℝ) → Prop) : Prop where
  mono : ∀ {X Y : ℝ} {b : ℝ → ℝ}, X ≤ Y → S X b → S Y b
  add : ∀ {X Y : ℝ} {b c : ℝ → ℝ}, S X b → S Y c → S (X + Y) fun t => b t + c t
  mul : ∀ {X c : ℝ} {b : ℝ → ℝ}, 0 ≤ c → S X b → S (c * X) fun t => c * b t

/-- Bounds by a constant. -/
def supS (τ X : ℝ) (b : ℝ → ℝ) : Prop := ∀ t ∈ Icc 0 τ, b t ≤ X

/-- Bounds by a multiple of the weight `G * W`. -/
def weightS (τ G : ℝ) (W : ℝ → ℝ) (X : ℝ) (b : ℝ → ℝ) : Prop :=
  ∀ t ∈ Icc 0 τ, b t ≤ X * (G * W t)

/-- Bounds by the weight `W` times a function of time with integral at most `X * G`. -/
def forceS (τ G : ℝ) (W : ℝ → ℝ) (X : ℝ) (b : ℝ → ℝ) : Prop :=
  ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ t, 0 ≤ ψ t) ∧ (∀ t ∈ Icc 0 τ, b t ≤ ψ t * W t) ∧
    ∫ t in (0 : ℝ)..τ, ψ t ≤ X * G

theorem isScale_supS (τ : ℝ) : IsScale (supS τ) where
  mono h hb t ht := (hb t ht).trans h
  add hb hc t ht := add_le_add (hb t ht) (hc t ht)
  mul hc hb t ht := mul_le_mul_of_nonneg_left (hb t ht) hc

theorem isScale_weightS {τ G : ℝ} {W : ℝ → ℝ} (hG : 0 ≤ G) (hW : ∀ t ∈ Icc 0 τ, 0 ≤ W t) :
    IsScale (weightS τ G W) where
  mono h hb t ht := (hb t ht).trans (mul_le_mul_of_nonneg_right h (mul_nonneg hG (hW t ht)))
  add hb hc t ht := by rw [add_mul]; exact add_le_add (hb t ht) (hc t ht)
  mul hc hb t ht := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hb t ht) hc

theorem isScale_forceS {τ G : ℝ} {W : ℝ → ℝ} (hG : 0 ≤ G) : IsScale (forceS τ G W) where
  mono := by
    rintro X Y b h ⟨ψ, h1, h2, h3, h4⟩
    exact ⟨ψ, h1, h2, h3, h4.trans (mul_le_mul_of_nonneg_right h hG)⟩
  add := by
    rintro X Y b c ⟨ψ, h1, h2, h3, h4⟩ ⟨φ, g1, g2, g3, g4⟩
    refine ⟨fun t => ψ t + φ t, h1.add g1, fun t => add_nonneg (h2 t) (g2 t), fun t ht => ?_, ?_⟩
    · rw [add_mul]; exact add_le_add (h3 t ht) (g3 t ht)
    · rw [intervalIntegral.integral_add (h1.intervalIntegrable _ _) (g1.intervalIntegrable _ _),
        add_mul]
      exact add_le_add h4 g4
  mul := by
    rintro X c b hc ⟨ψ, h1, h2, h3, h4⟩
    refine ⟨fun t => c * ψ t, continuous_const.mul h1, fun t => mul_nonneg hc (h2 t),
      fun t ht => ?_, ?_⟩
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (h3 t ht) hc
    · rw [intervalIntegral.integral_const_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left h4 hc

/-- A bound by a multiple of the weight is an admissible force. -/
theorem weightS_forceS {τ G X : ℝ} {W b : ℝ → ℝ} (hτ1 : τ ≤ 1) (hG : 0 ≤ G)
    (hX : 0 ≤ X) (h : weightS τ G W X b) : forceS τ G W X b := by
  have h0 : 0 ≤ X * G := mul_nonneg hX hG
  refine ⟨fun _ => X * G, continuous_const, fun _ => h0, fun t ht => ?_, ?_⟩
  · rw [mul_assoc]; exact h t ht
  · rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    calc τ * (X * G) ≤ 1 * (X * G) := by gcongr
      _ = _ := one_mul _

section Fields

variable {τ P : ℝ} {a : ℝ × ℝ} {S S' : ℝ → (ℝ → ℝ) → Prop} {k k' C C' : ℕ} {f g : TF τ}

/-- All derivatives of `f` up to order `k` at the label `a` have a bound of size `P ^ C` in `S`. -/
def Upto (S : ℝ → (ℝ → ℝ) → Prop) (P : ℝ) (a : ℝ × ℝ) (k C : ℕ) (f : TF τ) : Prop :=
  IsSmooth f ∧ ∀ w : List (Fin 3), w.length ≤ k → ∃ b, S (P ^ C) b ∧
    ∀ (t : Time τ) (z : UnitAddCircle), |ev (dirs w f) t (a.1, a.2, z)| ≤ b t

namespace Upto

theorem mono (hS : IsScale S) (hP : 2 ≤ P) (hf : Upto S P a k C f) (hk : k' ≤ k) (hC : C ≤ C') :
    Upto S P a k' C' f :=
  ⟨hf.1, fun w hw => by
    obtain ⟨b, h1, h2⟩ := hf.2 w (hw.trans hk)
    exact ⟨b, hS.mono (pow_le_pow_right₀ (by linarith) hC) h1, h2⟩⟩

theorem scale (hS : ∀ X b, 0 ≤ X → S X b → S' X b) (hP : 2 ≤ P) (hf : Upto S P a k C f) :
    Upto S' P a k C f :=
  ⟨hf.1, fun w hw => by
    obtain ⟨b, h1, h2⟩ := hf.2 w hw
    exact ⟨b, hS _ _ (by positivity) h1, h2⟩⟩

theorem add_same (hS : IsScale S) (hP : 2 ≤ P) (hf : Upto S P a k C f) (hg : Upto S P a k C g) :
    Upto S P a k (C + 1) (f + g) := by
  refine ⟨hf.1.add hg.1, fun w hw => ?_⟩
  obtain ⟨b, h1, h2⟩ := hf.2 w hw
  obtain ⟨c, h3, h4⟩ := hg.2 w hw
  refine ⟨_, hS.mono ?_ (hS.add h1 h3), fun t z => ?_⟩
  · have : 0 ≤ P ^ C := by positivity
    rw [pow_succ]; nlinarith
  · rw [dirs_add hf.1 hg.1, ev_add]
    exact (abs_add_le _ _).trans (add_le_add (h2 t z) (h4 t z))

theorem add (hS : IsScale S) (hP : 2 ≤ P) (hf : Upto S P a k C f) (hg : Upto S P a k C' g) :
    Upto S P a k (C + C' + 1) (f + g) :=
  (hf.mono hS hP le_rfl (Nat.le_add_right _ _)).add_same hS hP
    (hg.mono hS hP le_rfl (Nat.le_add_left _ _))

theorem smul (hS : IsScale S) (hP : 2 ≤ P) (hf : Upto S P a k C f) {c : ℝ} (hc : |c| ≤ 1) :
    Upto S P a k C (c • f) := by
  refine ⟨hf.1.smul c, fun w hw => ?_⟩
  obtain ⟨b, h1, h2⟩ := hf.2 w hw
  refine ⟨_, hS.mono ?_ (hS.mul (abs_nonneg c) h1), fun t z => ?_⟩
  · exact mul_le_of_le_one_left (by positivity) hc
  · rw [dirs_smul c hf.1, ev_smul, abs_mul]
    exact mul_le_mul_of_nonneg_left (h2 t z) (abs_nonneg _)

theorem neg (hS : IsScale S) (hP : 2 ≤ P) (hf : Upto S P a k C f) : Upto S P a k C (-f) := by
  rw [← neg_one_smul ℝ f]; exact hf.smul hS hP (by simp)

theorem sub (hS : IsScale S) (hP : 2 ≤ P) (hf : Upto S P a k C f) (hg : Upto S P a k C' g) :
    Upto S P a k (C + C' + 1) (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hS hP (hg.neg hS hP)

theorem dir_ax (hf : Upto S P a (k + 1) C f) (i : Fin 3) : Upto S P a k C (dir (ax i) f) := by
  refine ⟨hf.1.dir _, fun w hw => ?_⟩
  have h := hf.2 (w ++ [i]) (by simpa using hw)
  rwa [dirs_append, dirs_cons, dirs_nil] at h

theorem succ_of (hS : IsScale S) (hP : 2 ≤ P) (h0 : Upto S P a 0 C f)
    (h1 : ∀ i, Upto S P a k C' (dir (ax i) f)) : Upto S P a (k + 1) (C + C') f := by
  refine ⟨h0.1, fun w hw => ?_⟩
  rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
  · exact (h0.mono hS hP le_rfl (Nat.le_add_right C C')).2 [] le_rfl
  · have h2 := ((h1 i).mono hS hP le_rfl (Nat.le_add_left C' C)).2 w' (by simpa using hw)
    rw [List.concat_eq_append, dirs_append, dirs_cons, dirs_nil]
    exact h2

theorem tmul (hS : IsScale S) (hP : 2 ≤ P) : ∀ {k C C' : ℕ} {f g : TF τ},
    Upto (supS τ) P a k C f → Upto S P a k C' g → Upto S P a k (C + C' + k) (f ⋆ g) := by
  intro k
  induction k with
  | zero =>
    intro C C' f g hf hg
    refine ⟨hf.1.tmul hg.1, fun w hw => ?_⟩
    obtain rfl : w = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp hw)
    obtain ⟨b, h1, h2⟩ := hf.2 [] le_rfl
    obtain ⟨c, h3, h4⟩ := hg.2 [] le_rfl
    refine ⟨fun t => P ^ C * c t, ?_, fun t z => ?_⟩
    · rw [add_zero, pow_add]; exact hS.mul (by positivity) h3
    · rw [dirs_nil, ev_mul, abs_mul]
      exact mul_le_mul ((h2 t z).trans (h1 t t.2)) (h4 t z) (abs_nonneg _) (by positivity)
  | succ k ih =>
    intro C C' f g hf hg
    have hU := isScale_supS τ
    refine ⟨hf.1.tmul hg.1, fun w hw => ?_⟩
    rcases List.eq_nil_or_concat w with rfl | ⟨w', i, rfl⟩
    · exact ((ih (hf.mono hU hP (Nat.le_succ k) le_rfl) (hg.mono hS hP (Nat.le_succ k) le_rfl)).mono
        hS hP (Nat.zero_le _) (Nat.le_succ _)).2 [] le_rfl
    · have h1 := ih (hf.dir_ax i) (hg.mono hS hP (Nat.le_succ k) le_rfl)
      have h2 := ih (hf.mono hU hP (Nat.le_succ k) le_rfl) (hg.dir_ax i)
      rw [List.concat_eq_append, dirs_append, dirs_cons, dirs_nil, dir_tmul hf.1 hg.1]
      exact (h1.add_same hS hP h2).2 w' (by simpa using hw)

theorem zmean (hf : Upto S P a k C f) : Upto S P a k C (zmean τ f) := by
  refine ⟨hf.1.zmean, fun w hw => ?_⟩
  obtain ⟨b, h1, h2⟩ := hf.2 w hw
  refine ⟨b, h1, fun t z => ?_⟩
  rw [dirs_zmean hf.1]
  exact abs_ev_zmean_le (h2 t) z

theorem osc (hs : IsSmooth f) (hf : Upto S P a k C (dir (ax 2) f)) :
    Upto S P a k C (f - BoussinesqPlaneBlowup.zmean τ f) := by
  refine ⟨hs.sub hs.zmean, fun w hw => ?_⟩
  obtain ⟨b, h1, h2⟩ := hf.2 w hw
  refine ⟨b, h1, fun t z => ?_⟩
  rw [dirs_sub hs hs.zmean, dirs_zmean hs]
  refine abs_ev_sub_zmean_le (hs.dirs w) (fun s => ?_) z
  rw [← dirs_dir hs]
  exact h2 t s

theorem gain {N : ℝ} (hN : 0 < N) (hP : 2 ≤ P)
    (hS : ∀ X b, 0 ≤ X → S X b → S' X fun t => N⁻¹ * b t)
    (hf : Upto S P a k C f) : Upto S' P a k C (N⁻¹ • f) := by
  refine ⟨hf.1.smul _, fun w hw => ?_⟩
  obtain ⟨b, h1, h2⟩ := hf.2 w hw
  refine ⟨_, hS _ _ (by positivity) h1, fun t z => ?_⟩
  rw [dirs_smul _ hf.1, ev_smul, abs_mul, abs_of_pos (inv_pos.mpr hN)]
  exact mul_le_mul_of_nonneg_left (h2 t z) (inv_pos.mpr hN).le

theorem of_norm (hs : IsSmooth f) (h : ∀ w : List (Fin 3), w.length ≤ k → ‖dirs w f‖ ≤ P ^ C) :
    Upto (supS τ) P a k C f :=
  ⟨hs, fun w hw => ⟨fun _ => P ^ C, fun _ _ => le_rfl, fun t _ =>
    (abs_ev_le _ t _).trans (h w hw)⟩⟩

end Upto

/-- The product with `c + t`, where `c` is a number. -/
noncomputable def aT (c : ℝ) (t x : TF τ) : TF τ := c • x + t ⋆ x

theorem Upto.aT (hS : IsScale S) (hP : 2 ≤ P) {c : ℝ} (hc : |c| ≤ 1)
    (hf : Upto (supS τ) P a k C f) (hg : Upto S P a k C' g) :
    Upto S P a k (C + C' + k + 1) (aT c f g) :=
  ((hg.smul hS hP hc).mono hS hP le_rfl (by omega)).add_same hS hP (hf.tmul hS hP hg)

/-- The direction perpendicular to `n`. -/
def perp (n : Fin 2 → ℝ) : Shifts := (-n 1, n 0, 0)

theorem dir_perp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Shift E] (n : Fin 2 → ℝ)
    (x : E) : dir (perp n) x = (-n 1) • dir (ax 0) x + n 0 • dir (ax 1) x := by
  have h : perp n = (-n 1) • ax 0 + n 0 • ax 1 := by simp [perp, ax]
  rw [h, dir_add_left, dir_smul_left, dir_smul_left]

theorem Upto.dir_perp (hS : IsScale S) (hP : 2 ≤ P) {n : Fin 2 → ℝ} (h0 : |n 0| ≤ 1)
    (h1 : |n 1| ≤ 1) (hf : Upto S P a (k + 1) C f) : Upto S P a k (C + 1) (dir (perp n) f) := by
  rw [Improve.dir_perp]
  exact ((hf.dir_ax 0).smul hS hP (by rwa [abs_neg])).add_same hS hP ((hf.dir_ax 1).smul hS hP h0)

end Fields

end TruthMines.BoussinesqPlaneBlowup.Improve
