module

public import TruthMines.Results.WilsonWeakCoupling.Chain

/-!
# Sign splitting and mass on a high-row set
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

theorem eigen_le_row {Ω : C(X, ℝ)} {v : ℝ} (hΩ : ∀ x, 0 < Ω x)
    (he : W.step μ Ω = v • Ω) {z : X} (hz : ∀ x, Ω x ≤ Ω z) :
    v ≤ W.step μ 1 z := by
  apply le_of_mul_le_mul_right _ (hΩ z)
  have hz' : W.step μ Ω z = v * Ω z := congrArg (fun f : C(X, ℝ) => f z) he
  rw [← hz', step_apply, step_apply, ← integral_mul_const]
  refine integral_mono (intC μ ((W.continuous_right z).mul Ω.continuous))
    (intC μ (((W.continuous_right z).mul continuous_const).mul continuous_const)) ?_
  intro y
  change W.K z y * Ω y ≤ W.K z y * 1 * Ω z
  rw [mul_one]
  exact mul_le_mul_of_nonneg_left (hz y) (W.pos z y).le

theorem step_le_mass {f : C(X, ℝ)} (hf : ∀ x, 0 ≤ f x) (z : X) :
    W.step μ f z ≤ mass μ f :=
  integral_mono (intC μ ((W.continuous_right z).mul f.continuous)) (intC μ f.continuous)
    fun y => mul_le_of_le_one_left (hf y) (W.bound z y)

theorem localization {A g : C(X, ℝ)} {B r : ℝ}
    (hrow : ∀ x, W.step μ 1 x ≤ B + A x)
    (hg : ∀ x, 0 ≤ g x) (hs : ∀ x, r * g x ≤ W.step μ g x) :
    (r - B) * mass μ g ≤ mass μ (A * g) := by
  have h := mass_mono μ (f := r • g) (g := W.step μ g) hs
  rw [map_smul, smul_eq_mul, ← one_mul (W.step μ g), W.paired μ] at h
  have h' := mass_mono μ (f := W.step μ 1 * g) (g := B • g + A * g) fun x => by
    change W.step μ 1 x * g x ≤ B * g x + A x * g x
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hrow x) (hg x)
  rw [map_add, map_smul, smul_eq_mul] at h'
  linarith

/-- Select the smaller of the two sign masses of a non-principal
eigenfunction. Both are nonzero by orthogonality to the positive eigenfunction. -/
theorem sign_parts [μ.IsOpenPosMeasure]
    {v r : ℝ} {Ω f : C(X, ℝ)} (hΩ : ∀ x, 0 < Ω x)
    (he : W.step μ Ω = v • Ω) (hlt : r < v) (hf : W.step μ f = r • f)
    (hn : ∃ x, f x ≠ 0) :
    ∃ h l : C(X, ℝ), (∀ x, 0 ≤ h x) ∧ (∀ x, 0 ≤ l x) ∧ (∀ x, h x = 0 ∨ l x = 0) ∧
      W.step μ (h - l) = r • (h - l) ∧ 0 < mass μ h ∧ mass μ h ≤ mass μ l := by
  let a : C(X, ℝ) := ⟨fun x => max (f x) 0, f.continuous.max continuous_const⟩
  let b : C(X, ℝ) := ⟨fun x => max (-f x) 0, f.continuous.neg.max continuous_const⟩
  have ha (x) : 0 ≤ a x := le_max_right _ _
  have hb (x) : 0 ≤ b x := le_max_right _ _
  have hd (x) : a x = 0 ∨ b x = 0 := by
    rcases le_total (f x) 0 with h|h
    · exact .inl (max_eq_right h)
    · exact .inr (max_eq_right (neg_nonpos.mpr h))
  have heq : a - b = f := by
    ext x
    change max (f x) 0 - max (-f x) 0 = f x
    exact posPart_sub_negPart (f x)
  have hi := W.paired μ Ω f
  rw [he, hf, mul_smul_comm, smul_mul_assoc, map_smul, map_smul, smul_eq_mul,
    smul_eq_mul] at hi
  have h0 : mass μ (Ω * f) = 0 := (mul_eq_zero.mp
    (show (r - v) * mass μ (Ω * f) = 0 by linarith)).resolve_left (sub_ne_zero.mpr hlt.ne)
  rw [← heq, mul_sub, map_sub, sub_eq_zero] at h0
  have hp : 0 < mass μ (Ω * a) := by
    obtain ⟨x, hx⟩ := hn
    rcases lt_or_gt_of_ne hx with hn|hn
    · rw [h0]
      exact mass_pos μ (fun y => mul_nonneg (hΩ y).le (hb y)) (x := x)
        (mul_pos (hΩ x) (lt_max_of_lt_left (neg_pos.mpr hn)))
    · exact mass_pos μ (fun y => mul_nonneg (hΩ y).le (ha y)) (x := x)
        (mul_pos (hΩ x) (lt_max_of_lt_left hn))
  have aux (g : C(X, ℝ)) (hg : ∀ x, 0 ≤ g x) (hp : 0 < mass μ (Ω * g)) :
      0 < mass μ g := by
    by_cases h : ∃ x, 0 < g x
    · obtain ⟨x,hx⟩ := h
      exact mass_pos μ hg hx
    · push Not at h
      have hg0 : g = 0 := ContinuousMap.ext fun x => le_antisymm (h x) (hg x)
      simp [hg0] at hp
  rcases le_total (mass μ a) (mass μ b) with h|h
  · exact ⟨a,b,ha,hb,hd,by rw [heq]; exact hf,aux a ha hp,h⟩
  · refine ⟨b,a,hb,ha,fun x => (hd x).symm,?_,aux b hb (h0 ▸ hp),h⟩
    rw [← neg_sub, heq, map_neg, hf, smul_neg]

end Weight

end TruthMines.WilsonWeakCoupling
