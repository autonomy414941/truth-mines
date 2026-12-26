module

public import TruthMines.Results.AngularHecke.Statement
public import TruthMines.Results.AngularHecke.Disc

@[expose] public section
noncomputable section
namespace TruthMines.Results.AngularHecke

theorem window_size {X H : ℝ} (hx : 1 < X) (hh : 1 ≤ H) :
    ((window X H).card : ℝ) ≤ 2 * H := by
  unfold window
  refine (Nat.cast_le.mpr (Finset.card_filter_le _ _)).trans ?_
  rw [Nat.card_Ioc, Nat.cast_sub (Nat.floor_mono (show X ≤ X + H by linarith))]
  linarith [Nat.lt_floor_add_one X, Nat.floor_le (show 0 ≤ X + H by linarith)]

/-- The constant multiplier includes the smooth cutoff and mollifier. -/
def scaled (L : ℕ → ℂ → ℂ) (X : ℝ) (m : ℕ → ℂ) (k : ℕ) (u : ℂ) : ℂ :=
  m k * L k (1 / 2 + u / (Real.log X : ℂ))

open scoped Classical in
theorem scaled_count (L : ℕ → ℂ → ℂ) {X H r : ℝ} (hx : 1 < X)
    (m : ℕ → ℂ) :
    ((window X H).filter fun k => Clear (scaled L X m k) r).card ≤ count L X H r := by
  unfold count
  apply Finset.card_le_card
  intro k hk
  obtain ⟨hkw, hkc⟩ := Finset.mem_filter.mp hk
  refine Finset.mem_filter.mpr ⟨hkw, ?_⟩
  intro z hz he
  have hp := Real.log_pos hx
  have hn : (Real.log X : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  apply hkc (z * (Real.log X : ℂ))
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
    exact (le_div_iff₀ hp).mp hz
  · unfold scaled
    rw [mul_div_cancel_right₀ _ hn, he, mul_zero]

/-- Pass from two uniform estimates to the disc statement, with no sign
assumption on the central values or their multipliers. -/
theorem many_of_moments {D : FieldCase} {L : ℕ → ℂ → ℂ} (hL : ExtendsSeries D L)
    {a B X₀ : ℝ} (ha : 0 < a) (hB : 0 ≤ B) (hX₀ : 1 < X₀)
    (hm : ∀ X H : ℝ, X₀ ≤ X → X ^ ((9999 : ℝ) / 10000) ≤ H → H ≤ X →
      ∃ m : ℕ → ℂ, a * H ≤ ∑ k ∈ window X H, ‖scaled L X m k 0‖ ∧
        ∀ u : ℂ, ‖u‖ = 1 → ∑ k ∈ window X H, ‖scaled L X m k u‖ ^ 2 ≤ B * H) :
    ManyDiscs L := by
  let r : ℝ := min (1 / 2) (a / (4 * (2 + B)))
  have hr : 0 < r := by unfold r; positivity
  have hs : r ≤ 1 / 2 := min_le_left _ _
  have hr' : r * (4 * (2 + B)) ≤ a := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  refine ⟨r, r * (a / 2), X₀, hr, by positivity, hX₀, ?_⟩
  intro X H hx hh he
  have hx' := hX₀.trans_le hx
  have hh' := (Real.one_le_rpow hx'.le (by norm_num : 0 ≤ (9999 : ℝ) / 10000)).trans hh
  obtain ⟨m, h₁, h₂⟩ := hm X H hx hh he
  have hf (k : ℕ) (hk : k ∈ window X H) : Differentiable ℂ (scaled L X m k) := by
    have hk' := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hk).1).1
    have hd := (hL k (Nat.zero_le _ |>.trans_lt hk')).1
    have hd' : Differentiable ℂ (fun u : ℂ => 1 / 2 + u / (Real.log X : ℂ)) :=
      (differentiable_const _).add (differentiable_id.div_const _)
    exact (hd.comp hd').const_mul _
  refine le_trans ?_ ((disc_count _ _ hf hr hs h₁ h₂).trans
    (Nat.cast_le.mpr (scaled_count L hx' m)))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hr.le
  have hcard := window_size hx' hh'
  have h₃ := mul_le_mul_of_nonneg_left hcard hr.le
  have h₄ := mul_le_mul_of_nonneg_right hr' (by linarith : 0 ≤ H)
  linarith

end TruthMines.Results.AngularHecke
