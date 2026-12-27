module

public import TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumnObstruction

/-!
# Column exclusions on a symmetric cube of side four

An upper bound on the near correlations and a sharper bound on the
correlations at transverse separation two give the full Gram estimate.
Only pointwise bounds on these two sets of entries are needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn

open scoped InnerProductSpace

variable {E ι J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype J]

/-- A cover by the off-diagonal columns at the two transverse distances.
An overcount in either list merely weakens the resulting bound. -/
structure Cover (v : J → E) (n f : ℕ) (c y : ℝ) : Prop where
  diag : ∀ i, ‖v i‖^2 ≤ 1
  row : ∀ i, ∃ P Q : Finset J, P.card ≤ n ∧ Q.card ≤ f ∧
    (∀ j, j = i ∨ j ∈ P ∨ j ∈ Q) ∧
    (∀ j ∈ P, ‖⟪v i,v j⟫_ℂ‖ ≤ c) ∧ (∀ j ∈ Q, ‖⟪v i,v j⟫_ℂ‖ ≤ y)

variable {v : J → E} {n f : ℕ} {c y p g x h s A : ℝ}

theorem Cover.bound (H : Cover v n f c y) (i : J) :
    (∑ j, ‖⟪v i,v j⟫_ℂ‖^2) ≤ 1+n*c^2+f*y^2 := by
  classical
  obtain ⟨P,Q,hP,hQ,hpq,hc,hy⟩ := H.row i
  have hb (j : J) : ‖⟪v i,v j⟫_ℂ‖^2 ≤ (if j=i then 1 else 0) +
      (if j ∈ P then c^2 else 0) + (if j ∈ Q then y^2 else 0) := by
    have h₀ : 0 ≤ (if j=i then (1:ℝ) else 0) := by split <;> norm_num
    have h₁ : 0 ≤ (if j ∈ P then c^2 else 0) := by split <;> positivity
    have h₂ : 0 ≤ (if j ∈ Q then y^2 else 0) := by split <;> positivity
    rcases hpq j with rfl|hj|hj
    · rw [ite_eq_left rfl]
      apply le_trans _ (le_add_of_nonneg_right h₂)
      apply le_trans _ (le_add_of_nonneg_right h₁)
      exact pow_le_one₀ (norm_nonneg _) ((norm_inner_le_norm _ _).trans
        (by rw [← sq]; exact H.diag _))
    · rw [ite_eq_left hj]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hc _ hj) 2).trans
        ((le_add_of_nonneg_left h₀).trans (le_add_of_nonneg_right h₂))
    · rw [ite_eq_left hj]
      exact (pow_le_pow_left₀ (norm_nonneg _) (hy _ hj) 2).trans
        (le_add_of_nonneg_left (add_nonneg h₀ h₁))
  refine (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hb j)).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
  gcongr

def price (n f : ℕ) (p x g : ℝ) : ℝ := 1+n*x^2+f*(2*p*x+g)^2

theorem Cover.scale (H : Cover v n f c (2*p*c+g)) (hp : 0 ≤ p)
    (hg : 0 ≤ g) (hx : g < x) (hc : x ≤ c) :
    (∑ i, ∑ j, ‖⟪v i,v j⟫_ℂ‖^2) ≤
      (Fintype.card J : ℝ) * price n f p x g * (c/x)^2 := by
  have hx₀ := hg.trans_lt hx
  have h₁ : 1 ≤ c/x := (one_le_div hx₀).mpr hc
  have h₂ : 2*p*c+g ≤ (2*p*x+g)*(c/x) := by
    rw [add_mul, mul_assoc (2*p), mul_div_cancel₀ _ hx₀.ne']
    exact add_le_add le_rfl (le_mul_of_one_le_right hg h₁)
  have h₃ := hx₀.trans_le hc
  have h₄ : c = x*(c/x) := (mul_div_cancel₀ _ hx₀.ne').symm
  rw [mul_assoc]
  apply le_trans _ (show (∑ _i : J, price n f p x g * (c/x)^2) ≤ _ by simp)
  apply Finset.sum_le_sum
  intro i _
  refine (H.bound i).trans ?_
  have hm : 1+n*c^2+f*(2*p*c+g)^2 ≤
      (c/x)^2+n*(x*(c/x))^2+f*((2*p*x+g)*(c/x))^2 := by
    apply add_le_add
    · rw [← h₄]
      exact add_le_add (one_le_pow₀ h₁) le_rfl
    · gcongr
  exact hm.trans (le_of_eq (by unfold price; ring))

theorem cube (b : HilbertBasis ι ℂ E) (H : Cover v n f c (2*p*c+g))
    {r : ι → ℝ} [Nonempty J] (hp : 0 ≤ p) (hg : 0 ≤ g) (hx : g < x)
    (hc : x ≤ c) (hh : 0 < h) (hs : 0 ≤ s)
    (hA : (Fintype.card J : ℝ) * (c-g) ≤ (1+p^2)*A)
    (hr : ∀ i, 0 ≤ r i) (hZ : HasSum (fun i => weight b v i * r i) A)
    (hex : s * price n f p x g * (1+p^2)^3 < h * Fintype.card J * (x-g)^3) :
    ∃ F : Finset ι, s/h < ∑ i ∈ F, r i^3 := by
  refine exclusion b v (by decide : 2 ≤ 3) (Nat.cast_pos.mpr Fintype.card_pos) (by positivity)
    hg hx hc hh hs hA ?_ (H.scale hp hg hx hc) hr hZ hex
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => H.diag i)

end TruthMines.Core.MeasureTheory.GaugeTheory.ElectricColumn
