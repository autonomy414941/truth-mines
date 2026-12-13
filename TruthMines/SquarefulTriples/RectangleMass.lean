import TruthMines.SquarefulTriples.RectangleSigns

/-!
# Size of the local mass on a monochromatic rectangle
-/

open Filter Finset Real

noncomputable section

namespace SquarefulTriples.Rectangles

variable {p : ℕ} {u : ℕ × ℕ} {b : Box} {j : Colour} {X : ℝ}

lemma odd_mass {n : ℤ} (h : PrimePair u) (hs : legendre u.1 n = 1 ∧ legendre u.2 n = 1) :
    1 ≤ Form.oddFactors (number u) n ∧ Form.oddFactors (number u) n ≤ 4 := by
  have ha : 1 ≤ (u.1 : ℝ) := by exact_mod_cast h.left.pos
  have hb : 1 ≤ (u.2 : ℝ) := by exact_mod_cast h.right.pos
  have h₁ := zero_lt_one.trans_le ha
  have h₂ := zero_lt_one.trans_le hb
  rw [Form.oddFactors,h.factors,prod_pair h.lt.ne,hs.1,hs.2,Int.cast_one]
  constructor
  · apply one_le_mul_of_one_le_of_one_le
    · exact (one_le_div (by positivity)).mpr
        (add_le_add le_rfl ((div_le_iff₀ h₁).mpr (by linarith)))
    · exact (one_le_div (by positivity)).mpr
        (add_le_add le_rfl ((div_le_iff₀ h₂).mpr (by linarith)))
  · rw [show (4:ℝ) = 2*2 by norm_num]
    apply mul_le_mul _ _ (by positivity) (by norm_num)
    · rw [div_le_iff₀ (by positivity)]; linarith [show (0:ℝ) < 1 / u.1 by positivity]
    · rw [div_le_iff₀ (by positivity)]; linarith [show (0:ℝ) < 1 / u.2 by positivity]

lemma PrimeBox.mass (h : PrimeBox b) (hm : Mono colour j b) :
    1 ≤ h.form.coefficient * (π * √((h.form.weight : ℝ)^3)) ∧
      h.form.coefficient * (π * √((h.form.weight : ℝ)^3)) ≤ 16 := by
  obtain ⟨hl,hr⟩ := h.symbols hm
  obtain ⟨ha,hb⟩ := odd_mass h.lo hl
  obtain ⟨hc,hd⟩ := odd_mass h.hi hr
  have hw := h.form.weight_pos
  have he : h.form.coefficient * (π * √((h.form.weight : ℝ)^3)) =
      Form.oddFactors (number b.1) (number b.2) * Form.oddFactors (number b.2) (number b.1) := by
    rw [Form.coefficient_predicted,Form.predicted,ite_eq_left h.reduced,h.dyadic hm]
    simp only [form,Nat.cast_one,mul_one,show ∀ n : ℤ, Form.oddFactors 1 n = 1 by
      simp [Form.oddFactors]]
    change 0 < (number b.1 * number b.2 * 1) at hw
    have := h.lo.pos
    have := h.hi.pos
    unfold Form.weight
    simp only [Nat.cast_mul,mul_one]
    field_simp
  rw [he]
  exact ⟨one_le_mul_of_one_le_of_one_le ha hc,
    (mul_le_mul hb hd (by linarith) (by norm_num)).trans_eq (by norm_num)⟩

lemma PrimeBox.size (h : PrimeBox b) (hx : 0 < X)
    (hu : b.1 ∈ pairs (Gap.block X)) (hv : b.2 ∈ pairs (Gap.block (2*X))) :
    (2*X)^4 ≤ (h.form.weight : ℝ) ∧ (h.form.weight : ℝ) ≤ (8*X)^4 := by
  obtain ⟨⟨h₁,h₂⟩,_⟩ := mem_pairs.mp hu
  obtain ⟨⟨h₃,h₄⟩,_⟩ := mem_pairs.mp hv
  obtain ⟨_,_,a₁,a₂⟩ := Gap.mem_block h₁
  obtain ⟨_,_,b₁,b₂⟩ := Gap.mem_block h₂
  obtain ⟨_,_,c₁,c₂⟩ := Gap.mem_block h₃
  obtain ⟨_,_,d₁,d₂⟩ := Gap.mem_block h₄
  simp only [form,Form.weight,number,mul_one,Nat.cast_mul]
  have hs (r : ℝ) : r^4 = r*r*(r*r) := by ring
  rw [hs,hs]
  constructor <;> gcongr <;> linarith

end SquarefulTriples.Rectangles
