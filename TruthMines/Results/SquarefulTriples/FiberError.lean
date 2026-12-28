module

public import TruthMines.Results.SquarefulTriples.Telescope
public import TruthMines.Results.SquarefulTriples.RootFormula

/-!
# Uniform per-label error in the original positive count
-/

open Filter Finset Real Topology

@[expose] public noncomputable section

namespace SquarefulTriples.Form

variable {f : Form} {R X ε : ℝ}

lemma Minimum.le (hm : f.Minimum R) (hX : 0 < X) {p : Coord} (hp : p ∈ f.points X) :
    R ≤ X := by
  obtain ⟨hp,he⟩ := f.mem_points.mp hp
  obtain ⟨v,rfl⟩ := expand_onto hp.2.2.2
  obtain ⟨hv,hz,_⟩ := (valid_expand (valid_coprime hp)).mp hp
  rw [height_expand] at he
  by_contra! h
  exact (pow_lt_pow_left₀ h hX.le (by decide : 4 ≠ 0)).not_ge ((hm v hv hz).trans he)

lemma no_fiber (h : ¬(f.Reduced ∧ f.Coprime)) (X : ℝ) : f.fiber (X^4) = ∅ := by
  by_cases hf : f.Reduced
  · have hs : f.points X = ∅ := by
      exact eq_empty_iff_forall_notMem.mpr fun _ hp =>
        h ⟨hf,valid_coprime (f.mem_points.mp hp).1⟩
    have := f.four_le X
    rw [hs,card_empty] at this
    exact card_eq_zero.mp (by omega)
  exact f.fiber_empty hf _

lemma four_gap (hf : f.Reduced) (hε : 0 < ε) (hX : 1 ≤ X) (hR : 0 < R) (hm : f.Minimum R) :
    (#(f.points X) : ℝ) ≤ #(f.fiber (X^4))*4 + 4*(f.weight:ℝ)^ε/R*X^(1+ε) := by
  have hx := zero_lt_one.trans_le hX
  rcases (f.points X).eq_empty_or_nonempty with he | ⟨p,hp⟩
  · rw [he,card_empty,Nat.cast_zero]; positivity
  have hw : 1 ≤ (f.weight:ℝ) := by exact_mod_cast f.weight_pos
  have h₁ := one_le_rpow hw hε.le
  have h₂ : X ≤ X^(1+ε) := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hX (show 1 ≤ 1 + ε by linarith)
  have he := (Nat.cast_le (α := ℝ)).mpr (le_four hf X)
  push_cast at he
  refine he.trans (add_le_add le_rfl ?_)
  rw [div_mul_eq_mul_div,le_div_iff₀ hR]
  nlinarith [mul_le_mul h₁ ((hm.le hx hp).trans h₂) hR.le (by positivity)]

theorem uniform_fiber (hε : 0 < ε) (he : ε ≤ 1/2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Form, ∀ R X : ℝ, 0 < R → 1 ≤ X → f.Minimum R →
      |(#(f.fiber (X^4)) : ℝ) - f.coefficient * X^2| ≤ C * (f.weight : ℝ)^ε / R * X^(1+ε) := by
  obtain ⟨K,hK,h⟩ := Slope.primitive_doubling hε
  refine ⟨(K+4)/4,by positivity,?_⟩
  intro f R X hR hX hm
  by_cases hv : f.Reduced ∧ f.Coprime
  · obtain ⟨hf,hc⟩ := hv
    have hk : 0 ≤ K * (f.weight:ℝ)^ε / R := by positivity
    have hl := dyadic_limit (F := fun Y => (#(f.points Y) : ℝ)) he hk (zero_lt_one.trans_le hX)
      (fun Y hY => h f hc hf R Y hR hY hm) (mass_limit hf)
    have h₁ := four_gap hf hε hX hR hm
    have h₂ := (Nat.cast_le (α := ℝ)).mpr (f.four_le X)
    have h₃ : 0 ≤ 4*(f.weight:ℝ)^ε/R*X^(1+ε) := by positivity
    push_cast at h₂
    rw [abs_le] at hl ⊢
    ring_nf at hl h₁ h₂ h₃ ⊢
    constructor <;> linarith
  rw [no_fiber hv,coefficient_zero hv,card_empty,Nat.cast_zero,zero_mul,sub_zero,abs_zero]
  positivity

end SquarefulTriples.Form
