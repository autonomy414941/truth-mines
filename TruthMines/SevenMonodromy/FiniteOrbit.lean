module

public import TruthMines.SevenMonodromy.Place
public import Mathlib.Data.Finset.Max

/-!
# No fixed vector after finite base change

An orbit under a subgroup of finite index gives a finite orbit under
the original group if the subgroup fixes the vector. We rule out
all nonzero finite orbits directly on the common rational six-space.
This applies in particular to the double covers of the base used in
comparing the two systems.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

open Period

/-- A real coordinate exhibiting the expansion of a product of turns. -/
def expanding : Six →ₗ[ℚ] ℝ where
  toFun x := (α-3)*((x 0 : ℝ) + α*x 1) - ((x 2 : ℝ) + α*x 3)
  map_add' x y := by simp; ring
  map_smul' r x := by simp [Algebra.smul_def]; ring

theorem recurrence (x : Six) :
    expanding (action local0 (action local1 x)) +
    expanding (action local1 (action local0 x)) = (1-α) * expanding x := by
  have h₀ : action local0 x =
      ![-x 0,-x 1,-x 2,-x 3,x 0-x 1-x 2+x 4,x 0+6*x 1-x 3+x 5] := by
    funext i
    fin_cases i <;> simp [action, scalar_apply, local0, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring
  have h₁ (v : Six) : action local1 v = ![-v 0-v 4,-v 1-v 5,v 2,v 3,v 4,v 5] := by
    funext i
    fin_cases i <;> simp [action, scalar_apply, local1, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ] <;> ring
  have h₂ (v : Six) : expanding (action local0 v) = - expanding v := by
    simp [expanding, action, scalar_apply, local0, Entries.read, mulVec,
      dotProduct, Fin.sum_univ_succ]
    ring
  rw [h₂, h₀, h₁, h₁]
  have hr := alpha_relation
  simp [expanding]
  grind

theorem expansion : 2 < |1-α| := by
  have he := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 21)
  have ha : 3 < α := by
    unfold α
    nlinarith [Real.sqrt_nonneg 21]
  rw [abs_of_neg (by linarith : 1-α < 0)]
  linarith

theorem expanding_zero {S : Set Six} (hs : S.Finite)
    (h₀ : ∀ v ∈ S, action local0 v ∈ S) (h₁ : ∀ v ∈ S, action local1 v ∈ S)
    (v : Six) (hv : v ∈ S) : expanding v = 0 := by
  classical
  obtain ⟨x,hx,hm⟩ := hs.toFinset.exists_max_image (fun w => |expanding w|)
    ⟨v, hs.mem_toFinset.mpr hv⟩
  have h (w) (hw : w ∈ S) : |expanding w| ≤ |expanding x| := hm w (hs.mem_toFinset.mpr hw)
  have hxx := hs.mem_toFinset.mp hx
  have he : |1-α| * |expanding x| ≤ 2 * |expanding x| := by
    rw [← abs_mul, ← recurrence, two_mul]
    exact (abs_add_le _ _).trans
      (add_le_add (h _ (h₀ _ (h₁ x hxx))) (h _ (h₁ _ (h₀ x hxx))))
  have hz : |expanding x| ≤ 0 :=
    le_of_not_gt (fun ht => (mul_lt_mul_of_pos_right expansion ht).not_ge he)
  exact abs_nonpos_iff.mp ((h v hv).trans hz)

theorem spans {S : Set Six} {a : Sq 6} (h : ∀ v ∈ S, action a v ∈ S) :
    ∀ v ∈ Submodule.span ℚ S, action a v ∈ Submodule.span ℚ S := by
  change Submodule.span ℚ S ≤ (Submodule.span ℚ S).comap (action a)
  exact Submodule.span_le.mpr (fun v hv => Submodule.subset_span (h v hv))

theorem no_finite_orbit {S : Set Six} (hs : S.Finite)
    (h₀ : ∀ v ∈ S, action local0 v ∈ S) (h₁ : ∀ v ∈ S, action local1 v ∈ S)
    (h₂ : ∀ v ∈ S, action local2 v ∈ S) :
    ∀ v ∈ S, v = 0 := by
  have he : Submodule.span ℚ S ≤ expanding.ker :=
    Submodule.span_le.mpr (fun v hv => expanding_zero hs h₀ h₁ v hv)
  have h : Stable (Submodule.span ℚ S) := ⟨spans h₀,spans h₁,spans h₂⟩
  rcases h.irreducible with bot | top
  · intro v hv
    have e : v ∈ Submodule.span ℚ S := Submodule.subset_span hv
    rwa [bot, Submodule.mem_bot] at e
  · have bad : middle 1 0 ∈ expanding.ker := he (by rw [top]; trivial)
    simp [LinearMap.mem_ker, expanding, middle] at bad

end

end TruthMines.SevenMonodromy
