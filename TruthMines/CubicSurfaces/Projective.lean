import TruthMines.CubicSurfaces.Permutation

/-! # The exponent in Manin's conjecture for every smooth cubic surface over ℚ -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.SurfaceSieve
open scoped Classical
noncomputable section
namespace CubicSurfaces

/-- No two of the integral vectors represent the same projective point. -/
def Separated (s : Finset Point) :=
  ∀ x ∈ s, ∀ y ∈ s, (∃ c : ℚ, ∀ i, (x i : ℚ) = c * y i) → x = y

variable {F : Form} {s : Finset Point} {B : ℕ} {ε : ℝ}

lemma Separated.inj (hs : Separated s) (e : Perm)
    (ht : ∀ x ∈ s, (permute e x) 3 ≠ 0) :
    Set.InjOn (fun x => frame x ℚ) (s.image (permute e)) := by
  intro u hu v hv h
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  refine congrArg (permute e) (hs x hx y hy ⟨(permute e x 3 : ℚ) / permute e y 3,fun i => ?_⟩)
  have he := congrFun h (e i)
  have ha : (permute e x 3 : ℚ) ≠ 0 := by exact_mod_cast ht x hx
  have hb : (permute e y 3 : ℚ) ≠ 0 := by exact_mod_cast ht y hy
  simp only [frame] at he
  rw [show permute e x (e i) = x i by simp [permute],
    show permute e y (e i) = y i by simp [permute]] at he
  rw [div_eq_div_iff ha hb] at he
  field_simp
  exact he.trans (mul_comm _ _)

lemma permute_injective (e : Perm) : Function.Injective (permute e) := by
  intro x y he
  ext i
  simpa [permute] using congrFun he (e i)

lemma chart_count (e : Perm) {C : ℝ} (h : ChartBound (rename e F) ε C)
    (hb : 0 < B) (hs : Separated s) (hc : ∀ x ∈ s, Chart (rename e F) B (permute e x)) :
    (#s : ℝ) ≤ C * (B:ℝ)^(1+ε) := by
  have hu : ∀ x ∈ s.image (permute e), Chart (rename e F) B x := by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    exact hc a ha
  have hh := h B hb _ hu (hs.inj e fun x hx => (hc x hx).last)
  rwa [card_image_of_injective _ (permute_injective e)] at hh

/-- Uniform in the height, for a fixed smooth cubic. The integral representatives
need neither primitivity nor a chosen sign. Only rational lines are removed. -/
theorem manin_upper (h : F.IsHomogeneous 3) (hs : Smooth F) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ B : ℕ, 0 < B → ∀ s : Finset Point, Separated s →
      (∀ x ∈ s, x ≠ 0 ∧ Small B x ∧ eval x F = 0 ∧ OffLines F x) →
        (#s : ℝ) ≤ C * (B : ℝ)^(1+ε) := by
  choose C hC hc using fun e : Perm => chart_bound h.rename_isHomogeneous (hs.perm e) hε
  refine ⟨∑ e, C e,sum_pos (fun e _ => hC e) univ_nonempty,?_⟩
  intro B hB s hi ht
  let t (e : Perm) := s.filter (fun x => Chart (rename e F) B (permute e x))
  have hu : s ⊆ univ.biUnion t := by
    intro x hx
    obtain ⟨h₀,h₁,h₂,h₃⟩ := ht x hx
    obtain ⟨e,he⟩ := exists_chart h hs h₀ h₁ h₂ h₃
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨hx,he⟩⟩
  refine (Nat.cast_le.mpr ((card_le_card hu).trans card_biUnion_le)).trans ?_
  rw [Nat.cast_sum,sum_mul]
  refine sum_le_sum fun e _ => chart_count e (hc e) hB ?_ ?_
  · exact fun x hx y hy => hi x (mem_filter.mp hx).1 y (mem_filter.mp hy).1
  · exact fun _ hx => (mem_filter.mp hx).2

end CubicSurfaces
