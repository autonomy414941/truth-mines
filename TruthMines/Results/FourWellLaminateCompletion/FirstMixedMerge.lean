module

public import TruthMines.Results.FourWellLaminateCompletion.JoinGeometry
import Mathlib.Tactic.Positivity

/-! A pair-incidence obstruction below the first mixed merger in a finite
prelaminate, robust under arbitrary splitting/repetition of the original
weights. No bound is imposed on the correcting support. -/
@[expose] public noncomputable section
namespace TruthMines.Results.FourWellLaminateCompletion

variable {k n : ℕ} {A : Fin k → Mat n}

private def Kind (A : Fin k → Mat n) (X : Mat n) (m : Fin k → ℝ) : Prop :=
  (X 0 = 0 ∧ m = 0) ∨
    ∃ i, Ruled (A i 0) (A i 1) X ∧ ∀ j, j ≠ i → m j = 0

private theorem kind_join {X Y Z : Mat n} {m l : Fin k → ℝ} {u v : ℝ}
    (hn : ∀ i, A i 0 ≠ 0)
    (sep : ∀ i j, i ≠ j → ¬Incident (A i 0) (A i 1) (A j 0) (A j 1))
    (hu : 0 < u) (hv : 0 < v) (hx : Kind A X m) (hy : Kind A Y l)
    (co : Compatible X Y) (centre : (u+v) • Z = u • X+v • Y) : Kind A Z (m+l) := by
  rcases hx with ⟨hx,rfl⟩ | ⟨i,hx,mx⟩ <;> rcases hy with ⟨hy,rfl⟩ | ⟨j,hy,my⟩
  · left
    exact ⟨by rw [root_weighted hu hv centre 0,hx,hy,smul_zero,smul_zero,zero_add],zero_add _⟩
  · right
    obtain ⟨b,hb⟩ := flat_on_line (hn j) hy hx co.symm
    obtain ⟨c,hc,d,y₀,y₁⟩ := hy
    refine ⟨j,ruled_weighted (a:=0) hu hv (by simpa using mul_pos hv hc)
      (by simpa using hx) y₀ hb y₁ centre,?_⟩
    simpa only [zero_add] using my
  · right
    obtain ⟨d,hd⟩ := flat_on_line (hn i) hx hy co
    obtain ⟨a,ha,b,x₀,x₁⟩ := hx
    refine ⟨i,ruled_weighted (c:=0) hu hv (by simpa using mul_pos hu ha)
      x₀ (by simpa using hy) x₁ hd centre,?_⟩
    simpa only [add_zero] using mx
  · by_cases h : i = j
    · subst j
      obtain ⟨a,ha,b,x₀,x₁⟩ := hx
      obtain ⟨c,hc,d,y₀,y₁⟩ := hy
      right
      refine ⟨i,ruled_weighted hu hv (add_pos (mul_pos hu ha) (mul_pos hv hc))
        x₀ y₀ x₁ y₁ centre,?_⟩
      intro j hj
      simp [mx j hj,my j hj]
    · exact False.elim ((sep i j h) (compatible_ruled hx hy co))

private theorem kind_of_split {u : ℝ} {X : Mat n} {m : Fin k → ℝ}
    (hn : ∀ i, A i 0 ≠ 0)
    (sep : ∀ i j, i ≠ j → ¬Incident (A i 0) (A i 1) (A j 0) (A j 1))
    (T : Split A u X m) : Kind A X m := by
  induction T with
  | well i w hw =>
    right
    exact ⟨i,ruled_self _,fun j hj => Pi.single_eq_of_ne hj _⟩
  | plane q w hw => exact Or.inl ⟨rfl,rfl⟩
  | join l r co cmp ih jh => exact kind_join hn sep l.mass_pos r.mass_pos ih jh co cmp

/-- If no two distinct original wells can meet after pure one-well
transports, no positive original mass can reach a root on the flat plane.
Even a *single* positive type cannot disappear at that root. -/
theorem no_completion_of_skew {w : Fin k → ℝ} (q : Row n)
    (hn : ∀ i, A i 0 ≠ 0) (h : ∃ i, 0 < w i)
    (sep : ∀ i j, i ≠ j → ¬Incident (A i 0) (A i 1) (A j 0) (A j 1)) :
    ¬ Completes A w q := by
  rintro ⟨M,T⟩
  rcases kind_of_split hn sep T with ⟨_,hzero⟩ | ⟨i,⟨a,ha,b,hr,_⟩,_⟩
  · obtain ⟨i,hi⟩ := h
    exact (ne_of_gt hi) (congrFun hzero i)
  · exact (smul_ne_zero (ne_of_gt ha) (hn i)) hr.symm

end TruthMines.Results.FourWellLaminateCompletion
end
