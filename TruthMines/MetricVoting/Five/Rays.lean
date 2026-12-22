module

public import TruthMines.MetricVoting.Five.Fixed
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A finite list from signed minors

After the zero coordinate is deleted, three active equations of rank three
determine a ray. We find the equations by testing directions on three of
the positive coordinates. Cramer's rule gives an explicit representative.
-/

@[expose] public section

namespace TruthMines.MetricVoting.Five

open Finset

abbrev Slot := Fin 5

noncomputable def unit (a j : C) : ℝ := if j = a then 1 else 0

noncomputable def coeff (e : Equation) (i : C) : ℝ :=
  (unit i e.1.1 - unit i e.1.2) - (unit i e.2.1 - unit i e.2.2)

noncomputable def minor (e f g : Equation) (a b c : C) : ℝ :=
  (coeff e b * coeff f c - coeff e c * coeff f b) * coeff g a +
  (coeff e c * coeff f a - coeff e a * coeff f c) * coeff g b +
  (coeff e a * coeff f b - coeff e b * coeff f a) * coeff g c

noncomputable def cofactor (r : Slot ≃ C) (e f g : Equation) (i : C) : ℝ :=
  ![0, -minor e f g (r 4) (r 2) (r 3), -minor e f g (r 1) (r 4) (r 3),
    -minor e f g (r 1) (r 2) (r 4), minor e f g (r 1) (r 2) (r 3)] (r.symm i)

noncomputable def ray (r : Slot ≃ C) (e f g : Equation) (i : C) : ℝ :=
  cofactor r e f g i / ∑ j, cofactor r e f g j

/-- Only the displayed finite family of normalized cofactor vectors is tested. -/
def Required {V : Type} (P : V → C → ℕ) (a : C) (x : C → ℝ) : Prop :=
  Normalized x ∧ (∃! i, x i = 0) ∧ ¬ Single a x ∧
  ∃ (r : Slot ≃ C) (e f g : Equation), x (r 0) = 0 ∧
    Active P x e ∧ Active P x f ∧ Active P x g ∧
    minor e f g (r 1) (r 2) (r 3) ≠ 0 ∧ x = ray r e f g

variable {V : Type} [Fintype V] {P : V → C → ℕ} {x : C → ℝ}

private theorem independent (hx : Normalized x) (hr : Rigid P x)
    (r : Slot ≃ C) (hz : ∀ i, x i = 0 → i = r 0) (u v w : ℝ)
    (h : ∀ e, Active P x e →
      u * coeff e (r 1) + v * coeff e (r 2) + w * coeff e (r 3) = 0) :
    u = 0 ∧ v = 0 ∧ w = 0 := by
  let y (i : C) := u * unit (r 1) i + v * unit (r 2) i + w * unit (r 3) i
  have he (e) (ha : Active P x e) : Holds e y := by
    have hh := h e ha
    unfold coeff at hh
    unfold Holds y
    linear_combination hh
  have hd := determined (y := y) hx hr (fun i hi => by
    rw [hz i hi]
    simp [y,unit,r.injective.eq_iff]) he
  have hn : x (r 4) ≠ 0 := fun h₄ => (by decide : (4 : Slot) ≠ 0) (r.injective (hz _ h₄))
  have hs : ∑ i, y i = 0 := by
    apply (mul_eq_zero.mp (show (∑ i, y i) * x (r 4) = 0 from ?_)).resolve_right hn
    rw [← hd]
    simp [y,unit,r.injective.eq_iff]
  have h₀ (i : C) : y i = 0 := by rw [hd,hs,zero_mul]
  simpa [y,unit,r.injective.eq_iff] using And.intro (h₀ (r 1)) (And.intro (h₀ (r 2)) (h₀ (r 3)))

private theorem spanning_triple (hx : Normalized x) (hr : Rigid P x)
    (r : Slot ≃ C) (hz : ∀ i, x i = 0 → i = r 0) :
    ∃ e f g, Active P x e ∧ Active P x f ∧ Active P x g ∧
      minor e f g (r 1) (r 2) (r 3) ≠ 0 := by
  have hi := independent hx hr r hz
  have h₁ : ∃ e, Active P x e ∧ coeff e (r 1) ≠ 0 := by
    by_contra! h
    exact one_ne_zero (hi 1 0 0 fun e he => by simp [h e he]).1
  obtain ⟨e,he,he'⟩ := h₁
  have h₂ : ∃ f, Active P x f ∧
      coeff e (r 1) * coeff f (r 2) - coeff e (r 2) * coeff f (r 1) ≠ 0 := by
    by_contra! h
    exact he' (hi (-coeff e (r 2)) (coeff e (r 1)) 0 fun f hf => by
      linear_combination h f hf).2.1
  obtain ⟨f,hf,hf'⟩ := h₂
  have h₃ : ∃ g, Active P x g ∧ minor e f g (r 1) (r 2) (r 3) ≠ 0 := by
    by_contra! h
    exact hf' (hi _ _ _ (fun g hg => h g hg)).2.2
  obtain ⟨g,hg,hg'⟩ := h₃
  exact ⟨e,f,g,he,hf,hg,hg'⟩

private theorem expansion (r : Slot ≃ C) (hz : x (r 0) = 0) {e : Equation}
    (h : Holds e x) :
    coeff e (r 1)*x (r 1) + coeff e (r 2)*x (r 2) +
    coeff e (r 3)*x (r 3) + coeff e (r 4)*x (r 4) = 0 := by
  have hs : ∑ i, coeff e i * x i = 0 := by
    unfold Holds at h
    simp only [coeff,unit,sub_mul,sum_sub_distrib,ite_mul,one_mul,zero_mul,
      Fintype.sum_ite_eq,h,sub_self]
  rwa [← r.sum_comp,Fin.sum_univ_five,hz,mul_zero,zero_add] at hs

private theorem cramer (r : Slot ≃ C) (hz : x (r 0) = 0)
    {e f g : Equation} (he : Holds e x) (hf : Holds f x) (hg : Holds g x) :
    ∀ i, cofactor r e f g i * x (r 4) = minor e f g (r 1) (r 2) (r 3) * x i := by
  have h₁ := expansion r hz he
  have h₂ := expansion r hz hf
  have h₃ := expansion r hz hg
  intro i
  obtain ⟨k,rfl⟩ := r.surjective i
  unfold cofactor
  rw [r.symm_apply_apply]
  fin_cases k
  · simp [hz]
  · change -minor e f g (r 4) (r 2) (r 3) * _ = _ * x (r 1)
    unfold minor
    linear_combination
      (coeff f (r 3)*coeff g (r 2) - coeff f (r 2)*coeff g (r 3)) * h₁ +
      (coeff e (r 2)*coeff g (r 3) - coeff e (r 3)*coeff g (r 2)) * h₂ +
      (coeff e (r 3)*coeff f (r 2) - coeff e (r 2)*coeff f (r 3)) * h₃
  · change -minor e f g (r 1) (r 4) (r 3) * _ = _ * x (r 2)
    unfold minor
    linear_combination
      (coeff f (r 1)*coeff g (r 3) - coeff f (r 3)*coeff g (r 1)) * h₁ +
      (coeff e (r 3)*coeff g (r 1) - coeff e (r 1)*coeff g (r 3)) * h₂ +
      (coeff e (r 1)*coeff f (r 3) - coeff e (r 3)*coeff f (r 1)) * h₃
  · change -minor e f g (r 1) (r 2) (r 4) * _ = _ * x (r 3)
    unfold minor
    linear_combination
      (coeff f (r 2)*coeff g (r 1) - coeff f (r 1)*coeff g (r 2)) * h₁ +
      (coeff e (r 1)*coeff g (r 2) - coeff e (r 2)*coeff g (r 1)) * h₂ +
      (coeff e (r 2)*coeff f (r 1) - coeff e (r 1)*coeff f (r 2)) * h₃
  · rfl

theorem required_of_rigid {a : C} (hx : Normalized x) (hr : Rigid P x)
    (hu : ∃! i, x i = 0) (ha : ¬ Single a x) : Required P a x := by
  refine ⟨hx,hu,ha,?_⟩
  obtain ⟨z,hz,hz'⟩ := hu
  let p : Slot ≃ C := Fintype.equivOfCardEq (by simp [Slot,C,TwoLevel.Names])
  let r := p.trans (Equiv.swap (p 0) z)
  have heq : r 0 = z := Equiv.swap_apply_left _ _
  have h0 : x (r 0) = 0 := heq ▸ hz
  have hun (i) (hi : x i = 0) : i = r 0 := (hz' i hi).trans heq.symm
  obtain ⟨e,f,g,he,hf,hg,hdet⟩ := spanning_triple hx hr r hun
  refine ⟨r,e,f,g,h0,he,hf,hg,hdet,?_⟩
  have hm := cramer r h0 he.holds hf.holds hg.holds
  have hs : (∑ j, cofactor r e f g j) * x (r 4) = minor e f g (r 1) (r 2) (r 3) := by
    rw [sum_mul,sum_congr rfl (fun i _ => hm i),← mul_sum,hx.2.2,mul_one]
  have hn := mul_ne_zero_iff.mp (hs.trans_ne hdet)
  ext i
  apply (eq_div_iff hn.1).mpr
  apply mul_right_cancel₀ hn.2
  rw [mul_assoc,hs,hm,mul_comm]

end TruthMines.MetricVoting.Five
