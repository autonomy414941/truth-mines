module

public import TruthMines.Results.PowerMoment.ConicBound

/-! # Counting the presentations of the coefficient product -/

@[expose] public section

open Finset Real
open scoped Classical
noncomputable section
namespace PowerMoment

abbrev Coeff := ℕ × ℕ × ℕ
def prod (w : Coeff) := w.1 * w.2.1 * w.2.2
def forms (U : ℕ) := Icc 1 U ×ˢ (Icc 1 U ×ˢ Icc 1 U)

lemma mem_forms {U : ℕ} {w : Coeff} : w ∈ forms U ↔
    (1 ≤ w.1 ∧ w.1 ≤ U) ∧ (1 ≤ w.2.1 ∧ w.2.1 ≤ U) ∧ 1 ≤ w.2.2 ∧ w.2.2 ≤ U := by
  simp only [forms,mem_product,mem_Icc,and_assoc]

lemma prod_mem {U : ℕ} {w : Coeff} (hw : w ∈ forms U) :
    prod w ∈ Icc 1 (U^3) := by
  obtain ⟨⟨a,b⟩,⟨c,d⟩,e,f⟩ := mem_forms.mp hw
  unfold prod
  exact mem_Icc.mpr ⟨Nat.mul_pos (Nat.mul_pos a c) e,by rw [pow_succ,sq]; gcongr⟩

lemma product_choices (n U : ℕ) :
    #{w ∈ forms U | prod w = n} ≤ (#n.divisors)^2 := by
  rw [sq,← card_product]
  apply card_le_card_of_injOn (fun w : Coeff => (w.1,w.2.1))
  · intro w hw
    obtain ⟨hw',rfl⟩ := mem_filter.mp hw
    have hn : prod w ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (prod_mem hw')).1
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨dvd_mul_of_dvd_left (dvd_mul_right _ _) _,hn⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (dvd_mul_left _ _) _,hn⟩⟩
  · rintro ⟨a,b,c⟩ hx ⟨a',b',c'⟩ hy e
    obtain ⟨h,g⟩ := Prod.mk.inj e
    dsimp at h g
    subst a' b'
    obtain ⟨ha,hb,_⟩ := mem_forms.mp (mem_filter.mp hx).1
    have ht : a*b*c = a*b*c' := (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
    rw [Nat.eq_of_mul_eq_mul_left (Nat.mul_pos ha.1 hb.1) ht]

lemma cost_nn (B U n : ℕ) : 0 ≤ cost B U n := by unfold cost rate; positivity

theorem forms_cost (B U : ℕ) :
    ∑ w ∈ forms U, cost B U (prod w) ≤
    ∑ n ∈ Icc 1 (U^3), (#n.divisors:ℝ)^2 * cost B U n := by
  rw [← sum_fiberwise_of_maps_to (g := prod) (t := Icc 1 (U^3)) (fun _ hw => prod_mem hw)]
  refine sum_le_sum fun n _ => ?_
  calc
    _ = ∑ _w ∈ (forms U).filter (fun w => prod w = n), cost B U n :=
      sum_congr rfl fun w hw => congrArg (cost B U) (mem_filter.mp hw).2
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast product_choices n U) (cost_nn _ _ _)

end PowerMoment
