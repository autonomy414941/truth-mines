module

public import TruthMines.Results.VacuumLens.Statement.Monodromy
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Removing the endpoint divisor
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology Polynomial

namespace Clears

/-- Product over distinct sites. The extra factor at a puncture is
handled before applying the simple pole decomposition. -/
noncomputable def divisor (s : Finset ℝ) : Polynomial ℝ := ∏ i ∈ s, (X - C i)

variable {s : Finset ℝ} {x h : ℝ}

theorem eval_divisor (s : Finset ℝ) (x : ℝ) :
    (divisor s).eval x = ∏ i ∈ s, (x-i) := by
  simp [divisor,Polynomial.eval_prod]

theorem outside (hx : x ∉ s) : ∏ i ∈ s, (x-i) ≠ 0 :=
  prod_ne_zero_iff.mpr fun _ hi => sub_ne_zero.mpr fun he => hx (he.symm ▸ hi)

private theorem remove (p : Polynomial ℝ) (ha : x ∉ s) :
    ∃ (c : ℝ) (q : Polynomial ℝ), ∀ y : ℝ,
      p.eval y = c*(∏ i ∈ s, (y-i))+(y-x)*q.eval y := by
  let c := p.eval x/(divisor s).eval x
  have hn : (divisor s).eval x ≠ 0 := by rw [eval_divisor]; exact outside ha
  have hd : X-C x ∣ p-C c*divisor s := by
    rw [dvd_iff_isRoot,IsRoot,eval_sub,eval_mul,eval_C]
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ hn).symm
  obtain ⟨q,hq⟩ := hd
  refine ⟨c,q,fun y => ?_⟩
  have he := congrArg (Polynomial.eval y) hq
  simp only [eval_sub,eval_mul,eval_X,eval_C,eval_divisor] at he
  rw [← he]
  ring

private theorem simple (s : Finset ℝ) (p : Polynomial ℝ) :
    ∃ (q : Polynomial ℝ) (r : ℝ → ℝ), ∀ x ∉ s,
      p.eval x/(∏ i ∈ s, (x-i)) = q.eval x+∑ i ∈ s, r i/(x-i) := by
  induction s using Finset.induction_on generalizing p with
  | empty => exact ⟨p,fun _ => 0,by simp⟩
  | @insert a s ha ih =>
    obtain ⟨c,b,hb⟩ := remove p ha
    obtain ⟨q,r,hr⟩ := ih b
    refine ⟨q,fun i => if i=a then c else r i,fun x hx => ?_⟩
    have h₁ : x-a ≠ 0 := sub_ne_zero.mpr fun he => hx (he ▸ mem_insert_self _ _)
    have h₂ : x ∉ s := fun h => hx (mem_insert_of_mem h)
    have h₃ := outside h₂
    have hs : (∑ i ∈ s, (if i=a then c else r i)/(x-i)) = ∑ i ∈ s, r i/(x-i) := by
      refine sum_congr rfl fun i hi => ?_
      rw [ite_eq_right (show i ≠ a from fun he => ha (he ▸ hi))]
    rw [prod_insert ha,sum_insert ha,hs]
    simp only [↓reduceIte]
    rw [hb,add_left_comm (q.eval x),← hr x h₂]
    field_simp

private theorem repeated (p : Polynomial ℝ) (hz : 0 ∈ s) :
    ∃ (c : ℝ) (q : Polynomial ℝ), ∀ x ∉ s,
      p.eval x/(x*(∏ i ∈ s, (x-i))) =
        q.eval x/(∏ i ∈ s, (x-i))+c/x^2 := by
  obtain ⟨c,q,hq⟩ := remove p (notMem_erase (0:ℝ) s)
  refine ⟨c,q,fun x hx => ?_⟩
  have h₁ : x ≠ 0 := fun he => hx (he.symm ▸ hz)
  have h₂ := outside (show x ∉ s.erase 0 from fun h => hx (mem_erase.mp h).2)
  rw [← mul_prod_erase s (fun i => x-i) hz,hq,sub_zero]
  field_simp
  ring

theorem avoid (s : Finset ℝ) (l : Filter ℝ) (h : ∀ a : ℝ, ∀ᶠ x in l, x ≠ a) :
    ∀ᶠ x in l, x ∉ s := by
  have h₁ : ∀ᶠ x in l, ∀ i ∈ s, x ≠ i := (eventually_all_finset _).mpr fun i _ => h i
  filter_upwards [h₁] with x hx
  exact fun hi => hx x hi rfl

theorem small (s : Finset ℝ) (r : ℝ → ℝ) (c : ℝ) :
    Tendsto (fun x => (∑ i ∈ s, r i/(x-i))+c/x^2) atTop (𝓝 0) := by
  have hi (a : ℝ) (_ : a ∈ s) : Tendsto (fun x => r a/(x-a)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (by
      simpa only [sub_eq_add_neg] using! (tendsto_atTop_add_const_right atTop (-a) tendsto_id))
  have hc : Tendsto (fun x => c/x^2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by decide))
  simpa using (tendsto_finsetSum s hi).add hc

private theorem vanishes (p : Polynomial ℝ)
    (hp : Tendsto (fun x => p.eval x) atTop (𝓝 0)) : p = 0 := by
  have hd : p.degree < (1 : Polynomial ℝ).degree :=
    (p.div_tendsto_atTop_zero_iff_degree_lt 1 one_ne_zero).mp (by simpa)
  rw [degree_one] at hd
  ext n
  rw [coeff_zero]
  exact (degree_lt_iff_coeff_zero p 0).mp hd n (Nat.zero_le n)

/-- Decay fixes the polynomial part. -/
theorem fractions {f : ℝ → ℝ} (hp : Clears s h f) (hz : 0 ∈ s)
    (ht : Tendsto f atTop (𝓝 0)) :
    ∃ (r : ℝ → ℝ) (c : ℝ), (h ≠ 0 → c=0) ∧
      ∀ x ∉ s, f x = (∑ i ∈ s, r i/(x-i))+c/x^2 := by
  obtain ⟨p,hp⟩ := hp
  have aux : ∃ (c : ℝ) (q : Polynomial ℝ), (h ≠ 0 → c=0) ∧
      ∀ x ∉ s, f x = q.eval x/(∏ i ∈ s, (x-i))+c/x^2 := by
    by_cases hh : h=0
    · obtain ⟨c,q,hq⟩ := repeated p hz
      refine ⟨c,q,fun hn => (hn hh).elim,fun x hx => ?_⟩
      have hn : x ≠ 0 := fun he => hx (he.symm ▸ hz)
      rw [← hq x hx,← hp x hx,ite_eq_left hh,mul_div_cancel_left₀ _ (mul_ne_zero hn (outside hx))]
    refine ⟨0,p,fun _ => rfl,fun x hx => ?_⟩
    rw [← hp x hx,ite_eq_right hh,one_mul,mul_div_cancel_left₀ _ (outside hx),zero_div,add_zero]
  obtain ⟨c,q,hc,hq⟩ := aux
  obtain ⟨b,r,hr⟩ := simple s q
  have he (x : ℝ) (hx : x ∉ s) :
      f x = b.eval x+((∑ i ∈ s, r i/(x-i))+c/x^2) := by
    rw [hq _ hx,hr _ hx,add_assoc]
  have hb : b=0 := by
    apply vanishes
    have hs := ht.sub (small s r c)
    rw [sub_zero] at hs
    refine hs.congr' ?_
    filter_upwards [avoid s _ eventually_ne_atTop] with x hx
    rw [he x hx,add_sub_cancel_right]
  exact ⟨r,c,hc,fun x hx => by rw [he _ hx,hb,eval_zero,zero_add]⟩

end Clears

end TruthMines.Results.VacuumLens
