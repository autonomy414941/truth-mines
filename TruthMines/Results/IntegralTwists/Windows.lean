module

public import TruthMines.Results.IntegralTwists.Rays
public import TruthMines.Results.IntegralTwists.Mass

/-!
# Replacing the height condition by an interval

On each ray a bounded number of inputs near zero and a bounded
number near the outer endpoint suffice to cover all discrepancies
between the true set and an interval sieve. The bound is uniform
in the extraction factor.
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree
open scoped Classical Topology

noncomputable section

namespace IntegralTwists

def endpoint (B : ℕ) (t : ℝ) : ℕ := ⌊t⌋₊ + B + 1

lemma endpoint_bounds (B : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    t+B < endpoint B t ∧ (endpoint B t : ℝ) ≤ t+B+1 := by
  unfold endpoint
  push_cast
  constructor <;> linarith [Nat.lt_floor_add_one t,Nat.floor_le ht]

private lemma endpoints_error {P Q : ℕ → Prop} [DecidablePred P] [DecidablePred Q]
    {B N : ℕ} (h : ∀ i : ℕ, B ≤ i → i+2*B+1 < N → (P i ↔ Q i)) :
    abs ((#((range N).filter P) : ℝ) - #((range N).filter Q)) ≤ 3*(B : ℝ)+1 := by
  let s := range B ∪ Ico (N-(2*B+1)) N
  have hc : #s ≤ 3*B+1 := by
    apply (card_union_le ..).trans
    rw [card_range,Nat.card_Ico]
    omega
  rw [← sum_boole,← sum_boole,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs ..).trans
  apply le_trans (b := ∑ i ∈ range N, if i ∈ s then (1:ℝ) else 0)
  · apply sum_le_sum
    intro i hi
    by_cases hs : i ∈ s
    · rw [ite_eq_left hs]
      split_ifs <;> norm_num
    rw [ite_eq_right hs]
    have hu := mem_range.mp hi
    simp only [s,mem_union,mem_range,mem_Ico] at hs
    simp [h i (by omega) (by omega)]
  · rw [sum_boole]
    have he : #((range N).filter (· ∈ s)) ≤ 3*B+1 :=
      (card_le_card fun _ h => (mem_filter.mp h).2).trans hc
    exact_mod_cast he

variable {F : ℤ[X]} {X : ℝ} {k y : ℕ}

private lemma interval_ray (hn : 0 < F.natDegree) {B : ℕ}
    (hu : ∀ x : ℤ, abs (|(x : ℝ)| - radius F * ht F (F.eval x)) ≤ B)
    (hs : ∀ b : Bool, ∀ i ≥ B, Side F k (point b i) ↔ used F k b)
    (hX : 0 ≤ X) (hy : 0 < y) (b : Bool) :
    let N := endpoint B (radius F * (X*(y : ℝ)^(exponent F k)))
    let R := ray (inputs F k X y) N b
    let E := extracted (branch F b) k N y
    (R : ℝ) ≤ actual (branch F b) k N y ∧
      abs ((R : ℝ) - if used F k b then (E : ℝ) else 0) ≤ 3*(B : ℝ)+1 := by
  let Z := X*(y : ℝ)^(exponent F k)
  let t := radius F * Z
  let N := endpoint B t
  have hr := radius_pos hn
  have ht' : 0 ≤ t := by unfold t Z; positivity
  dsimp only
  constructor
  · apply le_trans _ (extracted_le_actual ..)
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i hi
    obtain ⟨hi,h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi,by rw [branch_value]; exact ((input_criterion hn hX hy).mp h).2.1⟩
  have he (i : ℕ) (hi : B ≤ i) (hi' : i+2*B+1 < N) :
      point b i ∈ inputs F k X y ↔ used F k b ∧ Exact k y (value (branch F b) i) := by
    rw [input_criterion hn hX hy,hs b i hi,branch_value]
    have hg : ht F (F.eval (point b i)) ≤ Z := by
      have hh := (abs_sub_le_iff.mp (hu (point b i))).2
      rw [abs_point] at hh
      have hN : (N : ℝ) ≤ t+B+1 := (endpoint_bounds B ht').2
      have hi'' : (i : ℝ)+2*B+1 < N := by exact_mod_cast hi'
      apply le_of_mul_le_mul_left _ hr
      change _ ≤ t
      linarith
    exact and_congr_right (fun _ => and_iff_left hg)
  have he' := endpoints_error he
  by_cases hb : used F k b <;> simpa [hb,ray,extracted,N,t,Z] using he'

/-- The two estimates supply respectively the tail majorant and the main term. -/
theorem input_windows (hn : 2 ≤ F.natDegree) (k : ℕ) :
    ∃ B : ℕ, ∀ X : ℝ, 0 ≤ X → ∀ y : ℕ, 0 < y →
      let N := endpoint B (radius F * (X*(y : ℝ)^(exponent F k)))
      let R := (#(inputs F k X y) : ℝ)
      R ≤ actual F k N y + actual (reflected F) k N y ∧
      |R - (extracted F k N y + back F k * extracted (reflected F) k N y)| ≤ 6*(B : ℝ)+3 := by
  have hn' : 0 < F.natDegree := by omega
  obtain ⟨D,_,_,_,_,_,hd⟩ := height_estimates hn
  obtain ⟨L,hl⟩ := side_outside hn' k
  obtain ⟨B,hB⟩ := exists_nat_gt (max D (L : ℝ))
  have hu (x : ℤ) := (hd x).1.trans ((le_max_left ..).trans hB.le)
  have hL : L ≤ B := Nat.cast_le (α := ℝ) |>.mp ((le_max_right ..).trans hB.le)
  have hs (b : Bool) (i : ℕ) (hi : B ≤ i) := hl b i (hL.trans hi)
  refine ⟨B,?_⟩
  intro X hX y hy
  let Z := X*(y : ℝ)^(exponent F k)
  let N := endpoint B (radius F * Z)
  have hr := radius_pos hn'
  have hc (x : ℤ) (hx : x ∈ inputs F k X y) : |(x : ℝ)| < N := by
    have hh := (abs_sub_le_iff.mp (hu x)).1
    have hz : ht F (F.eval x) ≤ Z := ((input_criterion hn' hX hy).mp hx).2.2
    have he : radius F * Z + B < N :=
      (endpoint_bounds B (by unfold Z; positivity : 0 ≤ radius F * Z)).1
    linarith [mul_le_mul_of_nonneg_left hz hr.le]
  obtain ⟨h₁,h₂⟩ := ray_count hc
  have ha := Nat.cast_le (α := ℝ) |>.mpr h₁
  have hb := Nat.cast_le (α := ℝ) |>.mpr h₂
  push_cast at ha hb
  obtain ⟨h₃,h₄⟩ := interval_ray hn' hu hs hX hy false
  obtain ⟨h₅,h₆⟩ := interval_ray hn' hu hs hX hy true
  have hf : used F k false := Or.inl rfl
  simp only [hf, ite_true,branch,Bool.false_eq_true,ite_false] at h₃ h₄ h₅ h₆
  dsimp only
  constructor
  · exact ha.trans (add_le_add h₃ h₅)
  · dsimp only [N,Z] at ha hb
    rw [back,ite_mul,one_mul,zero_mul]
    obtain ⟨h₇,h₈⟩ := abs_sub_le_iff.mp h₄
    obtain ⟨h₉,h₁₀⟩ := abs_sub_le_iff.mp h₆
    exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

end IntegralTwists
