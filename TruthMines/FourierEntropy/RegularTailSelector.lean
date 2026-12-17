import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite probability bounds used in the regular-tail selector reduction. -/

namespace TruthMines.FeiRegularTail

private def survival : List ℚ → ℚ
  | [] => 1
  | p :: ps => (1 - p) * survival ps

private def potential (u : ℚ) : List ℚ → ℚ
  | [] => 1
  | p :: ps => ((1 - p) * (1 + u * p)) * potential u ps

private def stoppedMass (u : ℚ) : List ℚ → ℚ
  | [] => 1
  | p :: ps => p + ((1 - p) * (1 + u * p)) * stoppedMass u ps

private theorem split_bounds {p : ℚ} {ps : List ℚ}
    (h : ∀ x ∈ p :: ps, 0 ≤ x ∧ x ≤ 1) :
    (0 ≤ p ∧ p ≤ 1) ∧ (∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1) :=
  ⟨h p (List.mem_cons_self), fun x hx => h x (List.mem_cons_of_mem p hx)⟩

private theorem survival_bounds (ps : List ℚ)
    (h : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1) :
    0 ≤ survival ps ∧ survival ps ≤ 1 := by
  induction ps with
  | nil => simp [survival]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := split_bounds h
    obtain ⟨hn, hm⟩ := ih hps
    rw [survival]
    exact ⟨mul_nonneg (sub_nonneg.mpr hp.2) hn,
      by
        calc
          (1 - p) * survival ps ≤ (1 - p) * 1 :=
            mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hp.2)
          _ ≤ 1 := by linarith [hp.1]⟩

/-- A uniform bound including the terminal fallback. -/
theorem stoppedMass_le (u : ℚ) (hu0 : 0 ≤ u) (hu1 : u < 1) (ps : List ℚ)
    (h : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1) :
    stoppedMass u ps ≤ 1 / (1 - u) := by
  have hd : 0 < 1 - u := sub_pos.mpr hu1
  induction ps with
  | nil =>
    rw [stoppedMass, le_div_iff₀ hd]
    linarith
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := split_bounds h
    have hf : 0 ≤ (1 - p) * (1 + u * p) :=
      mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [mul_nonneg hu0 hp.1])
    calc
      stoppedMass u (p :: ps)
          ≤ p + ((1 - p) * (1 + u * p)) * (1 / (1 - u)) := by
        rw [stoppedMass]
        exact add_le_add (le_refl p) (mul_le_mul_of_nonneg_left (ih hps) hf)
      _ ≤ 1 / (1 - u) := by
        apply (le_div_iff₀ hd).2
        calc
          _ = p * (1 - u) + (1 - p) * (1 + u * p) := by
            field_simp
          _ ≤ 1 := by nlinarith [mul_nonneg hu0 (sq_nonneg p)]

/-- The group estimate prior to subtracting the failure indicator from one. -/
theorem potential_le (u : ℚ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ps : List ℚ)
    (h : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1) :
    potential u ps ≤ u + (1 - u) * survival ps := by
  induction ps with
  | nil =>
    simp only [potential, survival]
    linarith
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := split_bounds h
    obtain ⟨hn, hm⟩ := survival_bounds ps hps
    have hf : 0 ≤ (1 - p) * (1 + u * p) :=
      mul_nonneg (sub_nonneg.mpr hp.2) (by linarith [mul_nonneg hu0 hp.1])
    have hg : 0 ≤ u + (1 - u) * survival ps :=
      add_nonneg hu0 (mul_nonneg (sub_nonneg.mpr hu1) hn)
    have hfg : (1 - p) * (1 + u * p) ≤ u + (1 - u) * (1 - p) := by
      nlinarith [mul_nonneg hu0 (sq_nonneg p)]
    calc
      potential u (p :: ps)
          ≤ ((1 - p) * (1 + u * p)) * (u + (1 - u) * survival ps) := by
        rw [potential]
        exact mul_le_mul_of_nonneg_left (ih hps) hf
      _ ≤ (u + (1 - u) * (1 - p)) * (u + (1 - u) * survival ps) :=
        mul_le_mul_of_nonneg_right hfg hg
      _ = u + (1 - u) * survival (p :: ps) -
          u * (1 - u) * p * (1 - survival ps) := by rw [survival]; ring
      _ ≤ u + (1 - u) * survival (p :: ps) := by
        exact sub_le_self _ (mul_nonneg
          (mul_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hu1)) hp.1) (sub_nonneg.mpr hm))

private theorem potential_nonneg (u : ℚ) (hu : 0 ≤ u) (ps : List ℚ)
    (h : ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1) : 0 ≤ potential u ps := by
  induction ps with
  | nil => simp [potential]
  | cons p ps ih =>
    obtain ⟨hp, hps⟩ := split_bounds h
    rw [potential]
    exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hp.2)
      (by linarith [mul_nonneg hu hp.1])) (ih hps)

private def groupedMass (u : ℚ) : List (List ℚ) → ℚ
  | [] => 1
  | ps :: gs => (1 + u) * (1 - survival ps) + potential u ps * groupedMass u gs

/-- The finite product bound for groups followed by a terminal fallback. -/
theorem groupedMass_le (u : ℚ) (hu0 : 0 ≤ u) (hu1 : u < 1) (gs : List (List ℚ))
    (h : ∀ ps ∈ gs, ∀ x ∈ ps, 0 ≤ x ∧ x ≤ 1) :
    groupedMass u gs ≤ (1 + u) / (1 - u) := by
  have hd : 0 < 1 - u := sub_pos.mpr hu1
  have hk : 0 ≤ (1 + u) / (1 - u) :=
    div_nonneg (by linarith) (le_of_lt hd)
  induction gs with
  | nil =>
    rw [groupedMass, le_div_iff₀ hd]
    linarith
  | cons ps gs ih =>
    have hps := h ps List.mem_cons_self
    have hgs : ∀ qs ∈ gs, ∀ x ∈ qs, 0 ≤ x ∧ x ≤ 1 :=
      fun qs hq => h qs (List.mem_cons_of_mem ps hq)
    have hp := potential_le u hu0 (le_of_lt hu1) ps hps
    have hf := potential_nonneg u hu0 ps hps
    calc
      groupedMass u (ps :: gs) ≤
          (1 + u) * (1 - survival ps) + potential u ps * ((1 + u) / (1 - u)) := by
        rw [groupedMass]
        exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (ih hgs) hf)
      _ ≤ (1 + u) * (1 - survival ps) +
          (u + (1 - u) * survival ps) * ((1 + u) / (1 - u)) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_right hp hk)
      _ = (1 + u) / (1 - u) := by
        field_simp; ring

#print axioms groupedMass_le

#print axioms stoppedMass_le
#print axioms potential_le

end TruthMines.FeiRegularTail
