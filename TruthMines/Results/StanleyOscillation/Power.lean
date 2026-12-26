module

public import TruthMines.Results.StanleyOscillation.Model

/-!
# Exact ordinary powers

When the first two-variable block has total degree above the power
index, remove a pure pair from that block. When it has less, remove
a pair from the second block. At equality remove a mixed pair.
-/

@[expose] public section

namespace TruthMines.Results.StanleyOscillation

open V Core.Combinatorics

variable {x : Exp} {k : ℕ}

private theorem take_counts {i j s t : ℕ} (hi : i ≤ x u) (hj : j ≤ x v)
    (hs : s ≤ A x) (ht : t ≤ B x) :
    ∃ y z : Exp, y+z = x ∧ y u = i ∧ y v = j ∧ A y = s ∧ B y = t ∧
      z u + i = x u ∧ z v + j = x v ∧ A z + s = A x ∧ B z + t = B x ∧ C z = C x := by
  let y := vec i j (min s (x a₁)) (s - x a₁) (min t (x b₁)) (t - x b₁) 0 0 0
  unfold A at hs
  unfold B at ht
  have he : y+(x-y) = x := by
    funext w
    cases w <;> simp only [Pi.add_apply, Pi.sub_apply, y, vec] <;> omega
  refine ⟨y,x-y,he,rfl,rfl,?_⟩
  simp only [y, A, B, C, vec, Pi.sub_apply]
  omega

private theorem split_above (h : Row (k+1) x) (hk : 0 < k) (ha : k+1 < A x) :
    ∃ y ∈ ideal, ∃ z, Row k z ∧ y+z = x := by
  obtain ⟨⟨h₁,h₂,_,_⟩,hp⟩ := h
  have hex : ∃ i j : ℕ, i ≤ x u ∧ j ≤ x v ∧ i+j = 4 ∧ i%2 = 0 := by
    by_cases hu : 4 ≤ x u
    · exact ⟨4,0,by omega⟩
    exact ⟨0,4,by omega⟩
  obtain ⟨i,j,hi,hj,he,hr⟩ := hex
  obtain ⟨y,z,hz,hyu,hyv,hya,hyb,hu,hv,ha',hb',hc⟩ :=
    take_counts hi hj (show 2 ≤ A x by omega) (Nat.zero_le _)
  refine ⟨y, ?_, z, ?_, hz⟩
  · change Row 1 y
    unfold Row Quota
    omega
  refine ⟨by unfold Quota; omega, fun e g => ?_⟩
  have := hp (by omega) (by omega)
  omega

private theorem split_below (h : Row (k+1) x) (hk : 0 < k) (ha : A x < k+1) :
    ∃ y ∈ ideal, ∃ z, Row k z ∧ y+z = x := by
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,hp⟩ := h
  have hex : ∃ i j : ℕ, i ≤ x u ∧ j ≤ x v ∧ i+j = 4 ∧ i%2 = 1 ∧
      k+i ≤ x u + A x ∧ k+j ≤ x v + A x := by
    by_cases hu : x v ≤ x u
    · exact ⟨3,1,by omega⟩
    exact ⟨1,3,by omega⟩
  obtain ⟨i,j,hi,hj,he,hr,hl,hr'⟩ := hex
  obtain ⟨y,z,hz,hyu,hyv,hya,hyb,hu,hv,ha',hb',hc⟩ :=
    take_counts hi hj (Nat.zero_le _) (show 2 ≤ B x by omega)
  refine ⟨y, ?_, z, ?_, hz⟩
  · change Row 1 y
    unfold Row Quota
    omega
  refine ⟨by unfold Quota; omega, fun e g => ?_⟩
  have := hp (by omega) (by omega)
  omega

private theorem split_equal (h : Row (k+1) x) (hk : 0 < k) (ha : A x = k+1) :
    ∃ y ∈ ideal, ∃ z, Row k z ∧ y+z = x := by
  obtain ⟨⟨h₁,h₂,_,_⟩,_⟩ := h
  let i := min 4 (x u)
  have he : i + (4-i) = 4 := Nat.add_sub_of_le (min_le_left _ _)
  obtain ⟨y,z,hz,hyu,hyv,hya,hyb,hu,hv,ha',hb',hc⟩ :=
    take_counts (min_le_right 4 (x u)) (show 4-i ≤ x v by unfold i; omega)
      (show 1 ≤ A x by omega) (show 1 ≤ B x by omega)
  refine ⟨y, ?_, z, ?_, hz⟩
  · change Row 1 y
    unfold Row Quota
    omega
  unfold Row Quota
  omega

theorem power_iff (k : ℕ) (x : Exp) : x ∈ ordinary ideal k ↔ Row k x := by
  induction k generalizing x with
  | zero => exact iff_of_true (Set.mem_univ _) (row_zero _)
  | succ k ih =>
    constructor
    · rintro ⟨y,hy,z,hz,rfl⟩
      rw [Nat.add_comm k 1]
      exact row_add hy ((ih z).mp hz)
    intro h
    by_cases hk : k = 0
    · subst k
      exact ⟨x,h,0,Set.mem_univ _, by ext; simp⟩
    have hs : ∃ y ∈ ideal, ∃ z, Row k z ∧ y+z = x := by
      rcases lt_trichotomy (A x) (k+1) with ha | ha | ha
      · exact split_below h (Nat.pos_of_ne_zero hk) ha
      · exact split_equal h (Nat.pos_of_ne_zero hk) ha
      exact split_above h (Nat.pos_of_ne_zero hk) ha
    obtain ⟨y,hy,z,hz,he⟩ := hs
    exact ⟨y,hy,z,(ih z).mpr hz,he⟩

end TruthMines.Results.StanleyOscillation
