module

public import TruthMines.Results.LogBipartisation.Defects

/-!
# Decreasing the number of defects inside a neighborhood
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.LogBipartisation

variable {V : Type*} [Fintype V] {A : Arcs V} {b : V → Bool} {r t : ℕ} {v : V}

/-- Endpoints of the monochromatic edges. -/
def seeds (A : Arcs V) (b : V → Bool) := endpoints (wrong A b)

def zone (A : Arcs V) (b : V → Bool) (r : ℕ) : Finset V :=
  univ.filter (Near (relation A) (· ∈ seeds A b) r)

@[simp] lemma mem_zone : v ∈ zone A b r ↔ Near (relation A) (· ∈ seeds A b) r v :=
  mem_filter.trans (and_iff_right (mem_univ _))

lemma zone_seeds (A : Arcs V) (b : V → Bool) (r : ℕ) : seeds A b ⊆ zone A b r :=
  fun _ h => mem_zone.mpr (.start h)

private lemma same_errors (A : Arcs V) (b : V → Bool) (r : ℕ) :
    wrong (inside A (zone A b r)) b = wrong A b := by
  ext e
  constructor
  · intro h
    obtain ⟨h, he⟩ := mem_wrong.mp h
    exact mem_wrong.mpr ⟨(mem_inside.mp h).1, he⟩
  · intro h
    obtain ⟨hx, hy⟩ := in_endpoints h
    obtain ⟨h, he⟩ := mem_wrong.mp h
    exact mem_wrong.mpr ⟨mem_inside.mpr
      ⟨h, zone_seeds A b r hx, zone_seeds A b r hy⟩, he⟩

private lemma truncate_path {n : ℕ} (h : Near (relation A) (· ∈ seeds A b) n v)
    (hn : n ≤ r) :
    Near (relation (right (inside A (zone A b r)) b)) (· ∈ seeds A b) n v := by
  induction n generalizing v with
  | zero => exact h
  | succ n ih =>
    have hv := mem_zone.mpr (h.mono hn)
    rcases h with h | ⟨u, hu, e⟩
    · exact (ih h (by omega)).mono (by omega)
    by_cases h' : b u = b v
    · exact .start (in_endpoints (mem_wrong.mpr ⟨e, h'⟩)).2
    exact (ih hu (by omega)).step (mem_right.mpr
      ⟨mem_inside.mpr ⟨e, mem_zone.mpr (hu.mono (by omega)), hv⟩, h'⟩)

private lemma size_estimate (ht : 0 < t) :
    2*t + 2^(2*t) * (2 * (2 * 4^(6*t+(t+1)) * t)) ≤ 2^(32*t) := by
  have hp : t ≤ 2^t := Nat.lt_two_pow_self.le
  have h₁ : 2*t ≤ 2^(31*t) := by
    refine le_trans (Nat.mul_le_mul_left 2 hp) ?_
    rw [mul_comm, ← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₂ : 2^(2*t) * (2 * (2 * 4^(6*t+(t+1)) * t)) ≤ 2^(31*t) := by
    refine (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ hp))).trans ?_
    rw [show (4 : ℕ) = 2^2 from rfl, ← pow_mul, mul_comm 2 (2 ^ _), ← pow_succ,
      ← pow_add, mul_comm 2 (2 ^ _), ← pow_succ, ← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine (Nat.add_le_add h₁ h₂).trans ?_
  rw [← mul_two, ← pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem reduce_errors (ha : SymmetricArcs A) (h : Budget A)
    (ht : 0 < t) (he : (wrong A b).card = t) :
    ∃ c : V → Bool, 64 * (wrong (inside A (zone A b (6*t))) c).card ≤ t := by
  let W := zone A b (6*t)
  let H := inside A W
  have hsize : (wrong H b).card ≤ t := by
    unfold H W
    rw [same_errors, he]
  have hr : ∀ v ∈ endpoints (right H b),
      Near (relation (right H b)) (· ∈ endpoints (wrong H b)) (6*t) v := by
    intro v hv
    have hm : v ∈ W := by
      apply endpoints_inside (B := A)
      rcases mem_union.mp hv with h | h <;> obtain ⟨e, he, rfl⟩ := mem_image.mp h
      · exact (in_endpoints (mem_right.mp he).1).1
      · exact (in_endpoints (mem_right.mp he).1).2
    unfold H W
    rw [same_errors]
    exact truncate_path (mem_zone.mp hm) le_rfl
  obtain ⟨X, hX, extend⟩ := extend_assignment (ha.inside W) b hsize hr
  obtain ⟨d, hd⟩ := h.inside W X
  have hx := hd.trans (Nat.log_mono_right (hX.trans (size_estimate ht)))
  rw [Nat.log_pow (by decide)] at hx
  obtain ⟨c, hc⟩ := extend d (by omega)
  exact ⟨c, show 64 * (wrong (inside A W) c).card ≤ t by omega⟩

end TruthMines.Results.LogBipartisation
