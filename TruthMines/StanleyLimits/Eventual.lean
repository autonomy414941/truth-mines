module

public import TruthMines.StanleyLimits.Stability
public import TruthMines.StanleyLimits.Growth
public import TruthMines.StanleyLimits.Integer
import Mathlib.Tactic.Linarith

/-!
# Exact eventual Stanley depths of Newton dilates

Every fixed lattice family is the preimage of every sufficiently
large one under some multiplication by a positive integer. This one
observation extends the integer lower bounds to all positive scales
and the single upper bound to all large scales.
-/

@[expose] public section

namespace TruthMines.StanleyLimits

open AnalyticSpread

private theorem target_interval {a b : ℝ} (hb : 0 < b) (hba : b < a) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r → ∃ t : ℕ, 0 < t ∧ b < r / t ∧ r / t ≤ a := by
  have ha := hb.trans hba
  have hd := sub_pos.mpr hba
  refine ⟨(b/(a-b)+1)*a, by positivity, fun r hr => ?_⟩
  have h : b/(a-b)+1 ≤ r/a := (le_div_iff₀ ha).mpr hr
  have hz : 0 ≤ r/a := (by positivity : 0 ≤ b/(a-b)+1).trans h
  have hd' := (div_lt_iff₀ hd).mp (show b/(a-b) < r/a by linarith)
  let t := ⌊r/a⌋₊+1
  have ht : 0 < t := Nat.succ_pos _
  have ht' : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hc : (t : ℝ) = (⌊r/a⌋₊ : ℝ)+1 := by simp [t]
  have hl : r/a < t := hc.symm ▸ Nat.lt_floor_add_one (r/a)
  have hu : (t : ℝ) ≤ r/a+1 := by rw [hc]; exact add_le_add_left (Nat.floor_le hz) _
  refine ⟨t,ht, (lt_div_iff₀ ht').mpr ?_, (div_le_iff₀ ht').mpr ?_⟩
  · have he := div_mul_cancel₀ r ha.ne'
    exact (mul_le_mul_of_nonneg_left hu hb.le).trans_lt (by linarith)
  rw [mul_comm]
  exact ((div_lt_iff₀ ha).mp hl).le

variable {W : Type} [Fintype W]

theorem eventual_preimage (G : Finset (W → ℕ)) {a : ℝ} (ha : 0 < a) :
    ∃ R : ℝ, 0 < R ∧ ∀ r : ℝ, R ≤ r → ∃ t : ℕ, 0 < t ∧
      ∀ x, times t x ∈ lattice G r ↔ x ∈ lattice G a := by
  obtain ⟨b,hb,hba,hs⟩ := stable_left G ha
  obtain ⟨R,hR,hr⟩ := target_interval hb hba
  refine ⟨R,hR,fun r h => ?_⟩
  obtain ⟨t,ht,hl,hu⟩ := hr r h
  refine ⟨t,ht,fun x => ?_⟩
  rw [← hs _ hl hu]
  change r⁻¹ • point (times t x) ∈ newton G ↔ (r / t)⁻¹ • point x ∈ newton G
  rw [point_times, smul_smul, inv_div, inv_mul_eq_div]

theorem lower_all {G : Finset (W → ℕ)} (hG : G.Nonempty) {d : ℕ} (hd : spread G = d+1)
    {a : ℝ} (ha : 0 < a) : Floor (lattice G a) d ∧ Floor (lattice G a)ᶜ (d+1) := by
  obtain ⟨R,hR,hr⟩ := eventual_preimage G ha
  obtain ⟨m,hm⟩ := exists_nat_gt R
  obtain ⟨t,ht,h⟩ := hr m hm.le
  obtain ⟨hi,hq⟩ := lower_integer hG (Nat.cast_pos.mp (hR.trans hm)) hd
  exact ⟨hi.restrict ht h, hq.restrict ht (fun x => not_congr (h x))⟩

/-- The maximum over decompositions of the minimum number of free
variables is exactly the number of variables minus d. -/
def Exact (D : Set (W → ℕ)) (d : ℕ) := Floor D d ∧ Ceiling D d

/-- For a nonempty proper Newton polyhedron, if d is the maximum
compact face dimension, the lattice ideal and its quotient eventually
have Stanley depths n-d and n-d-1, respectively. -/
theorem eventual_depths (G : Finset (W → ℕ)) (hG : G.Nonempty)
    (h₀ : (0 : W → ℝ) ∉ newton G) :
    ∃ (d : ℕ) (R : ℝ), spread G = d+1 ∧ 0 < R ∧ ∀ a : ℝ, R ≤ a →
      Exact (lattice G a) d ∧ Exact (lattice G a)ᶜ (d+1) := by
  obtain ⟨_,_,hd⟩ := largest_face hG
  obtain ⟨m,hm,hi,hq⟩ := upper_once G hG h₀ hd
  obtain ⟨R,hR,hr⟩ := eventual_preimage G (Nat.cast_pos.mpr hm)
  refine ⟨_,R,hd,hR,fun a ha => ?_⟩
  obtain ⟨t,ht,h⟩ := hr a ha
  obtain ⟨h₁,h₂⟩ := lower_all hG hd (hR.trans_le ha)
  exact ⟨⟨h₁,hi.lift ht h⟩, ⟨h₂,hq.lift ht (fun x => not_congr (h x))⟩⟩

end TruthMines.StanleyLimits
