module

public import TruthMines.Results.ZetaMultiplicity.Density
public import TruthMines.Results.ZetaMultiplicity.FixedAction
import Mathlib.Tactic.FieldSimp

/-!
# Signed combinations of zero counts

The main term in a signed zero count is additive even when the fields
have common zeros. Record the coefficient of T log(T) / π to retain
the cancellations in a pointwise inequality.
-/

@[expose] public noncomputable section

open Filter Real Topology
open scoped Classical

namespace TruthMines.ZetaMultiplicity

/-- A signed integral combination of zeta orders, allowing division
when the quotient is still integral. The weight records the same linear
combination of absolute field degrees. -/
inductive HasMass : (ℂ → ℤ) → ℝ → Prop
  | zeta (K : Type) [Field K] [NumberField K] :
      HasMass (multiplicity K) (Module.finrank ℚ K)
  | zero : HasMass (fun _ => 0) 0
  | sub {m a : ℂ → ℤ} {w v : ℝ} (hm : HasMass m w) (ha : HasMass a v) :
      HasMass (fun z => m z - a z) (w-v)
  | mul {m : ℂ → ℤ} {w : ℝ} (hm : HasMass m w) (k : ℕ) :
      HasMass (fun z => (k : ℤ) * m z) (k*w)
  | of_mul {m : ℂ → ℤ} {w : ℝ} {k : ℕ} (hk : 0 < k)
      (hm : HasMass (fun z => (k : ℤ) * m z) ((k:ℝ)*w)) : HasMass m w

structure GlobalCount (m : ℂ → ℤ) (w : ℝ) : Prop where
  support : ∀ x : ℝ, ∃ S : Finset ℂ, ∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S
  asymptotic : Tendsto (fun x => heightCount m x / scale x) atTop (𝓝 (w / π))

namespace GlobalCount

variable {m a : ℂ → ℤ} {w v : ℝ}

theorem zeta (K : Type) [Field K] [NumberField K] :
    GlobalCount (multiplicity K) (Module.finrank ℚ K) :=
  ⟨fun x => ⟨zerosUpTo K x, fun z hz hn => (mem_zerosUpTo K x z).mpr ⟨hz, hn⟩⟩,
    riemannVonMangoldt K⟩

theorem sub (hm : GlobalCount m w) (ha : GlobalCount a v) :
    GlobalCount (fun z => m z - a z) (w-v) := by
  have hs (x : ℝ) : ∃ S : Finset ℂ,
      (∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S) ∧
      (∀ z : ℂ, |z.im| ≤ x → a z ≠ 0 → z ∈ S) ∧
      (∀ z : ℂ, |z.im| ≤ x → m z - a z ≠ 0 → z ∈ S) := by
    obtain ⟨S, hS⟩ := hm.support x
    obtain ⟨T, hT⟩ := ha.support x
    refine ⟨S ∪ T, fun z hz hn => Finset.mem_union_left _ (hS z hz hn),
      fun z hz hn => Finset.mem_union_right _ (hT z hz hn), fun z hz hn => ?_⟩
    by_cases h : m z = 0
    · exact Finset.mem_union_right _ (hT z hz (fun he => hn (by rw [h, he, sub_zero])))
    · exact Finset.mem_union_left _ (hS z hz h)
  refine ⟨fun x => (hs x).imp fun _ h => h.2.2, ?_⟩
  rw [sub_div]
  refine (hm.asymptotic.sub ha.asymptotic).congr fun x => ?_
  obtain ⟨S, hS, hT, hU⟩ := hs x
  rw [height_sum _ _ hS, height_sum _ _ hT, height_sum _ _ hU, ← sub_div, ← Finset.sum_sub_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp

theorem mul (hm : GlobalCount m w) (k : ℕ) :
    GlobalCount (fun z => (k : ℤ) * m z) (k*w) := by
  have hs (x : ℝ) (S : Finset ℂ) (hS : ∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S)
      (z : ℂ) (hz : |z.im| ≤ x) (hn : (k : ℤ) * m z ≠ 0) : z ∈ S :=
    hS z hz (right_ne_zero_of_mul hn)
  refine ⟨fun x => (hm.support x).imp (hs x), ?_⟩
  rw [mul_div_assoc]
  refine (hm.asymptotic.const_mul (k : ℝ)).congr fun x => ?_
  obtain ⟨S, hS⟩ := hm.support x
  rw [height_sum _ _ hS, height_sum _ _ (hs _ _ hS), ← mul_div_assoc, Finset.mul_sum]
  simp [mul_ite]

theorem zero : GlobalCount (fun _ => 0) 0 := by
  refine ⟨fun x => ⟨∅, by simp⟩, ?_⟩
  simp [heightCount]

theorem of_mul {k : ℕ} (hk : 0 < k)
    (hm : GlobalCount (fun s => (k : ℤ) * m s) ((k : ℝ)*w)) : GlobalCount m w := by
  have hn : (k : ℝ) ≠ 0 := by positivity
  have hs (x : ℝ) : ∃ S : Finset ℂ, ∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S := by
    obtain ⟨S, hS⟩ := hm.support x
    exact ⟨S, fun z hz h => hS z hz (mul_ne_zero (by positivity) h)⟩
  refine ⟨hs, ?_⟩
  have hc := hm.asymptotic.const_mul (k : ℝ)⁻¹
  rw [← mul_div_assoc, inv_mul_cancel_left₀ hn] at hc
  refine hc.congr fun x => ?_
  obtain ⟨S, hS⟩ := hs x
  have hT : ∀ z : ℂ, |z.im| ≤ x → (k : ℤ) * m z ≠ 0 → z ∈ S :=
    fun z hz h => hS z hz (right_ne_zero_of_mul h)
  rw [height_sum _ _ hT, height_sum _ _ hS, ← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro z _
  split <;> simp [inv_mul_cancel_left₀ hn]

end GlobalCount

namespace HasMass

variable {m a : ℂ → ℤ} {w v : ℝ}

theorem add (hm : HasMass m w) (ha : HasMass a v) :
    HasMass (fun z => m z + a z) (w+v) := by
  simpa using hm.sub (zero.sub ha)

theorem count (hm : HasMass m w) : GlobalCount m w := by
  induction hm with
  | zeta K => exact GlobalCount.zeta K
  | zero => exact GlobalCount.zero
  | sub _ _ ih ia => exact ih.sub ia
  | mul _ k ih => exact ih.mul k
  | of_mul hk _ ih => exact GlobalCount.of_mul hk ih

theorem support (hm : HasMass m w) (x : ℝ) :
    ∃ S : Finset ℂ, ∀ z : ℂ, |z.im| ≤ x → m z ≠ 0 → z ∈ S := hm.count.support x

theorem asymptotic (hm : HasMass m w) :
    Tendsto (fun x => heightCount m x / scale x) atTop (𝓝 (w / π)) := hm.count.asymptotic

theorem fixedField {M G : Type} [Field M] [NumberField M] [Group G] [Finite G]
    (ρ : G →* Gal(M/ℚ)) (hρ : Function.Injective ρ) (H : Subgroup G) :
    HasMass (multiplicity (subfield ρ H)) ((Module.finrank ℚ M : ℝ) / Nat.card H) := by
  have hh : (0 : ℝ) < Nat.card H := by exact_mod_cast Nat.card_pos
  rw [← subfield_degree ρ hρ H, Nat.cast_mul, mul_div_cancel_left₀ _ hh.ne']
  exact zeta _

theorem bound (hm : HasMass m w) (K : Type) [Field K] [NumberField K]
    {n k : ℕ} (hk : 0 < k) (hle : ∀ z, m z ≤ (k : ℤ) * large n (multiplicity K) z) :
    w / ((k : ℝ) * Module.finrank ℚ K) ≤ liminf (proportion K n) atTop := by
  have hp : (0 : ℝ) < Module.finrank ℚ K := by exact_mod_cast Module.finrank_pos
  have hc := hm.asymptotic.div ((riemannVonMangoldt K).const_mul (k : ℝ)) (by positivity)
  rw [← mul_div_assoc, div_div_div_cancel_right₀ pi_ne_zero] at hc
  apply lower_density _ _ hc
  filter_upwards [eventually_gt_atTop 1,
    (total_limit K).eventually (eventually_gt_atTop 0)] with x hx hK
  rw [Pi.div_apply, ← mul_div_assoc, div_div_div_cancel_right₀ (scale_pos hx).ne', proportion]
  rw [div_le_div_iff₀ (by positivity) hK, mul_left_comm, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ hK.le
  obtain ⟨S, hS⟩ := hm.support x
  have hL : ∀ z : ℂ, |z.im| ≤ x → large n (multiplicity K) z ≠ 0 → z ∈ S ∪ zerosUpTo K x :=
    fun z hz hn => Finset.mem_union_right _ ((mem_zerosUpTo K x z).mpr
      ⟨hz, fun he => hn (by simp [large, he])⟩)
  rw [height_sum _ _ (S := S ∪ zerosUpTo K x) (fun z hz hn => Finset.mem_union_left _ (hS z hz hn)),
    height_sum _ _ hL, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro z _
  by_cases hz : |z.im| ≤ x
  · simp only [ite_eq_left hz]
    exact_mod_cast hle z
  · simp [hz]

end HasMass

end TruthMines.ZetaMultiplicity
