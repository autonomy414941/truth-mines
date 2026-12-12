module

public import TruthMines.RamseyMultiplicity.Sampling
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Order.MonotoneConvergence

/-!
# The two-colour Ramsey multiplicity constant

Deleting one vertex and averaging proves monotonicity of the minimum
density. This identifies the supremum used below with the usual limit.
-/

@[expose] public section

namespace TruthMines.RamseyMultiplicity

open Finset Filter Topology
variable {N : ℕ}

abbrev Colouring (N : ℕ) :=
  {E : Fin N → Fin N → Bool // ∀ i j, E i j = E j i}

instance (N : ℕ) : Nonempty (Colouring N) := ⟨⟨fun _ _ => true, fun _ _ => rfl⟩⟩

noncomputable def minimum (t N : ℕ) : ℕ := ⨅ E : Colouring N, monoCount E.val t

theorem minimum_le (t : ℕ) (E : Colouring N) : minimum t N ≤ monoCount E.val t :=
  ciInf_le (OrderBot.bddBelow _) E

theorem minimum_attained (t N : ℕ) :
    ∃ E : Colouring N, monoCount E.val t = minimum t N :=
  Nat.sInf_mem (Set.range_nonempty (fun E : Colouring N => monoCount E.val t))

theorem minimum_le_choose (t N : ℕ) : minimum t N ≤ N.choose t := by
  classical
  obtain ⟨E,h⟩ := minimum_attained t N
  rw [← h, monoCount]
  exact (card_filter_le _ _).trans (by simp)

def delete (E : Colouring (N+1)) (v : Fin (N+1)) : Colouring N :=
  ⟨fun i j => E.val (v.succAbove i) (v.succAbove j), fun _ _ => E.property _ _⟩

open scoped Classical in
theorem deletion_bound (E : Colouring (N+1)) (v : Fin (N+1)) (t : ℕ) :
    minimum t N ≤ ((univ.powersetCard t).filter
      (fun s => Monochromatic E.val s ∧ v ∉ s)).card := by
  classical
  let e : Fin N ↪ Fin (N+1) := ⟨v.succAbove, Fin.succAbove_right_injective⟩
  apply (minimum_le t (delete E v)).trans
  unfold monoCount
  apply card_le_card_of_injOn (Finset.map e) _ (map_injective e).injOn
  intro s hs
  obtain ⟨hs, b, hb⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,
    by rw [card_map, (mem_powersetCard.mp hs).2]⟩, ⟨b, ?_⟩, ?_⟩
  · intro i hi j hj hij
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hi
    obtain ⟨d,hd,rfl⟩ := mem_map.mp hj
    exact hb a ha d hd (fun h => hij (congrArg e h))
  · intro hv
    obtain ⟨a,_,h⟩ := mem_map.mp hv
    exact v.succAbove_ne a h

theorem minimum_step (t N : ℕ) :
    (N+1) * minimum t N ≤ minimum t (N+1) * (N+1-t) := by
  classical
  obtain ⟨E,hE⟩ := minimum_attained t (N+1)
  let S := (univ.powersetCard t).filter (Monochromatic E.val)
  calc
    _ = ∑ _v : Fin (N+1), minimum t N := by simp
    _ ≤ ∑ v : Fin (N+1), ∑ s ∈ S, if v ∉ s then 1 else 0 := by
      apply sum_le_sum
      intro v _
      rw [sum_boole]
      unfold S
      rw [filter_filter]
      exact deletion_bound E v t
    _ = ∑ _s ∈ S, (N+1-t) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro s hs
      have h := (mem_powersetCard.mp (mem_filter.mp hs).1).2
      rw [sum_boole, show (univ.filter fun v => v ∉ s) = sᶜ by ext; simp, card_compl, h]
      simp
    _ = _ := by
      have he : S.card = minimum t (N+1) := hE
      rw [sum_const, smul_eq_mul, he]

noncomputable def minDensity (t N : ℕ) : ℝ := (minimum t N : ℝ) / N.choose t

noncomputable def multiplicity (t : ℕ) : ℝ := ⨆ N, minDensity t N

theorem minDensity_mono (t : ℕ) : Monotone (minDensity t) := by
  apply monotone_nat_of_le_succ
  intro N
  unfold minDensity
  by_cases ht : t ≤ N
  · have hc : minimum t N * (N+1).choose t ≤ minimum t (N+1) * N.choose t := by
      apply Nat.le_of_mul_le_mul_right _ (show 0 < N+1-t by omega)
      rw [mul_assoc, ← Nat.choose_mul_succ_eq]
      have h := Nat.mul_le_mul_right (N.choose t) (minimum_step t N)
      convert h using 1 <;> ring
    exact (div_le_div_iff₀ (by exact_mod_cast Nat.choose_pos ht)
      (by exact_mod_cast Nat.choose_pos (ht.trans (Nat.le_succ N)))).mpr (by exact_mod_cast hc)
  · rw [Nat.choose_eq_zero_of_lt (by omega : N < t), Nat.cast_zero, div_zero]
    positivity

theorem minDensity_le_one (t N : ℕ) : minDensity t N ≤ 1 := by
  unfold minDensity
  by_cases ht : t ≤ N
  · exact (div_le_one (by exact_mod_cast Nat.choose_pos ht)).mpr
      (by exact_mod_cast minimum_le_choose t N)
  · simp [Nat.choose_eq_zero_of_lt (by omega : N < t)]

theorem tendsto_minDensity (t : ℕ) :
    Tendsto (minDensity t) atTop (𝓝 (multiplicity t)) := by
  apply tendsto_atTop_ciSup (minDensity_mono t)
  exact ⟨1, Set.forall_mem_range.mpr (minDensity_le_one t)⟩

end TruthMines.RamseyMultiplicity
