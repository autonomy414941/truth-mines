module

public import TruthMines.Results.CliqueFreeFractional.Law

/-!
# Sampling subsets and combining independent trials
-/

@[expose] public noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.CliqueFreeFractional

variable {V : Type*}

variable {G : SimpleGraph V} {S T U : Finset V} {x y z : V} {d r : ℕ} {p : ℝ}

/-- The indicator that all of A was sampled. -/
def allIn (A I : Finset V) : ℝ := if A ⊆ I then 1 else 0

def hit (x : V) (I : Finset V) : ℝ := if x ∈ I then 1 else 0

theorem hit_nn (x : V) (I : Finset V) : 0 ≤ hit x I := by
  unfold hit
  split <;> norm_num

theorem allIn_empty : allIn (∅ : Finset V) = fun _ => 1 := by
  ext
  simp [allIn]

theorem allIn_one (x : V) : allIn {x} = hit x := by
  ext
  simp [allIn, hit]

theorem allIn_pair (x y : V) :
    allIn {x,y} = fun I => hit x I * hit y I := by
  ext I
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> simp [allIn, hit, insert_subset_iff, hx, hy]

theorem allIn_three (x y z : V) :
    allIn {x,y,z} = fun I => hit x I * hit y I * hit z I := by
  ext I
  by_cases hx : x ∈ I <;> by_cases hy : y ∈ I <;> by_cases hz : z ∈ I <;>
    simp [allIn, hit, insert_subset_iff, hx, hy, hz]

def Inside (S I : Finset V) := I ⊆ S

def Independent (G : SimpleGraph V) (S I : Finset V) : Prop :=
  I ⊆ S ∧ G.IsIndepSet I

theorem Independent.empty (G : SimpleGraph V) (S : Finset V) : Independent G S ∅ :=
  ⟨empty_subset _, by simp⟩

theorem Independent.weaken {I J : Finset V} (h : Independent G S I) (le : J ⊆ I) :
    Independent G S J := by
  refine ⟨le.trans h.1, G.isIndepSet_iff.mpr ?_⟩
  intro i hi j hj ne
  exact G.isIndepSet_iff.mp h.2 (le hi) (le hj) ne

/-- A distribution on independent subsets with the stated inclusion lower bounds. -/
def Achieves (G : SimpleGraph V) (S : Finset V) (f : V → ℝ) : Prop :=
  ∃ L : Law (Independent G S), ∀ y ∈ S, f y ≤ L.E (hit y)

namespace Law

theorem all_nn {P : Finset V → Prop} (L : Law P) (A : Finset V) :
    0 ≤ L.E (allIn A) := by
  apply L.nn
  intro _ _
  unfold allIn
  split <;> norm_num

/-- Delete a single vertex with an appropriate probability. -/
theorem adjust (L : Law (Independent G S)) (x : V)
    (hp : 0 ≤ p) (h : p ≤ L.E (hit x)) :
    ∃ M : Law (Independent G S), M.E (hit x) = p ∧
      ∀ y, y ≠ x → M.E (hit y) = L.E (hit y) := by
  by_cases he : L.E (hit x) = 0
  · exact ⟨L, by linarith, fun _ _ => rfl⟩
  have pos := lt_of_le_of_ne (hp.trans h) (Ne.symm he)
  let R : Law (Independent G S) :=
    L.map (fun I => I.erase x) fun _ hi => hi.weaken (erase_subset _ _)
  let a := p / L.E (hit x)
  have hn : 0 ≤ a := div_nonneg hp pos.le
  have ha : a ≤ 1 := (div_le_one pos).mpr h
  refine ⟨L.mix R a hn ha, ?_, ?_⟩
  · have eq : R.E (hit x) = 0 := by
      change L.E (fun I => hit x (I.erase x)) = 0
      simp only [hit, notMem_erase, ite_false, L.const]
    simp only [mix, eq, mul_zero, add_zero, a, div_mul_cancel₀ _ he]
  intro y ne
  have eq : R.E (hit y) = L.E (hit y) := by
    change L.E (fun I => hit y (I.erase x)) = L.E (hit y)
    apply L.congr
    intro I _
    simp only [hit, mem_erase, and_iff_right ne]
  simp only [mix, eq]
  ring

end Law

/-- Any lower bound on all inclusion probabilities can be made exact. -/
theorem Achieves.trim (h : Achieves G S (fun _ => p)) (hp : 0 ≤ p) :
    ∃ L : Law (Independent G S), ∀ y ∈ S, L.E (hit y) = p := by
  suffices ∀ U ⊆ S, ∃ L : Law (Independent G S), (∀ y ∈ U, L.E (hit y) = p) ∧
      ∀ y ∈ S, p ≤ L.E (hit y) by
    obtain ⟨L,e,_⟩ := this S Subset.rfl
    exact ⟨L,e⟩
  intro U
  induction U using Finset.induction_on with
  | empty => exact fun _ => by obtain ⟨L,hL⟩ := h; exact ⟨L, by simp, hL⟩
  | @insert x U hx ih =>
    intro hU
    obtain ⟨L,exactU,le⟩ := ih ((subset_insert _ _).trans hU)
    obtain ⟨M,ex,rest⟩ := L.adjust x hp (le x (hU (mem_insert_self _ _)))
    refine ⟨M, ?_, ?_⟩
    · intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact ex
      · exact (rest y (by rintro rfl; contradiction)).trans (exactU y hy)
    intro y hy
    by_cases ne : y = x
    · exact ne ▸ ex.ge
    exact (le y hy).trans (rest y ne).ge

end TruthMines.Results.CliqueFreeFractional
