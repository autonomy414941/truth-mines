module

public import TruthMines.Results.TuranSlice.Defect
public import TruthMines.Results.TuranSlice.Transversal

@[expose] public section

noncomputable section

namespace TruthMines.Results.TuranSlice

open SimpleGraph Finset
open scoped Classical

variable {V I : Type} {G : SimpleGraph V} {f : V → I}

def targets (G : SimpleGraph V) (S : Finset V) (f : V → I) (x : V) (i : I) :=
  S.filter (fun v => f v = i ∧ G.Adj x v)

variable [Fintype V] [DecidableEq V]

lemma move_split (G : SimpleGraph V) (f : V → I) (x : V) :
    inside G univ f = inside G (univ.erase x) f + 2 * width G univ f x := by
  let S := univ.erase x
  have dis : Disjoint ({x} : Finset V) S := by simp [S]
  have eq : ({x} : Finset V) ∪ S = univ := by simp [S]
  have flt : S.filter (fun v => f x = f v ∧ G.Adj x v) =
      univ.filter (fun v => f x = f v ∧ G.Adj x v) := by
    ext v
    simp only [S, mem_filter, mem_erase, mem_univ, and_true, true_and]
    exact and_iff_right_of_imp (fun h => Ne.symm h.2.ne)
  have one : inside G {x} f = 0 := by simp [inside_sum, width]
  have row : mass (fun v w => f v = f w ∧ G.Adj v w) {x} S =
      width G univ f x := by
    rw [count_rows, sum_singleton, flt]
    rfl
  have e := inside_split G f dis
  rw [eq, one, row] at e
  change inside G univ f = inside G S f + _
  omega

lemma move_bound (best : ∀ g : V → I, inside G univ f ≤ inside G univ g)
    (x : V) (i : I) : width G univ f x ≤ (targets G univ f x i).card := by
  let g := Function.update f x i
  have away : ∀ v ∈ univ.erase x, g v = f v :=
    fun _ hv => Function.update_of_ne (mem_erase.mp hv).1 _ _
  have same : inside G (univ.erase x) g = inside G (univ.erase x) f := by
    apply mass_congr
    intro u hu v hv
    rw [away u hu, away v hv]
  have row : width G univ g x = (targets G univ f x i).card := by
    unfold width targets
    apply congrArg Finset.card
    ext y
    by_cases h : y = x
    · subst y
      simp
    · simp [g, Function.update_of_ne h, eq_comm]
  have cmp := best g
  rw [move_split G f x, move_split G g x, same, row] at cmp
  omega

omit [Fintype V] [DecidableEq V] in
lemma in_targets {S : Finset V} {x y : V} {i : I} :
    y ∈ targets G S f x i ↔ y ∈ S ∧ f y = i ∧ G.Adj x y := by simp [targets]

lemma internals {r z : ℕ} {f : V → Fin r} (free : G.CliqueFree (r + 1))
    (best : ∀ g : V → Fin r, inside G univ f ≤ inside G univ g)
    (cost : across G univ f < z * z) (v : V) : width G univ f v < z := by
  by_contra! bad
  have big : ∀ i ∈ univ, z ≤ (targets G univ f v i).card :=
    fun i _ => bad.trans (move_bound best v i)
  obtain ⟨S, _, sz, clique, good⟩ := transversal univ (targets G univ f v)
    (fun _ _ _ hx => ⟨mem_univ _, (in_targets.mp hx).2.1⟩) big cost
  have adj : ∀ u ∈ S, G.Adj v u :=
    fun _ hu => (in_targets.mp (good _ hu).2).2.2
  have nv : v ∉ S := fun e => (adj _ e).ne rfl
  apply free (insert v S)
  constructor
  · rw [coe_insert]
    exact clique.insert (fun u hu _ => adj _ hu)
  · rw [card_insert_of_notMem nv, sz, card_univ, Fintype.card_fin]

lemma stable : Claim.stability := by
  intro V inst G r a t z _hr layer free gap
  obtain ⟨g, cg⟩ := partition layer free
  obtain ⟨f, _, best⟩ := univ.exists_min_image (inside G univ)
    (show (univ : Finset (V → Fin r)).Nonempty from ⟨g, mem_univ _⟩)
  have small := (best g (mem_univ _)).trans cg
  have cost := exact_budget (S := univ) (f := f) (fun v _ => mem_univ _) G a
  rw [card_univ, card_univ, Fintype.card_fin] at cost
  unfold Layer at layer
  have loose : across G univ f ≤ 4 * t := by omega
  refine ⟨f, small, loose, ?_, internals free (fun g => best g (mem_univ _))
    (loose.trans_lt gap)⟩
  intro i
  have le := single_le_sum (f := fun j => pen a (cell univ f j).card)
    (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact close_size (z := z) (by omega)

end TruthMines.Results.TuranSlice
