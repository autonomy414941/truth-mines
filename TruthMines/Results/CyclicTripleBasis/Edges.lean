module

public import TruthMines.Results.CyclicTripleBasis.Clean

/-! # A candidate edge and its incident marks -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis.Block

variable {T : Type} (B : Block T)

abbrev Vertex := T × B.U

def raw (v : B.Vertex) := B.A v.1 v.2
def point (t : T → ZMod B.q) (v : B.Vertex) := t v.1 + B.raw v

noncomputable def edge (p : Triple T) (x : B.Inputs) (a : Fin 3) : B.Vertex :=
  (labels p a, x a)

lemma edge_inj (p : Triple T) (x : B.Inputs) : Function.Injective (B.edge p x) :=
  fun _ _ h => (labels p).injective (congrArg Prod.fst h)

lemma edge_sum (t : T → ZMod B.q) (p : Triple T) (x : B.Inputs) :
    ∑ i, B.point t (B.edge p x i) = B.mark t p x := by
  simp only [point, edge, raw, mark, values, shift_sum, Finset.sum_add_distrib]

private lemma sum3 {G : Type} [AddCommGroup G] (f : Fin 3 → G) (i j k : Fin 3)
    (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) : f i + (f j + f k) = ∑ r, f r := by
  have he : ({i, j, k} : Finset (Fin 3)) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    simp [h.1, h.2.1, h.2.2]
  rw [← he]
  simp [h.1, h.2.1, h.2.2]

lemma through_edge (t : T → ZMod B.q) (p : Triple T) (x : B.Inputs) (i : Fin 3) :
    ∃ a : Witness T, a.1 = p ∧ B.Through a (B.values p x i) t (B.mark t p x) := by
  have H (j k : Fin 3) (h : j ≠ k)
      (hs : B.values p x i + (B.values p x j + B.values p x k) = ∑ r, B.values p x r) :
      ∃ a : Witness T, a.1 = p ∧ B.Through a (B.values p x i) t (B.mark t p x) := by
    refine ⟨(p, ⟨(labels p j, labels p k), (labels p).injective.ne h⟩),
      rfl, (x j, x k), ?_⟩
    change shift p t + B.values p x i + (B.values p x j + B.values p x k) =
      shift p t + ∑ r, B.values p x r
    rw [add_assoc, hs]
  fin_cases i
  · exact H 1 2 (by decide) (sum3 _ _ _ _ (by decide))
  · exact H 0 2 (by decide) (sum3 _ _ _ _ (by decide))
  · exact H 0 1 (by decide) (sum3 _ _ _ _ (by decide))

lemma two_through_edge (t : T → ZMod B.q) (p : Triple T) (x : B.Inputs)
    (i j : Fin 3) (hij : i ≠ j) :
    ∃ l, B.WithTwo p l (B.values p x i + B.values p x j) t (B.mark t p x) := by
  have H (k : Fin 3)
      (hs : B.values p x i + B.values p x j + B.values p x k = ∑ r, B.values p x r) :
      ∃ l, B.WithTwo p l (B.values p x i + B.values p x j) t (B.mark t p x) := by
    refine ⟨labels p k, x k, ?_⟩
    change shift p t + (B.values p x i + B.values p x j) + B.values p x k =
      shift p t + ∑ r, B.values p x r
    rw [add_assoc, hs]
  have H' (k : Fin 3) (h : i ≠ j ∧ i ≠ k ∧ j ≠ k) := H k
    (by rw [add_assoc]; exact sum3 _ _ _ _ h)
  fin_cases i <;> fin_cases j <;> try contradiction
  · exact H' 2 (by decide)
  · exact H' 1 (by decide)
  · exact H' 2 (by decide)
  · exact H' 0 (by decide)
  · exact H' 1 (by decide)
  · exact H' 0 (by decide)

variable {B} {p q : Triple T} {x y : B.Inputs} {i j : Fin 3}

lemma raw_eq (h : B.edge p x i = B.edge q y j) :
    B.values p x i = B.values q y j := congrArg B.raw h

lemma through_equal (t : T → ZMod B.q) (h : B.edge p x i = B.edge q y j) :
    ∃ a : Witness T, a.1 = q ∧ B.Through a (B.values p x i) t (B.mark t q y) := by
  rw [raw_eq h]
  exact B.through_edge t q y j

lemma mark_eq_of_vertices (t : T → ZMod B.q) (h : ∀ i, ∃ j, B.edge p x i = B.edge q y j) :
    B.mark t p x = B.mark t q y := by
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i j he
    exact B.edge_inj p x ((hf i).trans ((congrArg (B.edge q y) he).trans (hf j).symm))
  let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  rw [← edge_sum, ← edge_sum, ← Equiv.sum_comp e (fun j => B.point t (B.edge q y j))]
  exact Finset.sum_congr rfl fun i _ => congrArg (B.point t) (hf i)

end TruthMines.Results.CyclicTripleBasis.Block
