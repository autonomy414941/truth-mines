module

public import TruthMines.Pestov.Matching

/-! # The orbit of a leaf is unbounded -/

@[expose] public noncomputable section

open scoped Classical
open Finset Set Filter Topology
namespace TruthMines.Pestov

open scoped Pointwise

/-- Precompactness expressed by finite coverings by left translates
of identity neighborhoods. -/
def Precompact (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ U ∈ 𝓝 (1 : G), ∃ F : Finset G, (F : Set G) * U = Set.univ

private theorem ancestor_fixed (g : Tree) (n k : ℕ) (h : coord g (n,0) ≤ k) :
    coord g (n+k,0) = 0 := by
  induction k generalizing n with
  | zero => exact Nat.eq_zero_of_le_zero h
  | succ k ih =>
    rw [show n + k.succ = n + 1 + k by omega]
    apply ih
    rw [show coord g (n+1,0) = coord g (n,0)/2 from (parent g n 0).symm]
    omega

theorem leaf_unbounded (k : ℕ) : ∃ g : Tree, k < coord g (0,0) := by
  let x : Orders := fun _ => false
  let y : Orders := fun _ => true
  let g := matching x y (k + 1)
  refine ⟨g, lt_of_not_ge ?_⟩
  intro h
  have hh : coord g (k,0) = 0 := by simpa using ancestor_fixed g 0 k h
  have he : label x k (coord g (k,0)) = true := matching_spec x y (k+1) k 0 (by omega)
  rw [hh] at he
  contradiction

theorem not_precompact : ¬ Precompact Tree := by
  intro h
  let U := {g : Tree | coord g (0,0) = 0}
  have hu : U ∈ 𝓝 (1 : Tree) := locally_eq (continuous_coord (0,0)) 1
  obtain ⟨F, hF⟩ := h U hu
  obtain ⟨g, hg⟩ := leaf_unbounded (F.sup fun a => coord a (0,0))
  obtain ⟨a, ha, b, hb, rfl⟩ := Set.mem_mul.mp (show g ∈ (F : Set Tree) * U by simp [hF])
  change coord b (0,0) = 0 at hb
  rw [coord_mul, hb] at hg
  exact (not_lt_of_ge (Finset.le_sup (f := fun a => coord a (0,0)) ha)) hg


theorem not_discrete : ¬ DiscreteTopology Tree := by
  intro hd
  obtain ⟨F, hF⟩ := stabilizer_basis
    ((isOpen_discrete {(1 : Tree)}).mem_nhds (Set.mem_singleton _))
  let k := F.sup Prod.snd + 1
  let x : Orders := fun _ => false
  let y : Orders := fun v => decide (v.2 = k)
  let g := matching x y 1
  have up (n i : ℕ) : coord g (n+1,i) = i := by
    change matchLayer x y 1 (n+1) i = i
    rw [matchLayer, dite_eq_right (by omega)]
    rfl
  have he : g = 1 := by
    apply hF
    rintro ⟨n,i⟩ hi
    cases n with
    | succ n => exact up n i
    | zero =>
      have hil : i < k := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hi)
      change coord g (0,i) = i
      apply label_unique (x := x) (n := 0)
      · rw [parent, up 0]
      rw [← label_pull]
      have hh : pull x g (0,i/2) = x (0,i/2) := by
        rw [show pull x g (0,i/2) = y (0,i/2) from matching_spec x y 1 0 _ (by decide)]
        simp [y, x, show i/2 ≠ k by omega]
      unfold label
      rw [hh]
  have hxy : pull x g (0,k) = y (0,k) := matching_spec x y 1 0 _ (by decide)
  simp [he, pull_one, x, y] at hxy

end TruthMines.Pestov
