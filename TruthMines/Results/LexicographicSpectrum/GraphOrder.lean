module

public import TruthMines.Results.LexicographicSpectrum.GraphRing

@[expose] public noncomputable section

open scoped Classical
open TruthMines.Core.Combinatorics.GraphSpectrum
namespace TruthMines.Results.LexicographicSpectrum

namespace FiniteGraphs

theorem compat : Separation.Compatible order where
  refl := by
    intro x
    induction x using induction with | _ G g =>
    exact Graph.Maps.refl G
  trans := by
    intro a b c
    induction a using induction with | _ G g =>
    induction b using induction with | _ H h =>
    induction c using induction with | _ K k =>
    exact fun p q => Graph.Maps.trans (G := G) (H := H) (K := K) p q
  add := by
    intro a b r c
    induction a using induction with | _ G g =>
    induction b using induction with | _ H h =>
    induction c using induction with | _ K k =>
    exact Graph.Maps.join (G := G) (A := H) r (.refl K)
  mul := by
    intro a b r c
    induction a using induction with | _ G g =>
    induction b using induction with | _ H h =>
    induction c using induction with | _ K k =>
    exact Graph.Maps.prod (G := G) (A := H) r (.refl K)

theorem bottom (x : Q) : order 0 x := by
  induction x using induction with | _ G g =>
  exact (show (Graph.clique 0).Maps G from ⟨Fin.elim0, fun p => Fin.elim0 p⟩)

theorem bounded (x : Q) : ∃ n : ℕ, order x n := by
  induction x using induction with | _ G g =>
  let : Finite G.V := g
  let : Fintype G.V := Fintype.ofFinite G.V
  exact ⟨_, Graph.map_card G⟩

theorem one_le {x : Q} (hx : x ≠ 0) : order 1 x := by
  induction x using induction with | _ G g =>
  by_cases h : Nonempty G.V
  · obtain ⟨v⟩ := h
    change (Graph.clique 1).Maps G
    exact ⟨fun _ => v, fun a b e => (e.ne (Subsingleton.elim (α := Fin 1) a b)).elim⟩
  · apply (hx _).elim
    exact cl_eq (G := G) (H := Graph.clique 0)
      ⟨fun i => (h ⟨i⟩).elim, fun i => (h ⟨i⟩).elim⟩ (bottom (cl G g))

private theorem impossible : ¬order 1 0 := by
  change ¬(Graph.clique 1).Maps (Graph.clique 0)
  rintro ⟨f, _⟩
  exact Fin.elim0 (f (0 : Fin 1))

instance : Nontrivial Q := ⟨1, 0, fun h => impossible (h ▸ compat.refl 1)⟩

theorem sum_nonzero (x y : Q) (hx : x ≠ 0) : x+y ≠ 0 := by
  have p := compat.plus (one_le hx) (bottom y)
  rw [add_zero] at p
  intro e
  rw [e] at p
  exact impossible p

instance : NoZeroDivisors Q where
  eq_zero_or_eq_zero_of_mul_eq_zero := by
    intro x y he
    by_contra! h
    have p := compat.times (one_le h.1) (one_le h.2)
    rw [one_mul, he] at p
    exact impossible p

theorem cl_power {G : Graph} (g : G.Small) (n : ℕ) :
    cl (G.power n) (g.power n) = cl G g ^ n := by
  induction n with
  | zero =>
    rw [pow_zero]
    change cl (G.power 0) _ = cl (Graph.clique 1) _
    apply cl_eq
    · refine ⟨fun _ => (0 : Fin 1), ?_⟩
      rintro x y ⟨i, _⟩
      exact Fin.elim0 i
    · exact ⟨fun _ => Fin.elim0, fun i j h => (h.ne (Subsingleton.elim (α := Fin 1) i j)).elim⟩
  | succ n ih =>
    rw [pow_succ', ← ih, cl_mul]
    apply cl_eq
    · refine ⟨fun p => (p 0, fun i => p i.succ), ?_⟩
      rintro x y ⟨i, hi⟩
      cases i using Fin.cases with
      | zero => exact Or.inl hi
      | succ i => exact Or.inr ⟨i, hi⟩
    · refine ⟨fun p => Fin.cons (α := fun _ : Fin (n+1) => G.V) p.1 p.2, ?_⟩
      rintro x y (h|⟨i, h⟩)
      · exact ⟨0, h⟩
      · exact ⟨i.succ, h⟩

/-- Turn separation of graph classes into a point of the ordinary
finite graph spectrum. Values outside that domain are irrelevant. -/
theorem point {x y : Q} (h : Separation.Avoids x y order) :
    ∃ (f : Graph → ℝ) (φ : Q → ℝ), Spectral Graph.Small f ∧
      (∀ G (g : G.Small), f G = φ (cl G g)) ∧ φ y ≤ φ x := by
  obtain ⟨φ, hp, hn, hm, ha, hl, hy⟩ :=
    Separation.separate sum_nonzero compat bottom bounded h
  let f (G : Graph) := if g : G.Small then φ (cl G g) else 0
  have v (G : Graph) (g : G.Small) : f G = φ (cl G g) := by simp [f, g]
  refine ⟨f, φ, ?_, v, hy⟩
  constructor
  · intro G g
    rw [v G g]
    exact hp _
  · intro n
    rw [v _ (Graph.small_clique n)]
    exact hn n
  · intro G H g k p
    rw [v _ g, v _ k]
    exact hm _ _ p
  · intro G H g k
    rw [v _ (g.join k), v _ g, v _ k]
    exact ha (cl G g) (cl H k)
  · intro G H g k
    rw [v _ (g.prod k), v _ g, v _ k]
    exact hl (cl G g) (cl H k)

end FiniteGraphs
end TruthMines.Results.LexicographicSpectrum
