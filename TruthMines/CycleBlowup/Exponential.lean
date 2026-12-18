module

public import TruthMines.CycleBlowup.Sweep
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Hedetniemi's implication for clique blowups with a connected ordering. -/

@[expose] public noncomputable section

open scoped Classical
namespace TruthMines.CycleBlowup


variable {V : Type}

/-- Replace each vertex by a clique of order m, joining cliques across edges. -/
def blowup (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × Fin m) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm.symm _ _ h := h.imp (fun a => a.symm) (fun a => ⟨a.1.symm,a.2.symm⟩)
  loopless.irrefl _ h := h.elim (fun a => a.ne rfl) (fun a => a.2 rfl)

/-- The exponential graph with target the n-clique. The hypothesis
is exactly what excludes loops. -/
def exponential (J : SimpleGraph V) (n : ℕ) (h : ¬J.Colorable n) :
    SimpleGraph (V → Fin n) where
  Adj f g := ∀ u v, J.Adj u v → f u ≠ g v
  symm.symm _ _ a := fun u v b => (a v u b.symm).symm
  loopless.irrefl f a := h ⟨SimpleGraph.Coloring.mk f (fun b => a _ _ b)⟩

variable {L m k : ℕ}

def Ordered (G : SimpleGraph (Fin (L+1))) :=
  ∀ i, ∀ hi : i+1 ≤ L, ∃ p, ∃ hp : p ≤ i,
    G.Adj ⟨p, by omega⟩ ⟨i+1, by omega⟩

/-- Above the obvious 2m-clique threshold one may still allow
k extra colors if the L−1 further rows cost at most m in total. -/
theorem blowup_bound (G : SimpleGraph (Fin (L+1))) (ho : Ordered G)
    (hL : 1 ≤ L) (hk : (L-1)*k ≤ m) (h : ¬(blowup G m).Colorable (2*m+k)) :
    (exponential (blowup G m) (2*m+k) h).Colorable (2*m+k) := by
  let J := blowup G m
  let H := exponential J (2*m+k) h
  let N (i p : ℕ) := ∃ hi : i < L+1, ∃ hp : p < L+1, G.Adj ⟨i,hi⟩ ⟨p,hp⟩
  let A (x : Fin (L+1) × Fin m → Fin (2*m+k)) (i j : ℕ) : ℕ :=
    if hi : i < L+1 then if hj : j < m then (x (⟨i,hi⟩,⟨j,hj⟩)).val else 0 else 0
  have val (x) {i j : ℕ} (hi : i < L+1) (hj : j < m) :
      A x i j = (x (⟨i,hi⟩,⟨j,hj⟩)).val := by
    simp only [A, dite_eq_left hi, dite_eq_left hj]
  have R : Rows H.Adj N m k L A := by
    constructor
    · exact fun _ _ he => he.symm
    · intro x i hi j hj
      rw [val x (by omega) hj]
      exact Fin.isLt _
    · intro x y he i hi a b ha hb e
      rw [val x (by omega) ha, val y (by omega) hb] at e
      by_contra hn
      exact he (⟨i,by omega⟩,⟨a,ha⟩) (⟨i,by omega⟩,⟨b,hb⟩)
        (.inr ⟨rfl, fun eq => hn (congrArg Fin.val eq)⟩) (Fin.ext e)
    · intro i hi
      obtain ⟨p,hp,hg⟩ := ho i hi
      exact ⟨p,hp,by omega,by omega,hg⟩
    · intro x y he i p hn a ha b hb e
      obtain ⟨hi,hp,hg⟩ := hn
      rw [val x hi ha, val y hp hb] at e
      exact he (⟨i,hi⟩,⟨a,ha⟩) (⟨p,hp⟩,⟨b,hb⟩) (.inl hg) (Fin.ext e)
    · intro x hx
      apply h
      refine ⟨SimpleGraph.Coloring.mk x ?_⟩
      rintro ⟨⟨i,hi⟩,⟨a,ha⟩⟩ ⟨⟨p,hp⟩,⟨b,hb⟩⟩ he eq
      have e : A x i a = A x p b := by rw [val x hi ha, val x hp hb, eq]
      rcases he with hg | ⟨he, hn⟩
      · exact (hx i hi).2 p ⟨hi,hp,hg⟩ a ha b hb e
      · have : i = p := congrArg Fin.val he
        subst p
        exact hn (Fin.ext ((hx i hi).1 a b ha hb e))
  obtain ⟨c,hc,hne⟩ := start R hL hk
  refine ⟨SimpleGraph.Coloring.mk (fun x => ⟨c x, hc x trivial⟩) ?_⟩
  intro x y he e
  exact hne x y trivial trivial he (congrArg Fin.val e)

end TruthMines.CycleBlowup
