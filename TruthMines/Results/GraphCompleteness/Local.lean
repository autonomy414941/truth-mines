module

public import TruthMines.Results.GraphSpectrum.Maximum
public import TruthMines.Results.GraphSpectrum.Solution
import Mathlib.Data.Set.Finite.Range

/-!
# The spectral point from finite subgraphs

Take the supremum of fractional costs of finite graphs mapping into
the given one. This equals the finite-induced-subgraph supremum, since
a homomorphism with finite domain factors through its induced image.
We use this least extension as in the Oli Research density argument.
-/

@[expose] public noncomputable section

open TruthMines.Results.GraphSpectrum
open scoped Classical

namespace TruthMines.Results.GraphCompleteness

def restrict (G : Graph) (S : Set G.V) : Graph :=
  ⟨S, ⟨fun x y => G.D.Adj x.val y.val, ⟨fun _ _ h => G.D.symm.symm _ _ h⟩,
    ⟨fun x => G.D.loopless.irrefl x.val⟩⟩⟩

theorem incl (G : Graph) (S : Set G.V) : (restrict G S).Maps G :=
  ⟨Subtype.val, fun _ _ h => h⟩

def sources (G : Graph) : Set ℝ :=
  {z | ∃ T : Graph, T.Small ∧ T.Maps G ∧ frac T = z}

def localCost (G : Graph) := sSup (sources G)

variable {G H T : Graph} {z : ℝ}

private theorem from_empty (G : Graph) : (Graph.clique 0).Maps G :=
  ⟨fun x => Fin.elim0 x, fun x => Fin.elim0 x⟩

theorem localCost_le (h : ∀ A : Graph, A.Small → A.Maps G → frac A ≤ z) :
    localCost G ≤ z := by
  apply csSup_le (show (sources G).Nonempty from
    ⟨_, .clique 0, Graph.small_clique 0, from_empty G, rfl⟩)
  rintro _ ⟨A, a, p, rfl⟩
  exact h A a p

theorem le_localCost (g : G.Eligible) (t : T.Small) (p : T.Maps G) :
    frac T ≤ localCost G := by
  apply le_csSup _ (show frac T ∈ sources G from ⟨T, t, p, rfl⟩)
  refine ⟨upper frac G, ?_⟩
  rintro _ ⟨A, a, q, rfl⟩
  exact (finite_spectral.upper_eq a).ge.trans
    (spectrum_maximum.1.mono a.eligible g q)

theorem localCost_nonneg (g : G.Eligible) : 0 ≤ localCost G :=
  (frac_nonneg (Graph.small_clique 0)).trans
    (le_localCost g (Graph.small_clique 0) (from_empty G))

private theorem local_join (g : G.Eligible) (h : H.Eligible) :
    localCost (G.join H) = localCost G + localCost H := by
  apply le_antisymm
  · apply localCost_le
    rintro T t ⟨f, hf⟩
    have : Finite T.V := t
    let L : Set G.V := Sum.inl ⁻¹' (Set.range f : Set (G.V ⊕ H.V))
    let R : Set H.V := Sum.inr ⁻¹' (Set.range f : Set (G.V ⊕ H.V))
    have l : (restrict G L).Small :=
      Set.finite_coe_iff.mpr ((Set.finite_range f).preimage Sum.inl_injective.injOn)
    have r : (restrict H R).Small :=
      Set.finite_coe_iff.mpr ((Set.finite_range f).preimage Sum.inr_injective.injOn)
    let w : ∀ x : G.V ⊕ H.V, x ∈ Set.range f → L ⊕ R
      | .inl a, e => .inl ⟨a,e⟩
      | .inr a, e => .inr ⟨a,e⟩
    have p : T.Maps ((restrict G L).join (restrict H R)) := by
      have aux (x y : G.V ⊕ H.V) (a : x ∈ Set.range f) (b : y ∈ Set.range f)
          (e : (G.join H).D.Adj x y) :
          ((restrict G L).join (restrict H R)).D.Adj (w x a) (w y b) := by
        cases x <;> cases y <;> exact e
      exact ⟨fun x => w (f x) ⟨x, rfl⟩, fun _ _ e => aux _ _ _ _ (hf e)⟩
    exact (frac_mono (l.join r) p).trans <| (finite_spectral.add l r).le.trans
      (add_le_add (le_localCost g l (incl _ _)) (le_localCost h r (incl _ _)))
  · apply le_sub_iff_add_le.mp
    apply localCost_le
    intro A a p
    rw [le_sub_iff_add_le, add_comm]
    apply le_sub_iff_add_le.mp
    apply localCost_le
    intro B b q
    rw [le_sub_iff_add_le, add_comm, ← finite_spectral.add a b]
    exact le_localCost (g.join h) (a.join b) (p.join q)

private theorem local_mul_right {G : Graph} {a z : ℝ} (p : 0 ≤ a) (u : 0 ≤ z)
    (h : ∀ A : Graph, A.Small → A.Maps G → frac A * a ≤ z) : localCost G * a ≤ z := by
  rcases p.eq_or_lt with rfl | p
  · simpa using u
  · exact (le_div_iff₀ p).mp
      (localCost_le fun A s f => (le_div_iff₀ p).mpr (h A s f))

private theorem local_prod (g : G.Eligible) (h : H.Eligible) :
    localCost (G.prod H) = localCost G * localCost H := by
  apply le_antisymm
  · apply localCost_le
    rintro T t ⟨f, hf⟩
    have : Finite T.V := t
    let L := Set.range fun x => (f x).1
    let R := Set.range fun x => (f x).2
    have l : (restrict G L).Small := Set.finite_coe_iff.mpr (Set.finite_range _)
    have r : (restrict H R).Small := Set.finite_coe_iff.mpr (Set.finite_range _)
    have p : T.Maps ((restrict G L).prod (restrict H R)) :=
      ⟨fun x => (⟨(f x).1,x,rfl⟩, ⟨(f x).2,x,rfl⟩), fun _ _ e => hf e⟩
    exact (frac_mono (l.prod r) p).trans <| (finite_spectral.mul l r).le.trans
      (mul_le_mul (le_localCost g l (incl _ _)) (le_localCost h r (incl _ _))
        (frac_nonneg r) (localCost_nonneg g))
  · have u := localCost_nonneg (g.prod h)
    apply local_mul_right (localCost_nonneg h) u
    intro A a p
    rw [mul_comm]
    apply local_mul_right (frac_nonneg a) u
    intro B b q
    rw [mul_comm, ← finite_spectral.mul a b]
    exact le_localCost (g.prod h) (a.prod b) (p.prod q)

theorem local_spectral : Spectral Graph.Eligible localCost where
  nonneg := localCost_nonneg
  norm n := by
    have t := Graph.small_clique n
    exact (le_antisymm (localCost_le fun _ _ p => frac_mono t p)
      (le_localCost t.eligible t (.refl _))).trans (frac_clique n)
  mono _ h p := localCost_le fun _ t q => le_localCost h t (q.trans p)
  add := local_join
  mul := local_prod

end TruthMines.Results.GraphCompleteness
