module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
# Statements for Odd Cycles of Cliques in Hedetniemi's Problem

Declares the clique blowup, exponential graph, connected ordering, and odd cycle
definitions together with the general blowup bound (`Claim.blowup_bound`), the
odd-cycle chromatic obstruction (`Claim.obstruction`), and the uniform exclusion
range for Tardif's odd-cycle question (`Claim.tardif`).
-/

@[expose] public noncomputable section

open scoped Classical

namespace TruthMines.Combinatorics.OddCycleBlowups

/-- Replace each vertex by a clique of order m, joining cliques across edges. -/
def blowup {V : Type} (G : SimpleGraph V) (m : ℕ) : SimpleGraph (V × Fin m) where
  Adj x y := G.Adj x.1 y.1 ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm.symm _ _ h := h.imp (fun a => a.symm) (fun a => ⟨a.1.symm, a.2.symm⟩)
  loopless.irrefl _ h := h.elim (fun a => a.ne rfl) (fun a => a.2 rfl)

/-- The exponential graph with target the n-clique. The hypothesis
is exactly what excludes loops. -/
def exponential {V : Type} (J : SimpleGraph V) (n : ℕ) (h : ¬J.Colorable n) :
    SimpleGraph (V → Fin n) where
  Adj f g := ∀ u v, J.Adj u v → f u ≠ g v
  symm.symm _ _ a := fun u v b => (a v u b.symm).symm
  loopless.irrefl f a := h ⟨SimpleGraph.Coloring.mk f (fun b => a _ _ b)⟩

def Ordered {L : ℕ} (G : SimpleGraph (Fin (L + 1))) : Prop :=
  ∀ i, ∀ hi : i + 1 ≤ L, ∃ p, ∃ hp : p ≤ i,
    G.Adj ⟨p, by omega⟩ ⟨i + 1, by omega⟩

def oddCycle (d : ℕ) : SimpleGraph (Fin (2 * d + 1)) where
  Adj x y := x.val + 1 = y.val ∨ y.val + 1 = x.val ∨
    (x.val = 0 ∧ y.val = 2 * d ∧ 0 < d) ∨ (y.val = 0 ∧ x.val = 2 * d ∧ 0 < d)
  loopless.irrefl x h := by omega
  symm.symm x y h := by omega

/-- Above the obvious 2m-clique threshold one may still allow k extra colors if the L−1
further rows cost at most m in total. -/
def Claim.blowup_bound : Prop :=
  ∀ {L m k : ℕ} (G : SimpleGraph (Fin (L + 1))), Ordered G →
    1 ≤ L → (L - 1) * k ≤ m → ∀ (h : ¬(blowup G m).Colorable (2 * m + k)),
    (exponential (blowup G m) (2 * m + k) h).Colorable (2 * m + k)

/-- Chromatic number obstruction for clique blowups of odd cycles when d*k < m. -/
def Claim.obstruction : Prop :=
  ∀ {m d k : ℕ}, 2 ≤ d → d * k < m → ¬(blowup (oddCycle d) m).Colorable (2 * m + k)

/-- For 0 < k ≤ m/(2d−1), the odd-cycle blowup needs more than 2m+k colors but its
exponential graph is (2m+k)-colorable. -/
def Claim.tardif : Prop :=
  ∀ {m d k : ℕ}, 2 ≤ d → 0 < k → (2 * d - 1) * k ≤ m →
    ∃ hn : ¬(blowup (oddCycle d) m).Colorable (2 * m + k),
      (exponential (blowup (oddCycle d) m) (2 * m + k) hn).Colorable (2 * m + k)

end TruthMines.Combinatorics.OddCycleBlowups
