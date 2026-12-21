module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-!
Switch a linear order using a bit at each position. To color the
product of two such tournaments, lift each cell to a pair of positions
with matching bits on a periodic strip.
-/

@[expose] public noncomputable section

open Finset
open scoped Classical
namespace TruthMines.TournamentProduct


structure Tournament (V : Type) where
  Arc : V → V → Prop
  loopless : ∀ v, ¬ Arc v v
  direction : ∀ u v, u ≠ v → (Arc u v ↔ ¬ Arc v u)

/-- The undirected graph underlying the directed categorical product. -/
def product {V W : Type} (S : Tournament V) (T : Tournament W) : SimpleGraph (V × W) where
  Adj u v := (S.Arc u.1 v.1 ∧ T.Arc u.2 v.2) ∨ (S.Arc v.1 u.1 ∧ T.Arc v.2 u.2)
  symm.symm _ _ h := h.symm
  loopless.irrefl u h := S.loopless u.1 (h.elim And.left And.left)

def switched (n : ℕ) (s : ℕ → Bool) : Tournament (Fin n) where
  Arc i j := (i.val < j.val ∧ s i.val = s j.val) ∨ (j.val < i.val ∧ s i.val ≠ s j.val)
  loopless i := by simp
  direction i j h := by
    rcases lt_or_gt_of_ne h with h | h
    · simp [Fin.lt_def.mp h, not_lt_of_ge (Fin.lt_def.mp h).le, eq_comm]
    · simp [Fin.lt_def.mp h, not_lt_of_ge (Fin.lt_def.mp h).le, eq_comm]

def liftY (s t : ℕ → Bool) (N x y : ℕ) : ℕ :=
  if s x = t y then y else y + N

variable {N n k : ℕ} {s t : ℕ → Bool}

theorem lift_match (flip : ∀ y, t (y+N) = !(t y)) (s : ℕ → Bool) (x y : ℕ) :
    s x = t (liftY s t N x y) := by
  unfold liftY
  split
  · assumption
  · rw [flip]
    exact (show ∀ a b : Bool, a ≠ b → a = !b by decide) _ _ (by assumption)

private theorem bits (a b c d : Bool) : ((a = c ↔ b = d) ↔ (a = b ↔ c = d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem advance (hn : n ≤ N) {x u y v : Fin n} (hx : x.val < u.val)
    (h : (product (switched n s) (switched n t)).Adj (x,y) (u,v)) :
    let a := liftY s t N x.val y.val
    let b := liftY s t N u.val v.val
    (a < b ∧ b < a+N) ∨ (a < b+2*N ∧ b+2*N < a+N) := by
  simp only [product, switched] at h
  have ht : (s x.val = t y.val ↔ s u.val = t v.val) ↔ y.val < v.val := by
    rw [bits]
    grind
  have hn' : y.val ≠ v.val := by grind
  dsimp only [liftY]
  split_ifs with h₁ h₂ h₃
  · have := ht.mp (iff_of_true h₁ h₂)
    omega
  · have hlt : ¬ y.val < v.val := fun hlt => h₂ ((ht.mpr hlt).mp h₁)
    omega
  · have hlt : ¬ y.val < v.val := fun hlt => h₁ ((ht.mpr hlt).mpr h₃)
    omega
  · have := ht.mp (iff_of_false h₁ h₃)
    omega

/-- A periodic color on the strip suffices if it separates matching
positions in every strictly increasing pair of span below N in each
coordinate. This also colors each smaller order. -/
theorem lift_coloring (hn : n ≤ N) (flip : ∀ y, t (y+N) = !(t y))
    (f : ℕ → ℕ → Fin k) (per : ∀ x y, f x (y+2*N) = f x y)
    (sep : ∀ x u y v, s x = t y → s u = t v →
      x < u → u < x+N → y < v → v < y+N → f x y ≠ f u v) :
    (product (switched n s) (switched n t)).Colorable k := by
  let c (a : Fin n × Fin n) := f a.1.val (liftY s t N a.1.val a.2.val)
  let G := product (switched n s) (switched n t)
  have forward (a b : Fin n × Fin n) (h : G.Adj a b) (hx : a.1.val < b.1.val) :
      c a ≠ c b := by
    have hu : b.1.val < a.1.val + N := by omega
    rcases advance hn hx h with ⟨hy,hv⟩ | ⟨hy,hv⟩
    · exact sep _ _ _ _ (lift_match flip s _ _) (lift_match flip s _ _) hx hu hy hv
    · have htv (z : ℕ) : t (z+2*N) = t z := by
        rw [two_mul, ← Nat.add_assoc, flip, flip, Bool.not_not]
      have h' := sep _ _ _ _ (lift_match flip s _ _)
        (by rw [htv]; exact lift_match flip s _ _) hx hu hy hv
      rw [per] at h'
      exact h'
  refine ⟨SimpleGraph.Coloring.mk c ?_⟩
  intro a b h
  rcases lt_trichotomy a.1.val b.1.val with he | he | he
  · exact forward a b h he
  · have eq := Fin.ext he
    rcases h with h | h
    · exact ((switched n s).loopless _ (eq ▸ h.1)).elim
    · exact ((switched n s).loopless _ (eq.symm ▸ h.1)).elim
  · exact (forward b a h.symm he).symm

end TruthMines.TournamentProduct
