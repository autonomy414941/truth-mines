module

public import TruthMines.Results.HardSquareMixing.Path

/-!
# Strong spatial mixing from a finite certificate

The two induced regions may have arbitrary common holes near a site.
The activities may also differ beyond the agreement radius.
This treats a boundary condition by deleting fixed sites and neighbors
of the occupied fixed sites.
-/

@[expose] public section

namespace TruthMines.Results.HardSquareMixing

noncomputable section

open Real Set

variable {ι : Type} {a b : Site → ℝ} {A U α B : ℝ} {g : Geometry ι} {C : Contraction g A U α}
  {i : ι} {V W gone : Region} {v : Site} {n : ℕ}

lemma aggregate_slots {l : List (Site × ι)} (ha : 0 ≤ a) (hb : 0 ≤ b) (hB : 0 ≤ B)
    (ih : ∀ (i : ι) (V W : Region) (v : Site), Missing V v (g.holes i) →
      Missing W v (g.holes i) → Agree a b v n V W →
      Connects C B i (message a V v) (message b W v))
    (h : Valid g.holes gone l) (hv : Missing V v gone) (hw : Missing W v gone)
    (he : Agree a b v (n+1) V W) :
    Aggregate C B l (total a v V l) (total b v W l) := by
  induction l generalizing gone V W with
  | nil =>
    rw [total_nil ha, total_nil hb]
    exact Aggregate.empty _ _
  | cons p l hl =>
    obtain ⟨d,j⟩ := p
    obtain ⟨hd,hj,e⟩ := h
    rw [total_cons ha, total_cons hb]
    exact Aggregate.cons hB
      (ih j V W (v+d) (hv.child hj) (hw.child hj) (he.shift hd))
      (hl e (hv.step d) (hw.step d) (he.erase _))

lemma message_path (ha : 0 ≤ a) (ha' : ∀ z, a z ≤ A)
    (hb : 0 ≤ b) (hb' : ∀ z, b z ≤ A) (hα : 0 ≤ α)
    (hv : Missing V v (g.holes i)) (hw : Missing W v (g.holes i))
    (he : Agree a b v n V W) :
    Connects C (log (1+A) * α^n) i (message a V v) (message b W v) := by
  induction n generalizing i V W v with
  | zero =>
    rw [pow_zero,mul_one]
    exact Connects.start _ _ (message_mem ha ha' _ _) (message_mem hb hb' _ _)
  | succ n ih =>
    have ha0 : 0 ≤ a v := ha v
    have ha1 := ha' v
    have hB := mul_nonneg (log_nonneg (show 1 ≤ 1+A by linarith)) (pow_nonneg hα n)
    have h := aggregate_slots ha hb hB (C := C) (n := n)
      (fun _ _ _ _ => ih) (g.valid i) hv.center hw.center (he.erase _)
    have eq := he v (by simp)
    rw [message_step g ha hv, message_step g hb hw, pow_succ, ← mul_assoc]
    simp only [eq.2, ← eq.1]
    exact h.parent (by split <;> linarith) (by split <;> linarith) hB

/-- A grid gives exponential decay, uniformly over all activity fields bounded by A
and all finite induced subgraphs. The left side is the total variation
distance of the two single-site occupation laws. -/
theorem Grid.spatial_mixing (G : Grid g A U α) (hα : α ∈ Ico 0 1)
    (ha : 0 ≤ a) (ha' : ∀ z, a z ≤ A)
    (hb : 0 ≤ b) (hb' : ∀ z, b z ≤ A) (he : Agree a b v n V W) :
    |marginal b W v - marginal a V v| ≤ log (1+A) * α^n * U := by
  have root (S : Region) : Missing S v (g.holes g.root) := by
    simp [Missing, g.empty]
  rw [marginal_eq hb,marginal_eq ha]
  exact (message_path (C := G.extend) ha ha' hb hb' hα.1 (root V) (root W) he).marginal
    (mul_nonneg (log_nonneg (by linarith [show 0 ≤ a v from ha v, ha' v])) (pow_nonneg hα.1 n))

end

end TruthMines.Results.HardSquareMixing
