module

public import TruthMines.HardCoreEntropy.Layers
public import Mathlib.Data.Fintype.EquivFin

/-!
# Reduction from finite lattice boxes to one 64-site transfer

Each application of `stack` adds a new coordinate, ordered from zero to
the specified final index. The false and true choices give free and
periodic boundary conditions respectively.
-/

@[expose] public section

namespace TruthMines.HardCoreEntropy
open scoped Classical
namespace Layer

variable {L M P : Layer}

/-- An injection preserving compatibility. -/
structure Emb (L M : Layer) where
  map : L.State → M.State
  inj : Function.Injective map
  valid : ∀ {x y}, L.ok x y → M.ok (map x) (map y)

def Emb.refl (L : Layer) : Emb L L := ⟨id, Function.injective_id, id⟩

def Emb.trans (e : Emb L M) (d : Emb M P) : Emb L P :=
  ⟨d.map ∘ e.map, d.inj.comp e.inj, fun h => d.valid (e.valid h)⟩

theorem Emb.le (e : Emb L M) : L.count ≤ M.count :=
  Fintype.card_le_of_injective e.map e.inj

/-- Add an empty layer so that both ends of a free stack can be joined. -/
def Emb.pad (e : Emb L M) (n : ℕ) :
    Emb (L.stack false n) (M.stack true (n+1)) where
  map f := by
    refine ⟨Fin.cons M.blank (e.map ∘ f.val), ?_, fun _ => ?_⟩
    · intro i
      cases i using Fin.cases with
      | zero => rw [Fin.castSucc_zero, Fin.cons_zero]; exact M.safe _
      | succ i =>
        rw [Fin.castSucc_succ, Fin.cons_succ, Fin.cons_succ]
        exact e.valid (f.property.1 i)
    · rw [Fin.cons_zero]
      exact M.symm (M.safe _)
  inj := by
    intro f g h
    apply Subtype.ext
    funext i
    apply e.inj
    exact congrArg (fun x : (M.stack true (n+1)).State => x.val i.succ) h
  valid := by
    intro f g h i
    cases i using Fin.cases with
    | zero => exact M.safe _
    | succ i => exact e.valid (h i)

def Emb.lift (e : Emb L M) (n : ℕ) : Emb (L.stack true n) (M.stack true n) where
  map f := ⟨e.map ∘ f.val, fun i => e.valid (f.property.1 i),
    fun h => e.valid (f.property.2 h)⟩
  inj := by
    intro f g h
    apply Subtype.ext
    exact funext fun i => e.inj (congrArg (fun x : (M.stack true n).State => x.val i) h)
  valid h i := e.valid (h i)

/-- Transpose the two outside coordinates of a periodic box. -/
def swap (L : Layer) (m n : ℕ) :
    Emb ((L.stack true m).stack true n) ((L.stack true n).stack true m) where
  map f := ⟨fun i => ⟨fun j => (f.val j).val i, fun j => f.property.1 j i,
    fun h => f.property.2 h i⟩, fun i j => (f.val j).property.1 i,
    fun h j => (f.val j).property.2 h⟩
  inj := by
    intro f g h
    apply Subtype.ext
    funext j
    apply Subtype.ext
    funext i
    exact congrArg (fun x : ((L.stack true n).stack true m).State => (x.val i).val j) h
  valid h i j := h j i

noncomputable abbrev periodic (L : Layer) (n : ℕ) := L.stack true n

/-- The last index of a coordinate of length 4(k+1). -/
def stop (k : ℕ) := 4*k+3

variable (L : Layer) (k : ℕ)

theorem shrink :
    (L.periodic (stop k)).count ≤ (L.periodic 3).count ^ (k+1) := by
  rw [periodic, periodic, count_stack, count_stack]
  exact short_trace _ L.transfer_symm k

theorem shrink_two :
    ((L.periodic (stop k)).periodic (stop k)).count ≤
      ((L.periodic 3).periodic 3).count ^ ((k+1)^2) := by
  rw [sq, pow_mul]
  exact (shrink _ k).trans (Nat.pow_le_pow_left
    ((swap L (stop k) 3).le.trans (shrink _ k)) _)

theorem shrink_three :
    (((L.periodic (stop k)).periodic (stop k)).periodic (stop k)).count ≤
      (((L.periodic 3).periodic 3).periodic 3).count ^ ((k+1)^3) := by
  have e := ((swap L (stop k) 3).lift 3).trans (swap (L.periodic 3) (stop k) 3)
  rw [show (k+1)^3 = (k+1)*(k+1)^2 by ring, pow_mul]
  exact (shrink_two _ k).trans (Nat.pow_le_pow_left (e.le.trans (shrink _ k)) _)

end Layer

open Layer

/-- Occupancy at one site, with neighboring occupied sites forbidden. -/
def site : Layer where
  State := Bool
  states := inferInstance
  ok x y := x = false ∨ y = false
  symm := Or.symm
  blank := false
  safe _ := Or.inl rfl

/-- Independent sets on a four-dimensional box with coordinates 0,...,n. -/
noncomputable def box (b : Bool) (n : ℕ) :=
  (((site.stack b n).stack b n).stack b n).stack b n

/-- The cross-section, a 4 by 4 by 4 periodic grid. -/
noncomputable def torus := ((site.periodic 3).periodic 3).periodic 3

theorem free_to_periodic (n : ℕ) : (box false n).count ≤ (box true (n+1)).count :=
  (((((Emb.refl site).pad n).pad n).pad n).pad n).le

theorem periodic_count (k : ℕ) :
    (box true (stop k)).count ≤ (torus.periodic (stop k)).count ^ ((k+1)^3) := by
  have e := (((swap site (stop k) 3).lift 3).lift 3).trans
    (((swap (site.periodic 3) (stop k) 3).lift 3).trans
      (swap ((site.periodic 3).periodic 3) (stop k) 3))
  exact (shrink_three (site.periodic (stop k)) k).trans (Nat.pow_le_pow_left e.le _)

theorem box_bound {b : ℕ} (h : Majorant torus.transfer b) (k : ℕ) :
    (box false (4*k+2)).count ≤ (torus.count * b^(4*(k+1))) ^ ((k+1)^3) := by
  refine (free_to_periodic _).trans ((periodic_count k).trans (Nat.pow_le_pow_left ?_ _))
  rw [periodic, count_stack]
  exact h.trace_le _

end TruthMines.HardCoreEntropy
