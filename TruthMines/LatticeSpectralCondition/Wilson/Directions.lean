module

public import TruthMines.LatticeSpectralCondition.Wilson.Local
public import TruthMines.LatticeSpectralCondition.Field

/-!
# Embedding axial and diagonal shifts in the gauge lattice
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.LatticeSpectralCondition.Wilson

open TruthMines.Core.MeasureTheory.GaugeTheory
open TruthMines.YangMills4DPlaquetteCorrelationLength
open TruthMines.YangMills4DPlaquetteCorrelationLength.InfiniteTransfer
open MeasureTheory Filter
open scoped Topology

/-- The spacetime lattice in the coordinate conventions of the Wilson package. -/
def displacement (d : Offset) : SiteZ4 := Fin.cons d.1 d.2

@[simp] theorem displacement_time (d : Offset) : displacement d 0 = d.1 := rfl

@[simp] theorem displacement_succ (d : Offset) (i : Fin 3) :
    displacement d i.succ = d.2 i := by simp [displacement]

theorem displacement_add (a b : Offset) :
    displacement (a+b) = displacement a + displacement b := by
  funext k
  exact Fin.cases rfl (fun j => by simp) k

theorem displacement_sub (a b : Offset) :
    displacement (a-b) = displacement a - displacement b := by
  rw [eq_sub_iff_add_eq, ← displacement_add, sub_add_cancel]

theorem displacement_translate {G : Type*} (n : ℤ) (a : Fin 3 → ℤ) (u : LinkField G) :
    latticeTranslate (displacement (n,a)) u =
      latticeTranslate (spatialOffset a) (translate n u) := by
  funext e
  have he : e.1 + displacement (n,a) = timeSite n (e.1 + spatialOffset a) := by
    funext k
    exact Fin.cases (by simp [timeSite]) (fun j => by simp [timeSite]) k
  simp only [translate, latticeTranslate, he]

theorem diag_height (i : Fin 3) (n : ℕ) (a : Fin 3 → ℤ) :
    height i (displacement (tilt i n a)) = 2 * n := by
  simp only [height, displacement_time, displacement_succ, tilt, Function.update_self]
  ring

theorem diag_displacement (i : Fin 3) (n : ℕ) (a : Fin 3 → ℤ) :
    site i (displacement (tilt i n a)) =
      displacement (tilt i 0 a - tilt i n 0) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [site, reversed, tilt]
  · by_cases h : j = i
    · subst j; simp [site, reversed, tilt]; ring
    · have h' : ¬reversed i j.succ := by simp [reversed,h]
      simp [site, h', perm_fixed i h', tilt, h]

theorem diag_step (i : Fin 3) :
    displacement (tilt i 1 0) = unitStep 0 - site i (unitStep 0) := by
  rw [site_unit, ite_eq_left (show reversed i 0 from .inl rfl), perm_zero, sub_neg_eq_add]
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [tilt, unitStep]
  · by_cases h : j = i
    · subst j; simp [tilt, unitStep]
    · simp [tilt, unitStep, h, Pi.single_eq_of_ne]

variable {N : ℕ}

namespace Local

/-- The allowed local observables for a time coordinate h. -/
def ahead (h : SiteZ4 → ℤ) : Set (Local N) :=
  {x | DependsOn x.function {e | 0 ≤ h e.1}}

theorem shift_ahead {h : SiteZ4 → ℤ} (ha : ∀ x y, h (x+y) = h x + h y)
    (d : SiteZ4) (hd : 0 ≤ h d) {x : Local N} (hx : x ∈ ahead h) : shift d x ∈ ahead h := by
  intro u v huv
  apply hx
  intro e he
  change 0 ≤ h e.1 at he
  exact huv (e.1+d,e.2) (by change 0 ≤ h (e.1+d); rw [ha]; exact add_nonneg he hd)

theorem eventual_ahead {h : SiteZ4 → ℤ} (ha : ∀ x y, h (x+y) = h x + h y)
    (d : ℕ → SiteZ4) (hd : ∀ n : ℕ, (n : ℤ) ≤ h (d n)) (x : Local N) :
    ∃ L : ℕ, ∀ n ≥ L, shift (d n) x ∈ ahead h := by
  obtain ⟨S,hs⟩ := x.finite
  refine ⟨S.sup (fun e => (-h e.1).toNat), fun n hn u v huv => ?_⟩
  apply hs
  intro e he
  apply huv (e.1+d n,e.2)
  change 0 ≤ h (e.1+d n)
  rw [ha]
  have h1 := (Finset.le_sup (f := fun e : LinkZ4 => (-h e.1).toNat) he).trans hn
  have h2 := hd n
  omega

theorem diagonal_ahead (i : Fin 3) {x : Local N} (h : x ∈ ahead (height i)) :
    DependsOn x.function (positive i) :=
  by intro u v huv; exact h fun e he => huv _ ((mem_positive_iff i e).2 he)

end Local

end TruthMines.LatticeSpectralCondition.Wilson
