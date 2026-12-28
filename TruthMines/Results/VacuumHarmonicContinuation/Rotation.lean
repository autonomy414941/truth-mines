module

public import TruthMines.Results.VacuumHarmonicContinuation.NormAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Rotations in the positive observer metric -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumHarmonicContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation
open TruthMines.Results.VacuumCumulativeContinuation.Polar
namespace Clock

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ} {d : Idx}

def spatialPart (G : Axes) : Axes := fun i j => if i = 0 ∨ j = 0 then 0 else G i j

def rotation (g : Sym2Field4) (p : V) (d : Idx) := spatialPart (gamma g p d)

def motion (g : Sym2Field4) (p : V) (d : Idx) := gamma g p d - rotation g p d

theorem rot_zero (g : Sym2Field4) (p : V) (d i : Idx) :
    rotation g p d 0 i = 0 ∧ rotation g p d i 0 = 0 := by
  simp [rotation,spatialPart]

theorem rot_skew (h : Region g U) (hp : p ∈ U) (d i j : Idx) :
    rotation g p d i j + rotation g p d j i = 0 := by
  obtain hi | hi := eq_or_ne i 0
  · simp [hi,rotation,spatialPart]
  obtain hj | hj := eq_or_ne j 0
  · simp [hj,rotation,spatialPart]
  simpa [rotation,spatialPart,sign,hi,hj] using skew_gamma h hp d i j

theorem slot_pair {G : Axes} (hg : ∀ i j, G i j + G j i = 0) (A B : Arr r) :
    ip (slots G A) B + ip A (slots G B) = 0 := by
  induction r with
  | zero => simp [ip,slots]
  | succ r ih =>
    have hs (A : Arr (r+1)) (i : Idx) :
        row (slots G A) i = (fun I => ∑ j, G i j * row A j I) + slots G (row A i) :=
      funext (slots_cons G A i)
    rw [rows_pair,rows_pair A,← Finset.sum_add_distrib]
    have hstep (i : Idx) :
        ip (row (slots G A) i) (row B i) + ip (row A i) (row (slots G B) i) =
          (∑ j, G i j * ip (row A j) (row B i)) + ∑ j, G i j * ip (row A i) (row B j) := by
      rw [hs,hs,ip_add,ip_add_right,ip_fin (row A),ip_comm (row A i) (fun _ => _),
        ip_fin (row B)]
      simp_rw [fun j => ip_comm (row B j) (row A i)]
      linarith only [ih (row A i) (row B i)]
    simp_rw [hstep,Finset.sum_add_distrib]
    rw [Finset.sum_comm,← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun j _ => by rw [← add_mul,hg j i,zero_mul]

/-- Retain the spatial rotation of the basis, leaving the boost with the source. -/
def SpinStep (g : Sym2Field4) (p : V) (d : Idx) {r : ℕ} (A : Field r) (B : Arr r) :=
  ∀ I, Rate g p d (fun q => A q I) (B I + slots (rotation g p d) (A p) I)

def shiftTerm (g : Sym2Field4) (r : ℕ) (p : V) (d : Idx) :=
  slots (motion g p d) (T g r p)

def delta (g : Sym2Field4) (r : ℕ) (p : V) (d : Idx) :=
  row (T g (r+1) p) d + shiftTerm g r p d

theorem spinT (h : Region g U) (hp : p ∈ U) (r : ℕ) (d : Idx) :
    SpinStep g p d (T g r) (delta g r p d) := by
  intro I
  refine (stepT h hp r d I).congr ?_
  have he : gamma g p d = motion g p d + rotation g p d := (sub_add_cancel _ _).symm
  rw [he,slots_first]
  simp only [delta,shiftTerm,Pi.add_apply,add_assoc]

variable {A H : Field r} {B K : Arr r}

theorem SpinStep.pair (ha : SpinStep g p d A B) (hh : SpinStep g p d H K)
    (h : Region g U) (hp : p ∈ U) :
    Rate g p d (fun q => ip (A q) (H q)) (ip B (H p) + ip (A p) K) := by
  refine (Rate.sum fun I => (ha I).mul (hh I)).congr ?_
  simp only [add_mul,mul_add,Finset.sum_add_distrib]
  have he := slot_pair (rot_skew h hp d) (A p) (H p)
  unfold ip at *
  linarith only [he]

theorem SpinStep.sq (ha : SpinStep g p d A B) (h : Region g U) (hp : p ∈ U) :
    Rate g p d (fun q => size (A q)^2) (2 * ip (A p) B) := by
  simp_rw [← ip_self]
  exact (ha.pair ha h hp).congr (by rw [ip_comm B]; ring)

theorem SpinStep.cut {A : Field (r+1)} {B : Arr (r+1)}
    (ha : SpinStep g p d A B) (i : Idx) :
    SpinStep g p d (fun q => row (A q) i) (row B i + rotateHead (rotation g p d) (A p) i) := by
  intro I
  refine (ha (Fin.cons i I)).congr ?_
  rw [slots_cons,Pi.add_apply]
  unfold rotateHead row
  ring

theorem SpinStep.time {A : Field (r+1)} {B : Arr (r+1)}
    (ha : SpinStep g p d A B) : SpinStep g p d (fun q => row (A q) 0) (row B 0) := by
  have he : rotateHead (rotation g p d) (A p) 0 = 0 := by
    funext I
    simp [rotateHead,fun i => (rot_zero g p d i).1]
  simpa only [he,add_zero] using ha.cut 0

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
