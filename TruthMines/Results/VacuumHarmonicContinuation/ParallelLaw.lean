module

public import TruthMines.Results.VacuumHarmonicContinuation.SecondCommutation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Differentiating linear tensor identities in two ordered directions -/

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

/-- A linear relation preserved by the moving-frame differentiation rule. -/
structure Parallel {n m : ℕ} (L : Arr n → Arr m) : Prop where
  step : ∀ {g p d A B}, Step (r := n) g p d A B → skew (gamma g p d) →
    Step g p d (fun q => L (A q)) (L B)
  lin : ∀ (F : Idx → Arr n) (c : Idx → ℝ) (A : Arr n),
    L (A + (fun I => ∑ i, c i * F i I)) =
      L A + fun I => ∑ i, c i * L (F i) I

theorem para_tr : Parallel (tr (r := r)) := by
  refine ⟨fun ha hs => ha.contract hs,?_⟩
  intro F c A
  funext I
  simp only [tr,Pi.add_apply,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem para_cross : Parallel (crossTr (r := r)) := by
  refine ⟨fun ha hs => ha.cross hs,?_⟩
  intro F c A
  funext I
  simp only [crossTr,Pi.add_apply,mul_add,Finset.sum_add_distrib,Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem para_curl : Parallel (curl (r := r)) := by
  refine ⟨fun ha _ => ha.alt,?_⟩
  intro F c A
  rw [curl_add]
  funext I
  simp only [Pi.add_apply,curl,transpose,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]

variable {n m : ℕ} {L : Arr n → Arr m}

theorem Parallel.comp {Q : Arr r → Arr n} (hl : Parallel L) (hq : Parallel Q) :
    Parallel (fun A => L (Q A)) := by
  refine ⟨fun ha hs => hl.step (hq.step ha hs) hs,?_⟩
  intro F c A
  rw [hq.lin,hl.lin (fun i => Q (F i))]

theorem Parallel.sub {Q : Arr n → Arr m} (hl : Parallel L) (hq : Parallel Q) :
    Parallel (fun A => L A - Q A) := by
  refine ⟨fun ha hs => (hl.step ha hs).sub (hq.step ha hs),?_⟩
  intro F c A
  rw [hl.lin,hq.lin]
  funext I
  simp only [Pi.add_apply,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib]
  ring

theorem Parallel.row_zero (hl : Parallel L) (h : Region g U) (hp : p ∈ U)
    {A : Field n} {B : Field (n+1)} (ha : ∀ q ∈ U, ∀ d, Step g q d A (row (B q) d))
    (hz : ∀ q ∈ U, L (A q) = 0) (d : Idx) : L (row (B p) d) = 0 :=
  (hl.step (ha p hp d) (skew_gamma h hp d)).unique (Step.zero _ _ _ _)
    ((h.domain.eventually_mem hp).mono hz)

theorem Parallel.slice_zero (hl : Parallel L) (h : Region g U) (hp : p ∈ U)
    {A : Field n} {B : Field (n+1)} {C : Field (n+2)}
    (ha : ∀ q ∈ U, ∀ d, Step g q d A (row (B q) d))
    (hb : ∀ d, Step g p d B (row (C p) d))
    (hz : ∀ q ∈ U, L (A q) = 0) (d e : Idx) : L (slice (C p) d e) = 0 := by
  have hu := ((hl.step ((hb d).cut e) (skew_gamma h hp d))).unique (Step.zero _ _ _ _)
    ((h.domain.eventually_mem hp).mono fun _ hq => hl.row_zero h hq ha hz e)
  change L (slice (C p) d e + fun I => ∑ j, gamma g p d e j * row (B p) j I) = 0 at hu
  rw [hl.lin (row (B p)) (gamma g p d e)] at hu
  simpa only [fun j => hl.row_zero h hp ha hz j,Pi.zero_apply,mul_zero,Finset.sum_const_zero,
    show (fun _ : Fin m → Idx => (0 : ℝ)) = 0 from rfl,add_zero] using hu

end Clock

end TruthMines.Results.VacuumHarmonicContinuation
