module

public import TruthMines.Results.SubextremalKerrHorizonGluing.CollarRead
public import TruthMines.Results.SubextremalKerrHorizonGluing.FlowEquation

/-!
# Lifting a finite matrix transport to angular Sobolev space
-/

@[expose] public section
noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace TruthMines.SubextremalKerrHorizonGluing.Collar


open Superposition TruthMines.BlackHoleUniqueness

set_option backward.isDefEq.respectTransparency false


variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {P : Patch}
    {s r n : ℕ} {a b : ℤ} {f g : Field X}

abbrev State (n s : ℕ) := Fin n → H s

def action (A : Fin n → Fin n → H s) : State n s →L[ℝ] State n s :=
  ∑ i, ∑ j, (ContinuousLinearMap.single ℝ (fun _ : Fin n => H s) i).comp
    ((sphereMulCLM (s+5) (by omega) (A i j)).comp (ContinuousLinearMap.proj j))

lemma action_apply (A : Fin n → Fin n → H s) (v : State n s) (i : Fin n) :
    action A v i = ∑ j, sphereMulCLM (s+5) (by omega) (A i j) (v j) := by
  simp only [action, _root_.sum_apply, Finset.sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, Pi.single_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hk; simp [hk.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

lemma single_smooth {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (m : Y →L[ℝ] Y →L[ℝ] Y) {u : X → Y} (hu : ContDiff ℝ ∞ u) (i j : Fin n) :
    ContDiff ℝ ∞ (fun x => (ContinuousLinearMap.single ℝ (fun _ : Fin n => Y) i).comp
      ((m (u x)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => Y) j))) := by
  let L := ContinuousLinearMap.single ℝ (fun _ : Fin n => Y) i
  let R : (Fin n → Y) →L[ℝ] Y := ContinuousLinearMap.proj j
  exact (contDiff_const (c := L)).clm_comp
    ((m.contDiff.comp hu).clm_comp (contDiff_const (c := R)))

lemma action_smooth {A : X → Fin n → Fin n → H s}
    (hA : ∀ i j, ContDiff ℝ ∞ (fun x => A x i j)) :
    ContDiff ℝ ∞ (fun x => action (A x)) := by
  unfold action
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  exact single_smooth (Y := H s) (sphereMulCLM (s+5) (by omega)) (hA i j) i j

lemma eval_action (A : Fin n → Fin n → H s) (v : State n s) (i : Fin n) (b : Bool) (p : Pt2) :
    eval (by omega) b p (action A v i) =
      ∑ j, eval (by omega) b p (A i j) * eval (by omega) b p (v j) := by
  rw [action_apply,map_sum]
  simp only [eval_apply, evalChartH_sphereMulCLM]

def point (b : Bool) (p : Pt2) : State n s →L[ℝ] (Fin n → ℝ) :=
  ContinuousLinearMap.pi fun i =>
    (eval (s := s+5) (by omega) b p).comp (ContinuousLinearMap.proj i)

lemma point_apply (b : Bool) (p : Pt2) (v : State n s) (i : Fin n) :
    point b p v i = eval (by omega) b p (v i) := rfl

lemma point_action (A : Fin n → Fin n → H s) (v : State n s) (b : Bool) (p : Pt2) :
    point b p (action A v) = fun i => ∑ j, eval (by omega) b p (A i j) * point b p v j := by
  funext i
  exact eval_action A v i b p

end TruthMines.SubextremalKerrHorizonGluing.Collar
