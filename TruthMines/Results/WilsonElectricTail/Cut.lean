module

public import TruthMines.Results.WilsonElectricTail.Bond
public import TruthMines.Results.WilsonElectricTail.LocalUpper

@[expose] public section

noncomputable section

namespace TruthMines.Results.WilsonElectricTail

open MeasureTheory TruthMines.Core.MeasureTheory.GaugeTheory SU2WilsonBessel

variable {X : Type}

/-- All eight independent bond variables can be split into Haar halves at once. -/
def lift (H : X → X → Star → ℝ) (l r : X × Star) := H l.1 r.1 (l.2 * r.2⁻¹)

def remnant (b : ℝ) (u : Star) : ℝ :=
  W b (u.2.1.1 * u.2.2.1⁻¹) * W b (u.2.1.2 * u.2.2.2⁻¹) - Real.exp (-b) * Real.exp (-b)

variable [TopologicalSpace X] [CompactSpace X] {b : ℝ} {F : Frame X}

theorem rpOuter (hb : 0 ≤ b) (h : Regular F) :
    RP (lift (fun l r u => outer b F l r u.1 u.2.2)) := by
  have a : RP (fun x y : X × Star => sides b F x.1 y.1 (x.2.1 * y.2.1⁻¹)) := by
    apply RP.prod Finset.univ (fun i (x y : X × Star) =>
      fan b (detours (F.side i) x.1 y.1) (x.2.1 i * (y.2.1 i)⁻¹))
    intro i _
    exact RP.arms (F := fun x : X × Star => x.2.1 i)
      (U := fun j x => F.side i j x.1) hb (by fun_prop) fun j => (h.side i j).comp continuous_fst
  exact a.mul ((RP.arms (F := fun x : X × Star => x.2.2.2.1)
    (U := fun j x => F.past j x.1) hb (by fun_prop) fun j =>
      (h.past j).comp continuous_fst).mul
    (RP.arms (F := fun x : X × Star => x.2.2.2.2)
      (U := fun j x => F.future j x.1) hb (by fun_prop) fun j =>
        (h.future j).comp continuous_fst))

theorem rpReduced (hb : 0 ≤ b) (h : Regular F) (n : ℕ) :
    RP (lift (reduced b n F)) := by
  let A := fun x : X × Star => x.2.2.1.1
  let B := fun x : X × Star => x.2.2.1.2
  let U := fun i : Fin 4 => fun x : X × Star => x.2.1 i
  have ha : Continuous A := by unfold A; fun_prop
  have hv : Continuous B := by unfold B; fun_prop
  have hu : ∀ i, Continuous (U i) := by intro i; unfold U; fun_prop
  have h1 := (RP.insertion n ha hv).scale (show 0 ≤ (n : ℝ)+1 by positivity)
  have h2 := (RP.arms (show 0 ≤ b/2 by positivity) ha hu).mul (RP.arms (show 0 ≤ b/2 by positivity) hv hu)
  exact (rpOuter hb h).mul (h1.mul h2)

theorem rpRemaining (hb : 0 ≤ b) :
    RP (fun x y : X × Star => remnant b (x.2 * y.2⁻¹)) := by
  have ha : Continuous (fun x : X × Star => x.2.2.1.1) := by fun_prop
  have hv : Continuous (fun x : X × Star => x.2.2.1.2) := by fun_prop
  have ht : Continuous (fun x : X × Star => x.2.2.2.1) := by fun_prop
  have hw : Continuous (fun x : X × Star => x.2.2.2.2) := by fun_prop
  exact RP.difference (Real.exp_pos (-b)).le (RP.bond hb hv hw)
    (RP.bond_rest hb ha ht) (RP.bond_rest hb hv hw)

end TruthMines.Results.WilsonElectricTail
