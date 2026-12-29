module

public import TruthMines.Results.VacuumLens.SlotSums
public import TruthMines.Results.VacuumLens.BoundaryEnds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recovery of the matrix boundary data in residue coordinates
-/

public section

namespace TruthMines.Results.VacuumLens

open Finset


open Filter Topology Test

namespace Chain

@[expose] def Matches (A B : Chain) (h : ℝ) (F : ℝ → Mat) : Prop :=
  ∀ x ∉ A.toSide.poles h B.toSide, F x = A.matrix h B x

variable {A B : Chain} {F G : ℝ → Mat} {h a b c d t : ℝ}

theorem Matches.near (p : A.Matches B h F) (a : ℝ) :
    F =ᶠ[𝓝[≠] a] A.matrix h B := (avoid_near _ a).mono p

theorem Matches.high (p : A.Matches B h F) :
    F =ᶠ[atTop] A.matrix h B := (Clears.avoid _ _ eventually_ne_atTop).mono p

theorem Matches.test (p : A.Matches B h F) (P Q : Test) (a : ℝ) :
    (fun x => VacuumLens.test (F x) P Q) =ᶠ[𝓝[≠] a] A.form h B P Q := by
  filter_upwards [p.near a] with x hx
  rw [hx,matrix_test]

theorem opposite_time (hh : 0 ≤ h) (ht : h < t)
    (hb : ∀ j ∈ B.sites, h ≤ j) :
    Tendsto (fun x => B.form h A clock clock (h-x)) (𝓝[≠] t)
      (𝓝 (B.form h A clock clock (h-t))) := by
  let f := B.entry h A clock clock
  have hn : ∀ j ∈ B.sites, h-t=j → f.near j=0 := by
    intro j hj he
    linarith [hb j hj]
  have hf : ∀ i ∈ A.sites, h-t=h-i → f.far i=0 := by
    intro i _ he
    obtain rfl := sub_right_inj.mp he
    simp [f,entry,opp,clock,ht.ne']
  have hl := (f.derivative (opposite_away hh ht) hn hf).continuousAt
  exact hl.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds
    ((tendsto_id (x := 𝓝 t)).const_sub h))

theorem Matches.boundary (p : A.Matches B h F) (q : B.Matches A h G) (hh : 0 ≤ h)
    (l : EndData A.toSide h B.toSide F G a b A.α)
    (r : EndData B.toSide h A.toSide G F c d B.α) (hc : A.central h B) :
    A.Boundary h B a b := by
  refine ⟨hc,l.tip_mem,l.horizon_mem,l.bounds,l.positive,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    apply tendsto_nhds_unique (opposite_time hh (l.corner_pos hh hi).1
      (fun x hx => (r.bounds x hx).1))
    refine (l.lapse _ hi).congr' ?_
    filter_upwards [avoid_near (A.toSide.poles h B.toSide) i] with x hx
    rw [q _ (mt Side.flip.mp hx)]
    rfl
  · exact fun ht => (l.time ht).congr' (p.test A.rowT A.rowT _)
  · exact fun ht => (l.mixed ht).congr' (p.test A.rowT A.rowF _)
  · exact fun ht => (l.angle ht).congr' (p.test A.rowF A.rowF _)
  · intro ht
    refine (l.period ht).congr' ?_
    filter_upwards [p.near A.tip] with x hx
    rw [hx]; rfl
  · refine l.mass.congr' ?_
    filter_upwards [p.high] with x hx
    rw [hx]; rfl
  · refine l.spin_free.congr' ?_
    filter_upwards [p.high] with x hx
    rw [hx]; rfl
  · refine l.spin_axis.congr' ?_
    filter_upwards [p.high] with x hx
    rw [hx]; rfl
  · refine l.axis.congr' ?_
    filter_upwards [p.high] with x hx
    rw [hx]; rfl

end Chain

variable {F G : ℝ → Mat} {A B : Side} {h u v w z : ℝ}

theorem EndData.parts {α γ : ℝ} (l : EndData A h B F G u v α) (r : EndData B h A G F w z γ)
    (hh : 0 ≤ h) (p : Expansion (A.poles h B) h A.offset F)
    (hm : MinorOrder (A.poles h B) h F) :
    ∃ d : Slots, ∀ (e : Slots) (a b : Angles), (d.join e A h a).Matches (e.join d B h b) h F := by
  obtain ⟨d,hd,hD,hR⟩ := p.slots l r hh hm
  refine ⟨d,fun e a b x hx => ?_⟩
  change x ∉ A.poles h B at hx
  rw [Slots.joined e A hd]
  ext i j
  rw [p.value x hx,hD]
  simp only [Slots.eval,Matrix.of_apply]
  congr 2
  exact sum_congr rfl fun a ha => by rw [hR a ha]

end TruthMines.Results.VacuumLens
