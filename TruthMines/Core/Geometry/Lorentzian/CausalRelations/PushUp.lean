module

public import TruthMines.Core.Geometry.Lorentzian.CausalRelations.ChronologicalOpen
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global push-up principle

The local strictly timelike approximations and global chronology openness
propagate through the whole compact parameter interval by an infimum
argument. The finiteness of the curve concatenations is the only
additional step; no global chart, causal spacetime hypothesis or compact
spacetime is used.

Kunzinger and Steinbauer, *Lorentzian Geometry*, Proposition 3.1.8.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff
namespace TruthMines.Core.Geometry.Lorentzian.TimeOrientation
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)

/-- Backward propagation of an open property on a whole compact parameter
interval from the local one-sided implication. -/
private theorem propagate_right {a b : ℝ} (ab : a ≤ b) (Q : ℝ → Prop)
    (op : ∀ t ∈ Icc a b, Q t → ∀ᶠ u in 𝓝 t, Q u)
    (near : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ u ∈ Icc a b,
      u ∈ Metric.ball t δ → t < u → Q u → Q t)
    (endQ : Q b) : Q a := by
  let A : Set ℝ := {t | t ∈ Icc a b ∧ Q t}
  have bA : b ∈ A := ⟨⟨ab,le_rfl⟩,endQ⟩
  have ne : A.Nonempty := ⟨b,bA⟩
  have lower : BddBelow A := ⟨a,fun _ ht => ht.1.1⟩
  let c := sInf A
  have ac : a ≤ c := le_csInf ne (fun _ ht => ht.1.1)
  have cb : c ≤ b := csInf_le lower bA
  have hc : c ∈ Icc a b := ⟨ac,cb⟩
  obtain ⟨δ,δp,loc⟩ := near c hc
  have clos : c ∈ closure A := csInf_mem_closure ne lower
  obtain ⟨u,ub,uA⟩ := mem_closure_iff_nhds.1 clos _ (Metric.ball_mem_nhds c δp)
  have cu : c ≤ u := csInf_le lower uA
  have cQ : Q c := by
    rcases cu.eq_or_lt with eq|lt
    · exact eq.symm ▸ uA.2
    · exact loc u uA.1 ub lt uA.2
  have eq : c = a := by
    by_contra! neq
    have ac' : a < c := lt_of_le_of_ne ac (Ne.symm neq)
    obtain ⟨ε,εp,sub⟩ := Metric.mem_nhds_iff.1 (op c hc cQ)
    let η := min (ε/2) ((c-a)/2)
    have ηp : 0 < η := lt_min (by positivity) (by linarith)
    let z := c-η
    have zc : z < c := by dsimp [z]; linarith
    have az : a ≤ z := by
      have h : η ≤ (c-a)/2 := min_le_right _ _
      dsimp [z]; linarith
    have zb : z ∈ Metric.ball c ε := by
      have h : η ≤ ε/2 := min_le_left _ _
      rw [Metric.mem_ball,Real.dist_eq]
      have diff : z-c = -η := by dsimp [z]; ring
      rw [diff,abs_neg,abs_of_pos ηp]
      linarith
    have zA : z ∈ A := ⟨⟨az,zc.le.trans cb⟩,sub zb⟩
    exact zc.not_ge (csInf_le lower zA)
  exact eq ▸ cQ

/-- Forward propagation is the same compact-interval argument with the
real parameter order reversed. -/
private theorem propagate_left {a b : ℝ} (ab : a ≤ b) (Q : ℝ → Prop)
    (op : ∀ t ∈ Icc a b, Q t → ∀ᶠ u in 𝓝 t, Q u)
    (near : ∀ t ∈ Icc a b, ∃ δ > 0, ∀ u ∈ Icc a b,
      u ∈ Metric.ball t δ → u < t → Q u → Q t)
    (startQ : Q a) : Q b := by
  let P : ℝ → Prop := fun t => Q (-t)
  have flip (t : ℝ) (ht : t ∈ Icc (-b) (-a)) : -t ∈ Icc a b :=
    ⟨by linarith [ht.2],by linarith [ht.1]⟩
  have hP : P (-b) := propagate_right (neg_le_neg ab) P
    (fun t ht hPt => continuousAt_neg.tendsto.eventually (op (-t) (flip t ht) hPt))
    (fun t ht => by
      obtain ⟨δ,δp,loc⟩ := near (-t) (flip t ht)
      refine ⟨δ,δp,?_⟩
      intro u hu ub tu hPu
      have ub' : -u ∈ Metric.ball (-t) δ := by
        rw [Metric.mem_ball,Real.dist_eq] at ub ⊢
        have eq : -u-(-t) = -(u-t) := by ring
        rwa [eq,abs_neg]
      exact loc (-u) (flip u hu) ub' (neg_lt_neg tu) hPu)
    (by simpa [P] using startQ)
  simpa [P] using hP

private theorem CausalPiece.push_up_right {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q r : M} (h : T.CausalPiece p q)
    (k : T.Chronological q r) : T.Chronological p r := by
  obtain ⟨c,hc⟩ := h
  let Q : ℝ → Prop := fun t => T.Chronological (c.curve t) r
  have hop (t : ℝ) (ht : t ∈ Icc c.start c.finish) (hQt : Q t) :
      ∀ᶠ u in 𝓝 t, Q u :=
    (c.smooth t ht).continuousAt.tendsto.eventually hQt.eventually_left
  have loc (t : ℝ) (ht : t ∈ Icc c.start c.finish) :
      ∃ δ > 0, ∀ u ∈ Icc c.start c.finish, u ∈ Metric.ball t δ → t < u → Q u → Q t := by
    obtain ⟨δ,δp,sub⟩ := CausalRelations.local_causal_approximation c hc ht
    refine ⟨δ,δp,?_⟩
    intro u hu ub tu hQu
    have close := (sub t ht u hu (Metric.mem_ball_self δp) ub tu).1
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.1 close _ hQu.eventually_left
    exact hz'.trans hz
  have last : Q c.finish := by dsimp [Q]; rw [c.finish_eq]; exact k
  have first := propagate_right c.ordered.le Q hop loc last
  simpa [Q,c.start_eq] using first

private theorem CausalPiece.push_up_left {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q r : M} (h : T.CausalPiece q r)
    (k : T.Chronological p q) : T.Chronological p r := by
  obtain ⟨c,hc⟩ := h
  let Q : ℝ → Prop := fun t => T.Chronological p (c.curve t)
  have hop (t : ℝ) (ht : t ∈ Icc c.start c.finish) (hQt : Q t) :
      ∀ᶠ u in 𝓝 t, Q u :=
    (c.smooth t ht).continuousAt.tendsto.eventually hQt.eventually_right
  have loc (t : ℝ) (ht : t ∈ Icc c.start c.finish) :
      ∃ δ > 0, ∀ u ∈ Icc c.start c.finish, u ∈ Metric.ball t δ → u < t → Q u → Q t := by
    obtain ⟨δ,δp,sub⟩ := CausalRelations.local_causal_approximation c hc ht
    refine ⟨δ,δp,?_⟩
    intro u hu ub ut hQu
    have close := (sub u hu t ht ub (Metric.mem_ball_self δp) ut).2
    obtain ⟨z,hz,hz'⟩ := mem_closure_iff_nhds.1 close _ hQu.eventually_right
    exact hz.trans hz'
  have first : Q c.start := by dsimp [Q]; rw [c.start_eq]; exact k
  have last := propagate_left c.ordered.le Q hop loc first
  simpa [Q,c.finish_eq] using last

/-- Push-up: causal precedence followed by chronology is chronology,
for arbitrary piecewise smooth causal and timelike curves. -/
theorem Causal.trans_chronological {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q r : M} (h : T.Causal p q) (k : T.Chronological q r) :
    T.Chronological p r := by
  induction h generalizing r with
  | refl => exact k
  | tail _ h ih => exact ih (h.push_up_right k)

/-- Push-up: chronology followed by causal precedence is chronology,
for arbitrary piecewise smooth causal and timelike curves. -/
theorem Chronological.trans_causal {G : LorentzianMetric I₀ M} {T : TimeOrientation G} {p q r : M} (h : T.Chronological p q) (k : T.Causal q r) :
    T.Chronological p r := by
  induction k with
  | refl => exact h
  | tail _ k ih => exact k.push_up_left ih

end TruthMines.Core.Geometry.Lorentzian.TimeOrientation
