module

public import TruthMines.Core.Geometry.Lorentzian.CauchyTime.DistanceTime
public import Mathlib.Topology.Order.IntermediateValue

/-! # The time has full real range

Successive genuine chronological successors can escape the causal
pasts of the enumerated dense events, one at a time, without ever
returning. The corresponding past sequence is dual. The distance
sums then give arbitrarily large and small times in the actual causal
future and past of each event. The intermediate value theorem along
a native causal chain supplies every intervening time.
-/

@[expose] public noncomputable section
open Set Filter
open scoped Topology Manifold ContDiff ENNReal
namespace TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
variable {G : LorentzianMetric 𝓘(ℝ,E) M} {T : TimeOrientation G}
variable (strong : T.StronglyCausal)
variable (compact : ∀ p q : M, IsCompact (T.causalDiamond p q))
variable {u : ℕ → M} (dense : DenseRange u)
include strong compact dense

omit compact dense in
/-- Chronological neighbors of every event can be chosen outside the
causal past of a fixed event; push-up preserves the desired direction. -/
theorem exists_chronological_future_escape (p q : M) :
    ∃ z, T.Chronological p z ∧ ¬ T.Causal z q := by
  have future (x : M) : ∃ z, T.Chronological x z := by
    obtain ⟨z,_,hz⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological x).1 univ Filter.univ_mem
    exact ⟨z,hz⟩
  by_cases h : T.Causal p q
  · obtain ⟨z,hz⟩ := future q
    refine ⟨z,h.trans_chronological hz,?_⟩
    intro back
    exact stronglyCausal_chronological_ne strong hz
      (stronglyCausal_antisymm strong hz.causal back)
  · obtain ⟨z,hz⟩ := future p
    exact ⟨z,hz,fun back => h (hz.causal.trans back)⟩

omit compact dense in
/-- The corresponding chronological past escape. -/
theorem exists_chronological_past_escape (p q : M) :
    ∃ z, T.Chronological z p ∧ ¬ T.Causal q z := by
  have past (x : M) : ∃ z, T.Chronological z x := by
    obtain ⟨z,_,hz⟩ := mem_closure_iff_nhds.1 (T.self_mem_closure_chronological x).2 univ Filter.univ_mem
    exact ⟨z,hz⟩
  by_cases h : T.Causal q p
  · obtain ⟨z,hz⟩ := past q
    refine ⟨z,hz.trans_causal h,?_⟩
    intro back
    exact stronglyCausal_chronological_ne strong hz
      (stronglyCausal_antisymm strong hz.causal back)
  · obtain ⟨z,hz⟩ := past p
    exact ⟨z,hz,fun back => h (back.trans hz.causal)⟩

theorem distanceTime_unbounded_future (p : M) (b : ℝ) :
    ∃ q, T.Causal p q ∧ b < distanceTime T u q := by
  choose next spec using fun (n : ℕ) (x : M) => exists_chronological_future_escape strong x (u n)
  let γ : ℕ → M := Nat.rec p (fun n x => next n x)
  have mono (n m : ℕ) (h : n ≤ m) : T.Causal (γ n) (γ m) := by
    induction m,h using Nat.le_induction with
    | base => exact Relation.ReflTransGen.refl
    | succ m hm ih => exact ih.trans (spec m (γ m)).1.causal
  have escape (n : ℕ) : ∀ᶠ m in atTop, ¬ T.Causal (γ m) (u n) := by
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    exact fun h => (spec n (γ n)).2 ((mono (n+1) m hm).trans h)
  have vanish := futureDistanceMass_tendsto_zero (T := T) (u := u) escape
  have above : ∀ᶠ n in atTop, T.Causal p (γ n) := Eventually.of_forall fun n => mono 0 n (Nat.zero_le n)
  have lim := distanceTime_tendsto_atTop strong compact dense above vanish
  obtain ⟨n,hn⟩ := (tendsto_atTop.1 lim (b+1)).exists
  exact ⟨γ n,mono 0 n (Nat.zero_le n),by linarith⟩

theorem distanceTime_unbounded_past (p : M) (b : ℝ) :
    ∃ q, T.Causal q p ∧ distanceTime T u q < b := by
  choose next spec using fun (n : ℕ) (x : M) => exists_chronological_past_escape strong x (u n)
  let γ : ℕ → M := Nat.rec p (fun n x => next n x)
  have mono (n m : ℕ) (h : n ≤ m) : T.Causal (γ m) (γ n) := by
    induction m,h using Nat.le_induction with
    | base => exact Relation.ReflTransGen.refl
    | succ m hm ih => exact (spec m (γ m)).1.causal.trans ih
  have escape (n : ℕ) : ∀ᶠ m in atTop, ¬ T.Causal (u n) (γ m) := by
    filter_upwards [eventually_ge_atTop (n+1)] with m hm
    exact fun h => (spec n (γ n)).2 (h.trans (mono (n+1) m hm))
  have vanish := pastDistanceMass_tendsto_zero (T := T) (u := u) escape
  have below : ∀ᶠ n in atTop, T.Causal (γ n) p := Eventually.of_forall fun n => mono 0 n (Nat.zero_le n)
  have lim := distanceTime_tendsto_atBot strong compact dense below vanish
  obtain ⟨n,hn⟩ := (tendsto_atBot.1 lim (b-1)).exists
  exact ⟨γ n,mono 0 n (Nat.zero_le n),by linarith⟩

omit strong compact dense [CompleteSpace E] [FiniteDimensional ℝ E] [T2Space M] in
/-- Every intervening value of a continuous function is attained along
a genuinely witnessed finite ambient causal chain. -/
theorem causal_intermediate_value {f : M → ℝ} (cf : Continuous f)
    {p q : M} (h : T.Causal p q) {b : ℝ} (hp : f p ≤ b) (hq : b ≤ f q) :
    ∃ x, f x = b := by
  obtain ⟨P⟩ := TimeOrientation.causalWithin_iff_nonempty_chain.mp
    ((TimeOrientation.causalWithin_univ_iff T).2 h)
  induction P with
  | nil _ => exact ⟨p,le_antisymm hp hq⟩
  | @snoc r q prev c hc hi ih =>
    by_cases hr : b ≤ f r
    · exact ih prev.ambient_causal hr
    · have cg : ContinuousOn (f ∘ c.curve) (Icc c.start c.finish) :=
        cf.continuousOn.comp (fun t ht => (c.smooth t ht).continuousAt.continuousWithinAt)
          (fun _ _ => mem_univ _)
      have a : b ∈ Icc ((f ∘ c.curve) c.start) ((f ∘ c.curve) c.finish) := by
        change f (c.curve c.start) ≤ b ∧ b ≤ f (c.curve c.finish)
        rw [c.start_eq,c.finish_eq]
        exact ⟨(lt_of_not_ge hr).le,hq⟩
      obtain ⟨t,_,ht⟩ := intermediate_value_Icc c.ordered.le cg a
      exact ⟨c.curve t,ht⟩

theorem distanceTime_surjective [Nonempty M] : Function.Surjective (distanceTime T u) := by
  intro b
  let p : M := Classical.choice inferInstance
  obtain ⟨r,hr,hlo⟩ := distanceTime_unbounded_past strong compact dense p b
  obtain ⟨q,hq,hhi⟩ := distanceTime_unbounded_future strong compact dense p b
  exact causal_intermediate_value (distanceTime_continuous strong compact dense)
    (hr.trans hq) hlo.le hhi.le

end TruthMines.Core.Geometry.Lorentzian.GeodesicExponential
