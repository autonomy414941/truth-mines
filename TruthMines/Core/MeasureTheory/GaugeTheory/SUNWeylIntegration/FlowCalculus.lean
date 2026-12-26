module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.MeasureTheory.Group.Integral

/-! # Differentiation along compact-group motions

The first and second derivatives are actual real-parameter derivatives.
Haar invariance and differentiation under the compact integral give
zero average for each continuous flow derivative. These facts apply
to both the special unitary group and its diagonal subgroup.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open MeasureTheory Filter Set Finset
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- A continuous derivative along right translation by the curve γ.
In the two applications γ is an actual one-parameter subgroup. -/
def Along (γ : ℝ → G) (f d : C(G, ℂ)) : Prop :=
  ∀ g t, HasDerivAt (fun s => f (g * γ s)) (d (g * γ t)) t

namespace Along

variable {γ : ℝ → G} {f f' d d' : C(G, ℂ)}

theorem const (c : ℂ) : Along γ (ContinuousMap.const G c) 0 :=
  fun _ _ => hasDerivAt_const _ _

theorem zero : Along γ (0 : C(G, ℂ)) 0 := const 0

theorem add (h : Along γ f d) (h' : Along γ f' d') :
    Along γ (f+f') (d+d') := fun g t => (h g t).add (h' g t)

theorem smul (c : ℂ) (h : Along γ f d) : Along γ (c • f) (c • d) :=
  fun g t => (h g t).const_mul c

theorem mul (h : Along γ f d) (h' : Along γ f' d') :
    Along γ (f*f') (d*f'+f*d') := fun g t => (h g t).mul (h' g t)

theorem star (h : Along γ f d) : Along γ (star f) (star d) :=
  fun g t => (h g t).star

theorem finsetSum {ι : Type*} (s : Finset ι) (F D : ι → C(G,ℂ))
    (h : ∀ i ∈ s, Along γ (F i) (D i)) :
    Along γ (∑ i ∈ s, F i) (∑ i ∈ s, D i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem unique (h0 : γ 0 = 1) (h : Along γ f d) (h' : Along γ f d') : d = d' := by
  ext g
  simpa only [h0,mul_one] using (h g 0).unique (h' g 0)

variable [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The integral of an actual continuous derivative of a compact-group
translate vanishes under a right-invariant probability Haar measure. -/
theorem integral_zero (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (hγ : Continuous γ) (h0 : γ 0 = 1) (h : Along γ f d) :
    (∫ g, d g ∂μ) = 0 := by
  let F (s : ℝ) (g : G) := f (g * γ s)
  let D (s : ℝ) (g : G) := d (g * γ s)
  have hF (s : ℝ) : Continuous (F s) := f.continuous.comp (continuous_id.mul continuous_const)
  have hD : Continuous (fun p : ℝ × G => D p.1 p.2) :=
    d.continuous.comp (continuous_snd.mul (hγ.comp continuous_fst))
  have hcpt := (isCompact_closedBall (0 : ℝ) 1).prod
    (isCompact_univ : IsCompact (Set.univ : Set G))
  obtain ⟨C,hC⟩ := hcpt.exists_bound_of_continuousOn hD.continuousOn
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := μ) (F := F) (F' := D) (s := Metric.ball 0 1) (bound := fun _ => C)
      (Metric.ball_mem_nhds 0 zero_lt_one)
      (Eventually.of_forall fun t => (hF t).aestronglyMeasurable)
      ((hF 0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall fun g t ht => hC (t,g) ⟨Metric.ball_subset_closedBall ht,mem_univ g⟩)
      (integrable_const C)
      (Eventually.of_forall fun g t _ => h g t)).2
  have heq (s : ℝ) : (∫ g, F s g ∂μ) = ∫ g, f g ∂μ :=
    integral_mul_right_eq_self (μ := μ) (fun g : G => f g) _
  simp_rw [heq] at hder
  have hh := hder.unique (hasDerivAt_const (0 : ℝ) (∫ g, f g ∂μ))
  simpa only [D,h0,mul_one] using hh

end Along

variable {A : Type*} (γ : A → ℝ → G)

/-- The actual subspace of functions admitting two continuous derivatives
along each of the designated group motions. -/
def flowC2 : Submodule ℂ C(G,ℂ) where
  carrier := {f | ∀ a, ∃ d e, Along (γ a) f d ∧ Along (γ a) d e}
  zero_mem' := fun a => ⟨0,0,Along.zero,Along.zero⟩
  add_mem' := by
    intro f g hf hg a
    obtain ⟨d,e,h1,h2⟩ := hf a
    obtain ⟨d',e',h1',h2'⟩ := hg a
    exact ⟨d+d',e+e',h1.add h1',h2.add h2'⟩
  smul_mem' := by
    intro c f hf a
    obtain ⟨d,e,h1,h2⟩ := hf a
    exact ⟨c • d,c • e,h1.smul c,h2.smul c⟩

def firstAlong (f : flowC2 γ) (a : A) : C(G,ℂ) :=
  Classical.choose (f.prop a)

def secondAlong (f : flowC2 γ) (a : A) : C(G,ℂ) :=
  Classical.choose (Classical.choose_spec (f.prop a))

theorem firstAlong_spec (f : flowC2 γ) (a : A) :
    Along (γ a) f.val (firstAlong γ f a) :=
  (Classical.choose_spec (Classical.choose_spec (f.prop a))).1

theorem secondAlong_spec (f : flowC2 γ) (a : A) :
    Along (γ a) (firstAlong γ f a) (secondAlong γ f a) :=
  (Classical.choose_spec (Classical.choose_spec (f.prop a))).2

theorem firstAlong_eq (h0 : ∀ a, γ a 0 = 1) (f : flowC2 γ) (a : A) {d : C(G,ℂ)}
    (h : Along (γ a) f.val d) : firstAlong γ f a = d :=
  Along.unique (h0 a) (firstAlong_spec γ f a) h

theorem secondAlong_eq (h0 : ∀ a, γ a 0 = 1) (f : flowC2 γ) (a : A) {d e : C(G,ℂ)}
    (h : Along (γ a) f.val d) (h' : Along (γ a) d e) : secondAlong γ f a = e := by
  have hh := secondAlong_spec γ f a
  rw [firstAlong_eq γ h0 f a h] at hh
  exact hh.unique (h0 a) h'

/-- The sum of the actual second derivatives, as a linear operator. -/
def flowLaplace [Fintype A] (h0 : ∀ a, γ a 0 = 1) : flowC2 γ →ₗ[ℂ] C(G,ℂ) where
  toFun f := ∑ a, secondAlong γ f a
  map_add' f g := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a _
    exact secondAlong_eq γ h0 (f+g) a
      ((firstAlong_spec γ f a).add (firstAlong_spec γ g a))
      ((secondAlong_spec γ f a).add (secondAlong_spec γ g a))
  map_smul' c f := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro a _
    exact secondAlong_eq γ h0 (c • f) a
      ((firstAlong_spec γ f a).smul c) ((secondAlong_spec γ f a).smul c)

theorem integral_flowLaplace_zero [Fintype A]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (hγ : ∀ a, Continuous (γ a)) (h0 : ∀ a, γ a 0 = 1) (f : flowC2 γ) :
    (∫ g, flowLaplace γ h0 f g ∂μ) = 0 := by
  change (∫ g, (∑ a, secondAlong γ f a) g ∂μ) = 0
  simp only [ContinuousMap.sum_apply]
  rw [integral_finsetSum]
  · simp only [Along.integral_zero μ (hγ _) (h0 _) (secondAlong_spec γ f _), Finset.sum_const_zero]
  · intro a _
    exact (secondAlong γ f a).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
