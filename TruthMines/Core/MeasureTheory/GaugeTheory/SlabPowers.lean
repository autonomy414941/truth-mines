module

public import TruthMines.Core.MeasureTheory.GaugeTheory.WilsonSlabExit

/-!
# Slabs of any positive integer thickness

Continuous symmetric kernels on compact spaces give a two-slab
representation on the product of the original endpoint spaces. No
operator spectral theorem is needed for the sewing identity.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace TruthMines.Core.MeasureTheory.GaugeTheory.SlabPowers

open _root_.MeasureTheory MidbandAffinity SlabContrast WilsonSlabExit

variable {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsProbabilityMeasure μ]

private theorem good {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    {ν : Measure Y} [IsFiniteMeasure ν] {f : Y → ℝ} (h : Continuous f) :
    Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Composition in the endpoint space. -/
def join (F G : C(X × X, ℝ)) : C(X × X, ℝ) :=
  ⟨fun z => ∫ u, F (z.1,u) * G (u,z.2) ∂μ, by
    have h := continuous_parametric_integral_of_continuous (μ := μ)
      (f := fun (z : X × X) u => F (z.1,u) * G (u,z.2))
      (by unfold Function.uncurry; fun_prop) isCompact_univ
    simpa using h⟩

theorem join_apply (F G : C(X × X, ℝ)) (x y : X) :
    join μ F G (x,y) = ∫ u, F (x,u) * G (u,y) ∂μ := rfl

theorem assoc (F G H : C(X × X, ℝ)) :
    join μ (join μ F G) H = join μ F (join μ G H) := by
  ext ⟨x,y⟩
  have h : Integrable (Function.uncurry fun u v => F (x,v)*G (v,u)*H (u,y))
      (μ.prod μ) := good (by unfold Function.uncurry; fun_prop)
  simp only [join_apply, ← integral_mul_const, ← integral_const_mul]
  rw [integral_integral_swap h]
  simp only [mul_assoc]

/-- The index counts internal layers. A width-one slab has index zero. -/
def slab (K : C(X × X, ℝ)) : ℕ → C(X × X, ℝ)
  | 0 => K
  | n+1 => join μ K (slab K n)

variable (K : C(X × X, ℝ))

theorem concat (n m : ℕ) :
    join μ (slab μ K n) (slab μ K m) = slab μ K (m+n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [slab, assoc, ih]; rfl

theorem square (n : ℕ) :
    join μ (slab μ K n) (slab μ K n) = slab μ K (2*n+1) := by
  rw [concat, two_mul]

variable {K}

theorem symmetric (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ) (x y : X) :
    slab μ K n (x,y) = slab μ K n (y,x) := by
  induction n generalizing x y with
  | zero => exact hs x y
  | succ n ih =>
    have h : join μ (slab μ K n) K = slab μ K (n+1) := by
      have e := concat μ K n 0
      rw [zero_add] at e
      exact e
    conv => rhs; rw [← h]
    rw [slab, join_apply, join_apply]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u => by dsimp only; rw [hs x u, ih u y, mul_comm])

theorem positive (hp : ∀ z, 0 < K z) (n : ℕ) (z : X × X) :
    0 < slab μ K n z := by
  induction n generalizing z with
  | zero => exact hp z
  | succ n ih =>
    rcases z with ⟨x,y⟩
    rw [slab, join_apply]
    have h (u : X) := mul_pos (hp (x,u)) (ih (u,y))
    rw [integral_pos_iff_support_of_nonneg (fun u => (h u).le) (good (by fun_prop))]
    have e : Function.support (fun u => K (x,u)*slab μ K n (u,y)) = Set.univ :=
      Set.eq_univ_of_forall fun u => (h u).ne'
    simp [e]

/-- Integrate a cycle after collapsing all but the basepoint. -/
def loop (K : C(X × X, ℝ)) (n : ℕ) := ∫ x, slab μ K n (x,x) ∂μ

theorem loop_sq (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ) :
    (∫ z, short (slab μ K n) (slab μ K n) z ∂μ.prod μ) = loop μ K (2*n+1) := by
  rw [loop, ← square, integral_prod _ (good (by unfold short; fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  rw [join_apply]
  exact integral_congr_ae (Filter.Eventually.of_forall fun y => by
    dsimp only [short]
    rw [symmetric μ hs n y x])

omit [T2Space X] in
theorem sewn_int (F : C(X × X, ℝ)) :
    Integrable (sewn F F) ((μ.prod μ).prod (μ.prod μ)) :=
  good (show Continuous (fun z : (X × X) × (X × X) =>
      F z.1 * F z.2 * (F (z.2.1,z.1.2) * F (z.1.1,z.2.2))) from by fun_prop)

/-- Pass from a four-cycle to a square of an integrated slab. -/
theorem sewn_join (hs : ∀ x y, K (x,y) = K (y,x)) :
    (∫ z, sewn K K z ∂(μ.prod μ).prod (μ.prod μ)) =
      ∫ z, short (join μ K K) (join μ K K) z ∂μ.prod μ := by
  let G := fun z : X × ((X × X) × X) =>
    (K (z.1,z.2.1.1) * K (z.2.1.1,z.2.2)) * (K (z.1,z.2.1.2) * K (z.2.1.2,z.2.2))
  have hg : Integrable G (μ.prod ((μ.prod μ).prod μ)) := good (by unfold G; fun_prop)
  have eq : sewn K K = G ∘ groupBands := by
    funext z
    change K z.1 * K z.2 * (K (z.2.1,z.1.2) * K (z.1.1,z.2.2)) =
      (K (z.1.2,z.1.1) * K (z.1.1,z.2.2)) * (K (z.1.2,z.2.1) * K (z.2.1,z.2.2))
    rw [hs z.1.2 z.1.1, hs z.1.2 z.2.1]
    simp only [Prod.mk.eta]
    ring
  rw [eq, Function.comp_def, (preserve_groupBands (μ := μ) (ν := μ)).integral_comp' G,
    integral_prod _ hg, integral_prod _ (good (by unfold short; fun_prop))]
  apply integral_congr_ae
  filter_upwards with x
  have hf : Integrable (fun p : (X × X) × X => G (x,p)) ((μ.prod μ).prod μ) :=
    good (by unfold G; fun_prop)
  rw [integral_prod_symm _ hf]
  apply integral_congr_ae
  filter_upwards with y
  unfold short
  rw [join_apply, ← integral_prod_mul]

theorem endLaw {Q : Pair} (hp : ∀ z, 0 < K z) (hs : ∀ x y, K (x,y) = K (y,x)) (n : ℕ)
    (h₁ : loop μ K (2*n+1) = Q.small)
    (h₂ : loop μ K (2*(2*n+1)+1) = Q.big) :
    EndLaw μ μ Q (slab μ K n) (slab μ K n) := by
  have hm := (slab μ K n).continuous.measurable
  have hn := fun z => (positive μ hp n z).le
  refine ⟨hm, hm, hn, hn, ⟨good (by unfold short; fun_prop), (loop_sq μ hs n).trans h₁⟩,
    sewn_int μ _, ?_⟩
  rw [sewn_join μ (symmetric μ hs n), square, loop_sq μ hs, h₂]

end TruthMines.Core.MeasureTheory.GaugeTheory.SlabPowers
