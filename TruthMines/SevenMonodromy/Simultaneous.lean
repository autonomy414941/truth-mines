module

public import TruthMines.SevenMonodromy.Limit
public import TruthMines.SevenMonodromy.General
public import TruthMines.SevenMonodromy.Trace
public import TruthMines.SevenMonodromy.Comparison
public import TruthMines.SevenMonodromy.Eight
public import TruthMines.SevenMonodromy.Vertex
public import TruthMines.SevenMonodromy.Distinct
public import TruthMines.SevenMonodromy.FiniteOrbit
public import TruthMines.SevenMonodromy.RationalMotion

/-!
# A single period system with three marked polarizations at seven

The three marked period curves use exactly the same six rational
coordinates, the same holomorphic line, and the same five generators.
Their rational polarizations are related by two positive multipliers.
Both twisted systems lie outside all three indicated embedding loci.

The conclusion concerns marked lattice periods and their monodromy
on the upper half-plane. No algebraicity of a cycle is presumed.
-/

@[expose] public section


namespace TruthMines.SevenMonodromy

open Matrix
open scoped Matrix


noncomputable section

open Period Marked Polygon

/-- Four side identifications and the half-plane at the common vertex.
The developed directions are computed in the same six-coordinate action
as the periods, with sign changes for odd-length words. -/
def Folded : Prop :=
  (Sheet p₀ ∧ Sheet p₁ ∧ Sheet p₂ ∧ Sheet p₃) ∧
  (0 < area p₀ p₁ p₂ ∧ 0 < area p₁ p₂ p₃ ∧
    0 < area p₂ p₃ p₀ ∧ 0 < area p₃ p₀ p₁) ∧
  move local1 p₀ = embed α p₁ ∧ move local2 p₁ = embed α p₂ ∧
  move local3 p₂ = embed α p₃ ∧ move local4 p₃ = embed α p₀ ∧
  local1 * local2 * local3 * local4 = local0 ∧
  -(scalar ℝ local1 *ᵥ embed α p₂) = embed α b₁ ∧
  scalar ℝ (local1 * local2) *ᵥ embed α p₃ = embed α b₂ ∧
  -(scalar ℝ (local1 * local2 * local3) *ᵥ embed α p₀) = embed α b₃ ∧
  scalar ℝ (local1 * local2 * local3 * local4) *ᵥ embed α p₁ = embed α b₄ ∧
  ∀ x, ((∃ i, Sector i x) ↔ x 1 ≤ 0) ∧ ∀ i j, Interior i x → Interior j x → i = j

theorem folded : Folded :=
  ⟨vertices, convex, side1, side2, side3, side4, vertex_cycle,
    translate1, translate2, translate3, translate4, vertex_link⟩

/-- Marked K3 period data relative to one fixed hyperbolic plane.
Each matrix acts on the complement of that plane and is extended
by the identity there. -/
def Realizes (q : Sq 6) : Prop :=
  ∃ (b : Rect 20 6) (a₀ a₁ a₂ a₃ a₄ : Sq 20),
    Function.Injective b.mulVec ∧ bᵀ * k3 * b = q ∧
    LiftAt b local0 a₀ ∧ FiniteLift b local1 a₁ ∧ FiniteLift b local2 a₂ ∧
    FiniteLift b local3 a₃ ∧ FiniteLift b local4 a₄ ∧ a₁ * a₂ * a₃ * a₄ * a₀ = 1 ∧
    ConeAction b a₀ 1 ∧ FiniteCone b a₁ ∧ FiniteCone b a₂ ∧
    FiniteCone b a₃ ∧ FiniteCone b a₄ ∧
    (∀ z : ℂ, 0 < z.im →
      period b z ⬝ᵥ Marked.cast k3 *ᵥ period b z = 0 ∧
        ∃ c : ℝ, 0 < c ∧
          (fun i => star (period b z i)) ⬝ᵥ Marked.cast k3 *ᵥ period b z = (c : ℂ)) ∧
    (∀ (v : Fin 20 → ℤ) (S : Set ℂ), S.Infinite →
      (∀ z ∈ S, (fun j => (v j : ℂ)) ⬝ᵥ Marked.cast k3 *ᵥ period b z = 0) →
      v ᵥ* k3 ᵥ* b = 0)

theorem realizes {q : Sq 6} (hq : AdmitsLift q)
    (h : ∀ z : ℂ, 0 < z.im → PositiveIsotropic q (line z)) : Realizes q := by
  obtain ⟨b,a₀,a₁,a₂,a₃,a₄,hi,hg,e₀,e₁,e₂,e₃,e₄,hr⟩ := hq
  obtain ⟨t₀,t₁,t₂,t₃,t₄⟩ := cone_actions
  exact ⟨b,a₀,a₁,a₂,a₃,a₄,hi,hg,e₀,e₁,e₂,e₃,e₄,hr,
    cone_action e₀ t₀, finite_cone e₁ t₁, finite_cone e₂ t₂,
    finite_cone e₃ t₃, finite_cone e₄ t₄,
    fun z hz => positive hg z (h z hz), fun v _ => fixed_perpendicular b v⟩

/-- The two twists have the same ramification, with the same geometric
conditions at each cone. -/
def RamifiedPeriod (q : Sq 6) : Prop :=
  Realizes q ∧ Spin.Ramified q ∧ ¬ InSmall ℚ q ∧ ¬ InSmall ℚ_[7] q ∧
    (∀ d : ℤ, d = 1 ∨ d = 3 → ¬Witt.Fits ℚ d q ∧ ¬Witt.Fits ℚ_[7] d q)

theorem ramified_period (q : Sq 6) (h : q = atSeven ∨ q = otherSeven) :
    RamifiedPeriod q := by
  obtain ⟨hl,hr,h₇,hℚ⟩ := obstructed q h
  refine ⟨realizes hl ?_,hr,hℚ,h₇,fun _ hd => Witt.outside hd q h⟩
  intro z hz
  rcases h with rfl | rfl
  · exact (positive_line hz).2.1
  · exact (positive_line hz).2.2

theorem simultaneous :
    Folded ∧ Differentiable ℂ line ∧
    (∀ z w c : ℂ, line z = c • line w → c = 1 ∧ z = w) ∧
    (∀ A : Set ℂ, A.Countable → ∃ z : ℂ, 0 < z.im ∧ z ∉ A ∧ General z) ∧
    {z : ℂ | ¬ General z}.Countable ∧
    (∀ f : Module.End ℚ Six, Commutant f ↔ ∃! t : E, realMultiplication t = f) ∧
    (∀ x y : Six,
      pair untwisted x y = -QuadraticAlgebra.trace (ternary u (vector x) (vector y)) ∧
      pair atSeven x y = -QuadraticAlgebra.trace ((1+u) * ternary u (vector x) (vector y)) ∧
      pair otherSeven x y =
        -QuadraticAlgebra.trace (u*(1+u) * ternary u (vector x) (vector y))) ∧
    (∀ z : ℂ, ∀ x : Fin 6 → ℂ,
      (pair untwisted x (line z) = 0 ↔ pair atSeven x (line z) = 0) ∧
      (pair atSeven x (line z) = 0 ↔ pair otherSeven x (line z) = 0)) ∧
    (∀ S : Set Six, S.Finite → (∀ v ∈ S, action local0 v ∈ S) →
      (∀ v ∈ S, action local1 v ∈ S) → (∀ v ∈ S, action local2 v ∈ S) → ∀ v ∈ S, v = 0) ∧
    (∀ z : ℂ, General z → ∀ M, ¬IsometryAt atSeven otherSeven z M) ∧
    (∀ z w : ℂ, 0 < z.im → 0 < w.im → ∀ G : Set ℂ, IsOpen G → w ∈ G →
      ∃ (M : RatMat) (t c : ℂ), SimultaneousIsometry M ∧ 0 < t.im ∧ t ∈ G ∧
        c ≠ 0 ∧ extend M *ᵥ line z = c • line t) ∧
    Realizes untwisted ∧ InSmall ℚ untwisted ∧
    RamifiedPeriod atSeven ∧ RamifiedPeriod otherSeven := by
  obtain ⟨hl,hs,_⟩ := integral_comparison
  exact ⟨folded, holomorphic, fun _ _ _ => projective_injective, fun _ => exists_general,
    countable_bad, endomorphism_field, fun x y => ⟨trace_untwisted x y,trace_first x y,
      trace_second x y⟩, fun z x => equal_filtrations x z,
    fun _ => no_finite_orbit, fun _ => distinct, fun _ _ hz hw _ => dense_isometries hz hw,
    realizes hl (fun _ hz => (positive_line hz).1), hs, ramified_period _ (Or.inl rfl),
    ramified_period _ (Or.inr rfl)⟩

end

end TruthMines.SevenMonodromy
