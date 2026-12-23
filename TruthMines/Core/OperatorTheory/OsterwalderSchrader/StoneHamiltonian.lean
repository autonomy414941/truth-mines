module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneDynamics
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneUniqueness
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Topology.MetricSpace.Antilipschitz

/-!
# The bounded resolvent of any nonnegative self-adjoint Hilbert operator

The positive spectral half-line is not a hypothesis about an existing bounded
resolvent. We construct that resolvent on the whole Hilbert space from the original
partial operator. The sum map from the closed graph is bounded below, and its
orthogonal cokernel would give a negative-energy eigenvector.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The graph-coordinate sum, defined on the actual graph equipped with the product norm. -/
def graphSum (A : H →ₗ.[ℂ] H) : A.graph →L[ℂ] H :=
  ((ContinuousLinearMap.fst ℂ H H) + ContinuousLinearMap.snd ℂ H H).comp A.graph.subtypeL

omit [CompleteSpace H] in
theorem graph_nonneg (A : H →ₗ.[ℂ] H)
    (hp : ∀ x : A.domain, 0 ≤ (inner ℂ (x:H) (A x)).re) (p : A.graph) :
    0 ≤ (inner ℂ p.val.1 p.val.2).re := by
  obtain ⟨u,hu,hv⟩ := A.mem_graph_iff.mp p.property
  simpa only [← hu, ← hv] using hp u

omit [CompleteSpace H] in
theorem graphSum_bound (A : H →ₗ.[ℂ] H)
    (hp : ∀ x : A.domain, 0 ≤ (inner ℂ (x:H) (A x)).re) (p : A.graph) :
    ‖p‖ ≤ ‖graphSum A p‖ := by
  change max ‖p.val.1‖ ‖p.val.2‖ ≤ ‖p.val.1 + p.val.2‖
  have h := norm_add_sq (𝕜 := ℂ) p.val.1 p.val.2
  have hpos := graph_nonneg A hp p
  change ‖p.val.1 + p.val.2‖ ^ 2 =
    ‖p.val.1‖ ^ 2 + 2 * (inner ℂ p.val.1 p.val.2).re + ‖p.val.2‖ ^ 2 at h
  apply max_le <;> apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <;>
    nlinarith [sq_nonneg ‖p.val.1‖, sq_nonneg ‖p.val.2‖]

omit [CompleteSpace H] in
theorem graphSum_antilipschitz (A : H →ₗ.[ℂ] H)
    (hp : ∀ x : A.domain, 0 ≤ (inner ℂ (x:H) (A x)).re) :
    AntilipschitzWith 1 (graphSum A) := by
  apply AntilipschitzWith.of_le_mul_dist
  intro x y
  simpa only [NNReal.coe_one, one_mul, dist_eq_norm, map_sub] using graphSum_bound A hp (x-y)

theorem graphSum_orthogonal (A : H →ₗ.[ℂ] H) (ha : IsSelfAdjoint A)
    (hp : ∀ x : A.domain, 0 ≤ (inner ℂ (x:H) (A x)).re) :
    (graphSum A).rangeᗮ = ⊥ := by
  apply le_bot_iff.mp
  intro y hy
  change y = 0
  have he : ∀ x : A.domain, inner ℂ (-y) (x:H) = inner ℂ y (A x) := by
    intro x
    let p : A.graph := ⟨((x:H),A x), A.mem_graph_iff.mpr ⟨x,rfl,rfl⟩⟩
    have e := hy (graphSum A p) ⟨p,rfl⟩
    change inner ℂ ((x:H) + A x) y = 0 at e
    have es : inner ℂ y ((x:H) + A x) = 0 := inner_eq_zero_symm.mp e
    rw [inner_add_right] at es
    rw [inner_neg_left]
    exact neg_eq_iff_add_eq_zero.mpr (by simpa [add_comm] using es)
  have hmem : y ∈ A.adjoint.domain := LinearPMap.mem_adjoint_domain_of_exists y ⟨-y,he⟩
  have val : A.adjoint ⟨y,hmem⟩ = -y := LinearPMap.adjoint_apply_eq ha.dense_domain _ he
  have gr : (y,-y) ∈ A.adjoint.graph :=
    A.adjoint.mem_graph_iff.mpr ⟨⟨y,hmem⟩,rfl,val⟩
  have iadj : A.adjoint = A := ha
  have memA : (y,-y) ∈ A.graph := by simpa only [iadj] using gr
  have h := graph_nonneg A hp ⟨(y,-y),memA⟩
  change 0 ≤ (inner ℂ y (-y)).re at h
  rw [inner_neg_right,Complex.neg_re] at h
  have hs : (inner ℂ y y).re = ‖y‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) y
  rw [hs] at h
  exact norm_eq_zero.mp (by nlinarith [norm_nonneg y])

theorem graphSum_bijective (A : H →ₗ.[ℂ] H) (ha : IsSelfAdjoint A)
    (hp : ∀ x : A.domain, 0 ≤ (inner ℂ (x:H) (A x)).re) :
    Function.Bijective (graphSum A) := by
  have closedGraph : IsClosed (A.graph : Set (H × H)) := ha.isClosed
  let : CompleteSpace A.graph := closedGraph.completeSpace_coe
  have anti := graphSum_antilipschitz A hp
  refine ⟨anti.injective, LinearMap.range_eq_top.mp ?_⟩
  have closed : IsClosed ((graphSum A).range : Set H) := anti.isClosed_range (graphSum A).uniformContinuous
  have dense : Dense ((graphSum A).range : Set H) :=
    Submodule.dense_iff_topologicalClosure_eq_top.mpr (by
      rw [← Submodule.orthogonal_orthogonal_eq_closure, graphSum_orthogonal A ha hp,
        Submodule.bot_orthogonal_eq_top])
  exact SetLike.coe_injective (by simpa [closed.closure_eq] using dense.closure_eq)

/-- The resolvent exists and is a positive injection of norm at most one. Its inverse
is identified on the exact unbounded graph, rather than on a convenient proper core. -/
theorem exists_positive_resolvent (A : H →ₗ.[ℂ] H) (ha : IsSelfAdjoint A)
    (hp : ∀ x : A.domain, 0 ≤ (inner ℂ (x:H) (A x)).re) :
    ∃ R : H →L[ℂ] H, R.IsPositive ∧ ‖R‖ ≤ 1 ∧ Function.Injective R ∧
      ∀ y z : H, R (y+z) = y ↔ (y,z) ∈ A.graph := by
  have closedGraph : IsClosed (A.graph : Set (H × H)) := ha.isClosed
  let : CompleteSpace A.graph := closedGraph.completeSpace_coe
  have bij := graphSum_bijective A ha hp
  let e := ContinuousLinearEquiv.ofBijective (graphSum A) (LinearMap.ker_eq_bot.mpr bij.1)
    (LinearMap.range_eq_top.mpr bij.2)
  let R := (ContinuousLinearMap.fst ℂ H H).comp (A.graph.subtypeL.comp e.symm.toContinuousLinearMap)
  have re (p : A.graph) : R (e p) = p.val.1 := by change (e.symm (e p)).val.1 = _; rw [e.symm_apply_apply]
  have ee (p : A.graph) : e p = p.val.1 + p.val.2 := rfl
  have form : A.IsFormalAdjoint A := by
    have sa : A.adjoint = A := ha
    simpa only [sa] using A.adjoint_isFormalAdjoint ha.dense_domain
  have graphSym (p q : A.graph) : inner ℂ p.val.2 q.val.1 = inner ℂ p.val.1 q.val.2 := by
    obtain ⟨x,hx,hx'⟩ := A.mem_graph_iff.mp p.property
    obtain ⟨y,hy,hy'⟩ := A.mem_graph_iff.mp q.property
    simpa only [← hx, ← hx', ← hy, ← hy'] using form x y
  refine ⟨R,⟨?_,?_⟩,?_,?_,?_⟩
  · intro x y
    obtain ⟨p,rfl⟩ := e.surjective x
    obtain ⟨q,rfl⟩ := e.surjective y
    change inner ℂ (R (e p)) (e q) = inner ℂ (e p) (R (e q))
    rw [re,re,ee,ee,inner_add_left,inner_add_right,graphSym]
  · intro x
    obtain ⟨p,rfl⟩ := e.surjective x
    change 0 ≤ (inner ℂ (R (e p)) (e p)).re
    rw [re,ee,inner_add_right,Complex.add_re]
    have h := graph_nonneg A hp p
    have hs : (inner ℂ p.val.1 p.val.1).re = ‖p.val.1‖ ^ 2 :=
      inner_self_eq_norm_sq (𝕜 := ℂ) _
    rw [hs]
    exact add_nonneg (sq_nonneg _) h
  · apply R.opNorm_le_bound zero_le_one
    intro x
    obtain ⟨p,rfl⟩ := e.surjective x
    rw [re,one_mul]
    exact le_trans (le_max_left _ _) (graphSum_bound A hp p)
  · intro x y h
    obtain ⟨p,rfl⟩ := e.surjective x
    obtain ⟨q,rfl⟩ := e.surjective y
    rw [re,re] at h
    obtain ⟨a,ha₁,ha₂⟩ := A.mem_graph_iff.mp p.property
    obtain ⟨b,hb₁,hb₂⟩ := A.mem_graph_iff.mp q.property
    have ab : a = b := Subtype.ext (ha₁.trans (h.trans hb₁.symm))
    exact congrArg e (Subtype.ext (Prod.ext h (ha₂.symm.trans ((congrArg A ab).trans hb₂))))
  · intro y z
    constructor
    · intro h
      let p := e.symm (y+z)
      have h1 : p.val.1 = y := h
      have e1 : p.val.1 + p.val.2 = y+z := (ee p).symm.trans (e.apply_symm_apply _)
      have h2 : p.val.2 = z := by rw [h1] at e1; exact add_left_cancel e1
      have same : p.val = (y,z) := Prod.ext h1 h2
      exact same ▸ p.property
    · intro h
      let p : A.graph := ⟨(y,z),h⟩
      exact re p

/-- Forward Stone evolution for every nonnegative self-adjoint partial Hilbert operator
with its *given maximal domain*. In particular the group preserves the whole graph, and
the derivative exists if and only if the vector belongs to that domain. -/
theorem nonnegative_selfAdjoint_stone (A : H →ₗ.[ℂ] H) (ha : IsSelfAdjoint A)
    (hp : ∀ x : A.domain, 0 ≤ (inner ℂ (x:H) (A x)).re) :
    HasHamiltonianDynamics A := by
  obtain ⟨R,hR,hn,hi,gr⟩ := exists_positive_resolvent A ha hp
  obtain ⟨U,hc,hd,hg⟩ := resolvent_stone_generator R hR hn hi
  have hu : IsHamiltonianDynamics A U := ⟨hc,fun y z => (hd y z).trans (gr y z),
    fun t y z => (gr y z).symm.trans ((hg t y z).trans (gr _ _))⟩
  refine ⟨U,hu,?_⟩
  intro W hW
  exact equal_of_same_hamiltonian A ha W U hW.2.1 hu.2.1

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.StoneEvolution
