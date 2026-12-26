module

public import TruthMines.Results.VacuumSimilarityRigidity.FiniteProfile

/-! # C¹ rescaled metric convergence forces strong convergence of the actual connection -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle Filter MeasureTheory
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.ManifoldDivergence
namespace TruthMines.Results.VacuumSimilarityRigidity
local notation "I₄" => 𝓘(ℝ, V)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace V M] [IsManifold I₄ ∞ M]
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
local notation "Conn" => CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)
open scoped Matrix
variable {g : LorentzianMetric I₄ M}
  {D : CovariantDerivative I₄ V (TangentSpace I₄ : M → Type _)}
  (hc : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0)
  (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn V ∞ D.toFun U)
  {e : ℕ → OpenPartialHomeomorph M V}
  (he : ∀ n, e n ∈ IsManifold.maximalAtlas I₄ ∞ M) (cov : ∀ n, patch ⊆ (e n).target)
  {H : MetricArray} (hH : Profile H)

include he cov hc ht hH in
theorem uniform_coefficients (lim : MetricLimit g e H) (a i b : Fin 4) :
    TendstoUniformlyOn (fun n => coefficients D (e n) a i b)
      (modelSymbols H a i b) atTop patch := by
  obtain ⟨w,hw,jet⟩ := lim
  apply (uniform_iff_joint (hH.symbols_regular a i b).cont).mpr
  intro y hy
  let G (q : ℕ × V) := w q.1 • chartGram g.toPseudoRiemannianMetric (e q.1) q.2
  let d (q : ℕ × V) := partials g (e q.1) (w q.1) q.2
  let l : Filter (ℕ × V) := atTop ×ˢ 𝓝[patch] y
  have mat (i j : Fin 4) : Tendsto (fun q => G q i j) l (𝓝 (H y i j)) :=
    (uniform_iff_joint (hH.entry_regular i j).cont).mp (jet i j).1 y hy
  have jet' (k i j : Fin 4) : Tendsto (fun q => d q k i j) l (𝓝 (modelJet H y k i j)) :=
    (uniform_iff_joint ((hH.entry_regular i j).diff (axes k))).mp ((jet i j).2 k) y hy
  have h := raise_limit (G := G) (B := H y) (u := fun q => firstKind (d q) i b)
    (v := firstKind (modelJet H y) i b) (hH.1 y hy).2 mat (firstKind_limit jet' i b) a
  rw [modelSymbols_formula]
  refine h.congr' ?_
  have hz : ∀ᶠ q : ℕ × V in l, q.2 ∈ patch := tendsto_snd.eventually self_mem_nhdsWithin
  filter_upwards [hz] with q hq
  exact (congrFun (recovered g (he q.1) hc ht i b (w q.1) (hw q.1) (cov q.1 hq)) a).symm

include he cov hc ht hs hH in
theorem metric_strong (lim : MetricLimit g e H) (A : Symbols)
    (heq : ∀ a i b, EqOn (modelSymbols H a i b) (A a i b) patch) :
    StrongLimit (fun n => coefficients D (e n)) A := by
  intro a i b
  have cont : ContinuousOn (A a i b) patch :=
    (hH.symbols_regular a i b).cont.congr (heq a i b).symm
  have h (n : ℕ) : ContinuousOn (coefficients D (e n) a i b) patch :=
    fun _ hy => (coefficients_regular hs (he n) a i b (cov n hy)).continuousAt.continuousWithinAt
  exact ⟨patch_memLp cont, uniform_sq_limit h cont
    ((uniform_coefficients hc ht he cov hH lim a i b).congr_right (heq a i b))⟩

end TruthMines.Results.VacuumSimilarityRigidity
