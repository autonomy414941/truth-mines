module

public import TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.LocalTransportGerm

/-!
# Joint smoothness of finite-dimensional ODE solutions with spatially labelled initial data

The joint regularity in the initial labels, not just regularity in time, is
needed for normal exponential coordinates. It follows by setting the spatial
flux to zero in the existing smooth symmetric-hyperbolic Cauchy theorem.
-/
@[expose] public section
noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
set_option autoImplicit false
local notation "Spatial" => EuclideanSpace ℝ (Fin 3)
local notation "ST" => ℝ × Spatial

/-- Jointly smooth three-parameter families of local solutions of smooth finite
dimensional ODEs (the zero spatial flux specialization of the native local
symmetric Cauchy theorem). Uniqueness holds as a joint germ for all smooth
competing families solving the original equation. -/
theorem smooth_parameterized_ode_family {ι : Type*} [Fintype ι]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : EuclideanSpace ℝ ι ≃L[ℝ] E) {U : Set E} (oU : IsOpen U)
    (F : E → E) (sF : ContDiffOn ℝ ∞ F U) {Ω : Set Spatial} (oΩ : IsOpen Ω)
    {a : Spatial} (aΩ : a ∈ Ω) (initial : Spatial → E) (si : ContDiffOn ℝ ∞ initial Ω)
    (aU : initial a ∈ U) :
    ∃ (N : Set ST) (u : ST → E), IsOpen N ∧ ((0:ℝ),a) ∈ N ∧ ContDiffOn ℝ ∞ u N ∧
      (∀ q ∈ N, u q ∈ U ∧ HasDerivAt (fun t => u (t,q.2)) (F (u q)) q.1) ∧
      (∀ y, ((0:ℝ),y) ∈ N → y ∈ Ω ∧ u (0,y) = initial y) ∧
      ∀ (O : Set ST) (v : ST → E), IsOpen O → ((0:ℝ),a) ∈ O → ContDiffOn ℝ ∞ v O →
        (∀ᶠ y in 𝓝 a, v (0,y) = initial y) →
        (∀ q ∈ O, HasDerivAt (fun t => v (t,q.2)) (F (v q)) q.1) → u =ᶠ[𝓝 ((0:ℝ),a)] v := by
  classical
  let V := EuclideanSpace ℝ ι
  let W : Set (ST × V) := (fun q => L q.2) ⁻¹' U
  let g : ST × V → V := fun q => L.symm (F (L q.2))
  let A : Fin 3 → (ST × V) → V →L[ℝ] V := fun _ _ => 0
  let b := EuclideanSpace.basisFun (Fin 3) ℝ
  have ow : IsOpen W := oU.preimage (L.continuous.comp continuous_snd)
  have sg : ContDiffOn ℝ ∞ g W := L.symm.contDiff.comp_contDiffOn
    (sF.comp ((L.contDiff.comp contDiff_snd).contDiffOn) (fun _ h => h))
  have hi : (((0:ℝ),a), L.symm (initial a)) ∈ W := by
    change L (L.symm (initial a)) ∈ U
    simpa using aU
  obtain ⟨N,u,onN,an,su,eqn,init,unique⟩ := LocalCone.smooth_local_symmetric_cauchy b A g W ow
    (fun _ => contDiffOn_const) sg (fun _ _ _ => by simp [A,LinearMap.IsSymmetric])
    a Ω oΩ aΩ (fun y => L.symm (initial y)) (L.symm.contDiff.comp_contDiffOn si) hi
  refine ⟨N,L ∘ u,onN,an,L.contDiff.comp_contDiffOn su,?_,?_,?_⟩
  · intro q hq
    obtain ⟨inside,h⟩ := eqn q hq
    have ev : HasDerivAt (fun t => u (t,q.2)) (L.symm (F (L (u q)))) q.1 := by
      simpa [physicalTransport,coefficientPhase,A,g] using h
    have h' := L.hasFDerivAt.comp_hasDerivAt q.1 ev
    change HasDerivAt (fun t : ℝ => L (u (t,q.2))) (L (L.symm (F (L (u q))))) q.1 at h'
    rw [L.apply_symm_apply] at h'
    exact ⟨inside,h'⟩
  · intro y hy
    obtain ⟨yy,mark⟩ := init y hy
    exact ⟨yy,by simp [Function.comp_apply,mark]⟩
  · intro O v oO ao sv starting flow
    have data : ∀ᶠ y in 𝓝 a, L.symm (v (0,y)) = L.symm (initial y) :=
      starting.mono fun _ h => congrArg L.symm h
    have sol (q : ST) (hq : q ∈ O) :
        HasDerivAt (fun t => L.symm (v (t,q.2)))
          (physicalTransport b A g q.1 (fun y => L.symm (v (q.1,y))) q.2) q.1 := by
      have rhs : physicalTransport b A g q.1 (fun y => L.symm (v (q.1,y))) q.2 = L.symm (F (v q)) := by
        simp [physicalTransport,coefficientPhase,A,g]
      rw [rhs]
      exact L.symm.hasFDerivAt.comp_hasDerivAt q.1 (flow q hq)
    have eq := unique O (L.symm ∘ v) oO ao (L.symm.contDiff.comp_contDiffOn sv) data sol
    filter_upwards [eq] with q h
    change L (u q) = v q
    exact (congrArg L h).trans (L.apply_symm_apply _)

end TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear
