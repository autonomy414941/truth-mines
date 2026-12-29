module
public import WCCResearch.RicciLimits

/-!
# The native constraints and their fixed-basis contractions
-/

@[expose] public noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 150000
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

open Set Bundle Filter Topology
open scoped Topology Manifold ContDiff BoundedContinuousFunction
open TruthMines.Core.Geometry.Lorentzian
namespace TruthMines.Results.WeakCosmicCensorship

namespace Weighted

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] [FiniteDimensional ℝ E]

local notation "I" => 𝓘(ℝ,E)
local notation "TS" => TangentSpace I
local notation "IdChart" => OpenPartialHomeomorph.refl E
local notation "Conn" => CovariantDerivative I E (TangentSpace I : E → Type _)
local notation "Met" => PseudoRiemannianMetric I E
local notation "Pairing" => (fun x : E => TS x →L[ℝ] TS x →L[ℝ] ℝ)

open ChartMetricGram
open SpacelikeMarking

def Slice.equations (s : Slice E) : Prop :=
  ∀ (p : E) (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E),
    (∀ i j, s.g.form p (b i) (b j) = if i = j then 1 else 0) →
    ((∑ i, s.ricci p (b i) (b i)) + (s.g.meanCurvature s.K p)^2 -
      ∑ i, ∑ j, (s.K p (b i) (b j))^2 = 0) ∧
    ∀ v : E, (∑ i, s.dk p (b i) (b i) v) - mvfderiv I (s.g.meanCurvature s.K) p v = 0

theorem Slice.constraints (s : Slice E) (h : s.equations) :
    s.g.SatisfiesVacuumConstraints s.K := ⟨s.C,s.ht,s.reg,s.hc,h⟩

theorem slice_of_datum (a : VacuumInitialData E E) :
    ∃ s : Slice E, s.g = a.metric ∧ s.K = a.second ∧ s.equations := by
  obtain ⟨C,ht,hs,hc,h⟩ := a.constraints
  exact ⟨⟨a.metric,C,hc,ht,a.second,a.second_smooth⟩,rfl,rfl,h⟩

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The Hamiltonian constraint in any fixed basis of the model. -/
def Slice.ham (s : Slice E) (e : Module.Basis ι ℝ E) (p : E) : ℝ :=
  (∑ i, ∑ j, s.invGram e p i j * s.ricci p (e i) (e j)) +
  (∑ i, ∑ j, s.invGram e p i j * s.field p (e i) (e j))^2 -
  ∑ i, ∑ j, ∑ a, ∑ l, s.invGram e p i a * s.invGram e p j l *
    s.field p (e i) (e j) * s.field p (e a) (e l)

/-- The momentum constraint in the same basis, tested against an arbitrary vector. -/
def Slice.mom (s : Slice E) (e : Module.Basis ι ℝ E) (p v : E) : ℝ :=
  (∑ i, ∑ j, s.invGram e p i j * s.dk p (e i) (e j) v) -
  ∑ i, ∑ j, s.invGram e p i j * s.dk p v (e i) (e j)

def bilinear (h : Bi E) : E →ₗ[ℝ] E →ₗ[ℝ] ℝ where
  toFun := fun x => (h x).toLinearMap
  map_add' := by intro x y; ext z; simp
  map_smul' := by intro r x; ext z; simp

theorem Slice.ham_orth (s : Slice E) (e : Module.Basis ι ℝ E) (p : E)
    (b : Module.Basis κ ℝ E)
    (hb : ∀ i j, s.g.form p (b i) (b j) = if i = j then 1 else 0) :
    s.ham e p = (∑ i, s.ricci p (b i) (b i)) + (s.g.meanCurvature s.K p)^2 -
      ∑ i, ∑ j, (s.K p (b i) (b j))^2 := by
  have r : (∑ i, ∑ j, s.invGram e p i j * s.ricci p (e i) (e j)) =
      ∑ i, s.ricci p (b i) (b i) :=
    contract_orthonormal s.g p e b hb (bilinear (E := E) (s.ricci p))
  have k : (∑ i, ∑ j, s.invGram e p i j * s.field p (e i) (e j)) =
      ∑ i, s.K p (b i) (b i) :=
    contract_orthonormal s.g p e b hb (bilinear (E := E) (s.field p))
  have n : (∑ i, ∑ j, ∑ a, ∑ l, s.invGram e p i a * s.invGram e p j l *
      s.field p (e i) (e j) * s.field p (e a) (e l)) =
      ∑ i, ∑ j, (s.K p (b i) (b j))^2 :=
    normSq_orthonormal s.g p e b hb (bilinear (E := E) (s.field p))
  rw [Slice.ham,r,k,n,s.g.meanCurvature_eq_sum s.K p b hb]
  rfl

theorem Slice.mom_orth (s : Slice E) (e : Module.Basis ι ℝ E) (p v : E)
    (b : Module.Basis κ ℝ E)
    (hb : ∀ i j, s.g.form p (b i) (b j) = if i = j then 1 else 0) :
    s.mom e p v = (∑ i, s.dk p (b i) (b i) v) - mvfderiv I (s.g.meanCurvature s.K) p v := by
  have d : (∑ i, ∑ j, s.invGram e p i j * s.dk p (e i) (e j) v) =
      ∑ i, s.dk p (b i) (b i) v :=
    contract_orthonormal s.g p e b hb (covariantSecondFormBilinear s.K s.C s.smooth p v)
  have t : (∑ i, ∑ j, s.invGram e p i j * s.dk p v (e i) (e j)) =
      ∑ i, s.dk p v (b i) (b i) :=
    contract_orthonormal s.g p e b hb (s.dkLast p v)
  rw [Slice.mom,d,t,(s.g.meanCurvature_rate s.K s.C s.hc s.smooth p b hb v).2]
  rfl

theorem Slice.zero_of_equations (s : Slice E) (he : s.equations)
    (hp : ∀ p : E, ∀ v : TS p, v ≠ 0 → 0 < s.g.form p v v)
    (e : Module.Basis ι ℝ E) (p : E) :
    s.ham e p = 0 ∧ ∀ v, s.mom e p v = 0 := by
  obtain ⟨b,hb⟩ := s.g.exists_orthonormalBasis_of_positive hp p
  have H := he p b hb
  refine ⟨(s.ham_orth e p b hb).trans H.1,fun v => ?_⟩
  exact (s.mom_orth e p v b hb).trans (H.2 v)

end Weighted
end TruthMines.Results.WeakCosmicCensorship
