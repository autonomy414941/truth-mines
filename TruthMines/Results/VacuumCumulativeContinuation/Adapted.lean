module

public import TruthMines.Results.VacuumCumulativeContinuation.FrameRate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The adapted frame and the derivative of tensor components -/

@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Filter MeasureTheory
open scoped Topology ContDiff NNReal
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.Results.VacuumSimilarityRigidity
open TruthMines.Results.VacuumCumulativeContinuation.Atlas
namespace TruthMines.Results.VacuumCumulativeContinuation

open TruthMines.VacuumShrinkingEndContinuation
open TruthMines.VacuumTrappedSurfaces
open TruthMines.Results.VacuumCumulativeContinuation.Polar

abbrev adapted (g : Sym2Field4) (p : V) : Axes := initLorentzFrame4 g p

/-- A smooth vacuum chart with the orthonormal slice frame. -/
structure Region (g : Sym2Field4) (U : Set V) : Prop where
  domain : IsOpen U
  vacuum : SatisfiesEinsteinVacuum4 g U
  smooth : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) U
  axes : ∀ i j, ContDiffOn ℝ ∞ (fun q => adapted g q i j) U
  ortho : ∀ p ∈ U, ∀ i j,
    dotProduct (adapted g p i) ((g p).mulVec (adapted g p j)) = minkowskiMetric4 p i j

theorem window_region {M : Type*} [TopologicalSpace M] (dev : VacuumDevelopment4 M)
    {R Λ : ℝ} {Φ : V → M} (W : ShrinkingVacuumEndWindow4 dev R Λ Φ) :
    Region (dev.pullbackMetric Φ) (windowAdmOpen4 W) := by
  obtain ⟨hu,_,hv,hg,_⟩ := windowAdmOpen4_props dev W
  exact ⟨hu,hv,hg,contDiffOn_initLorentzFrame4 dev W,fun _ h => initLorentzFrame4_orthonormal dev W h⟩

variable {g : Sym2Field4} {U : Set V} {p : V} {r : ℕ}

theorem Region.diff (h : Region g U) (hp : p ∈ U)
    {f : V → ℝ} (hf : ContDiffOn ℝ ∞ f U) : DifferentiableAt ℝ f p :=
  (hf.contDiffAt (h.domain.mem_nhds hp)).differentiableAt (by simp)

def components (g : Sym2Field4) (A : GenTensorField4 r) : GenTensorField4 r :=
  fun q => view (adapted g q) (A q)

def derivAlong (g : Sym2Field4) (p : V) (a : Idx) (f : V → ℝ) :=
  ∑ μ, adapted g p a μ * pderivE4 μ f p

def coeff (g : Sym2Field4) (p : V) (j : Idx) (X : Idx → ℝ) :=
  sign j * dotProduct X ((g p).mulVec (adapted g p j))

def omega (g : Sym2Field4) (p : V) (μ : Idx) : Axes := fun i j =>
  coeff g p j (covDerivVec4 g (fun q => adapted g q i) p μ)

def gamma (g : Sym2Field4) (p : V) (a : Idx) : Axes := fun i j =>
  ∑ μ, adapted g p a μ * omega g p μ i j

theorem Region.recover (h : Region g U) (hp : p ∈ U) (x : Idx → ℝ) (μ : Idx) :
    x μ = ∑ j, coeff g p j x * adapted g p j μ := by
  have hdec := (lorentzOrthonormalFrame_props h.vacuum.lorentzian hp
    (h.ortho p hp)).2.2.2.2.1 x μ
  rw [Fin.sum_univ_succ]
  have hs (i : J) : spatialIdx4 i = i.succ := rfl
  simpa [coeff,sign,hs] using hdec

theorem Region.coord_rate (h : Region g U) (hp : p ∈ U) (A : GenTensorField4 r)
    (ha : ∀ I, DifferentiableAt ℝ (fun q => A q I) p) (μ : Idx) (I : Fin r → Idx) :
    pderivE4 μ (fun q => components g A q I) p =
      view (adapted g p) (row (covDerivGen4 g A p) μ) I +
      slots (omega g p μ) (components g A p) I := by
  have e := vary_view (e := adapted g) (fun i j => h.diff hp (h.axes i j)) ha μ
    (omega g p μ) (conn g p μ) (fun i j =>
      h.recover hp (covDerivVec4 g (fun q => adapted g q i) p μ) j) I
  rw [cov_as_slots,view_sub]
  unfold components
  rw [e]
  ring

theorem Region.rate (h : Region g U) (hp : p ∈ U) (A : GenTensorField4 r)
    (ha : ∀ I, DifferentiableAt ℝ (fun q => A q I) p) (a : Idx) (I : Fin r → Idx) :
    derivAlong g p a (fun q => components g A q I) =
      components g (covDerivGen4 g A) p (Fin.cons a I) +
      slots (gamma g p a) (components g A p) I := by
  unfold derivAlong
  simp_rw [h.coord_rate hp A ha,mul_add,Finset.sum_add_distrib]
  congr 1
  · unfold slots gamma
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm

theorem slots_intertwine (e C D : Axes) (A : GenTensorVal4 r)
    (h : ∀ i j, (∑ k, D k j * e i k) = ∑ k, C i k * e k j)
    (I : Fin r → Idx) : view e (slots D A) I = slots C (view e A) I := by
  have eq := vary_view (p := 0) (e := fun _ => e) (A := fun _ => A)
    (fun _ _ => differentiableAt_const _) (fun _ => differentiableAt_const _) 0 C D
    (fun i j => by rw [pderivE4_const,zero_add,h]) I
  simp only [pderivE4_const,view,genFrameTransform4_zero,zero_add] at eq
  exact (sub_eq_zero.mp eq.symm).symm

end TruthMines.Results.VacuumCumulativeContinuation
