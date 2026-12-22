module

public import TruthMines.Core.Analysis.HyperbolicPDE.EuclideanRoughCauchy
public import TruthMines.Core.Analysis.HyperbolicPDE.ShiftedWaveExistence

/-!
# Finite-energy waves with a genuine mixed spacetime principal coefficient

The equation is ∂ₜ(ρuₜ + σ·∇u) − div(A∇u − σuₜ) = f. Its canonical
momentum is not the time velocity. No spatial derivative of σ is assumed.
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory TemperedDistribution
open scoped SchwartzMap BesselPotentialSpace
open TruthMines.Core.Analysis.HyperbolicPDE.Variational
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave
open TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Rough
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Shifted
attribute [local instance] EuclideanWave.realBessel EuclideanWave.realBesselTower
attribute [local instance] Variational.weakDualNorm Variational.weakDualSpace
  Variational.waveFormNorm Variational.waveFormSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {n : ℕ} {s t : ℝ}

private local instance crossNorm (e : Fin n → E) :
    NormedAddCommGroup (energyDomain e →L[ℝ] Pivot E) := ContinuousLinearMap.toNormedAddCommGroup
private local instance crossSpace (e : Fin n → E) :
    NormedSpace ℝ (energyDomain e →L[ℝ] Pivot E) := ContinuousLinearMap.toNormedSpace

/-- The spatial quadratic block and inertia are the same actual objects as for
unshifted media. The independent L∞ vector σ couples time and space derivatives. -/
structure Medium (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (n : ℕ) (s t : ℝ)
    extends Rough.Medium E n s t where
  sigma : ℝ → Fin n → Coefficient E
  tSigma : ∀ i, ContDiff ℝ 1 (fun r => sigma r i)

/-- The i-th coefficient acts by multiplication on the actual i-th weak derivative. -/
def crossEntry (e : Fin n → E) (i : Fin n) :
    Coefficient E →L[ℝ] (energyDomain e →L[ℝ] Pivot E) :=
  let D := (PiLp.proj 2 (fun _ : Fin n => Pivot E) i).comp (gradient e)
  ((ContinuousLinearMap.compL ℝ (energyDomain e) (Pivot E) (Pivot E)).flip D).comp scale

def cross (e : Fin n → E) (σ : Fin n → Coefficient E) : energyDomain e →L[ℝ] Pivot E :=
  ∑ i, crossEntry e i (σ i)

theorem cross_pairing (e : Fin n → E) (σ : Fin n → Coefficient E)
    (u : energyDomain e) (w : Pivot E) :
    inner ℝ (cross e σ u) w =
      ∑ i, ∫ x, σ i x * inner ℝ ((gradient e u i) x) (w x) := by
  classical
  simp only [cross, sum_apply, sum_inner]
  exact Finset.sum_congr rfl fun i _ => physicalForm_pairing (σ i) ((gradient e u) i) w

theorem cross_c1 (M : Medium E n s t) (e : Fin n → E) :
    ContDiff ℝ 1 (fun r => cross e (M.sigma r)) := by
  have term (i : Fin n) : ContDiff ℝ 1 (fun r => crossEntry e i (M.sigma r i)) :=
    (crossEntry e i).contDiff.comp (M.tSigma i)
  exact ContDiff.sum (s := Finset.univ) fun i _ => term i

set_option maxHeartbeats 600000 in
theorem cross_derivative (M : Medium E n s t) (e : Fin n → E) (r : ℝ) :
    deriv (fun a => cross e (M.sigma a)) r =
      cross e (fun i => deriv (fun a => M.sigma a i) r) := by
  have term (i : Fin n) : HasDerivAt (fun a => crossEntry e i (M.sigma a i))
      (crossEntry e i (deriv (fun a => M.sigma a i) r)) r :=
    (crossEntry e i).hasFDerivAt.comp_hasDerivAt r
      (((contDiff_one_iff_deriv.mp (M.tSigma i)).1 r).hasDerivAt)
  exact (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => term i).deriv

/-- This is the actual spatial L² canonical momentum, not a postulated trace. -/
def momentum (M : Medium E n s t) (e : Fin n → E) (r : ℝ) (u : energyDomain e) (w : Pivot E) :
    Pivot E := scale (M.rho r) w + cross e (M.sigma r) u

def fluxPair (M : Medium E n s t) (e : Fin n → E) (r : ℝ)
    (u : energyDomain e) (w : Pivot E) (q : energyDomain e) : ℝ :=
  (M.toMedium.forms e).stiffness r u q - inner ℝ w (cross e (M.sigma r) q)

def workRate (M : Medium E n s t) (e : Fin n → E) (r : ℝ)
    (u : energyDomain e) (w f : Pivot E) : ℝ :=
  physicalPower M.toMedium e r u w f -
    ∑ i, ∫ x, deriv (fun z => M.sigma z i) r x * inner ℝ ((gradient e u i) x) (w x)

/-- An L² variational solution, before assuming any energy-space continuity. The
first clause states the weak kinematic equation and incoming displacement by its
Bochner primitive. The time-dependent spatial tests impose momentum balance and
the initial value of ρw₀+σ·∇u₀. -/
def IsWeak (M : Medium E n s t) (e : Fin n → E) (u₀ : energyDomain e) (w₀ : Pivot E)
    (f : TimeL2 (Pivot E) s t) (u : TimeL2 (energyDomain e) s t) (w : TimeL2 (Pivot E) s t) : Prop :=
  (∀ᵐ r ∂slab s t, value e (u r) = value e u₀ + ∫ y in s..r, w y) ∧
  ∀ φ : ℝ → energyDomain e, ContDiff ℝ 1 φ → φ t = 0 →
    let p := fun r => inner ℝ (momentum M e r (u r) (w r)) (value e (deriv φ r))
    let a := fun r => fluxPair M e r (u r) (w r) (φ r)
    let l := fun r => inner ℝ (f r) (value e (φ r))
    Integrable p (slab s t) ∧ Integrable a (slab s t) ∧ Integrable l (slab s t) ∧
      -(∫ r, p r ∂slab s t) + (∫ r, a r ∂slab s t) =
        (∫ r, l r ∂slab s t) + inner ℝ (momentum M e s u₀ w₀) (value e (φ s))

set_option maxHeartbeats 600000 in
/-- The finite-energy Cauchy evolution and signed physical work between any slab
times; proved by shiftedEuclideanWaveCauchy_holds without a small-shift hypothesis. -/
def shiftedEuclideanWaveCauchy (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : Prop :=
  ∀ {n : ℕ} {s t : ℝ} (b : OrthonormalBasis (Fin n) ℝ E) (st : s < t) (M : Medium E n s t),
    let e := fun i => b i
    let L := besselEnergyGraph b
    ∃ S : (BesselPotentialSpace E ℂ 1 2 × Pivot E × TimeL2 (Pivot E) s t) →L[ℝ]
        C(Icc s t, BesselPotentialSpace E ℂ 1 2) × C(Icc s t, Pivot E),
      ∀ (u₀ : BesselPotentialSpace E ℂ 1 2) (w₀ : Pivot E) (f : TimeL2 (Pivot E) s t),
        let pair := S (u₀,w₀,f)
        let U := IccExtend st.le pair.1
        let W := IccExtend st.le pair.2
        U s = u₀ ∧ W s = w₀ ∧
        (∀ (u : TimeL2 (energyDomain e) s t) (w : TimeL2 (Pivot E) s t),
          IsWeak M e (L u₀) w₀ f u w ↔
          (⇑u =ᵐ[slab s t] fun r => L (U r)) ∧ (⇑w =ᵐ[slab s t] W)) ∧
        (∀ r ∈ Icc s t, HasDerivWithinAt (fun q => value e (L (U q))) (W r) (Icc s t) r) ∧
        ∀ a ∈ Icc s t, ∀ z ∈ Icc s t,
          physicalEnergy M.toMedium e z (L (U z)) (W z) - physicalEnergy M.toMedium e a (L (U a)) (W a) =
            ∫ r in a..z, workRate M e r (L (U r)) (W r) (f r)

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Shifted
