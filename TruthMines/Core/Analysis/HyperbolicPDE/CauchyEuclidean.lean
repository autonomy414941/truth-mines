module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyGradientForms
public import TruthMines.Core.Analysis.HyperbolicPDE.CauchySobolevPivot
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

/-!
# A Euclidean distributional wave with genuinely varying coefficients

The displacement is a closed graph of first **distributional** derivatives in physical
Lebesgue L². It contains every native order-one Bessel datum, with the physical value
in the pivot. In orthonormal coordinate directions the stiffness is the ordinary
Dirichlet gradient form on the whole Euclidean space. The mass and stiffness may vary
in time and all positive, uniform-in-time estimates are proved for the specified slab.
Complex scalar fields are regarded as a real Hilbert space (two real components).
-/

@[expose] public section
noncomputable section
open Filter Set MeasureTheory TemperedDistribution LineDeriv
open scoped SchwartzMap LineDeriv ENNReal
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Physical (order-zero) space, not the order-one Bessel multiplier. -/
abbrev Pivot (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [m : MeasurableSpace E] [BorelSpace E] := Lp ℂ 2 (volume : Measure E)

/-- The L² fields of finitely many physical weak derivatives. -/
abbrev Derivatives (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (n : ℕ) := PiLp 2 fun _ : Fin n => Pivot E

abbrev Phase (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (n : ℕ) := WithLp 2 (Pivot E × Derivatives E n)

/-- Difference of the candidate derivative distribution and the derivative of the value. -/
def distributionResidual {n : ℕ} (e : Fin n → E) (i : Fin n) :
    Phase E n →L[ℂ] 𝓢'(E,ℂ) :=
  let B := Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2
  let C := (PiLp.proj 2 (fun _ : Fin n => Pivot E) i).comp
    (WithLp.sndL 2 ℂ (Pivot E) (Derivatives E n))
  B.comp C - (lineDerivOpCLM ℂ 𝓢'(E,ℂ) (e i)).comp
    (B.comp (WithLp.fstL 2 ℂ (Pivot E) (Derivatives E n)))

/-- The closed graph of the physical derivatives in the specified directions. -/
def energyDomain {n : ℕ} (e : Fin n → E) : Submodule ℝ (Phase E n) :=
  ⨅ i : Fin n, ((distributionResidual e i).restrictScalars ℝ).ker

theorem energyDomain_closed {n : ℕ} (e : Fin n → E) :
    IsClosed (energyDomain e : Set (Phase E n)) := by
  simp only [energyDomain,Submodule.coe_iInf]
  exact isClosed_iInter fun i => ((distributionResidual e i).restrictScalars ℝ).isClosed_ker

instance {n : ℕ} (e : Fin n → E) : CompleteSpace (energyDomain e) :=
  (energyDomain_closed e).completeSpace_coe

def value {n : ℕ} (e : Fin n → E) : energyDomain e →L[ℝ] Pivot E :=
  (WithLp.fstL 2 ℝ (Pivot E) (Derivatives E n)).comp (energyDomain e).subtypeL

def gradient {n : ℕ} (e : Fin n → E) : energyDomain e →L[ℝ] Derivatives E n :=
  (WithLp.sndL 2 ℝ (Pivot E) (Derivatives E n)).comp (energyDomain e).subtypeL

/-- This is the actual Mathlib directional derivative of the physical distribution. -/
theorem gradient_distribution {n : ℕ} (e : Fin n → E) (u : energyDomain e) (i : Fin n) :
    (((gradient e u) i : Pivot E) : 𝓢'(E,ℂ)) = ∂_{e i} ((value e u : Pivot E) : 𝓢'(E,ℂ)) := by
  have m := ((Submodule.mem_iInf _).mp u.property) i
  change (distributionResidual e i) u.val = 0 at m
  change (((gradient e u) i : Pivot E) : 𝓢'(E,ℂ)) - ∂_{e i} ((value e u : Pivot E) : 𝓢'(E,ℂ)) = 0 at m
  exact sub_eq_zero.mp m

theorem value_injective {n : ℕ} (e : Fin n → E) : Function.Injective (value e) := by
  intro u v h
  apply Subtype.ext
  apply (WithLp.equiv 2 _).injective
  refine Prod.ext h ?_
  apply (WithLp.equiv 2 _).injective
  funext i
  have iB : Function.Injective (Lp.toTemperedDistributionCLM ℂ (volume : Measure E) 2) :=
    LinearMap.ker_eq_bot.mp Lp.ker_toTemperedDistributionCLM_eq_bot
  apply iB
  change (((gradient e u) i : Pivot E) : 𝓢'(E,ℂ)) = (((gradient e v) i : Pivot E) : 𝓢'(E,ℂ))
  rw [gradient_distribution,gradient_distribution,h]

/-- Native Bessel H¹ data lie in this physical graph, and their values already have
dense range in Lebesgue L². No inverse regularity is assumed of a closed graph. -/
theorem value_dense {n : ℕ} (e : Fin n → E) : DenseRange (value e) := by
  obtain ⟨J,D,_,hd,j,d⟩ := besselH1_bounded_physical_jet (E := E) (F := ℂ)
  apply hd.mono
  rintro p ⟨u,rfl⟩
  let z : Phase E n := WithLp.toLp 2 (J u,WithLp.toLp 2 (fun i => D (e i) u))
  have hz : z ∈ energyDomain e := by
    apply (Submodule.mem_iInf _).mpr
    intro i
    change ((D (e i) u : Pivot E) : 𝓢'(E,ℂ)) - ∂_{e i} ((J u : Pivot E) : 𝓢'(E,ℂ)) = 0
    rw [j,d,sub_self]
  exact ⟨⟨z,hz⟩,rfl⟩

theorem energyDomain_norm {n : ℕ} (e : Fin n → E) (u : energyDomain e) :
    ‖u‖^2 = ‖value e u‖^2 + ‖gradient e u‖^2 := by
  change ‖u.val‖^2 = ‖(WithLp.ofLp u.val).1‖^2 + ‖(WithLp.ofLp u.val).2‖^2
  rw [← real_inner_self_eq_norm_sq,WithLp.prod_inner_apply,
    real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq]

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Variable coefficients on the physical Euclidean energy graph. -/
def spatialForms {n : ℕ} (e : Fin n → E) {s t : ℝ} (hst : s ≤ t)
    (ρ κ : ℝ → ℝ) (cm : ContDiff ℝ 1 ρ) (ca : ContDiff ℝ 1 κ)
    (pm : ∀ r ∈ Icc s t, 0 < ρ r) (pa : ∀ r ∈ Icc s t, 0 < κ r) :
    PrincipalForms (V := energyDomain e) (H := Pivot E) (value e) s t := by
  apply scalarGradientForms (V := energyDomain e) (H := Pivot E) (F := Derivatives E n)
    (value e) (gradient e) hst _ ρ κ cm ca pm pa
  intro u
  exact energyDomain_norm e u

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- The coefficient pairings really are the integrals of the physical L² fields and
their distributional directional derivatives. -/
theorem physical_pairings {n : ℕ} (e : Fin n → E) {s t : ℝ} (hst : s ≤ t)
    (ρ κ : ℝ → ℝ) (cm : ContDiff ℝ 1 ρ) (ca : ContDiff ℝ 1 κ)
    (pm : ∀ r ∈ Icc s t, 0 < ρ r) (pa : ∀ r ∈ Icc s t, 0 < κ r)
    (r : ℝ) (u v : energyDomain e) (w z : Pivot E) :
    let G := spatialForms e hst ρ κ cm ca pm pa
    G.mass r w z = ρ r * (∫ x, inner ℝ (w x) (z x)) ∧
    G.stiffness r u v = κ r * ∑ i, ∫ x, inner ℝ (((gradient e u) i) x) (((gradient e v) i) x) := by
  change ρ r * inner ℝ w z = _ ∧ κ r * inner ℝ (gradient e u) (gradient e v) = _
  constructor
  · rw [MeasureTheory.L2.inner_def]
  · simp only [PiLp.inner_apply, MeasureTheory.L2.inner_def]

/-- The empty direction family gives zero stiffness; the Cauchy theorem still applies. -/
theorem zero_stiffness (e : Fin 0 → E) {s t : ℝ} (hst : s ≤ t)
    (ρ κ : ℝ → ℝ) (cm : ContDiff ℝ 1 ρ) (ca : ContDiff ℝ 1 κ)
    (pm : ∀ r ∈ Icc s t, 0 < ρ r) (pa : ∀ r ∈ Icc s t, 0 < κ r)
    (r : ℝ) (u v : energyDomain e) :
    (spatialForms e hst ρ κ cm ca pm pa).stiffness r u v = 0 := by
  simpa using (physical_pairings e hst ρ κ cm ca pm pa r u v 0 0).2

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 500000 in
/-- Nonautonomous Euclidean wave for every datum and every square-integrable force.
Taking a real orthonormal basis for e gives its full spatial gradient. The supplied
coefficient functions are positive, not pre-packaged energy or growth estimates. -/
theorem physical_wave_wellPosed {n : ℕ} (e : Fin n → E) {s t : ℝ} (hst : s < t)
    (ρ κ : ℝ → ℝ) (cm : ContDiff ℝ 1 ρ) (ca : ContDiff ℝ 1 κ)
    (pm : ∀ r ∈ Icc s t, 0 < ρ r) (pa : ∀ r ∈ Icc s t, 0 < κ r) :
    HasWaveSolutionOperator (V := energyDomain e) (H := Pivot E) (J := value e)
      (spatialForms e hst.le ρ κ cm ca pm pa) := by
  apply hasWaveSolutionOperator_of_principalForms (V := energyDomain e) (H := Pivot E)
    (value e) _ _ hst
  · exact value_injective e
  · exact value_dense e

end TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave
