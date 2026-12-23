module

public import TruthMines.Core.Geometry.Lorentzian.LeviCivitaChart

/-! # Differentiating the components of a section in a moving frame
This is the actual covariant product rule on a finite frame expansion.
It is shared by trace differentiation and Killing transport.
-/
@[expose] public noncomputable section
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.ConnectionCoefficients
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
local notation "Field" => PseudoRiemannianMetric.TangentField I M

/-- Finite-sum linearity of a covariant derivative at a point where every summand is
differentiable. -/
theorem connection_sum {ι : Type*}
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) (p : M)
    (s : ι → Field) (t : Finset ι) (hs : ∀ i ∈ t, MDiffAt (T% (s i)) p) :
    D (fun q => ∑ i ∈ t, s i q) p = ∑ i ∈ t, D (s i) p := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact D.isCovariantDerivativeOnUniv.zero
  | insert i t hi ih =>
    have hi_d : MDiffAt (T% (s i)) p := hs i (Finset.mem_insert_self i t)
    have ht_d : ∀ j ∈ t, MDiffAt (T% (s j)) p := fun j hj => hs j (Finset.mem_insert_of_mem hj)
    have e : (fun q => ∑ j ∈ insert i t, s j q) = s i + (fun q => ∑ j ∈ t, s j q) := by
      funext q; simp [hi]
    rw [e, D.isCovariantDerivativeOnUniv.add hi_d
      (MDifferentiableAt.sum_section ht_d), ih ht_d, Finset.sum_insert hi]

/-- Differentiate a section expressed in any moving differentiable frame;
the two summands are its scalar rate and the contribution of the frame.
Only the germ of the expansion is needed. -/
theorem differentiate_coefficients {ι : Type*} [Fintype ι]
    (D : CovariantDerivative I E (TangentSpace I : M → Type _)) {p : M}
    (v : TangentSpace I p) (Y : Field) (s : ι → Field) (c : ι → M → ℝ)
    (hY : MDiffAt (T% Y) p) (hs : ∀ j, MDiffAt (T% (s j)) p)
    (hc : ∀ j, MDiffAt (c j) p)
    (he : Y =ᶠ[𝓝 p] fun q => ∑ i, c i q • s i q) :
    D Y p v = ∑ i, (c i p • D (s i) p v + mvfderiv I (c i) p v • s i p) := by
  classical
  let t (j : ι) : Field := c j • s j
  have ht (j : ι) : MDiffAt (T% (t j)) p := (hc j).smul_section (hs j)
  have hg : MDiffAt (T% (fun q => ∑ i, t i q)) p :=
    MDifferentiableAt.sum_section (s := Finset.univ) (fun j _ => ht j)
  have h := D.isCovariantDerivativeOn.congr_of_eventuallyEq hY hg Filter.univ_mem he
  rw [h, connection_sum D p t Finset.univ (fun j _ => ht j), sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change D (c i • s i) p v = _
  rw [D.isCovariantDerivativeOnUniv.leibniz (hs i) (hc i)]
  rfl

end TruthMines.Core.Geometry.Lorentzian.ConnectionCoefficients
