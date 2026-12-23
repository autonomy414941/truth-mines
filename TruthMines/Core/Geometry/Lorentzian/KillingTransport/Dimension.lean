module

public import TruthMines.Core.Geometry.Lorentzian.KillingTransport.GlobalRigidity
public import TruthMines.Core.Geometry.Lorentzian.BelRobinsonObserver
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! # The classical ten-dimensional bound for Killing fields in 4D

The map from a smooth Killing field to four value coordinates and the
six independent skew covariant derivative entries at one point is
linear and injective. This is the intrinsic four-dimensional dimension
bound, not a statement about coordinate killing fields alone.
-/
@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
namespace TruthMines.Core.Geometry.Lorentzian.KillingTransport
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E] [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "I₀" => 𝓘(ℝ,E)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)

def independentPairs : Fin 6 → Fin 4 × Fin 4 :=
  ![(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)]

/-- Record value coordinates and independent skew derivative components.
The latter are lowered with the actual metric on the fibre. -/
def killingJetCoordinates (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (p : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₀ p)) :
    killingSubmodule g D →ₗ[ℝ] ((Fin 4 → ℝ) × (Fin 6 → ℝ)) where
  toFun K :=
    (fun i => b.coord i (K.val p),
     fun j => g.form p (D K.val p (b (independentPairs j).1)) (b (independentPairs j).2))
  map_add' := by
    intro K L
    have sK : CMDiff ∞ (T% K.val) := K.property.1
    have sL : CMDiff ∞ (T% L.val) := L.property.1
    apply Prod.ext
    · funext i
      change b.coord i (K.val p + L.val p) = _
      exact map_add _ _ _
    · funext j
      let u := b (independentPairs j).1
      let v := b (independentPairs j).2
      change g.form p (D (K.val + L.val) p u) v =
        g.form p (D K.val p u) v + g.form p (D L.val p u) v
      rw [D.isCovariantDerivativeOnUniv.add (sK.contMDiffAt.mdifferentiableAt (by simp))
        (sL.contMDiffAt.mdifferentiableAt (by simp)), add_apply, map_add, add_apply]
  map_smul' := by
    intro a K
    have sK : CMDiff ∞ (T% K.val) := K.property.1
    apply Prod.ext
    · funext i
      change b.coord i (a • K.val p) = a * b.coord i (K.val p)
      exact map_smul _ _ _
    · funext j
      let u := b (independentPairs j).1
      let v := b (independentPairs j).2
      change g.form p (D (a • K.val) p u) v = a * g.form p (D K.val p u) v
      rw [D.isCovariantDerivativeOnUniv.smul_const a (sK.contMDiffAt.mdifferentiableAt (by simp))]
      simp [smul_eq_mul]

theorem killingJetCoordinates_injective [PreconnectedSpace M]
    (g : PseudoRiemannianMetric I₀ M) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hg : g.Compatible D) (ht : D.torsion = 0)
    (p : M) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₀ p)) :
    Function.Injective (killingJetCoordinates g D p b) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro K hz
  have hv (i : Fin 4) : b.coord i (K.val p) = 0 :=
    congrFun (congrArg Prod.fst hz) i
  have hm (j : Fin 6) : g.form p (D K.val p (b (independentPairs j).1)) (b (independentPairs j).2) = 0 :=
    congrFun (congrArg Prod.snd hz) j
  have hzero : K.val p = 0 := by
    calc
      K.val p = ∑ i, b.repr (K.val p) i • b i := (b.sum_repr _).symm
      _ = 0 := by simp [← Module.Basis.coord_apply,hv]
  have sk (u v : TangentSpace I₀ p) :
      g.form p (D K.val p u) v + g.form p (D K.val p v) u = 0 := by
    have h := DFunLike.congr_fun (DFunLike.congr_fun (K.property.2 p) u) v
    simpa [PseudoRiemannianMetric.deformation] using h
  let A (i j : Fin 4) := g.form p (D K.val p (b i)) (b j)
  have diag (i : Fin 4) : A i i = 0 := by dsimp [A]; linarith [sk (b i) (b i)]
  have skew (i j : Fin 4) : A i j = -A j i := eq_neg_iff_add_eq_zero.mpr (sk (b i) (b j))
  have h01 : A 0 1 = 0 := hm 0
  have h02 : A 0 2 = 0 := hm 1
  have h03 : A 0 3 = 0 := hm 2
  have h12 : A 1 2 = 0 := hm 3
  have h13 : A 1 3 = 0 := hm 4
  have h23 : A 2 3 = 0 := hm 5
  have h10 : A 1 0 = 0 := by rw [skew, h01, neg_zero]
  have h20 : A 2 0 = 0 := by rw [skew, h02, neg_zero]
  have h30 : A 3 0 = 0 := by rw [skew, h03, neg_zero]
  have h21 : A 2 1 = 0 := by rw [skew, h12, neg_zero]
  have h31 : A 3 1 = 0 := by rw [skew, h13, neg_zero]
  have h32 : A 3 2 = 0 := by rw [skew, h23, neg_zero]
  have entries (i j : Fin 4) : g.form p (D K.val p (b i)) (b j) = 0 := by
    change A i j = 0
    fin_cases i <;> fin_cases j <;> first | exact diag _ | assumption
  have onBasis (i : Fin 4) : D K.val p (b i) = 0 := by
    apply g.eq_of_form_eq
    intro w
    calc
      g.form p (D K.val p (b i)) w =
        g.form p (D K.val p (b i)) (∑ j, b.repr w j • b j) :=
          congrArg (g.form p (D K.val p (b i))) (b.sum_repr w).symm
      _ = _ := by simp only [map_sum,map_smul,entries,smul_zero,Finset.sum_const_zero,map_zero,zero_apply]
  have hD : D K.val p = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    calc
      D K.val p v = D K.val p (∑ i, b.repr v i • b i) :=
        congrArg (D K.val p) (b.sum_repr v).symm
      _ = _ := by simp only [map_sum,map_smul,onBasis,smul_zero,Finset.sum_const_zero,zero_apply]
  have hK := (mem_killingSubmodule_iff g D hg ht K.val).mp K.property
  apply Subtype.ext
  exact killing_zero_of_first_jet g D hreg hg ht K.val hK.1 hK.2 p hzero hD

/-- Smooth Killing fields on a nonempty connected four-dimensional
Lorentzian manifold form a finite-dimensional real vector space of
dimension at most ten. The proof makes no completeness or analyticity
assumption and does not postulate a global group of symmetries. -/
theorem killing_dimension_le [PreconnectedSpace M] [Nonempty M]
    (g : LorentzianMetric I₀ M) (hdim : Module.finrank ℝ E = 4) (D : Conn)
    (hreg : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn E ∞ D.toFun U)
    (hg : g.toPseudoRiemannianMetric.Compatible D) (ht : D.torsion = 0) :
    FiniteDimensional ℝ (killingSubmodule g.toPseudoRiemannianMetric D) ∧
      Module.finrank ℝ (killingSubmodule g.toPseudoRiemannianMetric D) ≤ 10 := by
  let p : M := Classical.choice inferInstance
  obtain ⟨t,htt,_⟩ := g.index_one p
  obtain ⟨b,_,_⟩ := ObserverFrame.observer_basis_signed g hdim htt
  let L := killingJetCoordinates g.toPseudoRiemannianMetric D p b
  have inj := killingJetCoordinates_injective g.toPseudoRiemannianMetric D hreg hg ht p b
  refine ⟨FiniteDimensional.of_injective L inj, ?_⟩
  have le := LinearMap.finrank_le_finrank_of_injective inj
  simpa [Module.finrank_prod,Module.finrank_fin_fun] using le

end TruthMines.Core.Geometry.Lorentzian.KillingTransport
