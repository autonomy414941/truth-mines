module

public import TruthMines.Results.BlackHoleUniqueness.ManifoldNormalFrame

/-!
# Metric-dual fields in a varying normal frame

On the neighborhood where the primal fields are a basis, inverse Gram
coefficients give its true metric dual. The dual fields are differentiable
and covariantly constant to first order at the chosen point.
-/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology Matrix.Norms.Operator
open TruthMines.Core.Geometry.Lorentzian
open TruthMines.BlackHoleUniqueness
open TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
namespace TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]

theorem raisedDual (g : PseudoRiemannianMetric I₄ M) {p : M} (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (i : Fin 4) : (g.musical p).symm (b.coord i) =
      ∑ j : Fin 4, (ChartMetricGram.gram g p b)⁻¹ j i • b j := by
  let t := (g.musical p).symm (b.coord i)
  have coord : (fun j => g.form p t (b j)) = Pi.single i (1:ℝ) := by
    funext j
    have h := congrArg (fun l : Module.Dual ℝ (TangentSpace I₄ p) => l (b j)) ((g.musical p).apply_symm_apply (b.coord i))
    change g.form p t (b j) = b.coord i (b j) at h
    rw [h]
    by_cases e : i = j <;> simp [Module.Basis.coord_apply,e,eq_comm]
  have x := ChartMetricGram.raise_components g p b t
  rw [coord,Matrix.mulVec_single_one] at x
  calc
    t = ∑ j : Fin 4, b.repr t j • b j := (b.sum_repr t).symm
    _ = _ := Finset.sum_congr rfl fun j _ => congrArg (fun z : ℝ => z • b j) (congrFun x.symm j)

local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
def gramFields (g : PseudoRiemannianMetric I₄ M) (F : Fin 4 → Fld) (q : M) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun i j => g.form q (F i q) (F j q)
def raisedFields (g : PseudoRiemannianMetric I₄ M) (F : Fin 4 → Fld) (i : Fin 4) : Fld :=
  fun q => ∑ j : Fin 4, ((gramFields g F q)⁻¹ j i) • F j q

theorem raisedFields_in_basis (g : PseudoRiemannianMetric I₄ M) (F : Fin 4 → Fld) {q : M}
    (B : Module.Basis (Fin 4) ℝ (TangentSpace I₄ q)) (bh : ∀ i, B i = F i q) (i : Fin 4) :
    raisedFields g F i q = (g.musical q).symm (B.coord i) := by
  rw [raisedDual]
  have e : gramFields g F q = ChartMetricGram.gram g q B := by
    ext j k; simp [gramFields,ChartMetricGram.gram,bh]
  simp only [raisedFields,e,bh]

theorem normal_sum (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _)) {p : M}
    (S : Fin 4 → Fld)
    (ds : ∀ i, MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (S i q)) p)
    (zs : ∀ i, D (S i) p = 0) : D (fun q => ∑ i : Fin 4, S i q) p = 0 := by
  classical
  suffices h : ∀ t : Finset (Fin 4), D (fun q => ∑ i ∈ t, S i q) p = 0 from h Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change D 0 p = 0
    exact D.isCovariantDerivativeOnUniv.zero (x := p)
  | insert h t hn ih =>
    have w : (fun q => ∑ i ∈ insert h t, S i q) = S h + (fun q => ∑ i ∈ t, S i q) := by
      funext q; simp [hn]
    rw [w,D.isCovariantDerivativeOnUniv.add (ds h)
      (MDifferentiableAt.sum_section (s := t) (fun i _ => ds i)),zs h,ih,add_zero]

theorem raised_normal (g : PseudoRiemannianMetric I₄ M) (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
    (hg : g.Compatible D) {p : M} (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (F : Fin 4 → Fld) (hb : ∀ i, F i p = b i)
    (hf : ∀ i, MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (F i q)) p)
    (hz : ∀ i, D (F i) p = 0) (i : Fin 4) :
    MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (raisedFields g F i q)) p ∧ D (raisedFields g F i) p = 0 := by
  have inv := (moving_frame_metric g D hg b F hb hf hz).2
  let f (j : Fin 4) (q : M) : ℝ := (gramFields g F q)⁻¹ j i
  have hj (j : Fin 4) : HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (f j) p 0 := inv j i
  let S (j : Fin 4) : Fld := f j • F j
  have ds (j : Fin 4) : MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (S j q)) p :=
    (hj j).mdifferentiableAt.smul_section (hf j)
  have zs (j : Fin 4) : D (S j) p = 0 := by
    change D (f j • F j) p = 0
    rw [D.isCovariantDerivativeOnUniv.leibniz (hf j) (hj j).mdifferentiableAt,hz j]
    simp [mvfderiv,(hj j).mfderiv]
  exact ⟨MDifferentiableAt.sum_section (s := Finset.univ) (t := S) (fun j _ => ds j),normal_sum D S ds zs⟩
end TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
