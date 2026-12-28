module

public import TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
public import TruthMines.Core.Geometry.Lorentzian.CurvatureDerivativeTensorial
public import TruthMines.Results.BlackHoleUniqueness.ManifoldVacuumBianchi
public import TruthMines.Core.Geometry.Lorentzian.LoweredRiemann
public import TruthMines.Results.BlackHoleUniqueness.SignedNormalFrame
public import TruthMines.Core.Geometry.Lorentzian.ScalarFirstJet
import Mathlib.Tactic.Linarith

/-! # Differentiating the actual source-free curvature divergence -/
@[expose] public noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Bundle FiberBundle
open scoped Manifold ContDiff Topology
open TruthMines.Core.Geometry.Lorentzian TruthMines.Core.Geometry.Lorentzian.CurvatureOperator
open TruthMines.Core.Geometry.Lorentzian.CurvatureHessian
open TruthMines.BlackHoleUniqueness TruthMines.BlackHoleUniqueness.ManifoldNormalFrame
namespace TruthMines.BlackHoleUniqueness.ManifoldVacuumCurvatureWave.DivergenceHessian
local notation "I₄" => 𝓘(ℝ,Vec4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Vec4 M] [IsManifold I₄ ∞ M]
variable (g : LorentzianMetric I₄ M)
variable (D : CovariantDerivative I₄ Vec4 (TangentSpace I₄ : M → Type _))
variable (hg : g.toPseudoRiemannianMetric.Compatible D)
variable (hs : ∀ U : Set M, IsOpen U → ContMDiffCovariantDerivativeOn Vec4 ∞ D.toFun U) (ht : D.torsion = 0)
variable (hR : ∀ p : M, ricciTensor D hs ht p = 0)
local notation "Fld" => PseudoRiemannianMetric.TangentField I₄ M
/-- Differentiability of a tangent field as a section. -/
abbrev Diff (A : Fld) (p : M) : Prop :=
  MDifferentiableAt I₄ (𝓘(ℝ,Vec4)).tangent (fun q => TotalSpace.mk' Vec4 q (A q)) p
/-- Smoothness on the chosen open set as a tangent-bundle section. -/
abbrev Smooth (A : Fld) (U : Set M) : Prop :=
  ContMDiffOn I₄ (𝓘(ℝ,Vec4)).tangent ∞ (fun q => TotalSpace.mk' Vec4 q (A q)) U
local notation "R0" => riemannOnFields D hs ht
local notation "R1" => firstOnFields D hs ht
local notation "G" => g.toPseudoRiemannianMetric

include hg hR in
/-- The first covariant derivative respects the lowered curvature pair permutation. -/
theorem firstPermutation {p : M} (S A X Y Z : Fld) (dA : Diff A p) (dX : Diff X p)
    (dY : Diff Y p) (dZ : Diff Z p) :
    g.form p (R1 S A X Y p) (Z p) = -(g.form p (R1 S Y Z X p) (A p)) := by
  let W (A X Y Z : Fld) := g.toPseudoRiemannianMetric.pairField (R0 A X Y) Z
  have perm (A X Y Z : Fld) : W A X Y Z = -(W Y Z X A) := by
    funext q
    have sym := loweredRiemann_isWeylAt g D hs ht hg q (hR q)
    exact (sym.alternating_first (A q) (X q) (Y q) (Z q)).trans
      (congrArg Neg.neg (sym.exchange_pairs (X q) (A q) (Y q) (Z q)))
  have wp (a x y z : TangentSpace I₄ p) : g.form p (curvatureTensor D hs ht p a x y) z =
      - g.form p (curvatureTensor D hs ht p y z x) a := by
    have sym := loweredRiemann_isWeylAt g D hs ht hg p (hR p)
    exact (sym.alternating_first a x y z).trans (congrArg Neg.neg (sym.exchange_pairs x a y z))
  have dr (A X Y : Fld) (a : Diff A p) (x : Diff X p) (y : Diff Y p) : Diff (R0 A X Y) p :=
    ManifoldCurvatureDerivative.riemannOnFields_mdifferentiableAt G D hg ht (chartAt Vec4 p)
      (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p) A X Y a x y
  have pf : mvfderiv I₄ (W A X Y Z) p (S p) = -(mvfderiv I₄ (W Y Z X A) p (S p)) := by
    rw [perm A X Y Z,mvfderiv_neg]; rfl
  change mfderiv I₄ 𝓘(ℝ,ℝ) (g.toPseudoRiemannianMetric.pairField (R0 A X Y) Z) p (S p) =
    -(mfderiv I₄ 𝓘(ℝ,ℝ) (g.toPseudoRiemannianMetric.pairField (R0 Y Z X) A) p (S p)) at pf
  rw [hg p _ _ (dr A X Y dA dX dY) dZ,hg p _ _ (dr Y Z X dY dZ dX) dA,
    g.symmetric p (D Z p (S p)) _,g.symmetric p (D A p (S p)) _] at pf
  simp only [firstOnFields,covariantCurvatureEndomorphism_apply,map_sub,sub_apply]
  change _ + g.form p (curvatureTensor D hs ht p (A p) (X p) (Y p)) (D Z p (S p)) =
    -(_ + g.form p (curvatureTensor D hs ht p (Y p) (Z p) (X p)) (D A p (S p))) at pf
  linarith only [pf,wp (D A p (S p)) (X p) (Y p) (Z p),wp (A p) (D X p (S p)) (Y p) (Z p),
    wp (A p) (X p) (D Y p (S p)) (Z p),wp (A p) (X p) (Y p) (D Z p (S p))]

include hg hR in
/-- The complete moving-frame inverse-metric contraction of the vacuum divergence. -/
theorem weightedFirst {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    (F : Fin 4 → Fld) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (hb : ∀ i, b i = F i p) (df : ∀ i, Diff (F i) p)
    (X Y Z : Fld) (hX : Smooth X U) (hY : Smooth Y U) (hZ : Smooth Z U) :
    ∑ i : Fin 4, ∑ j : Fin 4, ((gramFields G F p)⁻¹ j i) *
      g.form p (R1 (F i) (F j) X Y p) (Z p) = 0 := by
  classical
  let Q := covariantCurvatureEndomorphism D hs ht Y Z X p
  have d (V : Fld) (h : Smooth V U) : Diff V p :=
    ((h p hp).contMDiffAt (o.mem_nhds hp)).mdifferentiableAt (by simp)
  have k (i j : Fin 4) : g.form p (R1 (F i) (F j) X Y p) (Z p) =
      -g.form p (Q (F i p)) (F j p) :=
    firstPermutation g D hg hs ht hR (F i) (F j) X Y Z (df j) (d X hX) (d Y hY) (d Z hZ)
  have co (i : Fin 4) :
      (∑ j : Fin 4, ((gramFields G F p)⁻¹ j i) * g.form p (Q (F i p)) (F j p)) =
      b.coord i (Q (b i)) := by
    have h := congrArg (fun l : Module.Dual ℝ (TangentSpace I₄ p) => l (Q (b i)))
      ((g.toPseudoRiemannianMetric.musical p).apply_symm_apply (b.coord i))
    change g.form p ((g.toPseudoRiemannianMetric.musical p).symm (b.coord i)) (Q (b i)) = _ at h
    rw [g.symmetric] at h
    rw [←h,←raisedFields_in_basis G F b hb,hb i]
    simp only [raisedFields,map_sum,map_smul,smul_eq_mul]
  have tr : LinearMap.trace ℝ _ Q.toLinearMap = 0 :=
    ManifoldVacuumBianchi.curvatureDivergence_eq_zero_of_ricciFlat g D hg ht hs hR o hp
      Y Z X hY hZ hX
  rw [LinearMap.trace_eq_matrix_trace ℝ b] at tr
  change (∑ i : Fin 4, LinearMap.toMatrix b b Q.toLinearMap i i) = 0 at tr
  simp_rw [k,mul_neg,Finset.sum_neg_distrib,co]
  rw [neg_eq_zero]
  calc
    _ = ∑ i : Fin 4, LinearMap.toMatrix b b Q.toLinearMap i i := Finset.sum_congr rfl fun i _ => by
      rw [LinearMap.toMatrix_apply]; rfl
    _ = 0 := tr


omit [IsManifold I₄ ∞ M] in
/-- Freeze only the coefficient first jets at the evaluation point. The sum itself
must vanish as a function on a neighborhood. -/
private theorem weightedRate {p : M} (J L : Fin 4 → Fin 4 → M → ℝ)
    (hz : ∀ i j, HasMFDerivAt I₄ 𝓘(ℝ,ℝ) (J i j) p 0)
    (hd : ∀ i j, MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (L i j) p)
    (he : ∀ᶠ q in 𝓝 p, (∑ i : Fin 4, ∑ j : Fin 4, J i j q * L i j q) = 0)
    (t : TangentSpace I₄ p) :
    (∑ i : Fin 4, ∑ j : Fin 4, J i j p * mvfderiv I₄ (L i j) p t) = 0 := by
  classical
  let P (i j : Fin 4) := J i j * L i j
  have dd (i j : Fin 4) : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (P i j) p :=
    (hz i j).mdifferentiableAt.mul (hd i j)
  have term (i j : Fin 4) : mvfderiv I₄ (P i j) p t = J i j p * mvfderiv I₄ (L i j) p t := by
    dsimp only [P]
    rw [mvfderiv_mul (hz i j).mdifferentiableAt (hd i j)]
    simp only [add_apply,smul_apply,smul_eq_mul]
    have zero : mvfderiv I₄ (J i j) p t = 0 := by
      change (mfderiv I₄ 𝓘(ℝ,ℝ) (J i j) p) t = 0
      rw [(hz i j).mfderiv]; rfl
    rw [zero]; ring
  have ev : (∑ i : Fin 4, ∑ j : Fin 4, P i j) =ᶠ[𝓝 p] (fun _ : M => (0:ℝ)) := by
    filter_upwards [he] with q hq
    simpa only [Finset.sum_apply,P,Pi.mul_apply] using hq
  have dz : mvfderiv I₄ (∑ i : Fin 4, ∑ j : Fin 4, P i j) p t = 0 := by
    change mfderiv I₄ 𝓘(ℝ,ℝ) _ p t = 0
    rw [ev.mfderiv_eq,mfderiv_const]; rfl
  have ex (i : Fin 4) := ScalarFirstJet.rate_sum (I := I₄) (P i) (dd i) t
  rw [ScalarFirstJet.rate_sum _ (fun i => MDifferentiableAt.sum fun j _ => dd i j) t] at dz
  simpa only [ex,term] using dz


include hg hR in
/-- The genuinely differentiated divergence in a basis whose connection first jet
vanishes. Neither its Gram matrix nor its dual is assumed constant in a neighborhood. -/
theorem weightedSecond {U : Set M} (o : IsOpen U) {p : M} (hp : p ∈ U)
    (F : Fin 4 → Fld) (b : Module.Basis (Fin 4) ℝ (TangentSpace I₄ p))
    (val : ∀ i, F i p = b i) (sm : ∀ i, Smooth (F i) U) (normal : ∀ i, D (F i) p = 0)
    (S X Y Z : Fld) (hS : Smooth S U) (hX : Smooth X U) (hY : Smooth Y U) (hZ : Smooth Z U) :
    ∑ i : Fin 4, ∑ j : Fin 4, ((gramFields G F p)⁻¹ j i) *
      g.form p (secondOnFields D hs ht S (F i) (F j) X Y p) (Z p) = 0 := by
  classical
  let J (i j : Fin 4) (q : M) : ℝ := (gramFields G F q)⁻¹ j i
  let L (i j : Fin 4) := g.toPseudoRiemannianMetric.pairField (R1 (F i) (F j) X Y) Z
  have d {q : M} (hq : q ∈ U) (A : Fld) (hA : Smooth A U) : Diff A q :=
    ((hA q hq).contMDiffAt (o.mem_nhds hq)).mdifferentiableAt (by simp)
  have dp (i : Fin 4) := d hp (F i) (sm i)
  have frame := moving_frame_metric G D hg b F val dp normal
  have Rsm (i j : Fin 4) : Smooth (R1 (F i) (F j) X Y) U :=
    firstOnFields_contMDiffOn D hs ht o _ _ _ _ (sm i) (sm j) hX hY
  have Dl (i j : Fin 4) : MDifferentiableAt I₄ 𝓘(ℝ,ℝ) (L i j) p :=
    g.toPseudoRiemannianMetric.pairField_mdifferentiableAt _ _ p (d hp _ (Rsm i j)) (d hp Z hZ)
  have zeroNear : ∀ᶠ q in 𝓝 p, (∑ i : Fin 4, ∑ j : Fin 4, J i j q * L i j q) = 0 := by
    filter_upwards [frame.1,o.mem_nhds hp] with q hq hUq
    obtain ⟨B,hB⟩ := hq
    exact weightedFirst g D hg hs ht hR o hUq F B hB (fun i => d hUq _ (sm i)) X Y Z hX hY hZ
  have rate := weightedRate J L (fun i j => frame.2 j i) Dl zeroNear (S p)
  have smA (A : Fld) (hA : Smooth A U) : Smooth (along D S A) U := along_contMDiffOn D hs o S A hS hA
  have gr := ManifoldCurvatureDerivative.riemannOnFields_mdifferentiableAt G D hg ht (chartAt Vec4 p)
    (IsManifold.chart_mem_maximalAtlas p) (mem_chart_source Vec4 p)
  have ten := covariantCurvatureEndomorphism_tensorial_first D hs ht gr X Y (d hp _ hX) (d hp _ hY)
  let K := TensorialAt.mkHom (fun B => covariantCurvatureEndomorphism D hs ht B X Y p) p ten
  have zA (j : Fin 4) : along D S (F j) p = 0 := by
    change D (F j) p (S p) = 0; rw [normal j]; rfl
  have zB (i j : Fin 4) : R1 (F i) (along D S (F j)) X Y p = 0 := by
    have h : K (along D S (F j) p) = covariantCurvatureEndomorphism D hs ht (along D S (F j)) X Y p :=
      TensorialAt.mkHom_apply ten (d hp _ (smA _ (sm j)))
    rw [zA,map_zero] at h
    exact congrArg (fun A : TangentSpace I₄ p →L[ℝ] TangentSpace I₄ p => A (F i p)) h.symm
  have zT (i j : Fin 4) : R1 (along D S (F i)) (F j) X Y p = 0 := by
    change covariantCurvatureEndomorphism D hs ht (F j) X Y p (along D S (F i) p) = 0
    rw [zA,map_zero]
  let V (A B C : Fld) (i j : Fin 4) := g.form p (R1 (F i) (F j) A B p) (C p)
  let H (i j : Fin 4) := g.form p (secondOnFields D hs ht S (F i) (F j) X Y p) (Z p)
  have entry (i j : Fin 4) : mvfderiv I₄ (L i j) p (S p) = H i j + V (along D S X) Y Z i j +
      V X (along D S Y) Z i j + V X Y (along D S Z) i j := by
    change mfderiv I₄ 𝓘(ℝ,ℝ) (g.toPseudoRiemannianMetric.pairField _ _) p (S p) = _
    rw [hg p _ _ (d hp _ (Rsm i j)) (d hp Z hZ),g.symmetric p (D Z p (S p)) _]
    simp only [H,V,secondOnFields,Pi.sub_apply,zT,zB,sub_zero,map_sub,sub_apply]
    unfold along
    ring_nf
  have corr (A B C : Fld) (a : Smooth A U) (bb : Smooth B U) (c : Smooth C U) :
      (∑ i : Fin 4, ∑ j : Fin 4, J i j p * V A B C i j) = 0 :=
    weightedFirst g D hg hs ht hR o hp F b (fun i => (val i).symm) dp A B C a bb c
  simp_rw [entry,mul_add,Finset.sum_add_distrib] at rate
  rw [corr _ _ _ (smA _ hX) hY hZ,corr _ _ _ hX (smA _ hY) hZ,corr _ _ _ hX hY (smA _ hZ)] at rate
  simpa only [add_zero] using rate

end TruthMines.BlackHoleUniqueness.ManifoldVacuumCurvatureWave.DivergenceHessian
