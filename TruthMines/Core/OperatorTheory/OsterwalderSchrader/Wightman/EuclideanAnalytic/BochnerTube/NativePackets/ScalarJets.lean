module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.StrongJets
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Mixed scalar coordinate Cauchy estimates and exact several-variable polydisc Taylor expansion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

open Filter Set MeasureTheory Complex
open scoped Topology BigOperators InnerProductSpace Interval NNReal
open TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.TimeTube

noncomputable section
open Filter Set
open scoped Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

variable {E W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℂ W] [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W]

def complexPartial (e : W) (K : W → ℂ) (x : W) : ℂ := fderiv ℂ K x e

def realPartial (e : E) (K : E → ℂ) (x : E) : ℂ := fderiv ℝ K x e

def complexJet (K : W → ℂ) : List W → W → ℂ
  | [] => K
  | e::es => complexPartial e (complexJet K es)

def realJet (K : E → ℂ) : List E → E → ℂ
  | [] => K
  | e::es => realPartial e (realJet K es)

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
private theorem complexPartial_analytic {S : Set W} {K : W → ℂ}
    (hK : AnalyticOnNhd ℂ K S) (e : W) :
    AnalyticOnNhd ℂ (complexPartial e K) S := by
  intro p hp
  let J : (W →L[ℂ] ℂ) →L[ℂ] ℂ := ContinuousLinearMap.apply ℂ ℂ e
  change AnalyticAt ℂ (J ∘ fderiv ℂ K) p
  exact (J.analyticAt _).comp (hK.fderiv p hp)

omit [NormedSpace ℝ W] [IsScalarTower ℝ ℂ W] in
private theorem complexJet_analytic {S : Set W} {K : W → ℂ}
    (hK : AnalyticOnNhd ℂ K S) (es : List W) :
    AnalyticOnNhd ℂ (complexJet K es) S := by
  induction es with
  | nil => exact hK
  | cons e es ih => exact complexPartial_analytic ih e

private theorem affinePartial (I : E →L[ℝ] W) (c : W) {K : W → ℂ}
    {x : E} (e : E) (hK : AnalyticAt ℂ K (I x+c)) :
    realPartial e (fun y => K (I y+c)) x = complexPartial (I e) K (I x+c) := by
  have hF : HasFDerivAt K (fderiv ℂ K (I x+c)) (I x+c) :=
    hK.differentiableAt.hasFDerivAt
  have hI : HasFDerivAt (fun y => I y+c) I x := (I.hasFDerivAt (x := x)).add_const c
  have hd := (hF.restrictScalars ℝ).comp x hI
  exact congrArg (fun A : E →L[ℝ] ℂ => A e) hd.fderiv

/-- The exact real mixed jets used by the norm argument are restrictions
of the complex Taylor jets, on each actual doubled holomorphic chart. -/
theorem realJet_affine_eq_complexJet (I : E →L[ℝ] W) (c : W)
    {S : Set W} (hS : IsOpen S) {K : W → ℂ} (hK : AnalyticOnNhd ℂ K S)
    (es : List E) :
    EqOn (realJet (fun x => K (I x+c)) es)
      (fun x => complexJet K (es.map I) (I x+c)) ((fun x => I x+c) ⁻¹' S) := by
  have hU : IsOpen ((fun y : E => I y+c) ⁻¹' S) :=
    hS.preimage (I.continuous.add continuous_const)
  induction es with
  | nil => exact fun _ _ => rfl
  | cons e es ih =>
    intro x hx
    have he : realJet (fun x => K (I x+c)) es =ᶠ[𝓝 x]
        (fun x => complexJet K (es.map I) (I x+c)) := by
      filter_upwards [hU.mem_nhds hx] with y hy
      exact ih hy
    change realPartial e (realJet (fun x => K (I x+c)) es) x =
      complexPartial (I e) (complexJet K (es.map I)) (I x+c)
    have heq : realPartial e (realJet (fun x => K (I x+c)) es) x =
        realPartial e (fun x => complexJet K (es.map I) (I x+c)) x :=
      congrArg (fun A : E →L[ℝ] ℂ => A e) he.fderiv_eq
    exact heq.trans (affinePartial I c e (complexJet_analytic hK _ _ hx))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets



noncomputable section
open Filter Set
open scoped Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]

private def complexLine (x e : W) (z : ℂ) : W := x+z • e

private theorem derivative_complexLine (x e : W) (z : ℂ) :
    HasDerivAt (complexLine x e) e z := by
  let L : ℂ →L[ℂ] W := (ContinuousLinearMap.id ℂ ℂ).smulRight e
  change HasDerivAt (fun t : ℂ => x+t • e) e z
  simpa only [L,ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.id_apply,one_smul]
    using (show HasDerivAt L (L 1) z from L.hasDerivAt).const_add x

private theorem complexLine_partial {K : W → ℂ} (x e : W) (z : ℂ)
    (hK : AnalyticAt ℂ K (complexLine x e z)) :
    deriv (K ∘ complexLine x e) z = complexPartial e K (complexLine x e z) :=
  (hK.differentiableAt.hasFDerivAt.comp_hasDerivAt z (derivative_complexLine x e z)).deriv

private theorem complexLine_jet {K : W → ℂ} {U : Set W} (hU : IsOpen U)
    (hK : AnalyticOnNhd ℂ K U) (x e : W) (n : ℕ) :
    EqOn (iteratedDeriv n (K ∘ complexLine x e))
      (complexJet K (List.replicate n e) ∘ complexLine x e) (complexLine x e ⁻¹' U) := by
  have hOpen : IsOpen (complexLine x e ⁻¹' U) := by
    apply hU.preimage
    exact continuous_const.add (continuous_id.smul continuous_const)
  induction n with
  | zero => simp only [iteratedDeriv_zero,List.replicate_zero,complexJet]; exact fun _ _ => rfl
  | succ n ih =>
    intro z hz
    have he : iteratedDeriv n (K ∘ complexLine x e) =ᶠ[𝓝 z]
        complexJet K (List.replicate n e) ∘ complexLine x e := by
      filter_upwards [hOpen.mem_nhds hz] with y hy
      exact ih hy
    rw [iteratedDeriv_succ,he.deriv_eq,List.replicate_succ]
    exact complexLine_partial x e z (complexJet_analytic hK _ _ hz)

/-- The scalar repeated coordinate Taylor coefficient on an actual
complex disc, suitable for the Gram jet/Cauchy induction in the full
doubled polydisc. -/
private theorem complexLine_jet_cauchy {K : W → ℂ} {U : Set W} (hU : IsOpen U)
    (hK : AnalyticOnNhd ℂ K U) (x e : W) {r M : ℝ} (hr : 0 < r)
    (hB : MapsTo (complexLine x e) (Metric.closedBall 0 r) U)
    (hM : ∀ z ∈ Metric.closedBall (0:ℂ) r, ‖K (complexLine x e z)‖ ≤ M)
    (n : ℕ) :
    ‖complexJet K (List.replicate n e) x‖ ≤ (n.factorial:ℝ)*M/r^n := by
  have hCenter : complexLine x e (0:ℂ) = x := by simp [complexLine]
  have hz : (0:ℂ) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr.le
  have hEq := complexLine_jet hU hK x e n (hB hz)
  let f := K ∘ complexLine x e
  have hDiff : DiffContOnCl ℂ f (Metric.ball (0:ℂ) r) := by
    have hClosed : closure (Metric.ball (0:ℂ) r) ⊆ Metric.closedBall 0 r :=
      closure_minimal Metric.ball_subset_closedBall Metric.isClosed_closedBall
    have hLineD : Differentiable ℂ (complexLine x e) := fun z => (derivative_complexLine x e z).differentiableAt
    exact ⟨(hK.differentiableOn.comp hLineD.differentiableOn
      (fun _ hz => hB (Metric.ball_subset_closedBall hz))),
      hK.continuousOn.comp hLineD.continuous.continuousOn (fun _ hz => hB (hClosed hz))⟩
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hr hDiff
    (fun y hy => hM y (Metric.sphere_subset_closedBall hy))
  rw [show (complexJet K (List.replicate n e)) x = iteratedDeriv n f 0 from
    by simpa only [f,Function.comp_apply,hCenter] using hEq.symm]
  exact h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets


noncomputable section
open Set Filter
open scoped Topology BigOperators
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

def polyMixedDirections {d : ℕ} (a : Fin d → ℕ) : List (Fin d) → List (Fin d → ℂ)
  | [] => []
  | i :: l => List.replicate (a i) ((Pi.single i (1:ℂ))) ++ polyMixedDirections a l

def polyBox {d : ℕ} (c : Fin d → ℂ) (r : Fin d → ℝ) : Set (Fin d → ℂ) :=
  {z | ∀ i, ‖z i-c i‖ ≤ r i}

private theorem complexJet_append_eq {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (K : W → ℂ) (l r : List W) :
    complexJet K (l++r) = complexJet (complexJet K r) l := by
  induction l with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append,complexJet,ih]

/-- The coefficient bound over a genuine doubled polydisc is a finite
iteration of one-variable Cauchy estimates. Each processed coordinate
is exactly at its Taylor center; the other coordinates retain their
original radii. The index order is the actual mixed directional list. -/
theorem poly_mixed_jet_cauchy {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {K : (Fin d → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U) {c : Fin d → ℂ}
    {r : Fin d → ℝ} (hr : ∀ i, 0 < r i) (hBox : polyBox c r ⊆ U)
    {M : ℝ} (hM : ∀ z ∈ polyBox c r, ‖K z‖ ≤ M)
    (a : Fin d → ℕ) (l : List (Fin d)) (hl : l.Nodup) :
    ∀ z ∈ polyBox c r, (∀ i ∈ l, z i = c i) →
      ‖complexJet K (polyMixedDirections a l) z‖ ≤
        M * (l.map (fun i => ((a i).factorial:ℝ)/r i^(a i))).prod := by
  classical
  induction l with
  | nil =>
    intro z hz _
    simpa only [polyMixedDirections,complexJet,List.map_nil,List.prod_nil,mul_one] using hM z hz
  | cons i l ih =>
    intro z hz hc
    let G := complexJet K (polyMixedDirections a l)
    let Q := (l.map fun j => ((a j).factorial:ℝ)/r j^(a j)).prod
    have hN := List.nodup_cons.mp hl
    have hci : z i = c i := hc i (List.mem_cons_self)
    have hB (t : ℂ) (ht : t ∈ Metric.closedBall (0:ℂ) (r i)) :
        complexLine z ((Pi.single i (1:ℂ))) t ∈ polyBox c r := by
      intro j
      by_cases hj : j = i
      · subst j
        simp only [complexLine, Pi.single_apply, Pi.add_apply, Pi.smul_apply, ite_true,
          smul_eq_mul,mul_one,hci,add_sub_cancel_left]
        simpa only [Metric.mem_closedBall,dist_zero_right] using ht
      · simpa only [complexLine,Pi.single_apply,Pi.add_apply,Pi.smul_apply,ite_eq_right hj,
          smul_zero,add_zero] using hz j
    have hCoeff : ‖complexJet G (List.replicate (a i) ((Pi.single i (1:ℂ)))) z‖ ≤
        ((a i).factorial:ℝ)*(M*Q)/r i^(a i) := by
      apply complexLine_jet_cauchy hU (complexJet_analytic hK _) z ((Pi.single i (1:ℂ)))
        (hr i) (fun t ht => hBox (hB t ht)) (fun t ht => ?_)
      apply ih hN.2 _ (hB t ht)
      intro j hj
      have hji : j ≠ i := fun he => hN.1 (he ▸ hj)
      simpa only [complexLine,Pi.single_apply,Pi.add_apply,Pi.smul_apply,ite_eq_right hji,
        smul_zero,add_zero] using hc j (List.mem_cons_of_mem _ hj)
    rw [polyMixedDirections,complexJet_append_eq]
    refine hCoeff.trans_eq ?_
    simp only [Q,List.map_cons,List.prod_cons]
    ring

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
theorem summable_coordinate_geometric {d : ℕ} (r : Fin d → ℝ)
    (hr₀ : ∀ i, 0 ≤ r i) (hr : ∀ i, r i < 1) :
    Summable (fun a : Fin d → ℕ => ∏ i, r i ^ a i) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℕ)
    let w (a : Fin d → ℕ) := ∏ i, r i.succ ^ a i
    have hw := ih (fun i => r i.succ) (fun i => hr₀ _) (fun i => hr _)
    apply e.summable_iff.mp
    have hE : (fun p : ℕ × (Fin d → ℕ) => ∏ i, r i ^ e p i) =
        fun p => r 0 ^ p.1 * w p.2 := by
      funext p
      rw [Fin.prod_univ_succ]
      rfl
    change Summable (fun p : ℕ × (Fin d → ℕ) => ∏ i, r i ^ e p i)
    rw [hE]
    have hnn (p : ℕ × (Fin d → ℕ)) : 0 ≤ r 0^p.1 * w p.2 :=
      mul_nonneg (pow_nonneg (hr₀ 0) _) (Finset.prod_nonneg (fun i _ => pow_nonneg (hr₀ i.succ) _))
    refine (summable_prod_of_nonneg hnn).mpr ⟨fun k : ℕ => hw.mul_left (r 0 ^ k),?_⟩
    have he (k : ℕ) : (∑' a, r 0 ^ k * w a) = r 0 ^ k * ∑' a, w a := tsum_mul_left
    simp_rw [he]
    exact (summable_geometric_of_lt_one (hr₀ 0) (hr 0)).mul_right _


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
open Set Filter
open scoped BigOperators Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

private abbrev coordTail {m d : ℕ} (e : Fin (m+1) ↪ Fin d) : Fin m ↪ Fin d :=
  (Fin.succEmb m).trans e

def coordinateMultiplicity {m d : ℕ} (e : Fin m ↪ Fin d) (a : Fin m → ℕ)
    (i : Fin d) : ℕ := by
  classical
  exact if h : i ∈ range e then a h.choose else 0

private theorem multiplicity_apply {m d : ℕ} (e : Fin m ↪ Fin d) (a : Fin m → ℕ)
    (j : Fin m) : coordinateMultiplicity e a (e j) = a j := by
  have h : e j ∈ range e := mem_range_self j
  rw [coordinateMultiplicity, dif_pos h]
  have he := (e.injective h.choose_spec : h.choose = j)
  rw [he]

def coordList {m d : ℕ} (e : Fin m ↪ Fin d) : List (Fin d) :=
  (List.ofFn fun j => e j).reverse

private theorem mem_coordList {m d : ℕ} (e : Fin m ↪ Fin d) (i : Fin d) :
    i ∈ coordList e ↔ i ∈ range e := by
  rw [coordList,List.mem_reverse,List.mem_ofFn']

private theorem coordList_succ {m d : ℕ} (e : Fin (m+1) ↪ Fin d) :
    coordList e = coordList (coordTail e) ++ [e 0] := by
  simp only [coordList,List.ofFn_succ,List.reverse_cons,coordTail]
  rfl

private theorem directions_list_congr {d : ℕ} {a b : Fin d → ℕ} (l : List (Fin d))
    (h : ∀ i ∈ l, a i = b i) :
    polyMixedDirections a l = polyMixedDirections b l := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [polyMixedDirections,polyMixedDirections,h i List.mem_cons_self]
    exact congrArg _ (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

private theorem directions_list_append {d : ℕ} (a : Fin d → ℕ) (l r : List (Fin d)) :
    polyMixedDirections a (l++r) = polyMixedDirections a l ++ polyMixedDirections a r := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.cons_append,polyMixedDirections,ih,List.append_assoc]

def polydiscDirections {m d : ℕ} (e : Fin m ↪ Fin d) (a : Fin m → ℕ) : List (Fin d → ℂ) :=
  polyMixedDirections (coordinateMultiplicity e a) (coordList e)

private theorem polydiscDirections_succ {m d : ℕ} (e : Fin (m+1) ↪ Fin d)
    (b : ℕ) (a : Fin m → ℕ) :
    polydiscDirections e (Fin.cons b a) =
      polydiscDirections (coordTail e) a ++ List.replicate b ((Pi.single (e 0) (1:ℂ))) := by
  rw [polydiscDirections,coordList_succ,directions_list_append]
  have h : polyMixedDirections (coordinateMultiplicity e (Fin.cons b a)) (coordList (coordTail e)) =
      polydiscDirections (coordTail e) a := by
    apply directions_list_congr
    intro i hi
    obtain ⟨j,rfl⟩ := (mem_coordList (coordTail e) i).1 hi
    change coordinateMultiplicity e (Fin.cons b a) (e j.succ) = coordinateMultiplicity (coordTail e) a ((coordTail e) j)
    simp only [multiplicity_apply,Fin.cons_succ]
  rw [h]
  simp only [polyMixedDirections,List.append_nil,multiplicity_apply,Fin.cons_zero]

def freezeCoords {m d : ℕ} (e : Fin m ↪ Fin d) (c x : Fin d → ℂ) :
    Fin d → ℂ := by
  classical
  exact fun i => if i ∈ range e then c i else x i

private theorem freezeCoords_mem {m d : ℕ} (e : Fin m ↪ Fin d) {c x : Fin d → ℂ}
    (hx : x ∈ polyBox c (fun _ => 1)) :
    freezeCoords e c x ∈ polyBox c (fun _ => 1) := by
  intro i
  by_cases hi : i ∈ range e
  · simp [freezeCoords,hi]
  · simpa only [freezeCoords,if_neg hi] using hx i

private theorem freezeCoords_succ {m d : ℕ} (e : Fin (m+1) ↪ Fin d) (c x : Fin d → ℂ) :
    freezeCoords e c x =
      freezeCoords (coordTail e) c (Function.update x (e 0) (c (e 0))) := by
  classical
  funext i
  by_cases hi : i ∈ range (coordTail e)
  · obtain ⟨j,rfl⟩ := hi
    have h : (coordTail e) j ∈ range e := ⟨j.succ,rfl⟩
    simp [freezeCoords,h,mem_range_self]
  · by_cases h0 : i = e 0
    · subst i; simp [freezeCoords,hi,mem_range_self]
    · have h : i ∉ range e := by
        rintro ⟨j,hj⟩
        have hn (z : Fin (m+1)) : e z ≠ i :=
          Fin.cases (fun hEq => h0 hEq.symm) (fun z hEq => hi ⟨z,hEq⟩) z
        exact hn j hj
      simp only [freezeCoords,ite_eq_right hi,ite_eq_right h,Function.update_of_ne h0]

theorem unit_coordinate_bound {m d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {K : (Fin d → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U) {c x : Fin d → ℂ}
    (hBox : polyBox c (fun _ => 1) ⊆ U) (hx : x ∈ polyBox c (fun _ => 1))
    {M : ℝ} (hM : ∀ y ∈ polyBox c (fun _ => 1), ‖K y‖ ≤ M)
    (e : Fin m ↪ Fin d) (a : Fin m → ℕ) :
    ‖complexJet K (polydiscDirections e a) (freezeCoords e c x)‖ ≤
      M * ∏ j, ((a j).factorial : ℝ) := by
  classical
  have hN : (coordList e).Nodup :=
    List.nodup_reverse.2 (List.nodup_ofFn_ofInjective e.injective)
  have h := poly_mixed_jet_cauchy hU hK (fun _ => zero_lt_one) hBox hM
    (coordinateMultiplicity e a) (coordList e) hN _ (freezeCoords_mem e hx)
    (fun i hi => if_pos ((mem_coordList e i).1 hi))
  change _ ≤ M * ((coordList e).map (fun i => ((coordinateMultiplicity e a i).factorial:ℝ)/
    1^(coordinateMultiplicity e a i))).prod at h
  simpa only [polydiscDirections,coordList,one_pow,div_one,List.map_reverse,List.prod_reverse,
    List.map_ofFn,Function.comp_apply,multiplicity_apply,List.prod_ofFn] using h

def unitScalarTerm {m d : ℕ} (K : (Fin d → ℂ) → ℂ) (e : Fin m ↪ Fin d)
    (c x : Fin d → ℂ) (a : Fin m → ℕ) : ℂ :=
  complexJet K (polydiscDirections e a) (freezeCoords e c x) *
    ∏ j, (x (e j)-c (e j))^(a j) / ((a j).factorial : ℂ)

private theorem norm_unitScalarTerm_le {m d : ℕ} {K : (Fin d → ℂ) → ℂ}
    (e : Fin m ↪ Fin d) (c x : Fin d → ℂ) (a : Fin m → ℕ) {M : ℝ}
    (h : ‖complexJet K (polydiscDirections e a) (freezeCoords e c x)‖ ≤
      M * ∏ j, ((a j).factorial : ℝ)) :
    ‖unitScalarTerm K e c x a‖ ≤ M * ∏ j, ‖x (e j)-c (e j)‖^(a j) := by
  rw [unitScalarTerm,norm_mul,norm_prod]
  simp only [norm_div,norm_pow,Complex.norm_natCast]
  apply (mul_le_mul_of_nonneg_right h (Finset.prod_nonneg (fun i _ => by positivity))).trans_eq
  rw [mul_assoc,← Finset.prod_mul_distrib]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  field_simp [show ((a i).factorial : ℝ) ≠ 0 by positivity]

theorem polyBox_compact {d : ℕ} (c : Fin d → ℂ) (r : Fin d → ℝ) :
    IsCompact (polyBox c r) := by
  have he : polyBox c r = Set.pi Set.univ
      (fun i => Metric.closedBall (c i) (r i)) := by
    ext x
    simp [polyBox,dist_eq_norm]
  rw [he]
  exact isCompact_univ_pi (fun _ => isCompact_closedBall _ _)

private theorem unit_coordinate_line {d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {K : (Fin d → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    {c x : Fin d → ℂ} (hB : polyBox c (fun _ => 1) ⊆ U)
    (hx : ∀ i, ‖x i - c i‖ < 1) (i : Fin d) :
    HasSum (fun n : ℕ => complexJet K (List.replicate n ((Pi.single i (1:ℂ))))
      (Function.update x i (c i)) * ((x i-c i)^n/((n.factorial:ℕ):ℂ))) (K x) := by
  let y := Function.update x i (c i)
  let L := complexLine y ((Pi.single i (1:ℂ)))
  have hL (t : ℂ) (ht : t ∈ Metric.ball (0:ℂ) 1) : L t ∈ U := by
    apply hB
    intro j
    by_cases hj : j = i
    · subst j
      change ‖y i + t • (Pi.single (M:=fun _ : Fin d => ℂ) i (1:ℂ)) i-c i‖ ≤ 1
      simpa [y,Pi.single_apply,smul_eq_mul] using (Metric.mem_ball.1 ht).le
    · change ‖y j + t • (Pi.single (M:=fun _ : Fin d => ℂ) i (1:ℂ)) j-c j‖ ≤ 1
      simpa [y,Function.update_of_ne hj,Pi.single_apply,hj] using (hx j).le
  have hh : DifferentiableOn ℂ (K ∘ L) (Metric.ball (0:ℂ) 1) := by
    intro t ht
    exact ((hK _ (hL t ht)).differentiableAt.comp t
      (derivative_complexLine y ((Pi.single i (1:ℂ))) t).differentiableAt).differentiableWithinAt
  have hy : L 0 = y := by simp [L,complexLine]
  have hz : L (x i-c i) = x := by
    ext j
    by_cases hj : j = i
    · subst j; simp [L,complexLine,y,Pi.single_apply,smul_eq_mul]
    · simp [L,complexLine,y,Function.update_of_ne hj,Pi.single_apply,hj]
  have hT := Complex.hasSum_taylorSeries_on_ball hh (z := x i-c i)
    (by simpa using hx i)
  change HasSum _ (K (L (x i-c i))) at hT
  rw [hz] at hT
  convert hT using 1
  funext n
  rw [complexLine_jet hU hK y ((Pi.single i (1:ℂ))) n
    (show 0 ∈ L ⁻¹' U from hL 0 (Metric.mem_ball_self zero_lt_one))]
  change _ = (n.factorial : ℂ)⁻¹ • (x i-c i-0)^n •
    complexJet K (List.replicate n ((Pi.single i (1:ℂ)))) (L 0)
  rw [hy]
  simp only [y,sub_zero,smul_eq_mul,div_eq_mul_inv]
  ring

/-- Exact several-variable Taylor equality for arbitrary distinct active
coordinates.  The nested one-variable sums are reassembled only after
the iterated Cauchy estimate proves absolute summability in the product
index. No separate-analyticity assertion at the boundary is used. -/
theorem unit_polydisc_hasSum {m d : ℕ} {U : Set (Fin d → ℂ)} (hU : IsOpen U)
    {K : (Fin d → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    {c x : Fin d → ℂ} (hB : polyBox c (fun _ => 1) ⊆ U)
    (hx : ∀ i, ‖x i - c i‖ < 1) (e : Fin m ↪ Fin d) :
    HasSum (unitScalarTerm K e c x) (K x) := by
  classical
  induction m generalizing K x with
  | zero =>
    have he : freezeCoords e c x = x := by
      funext i
      have h : i ∉ range e := by rintro ⟨j,_⟩; exact Fin.elim0 j
      simp [freezeCoords,h]
    have hf : unitScalarTerm K e c x = fun _ => K x := by
      funext a
      simp [unitScalarTerm,polydiscDirections,coordList,polyMixedDirections,complexJet,he]
    rw [hf]
    simpa using (hasSum_fintype (fun _ : Fin 0 → ℕ => K x))
  | succ m ih =>
    let y := Function.update x (e 0) (c (e 0))
    have hy (i : Fin d) : ‖y i-c i‖ < 1 := by
      by_cases hi : i = e 0
      · subst i; simp [y]
      · simpa [y,Function.update_of_ne hi] using hx i
    have hY (j : Fin m) : y ((coordTail e) j) = x ((coordTail e) j) := by
      apply Function.update_of_ne
      intro hj
      exact Fin.succ_ne_zero j (e.injective hj)
    let G (n : ℕ) := complexJet K (List.replicate n ((Pi.single (e 0) (1:ℂ))))
    let w (n : ℕ) : ℂ := (x (e 0)-c (e 0))^n/((n.factorial:ℕ):ℂ)
    let E : (ℕ × (Fin m → ℕ)) ≃ (Fin (m+1) → ℕ) := Fin.consEquiv (fun _ => ℕ)
    have hTerm (n : ℕ) (a : Fin m → ℕ) :
        unitScalarTerm K e c (x) (E (n,a)) =
          (unitScalarTerm (G n) (coordTail e) c y a) * w n := by
      change unitScalarTerm K e c x (Fin.cons n a) = _
      simp only [unitScalarTerm,polydiscDirections_succ,complexJet_append_eq,freezeCoords_succ,
        Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,G,w]
      have hp : (∏ i : Fin m, (x (e i.succ)-c (e i.succ))^(a i)/((a i).factorial:ℂ)) =
          ∏ i : Fin m, (y ((coordTail e) i)-c ((coordTail e) i))^(a i)/((a i).factorial:ℂ) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [hY]
        rfl
      rw [hp]
      ring
    obtain ⟨M,hM⟩ : ∃ M : ℝ, ∀ y ∈ polyBox c (fun _ => 1), ‖K y‖ ≤ M := by
      exact (polyBox_compact c (fun _ => 1)).exists_bound_of_continuousOn
        (hK.continuousOn.mono hB)
    have hS : Summable (unitScalarTerm K e c x) := by
      refine ((summable_coordinate_geometric (fun j => ‖x (e j)-c (e j)‖)
        (fun _ => norm_nonneg _) (fun j => hx (e j))).mul_left M).of_norm_bounded fun a => ?_
      exact norm_unitScalarTerm_le e c x a
        (unit_coordinate_bound hU hK hB (fun i => (hx i).le) hM e a)
    have hFiber (n : ℕ) :
        HasSum (fun a => unitScalarTerm K e c x (E (n,a))) (G n y*w n) := by
      simp_rw [hTerm]
      have ha : HasSum (unitScalarTerm (G n) (coordTail e) c y) (G n y) :=
        ih (K := G n) (x := y) (complexJet_analytic hK (List.replicate n ((Pi.single (e 0) (1:ℂ)))))
          hy (coordTail e)
      exact ha.mul_right (w n)
    have hP : Summable ((unitScalarTerm K e c x) ∘ E) :=
      (Equiv.summable_iff (f := unitScalarTerm K e c x) E).2 hS
    have hHead : HasSum (fun n => G n y*w n) (K x) :=
      unit_coordinate_line hU hK hB hx (e 0)
    have heq := (hP.hasSum.prod_fiberwise hFiber).unique hHead
    have hA : HasSum ((unitScalarTerm K e c x) ∘ E) (K x) := by
      rw [← heq]
      exact hP.hasSum
    exact (Equiv.hasSum_iff (f := unitScalarTerm K e c x) E).1 hA

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets


noncomputable section
open Set Filter
open scoped BigOperators Topology
namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets

theorem polydiscDirections_by_slots {m d : ℕ} (e : Fin m ↪ Fin d) (a : Fin m → ℕ) :
    polydiscDirections e a =
      ((List.ofFn fun j => List.replicate (a j) ((Pi.single (e j) (1:ℂ)))).reverse).flatten := by
  induction m with
  | zero => simp [polydiscDirections,coordList,polyMixedDirections]
  | succ m ih =>
    have ha : Fin.cons (a 0) (fun j : Fin m => a j.succ) = a := by
      funext j
      refine Fin.cases ?_ (fun i => ?_) j <;> simp
    have h := polydiscDirections_succ e (a 0) (fun j : Fin m => a j.succ)
    rw [ha] at h
    rw [h,ih]
    simp only [List.ofFn_succ,List.reverse_cons,List.flatten_append,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    rfl

theorem map_flatten_for_dirs {X Y : Type*} (f : X → Y) (l : List (List X)) :
    l.flatten.map f = (l.map (List.map f)).flatten := by
  induction l with
  | nil => rfl
  | cons l r ih => simp only [List.flatten_cons,List.map_append,List.map_cons,ih]

theorem map_polydiscDirections {m d : ℕ} {Y : Type*} (F : (Fin d → ℂ) → Y)
    (e : Fin m ↪ Fin d) (a : Fin m → ℕ) :
    (polydiscDirections e a).map F =
      ((List.ofFn fun j => List.replicate (a j) (F ((Pi.single (e j) (1:ℂ))))).reverse).flatten := by
  simp only [polydiscDirections_by_slots,map_flatten_for_dirs,List.map_reverse,List.map_ofFn,
    Function.comp_def,List.map_replicate]

def leftPad {m n : ℕ} (x : Fin m → ℂ) : Fin (m+n) → ℂ :=
  Fin.append x (0 : Fin n → ℂ)

def rightPad {m n : ℕ} (x : Fin n → ℂ) : Fin (m+n) → ℂ :=
  Fin.append (0 : Fin m → ℂ) x

theorem single_leftPad {m n : ℕ} (i : Fin m) :
    (Pi.single (Fin.castAdd n i) (1:ℂ)) = leftPad (n := n) ((Pi.single i (1:ℂ))) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · simp [leftPad,Pi.single_apply,Fin.append_left]
  · have h : Fin.natAdd m k ≠ Fin.castAdd n i := by
      intro h
      have hc := congrArg Fin.val h
      simp at hc
      omega
    simp [leftPad,Pi.single_apply,Fin.append_right,h]

private theorem single_rightPad {m n : ℕ} (i : Fin n) :
    (Pi.single (Fin.natAdd m i) (1:ℂ)) = rightPad (m := m) ((Pi.single i (1:ℂ))) := by
  funext j
  refine Fin.addCases (fun k => ?_) (fun k => ?_) j
  · have h : Fin.castAdd n k ≠ Fin.natAdd m i := by
      intro h
      have hc := congrArg Fin.val h
      simp at hc
      omega
    simp [rightPad,Pi.single_apply,Fin.append_left,h]
  · simp [rightPad,Pi.single_apply,Fin.append_right]

def cutSlotOrder (m n : ℕ) : Fin (n+m) ↪ Fin (m+n) :=
  (finAddFlip : Fin (n+m) ≃ Fin (m+n)).toEmbedding

/-- Iterate genuine coordinate derivatives in right-then-left slot
order, so the strong mixed Gram derivative list is obtained exactly as
left-block directions followed by right-block directions. -/
theorem polydiscDirections_cut {m n : ℕ} (a : Fin m → ℕ) (b : Fin n → ℕ) :
    polydiscDirections (cutSlotOrder m n) (Fin.append b a) =
      (polydiscDirections (Function.Embedding.refl (Fin m)) a).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) b).map (rightPad (m := m)) := by
  rw [polydiscDirections_by_slots,map_polydiscDirections,map_polydiscDirections]
  have h : (fun j : Fin (n+m) => List.replicate ((Fin.append b a) j)
      ((Pi.single ((cutSlotOrder m n) j) (1:ℂ)))) =
      Fin.append (fun i : Fin n => List.replicate (b i) (rightPad (m := m) ((Pi.single i (1:ℂ)))))
        (fun i : Fin m => List.replicate (a i) (leftPad (n := n) ((Pi.single i (1:ℂ))))) := by
    funext j
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · simp [cutSlotOrder,Fin.append_left,single_rightPad]
    · simp [cutSlotOrder,Fin.append_right,single_leftPad]
  rw [h,List.ofFn_fin_append,List.reverse_append,List.flatten_append]
  rfl

def normalizedMonomial {d : ℕ} (a : Fin d → ℕ) (z c : Fin d → ℂ) : ℂ :=
  ∏ i, (z i-c i)^(a i)/((a i).factorial:ℂ)

theorem unitScalarTerm_cut {m n : ℕ} (K : (Fin (m+n) → ℂ) → ℂ)
    (c x : Fin m → ℂ) (e y : Fin n → ℂ) (a : Fin m → ℕ) (b : Fin n → ℕ) :
    unitScalarTerm K (cutSlotOrder m n) (Fin.append c e) (Fin.append x y) (Fin.append b a) =
      complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) a).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) b).map (rightPad (m := m)))
        (Fin.append c e) * (normalizedMonomial a x c * normalizedMonomial b y e) := by
  have h : freezeCoords (cutSlotOrder m n) (Fin.append c e) (Fin.append x y) = Fin.append c e := by
    funext i
    have hSur : Function.Surjective (cutSlotOrder m n) :=
      (show Function.Surjective (finAddFlip : Fin (n+m) ≃ Fin (m+n)) from finAddFlip.surjective)
    exact if_pos (hSur i)
  rw [unitScalarTerm,polydiscDirections_cut,h,Fin.prod_univ_add]
  simp only [cutSlotOrder,Equiv.toEmbedding_apply,finAddFlip_apply_castAdd,finAddFlip_apply_natAdd,
    Fin.append_left,Fin.append_right,normalizedMonomial,mul_comm (normalizedMonomial b y e)]
  ring

/-- Actual equality, not just a bound on mixed derivatives: the doubled
scalar kernel is the absolute tensor-index sum of the two ordered block
Taylor coefficients. Distinct block sizes are allowed when a common
mixed chart is actually available. -/
theorem unit_polydisc_cut_hasSum {m n : ℕ} {U : Set (Fin (m+n) → ℂ)} (hU : IsOpen U)
    {K : (Fin (m+n) → ℂ) → ℂ} (hK : AnalyticOnNhd ℂ K U)
    {c x : Fin m → ℂ} {e y : Fin n → ℂ} (hB : polyBox (Fin.append c e) (fun _ => 1) ⊆ U)
    (hx : ∀ i, ‖x i-c i‖ < 1) (hy : ∀ i, ‖y i-e i‖ < 1) :
    HasSum (fun ab : (Fin m → ℕ) × (Fin n → ℕ) =>
      complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) ab.1).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) ab.2).map (rightPad (m := m)))
        (Fin.append c e) * (normalizedMonomial ab.1 x c * normalizedMonomial ab.2 y e))
      (K (Fin.append x y)) := by
  have hz (i : Fin (m+n)) : ‖(Fin.append x y) i-(Fin.append c e) i‖ < 1 := by
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · simpa only [Fin.append_left] using hx j
    · simpa only [Fin.append_right] using hy j
  let T : ((Fin m → ℕ) × (Fin n → ℕ)) ≃ (Fin (n+m) → ℕ) :=
    (Equiv.prodComm _ _).trans (Fin.appendEquiv n m)
  have h := (Equiv.hasSum_iff
    (f := unitScalarTerm K (cutSlotOrder m n) (Fin.append c e) (Fin.append x y))
    T).2 (unit_polydisc_hasSum hU hK hB hz (cutSlotOrder m n))
  have he : (unitScalarTerm K (cutSlotOrder m n) (Fin.append c e) (Fin.append x y) ∘ T) =
      fun ab => complexJet K
       ((polydiscDirections (Function.Embedding.refl (Fin m)) ab.1).map (leftPad (n := n)) ++
        (polydiscDirections (Function.Embedding.refl (Fin n)) ab.2).map (rightPad (m := m)))
        (Fin.append c e) * (normalizedMonomial ab.1 x c * normalizedMonomial ab.2 y e) := by
    funext ab
    exact unitScalarTerm_cut K c x e y ab.1 ab.2
  rwa [he] at h

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wightman.EuclideanAnalytic.BochnerTube.NativePackets.ComplexJets
