module

public import TruthMines.Core.Geometry.Lorentzian.ChartCurvature
public import TruthMines.Core.Geometry.Hodge.ChernWeil.SmoothForm
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! # Covariant differentiation of the native real differential forms

The connection derivative is computed in an actual chart and then shown
to agree with the derivative on arbitrary differentiable field germs.
The torsion-free connection recovers the native exterior derivative.
-/

@[expose] public noncomputable section

open Bundle Filter Set IsManifold
open scoped Manifold ContDiff BigOperators Topology
namespace TruthMines.Core.Geometry.Lorentzian

open TruthMines.Core.Geometry.Hodge

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

local notation "I₀" => 𝓘(ℝ,E)
local notation "Conn" => CovariantDerivative I₀ E (TangentSpace I₀ : M → Type _)
local notation "Field" => PseudoRiemannianMetric.TangentField I₀ M

/-- Evaluation of a native form in the actual chart, pulled back from the
actual tangent field. -/
theorem chartForm_at {k : ℕ} (A : CoefficientFormField E M ℝ k)
    (x q : M) (hq : q ∈ (chartAt E x).source)
    (v : Fin k → TangentSpace I₀ q) :
    chartForm A x (chartAt E x q) (fun i => mvfderiv I₀ (chartAt E x) q (v i)) =
      A q v := by
  let c := chartAt E x
  have hc : c.MDifferentiable I₀ I₀ := mdifferentiable_chart x
  have e := hc.symm_comp_deriv hq
  have h (i : Fin k) :
      mfderiv I₀ I₀ (c.symm : E → M) (c q)
        (mfderiv I₀ I₀ c q (v i)) = v i :=
    DFunLike.congr_fun e (v i)
  change A (c.symm (c q)) (fun i => mfderiv I₀ I₀ (c.symm : E → M) (c q)
    (mfderiv I₀ I₀ c q (v i))) = A q v
  rw [c.left_inv hq]
  exact congrArg (A q) (funext h)

/-- The actual connection derivative of an alternating covariant tensor,
on tangent vectors. The coordinate formula is the induced connection on
the covariant exterior power of the tangent bundle. -/
def covariantFormRate {k : ℕ} (D : Conn) (A : CoefficientSmoothForm E M ℝ k)
    (p : M) (t : TangentSpace I₀ p) (v : Fin k → TangentSpace I₀ p) : ℝ :=
  let c := chartAt E p
  let J : TangentSpace I₀ p →L[ℝ] E := mvfderiv I₀ c p
  let B := chartForm A.field p
  let T := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
  let z := fun i => J (v i)
  fderiv ℝ B (c p) (J t) z -
    ∑ i, B (c p) (Function.update z i (T (z i) (J t)))

/-- A form evaluated on any differentiable tangent-field germs is
differentiable, and the intrinsic covariant rate is the ordinary
derivative minus the connection action in every covariant slot. -/
theorem covariantFormRate_eqAt {k : ℕ} (D : Conn)
    (A : CoefficientSmoothForm E M ℝ k) (p : M)
    (t : TangentSpace I₀ p) (V : Fin k → Field)
    (hV : ∀ i, MDiffAt (T% (V i)) p) :
    MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun q => A.field q (fun i => V i q)) p ∧
    covariantFormRate D A p t (fun i => V i p) =
      mvfderiv I₀ (fun q => A.field q (fun i => V i q)) p t -
        ∑ i, A.field p (Function.update (fun i => V i p) i (D (V i) p t)) := by
  classical
  let c := chartAt E p
  let y := c p
  let J : TangentSpace I₀ p →L[ℝ] E := mvfderiv I₀ c p
  let a := J t
  let B := chartForm A.field p
  let T := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
  let P := fun i (x : E) => AtlasConnection.coordinateVelocity c (V i) (c.symm x)
  let f := fun q => A.field q (fun i => V i q)
  have hp : p ∈ c.source := mem_chart_source E p
  have hy : y ∈ c.target := c.map_source hp
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  have hP (i) : DifferentiableAt ℝ (P i) y := by
    have h := AtlasConnection.coordinateVelocity_mdifferentiable c hc hp (V i) (hV i)
    have h' : MDifferentiableAt I₀ I₀ (AtlasConnection.coordinateVelocity c (V i)) (c.symm y) := by
      change MDifferentiableAt I₀ I₀ _ (c.symm (c p))
      rw [c.left_inv hp]
      exact h
    exact (h'.comp y ((contMDiffAt_symm_of_mem_maximalAtlas hc hy).mdifferentiableAt (by simp))).differentiableAt
  have pval : (fun i => P i y) = fun i => J (V i p) := by
    funext i
    change mvfderiv I₀ c (c.symm (c p)) (V i (c.symm (c p))) = _
    rw [c.left_inv hp]
  have hB : DifferentiableAt ℝ B y :=
    (A.contDiffAt_chartForm p hy).differentiableAt (by simp)
  have heq : (fun x => f (c.symm x)) =ᶠ[𝓝 y] (fun x => B x (fun i => P i x)) := by
    filter_upwards [c.open_target.mem_nhds hy] with z hz
    have h := chartForm_at A.field p (c.symm z) (c.map_target hz) (fun i => V i (c.symm z))
    change B (c (c.symm z)) (fun i => P i z) = f (c.symm z) at h
    rw [c.right_inv hz] at h
    exact h.symm
  have hmd : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) f p := by
    have hflat := hB.continuousAlternatingMap_apply hP
    have hg : MDifferentiableAt I₀ 𝓘(ℝ,ℝ) (fun x => B x (fun i => P i x)) y :=
      hflat.mdifferentiableAt
    have hcomp := hg.comp p ((contMDiffAt_of_mem_maximalAtlas hc hp).mdifferentiableAt (by simp))
    have hEq : ((fun x => B x (fun i => P i x)) ∘ c) =ᶠ[𝓝 p] f := by
      filter_upwards [c.open_source.mem_nhds hp] with q hq
      change B (c q) (fun i => P i (c q)) = f q
      change B (c q) (fun i => mvfderiv I₀ c (c.symm (c q)) (V i (c.symm (c q)))) = f q
      rw [c.left_inv hq]
      exact chartForm_at A.field p q hq (fun i => V i q)
    exact hcomp.congr_of_eventuallyEq hEq.symm
  refine ⟨hmd, ?_⟩
  have ht : AtlasChart.field c a p = t :=
    (AtlasChart.deriv_invertible c hc hp).injective (AtlasChart.push_field c hc a hp)
  have hrate : mvfderiv I₀ f p t =
      fderiv ℝ B y a (fun i => J (V i p)) +
        ∑ i, B y (Function.update (fun i => J (V i p)) i (fderiv ℝ (P i) y a)) := by
    calc
      _ = fderiv ℝ (fun x => f (c.symm x)) y a := by
        rw [← ht]
        exact AtlasChart.rate c hc hp f a
      _ = fderiv ℝ (fun x => B x (fun i => P i x)) y a :=
        congrArg (fun f : E →L[ℝ] ℝ => f a) heq.fderiv_eq
      _ = _ := by
        rw [fderiv_continuousAlternatingMap_apply_apply hB hP, pval]
  have hcslot (i) : J (D (V i) p t) =
      fderiv ℝ (P i) y a + T (J (V i p)) a := by
    change mvfderiv I₀ c p (D (V i) p t) = _
    rw [AtlasChart.projected_covariant_action_vec (Module.finBasis ℝ E) c hc D hp (V i) (hV i)]
    have e : mvfderiv I₀ (AtlasConnection.coordinateVelocity c (V i)) p t =
        fderiv ℝ (P i) y a := by
      rw [← ht]
      exact AtlasChart.rate c hc hp (AtlasConnection.coordinateVelocity c (V i)) a
    rw [e]
    rfl
  have hslot (i) : A.field p (Function.update (fun j => V j p) i (D (V i) p t)) =
      B y (Function.update (fun j => J (V j p)) i (fderiv ℝ (P i) y a)) +
      B y (Function.update (fun j => J (V j p)) i (T (J (V i p)) a)) := by
    rw [← chartForm_at A.field p p hp]
    have eq : (fun j => J (Function.update (fun j => V j p) i (D (V i) p t) j)) =
        Function.update (fun j => J (V j p)) i (J (D (V i) p t)) := by
      funext j
      by_cases h : j = i
      · subst j; simp
      · simp [Function.update_of_ne h]
    change B y (fun j => J (Function.update (fun j => V j p) i (D (V i) p t) j)) = _
    rw [eq, hcslot]
    exact map_add ((B y).toContinuousLinearMap (fun j => J (V j p)) i) _ _
  change fderiv ℝ B y a (fun i => J (V i p)) -
    ∑ i, B y (Function.update (fun j => J (V j p)) i (T (J (V i p)) a)) =
    mvfderiv I₀ f p t - ∑ i, A.field p (Function.update (fun j => V j p) i (D (V i) p t))
  rw [hrate]
  simp_rw [hslot]
  rw [Finset.sum_add_distrib]
  abel

/-- The Christoffel symbol of the actual torsion-free connection is
symmetric in its two chart inputs. -/
theorem torsionFree_symbol (D : Conn) (ht : D.torsion = 0) (p : M) (u v : E) :
    AtlasChart.connectionSymbol (Module.finBasis ℝ E) (chartAt E p) D p u v =
      AtlasChart.connectionSymbol (Module.finBasis ℝ E) (chartAt E p) D p v u := by
  let c := chartAt E p
  have hc : c ∈ IsManifold.maximalAtlas I₀ ∞ M := chart_mem_maximalAtlas p
  have hp : p ∈ c.source := mem_chart_source E p
  rw [AtlasChart.connectionSymbol_apply _ c hc D hp, AtlasChart.connectionSymbol_apply _ c hc D hp]
  have h := D.torsion_eq_zero_iff.mp ht (AtlasChart.field_mdifferentiable c hc v hp)
    (AtlasChart.field_mdifferentiable c hc u hp)
  rw [AtlasChart.field_bracket c hc _ _ hp] at h
  exact congrArg (fun w => mfderiv I₀ I₀ c p w) (sub_eq_zero.mp h)


/-- A two-form is skew in its two actual slots. -/
theorem formTwo_swap {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (A : V [⋀^Fin 2]→L[ℝ] ℝ) (u v : V) : A ![u,v] = -A ![v,u] := by
  have h := A.toAlternatingMap.map_swap ![v,u] (i := 0) (j := 1) (by decide)
  have eq : (![v,u] : Fin 2 → V) ∘ Equiv.swap 0 1 = ![u,v] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [eq] at h
  exact h

/-- An ordinary covector is the same data as a native one-form. -/
def formOne (A : CoefficientSmoothForm E M ℝ 1) (p : M) :
    TangentSpace I₀ p →L[ℝ] ℝ :=
  (A.field p).toContinuousLinearMap (fun _ => 0) 0

@[simp] theorem formOne_apply (A : CoefficientSmoothForm E M ℝ 1) (p : M)
    (v : TangentSpace I₀ p) : formOne A p v = A.field p ![v] := by
  change A.field p (Function.update (fun _ => 0) 0 v) = _
  congr 1
  funext i
  fin_cases i
  simp

/-- In degree one the genuine exterior derivative is the skew part of
the induced torsion-free covariant derivative. -/
theorem exteriorDerivative_one_eq (D : Conn) (ht : D.torsion = 0)
    (A : CoefficientSmoothForm E M ℝ 1) (p : M)
    (u v : TangentSpace I₀ p) :
    A.exteriorDerivative.field p ![u,v] =
      covariantFormRate D A p u ![v] - covariantFormRate D A p v ![u] := by
  let c := chartAt E p
  let B := chartForm A.field p
  let y := c p
  let J : TangentSpace I₀ p →L[ℝ] E := mvfderiv I₀ c p
  let T := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
  have hB : DifferentiableAt ℝ B y :=
    (A.contDiffAt_chartForm p (c.map_source (mem_chart_source E p))).differentiableAt (by simp)
  have hd : A.exteriorDerivative.field p ![u,v] =
      extDeriv B y ![J u,J v] := by
    change extDeriv B y (fun i => J (![u,v] i)) = _
    congr 1
    funext i; fin_cases i <;> rfl
  have rate (w z : TangentSpace I₀ p) :
      covariantFormRate D A p w ![z] =
        fderiv ℝ B y (J w) ![J z] - B y ![T (J z) (J w)] := by
    unfold covariantFormRate
    simp only [Fin.sum_univ_one]
    change fderiv ℝ B y (J w) (fun i => J (![z] i)) -
      B y (Function.update (fun i => J (![z] i)) 0 (T (J z) (J w))) = _
    have h₁ : (fun i => J (![z] i)) = ![J z] := by funext i; fin_cases i; rfl
    have h₂ : Function.update (![J z] : Fin 1 → E) 0 (T (J z) (J w)) =
        ![T (J z) (J w)] := by funext i; fin_cases i; simp
    rw [h₁,h₂]
  rw [hd, extDeriv_apply hB, Fin.sum_univ_two, rate, rate]
  have e₀ : (0 : Fin 2).removeNth (![J u,J v] : Fin 2 → E) = ![J v] := by
    funext i; fin_cases i; rfl
  have e₁ : (1 : Fin 2).removeNth (![J u,J v] : Fin 2 → E) = ![J u] := by
    funext i; fin_cases i; rfl
  rw [e₀,e₁]
  change (-1 : ℤ)^0 • fderiv ℝ (fun x => B x ![J v]) y (J u) +
      (-1 : ℤ)^1 • fderiv ℝ (fun x => B x ![J u]) y (J v) = _
  simp only [pow_zero,pow_one,one_zsmul,neg_one_zsmul]
  rw [fderiv_continuousAlternatingMap_apply_const_apply hB,
    fderiv_continuousAlternatingMap_apply_const_apply hB]
  have hs : T (J v) (J u) = T (J u) (J v) := torsionFree_symbol D ht p _ _
  rw [hs]
  ring

/-- The actual degree-two covariant rate in chart slots. -/
private theorem covariantFormRate_two_chart (D : Conn)
    (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (w u v : TangentSpace I₀ p) :
    let c := chartAt E p
    let B := chartForm A.field p
    let y := c p
    let J : TangentSpace I₀ p →L[ℝ] E := mvfderiv I₀ c p
    let T := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
    covariantFormRate D A p w ![u,v] =
      fderiv ℝ B y (J w) ![J u,J v] -
        (B y ![T (J u) (J w), J v] + B y ![J u,T (J v) (J w)]) := by
  dsimp only
  unfold covariantFormRate
  simp only [Fin.sum_univ_two]
  let c := chartAt E p
  let J : TangentSpace I₀ p →L[ℝ] E := mvfderiv I₀ c p
  let T := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
  have h₀ : (fun i => J (![u,v] i)) = ![J u,J v] := by funext i; fin_cases i <;> rfl
  rw [h₀]
  change _ - (chartForm A.field p (c p) (Function.update (![J u,J v] : Fin 2 → E) 0
      (T (J u) (J w))) + chartForm A.field p (c p) (Function.update (![J u,J v] : Fin 2 → E) 1
      (T (J v) (J w)))) = _
  have h₁ : Function.update (![J u,J v] : Fin 2 → E) 0 (T (J u) (J w)) =
      ![T (J u) (J w),J v] := by funext i; fin_cases i <;> simp <;> rfl
  have h₂ : Function.update (![J u,J v] : Fin 2 → E) 1 (T (J v) (J w)) =
      ![J u,T (J v) (J w)] := by funext i; fin_cases i <;> simp <;> rfl
  rw [h₁,h₂]

/-- In degree two the exterior derivative is the alternating covariant
derivative of the actual tensor under any torsion-free connection. -/
theorem exteriorDerivative_two_eq (D : Conn) (ht : D.torsion = 0)
    (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (u v w : TangentSpace I₀ p) :
    A.exteriorDerivative.field p ![u,v,w] =
      covariantFormRate D A p u ![v,w] - covariantFormRate D A p v ![u,w] +
        covariantFormRate D A p w ![u,v] := by
  let c := chartAt E p
  let B := chartForm A.field p
  let y := c p
  let J : TangentSpace I₀ p →L[ℝ] E := mvfderiv I₀ c p
  let T := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
  have hB : DifferentiableAt ℝ B y :=
    (A.contDiffAt_chartForm p (c.map_source (mem_chart_source E p))).differentiableAt (by simp)
  have hd : A.exteriorDerivative.field p ![u,v,w] =
      extDeriv B y ![J u,J v,J w] := by
    change extDeriv B y (fun i => J (![u,v,w] i)) = _
    congr 1
    funext i; fin_cases i <;> rfl
  rw [hd, extDeriv_apply hB, Fin.sum_univ_three,
    covariantFormRate_two_chart, covariantFormRate_two_chart, covariantFormRate_two_chart]
  have e₀ : (0 : Fin 3).removeNth (![J u,J v,J w] : Fin 3 → E) = ![J v,J w] := by
    funext i; fin_cases i <;> rfl
  have e₁ : (1 : Fin 3).removeNth (![J u,J v,J w] : Fin 3 → E) = ![J u,J w] := by
    funext i; fin_cases i <;> rfl
  have e₂ : (2 : Fin 3).removeNth (![J u,J v,J w] : Fin 3 → E) = ![J u,J v] := by
    funext i; fin_cases i <;> rfl
  rw [e₀,e₁,e₂]
  change (-1 : ℤ)^0 • fderiv ℝ (fun x => B x ![J v,J w]) y (J u) +
      (-1 : ℤ)^1 • fderiv ℝ (fun x => B x ![J u,J w]) y (J v) +
      (-1 : ℤ)^2 • fderiv ℝ (fun x => B x ![J u,J v]) y (J w) = _
  norm_num only [pow_zero,pow_one,one_zsmul,neg_one_zsmul]
  rw [fderiv_continuousAlternatingMap_apply_const_apply hB,
    fderiv_continuousAlternatingMap_apply_const_apply hB,
    fderiv_continuousAlternatingMap_apply_const_apply hB]
  have h₁ : T (J v) (J u) = T (J u) (J v) := torsionFree_symbol D ht p _ _
  have h₂ : T (J w) (J u) = T (J u) (J w) := torsionFree_symbol D ht p _ _
  have h₃ : T (J w) (J v) = T (J v) (J w) := torsionFree_symbol D ht p _ _
  rw [h₁,h₂,h₃, formTwo_swap (B y) (J v) (T (J u) (J w))]
  ring

/-- The covariant derivative of a real two-form remains alternating in the
form arguments. -/
theorem covariantFormRate_two_swap (D : Conn)
    (A : CoefficientSmoothForm E M ℝ 2) (p : M)
    (w u v : TangentSpace I₀ p) :
    covariantFormRate D A p w ![u,v] = -covariantFormRate D A p w ![v,u] := by
  rw [covariantFormRate_two_chart,covariantFormRate_two_chart]
  let c := chartAt E p
  let J : TangentSpace I₀ p →L[ℝ] E := mvfderiv I₀ c p
  let B := chartForm A.field p
  let T := AtlasChart.connectionSymbol (Module.finBasis ℝ E) c D p
  change fderiv ℝ B (c p) (J w) ![J u,J v] -
    (B (c p) ![T (J u) (J w),J v] + B (c p) ![J u,T (J v) (J w)]) =
    -(fderiv ℝ B (c p) (J w) ![J v,J u] -
    (B (c p) ![T (J v) (J w),J u] + B (c p) ![J v,T (J u) (J w)]))
  rw [formTwo_swap (fderiv ℝ B (c p) (J w)) (J u) (J v),
    formTwo_swap (B (c p)) (T (J u) (J w)) (J v),
    formTwo_swap (B (c p)) (J u) (T (J v) (J w))]
  ring

end TruthMines.Core.Geometry.Lorentzian

