module

public import TruthMines.Core.Analysis.HyperbolicPDE.CauchyEuclidean
public import Mathlib.MeasureTheory.Function.Holder
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatially measurable density and anisotropic stiffness on the physical energy domain
-/

@[expose] public section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set MeasureTheory
open scoped ENNReal
open TruthMines.Core.Analysis.HyperbolicPDE.Variational TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave
namespace TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Rough
attribute [local instance] TruthMines.Core.Analysis.HyperbolicPDE.Variational.weakDualNorm
  TruthMines.Core.Analysis.HyperbolicPDE.Variational.weakDualSpace
  TruthMines.Core.Analysis.HyperbolicPDE.Variational.waveFormNorm
  TruthMines.Core.Analysis.HyperbolicPDE.Variational.waveFormSpace
variable {E:Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

abbrev Coefficient (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] := Lp ℝ ∞ (volume:Measure E)

/-- Real scaling of the complex physical field. -/
def pointScale : ℝ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.lsmul ℝ ℝ

/-- Spatial L∞ coefficients act boundedly on physical L² via Hölder multiplication. -/
def scale : Coefficient E →L[ℝ] Pivot E →L[ℝ] Pivot E :=
  pointScale.holderL (μ:=volume) (p:=∞) (q:=2) (r:=2)

def physicalForm : Coefficient E →L[ℝ] Form (Pivot E) :=
  ((ContinuousLinearMap.compL ℝ (Pivot E) (Pivot E) ((Pivot E)→L[ℝ]ℝ)) (innerSL ℝ)).comp scale

private theorem formAE (a:Coefficient E) (u v:Pivot E) :
    (fun x=>inner ℝ ((scale a u) x) (v x)) =ᵐ[volume] fun x=>a x*inner ℝ (u x) (v x) := by
  filter_upwards [pointScale.coeFn_holder (r:=2) a u] with x hx
  change (scale a u) x = (a x) • (u x) at hx
  rw [hx,real_inner_smul_left]

theorem physicalForm_pairing (a:Coefficient E) (u v:Pivot E) :
    physicalForm a u v = ∫ x, a x*inner ℝ (u x) (v x) := by
  change inner ℝ (scale a u) v = _
  rw [L2.inner_def]
  exact integral_congr_ae (formAE a u v)

private theorem form_integrable (a:Coefficient E) (u v:Pivot E) :
    Integrable (fun x=>a x*inner ℝ (u x) (v x)) := (L2.integrable_inner (𝕜:=ℝ) (scale a u) v).congr (formAE a u v)

theorem physicalForm_symmetric (a:Coefficient E) (u v:Pivot E) :
    physicalForm a u v=physicalForm a v u := by
  simp only [physicalForm_pairing]
  exact integral_congr_ae (.of_forall fun x=>congrArg (a x*·) (real_inner_comm _ _))

theorem physicalForm_lower (a:Coefficient E) (c:ℝ) (hc:∀ᵐ x, c≤a x) (u:Pivot E) :
    c*‖u‖^2 ≤ physicalForm a u u := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def,←integral_const_mul,physicalForm_pairing]
  apply integral_mono_ae ((L2.integrable_inner (𝕜:=ℝ) u u).const_mul c) (form_integrable a u u)
  filter_upwards [hc] with x hx
  exact mul_le_mul_of_nonneg_right hx (real_inner_self_nonneg)

/-- The bilinear form contributed by a single entry of the physical coefficient matrix. -/
def spatialEntry {n:ℕ} (i j:Fin n) : Coefficient E →L[ℝ] Form (Derivatives E n) :=
  (gradientPullTwo (V:=Derivatives E n) (F:=Pivot E) (PiLp.proj 2 (fun _:Fin n=>Pivot E) i) (PiLp.proj 2 (fun _:Fin n=>Pivot E) j)).comp physicalForm

private theorem spatialEntry_pair {n:ℕ} (i j:Fin n) (a:Coefficient E) (u v:Derivatives E n) :
    spatialEntry i j a u v = ∫x, a x*inner ℝ ((u i) x) ((v j) x) := physicalForm_pairing a _ _

def physicalMatrixForm {n:ℕ} (A:Fin n→Fin n→Coefficient E) : Form (Derivatives E n) :=
  ∑i,∑j,spatialEntry i j (A i j)

theorem physicalMatrixForm_pairing {n:ℕ} (A:Fin n→Fin n→Coefficient E) (u v:Derivatives E n) :
    physicalMatrixForm A u v = ∫ x, ∑i,∑j, A i j x * inner ℝ ((u i) x) ((v j) x) := by
  simp only [physicalMatrixForm,sum_apply,spatialEntry_pair]
  rw [integral_finsetSum]
  · congr 1; funext i
    exact (integral_finsetSum _ (fun j _=>form_integrable (A i j) (u i) (v j))).symm
  · intro i _; exact integrable_finsetSum _ (fun j _=>form_integrable (A i j) (u i) (v j))

private theorem pivot_sq_integral (u:Pivot E) : ‖u‖^2 = ∫ x, ‖u x‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  exact integral_congr_ae (.of_forall fun x=>real_inner_self_eq_norm_sq (u x))

private theorem derivatives_sq_integral {n:ℕ} (v:Derivatives E n) :
    ‖v‖^2 = ∫ x, ∑ i, ‖(v i) x‖^2 := by
  rw [←real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp_rw [real_inner_self_eq_norm_sq,pivot_sq_integral]
  rw [integral_finsetSum _ (fun i _=>(Lp.memLp (v i)).norm.integrable_sq)]

theorem physicalMatrixForm_symmetric {n:ℕ} (A:Fin n→Fin n→Coefficient E)
    (h:∀ᵐ x,∀ i j, A i j x = A j i x) (u v:Derivatives E n) :
    physicalMatrixForm A u v=physicalMatrixForm A v u := by
  simp only [physicalMatrixForm_pairing]
  apply integral_congr_ae
  filter_upwards [h] with x hx
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  rw [hx j i,real_inner_comm]

private theorem realMatrix_complex_bound {n:ℕ} (a:Fin n→Fin n→ℝ) (c:ℝ)
    (low:∀ z:Fin n→ℝ, c*(∑ i,(z i)^2) ≤ ∑ i,∑ j, a i j*(z i*z j)) (z:Fin n→ℂ) :
    c*(∑ i,‖z i‖^2) ≤ ∑ i,∑ j, a i j*inner ℝ (z i) (z j) := by
  have nr (i) : ‖z i‖^2 = (z i).re^2 + (z i).im^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]; ring
  have hr (i j) : inner ℝ (z i) (z j) = (z i).re*(z j).re+(z i).im*(z j).im := by
    rw [Complex.inner,Complex.mul_re,Complex.conj_re,Complex.conj_im]; ring
  simp_rw [nr,hr,mul_add,Finset.sum_add_distrib]
  rw [mul_add]
  exact add_le_add (low fun i=>(z i).re) (low fun i=>(z i).im)

theorem physicalMatrixForm_lower {n:ℕ} (A:Fin n→Fin n→Coefficient E) (c:ℝ)
    (h:∀ᵐ x,∀ z:Fin n→ℝ,c*(∑ i,(z i)^2) ≤ ∑ i,∑ j,A i j x*(z i*z j))
    (u:Derivatives E n) : c*‖u‖^2 ≤ physicalMatrixForm A u u := by
  rw [derivatives_sq_integral,←integral_const_mul,physicalMatrixForm_pairing]
  apply integral_mono_ae
    ((integrable_finsetSum Finset.univ (fun i _=>(Lp.memLp (u i)).norm.integrable_sq)).const_mul c)
    (integrable_finsetSum Finset.univ (fun i _=>integrable_finsetSum Finset.univ
      (fun j _=>form_integrable (A i j) (u i) (u j))))
  filter_upwards [h] with x hx
  exact realMatrix_complex_bound _ _ hx (fun i=>u i x)

theorem physicalMatrixForm_c1 {n:ℕ} (A:ℝ→Fin n→Fin n→Coefficient E)
    (h:∀i j,ContDiff ℝ 1 fun t=>A t i j) :
    ContDiff ℝ 1 (fun t=>physicalMatrixForm (A t)) := by
  unfold physicalMatrixForm
  fun_prop (disch := solve_by_elim)


private theorem dPull {F V:Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup V] [NormedSpace ℝ V] (P:F→L[ℝ]V) (a:ℝ→F) (ha:ContDiff ℝ 1 a) (r:ℝ) :
    deriv (fun t=>P (a t)) r = P (deriv a r) :=
  (P.hasFDerivAt.comp_hasDerivAt r ((contDiff_one_iff_deriv.mp ha).1 r).hasDerivAt).deriv

private theorem physicalMatrixForm_derivative {n:ℕ} (A:ℝ→Fin n→Fin n→Coefficient E)
    (h:∀i j,ContDiff ℝ 1 fun r=>A r i j) (r:ℝ) :
    deriv (fun t=>physicalMatrixForm (A t)) r =
       physicalMatrixForm (fun i j => deriv (fun t=>A t i j) r) := by
  have term (i j:Fin n) : HasDerivAt (fun t=>spatialEntry i j (A t i j))
      (spatialEntry i j (deriv (fun t=>A t i j) r)) r :=
    ((spatialEntry i j).hasFDerivAt.comp_hasDerivAt r ((contDiff_one_iff_deriv.mp (h i j)).1 r).hasDerivAt)
  exact (HasDerivAt.fun_sum (u:=Finset.univ) fun i _=>
    HasDerivAt.fun_sum (u:=Finset.univ) fun j _ => term i j).deriv

set_option maxHeartbeats 500000 in
def roughPrincipalForms {n:ℕ} (e:Fin n→E) (s t:ℝ)
    (rho:ℝ→Coefficient E) (A:ℝ→Fin n→Fin n→Coefficient E)
    (trho:ContDiff ℝ 1 rho) (tA:∀i j,ContDiff ℝ 1 fun r=>A r i j)
    (hS:∀r∈Icc s t,∀ᵐ x,∀i j,A r i j x = A r j i x)
    (hρ:∃c:ℝ,0<c ∧ ∀r∈Icc s t,∀ᵐ x,c≤rho r x)
    (hA:∃c:ℝ,0<c ∧ ∀r∈Icc s t,∀ᵐ x,∀z:Fin n→ℝ,
      c*(∑ i,(z i)^2)≤∑i,∑j,A r i j x*(z i*z j)) :
    PrincipalForms (V:=energyDomain e) (H:=Pivot E) (value e) s t := by
  let m : ℝ → Form (Pivot E) := fun r => physicalForm (rho r)
  let a : ℝ → Form (Derivatives E n) := fun r => physicalMatrixForm (A r)
  have cm : ContDiff ℝ 1 m := physicalForm.contDiff.comp trho
  have ca : ContDiff ℝ 1 a := physicalMatrixForm_c1 A tA
  refine gradientPrincipalForms (V:=energyDomain e) (H:=Pivot E) (F:=Derivatives E n)
    (value e) (gradient e) s t ?_ m a cm ca ?_ ?_ ?_ ?_
  · intro u
    exact energyDomain_norm e u
  · exact fun r _=>physicalForm_symmetric _
  · exact fun r hr=>physicalMatrixForm_symmetric _ (hS r hr)
  · obtain ⟨c,hc,hx⟩:=hρ
    exact ⟨c,hc,fun r hr=>physicalForm_lower _ _ (hx r hr)⟩
  · obtain ⟨c,hc,hx⟩:=hA
    exact ⟨c,hc,fun r hr=>physicalMatrixForm_lower _ _ (hx r hr)⟩


/-- A medium on the slab. The coefficient paths are C¹ on ℝ with values in
spatial L∞; symmetry and both uniform lower bounds are required only on [s,t]. -/
structure Medium (E:Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (n:ℕ) (s t:ℝ) where
  rho : ℝ→Coefficient E
  A : ℝ→Fin n→Fin n→Coefficient E
  trho : ContDiff ℝ 1 rho
  tA : ∀i j,ContDiff ℝ 1 fun r=>A r i j
  sym : ∀r∈Icc s t,∀ᵐ x,∀i j,A r i j x=A r j i x
  massLower : ∃c:ℝ,0<c ∧ ∀r∈Icc s t,∀ᵐ x,c≤rho r x
  elliptic : ∃c:ℝ,0<c ∧ ∀r∈Icc s t,∀ᵐ x,∀z:Fin n→ℝ,
    c*(∑ i,(z i)^2)≤∑i,∑j,A r i j x*(z i*z j)

/-- Extend a Banach-valued C¹ path from a nondegenerate closed interval without
changing its values or either one-sided endpoint derivative. Only the derivative
is clamped; integrating gives the appropriate affine tails for the path. -/
theorem exists_c1_extension_Icc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {s t : ℝ} (hst : s < t) {v : ℝ → F} (hv : ContDiffOn ℝ 1 v (Icc s t)) :
    ∃ g : ℝ → F, ContDiff ℝ 1 g ∧ EqOn g v (Icc s t) ∧
      EqOn (deriv g) (derivWithin v (Icc s t)) (Icc s t) := by
  let d := IccExtend hst.le fun x : Icc s t => derivWithin v (Icc s t) x
  have cd : Continuous d := (continuous_IccExtend_iff (h := hst.le)).2
    (continuousOn_iff_continuous_domRestrict.mp (hv.continuousOn_derivWithin (uniqueDiffOn_Icc hst) le_rfl))
  have ed {x : ℝ} (hx : x ∈ Icc s t) : d x = derivWithin v (Icc s t) x :=
    IccExtend_of_mem _ _ hx
  let g := fun r : ℝ => v s + ∫ y in s..r, d y
  have dg (r : ℝ) : HasDerivAt g (d r) r :=
    (intervalIntegral.integral_hasDerivAt_right (cd.intervalIntegrable s r)
      cd.aestronglyMeasurable.stronglyMeasurableAtFilter cd.continuousAt).const_add _
  have de : deriv g = d := funext fun r => (dg r).deriv
  refine ⟨g, contDiff_one_iff_deriv.mpr ⟨fun r => (dg r).differentiableAt, de ▸ cd⟩,
    ?_, fun x hx => (congrFun de x).trans (ed hx)⟩
  intro r hr
  have ih : (∫ y in s..r, d y) = v r - v s := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hr.1
      (hv.continuousOn.mono (fun x hx => ⟨hx.1, hx.2.trans hr.2⟩)) _ (cd.intervalIntegrable s r)
    intro x hx
    have xt := hx.2.trans_le hr.2
    have xm : x ∈ Icc s t := ⟨hx.1.le, xt.le⟩
    rw [ed xm]
    exact (hv.differentiableOn_one x xm).hasDerivWithinAt.hasDerivAt (Icc_mem_nhds hx.1 xt)
  change v s + (∫ y in s..r, d y) = v r
  rw [ih, add_comm (v s), sub_add_cancel]

variable {n:ℕ} {s t:ℝ}

/-- Construct a physical medium using coefficient regularity only on the closed
time slab, preserving the local values and the intrinsic time derivatives. -/
theorem Medium.exists_of_contDiffOn (hst : s < t) (rho : ℝ → Coefficient E)
    (A : ℝ → Fin n → Fin n → Coefficient E) (hrho : ContDiffOn ℝ 1 rho (Icc s t))
    (hA : ∀ i j, ContDiffOn ℝ 1 (fun r => A r i j) (Icc s t))
    (hsym : ∀ r ∈ Icc s t, ∀ᵐ x, ∀ i j, A r i j x = A r j i x)
    (hmass : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc s t, ∀ᵐ x, c ≤ rho r x)
    (hell : ∃ c : ℝ, 0 < c ∧ ∀ r ∈ Icc s t, ∀ᵐ x, ∀ z : Fin n → ℝ,
      c * (∑ i, (z i) ^ 2) ≤ ∑ i, ∑ j, A r i j x * (z i * z j)) :
    ∃ M : Medium E n s t, EqOn M.rho rho (Icc s t) ∧ EqOn M.A A (Icc s t) ∧
      EqOn (deriv M.rho) (derivWithin rho (Icc s t)) (Icc s t) ∧
      ∀ i j, EqOn (deriv (fun r => M.A r i j)) (derivWithin (fun r => A r i j) (Icc s t)) (Icc s t) := by
  obtain ⟨m, cm, em, dm⟩ := exists_c1_extension_Icc hst hrho
  choose a ca ea da using fun i j => exists_c1_extension_Icc hst (hA i j)
  have eA {r : ℝ} (hr : r ∈ Icc s t) : (fun i j => a i j r) = A r :=
    funext fun i => funext fun j => ea i j hr
  let M : Medium E n s t := {
    rho := m, A := fun r i j => a i j r, trho := cm, tA := ca
    sym := fun r hr => by simpa only [← eA hr] using hsym r hr
    massLower := by
      obtain ⟨c, hc, h⟩ := hmass
      exact ⟨c, hc, fun r hr => (em hr) ▸ h r hr⟩
    elliptic := by
      obtain ⟨c, hc, h⟩ := hell
      refine ⟨c, hc, fun r hr => ?_⟩
      simpa only [← eA hr] using h r hr }
  exact ⟨M, em, fun r hr => eA hr, dm, da⟩

def Medium.forms (M:Medium E n s t) (e:Fin n→E) :
    PrincipalForms (V:=energyDomain e) (H:=Pivot E) (value e) s t :=
  roughPrincipalForms e s t M.rho M.A M.trho M.tA M.sym M.massLower M.elliptic

/-- The mixed physical inertia pairing, including nonidentical test and velocity. -/
theorem Medium.mass_pairing (M : Medium E n s t) (e : Fin n → E) (r : ℝ)
    (w z : Pivot E) :
    (M.forms e).mass r w z = ∫ x, M.rho r x * inner ℝ (w x) (z x) :=
  physicalForm_pairing _ _ _

/-- The mixed divergence-form stiffness pairing with the two actual weak gradients. -/
theorem Medium.stiffness_pairing (M : Medium E n s t) (e : Fin n → E) (r : ℝ)
    (u v : energyDomain e) :
    (M.forms e).stiffness r u v = ∫ x, ∑ i, ∑ j, M.A r i j x *
      inner ℝ ((gradient e u i) x) ((gradient e v j) x) :=
  physicalMatrixForm_pairing _ _ _

def massIntegral (a:Coefficient E) (w:Pivot E) : ℝ := ∫ x,a x*‖w x‖^2
def stiffnessIntegral (a:Fin n→Fin n→Coefficient E) (v:Derivatives E n) : ℝ :=
  ∫ x,∑i,∑j,a i j x*inner ℝ ((v i) x) ((v j) x)
theorem mass_pair (M:Medium E n s t) (e:Fin n→E) (r:ℝ) (w:Pivot E) :
    (M.forms e).mass r w w = massIntegral (M.rho r) w := by
  simp only [Medium.mass_pairing, massIntegral, real_inner_self_eq_norm_sq]
theorem stiffness_pair (M:Medium E n s t) (e:Fin n→E) (r:ℝ) (u:energyDomain e) :
    (M.forms e).stiffness r u u = stiffnessIntegral (M.A r) (gradient e u) :=
  M.stiffness_pairing e r u u

theorem massRate_pair (M:Medium E n s t) (e:Fin n→E) (r:ℝ) (w:Pivot E) :
    (deriv (M.forms e).mass r) w w = massIntegral (deriv M.rho r) w := by
  change (deriv (fun r=>physicalForm (M.rho r)) r) w w = _
  rw [dPull physicalForm M.rho M.trho r]
  simp only [physicalForm_pairing,massIntegral,real_inner_self_eq_norm_sq]

private theorem stiffness_path (M:Medium E n s t) (e:Fin n→E) :
    (M.forms e).stiffness = fun t=>gradientPull (V:=energyDomain e) (F:=Derivatives E n) (gradient e)
      (physicalMatrixForm (M.A t)) := rfl

theorem stiffnessRate_pair (M:Medium E n s t) (e:Fin n→E) (r:ℝ) (u:energyDomain e) :
    (deriv (M.forms e).stiffness r) u u =
      stiffnessIntegral (fun i j=>deriv (fun z=>M.A z i j) r) (gradient e u) := by
  rw [stiffness_path M e,
    dPull (gradientPull (V:=energyDomain e) (F:=Derivatives E n) (gradient e))
      (fun t=>physicalMatrixForm (M.A t)) (physicalMatrixForm_c1 M.A M.tA) r,
    physicalMatrixForm_derivative M.A M.tA r,gradientPull_pair]
  exact physicalMatrixForm_pairing _ _ _

def physicalEnergy (M:Medium E n s t) (e:Fin n→E) (r:ℝ) (u:energyDomain e) (w:Pivot E) :=
  (massIntegral (M.rho r) w+stiffnessIntegral (M.A r) (gradient e u))/2

def physicalPower (M:Medium E n s t) (e:Fin n→E) (r:ℝ) (u:energyDomain e) (w f:Pivot E) :=
  (∫x, inner ℝ (f x) (w x)) +
    (stiffnessIntegral (fun i j=>deriv (fun z=>M.A z i j) r) (gradient e u) -
      massIntegral (deriv M.rho r) w)/2


end TruthMines.Core.Analysis.HyperbolicPDE.Variational.EuclideanWave.Rough
