module

public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.Distribution.TemperedDistribution
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.Fourier.FourierTransformDeriv
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.Normed.Group.InfiniteSum
public import Mathlib.Analysis.PSeries
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.SchwingerTestFunctions

@[expose] public section

noncomputable section

/-! Fourier periodization of compact Schwartz tests, with full derivative
seminorm convergence. Used by the physical reflected cut theorem. -/

open Filter MeasureTheory Set VectorFourier
open scoped Topology ContDiff SchwartzMap BigOperators FourierTransform InnerProductSpace

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- A real Fourier character presented as the Fourier integral of the constant
one against a Dirac mass. This reuses the existing multivariate derivative
theorem rather than introducing a different Fourier or derivative convention. -/
def phase (w : E) : E → ℂ :=
  fourierIntegral Real.fourierChar (Measure.dirac (-w)) (innerSL (E := E) ℝ).toLinearMap₁₂
    (fun _ => 1)

theorem phase_apply (w x : E) :
    phase w x = Complex.exp (↑(2*Real.pi*inner ℝ w x)*Complex.I) := by
  rw [phase, fourierIntegral, integral_dirac]
  simp [Circle.smul_def, Real.fourierChar_apply]

omit [InnerProductSpace ℝ E] in
private theorem phase_integrableMoments (w : E) (n : ℕ) :
    Integrable (fun v : E => ‖v‖^n * ‖(1:ℂ)‖) (Measure.dirac (-w)) :=
  integrable_dirac (by simp)

theorem phase_smooth (w : E) : ContDiff ℝ ∞ (phase w) :=
  contDiff_fourierIntegral (innerSL ℝ) (fun n _ => phase_integrableMoments w n)

theorem phase_derivative_le (w x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ n (phase w) x‖ ≤ (2*Real.pi*‖w‖)^n := by
  unfold phase
  rw [iteratedFDeriv_fourierIntegral (N := ⊤) (innerSL ℝ)
    (fun n _ => phase_integrableMoments w n) aestronglyMeasurable_dirac (by simp),
    fourierIntegral, integral_dirac, Circle.norm_smul]
  refine (norm_fourierPowSMulRight_le (innerSL ℝ) (fun _ => (1:ℂ)) (-w) n).trans ?_
  simp only [norm_neg, norm_one, mul_one, ← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  have h : ‖innerSL (E := E) ℝ‖ ≤ 1 := norm_innerSL_le _
  exact (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) h) (norm_nonneg _))

theorem phase_temperate (w : E) : (phase w).HasTemperateGrowth :=
  ⟨phase_smooth w, fun n => ⟨0, (2*Real.pi*‖w‖)^n, fun x => by
    simpa using phase_derivative_le w x n⟩⟩

/-- The original Schwartz cutoff times an oscillatory Fourier character. -/
def maskedPhase (a : 𝓢(E,ℂ)) (w : E) : 𝓢(E,ℂ) := SchwartzMap.smulLeftCLM ℂ (phase w) a

@[simp] theorem maskedPhase_apply (a : 𝓢(E,ℂ)) (w x : E) :
    maskedPhase a w x = phase w x * a x := by
  rw [maskedPhase, SchwartzMap.smulLeftCLM_apply (phase_temperate w)]
  rfl

theorem maskedPhase_seminorm_le (a : 𝓢(E,ℂ)) (w : E) (k n : ℕ) :
    SchwartzMap.seminorm ℂ k n (maskedPhase a w) ≤
      ((1+2*Real.pi)*(1+‖w‖))^n *
        ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * SchwartzMap.seminorm ℂ k (n-i) a := by
  let B := (1+2*Real.pi)*(1+‖w‖)
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [Real.pi_pos, norm_nonneg w, mul_nonneg Real.pi_pos.le (norm_nonneg w)]
  have hC : 2*Real.pi*‖w‖ ≤ B := by
    dsimp [B]
    nlinarith [Real.pi_pos, norm_nonneg w]
  apply SchwartzMap.seminorm_le_bound ℂ k n _ (by positivity)
  intro x
  have he : ((maskedPhase a w : 𝓢(E,ℂ)) : E → ℂ) = fun x => phase w x • a x := by
    funext x
    rw [maskedPhase_apply, smul_eq_mul]
  rw [he]
  refine (mul_le_mul_of_nonneg_left
    (norm_iteratedFDeriv_smul_le (g := (a : E → ℂ)) (phase_smooth w) a.smooth' x (by simp))
    (pow_nonneg (norm_nonneg _) _)).trans ?_
  change ‖x‖^k * _ ≤ B^n * _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hin : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hd : ‖iteratedFDeriv ℝ i (phase w) x‖ ≤ B^n :=
    (phase_derivative_le w x i).trans <|
      (pow_le_pow_left₀ (by positivity) hC _).trans (pow_le_pow_right₀ hB hin)
  have ha := SchwartzMap.le_seminorm ℂ k (n-i) a x
  calc
    _ = (n.choose i : ℝ) * (‖iteratedFDeriv ℝ i (phase w) x‖ *
      (‖x‖^k * ‖iteratedFDeriv ℝ (n-i) (a : E → ℂ) x‖)) := by ring
    _ ≤ (n.choose i : ℝ) * (B^n * SchwartzMap.seminorm ℂ k (n-i) a) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hd ha (by positivity) (by positivity)) (Nat.cast_nonneg _)
    _ = _ := by ring

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

theorem phase_prod (ξ : E) (η : G) (x : E) (y : G) :
    phase (WithLp.toLp 2 (ξ,η)) (WithLp.toLp 2 (x,y)) = phase ξ x * phase η y := by
  simp only [phase_apply, WithLp.prod_inner_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring




variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E]

/-- A fixed genuine tempered functional grows only polynomially on Fourier
characters multiplied by a fixed Schwartz mask. No localization order
of the functional is taken as an external premise. -/
theorem functional_maskedPhase_polynomial {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (L : 𝓢(E,ℂ) →L[ℂ] F) (a : 𝓢(E,ℂ)) :
    ∃ M : ℕ, ∃ A : ℝ, 0 ≤ A ∧ ∀ w : E, ‖L (maskedPhase a w)‖ ≤ A * (1+‖w‖)^M := by
  classical
  let Q := (normSeminorm ℂ F).comp L.toLinearMap
  have hQ : Continuous Q := continuous_norm.comp L.continuous
  obtain ⟨s,C,_,h⟩ := Seminorm.bound_sum_of_continuous (schwartz_withSeminorms ℂ E ℂ) Q hQ
  let M := s.sup Prod.snd
  let base (j : ℕ × ℕ) := (1+2*Real.pi)^j.2 *
    ∑ i ∈ Finset.range (j.2+1), (j.2.choose i : ℝ) * SchwartzMap.seminorm ℂ j.1 (j.2-i) a
  refine ⟨M, (C:ℝ) * ∑ j ∈ s, base j, by dsimp [base]; positivity, fun w => ?_⟩
  let x := maskedPhase a w
  have hx : ‖L x‖ ≤ (C:ℝ) * ∑ j ∈ s, SchwartzMap.seminorm ℂ j.1 j.2 x := by
    have hx' := h x
    change Q x ≤ (C:ℝ) * (∑ j ∈ s, schwartzSeminormFamily ℂ E ℂ j) x at hx'
    have hEval : (∑ j ∈ s, schwartzSeminormFamily ℂ E ℂ j) x =
        ∑ j ∈ s, SchwartzMap.seminorm ℂ j.1 j.2 x := by
      clear hx' h
      induction s using Finset.induction_on with
      | empty => simp
      | insert j s hj ih => simp [Finset.sum_insert, hj, schwartzSeminormFamily]
    rw [hEval] at hx'
    change ‖L x‖ ≤ _ at hx'
    exact hx'
  have hw (j : ℕ × ℕ) (hj : j ∈ s) :
      SchwartzMap.seminorm ℂ j.1 j.2 x ≤ base j * (1+‖w‖)^M := by
    refine (maskedPhase_seminorm_le a _ _ _).trans ?_
    have hM : j.2 ≤ M := Finset.le_sup (f := Prod.snd) hj
    dsimp [base]
    rw [mul_pow]
    have he := pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg w)) hM
    calc
      _ = ((1+2*Real.pi)^j.2 *
        ∑ i ∈ Finset.range (j.2+1), (j.2.choose i : ℝ) * SchwartzMap.seminorm ℂ j.1 (j.2-i) a) *
          (1+‖w‖)^j.2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left he (by positivity)
  calc
    ‖L x‖ ≤ (C:ℝ) * ∑ j ∈ s, SchwartzMap.seminorm ℂ j.1 j.2 x := hx
    _ ≤ (C:ℝ) * ∑ j ∈ s, base j * (1+‖w‖)^M :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum hw) C.property
    _ = _ := by rw [← Finset.sum_mul, mul_assoc]

variable {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
  [CompleteSpace E] [CompleteSpace G]

/-- Changing affine physical coordinates sends a phase to the adjoint
frequency plus an explicitly constant phase. -/
theorem phase_comp_affine (L : G →L[ℝ] E) (a ξ : E) (x : G) :
    phase ξ (L x+a) = phase ξ a * phase (L.adjoint ξ) x := by
  simp only [phase_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_left,
    ← Complex.exp_add]
  congr 1
  push_cast
  ring

omit [CompleteSpace E] in
theorem phase_neg_conj (w x : E) : star (phase w x) = phase (-w) x := by
  simp only [phase_apply, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
    ← Complex.exp_conj, inner_neg_left]
  congr 1
  push_cast
  ring




variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {ι : Type*}

abbrev p (k n : ℕ) := SchwartzMap.seminorm ℂ (E := E) (F := ℂ) k n

/-- Pointwise reconstruction of a Schwartz test upgrades to convergence in every
weighted derivative seminorm if the actual Schwartz-seminorm envelopes are
summable. This uses a prescribed Schwartz limit, not completeness of a
new test topology or an implicit nuclearity theorem. -/
theorem hasSum_weightedSchwartz (u : ι → 𝓢(E,ℂ)) (f : 𝓢(E,ℂ))
    (hu : ∀ k n : ℕ, Summable (fun i => p (E := E) k n (u i)))
    (hf : ∀ x, HasSum (fun i => u i x) (f x)) : HasSum u f := by
  classical
  have he : (fun x => ∑' i, u i x) = (f : E → ℂ) := funext fun x => (hf x).tsum_eq
  have hD (n : ℕ) (x : E) :
      iteratedFDeriv ℝ n (f : E → ℂ) x =
        ∑' i, iteratedFDeriv ℝ n (u i : E → ℂ) x := by
    rw [← he]
    exact iteratedFDeriv_tsum_apply (N := ⊤) (v := fun j i => p 0 j (u i))
      (fun i => (u i).smooth _) (fun j _ => hu 0 j)
      (fun j i y _ => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (u i) j y)
      (by simp) x
  change Tendsto (fun s : Finset ι => ∑ i ∈ s, u i) atTop (𝓝 f)
  apply ((schwartz_withSeminorms ℂ E ℂ).tendsto_nhds _ _).mpr
  rintro ⟨k,n⟩ ε hε
  let v := fun i => p k n (u i)
  have hv : Summable v := hu k n
  have ht : Tendsto (fun s : Finset ι => ∑' i : {i // i ∉ s}, v i) atTop (𝓝 0) := by
    have hts (s : Finset ι) : (∑' i : {i // i ∉ s}, v i) = (∑' i, v i) - ∑ i ∈ s, v i :=
      eq_sub_of_add_eq' (hv.sum_add_tsum_subtype_compl s)
    simp_rw [hts]
    have hparts := hv.hasSum
    change Tendsto (fun s : Finset ι => ∑ i ∈ s, v i) atTop (𝓝 (∑' i, v i)) at hparts
    simpa only [sub_self] using (tendsto_const_nhds (x := ∑' i, v i)).sub hparts
  filter_upwards [(tendsto_order.mp ht).2 ε hε] with s hs
  apply lt_of_le_of_lt _ hs
  apply SchwartzMap.seminorm_le_bound ℂ k n _ (tsum_nonneg fun _ => apply_nonneg _ _)
  intro x
  let F := fun i => iteratedFDeriv ℝ n (u i : E → ℂ) x
  have hFS : Summable F := (hu 0 n).of_norm_bounded
    (fun i => SchwartzMap.norm_iteratedFDeriv_le_seminorm ℂ (u i) n x)
  have hderiv :
      iteratedFDeriv ℝ n (⇑((∑ i ∈ s, u i) - f)) x =
        -(∑' i : {i // i ∉ s}, F i) := by
    have hco : (⇑((∑ i ∈ s, u i) - f) : E → ℂ) =
        (fun y => ∑ i ∈ s, u i y) - (f : E → ℂ) := by
      funext y
      change (∑ i ∈ s, u i) y - f y = (∑ i ∈ s, u i y) - f y
      congr 1
      clear hs
      induction s using Finset.induction_on with
      | empty => simp
      | insert j q hj ih => simp [Finset.sum_insert, hj, ih]
    have hsm : ContDiff ℝ n (fun y => ∑ i ∈ s, u i y) :=
      ContDiff.sum fun i _ => (u i).smooth _
    rw [hco, iteratedFDeriv_sub hsm (f.smooth _), Pi.sub_apply,
      iteratedFDeriv_fun_sum_apply (fun i _ => ((u i).smooth n).contDiffAt), hD]
    change (∑ i ∈ s, F i) - (∑' i, F i) = _
    rw [← hFS.sum_add_tsum_subtype_compl s]
    abel
  rw [hderiv, norm_neg]
  let FF := fun i : {i // i ∉ s} => (‖x‖ ^ k) • F i
  have hFF (i : {i // i ∉ s}) : ‖FF i‖ ≤ v i := by
    rw [show FF i = (‖x‖ ^ k) • F i from rfl, norm_smul,
      Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact SchwartzMap.le_seminorm ℂ k n (u i) x
  have hvS : Summable (fun i : {i // i ∉ s} => v i) := hv.subtype _
  have hfn : Summable (fun i => ‖FF i‖) := hvS.of_nonneg_of_le (fun _ => norm_nonneg _) hFF
  calc
    _ = ‖(‖x‖ ^ k) • (∑' i : {i // i ∉ s}, F i)‖ := by
      rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    _ = ‖∑' i, FF i‖ := by
      have hS : Summable (fun i : {i // i ∉ s} => F i) := hFS.subtype _
      exact congrArg norm (hS.tsum_const_smul (‖x‖ ^ k)).symm
    _ ≤ ∑' i, ‖FF i‖ := norm_tsum_le_tsum_norm hfn
    _ ≤ _ := hfn.tsum_le_tsum hFF hvS




abbrev Eucl (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev RVec (d : ℕ) := Fin d → ℝ
abbrev Tor (d : ℕ) := UnitAddTorus (Fin d)
abbrev KVec (d : ℕ) := Fin d → ℤ

def realPoint {d : ℕ} (x : RVec d) : Eucl d := WithLp.toLp 2 x

def latticePoint {d : ℕ} (n : KVec d) : Eucl d :=
  realPoint (fun i => (n i : ℝ))

def torusProjection {d : ℕ} (x : RVec d) : Tor d := fun i => (x i : UnitAddCircle)

def torusRepresentative {d : ℕ} (u : Tor d) : RVec d :=
  fun i => (AddCircle.equivIoc 1 0 (u i)).1

private theorem repr_mem {d : ℕ} (u : Tor d) (i : Fin d) :
    torusRepresentative u i ∈ Ioc (0:ℝ) (0+1) := (AddCircle.equivIoc 1 0 (u i)).2

private theorem proj_repr {d : ℕ} (u : Tor d) : torusProjection (torusRepresentative u) = u :=
  funext fun _ => AddCircle.coe_equivIoc

private theorem repr_proj {d : ℕ} {x : RVec d} (hx : ∀ i, x i ∈ Ioc (0:ℝ) (0+1)) :
    torusRepresentative (torusProjection x) = x := funext fun i => AddCircle.equivIoc_coe_of_mem (hx i)

def closedCell (d : ℕ) : Set (RVec d) :=
  Set.univ.pi fun _ => Icc (0 : ℝ) (0+1)

def inOpen {d : ℕ} (x : RVec d) : Prop := ∀ i, x i ∈ Ioo (0 : ℝ) (0+1)

def cellProj {d : ℕ} (x : closedCell d) : Tor d := torusProjection x

private theorem cellProj_cont {d : ℕ} : Continuous (cellProj (d := d)) :=
  continuous_pi fun i =>
    (AddCircle.continuous_mk' (1:ℝ)).comp ((continuous_apply i).comp continuous_subtype_val)

private theorem cellProj_surj {d : ℕ} : Function.Surjective (cellProj (d := d)) := by
  intro u
  refine ⟨⟨torusRepresentative u, fun i _ => ⟨(repr_mem u i).1.le, (repr_mem u i).2⟩⟩, proj_repr u⟩

private theorem eq_from_proj_inside {d : ℕ} {x y : RVec d} (hx : inOpen x)
    (hy : y ∈ closedCell d) (he : torusProjection x = torusProjection y) : x = y := by
  funext i
  have sol : (y i : ℝ) ≠ 0 := by
    intro hz
    have hi : (x i : UnitAddCircle) = ((1:ℝ) : UnitAddCircle) := by
      have e := congr_fun he i
      change (x i : UnitAddCircle) = (y i : UnitAddCircle) at e
      rw [hz, AddCircle.coe_zero] at e
      exact e.trans (AddCircle.coe_period (1:ℝ)).symm
    have hx1 : x i = 1 := (AddCircle.coe_eq_coe_iff_of_mem_Ioc
      (show x i ∈ Ioc (0:ℝ) (0+1) from ⟨(hx i).1,(hx i).2.le⟩)
      (show (1:ℝ) ∈ Ioc (0:ℝ) (0+1) by norm_num)).mp hi
    exact (ne_of_lt (hx i).2) (hx1.trans (zero_add (1:ℝ)).symm)
  exact (AddCircle.coe_eq_coe_iff_of_mem_Ioc
      (show x i ∈ Ioc (0:ℝ) (0+1) from ⟨(hx i).1,(hx i).2.le⟩)
      (show y i ∈ Ioc (0:ℝ) (0+1) from ⟨lt_of_le_of_ne (hy i trivial).1 sol.symm,
        (hy i trivial).2⟩)).mp (congr_fun he i)

private theorem periodicEval_cell {d : ℕ} (f : 𝓢(Eucl d,ℂ))
    (hf : ∀ x : RVec d, ¬inOpen x → f (realPoint x) = 0) (x : closedCell d) :
    f (realPoint (torusRepresentative (cellProj x))) = f (realPoint x) := by
  have hy : torusRepresentative (cellProj x) ∈ closedCell d :=
    fun i _ => ⟨(repr_mem (cellProj x) i).1.le, (repr_mem (cellProj x) i).2⟩
  have he : torusProjection (torusRepresentative (cellProj x)) = torusProjection x := proj_repr (cellProj x)
  by_cases h₁ : inOpen (torusRepresentative (cellProj x))
  · rw [eq_from_proj_inside h₁ x.property he]
  by_cases h₂ : inOpen (x : RVec d)
  · rw [eq_from_proj_inside h₂ hy he.symm]
  rw [hf _ h₁, hf _ h₂]

/-- The genuine unit-torus periodization of a smooth test vanishing outside
the open period cell. The derivative and moment arguments can use the
ordinary Euclidean Schwartz map, with no smooth atlas duplication. -/
def periodized {d : ℕ} (f : 𝓢(Eucl d,ℂ))
    (hf : ∀ x : RVec d, ¬inOpen x → f (realPoint x) = 0) : C(Tor d,ℂ) where
  toFun u := f (realPoint (torusRepresentative u))
  continuous_toFun := by
    let : CompactSpace (closedCell d) :=
      isCompact_iff_compactSpace.mp (isCompact_univ_pi (fun _ => isCompact_Icc))
    have hQ := cellProj_cont.isClosedMap.isQuotientMap cellProj_cont (cellProj_surj (d := d))
    apply hQ.continuous_iff.mpr
    have he : (fun u : Tor d => f (realPoint (torusRepresentative u))) ∘ cellProj =
        fun x : closedCell d => f (realPoint x) :=
      funext (periodicEval_cell f hf)
    rw [he]
    exact f.continuous.comp ((PiLp.continuous_toLp 2 (fun _ : Fin d => ℝ)).comp continuous_subtype_val)

theorem periodized_on_halfOpen {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (hf)
    (x : RVec d) (hx : ∀ i, x i ∈ Ioc (0:ℝ) (0+1)) :
    periodized f hf (torusProjection x) = f (realPoint x) := by
  change f (realPoint (torusRepresentative (torusProjection x))) = _
  rw [repr_proj hx]

private theorem torusChar_pull {d : ℕ} (n : KVec d) (x : RVec d) :
    UnitAddTorus.mFourier n (torusProjection x) =
      Complex.exp (↑(2*Real.pi*inner ℝ (realPoint x) (latticePoint n))*Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProjection, fourier_coe_apply,
    Complex.ofReal_one, div_one, ← Complex.exp_sum]
  rw [PiLp.inner_apply]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial]
  dsimp only [realPoint, latticePoint]
  push_cast
  ring

private theorem torusChar_neg_pull {d : ℕ} (n : KVec d) (x : RVec d) :
    UnitAddTorus.mFourier (-n) (torusProjection x) =
      Complex.exp (↑(-2*Real.pi*inner ℝ (realPoint x) (latticePoint n))*Complex.I) := by
  have hn : latticePoint (-n) = -latticePoint n := by
    ext i
    change (((-(n i)) : ℤ) : ℝ) = -(n i : ℝ)
    exact Int.cast_neg _
  rw [torusChar_pull, hn, inner_neg_right]
  congr 1
  push_cast
  ring

/-- The ordinary Euclidean Fourier samples are precisely the torus
coefficients in a fundamental cell, with the standard (2π) convention. -/
theorem periodized_coeff_eq_fourier_sample {d : ℕ} (f : 𝓢(Eucl d,ℂ))
    (hf : ∀ x : RVec d, ¬inOpen x → f (realPoint x) = 0) (n : KVec d) :
    UnitAddTorus.mFourierCoeff (periodized f hf : Tor d → ℂ) n =
    (𝓕 f) (latticePoint n) := by
  rw [UnitAddTorus.mFourierCoeff_eq_integral _ _ (fun _ => 0)]
  let cell : Set (RVec d) := {x | ∀ i, x i ∈ Ioc (0:ℝ) (0+1)}
  let K (w : Eucl d) := Complex.exp (↑(-2*Real.pi*inner ℝ w (latticePoint n))*Complex.I) • f w
  have hc : MeasurableSet cell := MeasurableSet.univ_pi' (fun _ => measurableSet_Ioc)
  have hx : EqOn (fun x : RVec d => UnitAddTorus.mFourier (-n) (torusProjection x) •
      periodized f hf (torusProjection x)) (K ∘ realPoint) cell := by
    intro x hxc
    change UnitAddTorus.mFourier (-n) (torusProjection x) • periodized f hf (torusProjection x) = K (realPoint x)
    rw [periodized_on_halfOpen f hf x hxc, torusChar_neg_pull]
  change (∫ x in cell, UnitAddTorus.mFourier (-n) (torusProjection x) • periodized f hf (torusProjection x)) = _
  rw [setIntegral_congr_fun hc hx]
  have hout (x : RVec d) (hxc : x ∉ cell) : (K ∘ realPoint) x = 0 := by
    change Complex.exp _ • f (realPoint x) = 0
    rw [hf x (fun hi => hxc (fun i => ⟨(hi i).1, (hi i).2.le⟩)), smul_zero]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hout]
  have he := (PiLp.volume_preserving_toLp (Fin d)).integral_comp
    (MeasurableEquiv.toLp 2 (RVec d)).measurableEmbedding K
  change (∫ x : RVec d, K (realPoint x)) = 𝓕 (f : Eucl d → ℂ) (latticePoint n)
  exact he.trans (by rw [Real.fourier_eq'])

def intWeight (n : ℤ) : ℝ := ((1+|(n:ℝ)|)^2)⁻¹

private theorem intWeight_summable : Summable intWeight := by
  have h := (Real.summable_one_div_int_add_rpow (1/2) 2).mpr (by norm_num)
  refine h.of_nonneg_of_le (fun n => by unfold intWeight; positivity) fun n => ?_
  rw [show (2:ℝ) = (2:ℕ) by norm_num, Real.rpow_natCast]
  have hp : 0 < |(n:ℝ)+1/2| := by
    apply abs_pos.mpr
    intro hzero
    have hi : (2*n : ℤ) = -1 := by exact_mod_cast (show 2*(n:ℝ) = -1 by linarith)
    omega
  rw [intWeight, ← one_div]
  refine one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_left₀ (abs_nonneg _) ?_ _)
  linarith [abs_add_le (n:ℝ) (1/2:ℝ), show |(1/2:ℝ)|=1/2 by norm_num]

private theorem gridWeight_summable (d : ℕ) :
    Summable (fun n : KVec d => ∏ i, intWeight (n i)) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    let e := Fin.consEquiv (fun _ : Fin (d+1) => ℤ)
    let w : KVec d → ℝ := fun n => ∏ i, intWeight (n i)
    apply e.summable_iff.mp
    have he : (fun p : ℤ × KVec d => ∏ i, intWeight (e p i)) =
        (fun p => intWeight p.1 * w p.2) := by
      funext p
      rw [Fin.prod_univ_succ]
      rfl
    change Summable (fun p : ℤ × KVec d => ∏ i, intWeight (e p i))
    rw [he]
    have hnn (p : ℤ × KVec d) : 0 ≤ intWeight p.1 * w p.2 := by
      dsimp only [w, intWeight]
      positivity
    refine (summable_prod_of_nonneg hnn).mpr ⟨fun x => ih.mul_left (intWeight x), ?_⟩
    have hh (x : ℤ) : (∑' y : KVec d, intWeight x * w y) = intWeight x * ∑' y : KVec d, w y :=
      tsum_mul_left
    simp_rw [hh]
    exact intWeight_summable.mul_right _

/-- Euclidean samples of a Schwartz Fourier transform are summable on the
complete integer lattice with any polynomial frequency weight. -/
theorem fourier_sample_weight_summable {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (m : ℕ) :
    Summable (fun n : KVec d => ‖(𝓕 f) (latticePoint n)‖ * (1+‖latticePoint n‖)^m) := by
  let L := m+2*d
  let C := (2:ℝ)^L * (SchwartzMap.seminorm ℂ 0 0 (𝓕 f) + SchwartzMap.seminorm ℂ L 0 (𝓕 f))
  have hc : 0 ≤ C := by dsimp [C]; positivity
  refine ((gridWeight_summable d).mul_left C).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
  let v := latticePoint n
  let a := 1+‖v‖
  have ha : 0 < a := by dsimp[a]; positivity
  let D := ∏ i : Fin d, (1+|(n i:ℝ)|)^2
  have hD : 0 < D := by dsimp[D]; positivity
  have hDle : D ≤ a^(2*d) := by
    have hprod : D ≤ ∏ _i : Fin d, a^2 := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      apply pow_le_pow_left₀ (by positivity)
      have hi : |(n i : ℝ)| ≤ ‖v‖ := PiLp.norm_apply_le v i
      dsimp [a]
      linarith
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] using hprod
  have hu (k : ℕ) : ‖v‖^k * ‖(𝓕 f) v‖ ≤ SchwartzMap.seminorm ℂ k 0 (𝓕 f) := by
    simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ k 0 (𝓕 f) v
  have hh : ‖(𝓕 f) v‖ ≤ C * (a^L)⁻¹ := by
    have he := pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := L) (norm_nonneg v)
      (norm_nonneg ((𝓕 f) v)) (SchwartzMap.norm_le_seminorm ℂ (𝓕 f) v)
      (by simpa only [zero_add] using hu L)
    simpa only [pow_zero, one_mul, Real.rpow_neg ha.le, Real.rpow_natCast, C, a] using he
  change ‖(𝓕 f) v‖ * a^m ≤ C * ∏ i : Fin d, intWeight (n i)
  rw [show (∏ i : Fin d, intWeight (n i)) = D⁻¹ by simp [intWeight,D,Finset.prod_inv_distrib],
    ← div_eq_mul_inv]
  apply (le_div_iff₀ hD).2
  calc
    _ ≤ (‖(𝓕 f) v‖ * a^m) * a^(2*d) :=
      mul_le_mul_of_nonneg_left hDle (by positivity)
    _ = ‖(𝓕 f) v‖ * a^L := by dsimp only [L]; rw [pow_add]; ring
    _ ≤ (C * (a^L)⁻¹) * a^L := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = C := by rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), mul_one]







private theorem char_of_phase {d : ℕ} (n : KVec d) (x : RVec d) :
    UnitAddTorus.mFourier n (torusProjection x) = phase (latticePoint n) (realPoint x) := by
  rw [torusChar_pull, phase_apply, real_inner_comm]

/-- With a genuine mask the compact-cell Fourier expansion converges in the
whole Schwartz topology, not just pointwise or in L². Polynomial Fourier
weights are controlled by the same Euclidean Schwartz input. -/
theorem hasSum_masked_fourier {d : ℕ} (f a : 𝓢(Eucl d,ℂ))
    (hf : ∀ x : RVec d, ¬inOpen x → f (realPoint x) = 0)
    (ha : ∀ x : RVec d, ¬(∀ i, x i ∈ Ioc (0:ℝ) (0+1)) → a (realPoint x) = 0)
    (hm : ∀ x : Eucl d, f x * a x = f x) :
    HasSum (fun n : KVec d => (𝓕 f) (latticePoint n) • maskedPhase a (latticePoint n)) f := by
  let c := fun n : KVec d => (𝓕 f) (latticePoint n)
  let u := fun n : KVec d => c n • maskedPhase a (latticePoint n)
  have hC (m : ℕ) : Summable (fun n : KVec d => ‖c n‖ * (1+‖latticePoint n‖)^m) :=
    fourier_sample_weight_summable f m
  refine hasSum_weightedSchwartz u f (fun k j => ?_) (fun x => ?_)
  · let C := (1+2*Real.pi)^j *
      ∑ i ∈ Finset.range (j+1), (j.choose i : ℝ)*SchwartzMap.seminorm ℂ k (j-i) a
    apply ((hC j).mul_right C).of_nonneg_of_le (fun _ => apply_nonneg _ _)
    intro n
    change SchwartzMap.seminorm ℂ k j (c n • maskedPhase a (latticePoint n)) ≤ _
    rw [map_smul_eq_mul, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (maskedPhase_seminorm_le a _ k j).trans_eq (by dsimp [C]; rw [mul_pow]; ring)
  · let y : RVec d := WithLp.ofLp x
    have hxy : realPoint y = x := by rfl
    by_cases hy : ∀ i, y i ∈ Ioc (0:ℝ) (0+1)
    · have hsum : Summable (UnitAddTorus.mFourierCoeff (periodized f hf : Tor d → ℂ)) := by
        apply Summable.of_norm_bounded (by simpa only [pow_zero, mul_one] using hC 0)
        intro n
        rw [periodized_coeff_eq_fourier_sample f hf]
      have hs := UnitAddTorus.hasSum_mFourier_series_apply_of_summable
        (f := periodized f hf) hsum (torusProjection y)
      have hr : periodized f hf (torusProjection y) = f x := by rw [periodized_on_halfOpen f hf y hy, hxy]
      rw [hr] at hs
      have hp := hs.mul_right (a x)
      rw [hm] at hp
      apply hp.congr_fun
      intro n
      rw [periodized_coeff_eq_fourier_sample f hf, char_of_phase, hxy]
      simp [u, c, smul_eq_mul, mul_assoc]
    · have haz : a x = 0 := by simpa only [hxy] using ha y hy
      have hfz : f x = 0 := by
        apply (show f (realPoint y) = 0 from hf y (fun hy' => hy (fun i => ⟨(hy' i).1,(hy' i).2.le⟩))).trans
        rfl
      rw [hfz]
      refine hasSum_zero.congr_fun (fun n => ?_)
      change (c n • maskedPhase a (latticePoint n)) x = 0
      simp [haz]




/-- The fixed derivatives of the Fourier transform controlling every
quantized mode on a compact physical cut. -/
def weightedTorusCost {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (m : ℕ) : ℝ :=
  (2:ℝ)^(m+2*d) * (SchwartzMap.seminorm ℂ 0 0 (𝓕 f) + SchwartzMap.seminorm ℂ (m+2*d) 0 (𝓕 f))

/-- This quantitative version is the fixed finite Schwartz-topology
estimate needed by the Cauchy step on each real cut chart. -/
theorem fourier_sample_tsum_weight_bound {d : ℕ} (f : 𝓢(Eucl d,ℂ)) (m : ℕ) :
    (∑' n : KVec d, ‖(𝓕 f) (latticePoint n)‖ * (1+‖latticePoint n‖)^m) ≤
      weightedTorusCost f m * (∑' n : KVec d, ∏ i, intWeight (n i)) := by
  have hQ := (gridWeight_summable d).mul_left (weightedTorusCost f m)
  rw [← tsum_mul_left]
  refine (fourier_sample_weight_summable f m).tsum_le_tsum (fun n => ?_) hQ
  let L := m+2*d
  let C := weightedTorusCost f m
  let v := latticePoint n
  let a := 1+‖v‖
  have ha : 0 < a := by dsimp [a]; positivity
  let D := ∏ i : Fin d, (1+|(n i:ℝ)|)^2
  have hD : 0 < D := by dsimp [D]; positivity
  have hDle : D ≤ a^(2*d) := by
    have hprod : D ≤ ∏ _i : Fin d, a^2 := by
      apply Finset.prod_le_prod₀ (fun _ _ => by positivity)
      intro i _
      apply pow_le_pow_left₀ (by positivity)
      have hi : |(n i : ℝ)| ≤ ‖v‖ := PiLp.norm_apply_le v i
      dsimp [a]
      linarith
    simpa only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul] using hprod
  have hu (k : ℕ) : ‖v‖^k * ‖(𝓕 f) v‖ ≤ SchwartzMap.seminorm ℂ k 0 (𝓕 f) := by
    simpa only [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ k 0 (𝓕 f) v
  have hh : ‖(𝓕 f) v‖ ≤ C * (a^L)⁻¹ := by
    have he := pow_mul_le_of_le_of_pow_mul_le (k := 0) (l := L) (norm_nonneg v)
      (norm_nonneg ((𝓕 f) v)) (SchwartzMap.norm_le_seminorm ℂ (𝓕 f) v)
      (by simpa only [zero_add] using hu L)
    simpa only [pow_zero, one_mul, Real.rpow_neg ha.le, Real.rpow_natCast, C, weightedTorusCost, a] using he
  change ‖(𝓕 f) v‖ * a^m ≤ C * ∏ i : Fin d, intWeight (n i)
  rw [show (∏ i : Fin d, intWeight (n i)) = D⁻¹ by simp [intWeight,D,Finset.prod_inv_distrib],
    ← div_eq_mul_inv]
  apply (le_div_iff₀ hD).2
  calc
    _ ≤ (‖(𝓕 f) v‖ * a^m) * a^(2*d) :=
      mul_le_mul_of_nonneg_left hDle (by positivity)
    _ = ‖(𝓕 f) v‖ * a^L := by dsimp only [L]; rw [pow_add]; ring
    _ ≤ (C * (a^L)⁻¹) * a^L := mul_le_mul_of_nonneg_right hh (by positivity)
    _ = C := by rw [mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), mul_one]



variable {E G : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace G]

/-- The exact physical/fundamental-cell affine change of variables. -/
def affinePull (L : G ≃L[ℝ] E) (a : E) : 𝓢(E,ℂ) →L[ℂ] 𝓢(G,ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ L).comp
    (SchwartzMap.compSubConstCLM ℂ (-a))

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace G] in
@[simp] theorem affinePull_apply (L : G ≃L[ℝ] E) (a : E) (f : 𝓢(E,ℂ)) (x : G) :
    affinePull L a f x = f (L x+a) := by
  simp only [affinePull, ContinuousLinearMap.comp_apply, SchwartzMap.compCLMOfContinuousLinearEquiv_apply,
    Function.comp_apply, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace G] in
@[simp] theorem affinePull_inverse (L : G ≃L[ℝ] E) (a : E) (f : 𝓢(E,ℂ)) :
    affinePull L.symm (-L.symm a) (affinePull L a f) = f := by
  ext x
  simp only [affinePull_apply, map_add, map_neg, ContinuousLinearEquiv.apply_symm_apply]
  rw [neg_add_cancel_right]

omit [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [CompleteSpace E]
  [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] [CompleteSpace G] in
theorem affinePull_tsupport (L : G ≃L[ℝ] E) (a : E) (f : 𝓢(E,ℂ)) :
    tsupport (affinePull L a f : G → ℂ) =
      (fun x => L x+a) ⁻¹' tsupport (f : E → ℂ) := by
  let e : G ≃ₜ E := L.toHomeomorph.trans (Homeomorph.addRight a)
  change _ = e ⁻¹' tsupport (f : E → ℂ)
  rw [tsupport, tsupport, e.preimage_closure]
  congr 1
  ext x
  simp only [Function.mem_support, affinePull_apply, Set.mem_preimage]
  rfl

omit [CompleteSpace E] in
theorem phase_norm (w x : E) : ‖phase w x‖ = 1 := by
  simp only [phase_apply, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
    Complex.ofReal_im, Complex.I_im, mul_zero, zero_mul, sub_zero, Real.exp_zero]

/-- No growth constant is lost to the translational part of the affine
chart change: it supplies only a scalar Fourier character of modulus one. -/
theorem affinePull_maskedPhase (L : G ≃L[ℝ] E) (a : E) (f : 𝓢(E,ℂ)) (w : E) :
    affinePull L a (maskedPhase f w) =
      phase w a • maskedPhase (affinePull L a f) (L.toContinuousLinearMap.adjoint w) := by
  ext x
  simp only [affinePull_apply, maskedPhase_apply, smul_apply, smul_eq_mul]
  rw [show L x = L.toContinuousLinearMap x from rfl, phase_comp_affine]
  ring

/-- The whole mode expansion transports in the true Schwartz topology. -/
theorem affinePull_hasSum {ι : Type*} (L : G ≃L[ℝ] E) (a : E) (f mask : 𝓢(E,ℂ))
    (c : ι → ℂ) (w : ι → E) (h : HasSum (fun i => c i • maskedPhase mask (w i)) f) :
    HasSum (fun i => (c i * phase (w i) a) •
      maskedPhase (affinePull L a mask) (L.toContinuousLinearMap.adjoint (w i)))
      (affinePull L a f) := by
  simpa only [map_smul, affinePull_maskedPhase, smul_smul] using (affinePull L a).hasSum h


open Set
abbrev CubeSpace (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Any compact collection of fixed physical supports fits in one open
fundamental cell after an exact invertible scalar affine change of chart. -/
theorem compact_fits_open_cell {d : ℕ} {K : Set (CubeSpace d)} (hK : IsCompact K) :
    ∃ (L : CubeSpace d ≃L[ℝ] CubeSpace d) (a : CubeSpace d),
      {x | L x+a ∈ K} ⊆ {x | ∀ i, x i ∈ Ioo (0:ℝ) 1} := by
  obtain ⟨b,hb⟩ := hK.isBounded.subset_closedBall (0 : CubeSpace d)
  let M : ℝ := 2*(1+max b 0)
  have hM : 0 < M := by dsimp [M]; linarith [le_max_right b 0]
  have hmargin : b < M/2 := by dsimp [M]; linarith [le_max_left b 0]
  let L : CubeSpace d ≃L[ℝ] CubeSpace d :=
    (LinearEquiv.smulOfNeZero ℝ (CubeSpace d) M hM.ne').toContinuousLinearEquiv
  let a : CubeSpace d := WithLp.toLp 2 (fun _ => -M/2)
  refine ⟨L,a, ?_⟩
  intro x hx
  change L x+a ∈ K at hx
  have ht : ‖L x+a‖ ≤ b := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hb hx
  intro i
  have hh : |M*x i-M/2| ≤ b := by
    have he := (PiLp.norm_apply_le (L x+a) i).trans ht
    have hL : (L x+a) i = M*x i-M/2 := by
      change M*x i+(-M/2) = _
      ring
    rw [hL, Real.norm_eq_abs] at he
    exact he
  have h := abs_le.mp hh
  refine ⟨?_,?_⟩
  · by_contra! hi
    exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hM.le hi)) (by linarith [h.1])
  · by_contra! hi
    have he := mul_le_mul_of_nonneg_left hi hM.le
    linarith [h.2]


end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Schwinger.Cut
