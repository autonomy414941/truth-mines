module

public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickEnergyApproximation
public import TruthMines.Core.OperatorTheory.OsterwalderSchrader.WickWords
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! # Fourier testing for ordered products with noncommuting fields

At each finite approximation, all the energy variables are separate positive
frequencies: keeping vector coefficients avoids any joint projection-valued
measure for the fields. Strong pointwise convergence of contractions is stable
under the finite ordered products needed for the infinite-volume limit.
-/

@[expose] public section

noncomputable section

namespace TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum

open ComplexTime CyclicSpectrum _root_.MeasureTheory Filter FourierTransform
open scoped SchwartzMap FourierTransform Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (T : H →L[ℂ] H) (hT : T.IsPositive) (hn : ‖T‖ ≤ 1)

def gridCharacter {n : ℕ} (p t : Fin n → ℝ) : ℂ :=
  ∏ i, energyCharacter (t i) (p i)

open scoped RealInnerProductSpace
theorem gridCharacter_eq {n : ℕ} (p : Fin n → ℝ) (t : EuclideanSpace ℝ (Fin n)) :
    gridCharacter p (fun i => t i) =
      Complex.exp (((-2*Real.pi*inner ℝ t (WithLp.toLp 2 p):ℝ):ℂ)*Complex.I) := by
  unfold gridCharacter energyCharacter
  rw [← Complex.exp_sum, PiLp.inner_apply]
  congr 1
  simp only [RCLike.inner_apply,conj_trivial]
  push_cast
  rw [Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem inverseFourier_grid {n : ℕ} (m : 𝓢(EuclideanSpace ℝ (Fin n),ℂ)) (p : Fin n → ℝ) :
    (∫ t : EuclideanSpace ℝ (Fin n), (𝓕⁻ m) t * gridCharacter p (fun i => t i)) =
      m (WithLp.toLp 2 p) := by
  calc
    _ = 𝓕 ((𝓕⁻ m : 𝓢(EuclideanSpace ℝ (Fin n),ℂ)) : EuclideanSpace ℝ (Fin n) → ℂ) (WithLp.toLp 2 p) := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      filter_upwards [] with t
      rw [gridCharacter_eq,smul_eq_mul,mul_comm]
    _ = _ := by
      change (𝓕 (𝓕⁻ m) : 𝓢(EuclideanSpace ℝ (Fin n),ℂ)) _ = _
      rw [fourier_fourierInv_eq]

/-- A finite linear superposition of positive-frequency characters, with
vector coefficients. Used only as approximants, not as a joint spectral measure. -/
inductive PosModes {E : Type*} [AddCommMonoid E] [Module ℂ E] {n : ℕ} :
    ((Fin n → ℝ) → E) → Prop
  | tone (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i) (v : E) :
      PosModes (fun t => gridCharacter p t • v)
  | zero : PosModes (fun _ => (0:E))
  | add {f g} : PosModes f → PosModes g → PosModes (fun t => f t + g t)

theorem modes_add_sum {E : Type*} [AddCommMonoid E] [Module ℂ E]
    {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → (Fin n → ℝ) → E)
    (hf : ∀ i ∈ s, PosModes (f i)) : PosModes (fun t => ∑ i ∈ s, f i t) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (PosModes.zero (E:=E) (n:=n))
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using
      (hf i (Finset.mem_insert_self i s)).add (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

omit [CompleteSpace H] in
theorem modes_prepend {n : ℕ} {g : (Fin n → ℝ) → H} (hg : PosModes g)
    (e : ℝ) (he : 0 ≤ e) (L : H →L[ℂ] H) :
    PosModes (fun t : Fin (n+1) → ℝ => energyCharacter (t 0) e • L (g fun i => t i.succ)) := by
  induction hg with
  | zero => simpa using (PosModes.zero (E:=H) (n:=n+1))
  | add hu hv iu iv => simpa only [map_add,smul_add] using iu.add iv
  | tone p hp v =>
    have hpos (i : Fin (n+1)) : 0 ≤ (Fin.cons (α := fun _ : Fin (n+1) => ℝ) e p) i := by
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using he
      · simpa using hp j
    convert PosModes.tone (Fin.cons (α := fun _ : Fin (n+1) => ℝ) e p) hpos (L v) using 1
    funext t
    simp only [map_smul,gridCharacter,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,smul_smul]

omit [CompleteSpace H] in
theorem finite_word_modes {ι : Type*} [Fintype ι] (p : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (K : ι → H →L[ℂ] H) (Ω : H) (n : ℕ) (A : Fin n → H →L[ℂ] H) :
    PosModes (wordVector (fun t : ℝ => (∑ k : ι, energyCharacter t (p k) • K k : H →L[ℂ] H))
      Ω n A) := by
  classical
  induction n with
  | zero =>
    have h := PosModes.tone (n:=0) (fun _ => (0:ℝ)) (fun _ => le_rfl) Ω
    simpa [gridCharacter,wordVector] using h
  | succ n ih =>
    let B := fun t : ℝ => (∑ k : ι, energyCharacter t (p k) • K k : H →L[ℂ] H)
    let v := wordVector (fun t => B t) Ω n (fun i => A i.succ)
    have hv : PosModes v := ih _
    have h := modes_add_sum (n:=n+1) Finset.univ
      (fun (k : ι) (t : Fin (n+1) → ℝ) =>
        energyCharacter (t 0) (p k) • ((K k).comp (A 0)) (v fun i => t i.succ))
      (fun k _ => modes_prepend hv (p k) (hp k) ((K k).comp (A 0)))
    convert h using 1
    funext t
    simp only [wordVector,sum_apply,smul_apply,
      ContinuousLinearMap.comp_apply,v,B]

theorem grid_norm {n : ℕ} (p t : Fin n → ℝ) : ‖gridCharacter p t‖ = 1 := by
  simp only [gridCharacter, norm_prod, energyCharacter, Complex.norm_exp_ofReal_mul_I, Finset.prod_const_one]

omit [CompleteSpace H] in
theorem modes_test {n : ℕ} (m : 𝓢(EuclideanSpace ℝ (Fin n),ℂ))
    (hm : ∀ p : Fin n → ℝ, (∀ i, 0 ≤ p i) → m (WithLp.toLp 2 p) = 0)
    (u : H) {g : (Fin n → ℝ) → H} (hg : PosModes g) :
    Integrable (fun t : EuclideanSpace ℝ (Fin n) => (𝓕⁻ m) t * inner ℂ u (g (fun i => t i))) ∧
    (∫ t : EuclideanSpace ℝ (Fin n), (𝓕⁻ m) t * inner ℂ u (g (fun i => t i))) = 0 := by
  induction hg with
  | zero => simp
  | add hu hv iu iv =>
    simp only [inner_add_right,mul_add]
    exact ⟨iu.1.add iv.1,by rw [integral_add iu.1 iv.1,iu.2,iv.2,add_zero]⟩
  | tone p hp v =>
    have hc : Continuous (fun t : EuclideanSpace ℝ (Fin n) => gridCharacter p (fun i => t i)) := by
      simp_rw [gridCharacter_eq]
      fun_prop
    have hi : Integrable (fun t : EuclideanSpace ℝ (Fin n) => (𝓕⁻ m) t * gridCharacter p (fun i => t i)) :=
      (𝓕⁻ m).integrable.mul_bdd hc.aestronglyMeasurable
        (Filter.Eventually.of_forall fun t => (grid_norm p _).le)
    simp only [inner_smul_right,← mul_assoc]
    exact ⟨hi.mul_const _,by rw [integral_mul_const, inverseFourier_grid,hm p hp,zero_mul]⟩

/-- Passing a uniformly bounded field coefficient through a Schwartz pairing requires
only pointwise convergence. No uniform bound on all operator derivatives is involved. -/
theorem limit_zero_pairing {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (q : 𝓢(E,ℂ)) (g : ℕ → E → ℂ) (f : E → ℂ) (C : ℝ)
    (hI : ∀ n, Integrable (fun t => q t * g n t)) (hzero : ∀ n, (∫ t, q t * g n t) = 0)
    (hC : ∀ n t, ‖g n t‖ ≤ C) (hc : ∀ t, Tendsto (fun n => g n t) atTop (𝓝 (f t))) :
    (∫ t, q t * f t) = 0 := by
  have h := tendsto_integral_of_dominated_convergence (fun t => ‖q t‖*C)
    (fun n => (hI n).aestronglyMeasurable) (q.integrable.norm.mul_const C)
    (fun n => Filter.Eventually.of_forall fun t => (norm_mul _ _).le.trans
      (mul_le_mul_of_nonneg_left (hC n t) (norm_nonneg _)))
    (Filter.Eventually.of_forall fun t => tendsto_const_nhds.mul (hc t))
  exact tendsto_nhds_unique h (by simpa only [hzero] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℂ)) atTop (𝓝 0)))

omit [CompleteSpace H] in
theorem word_tendsto_strong {D : Type*} (B : ℕ → D → H →L[ℂ] H) (C : D → H →L[ℂ] H)
    (hb : ∀ m t, ‖B m t‖ ≤ 1) (hv : ∀ t x, Tendsto (fun m => B m t x) atTop (𝓝 (C t x)))
    (Ω : H) (n : ℕ) (A : Fin n → H →L[ℂ] H) (z : Fin n → D) :
    Tendsto (fun m => wordVector (fun t => B m t) Ω n A z) atTop
      (𝓝 (wordVector (fun t => C t) Ω n A z)) := by
  induction n with
  | zero => exact tendsto_const_nhds
  | succ n ih =>
    let vs := fun m => A 0 (wordVector (fun t => B m t) Ω n (fun i => A i.succ) (fun i => z i.succ))
    let v := A 0 (wordVector (fun t => C t) Ω n (fun i => A i.succ) (fun i => z i.succ))
    have hc : Tendsto vs atTop (𝓝 v) :=
      (A 0).continuous.continuousAt.tendsto.comp (ih (fun i => A i.succ) (fun i => z i.succ))
    have hz : Tendsto (fun m => B m (z 0) (vs m-v)) atTop (𝓝 0) := by
      apply squeeze_zero_norm (a:=fun m => ‖vs m-v‖)
      · intro m
        exact ((B m (z 0)).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hb m _))
      · exact tendsto_iff_norm_sub_tendsto_zero.mp hc
    simpa only [map_sub,sub_add_cancel,zero_add,wordVector,vs,v] using hz.add (hv (z 0) v)

omit [CompleteSpace H] in
theorem matrix_word_bound {D : Type*} (B : D → H →L[ℂ] H) (u v : H) (n : ℕ)
    (A : Fin n → H →L[ℂ] H) (z : Fin n → D) (hb : ∀ i, ‖B (z i)‖ ≤ 1) :
    ‖inner ℂ u (wordVector (fun t => B t) v n A z)‖ ≤ ‖u‖*((∏ i, ‖A i‖)*‖v‖) :=
  (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (word_contraction_bound B v n A z hb) (norm_nonneg u))

end TruthMines.Core.OperatorTheory.OsterwalderSchrader.Wick.TemporalSpectrum
