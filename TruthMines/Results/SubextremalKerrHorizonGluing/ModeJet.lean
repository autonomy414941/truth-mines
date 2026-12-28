module

public import TruthMines.Results.BlackHoleUniqueness.Calculus4
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Normal jets of separated modes

Keep the full sequence of normal derivatives as functions of latitude. The
coefficient of order n carries rate λ + nκ. No convergence of a Taylor series
is required. In particular the product law is a finite convolution, even for
merely smooth data.
-/

@[expose] public section
noncomputable section
open Filter Set Topology
open scoped ContDiff
namespace TruthMines.SubextremalKerrHorizonGluing.ModeJet
open TruthMines.BlackHoleUniqueness

abbrev Field := Vec4 → ℂ
abbrev Profile := ℕ → ℝ → ℂ

def D (i : Fin 4) (f : Field) (x : Vec4) := fderiv ℝ f x (basisVec4 i)

def normal (n : ℕ) (f : Field) := (D 0)^[n] f

def band (x : Vec4) : Prop := x 0 = 0 ∧ x 2 ∈ Ioo (-1 : ℝ) 1

def phase (α : ℝ) (m : ℤ) (x : Vec4) : ℂ :=
  Complex.exp ((α : ℂ) * ((x 1 : ℂ) - 1) + Complex.I * m * (x 3 : ℂ))

def Smooth (f : Field) (x : Vec4) : Prop :=
  ∀ᶠ y in 𝓝 x, ContDiffAt ℝ (⊤ : ℕ∞) f y

structure Represents (κ α : ℝ) (m : ℤ) (f : Field) (a : Profile) : Prop where
  smooth : ∀ x, band x → Smooth f x
  coeff : ∀ n x, band x → normal n f x = phase (α + n * κ) m x * a n (x 2)

variable {κ α μ : ℝ} {m l : ℤ} {f g : Field} {a b : Profile} {x : Vec4}

lemma Smooth.diff (hf : Smooth f x) : DifferentiableAt ℝ f x :=
  hf.self_of_nhds.differentiableAt (by simp)

lemma Smooth.d (hf : Smooth f x) (i : Fin 4) : Smooth (D i f) x := by
  filter_upwards [hf] with y hy
  exact (hy.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiffAt_const

@[simp] lemma normal_zero (f : Field) : normal 0 f = f := rfl

lemma normal_succ (n : ℕ) (f : Field) : normal (n+1) f = D 0 (normal n f) :=
  Function.iterate_succ_apply' (D 0) n f

lemma Smooth.normal_smooth (hf : Smooth f x) (n : ℕ) : Smooth (normal n f) x := by
  induction n with
  | zero => exact hf
  | succ n ih => rw [normal_succ]; exact ih.d 0

lemma Smooth.comm (hf : Smooth f x) (i j : Fin 4) : D i (D j f) x = D j (D i f) x := by
  exact TruthMines.Core.Analysis.HyperbolicPDE.Quasilinear.chartJet_comm
    (hf.self_of_nhds.of_le (by simp : (2 : WithTop ℕ∞) ≤ (⊤ : ℕ∞))) i j

lemma Smooth.normal_d (hf : Smooth f x) (i : Fin 4) (n : ℕ) :
    normal n (D i f) x = D i (normal n f) x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [normal_succ, normal_succ, ← (hf.normal_smooth n).comm 0 i]
    have he : normal n (D i f) =ᶠ[𝓝 x] D i (normal n f) :=
      hf.eventually_nhds.mono fun y hy => ih hy
    exact congrArg (fun A : Vec4 →L[ℝ] ℂ => A (basisVec4 0)) (he.fderiv_eq (𝕜 := ℝ))

def line (x : Vec4) (i : Fin 4) (t : ℝ) := x + t • basisVec4 i

lemma d_line (hf : DifferentiableAt ℝ f x) (i : Fin 4) :
    HasDerivAt (fun t => f (line x i t)) (D i f x) 0 := by
  have h : HasFDerivAt f (fderiv ℝ f x) (line x i 0) := by
    simpa [line] using hf.hasFDerivAt
  exact h.comp_hasDerivAt 0 (hasDerivAt_shift_basisVec4 x i 0)

lemma Smooth.on_line (hf : Smooth f x) (n : ℕ) :
    iteratedDeriv n (fun t => f (line x 0 t)) 0 = normal n f x := by
  induction n generalizing f with
  | zero => simp [line]
  | succ n ih =>
    have he : deriv (fun t => f (line x 0 t)) =ᶠ[𝓝 (0 : ℝ)] fun t => D 0 f (line x 0 t) := by
      have hc : Tendsto (line x 0) (𝓝 0) (𝓝 x) := by
        unfold line; simpa using (hasDerivAt_shift_basisVec4 x 0 0).continuousAt.tendsto
      filter_upwards [hc.eventually hf] with t ht
      exact ((ht.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_shift_basisVec4 x 0 t)).deriv
    rw [iteratedDeriv_succ', he.iteratedDeriv_eq, ih (hf.d 0)]
    exact congrFun (Function.iterate_succ_apply (D 0) n f).symm x

lemma Smooth.line_cd (hf : Smooth f x) (n : ℕ) :
    ContDiffAt ℝ n (fun t => f (line x 0 t)) 0 := by
  have hl : ContDiff ℝ n (line x 0) :=
    contDiff_const.add (contDiff_id.smul contDiff_const)
  have h : ContDiffAt ℝ n f (line x 0 0) := by
    simpa [line] using hf.self_of_nhds.of_le (by simp : (n : WithTop ℕ∞) ≤ (⊤ : ℕ∞))
  exact h.comp 0 hl.contDiffAt

def convolution (a b : Profile) : Profile := fun n z =>
  ∑ i ∈ Finset.range (n + 1), (n.choose i : ℂ) * a i z * b (n-i) z

lemma phase_add (α μ : ℝ) (m l : ℤ) (x : Vec4) :
    phase (α + μ) (m + l) x = phase α m x * phase μ l x := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma Represents.mul (hf : Represents κ α m f a) (hg : Represents κ μ l g b) :
    Represents κ (α + μ) (m + l) (f * g) (convolution a b) where
  smooth y hy := (hf.smooth y hy).and (hg.smooth y hy) |>.mono fun _ h => h.1.mul h.2
  coeff n y hy := by
    have h := hf.smooth y hy
    have k := hg.smooth y hy
    have hfg : Smooth (f * g) y := (h.and k).mono fun _ hv => hv.1.mul hv.2
    rw [← hfg.on_line]
    simp only [Pi.mul_apply, iteratedDeriv_fun_mul (h.line_cd n) (k.line_cd n),
      convolution, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [h.on_line, k.on_line, hf.coeff _ _ hy, hg.coeff _ _ hy,
      show α + μ + n * κ = (α + i * κ) + (μ + (↑(n-i) : ℝ) * κ) by
        rw [Nat.cast_sub hi']; ring, phase_add]
    ring

lemma Represents.add (hf : Represents κ α m f a) (hg : Represents κ α m g b) :
    Represents κ α m (f + g) (a + b) where
  smooth y hy := (hf.smooth y hy).and (hg.smooth y hy) |>.mono fun _ h => h.1.add h.2
  coeff n y hy := by
    have h := hf.smooth y hy
    have k := hg.smooth y hy
    have hfg : Smooth (f + g) y := (h.and k).mono fun _ hv => hv.1.add hv.2
    rw [← hfg.on_line]
    simp only [Pi.add_apply, iteratedDeriv_fun_add (h.line_cd n) (k.line_cd n),
      h.on_line, k.on_line, hf.coeff _ _ hy, hg.coeff _ _ hy, mul_add]

lemma Represents.du (hf : Represents κ α m f a) :
    Represents κ (α + κ) m (D 0 f) (fun n => a (n+1)) where
  smooth y hy := (hf.smooth y hy).d _
  coeff n y hy := by
    rw [show normal n (D 0 f) = normal (n+1) f from
      (Function.iterate_succ_apply (D 0) n f).symm, hf.coeff _ _ hy]
    rw [show α + (↑(n+1) : ℝ) * κ = α + κ + n * κ by push_cast; ring]

lemma Represents.tangent (hf : Represents κ α m f a) (n : ℕ) (hx : band x)
    (i : Fin 4) (hi : i ≠ 0) :
    normal n (D i f) x =
      deriv (fun t => phase (α + n * κ) m (line x i t) * a n (line x i t 2)) 0 := by
  have h := hf.smooth x hx
  rw [h.normal_d, ← (d_line (h.normal_smooth n).diff i).deriv]
  apply Filter.EventuallyEq.deriv_eq
  have hc : Tendsto (line x i) (𝓝 0) (𝓝 x) := by
    unfold line; simpa using (hasDerivAt_shift_basisVec4 x i 0).continuousAt.tendsto
  have hz := ((coordCLM4 2).continuous.tendsto x).comp hc
  filter_upwards [hz.eventually (isOpen_Ioo.mem_nhds hx.2)] with t ht
  exact hf.coeff _ _ ⟨by simp [line, basisVec4_apply, hx.1, Ne.symm hi], ht⟩

lemma Represents.dz (hf : Represents κ α m f a) :
    Represents κ α m (D 2 f) (fun n => deriv (a n)) where
  smooth y hy := (hf.smooth y hy).d _
  coeff n y hy := by
    rw [hf.tangent n hy 2 (by decide)]
    simp [phase, line, basisVec4_apply, deriv_const_mul_field, deriv_comp_const_add]

private lemma phase_line (α : ℝ) (m : ℤ) (x : Vec4) (i : Fin 4) (t : ℝ) :
    phase α m (line x i t) =
      phase α m x * Complex.exp (((α : ℂ) * basisVec4 i 1 +
        Complex.I * m * basisVec4 i 3) * t) := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  simp [line]
  ring

private lemma phase_deriv (c A : ℂ) :
    deriv (fun t : ℝ => c * Complex.exp (A * t)) 0 = c * A := by
  simpa using (((hasDerivAt_id (0 : ℝ)).ofReal_comp.const_mul A).cexp.const_mul c).deriv

lemma Represents.dv (hf : Represents κ α m f a) :
    Represents κ α m (D 1 f) (fun n z => (↑(α + n * κ) : ℂ) * a n z) where
  smooth y hy := (hf.smooth y hy).d _
  coeff n y hy := by
    rw [hf.tangent n hy 1 (by decide)]
    simp_rw [phase_line]
    simp [line, basisVec4_apply, deriv_mul_const_field, phase_deriv]; ring

lemma Represents.dφ (hf : Represents κ α m f a) :
    Represents κ α m (D 3 f) (fun n z => Complex.I * m * a n z) where
  smooth y hy := (hf.smooth y hy).d _
  coeff n y hy := by
    rw [hf.tangent n hy 3 (by decide)]
    simp_rw [phase_line]
    simp [line, basisVec4_apply, deriv_mul_const_field, phase_deriv]; ring

/-- A covariant u index contributes one unit of boost weight. -/
def wt (κ : ℝ) (i : Fin 4) := if i = 0 then κ else 0

def partialJet (κ α : ℝ) (m : ℤ) (a : Profile) (i : Fin 4) : Profile :=
  ![fun n => a (n + 1), fun n z => (↑(α + n * κ) : ℂ) * a n z,
    fun n => deriv (a n), fun n z => Complex.I * m * a n z] i

lemma Represents.d (hf : Represents κ α m f a) (i : Fin 4) :
    Represents κ (α + wt κ i) m (D i f) (partialJet κ α m a i) := by
  fin_cases i
  · exact hf.du
  · convert! hf.dv using 1; exact add_zero α
  · convert! hf.dz using 1; exact add_zero α
  · convert! hf.dφ using 1; exact add_zero α

lemma Represents.congr (hf : Represents κ α m f a)
    (he : ∀ y, band y → f =ᶠ[𝓝 y] g) : Represents κ α m g a where
  smooth y hy := by
    filter_upwards [he y hy |>.eventually_nhds, hf.smooth y hy] with z hz hs
    change f =ᶠ[𝓝 z] g at hz
    exact hs.congr_of_eventuallyEq hz.symm
  coeff n y hy := by
    have eq : ∀ k : ℕ, normal k f =ᶠ[𝓝 y] normal k g := by
      intro k
      induction k with
      | zero => exact he y hy
      | succ k ih =>
        rw [normal_succ, normal_succ]
        filter_upwards [ih.eventually_nhds] with z hz
        change normal k f =ᶠ[𝓝 z] normal k g at hz
        exact congrArg (fun A : Vec4 →L[ℝ] ℂ => A (basisVec4 0)) (hz.fderiv_eq (𝕜 := ℝ))
    rw [← (eq n).self_of_nhds, hf.coeff n y hy]

lemma Represents.zero (κ α : ℝ) (m : ℤ) :
    Represents κ α m (fun _ => 0) (fun _ _ => 0) where
  smooth _ _ := Eventually.of_forall fun _ => contDiffAt_const
  coeff n y _ := by
    have h : normal n (fun _ => 0) = fun _ => 0 := by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [normal_succ, ih]
        funext x
        simp [D]
    rw [h, mul_zero]

lemma Represents.sub (hf : Represents κ α m f a) (hg : Represents κ α m g b) :
    Represents κ α m (f - g) (a - b) where
  smooth y hy := (hf.smooth y hy).and (hg.smooth y hy) |>.mono fun _ h => h.1.sub h.2
  coeff n y hy := by
    have h := hf.smooth y hy
    have k := hg.smooth y hy
    have hfg : Smooth (f - g) y := (h.and k).mono fun _ hv => hv.1.sub hv.2
    rw [← hfg.on_line]
    simp only [Pi.sub_apply, iteratedDeriv_fun_sub (h.line_cd n) (k.line_cd n),
      h.on_line, k.on_line, hf.coeff _ _ hy, hg.coeff _ _ hy, mul_sub]

lemma Represents.sum {ι : Type} (s : Finset ι) {F : ι → Field} {A : ι → Profile}
    (h : ∀ i, Represents κ α m (F i) (A i)) :
    Represents κ α m (fun x => ∑ i ∈ s, F i x) (fun n z => ∑ i ∈ s, A i n z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Represents.zero κ α m
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

def base (a : ℝ → ℂ) : Profile
  | 0 => a
  | _ + 1 => fun _ => 0

lemma Represents.independent (κ α : ℝ) (m : ℤ) (a : ℝ → ℂ)
    (hs : ∀ y, band y → Smooth f y)
    (he : ∀ y, band y → f y = phase α m y * a (y 2))
    (hu : ∀ y, band y → ∀ t, f (line y 0 t) = f y) :
    Represents κ α m f (base a) where
  smooth := hs
  coeff n y hy := by
    cases n with
    | zero => simpa [base] using he y hy
    | succ n =>
      rw [← (hs y hy).on_line, funext (hu y hy), iteratedDeriv_succ']
      simp [base]

end TruthMines.SubextremalKerrHorizonGluing.ModeJet
