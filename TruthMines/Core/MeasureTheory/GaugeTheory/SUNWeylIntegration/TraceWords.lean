module

public import TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration.TraceCasimir
public import TruthMines.Core.MeasureTheory.GaugeTheory.CompactCentralFourierAlgebra

/-! # Trace-word Casimir calculus

Products of arbitrary signed trace powers are stable under the exact
special-unitary Casimir. All cross terms are the existing frame
contractions; no restriction on word length or degree is made.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

open scoped BigOperators Matrix
open Finset Matrix MeasureTheory
namespace TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration

variable {N : ℕ}

/-- Product of signed power traces, including the empty product. -/
def traceWord (N : ℕ) : List ℤ → C(SUN N,ℂ)
  | [] => 1
  | m::l => tracePower m * traceWord N l

@[simp] theorem traceWord_nil : traceWord N [] = 1 := rfl
@[simp] theorem traceWord_cons (m : ℤ) (l : List ℤ) :
    traceWord N (m::l) = tracePower m * traceWord N l := rfl

theorem traceWord_append (l k : List ℤ) :
    traceWord N (l++k) = traceWord N l * traceWord N k := by
  induction l with
  | nil => simp
  | cons m l ih => simp [ih,mul_assoc]

/-- The first derivative in a frame direction. -/
def wordPrime (a : FrameIndex N) : List ℤ → C(SUN N,ℂ)
  | [] => 0
  | m::l => tracePrime a m * traceWord N l + tracePower m * wordPrime a l

/-- The second derivative, keeping both ordered mixed terms. -/
def wordSecond (a : FrameIndex N) : List ℤ → C(SUN N,ℂ)
  | [] => 0
  | m::l => (traceSecond a m * traceWord N l + tracePrime a m * wordPrime a l) +
            (tracePrime a m * wordPrime a l + tracePower m * wordSecond a l)

theorem wordPrime_spec (hN : 0 < N) (a : FrameIndex N) (l : List ℤ) :
    Along (groupMotion hN a) (traceWord N l) (wordPrime a l) := by
  induction l with
  | nil => exact Along.const 1
  | cons m l ih => exact (tracePrime_spec hN a m).mul ih

theorem wordSecond_spec (hN : 0 < N) (a : FrameIndex N) (l : List ℤ) :
    Along (groupMotion hN a) (wordPrime a l) (wordSecond a l) := by
  induction l with
  | nil => exact Along.zero
  | cons m l ih =>
    exact ((traceSecond_spec hN a m).mul (wordPrime_spec hN a l)).add
      ((tracePrime_spec hN a m).mul ih)

/-- Sum of the actual second derivatives on a trace word. -/
def wordLaplace (N : ℕ) (l : List ℤ) : C(SUN N,ℂ) :=
  ∑ a : FrameIndex N, wordSecond a l

/-- The mixed first derivative pairing with one signed trace power. -/
def wordCross (N : ℕ) (m : ℤ) (l : List ℤ) : C(SUN N,ℂ) :=
  ∑ a : FrameIndex N, tracePrime a m * wordPrime a l

@[simp] theorem wordCross_nil (m : ℤ) : wordCross N m [] = 0 := by
  simp [wordCross,wordPrime]

theorem wordCross_cons (hN : 0 < N) (m n : ℤ) (l : List ℤ) :
    wordCross N m (n::l) = traceCross m n * traceWord N l + tracePower n * wordCross N m l := by
  calc
    _ = ∑ a : FrameIndex N,
        (tracePrime a m * tracePrime a n * traceWord N l +
          tracePower n * (tracePrime a m * wordPrime a l)) := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp [wordPrime]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul, ← Finset.mul_sum, sum_tracePrime_mul hN]
      rfl

@[simp] theorem wordLaplace_nil : wordLaplace N [] = 0 := by
  simp [wordLaplace,wordSecond]

/-- The full product rule for the trace-word Casimir. -/
theorem wordLaplace_cons (hN : 0 < N) (m : ℤ) (l : List ℤ) :
    wordLaplace N (m::l) = traceLaplace N m * traceWord N l +
        2 * wordCross N m l + tracePower m * wordLaplace N l := by
  calc
    _ = ∑ a : FrameIndex N, (traceSecond a m * traceWord N l +
          2 * (tracePrime a m * wordPrime a l) + tracePower m * wordSecond a l) := by
      apply Finset.sum_congr rfl
      intro a _
      dsimp [wordSecond]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.sum_mul, ← Finset.mul_sum,
        ← Finset.mul_sum, sum_traceSecond hN]
      rfl

theorem traceWord_mem_flowC2 (hN : 0 < N) (l : List ℤ) :
    traceWord N l ∈ flowC2 (groupMotion hN) :=
  fun a => ⟨wordPrime a l,wordSecond a l,wordPrime_spec hN a l, wordSecond_spec hN a l⟩

theorem wordLaplace_eq_flowLaplace (hN : 0 < N) (l : List ℤ) :
    flowLaplace (groupMotion hN) (groupMotion_zero hN)
      ⟨traceWord N l,traceWord_mem_flowC2 hN l⟩ = wordLaplace N l := by
  change (∑ a : FrameIndex N, secondAlong (groupMotion hN)
      ⟨traceWord N l,traceWord_mem_flowC2 hN l⟩ a) = _
  apply Finset.sum_congr rfl
  intro a _
  exact secondAlong_eq (groupMotion hN) (groupMotion_zero hN) _ a
    (wordPrime_spec hN a l) (wordSecond_spec hN a l)

/-- Haar average annihilates the exact Casimir on every trace product. -/
theorem integral_wordLaplace_zero (hN : 0 < N) (l : List ℤ) :
    (∫ g, wordLaplace N l g ∂sunHaar N) = 0 := by
  rw [← wordLaplace_eq_flowLaplace hN l]
  exact integral_flowLaplace_zero _ (sunHaar N) (continuous_groupMotion hN)
    (groupMotion_zero hN) _

/-- Pointwise reading of the existing compact-group centrality predicate. -/
theorem isCentral_iff_conj_apply {f : C(SUN N,ℂ)} :
    CompactHarmonic.IsCentral f ↔ ∀ g v : SUN N, f (v*g*v⁻¹) = f g :=
  ⟨fun h g v => congrArg (fun k : C(SUN N,ℂ) => k g) (h v),
    fun h v => ContinuousMap.ext (fun g => h g v)⟩

theorem tracePower_conjugate (m : ℤ) (g v : SUN N) :
    tracePower m (v*g*v⁻¹) = tracePower m g := by
  have h : (v*g*v⁻¹)^m = v * g^m * v⁻¹ := (map_zpow (MulAut.conj v).toMonoidHom g m).symm
  simp only [tracePower_apply,h]
  change (v.val * (g^m).val * v.valᴴ).trace = (g^m).val.trace
  rw [Matrix.trace_mul_cycle, show v.valᴴ * v.val = 1 from
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp v.prop).1,one_mul]

theorem traceWord_isClass (l : List ℤ) : CompactHarmonic.IsCentral (traceWord N l) := by
  rw [isCentral_iff_conj_apply]
  intro g v
  induction l with
  | nil => simp
  | cons m l ih => simp only [traceWord_cons,ContinuousMap.mul_apply,tracePower_conjugate m g v, ih]

end TruthMines.Core.MeasureTheory.GaugeTheory.SUNWeylIntegration
