module

public import TruthMines.Results.StrictStability.TraceSeries
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
Scalar descent for the translates of a series on the free monoid.

The proof adapts the coefficientwise linear-functional argument in the
Alpöge–Anonymous–Claude proof suite, reading edition module
`P.Elimination.W.WittEliminationScalarDescent`. There the operation
preserved by descent is substitution into a Witt polynomial. Here the
coefficients are indexed by words, and both concatenation actions commute
with the functional. A finite set of complex interpolation equations
therefore gives rational interpolation on exactly the same samples.
-/

@[expose] public noncomputable section

namespace TruthMines.Results.StrictStability

open Matrix Submodule

def FiniteKernel (f : Word → Word → ℂ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x y : Word → I → ℂ),
    ∀ u v, f u v = ∑ i, x u i * y v i

theorem FiniteKernel.flip {f : Word → Word → ℂ} (h : FiniteKernel f) :
    FiniteKernel (fun u v => f v u) := by
  obtain ⟨I,hI,x,y,h⟩ := h
  exact ⟨I,hI,y,x,fun u v => by dsimp only; rw [h]; simp [mul_comm]⟩

theorem FiniteKernel.mul {f g : Word → Word → ℂ} (hf : FiniteKernel f)
    (hg : FiniteKernel g) : FiniteKernel (fun u v => f u v * g u v) := by
  obtain ⟨I,hI,x,y,h⟩ := hf
  obtain ⟨J,hJ,p,q,k⟩ := hg
  refine ⟨I × J,inferInstance,fun u i => x u i.1 * p u i.2,
    fun v i => y v i.1 * q v i.2,fun u v => ?_⟩
  dsimp only
  rw [h,k,Finset.sum_mul_sum,Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem finite_trace (K : ℤ) (u : ℂ) :
    FiniteKernel (fun v w => (runM K u (v++w)).trace) := by
  refine ⟨Fin 2 × Fin 2,inferInstance,fun v i => runM K u v i.1 i.2,
    fun w i => runM K u w i.2 i.1,fun v w => ?_⟩
  dsimp only
  rw [run_append,Fintype.sum_prod_type]
  simp [Matrix.trace,Matrix.mul_apply]

theorem finite_traced (s : ℝ) : FiniteKernel (fun u v => traced s (u++v)) := by
  unfold traced
  generalize spectrum = S
  induction S using Multiset.induction_on with
  | empty =>
    exact ⟨Unit,inferInstance,fun _ _ => 1,fun _ _ => 1,by simp⟩
  | @cons e S ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,sq]
    have he := finite_trace e.1 (point s e)
    exact (he.mul he).mul (by simpa only [sq] using ih)

private theorem projected :
    ∃ ℓ : Module.Dual ℚ ℂ, ∀ q : ℚ, ℓ q = q := by
  let i := Algebra.linearMap ℚ ℂ
  have hi : Function.Injective i := (algebraMap ℚ ℂ).injective
  obtain ⟨ℓ,hℓ⟩ := i.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  exact ⟨ℓ,fun q => DFunLike.congr_fun hℓ q⟩

/-- Descend a relation using one functional at every word, including
the empty word. -/
theorem descend_relation {I : Type} [Fintype I] (r : Word → ℚ) (x : I → Word → ℚ)
    (c : I → ℂ) (h : ∀ w, (r w:ℂ) = ∑ i, c i * (x i w:ℂ)) :
    ∃ d : I → ℚ, ∀ w, r w = ∑ i, d i * x i w := by
  obtain ⟨ℓ,hℓ⟩ := projected
  refine ⟨fun i => ℓ (c i),fun w => ?_⟩
  rw [←hℓ (r w),h,map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (c i),←Rat.smul_def,map_smul,Rat.smul_def,mul_comm]
  simp

private theorem sample_vectors {I : Type} [Fintype I] (x : Word → I → ℂ) :
    ∃ (U : Type) (_ : Fintype U) (u : U → Word) (z : U), u z = [] ∧
      ∀ w : Word, ∃ d : U → ℂ, ∀ i, x w i = ∑ j, d j * x (u j) i := by
  classical
  obtain ⟨S,hS,hspan⟩ := (fg_span_iff_fg_span_finset_subset (Set.range x)).mp
    (IsNoetherian.noetherian (span ℂ (Set.range x)))
  let T := insert (x []) S
  have ht (i : T) : i.val ∈ Set.range x := by
    rcases Finset.mem_insert.mp i.property with h|h
    · exact ⟨[],h.symm⟩
    exact hS h
  choose v hv using ht
  let u := fun i : T => if i.val = x [] then [] else v i
  have hu (i : T) : x (u i) = i.val := by
    unfold u
    split
    · exact Eq.symm ‹_›
    exact hv _
  refine ⟨T,inferInstance,u,⟨x [],Finset.mem_insert_self _ _⟩,by simp [u],fun w => ?_⟩
  have hh : x w ∈ span ℂ (Set.range (fun i : T => x (u i))) := by
    have he : x w ∈ span ℂ (Set.range x) := subset_span (Set.mem_range_self _)
    rw [hspan] at he
    refine span_mono ?_ he
    intro i hi
    exact ⟨⟨i,Finset.mem_insert_of_mem hi⟩,hu _⟩
  obtain ⟨d,hd⟩ := (mem_span_range_iff_exists_fun ℂ).mp hh
  refine ⟨d,fun i => ?_⟩
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using congrFun hd.symm i

structure Samples (f : Word → Word → ℚ) (U : Type) [Fintype U] where
  word : U → Word
  zero : U
  empty : word zero = []
  expand (w : Word) : ∃ d : U → ℚ, ∀ v, f w v = ∑ i, d i * f (word i) v

theorem samples_exist (f : Word → Word → ℚ)
    (h : FiniteKernel (fun u v => (f u v:ℂ))) :
    ∃ (U : Type) (_ : Fintype U), Nonempty (Samples f U) := by
  obtain ⟨I,hI,x,y,hxy⟩ := h
  obtain ⟨U,hU,u,z,hz,h⟩ := sample_vectors x
  refine ⟨U,hU,⟨u,z,hz,fun w => ?_⟩⟩
  obtain ⟨c,hc⟩ := h w
  refine descend_relation (f w) (fun i => f (u i)) c ?_
  intro v
  simp only [hxy,hc,Finset.sum_mul,Finset.mul_sum,mul_assoc]
  rw [Finset.sum_comm]

end TruthMines.Results.StrictStability
