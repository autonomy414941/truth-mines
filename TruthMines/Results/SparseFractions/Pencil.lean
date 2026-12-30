module

public import TruthMines.Results.SparseFractions.Height
import Mathlib.LinearAlgebra.Basis.VectorSpace
public import TruthMines.Results.SparseFractions.Persistence

/-!
# Specialization of a diagonal parameter

At a long gap the actual parameter has logarithmic height larger than
any fixed multiple of the previous prefix length. If the tensor lands
in a fixed subspace, a univariate root bound thus makes the entire
pencil land there.
-/

@[expose] public section
noncomputable section

namespace TruthMines.SparseFractions

open TruthMines.Core.NumberTheory.ContinuedFractions
open Filter Finset Real
open TruthMines.Core.NumberTheory.Arith
open scoped Classical Topology

open Polynomial

variable {K J : Type} [Field K] [NumberField K] [Fintype J] {u : ℕ → ℕ}

private theorem layer_height (x : K) (j : ℕ) :
    affineHeight (fun i : ℕ => if i = j then x else 0) ≤ height x := by
  let v : Bool → K := fun b => cond b x 0
  refine (affineHeight_mono (Set.finite_range v) ?_).trans ((affineHeight_le_sum v).trans ?_)
  · rintro _ ⟨i,rfl⟩
    by_cases h : i = j
    · exact ⟨true,by simp [v,h]⟩
    · exact ⟨false,by simp [v,h]⟩
  · simp [v]

private theorem test_height (A : J → Mat K) (f : Module.Dual K (Tensor J K)) :
    projectiveHeight (test A f).coeff ≤ log ((univ : Finset J).powerset.card : ℝ) +
      ∑ s ∈ univ.powerset, height (f (layer A s)) := by
  apply (projectiveHeight_le_affineHeight _).trans
  let x (s : Finset J) (i : ℕ) := if i = s.card then f (layer A s) else 0
  have he : (test A f).coeff = fun i => ∑ s ∈ univ.powerset, x s i := by
    funext i
    simp only [test, finsetSum_coeff, coeff_C_mul_X_pow, x]
  rw [he]
  have hx (s : Finset J) : (Set.range (x s)).Finite :=
    Set.finite_range_ite Set.finite_range_const Set.finite_range_const
  refine (affineHeight_sum_le (x := x) (fun s _ => hx s)).trans ?_
  exact add_le_add le_rfl (sum_le_sum fun s _ => layer_height _ _)

/-- The parameter escapes every bound linear in the prefix length. -/
def Huge (u : ℕ → ℕ) (z : ℕ → K) : Prop :=
  ∀ C : ℝ, ∀ᶠ n in atTop, C * ((u n : ℝ) + 1) < height (z n)

variable {Y : ℕ → Tensor J K} {z : ℕ → K}

private theorem pencil_form (hy : ∀ i j, Fits u (fun n => Y n i j))
    (hz : Huge u z) (B : Tensor J K) (f : Module.Dual K (Tensor J K)) :
    ∀ᶠ n in atTop, f (Y n * pack (fun _ => torus (z n)) * B) = 0 →
      ∀ s : K, f (Y n * pack (fun _ => torus s) * B) = 0 := by
  let A : J → Mat K := fun _ => vertical K
  let g (n : ℕ) := (f.comp (LinearMap.mulRight K B)).comp (LinearMap.mulLeft K (Y n))
  let P (n : ℕ) := test A (g n)
  have he (n : ℕ) (t : K) : (P n).eval (t-1) = f (Y n * pack (fun _ => torus t) * B) := by
    have hl : (1 : Mat K) + (t - 1) • vertical K = torus t := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [vertical,torus]
    simp only [P,test_eval,A,hl]
    rfl
  have hc : Cost u (fun n => projectiveHeight (P n).coeff) := by
    have h (s : Finset J) : Fits u (fun n => g n (layer A s)) :=
      Fits.linear hy ((f.comp (LinearMap.mulRight K B)).comp
        (LinearMap.mulRight K (layer A s)))
    exact ((Cost.const (log ((univ : Finset J).powerset.card : ℝ))).add
      (Cost.sum univ.powerset (v := fun n s => height (g n (layer A s))) h)).mono
        fun n => test_height A (g n)
  obtain ⟨C,hC⟩ := (Cost.const (log 2)).add (((Cost.const (log 2)).add hc).add
    (Cost.const (height (1 : K))))
  filter_upwards [hz C] with n hn hf
  have hp : P n = 0 := by
    by_contra hp
    have hr : (P n).IsRoot (z n - 1) := (he n (z n)).trans hf
    apply hn.not_ge
    have heq : height (z n) ≤ log 2 + (height (z n - 1) + height (1 : K)) := by
      simpa only [sub_add_cancel] using height_add_le (z n - 1) 1
    exact heq.trans ((add_le_add le_rfl (add_le_add (height_root_le hp hr) le_rfl)).trans (hC n))
  intro s
  rw [← he,hp,eval_zero]

private theorem pencil_space (hy : ∀ i j, Fits u (fun n => Y n i j))
    (hz : Huge u z) (B : Tensor J K) (W : Submodule K (Tensor J K)) :
    ∀ᶠ n in atTop, Y n * pack (fun _ => torus (z n)) * B ∈ W →
      ∀ s : K, Y n * pack (fun _ => torus s) * B ∈ W := by
  have : Module.Free K W.dualAnnihilator := Module.Free.of_divisionRing K W.dualAnnihilator
  let b := Module.finBasis K W.dualAnnihilator
  filter_upwards [eventually_all.mpr fun i => pencil_form hy hz B (b i).val] with n hn h s
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp fun f hf => ?_
  let x : W.dualAnnihilator := ⟨f,hf⟩
  let g : W.dualAnnihilator →ₗ[K] K :=
    (Module.Dual.eval K (Tensor J K) (Y n * pack (fun _ => torus s) * B)).comp
      W.dualAnnihilator.subtype
  change g x = 0
  rw [← b.sum_repr x, map_sum]
  refine sum_eq_zero fun i _ => ?_
  have hi : g (b i) = 0 :=
    hn i ((Submodule.mem_dualAnnihilator _).mp (b i).property _ h) s
  rw [map_smul, hi, smul_zero]

theorem free_of_height {a : ℕ → J → K} (hy : ∀ i j, Fits u (fun n => Y n i j))
    (hz : Huge u z) (step : ∀ n, ∃ c : K, c ≠ 0 ∧ Y (n+1) =
      c • (Y n * pack (fun _ => torus (z n)) * pack (fun j => shock (a n j)))) :
    FreeGaps Y a := by
  intro W t s
  filter_upwards [pencil_space hy hz (pack (fun j => shock (t j))) W] with n hn ht hw
  obtain ⟨c,hc,he⟩ := step n
  rw [he,ht] at hw
  exact hn ((W.smul_mem_iff hc).mp hw) s

end TruthMines.SparseFractions
