module

public import TruthMines.Results.SquarefreeBoxes.Mask

/-!
# One exceptional polynomial for every coordinate

We may enlarge the discarded hypersurface by any fixed polynomial
factor before taking the line bound. This permits a single choice
that works for all directions and at every scale.
-/

@[expose] public section

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace SquarefreeBoxes

variable {α τ : Type} [Fintype α] [Fintype τ]

theorem masked_stability {F : MvPolynomial (Option τ) ℤ}
    (hF : Squarefree (map (Int.castRingHom ℚ) F)) {ε : ℝ} (he : 0 < ε) :
    ∃ Q : MvPolynomial (Option τ) ℚ, Q ≠ 0 ∧ ∀ P, Q ∣ P →
    ∃ C : ℝ, 0 < C ∧ ∀ H : ℕ, 0 < H → ∀ t ∈ cube τ H,
    ∀ N : ℕ, N ≤ H → H ≤ 2*N →
      |mean (mask F P ∘ liftTuple t) N - mean (mask F P ∘ liftTuple t) H| ≤
        C * (H : ℝ)^(ε-1/2) := by
  obtain ⟨q,A,hq,hA,h⟩ := axis_stability hF he
  refine ⟨rename some q, ((rename_injective _ (Option.some_injective τ)).ne hq).trans_eq
    (map_zero _), ?_⟩
  intro P hd
  refine ⟨A + 4*(optionEquivLeft ℚ τ P).natDegree,by positivity,?_⟩
  intro H hh t ht N hn hl
  by_cases hu : ∃ n : ℕ, aeval (point (liftTuple t n)) P ≠ 0
  · have hq' : aeval (point t) q ≠ 0 := by
      obtain ⟨n,hu'⟩ := hu
      intro hz
      have hh' := map_dvd (aeval (point (liftTuple t n))) hd
      rw [aeval_rename, show point (liftTuple t n) ∘ some = point t from rfl, hz,
        zero_dvd_iff] at hh'
      exact hu' hh'
    have h₁ := mask_line F hu hh hl he
    have h₂ := mask_line F hu hh (show H ≤ 2*H by omega) he
    have h₃ := h H hh t ht hq' N hn hl
    have h₄ := abs_sub_le (mean (mask F P ∘ liftTuple t) N)
      (mean (test F ∘ liftTuple t) N) (mean (mask F P ∘ liftTuple t) H)
    have h₅ := abs_sub_le (mean (test F ∘ liftTuple t) N)
      (mean (test F ∘ liftTuple t) H) (mean (mask F P ∘ liftTuple t) H)
    rw [abs_sub_comm] at h₂
    linarith only [h₁,h₂,h₃,h₄,h₅]
  · push Not at hu
    simp only [mean, Function.comp_apply, mask, hu, ite_true, sum_const_zero, zero_div,
      sub_zero, abs_zero]
    positivity

variable [DecidableEq α]

def LineBound (g : (α → ℕ) → ℝ) (i : α) (ε C : ℝ) : Prop :=
  ∀ H : ℕ, 0 < H → ∀ x ∈ cube α H, ∀ N : ℕ, N ≤ H → H ≤ 2*N →
    |mean (fun n => g (Function.update x i n)) N -
     mean (fun n => g (Function.update x i n)) H| ≤ C * (H : ℝ)^(ε-1/2)

lemma direction_bound {F : MvPolynomial α ℤ} (hF : Squarefree (map (Int.castRingHom ℚ) F))
    {ε : ℝ} (he : 0 < ε) (i : α) :
    ∃ Q : MvPolynomial α ℚ, Q ≠ 0 ∧ ∀ P, Q ∣ P →
      ∃ C : ℝ, 0 < C ∧ LineBound (mask F P) i ε C := by
  let e := Equiv.optionSubtypeNe i
  have h : Squarefree (map (Int.castRingHom ℚ) (rename e.symm F)) := by
    rw [map_rename]
    exact transport_squarefree (renameEquiv ℚ e.symm).toMulEquiv hF
  obtain ⟨Q,hQ,hq⟩ := masked_stability h he
  refine ⟨rename e Q, ((rename_injective _ e.injective).ne hQ).trans_eq (map_zero _), ?_⟩
  intro P hP
  have hd : Q ∣ rename e.symm P := by
    simpa only [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply] using map_dvd (rename e.symm) hP
  obtain ⟨C,hC,hc⟩ := hq _ hd
  refine ⟨C,hC,?_⟩
  intro H hh x hx N hn hl
  let t (j : {j // j ≠ i}) := x j
  have ht : t ∈ cube _ H := mem_cube.mpr fun j => mem_cube.mp hx j
  have hu (n : ℕ) : liftTuple t n ∘ e.symm = Function.update x i n := by
    funext j
    obtain ⟨k,rfl⟩ := e.surjective j
    rw [Function.comp_apply, Equiv.symm_apply_apply]
    cases k with
    | none => simp [e, liftTuple]
    | some k => simp [e, liftTuple, Function.update_of_ne k.property,t]
  have hs : mask (rename e.symm F) (rename e.symm P) ∘ liftTuple t =
      fun n => mask F P (Function.update x i n) := by
    funext n
    rw [Function.comp_apply,mask,mask,aeval_rename]
    have h₁ : point (liftTuple t n) ∘ e.symm = point (Function.update x i n) := by
      rw [← hu]; rfl
    have h₂ : output (rename e.symm F) (liftTuple t n) = output F (Function.update x i n) := by
      rw [output, eval_rename, ← hu]; rfl
    simp only [h₁,test,h₂]
  rw [← hs]
  exact hc H hh t ht N hn hl

theorem all_directions [Nonempty α] {F : MvPolynomial α ℤ}
    (hF : Squarefree (map (Int.castRingHom ℚ) F)) {ε : ℝ} (he : 0 < ε) :
    ∃ (P : MvPolynomial α ℚ) (C : ℝ), P ≠ 0 ∧ 0 < C ∧
      ∀ i, LineBound (mask F P) i ε C := by
  choose Q hQ hq using direction_bound hF he
  let P := ∏ j, Q j
  have hd (i : α) : Q i ∣ P := dvd_prod_of_mem _ (mem_univ i)
  choose A hA ha using fun i => hq i P (hd i)
  refine ⟨P,∑ j, A j,prod_ne_zero_iff.mpr (fun j _ => hQ j),
    sum_pos (fun j _ => hA j) univ_nonempty,?_⟩
  intro i H hh x hx N hn hl
  exact (ha i H hh x hx N hn hl).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (f := A) (fun j _ => (hA j).le) (mem_univ i)) (by positivity))

end SquarefreeBoxes
