module

public import TruthMines.Results.TridiscGrowth.Extraction
public import TruthMines.Results.TridiscGrowth.Waves
public import Mathlib.Analysis.Complex.AbsMax

/-!
# From signed sums to analytic polynomials

Positive leading signs ensure that all powers are nonnegative. The ordinary
tridisc bound follows by the maximum modulus principle one coordinate at a time.
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace TruthMines.Results.TridiscGrowth

variable {m : ℕ} {S : Set (Leaf m)} {F : Wave m} {x : Code m}

def term (x : Code m) (c : ℂ) : Poly :=
  MvPolynomial.monomial (index (expo x)) c

def polynomial (F : Wave m) : Poly := (F.map fun p => term p.1 p.2).sum

lemma eval_term (hx : Fits S plus x) (c : ℂ) (z : Z) :
    MvPolynomial.eval z (term x c) = c * character z x := by
  rw [term, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
  refine congrArg (c * ·) (prod_congr rfl fun a _ => ?_)
  rw [index_apply, expo, ← zpow_natCast, Int.toNat_of_nonneg (hx.freq_pos a).le]

lemma selected_term (hx : Fits S plus x) (c : ℂ) :
    selected m (term x c) = if IsAtom x then c else 0 := by
  simp only [selected, array, term, MvPolynomial.coeff_monomial, index_injective.eq_iff,
    hx.expo_eq_tip]
  by_cases ha : IsAtom x
  · rw [ite_eq_left ha]
    obtain ⟨j, hj⟩ := ha
    rw [sum_eq_single_of_mem j (mem_univ _), ite_eq_left hj]
    intro i _ hi
    apply ite_eq_right
    intro he
    apply hi
    apply tip_injective
    rw [← expo_atom, ← he, hj, expo_atom]
  · have hn (j : Leaf m) : x ≠ atom j := fun h => ha ⟨j, h⟩
    simp [ha, hn]

lemma degree_term (hx : Fits S plus x) (c : ℂ) :
    (term x c).totalDegree ≤ 4 ^ (m ^ 3 + 1) := by
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three]
  simp only [index_apply, id_eq]
  have h₀ := hx.expo_bound 0
  have h₁ := hx.expo_bound 1
  have h₂ := hx.expo_bound 2
  omega

lemma to_polynomial (h : Supported S plus F) :
    (polynomial F).totalDegree ≤ 4 ^ (m ^ 3 + 1) ∧
    selected m (polynomial F) = mass F ∧
    ∀ z, MvPolynomial.eval z (polynomial F) = value F z := by
  induction F with
  | nil => simp [polynomial, selected, array, mass, value]
  | cons p F ih =>
    have hp := h p (List.mem_cons_self ..)
    obtain ⟨hd, hm, hv⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    have he : polynomial (p :: F) = term p.1 p.2 + polynomial F := rfl
    have hs (f g : Poly) : selected m (f + g) = selected m f + selected m g := by
      simp [selected, array, sum_add_distrib]
    rw [he, hs, selected_term hp, hm]
    refine ⟨(MvPolynomial.totalDegree_add _ _).trans (max_le (degree_term hp _) hd), rfl, ?_⟩
    intro z
    rw [map_add, eval_term hp, hv]
    rfl

lemma slice_differentiable (p : Poly) (a : Axis) (z : Z) :
    Differentiable ℂ (fun w : ℂ => MvPolynomial.eval (Function.update z a w) p) := by
  induction p using MvPolynomial.induction_on with
  | C c => simp only [MvPolynomial.eval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    refine hp.mul ?_
    by_cases h : i = a
    · subst i; simp only [Function.update_self]; exact differentiable_id
    · simp only [Function.update_of_ne h]; exact differentiable_const _

lemma closed_bound (p : Poly) (h : ∀ z, OnTorus z → ‖MvPolynomial.eval z p‖ ≤ 1) :
    ∀ z : Z, (∀ a, ‖z a‖ ≤ 1) → ‖MvPolynomial.eval z p‖ ≤ 1 := by
  have generalize_bound (s : Finset Axis) : ∀ z : Z, (∀ a, ‖z a‖ ≤ 1) →
      (∀ a ∉ s, ‖z a‖ = 1) → ‖MvPolynomial.eval z p‖ ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => exact fun z _ hz => h z (fun a => hz a (notMem_empty _))
    | @insert a s _ ih =>
      intro z hz hb
      have hbdy (w : ℂ) (hw : w ∈ frontier (Metric.closedBall (0 : ℂ) 1)) :
          ‖MvPolynomial.eval (Function.update z a w) p‖ ≤ 1 := by
        rw [frontier_closedBall _ one_ne_zero, Metric.mem_sphere, dist_zero_right] at hw
        apply ih
        · intro i
          by_cases e : i = a
          · simpa [e] using hw.le
          · simpa [Function.update_of_ne e] using hz i
        · intro i hi
          by_cases e : i = a
          · simpa [e] using hw
          · rw [Function.update_of_ne e]
            exact hb i (by simp [e, hi])
      have hmem : z a ∈ closure (Metric.closedBall (0 : ℂ) 1) :=
        subset_closure (by simpa [Metric.mem_closedBall] using hz a)
      have hr := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall
        (slice_differentiable p a z).diffContOnCl hbdy hmem
      simpa only [Function.update_eq_self] using hr
  exact fun z hz => generalize_bound univ z hz (by simp)

end TruthMines.Results.TridiscGrowth
