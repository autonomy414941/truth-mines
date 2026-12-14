import TruthMines.CubicSurfaces.Envelopes
import TruthMines.CubicSurfaces.Line
import Mathlib.RingTheory.Nullstellensatz

/-! # A uniform lower bound for the gradient at every place -/

open Real Finset MvPolynomial TruthMines.Core.NumberTheory.Arith
  TruthMines.Core.NumberTheory.Arith.Gauge
open scoped Classical
noncomputable section
namespace CubicSurfaces

/-- The projective hypersurface has no singular point over the algebraic closure.
For a cubic the Euler identity puts every zero of the gradient on the surface. -/
def Smooth (F : Form) :=
  ∀ x : Vec (AlgebraicClosure ℚ), (∀ j, value (pderiv j F) x = 0) → x = 0

def partials (F : Form) (j : Fin 4) : RatForm :=
  MvPolynomial.map (Int.castRingHom ℚ) (pderiv j F)

variable {F : Form}

lemma alg_eval (p : Form) {L : Type} [Field L] [CharZero L] (x : Vec L) :
    aeval x (MvPolynomial.map (Int.castRingHom ℚ) p) = value p x := by
  unfold value
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add,hp,hr]
  | mul_X p i hp => simp only [map_mul,map_X,aeval_X,eval_X,hp]

lemma Smooth.coordinate (h : Smooth F) (r : Fin 4) :
    ∃ k : ℕ, (X r : RatForm)^k ∈ Ideal.span (Set.range (partials F)) := by
  change X r ∈ (Ideal.span (Set.range (partials F))).radical
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure ℚ),mem_vanishingIdeal_iff]
  intro x hx
  have he : x = 0 := by
    refine h x fun j => ?_
    rw [← alg_eval]
    exact mem_zeroLocus_iff.mp hx _ (Ideal.subset_span (Set.mem_range_self j))
  rw [aeval_X,he]
  rfl

structure Loss (F : Form) where
  e : Place ℚ → ℝ
  light : Light e
  nonneg : ∀ v, 0 ≤ e v
  bound : ∀ (v : Place ℚ) (y : Vec ℚ), UnitBox v y → (∃ i, v.abv (y i) = 1) →
    ∃ j, exp (-e v) ≤ v.abv (value (pderiv j F) y)

theorem Smooth.loss (h : Smooth F) : Nonempty (Loss F) := by
  choose k hk using h.coordinate
  choose C hC hc using fun r => ideal_bound _ (hk r)
  let e (v : Place ℚ) := ∑ r, |C r v|
  have hl : Light e := light_sum (f := fun r v => |C r v|) (fun r _ => (hC r).abs)
  refine ⟨⟨e,hl,fun _ => sum_nonneg fun _ _ => abs_nonneg _,?_⟩⟩
  rintro v u hu ⟨r,hr⟩
  have he : C r v ≤ e v := (le_abs_self _).trans
    (single_le_sum (f := fun i => |C i v|) (fun _ _ => abs_nonneg _) (mem_univ r))
  obtain ⟨j,_,hj⟩ := exists_max_image univ
    (fun i => v.abv (value (pderiv i F) u)) univ_nonempty
  refine ⟨j,?_⟩
  by_contra! hlt
  let a := (v.abv (value (pderiv j F) u) + exp (-e v)) / 2
  have hp : 0 < a := by
    have := v.abv.nonneg (value (pderiv j F) u)
    unfold a
    positivity
  have ha : a < exp (-e v) := by unfold a; linarith
  have hh := hc r v u hu (log a) (fun i => by
    rw [exp_log hp]
    exact (hj i (mem_univ _)).trans (by unfold a; linarith))
  rw [map_pow,eval_X,map_pow,hr,one_pow,one_le_exp_iff] at hh
  have : log a < -e v := (log_lt_iff_lt_exp hp).mpr ha
  linarith

end CubicSurfaces
