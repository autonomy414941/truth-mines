module

public import TruthMines.Results.ReverseMagic.AccessibleVolume
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Logical operator averaging under a twirled input test

The letter G indexes the twirl and J indexes the logical unitaries.
Before normalization the twirled test is written as a squared norm of a
map B. Only commutation with the retained actions is needed. A direct
Cauchy-Schwarz argument replaces trace duality and Parseval.
-/

@[expose] public section
noncomputable section
namespace TruthMines.Results.ReverseMagic.Volume

open Finset
open scoped InnerProductSpace ComplexConjugate

variable {ι J G E : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [Fintype G]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]

abbrev EndC (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := E →L[ℂ] E

def orbit (e : Finset ι → E) (T : G → E → E) (x : E) (S : Finset ι) :=
  ∑ g, ‖⟪e S, T g x⟫_ℂ‖ ^ 2

def event (e : Finset ι → E) (S : Finset ι) (x : E) :=
  ∑ W : Finset ι, if S ⊆ W then ‖⟪e W, x⟫_ℂ‖ ^ 2 else 0

def mass (e : E) (A : J → EndC E) (x : E) :=
  ∑ j, ‖⟪e, A j x⟫_ℂ‖ ^ 2

theorem orbit_sum (e : Finset ι → E) (T : G → E → E) (S : Finset ι) (x : E) :
    above (orbit e T x) S = ∑ g, event e S (T g x) := by
  unfold above orbit event
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun W _ => ?_
  by_cases h : S ⊆ W <;> simp [h]

theorem frequent (e : Finset ι → E) (T : G → E → E) (S : Finset ι)
    (F : Finset G) (r : ℝ) (hr : 0 ≤ r)
    (hf : (Fintype.card G : ℝ) ≤ r * F.card)
    (h0 : ∀ g ∈ F, ∀ x, event e S x = event e S (T g x)) (x : E) :
    Fintype.card G * ‖⟪e S, x⟫_ℂ‖ ^ 2 ≤ r * above (orbit e T x) S := by
  have hn (u : E) : 0 ≤ event e S u := by
    unfold event
    exact sum_nonneg fun _ _ => by split <;> positivity
  have h : ‖⟪e S, x⟫_ℂ‖ ^ 2 ≤ event e S x := by
    unfold event
    simpa only [subset_refl, ite_true] using
      (single_le_sum (f := fun W : Finset ι => if S ⊆ W then ‖⟪e W, x⟫_ℂ‖ ^ 2 else 0)
        (fun _ _ => by split <;> positivity) (mem_univ S))
  apply (mul_le_mul hf h (sq_nonneg _) (by positivity)).trans
  rw [mul_assoc, orbit_sum]
  apply mul_le_mul_of_nonneg_left _ hr
  rw [← nsmul_eq_mul, ← sum_const]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ F) (fun g _ _ => hn (T g x)))
  exact (sum_congr rfl fun g hg => h0 g hg x).le

theorem test_frame (e x : E) (A : J → EndC E) (B : EndC E) (r d K : ℝ)
    (hr : 0 ≤ r) (hK : 0 ≤ K)
    (hb : ∀ u : E, d * ‖⟪e, u⟫_ℂ‖ ^ 2 ≤ r * ‖B u‖ ^ 2)
    (hc : ∀ j, Commute B (A j))
    (hf : ∀ (c : J → ℂ) (u : E),
      ‖∑ j, c j • A j u‖ ^ 2 ≤ K * (∑ j, ‖c j‖ ^ 2) * ‖u‖ ^ 2) :
    d * mass e A x ≤ K * r * ‖B x‖ ^ 2 := by
  let c := fun j => conj ⟪e, A j x⟫_ℂ
  have hs : (∑ j, ‖c j‖ ^ 2) = mass e A x := by simp only [c, mass, Complex.norm_conj]
  have hi : ⟪e, ∑ j, c j • A j x⟫_ℂ = (mass e A x : ℂ) := by
    rw [inner_sum, mass, Complex.ofReal_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [inner_smul_right, mul_comm, ← Complex.normSq_eq_norm_sq]
    exact Complex.mul_conj _
  have he : B (∑ j, c j • A j x) = ∑ j, c j • A j (B x) := by
    rw [map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_smul]
    exact congrArg (c j • ·) (congrArg (fun M : EndC E => M x) (hc j).eq)
  have hm : 0 ≤ mass e A x := sum_nonneg fun _ _ => sq_nonneg _
  rcases hm.eq_or_lt with h|h
  · rw [← h, mul_zero]
    positivity
  have l := hb (∑ j, c j • A j x)
  rw [hi, he, Complex.norm_real, Real.norm_of_nonneg hm] at l
  have q := l.trans (mul_le_mul_of_nonneg_left (hf c (B x)) hr)
  rw [hs] at q
  apply le_of_mul_le_mul_right _ h
  linarith only [q]

/-- Unnormalized frame sum over a Hamming ball. The cost is controlled
by the exponential moment of the actual twirl, independently of width. -/
theorem accessible (e : Finset ι → E) (T : G → E → E)
    (x : E) (A : J → EndC E) (B : Finset ι → EndC E)
    (F : Finset ι → Finset G) (R y K : ℝ)
    (hy : 0 < y) (hR : y ≤ R) (hK : 0 ≤ K)
    (hc : ∀ S j, Commute (B S) (A j))
    (hf : ∀ (c : J → ℂ) (u : E),
      ‖∑ j, c j • A j u‖ ^ 2 ≤ K * (∑ j, ‖c j‖ ^ 2) * ‖u‖ ^ 2)
    (hfr : ∀ S, (Fintype.card G : ℝ) ≤ R ^ S.card * (F S).card)
    (h0 : ∀ S g, g ∈ F S → ∀ u, event e S u = event e S (T g u))
    (hb : ∀ S u, ‖B S u‖ ^ 2 = above (orbit e T u) S) (m : ℕ) :
    ∑ S : Finset ι with S.card ≤ m, Fintype.card G * mass (e S) A x ≤
      K * (R/y)^m * ∑ S : Finset ι, Real.exp (y*S.card) * orbit e T x S := by
  have hr : 0 ≤ R := hy.le.trans hR
  refine count_exp (p := orbit e T x) (fun _ => sum_nonneg fun _ _ => sq_nonneg _) hK hy hR ?_ m
  intro S
  rw [← hb S x]
  refine test_frame _ _ _ _ _ _ _ (pow_nonneg hr _) hK ?_ (hc S) hf
  intro u
  rw [hb]
  exact frequent e T S (F S) _ (pow_nonneg hr _) (hfr S) (h0 S) u

end TruthMines.Results.ReverseMagic.Volume
