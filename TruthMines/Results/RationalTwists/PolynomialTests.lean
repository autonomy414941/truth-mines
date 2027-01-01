module

public import TruthMines.Results.RationalTwists.Compact

/-!
# Polynomial descriptions of the real tests
-/

@[expose] public section

open Filter Polynomial Real Finset TruthMines.Core.NumberTheory.PowerFree TruthMines.Core.NumberTheory.PowerFree.BinaryForms
open scoped Classical Topology

noncomputable section

namespace RationalTwists

def IsPoly (g : ℝ × ℝ → ℝ) :=
  ∃ P : Curve, ∀ u, P.evalEval u.1 u.2 = g u

variable {g h : ℝ × ℝ → ℝ}

lemma IsPoly.const (c : ℝ) : IsPoly (fun _ => c) :=
  ⟨C (C c),by simp⟩

lemma IsPoly.fst : IsPoly Prod.fst := ⟨C X,fun u => by rw [evalEval_C,eval_X]⟩
lemma IsPoly.snd : IsPoly Prod.snd := ⟨X,by simp⟩

lemma IsPoly.add (hg : IsPoly g) (hh : IsPoly h) : IsPoly (fun u => g u + h u) := by
  obtain ⟨P,hP⟩ := hg
  obtain ⟨Q,hQ⟩ := hh
  exact ⟨P+Q,fun u => by rw [evalEval_add,hP,hQ]⟩

lemma IsPoly.sub (hg : IsPoly g) (hh : IsPoly h) : IsPoly (fun u => g u - h u) := by
  obtain ⟨P,hP⟩ := hg
  obtain ⟨Q,hQ⟩ := hh
  exact ⟨P-Q,fun u => by rw [evalEval_sub,hP,hQ]⟩

lemma IsPoly.mul (hg : IsPoly g) (hh : IsPoly h) : IsPoly (fun u => g u * h u) := by
  obtain ⟨P,hP⟩ := hg
  obtain ⟨Q,hQ⟩ := hh
  exact ⟨P*Q,fun u => by rw [evalEval_mul,hP,hQ]⟩

lemma IsPoly.pow (hg : IsPoly g) (n : ℕ) : IsPoly (fun u => g u ^ n) := by
  obtain ⟨P,hP⟩ := hg
  exact ⟨P^n,fun u => by rw [evalEval_pow,hP]⟩

lemma IsPoly.sum {α : Type} (s : Finset α) {v : α → ℝ × ℝ → ℝ} (hv : ∀ i, IsPoly (v i)) :
    IsPoly (fun u => ∑ i ∈ s, v i u) := by
  induction s using Finset.induction_on with
  | empty => simpa using IsPoly.const 0
  | @insert i t hi ih =>
    simp_rw [sum_insert hi]
    exact (hv i).add ih

lemma IsPoly.bin (hg : IsPoly g) (hh : IsPoly h) (F : ℤ[X]) (n : ℕ) :
    IsPoly (fun u => poly F n (g u,h u)) := by
  simpa only [poly, bin_eq_sum] using
    (IsPoly.sum (range (n+1)) (fun i => ((IsPoly.const (F.coeff i : ℝ)).mul (hg.pow i)).mul (hh.pow (n-i))))

lemma IsPoly.positive (hg : IsPoly g) : Stable (fun X p => 0 < g (scaled X p)) := by
  obtain ⟨P,hP⟩ := hg
  exact (stable_positive P).equiv (fun _ _ _ => by rw [hP])

lemma IsPoly.lt (hg : IsPoly g) (hh : IsPoly h) :
    Stable (fun X p => g (scaled X p) < h (scaled X p)) :=
  (hh.sub hg).positive.equiv (fun _ _ _ => sub_pos)

lemma IsPoly.le (hg : IsPoly g) (hh : IsPoly h) :
    Stable (fun X p => g (scaled X p) ≤ h (scaled X p)) :=
  (hh.lt hg).not.equiv (fun _ _ _ => not_lt)

lemma IsPoly.eq (hg : IsPoly g) (hh : IsPoly h) :
    Stable (fun X p => g (scaled X p) = h (scaled X p)) :=
  ((hg.le hh).and (hh.le hg)).equiv (fun _ _ _ => le_antisymm_iff.symm)

lemma IsPoly.nonzero (hg : IsPoly g) : Stable (fun X p => g (scaled X p) ≠ 0) :=
  (hg.eq (.const 0)).not

lemma IsPoly.bounded (hg : IsPoly g) (c : ℝ) :
    Stable (fun X p => |g (scaled X p)| ≤ c) :=
  (((IsPoly.const (-c)).le hg).and (hg.le (.const c))).equiv (fun _ _ _ => abs_le.symm)

lemma scaled_poly (F : ℤ[X]) (n : ℕ) (X : ℝ) (p : Point) :
    poly F n (scaled X p) = X⁻¹^n * (form F n p : ℝ) := by
  rw [scaled,poly_scale,poly_real]

lemma scaled_height {X : ℝ} (hx : 0 < X) (p : Point) (L : ℝ) :
    |(scaled X p).1| ≤ L ∧ |(scaled X p).2| ≤ L ↔ ht p ≤ L*X := by
  simp only [scaled,realPt,Prod.smul_fst,Prod.smul_snd,smul_eq_mul,abs_mul,abs_inv,abs_of_pos hx,
    inv_mul_le_iff₀ hx,ht,max_le_iff,mul_comm X L]

lemma stable_height (L : ℝ) : Stable (fun X p => ht p ≤ L*X) :=
  ((IsPoly.fst.bounded L).and (IsPoly.snd.bounded L)).equiv fun _ hx p => scaled_height hx p L

lemma stable_nonzero (F : ℤ[X]) (n : ℕ) : Stable (fun _ p => form F n p ≠ 0) := by
  refine (IsPoly.fst.bin IsPoly.snd F n).nonzero.equiv ?_
  intro X hx p
  rw [scaled_poly,mul_ne_zero_iff,Int.cast_ne_zero]
  exact and_iff_right (by positivity)

lemma stable_form_size (F : ℤ[X]) (n y : ℕ) :
    Stable (fun X p => |(form F n p : ℝ)| ≤ X^n*(y : ℝ)^2) := by
  refine ((IsPoly.fst.bin IsPoly.snd F n).bounded ((y : ℝ)^2)).equiv ?_
  intro X hx p
  rw [scaled_poly,abs_mul,abs_pow,abs_inv,abs_of_pos hx,inv_pow,inv_mul_le_iff₀ (by positivity)]

end RationalTwists
