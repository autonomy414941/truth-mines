module

public import TruthMines.Results.SphericalPoints.IntegralGrowth
public import TruthMines.Results.SphericalPoints.Separation

/-!
# Uniform Bézout identities

Apply the resultant identity over the ring of integer-valued functions
of polynomial growth on the parameter set. Both multipliers thus have
uniform polynomial bounds, without choices depending on a specialized
greatest common divisor.
-/

@[expose] public section

noncomputable section

open Polynomial

namespace SphericalPoints

variable {ι : Type*} {s : Signature} {e : Equation}

def BoundedBezout (f : Chart s e) (k : ℕ) : Prop :=
  |(f.res : ℝ)| ≤ e.W^k ∧ ∃ p q : ℤ[X], p.natDegree ≤ s.m ∧ q.natDegree ≤ s.m ∧
    (∀ i, |(p.coeff i : ℝ)| ≤ e.W^k) ∧ (∀ i, |(q.coeff i : ℝ)| ≤ e.W^k) ∧
    f.G .a * p + f.G .b * q = C f.res

lemma BoundedBezout.mono {f : Chart s e} {j k : ℕ}
    (h : BoundedBezout f j) (hj : j ≤ k) : BoundedBezout f k := by
  obtain ⟨hr,p,q,hp,hq,h₁,h₂,he⟩ := h
  have ht := pow_le_pow_right₀ e.one_le hj
  exact ⟨hr.trans ht,p,q,hp,hq,fun i => (h₁ i).trans ht,fun i => (h₂ i).trans ht,he⟩

theorem bounded_bezout (E : ι → Equation) (f : ∀ t, Chart s (E t))
    (h : ∀ i j, (fun t => ((f t).G i).coeff j) ∈ (budget E).ints) :
    ∃ k : ℕ, ∀ t, BoundedBezout (f t) k := by
  let w := budget E
  let F (i : Slot) := pack w.ints (s.n i) (fun t => (f t).G i) (h i)
  have he (t : ι) (i : Slot) : (F i).map (specialize w.ints t) = (f t).G i :=
    pack_map _ _ _ _ (fun t => (f t).degree i) t
  have hd (i : Slot) : (F i).natDegree ≤ s.n i := pack_degree ..
  let R := resultant (F .a) (F .b) (s.n .a) (s.n .b)
  have hr (t : ι) : specialize w.ints t R = (f t).res := by
    unfold R
    rw [← resultant_map_map, he, he]
    rfl
  obtain ⟨p,q,hp,hq,hb⟩ := exists_mul_add_mul_eq_C_resultant _ _
    (hd .a) (hd .b) (Or.inl (s.npos _).ne')
  obtain ⟨j,hj⟩ := (w.ints_mem _).mp R.property
  obtain ⟨l,hl⟩ := w.coeffs p
  obtain ⟨m,hm⟩ := w.coeffs q
  refine ⟨j+l+m,fun t => ?_⟩
  have hP : p.natDegree ≤ s.m :=
    (natDegree_le_of_degree_le hp.le).trans (s.le_m .b)
  have hQ : q.natDegree ≤ s.m :=
    (natDegree_le_of_degree_le hq.le).trans (s.le_m .a)
  refine ⟨?_, p.map (specialize w.ints t), q.map (specialize w.ints t),
    natDegree_map_le.trans hP, natDegree_map_le.trans hQ,
    fun i => (hl t i).trans (pow_le_pow_right₀ (w.one_le t) (by omega)),
    fun i => (hm t i).trans (pow_le_pow_right₀ (w.one_le t) (by omega)), ?_⟩
  · rw [← hr t]
    exact (hj t).trans (pow_le_pow_right₀ (w.one_le t) (by omega))
  · have hh := congrArg (Polynomial.map (specialize w.ints t)) hb
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
      he, he, hr] at hh
    exact hh

end SphericalPoints
