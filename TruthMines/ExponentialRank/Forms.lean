import TruthMines.ExponentialRank.Eliminate
import TruthMines.SharpBias.Planes

/-! Homogeneous systems written as sums of products of coordinate functions.
The parameter indexing the terms can include repeated monomials. -/

namespace TruthMines.ExponentialRank
open SharpBias Finset MvPolynomial
noncomputable section

variable {K A I J S P L : Type*} [Field K] [CommRing A] [Algebra K A]
variable [Fintype S] [Fintype J]

def value (a : J → S → I) (t : J → K) (x : I → A) : A :=
  ∑ j, t j • ∏ s, x (a j s)

theorem scale (a : J → S → I) (t : J → K) (x : I → K) (c : K) :
    value a t (c • x) = c ^ Fintype.card S * value a t x := by
  simp only [value, Pi.smul_apply, smul_eq_mul, prod_mul_distrib, prod_const,
    card_univ, mul_sum, mul_left_comm]

variable [Fintype P] [DecidableEq P]
variable (e : I ≃ P ⊕ L) (b : L → P → K) (a : J → S → I) (t : J → K)

def sectionForm : Poly P K := value a t (rise e b (X : P → Poly P K))

theorem eval_section (u : P → A) :
    aeval u (sectionForm e b a t) = value a t (rise e b u) := by
  simp [sectionForm, value, rise]

theorem section_degree : homogeneous (sectionForm e b a t) (Fintype.card S) := by
  apply IsWeightedHomogeneous.sum
  intro j _
  simp only [Algebra.smul_def]
  apply IsWeightedHomogeneous.C_mul
  have hh : ∀ i, homogeneous (rise e b (X : P → Poly P K) i) 1 := by
    intro i
    apply IsWeightedHomogeneous.sum
    intro p _
    simp only [Algebra.smul_def]
    apply IsWeightedHomogeneous.C_mul
    simpa using isWeightedHomogeneous_X K (weight (univ : Finset P)) p
  simpa [dx] using IsWeightedHomogeneous.prod (univ : Finset S)
    (fun s => rise e b (X : P → Poly P K) (a j s)) (fun _ => dx) (w := weight univ)
      (fun s _ => hh _)

theorem eval_mem {p : Poly P K} {k : ℕ} (h : homogeneous p k) (u : P → A) :
    aeval u p ∈ lin K u ^ k := by
  induction h using IsWeightedHomogeneous.induction_on with
  | zero => simp
  | add _ _ _ _ hp hq => rw [map_add]; exact Submodule.add_mem _ hp hq
  | monomial d r hd =>
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hd
    have hu : ∑ i, d i = k := by simpa [dx, Prod.fst_sum] using congrArg Prod.fst hd
    rw [aeval_monomial, Finsupp.prod_fintype _ _ (by simp), ← Algebra.smul_def]
    apply Submodule.smul_mem
    simpa only [hu] using scale_prod (lin K u) (lin_mem u) (fun i => d i)

theorem prod_degree {m : ℕ} (f : Fin m → P) :
    homogeneous (∏ i, (X (f i) : Poly P K)) m := by
  simpa [dx] using IsWeightedHomogeneous.prod (univ : Finset (Fin m))
    (fun i => X (f i) : Fin m → Poly P K) (fun _ => dx) (w := weight univ)
      (fun i _ => by simpa using isWeightedHomogeneous_X K (weight univ) (f i))

end
end TruthMines.ExponentialRank
