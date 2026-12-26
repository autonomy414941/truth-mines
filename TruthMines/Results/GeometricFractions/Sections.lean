module

public import TruthMines.Results.GeometricFractions.Cartier
public import TruthMines.Results.GeometricFractions.Regular

/-!
# Splitting a formal relation into residue classes

Replace every variable by T times a fresh variable. A relation with
constant terms zero is then divisible by T. Divide once and take the
coefficients of degrees congruent to r modulo q. For partial derivatives,
the factor from the substitution cancels the division.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial PowerSeries
open scoped Classical Topology

open MvPolynomial

variable {K I : Type} [Field K] [Fintype I] {q r : ℕ}

def weight (s : I →₀ ℕ) := ∑ i, s i

@[simp] theorem weight_single (i : I) (k : ℕ) : weight (Finsupp.single i k) = k := by
  simp [weight,Finsupp.single_apply]

theorem weight_add (s t : I →₀ ℕ) : weight (s+t) = weight s + weight t := by
  simp [weight,sum_add_distrib]

def pieces (q r : ℕ) (divide : Bool) (P : Form I K) : Form I K :=
  ∑ s ∈ P.support, monomial s (takeClass q r
    (let a : K[X] := P.coeff s * Polynomial.X ^ weight s
     if divide then a.divX else a))

theorem pieces_coeff (hq : 0 < q) (r : ℕ) (b : Bool) (P : Form I K) (s : I →₀ ℕ) :
    (pieces q r b P).coeff s = takeClass q r
      (let a : K[X] := P.coeff s * Polynomial.X ^ weight s
       if b then a.divX else a) := by
  simp only [pieces,coeff_sum,coeff_monomial,sum_ite_eq']
  split
  · rfl
  · rename_i h
    rw [mem_support_iff,not_not] at h
    ext k
    simp [take_coeff hq,h]

theorem pieces_box {d : I → ℕ} (hq : 0 < q) (r : ℕ) (b : Bool) {P : Form I K}
    (h : InBox d P) : InBox d (pieces q r b P) := by
  apply h.of_support
  intro s hs
  by_contra hn
  apply mem_support_iff.mp hs
  rw [mem_support_iff,not_not] at hn
  ext k
  simp [pieces_coeff hq,take_coeff hq,hn]

theorem partial_pieces (hq : 0 < q) (r : ℕ) (P : Form I K) (i : I) :
    pderiv i (pieces q r true P) = pieces q r false (pderiv i P) := by
  ext s k
  rw [coeff_pderiv, pieces_coeff hq, pieces_coeff hq,coeff_pderiv,weight_add,weight_single]
  simp only [ite_true, Bool.false_eq_true,ite_false,pow_succ,← mul_assoc]
  have hn : (↑(s i) + 1 : K[X]) = Polynomial.C (↑(s i) + 1 : K) := by simp
  rw [hn,mul_comm _ (Polynomial.C _),Polynomial.coeff_C_mul,take_coeff hq,take_coeff hq,
    Polynomial.coeff_divX,Polynomial.coeff_mul_X]
  rw [mul_comm (P.coeff _) (Polynomial.C _),mul_assoc,Polynomial.coeff_C_mul]

def dilate (hq : 0 < q) (y : I → K⟦X⟧) (i : I) : K⟦X⟧ :=
  PowerSeries.X * PowerSeries.expand q hq.ne' (y i)

theorem read_eq (y : I → K⟦X⟧) (P : Form I K) :
    read y P = ∑ s ∈ P.support, (P.coeff s : K⟦X⟧) * ∏ i, y i ^ s i :=
  eval₂_eq' ..

theorem read_dilate (hq : 0 < q) (y : I → K⟦X⟧) (P : Form I K) :
    read (dilate hq y) P =
      ∑ s ∈ P.support, PowerSeries.expand q hq.ne' (∏ i, y i ^ s i) *
        (↑(P.coeff s * Polynomial.X ^ weight s : K[X]) : K⟦X⟧) := by
  rw [read_eq]
  refine sum_congr rfl fun s _ => ?_
  simp only [dilate, mul_pow,prod_mul_distrib,prod_pow_eq_pow_sum,weight,
    map_prod,map_pow,Polynomial.coe_mul,Polynomial.coe_pow,Polynomial.coe_X]
  ring

theorem read_pieces (hq : 0 < q) (hr : r < q) (b : Bool) (y : I → K⟦X⟧) (P : Form I K)
    (k : ℕ) :
    PowerSeries.coeff k (read y (pieces q r b P)) =
      ∑ s ∈ P.support, PowerSeries.coeff (q*k+r)
        (PowerSeries.expand q hq.ne' (∏ i, y i ^ s i) *
          (↑(let a : K[X] := P.coeff s * Polynomial.X ^ weight s
             if b then a.divX else a) : K⟦X⟧)) := by
  rw [pieces,map_sum,map_sum]
  refine sum_congr rfl fun s _ => ?_
  rw [read,eval₂Hom_monomial,Finsupp.prod_pow,mul_comm]
  exact take_mul hq hr _ _ _

end TruthMines.GeometricFractions
