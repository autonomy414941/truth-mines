module

public import TruthMines.Results.SpherePackingArc.Average
public import TruthMines.Results.SpherePackingArc.Gap

/-!
# From a finite configuration to repeated cells

The period map can have any rank. Only the separation of distinct
indexed centers will be needed for the bound.
-/

@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpherePackingArc

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] {d : ℕ}

/-- Full family of centers, with indices consisting of cell and motif. -/
def centers (P : Indices d →+ E) (X : ι → E) (a : Indices d × ι) : E := P a.1 + X a.2

def copies (P : Indices d →+ E) (X : ι → E) (k : ℕ) (a : ↥(cube d k) × ι) : E :=
  centers P X (a.1.val,a.2)

/-- Sum of a displacement kernel between one period cell and its translate. -/
def cellSum {R : Type*} [AddCommMonoid R] (P : Indices d →+ E) (X : ι → E)
    (f : E → R) (g : Indices d) : R :=
  ∑ i, ∑ j, f (P g + (X i - X j))

lemma cell_average {R : Type*} [NormedAddCommGroup R] [NormedSpace ℝ R]
    (P : Indices d →+ E) (X : ι → E) (f : E → R) (k : ℕ) :
    boxAverage k (cellSum P X f) =
      ((cube d k).card : ℝ)⁻¹ • ∑ a, ∑ b, f (copies P X k a - copies P X k b) := by
  simp only [boxAverage, cellSum, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => ?_
  simp only [copies, centers, map_sub]
  congr 1
  abel

/-- Complex kernel for summation over cell displacements. -/
def complexGauss (z : ℂ) (x : E) : ℂ := Complex.exp (-(π : ℂ) * z * (‖x‖ : ℂ) ^ 2)

lemma cell_norm (P : Indices d →+ E) (X : ι → E) (z : ℂ) (g : Indices d) :
    ‖cellSum P X (complexGauss z) g‖ ≤ cellSum P X (gauss z.re) g := by
  unfold cellSum complexGauss
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [Complex.norm_exp, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero, ← Complex.ofReal_neg, Complex.re_ofReal_mul]
  exact le_rfl

lemma real_cell_summable (P : Indices d →+ E) (X : ι → E)
    {m : ℕ} {B : ℝ} (hB : ∀ k, control (copies P X k) m ≤ B)
    {t : ℝ} (ht : 0 < t) : Summable (cellSum P X (gauss t)) := by
  have hnn (g : Indices d) : 0 ≤ cellSum P X (gauss t) g :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => (gauss_pos _ _).le
  apply summable_of_averages _ hnn (B := B * (1+t⁻¹ ^ m) * Fintype.card ι)
  intro k
  rw [cell_average, smul_eq_mul, inv_mul_le_iff₀ (cube_pos d k)]
  refine (energy_one_le (copies P X k) m ht).trans ?_
  rw [Fintype.card_prod, Fintype.card_coe, Nat.cast_mul]
  calc
    _ ≤ B * (1 + t⁻¹ ^ m) * ((cube d k).card * (Fintype.card ι : ℝ)) := by gcongr; exact hB k
    _ = _ := by ring

end SpherePackingArc
