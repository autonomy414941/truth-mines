import TruthMines.CubicSurfaces.Slice

/-! # Plane monomials lifted to homogeneous forms -/

open Finset MvPolynomial
open scoped Classical
noncomputable section
namespace CubicSurfaces

abbrev Power := Fin 2 →₀ ℕ

def coneTerm (n : ℕ) (m : Power) : Form := X 0 ^ m 0 * X 1 ^ m 1 * X 3 ^ (n-(m 0 + m 1))

def cone (n : ℕ) (s : Finset Power) (v : Power → ℤ) := ∑ m ∈ s, C (v m) * coneTerm n m

variable {n : ℕ} {m : Power} {s : Finset Power} {v : Power → ℤ}

lemma coneTerm_homogeneous (hm : m 0 + m 1 ≤ n) : (coneTerm n m).IsHomogeneous n := by
  have h := (((isHomogeneous_X ℤ (0 : Fin 4)).pow (m 0)).mul
    ((isHomogeneous_X ℤ 1).pow (m 1))).mul
      ((isHomogeneous_X ℤ 3).pow (n-(m 0+m 1)))
  simpa only [coneTerm,one_mul, Nat.add_sub_of_le hm] using h

lemma cone_homogeneous (hs : ∀ m ∈ s, m 0 + m 1 ≤ n) : (cone n s v).IsHomogeneous n :=
  IsHomogeneous.sum _ _ _ (fun m hm => (coneTerm_homogeneous (hs m hm)).C_mul _)

lemma cone_independent (n) (s : Finset Power) (v : Power → ℤ) : pderiv 2 (cone n s v) = 0 := by
  simp [cone, coneTerm,pderiv_X]

lemma cone_slice (n) (s : Finset Power) (v : Power → ℤ) {R : Type} [Field R] (z : R) :
    slice z (cone n s v) = ∑ m ∈ s, monomial m (v m : R) := by
  simp [cone, coneTerm,monomial_two]

lemma cone_degree (hs : ∀ m ∈ s, m 0 + m 1 ≤ n)
    (v : Power → ℤ) {R : Type} [Field R] (z : R) :
    (slice z (cone n s v)).totalDegree ≤ n := by
  rw [cone_slice]
  refine totalDegree_finsetSum_le fun m hm => ?_
  by_cases h : (v m : R) = 0
  · simp [h]
  rw [totalDegree_monomial _ h, degree_two]
  exact hs m hm

lemma cone_nonzero (n) (s : Finset Power) (v : Power → ℤ)
    (hv : ∃ m ∈ s, v m ≠ 0) : slice (0 : ℚ) (cone n s v) ≠ 0 := by
  obtain ⟨m,hm,he⟩ := hv
  intro h
  have h' := congrArg (fun p : Curve => p.coeff m) h
  simp [cone_slice, coeff_monomial,hm,he] at h'

lemma coneTerm_value (x : Point) (hw : x 3 ≠ 0) (hm : m 0 + m 1 ≤ n) :
    (eval x (coneTerm n m) : ℚ) = (x 3 : ℚ)^n * ((proj x 0)^m 0 * (proj x 1)^m 1) := by
  have hx : (x 3 : ℚ) ≠ 0 := by exact_mod_cast hw
  rw [eval_scale (coneTerm_homogeneous hm) x ℚ hx, ← slice_value x _ hx,planeImage_rat]
  simp [coneTerm]

lemma coneTerm_bound {X K : ℕ} {x : Point} (hx : Small (X^K) x)
    (hm : m 0 + m 1 ≤ n) : (eval x (coneTerm n m)).natAbs ≤ X^(K*n) := by
  simp only [coneTerm,map_mul,map_pow,eval_X,Int.natAbs_mul,Int.natAbs_pow]
  calc
    _ ≤ (X^K)^m 0 * (X^K)^m 1 * (X^K)^(n-(m 0+m 1)) := by gcongr <;> apply hx
    _ = _ := by rw [← pow_add, ← pow_add,Nat.add_sub_of_le hm,pow_mul]

end CubicSurfaces
