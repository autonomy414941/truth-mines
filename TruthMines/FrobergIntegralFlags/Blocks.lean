import TruthMines.FrobergIntegralFlags.Integral
import TruthMines.FrobergIntegralFlags.Determinant

/-!
# Certifying unit determinantal ideals without enumerating minors

The finite computations use unit columns, integral right inverses and
one-vector solves. Here we prove that these imply `IntegralTests`.
In the rectangular case a small determinant bound and one primitive integer
relation give a Bézout identity for the required minors. No factorization
of a determinant or quantification over primes occurs in the certificate.
-/

namespace TruthMines.FrobergIntegralFlags

open Matrix
open scoped Matrix

noncomputable section

variable {m : ℕ} {R C : Type}

/-- Finite data checked for an oriented rectangular block. The equality
with right hand side 1 expresses `gcd(D, x₁, ..., xₘ) = 1`. -/
def Solve (B : Matrix (Fin m) (Fin m) ℤ) (b : Fin m → ℤ) : Prop :=
  ∃ (D : ℤ) (x : Fin m → ℤ), 0 < D ∧ B *ᵥ x = D • b ∧
    (∃ (a : ℤ) (z : Fin m → ℤ), a * D + ∑ i, z i * x i = 1) ∧
    B.det ≠ 0 ∧ ShortColumns B D

/-- Only the determinant and single-column replacement determinants need
to belong to the ideal. A Bézout combination of them gives det(B)/D. -/
private theorem Solve.one_mem {B : Matrix (Fin m) (Fin m) ℤ} {b : Fin m → ℤ}
    (h : Solve B b) (I : Ideal ℤ) (hdet : B.det ∈ I) (hy : ∀ i, B.cramer b i ∈ I) :
    (1 : ℤ) ∈ I := by
  obtain ⟨D, x, hD, he, ⟨a, z, hbez⟩, hne, hshort⟩ := h
  have hbound := hshort.bound hD
  have he' : B.det • x = D • B.cramer b := by
    have := congrArg (B.cramer) he
    rw [map_smul, cramer_eq_adjugate_mulVec, mulVec_mulVec, adjugate_mul, smul_mulVec,
      one_mulVec] at this
    exact this
  let q := a * B.det + ∑ i, z i * B.cramer b i
  have hq : q ∈ I := I.add_mem (I.mul_mem_left _ hdet)
    (I.sum_mem fun i _ => I.mul_mem_left _ (hy i))
  have hprod : D * q = B.det := by
    calc
      D * q = (a * D + ∑ i, z i * x i) * B.det := by
        unfold q
        rw [mul_add, add_mul, Finset.mul_sum, Finset.sum_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun i _ => ?_
          have hi : B.det * x i = D * B.cramer b i := congrFun he' i
          calc
            _ = z i * (D * B.cramer b i) := by ring
            _ = _ := by rw [← hi]; ring
      _ = B.det := by rw [hbez, one_mul]
  have hsmall : |q| < 2 := by
    rw [← hprod, abs_mul, abs_of_pos hD, mul_comm (2 : ℤ)] at hbound
    exact lt_of_mul_lt_mul_left hbound hD.le
  have hq0 : q ≠ 0 := fun hzero => hne (by rw [← hprod, hzero, mul_zero])
  have : q = 1 ∨ -q = 1 := by rw [abs_lt] at hsmall; omega
  rcases this with hpos | hneg
  · exact hpos ▸ hq
  · rw [← hneg]
    exact I.neg_mem hq

/-- Pick a submatrix and add a sum of other columns. -/
def Rectangular (A : Matrix R C ℤ) (m : ℕ) : Prop :=
  ∃ (r : Fin m → R) (c : Fin m → C) (extra : Finset C),
    Solve (A.submatrix r c) (∑ k ∈ extra, fun i => A (r i) k)

private theorem Rectangular.one_mem {A : Matrix R C ℤ} (h : Rectangular A m)
    (I : Ideal ℤ) (hm : ∀ (r : Fin m → R) (c : Fin m → C), (A.submatrix r c).det ∈ I) :
    (1 : ℤ) ∈ I := by
  obtain ⟨r, c, extra, hs⟩ := h
  refine hs.one_mem I (hm r c) fun i => ?_
  rw [← Matrix.sum_cramer, Finset.sum_apply]
  refine I.sum_mem fun k _ => ?_
  have hreplace : (A.submatrix r c).updateCol i (fun j => A (r j) k) =
      A.submatrix r (Function.update c i k) := by
    ext j l
    by_cases hli : l = i <;> simp [hli]
  rw [Matrix.cramer_apply, hreplace]
  exact hm _ _

/-- The empty minor and the square cases use the right inverse branch.
Rectangular blocks can be checked in either orientation. -/
def Block (A : Matrix R C ℤ) (m : ℕ) : Prop :=
  (∃ (r : Fin m → R) (c : Fin m → C) (Y : Matrix (Fin m) (Fin m) ℤ),
    A.submatrix r c * Y = 1) ∨ Rectangular A m ∨ Rectangular Aᵀ m

private theorem Block.one_mem {A : Matrix R C ℤ} (h : Block A m) (I : Ideal ℤ)
    (hm : ∀ (r : Fin m → R) (c : Fin m → C), (A.submatrix r c).det ∈ I) :
    (1 : ℤ) ∈ I := by
  rcases h with ⟨r, c, Y, he⟩ | h | h
  · have hx := congrArg Matrix.det he
    rw [det_mul, det_one, mul_comm] at hx
    rw [← hx]
    exact I.mul_mem_left _ (hm r c)
  · exact h.one_mem I hm
  · refine h.one_mem I fun c r => ?_
    rw [← transpose_submatrix, det_transpose]
    exact hm r c

/-- The selected pure power columns are unit vectors on the first row
set and zero on the second. The block on the second row set is much smaller
than the full Macaulay matrix. -/
def Compressed (M : Matrix R C ℤ) (k : ℕ) : Prop :=
  ∃ (e m a b : ℕ) (u : Fin e → R) (v : Fin e → C) (w : Fin a → R) (x : Fin b → C),
    e + m = k ∧ M.submatrix u v = 1 ∧ M.submatrix w v = 0 ∧
    Block (M.submatrix w x) m

private theorem Compressed.one_mem {M : Matrix R C ℤ} {k : ℕ} (h : Compressed M k)
    (I : Ideal ℤ) (hm : ∀ (r : Fin k → R) (c : Fin k → C), (M.submatrix r c).det ∈ I) :
    (1 : ℤ) ∈ I := by
  obtain ⟨e, m, a, b, u, v, w, x, hk, hone, hzero, hb⟩ := h
  refine hb.one_mem I fun r c => ?_
  let f : Fin e ⊕ Fin m → R := Sum.elim u (w ∘ r)
  let g : Fin e ⊕ Fin m → C := Sum.elim v (x ∘ c)
  let E : Fin k ≃ Fin e ⊕ Fin m := Fintype.equivOfCardEq (by simp [hk])
  have he : M.submatrix f g =
      Matrix.fromBlocks 1 (M.submatrix u (x ∘ c)) 0 ((M.submatrix w x).submatrix r c) := by
    ext (i | i) (j | j)
    · exact congrFun (congrFun hone i) j
    · rfl
    · exact congrFun (congrFun hzero (r i)) j
    · rfl
  have hfull := hm (f ∘ E) (g ∘ E)
  rw [← submatrix_submatrix, det_submatrix_equiv_self, he, det_fromBlocks_zero₂₁,
    det_one, one_mul] at hfull
  exact hfull

/-- Finite certificate interface. Each test can be checked using just
the displayed integer entries, unit columns, and the reduced block. -/
def BlockTests {n d : ℕ} (w : Vars n d → ℤ) (T : List Test) : Prop :=
  ∀ t ∈ T, d ≤ t.j ∧ Compressed (matrix w t) (size n t)

theorem BlockTests.integral {n d : ℕ} {w : Vars n d → ℤ} {T : List Test}
    (h : BlockTests w T) : IntegralTests w T := by
  intro t ht
  obtain ⟨hj, hc⟩ := h t ht
  exact ⟨hj, hc.one_mem _ fun r c => Ideal.subset_span ⟨(r, c), rfl⟩⟩

end
end TruthMines.FrobergIntegralFlags
