module

public import TruthMines.Results.JacobianF11.Differential
public import TruthMines.Results.JacobianF11.CommonPower


/-!
# Transport between a corner and an arbitrary incident edge

If the auxiliary polynomial overshoots its expected bound, its top face commutes
with the first generator. The endpoint must then lie on the same ray as the fixed
corner. Testing just that endpoint against the original weight rules this out.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.JacobianF11

open JacobianConjecture TruthMines.Core.Algebra.PlanarJacobian TruthMines.Core.Algebra.PlanarJacobian.LaurentPolyY

noncomputable section

variable {K : Type*} [Field K]

variable {r s d e j : ℤ} {m n : ℕ} {P Q U : LaurentPolyY K}

theorem Bound.commutes (hp : Bound r s d P) (hq : Bound r s e Q)
    (hb : Bound r s j (laurentBracket P Q)) (hlt : j < d + e - (r + s)) :
    Linked d e (face r s d P) (face r s e Q) := by
  have hw := hp.face_bracket hq
  rw [hb.face_zero hlt, mul_zero, eq_comm, sub_eq_zero] at hw
  exact hw

theorem face_vWeight_ne (hr : r ≠ 0) (s : ℤ) (hu : U ≠ 0) :
    face r s (vWeight r s U) U ≠ 0 := by
  have h : Bound r s (vWeight r s U) U := fun _ h => weight_le_vWeight h
  intro he
  have := vWeight_le_of_bound hu (h.drop hr he)
  omega

variable [CharZero K]

theorem Linked.degree_int {f g : Polynomial K} (h : Linked d e f g)
    (hd : 0 < d) (he : 0 < e) (hf : f ≠ 0) (hg : g ≠ 0) :
    d * g.natDegree = e * f.natDegree := by
  have h' : Linked (d.toNat : ℤ) (e.toNat : ℤ) f g := by
    rwa [Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg he.le]
  have hw := congrArg (fun z : ℕ => (z : ℤ)) (h'.degrees hf hg).1
  simpa only [Nat.cast_mul, Int.toNat_of_nonneg hd.le, Int.toNat_of_nonneg he.le] using hw

theorem Principal.transport (h : Principal m n P Q U) (idx : Indices m n)
    {r₀ s₀ I : ℤ} {J : ℕ} (hbase : r₀ * I + s₀ * J = 7)
    (hstart : Bound r₀ s₀ (7 * (gap m n : ℤ) + 5) U)
    (hr : r ≠ 0) (hd : 0 < d) (hcorner : r * I + s * J = d)
    (hp : Bound r s (m * d) P) (hq : Bound r s (n * d) Q)
    (hb : Bound r s j (laurentBracket P Q))
    (hne : face r s (m * d) P ≠ 0) (hdeg : (face r s (m * d) P).natDegree = m * J)
    {W : ℤ} (hcut : (gap m n : ℤ) * d + (j + r + s) ≤ W)
    (hray : (7 * (gap m n : ℤ) + 5) * d ≤ 7 * W) :
    Bound r s W U := by
  by_cases hu : U = 0
  · rw [hu]; exact bound_zero _ _ _
  let w := vWeight r s U
  have hw : Bound r s w U := fun _ ht => weight_le_vWeight ht
  apply hw.weaken
  by_contra! hover
  have hwpos : 0 < w := by
    have := mul_pos (show 0 < 7 * (gap m n : ℤ) + 5 by omega) hd
    omega
  have hl := hp.commutes hw (h r s d j hd hp hq hb).1 (by linarith)
  have hgn : face r s w U ≠ 0 := face_vWeight_ne hr s hu
  have hm : 0 < (m : ℤ) := by have := idx.lower; omega
  have heq := hl.degree_int (mul_pos hm hd) hwpos hne hgn
  rw [hdeg, Nat.cast_mul] at heq
  let k := (face r s w U).natDegree
  have hy : d * k = w * J := by
    apply mul_left_cancel₀ hm.ne'
    unfold k
    linear_combination heq
  obtain ⟨i, hi, hiw⟩ := point_of_face_coeff
    (show (face r s w U).coeff k ≠ 0 by
      unfold k
      rw [Polynomial.coeff_natDegree]
      exact Polynomial.leadingCoeff_ne_zero.mpr hgn)
  have hx : d * i = w * I := by
    apply mul_left_cancel₀ hr
    linear_combination d * hiw - w * hcorner - s * hy
  have h₀ : r₀ * i + s₀ * k ≤ 7 * (gap m n : ℤ) + 5 := hstart _ hi
  have ht : 7 * w ≤ (7 * (gap m n : ℤ) + 5) * d := by
    calc
      _ = (r₀ * i + s₀ * k) * d := by
        linear_combination -w * hbase - r₀ * hx - s₀ * hy
      _ ≤ _ := mul_le_mul_of_nonneg_right h₀ hd.le
  omega

theorem Principal.expose (h : Principal m n P Q U) (idx : Indices m n)
    (hr : r ≠ 0) (hd : 0 < d) (he : e = j + r + s)
    (hp : Bound r s (m * d) P) (hq : Bound r s (n * d) Q)
    (hb : Bound r s j (laurentBracket P Q))
    (hu : Bound r s ((gap m n : ℤ) * d + e) U)
    {B : Polynomial K} {a b c : K} (hB : B ≠ 0) (ha : a ≠ 0) (hb' : b ≠ 0) (hc : c ≠ 0)
    (fp : face r s (m * d) P = Polynomial.C a * B ^ m)
    (fq : face r s (n * d) Q = Polynomial.C b * B ^ n)
    (fj : face r s j (laurentBracket P Q) = Polynomial.C c) :
    ∃ t : K, t ≠ 0 ∧ Equation d e (gap m n) B (face r s ((gap m n : ℤ) * d + e) U) t := by
  have hw := hp.face_bracket hu
  rw [show m * d + ((gap m n : ℤ) * d + e) - (r + s) =
      ((gap m n : ℤ) + m) * d + j by linarith,
      (h r s d j hd hp hq hb).2, fp, fq, fj] at hw
  exact equation_of_powers idx ha hb' hc (by exact_mod_cast hr : (r : K) ≠ 0) hB hw

end
end TruthMines.JacobianF11
