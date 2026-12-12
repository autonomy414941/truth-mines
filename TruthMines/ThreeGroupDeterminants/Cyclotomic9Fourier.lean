import TruthMines.VandiverBernoulliGroupDeterminants.AugmentationMatchedTransfer

/-!
# Cyclotomic-9 Fourier Diagonalization and General Base-Group Augmentation-Matched Transfer

This module develops two pieces of pure-kernel infrastructure for integer group determinants of
abelian `3`-groups of exponent dividing `9` (`ℤ_3^n`, `ℤ_9 × ℤ_3^{n-1}`, and
`ℤ_9 × ℤ_9 × ℤ_3^m`), directly supporting our improvements over Michael J. Mossinghoff and
Christopher Pinner (*The integer group determinants for `ℤ_p^n`*, `arXiv:2609.21224v1`,
September 2026):

1. **Concrete integer 9th-cyclotomic ring `Cyc9` (`ℤ[ζ_9] ≅ ℤ[X]/(X^6 + X^3 + 1)`) and abelian
   Fourier determinant diagonalization** (`groupDet_eq_prod_fourier_cyc9`):
   Without fractions or field-extension overhead, any finite additive commutative group `G`
   equipped with an orthogonal `ZMod 9`-valued character pairing `pair : G → G → ZMod 9`
   satisfies
   `groupDet v = (∏ χ : G, ∑ g : G, (v g : Cyc9) * zeta9Pow (pair g χ)).c0`.
2. **General base-group inductive propagation** (`full_tail_prod_elemAbelian_of_witness`):
   Propagating any augmentation-matched witness `v₀ : G₀ → ℤ` (`∑ g : G₀, v₀ g = |G₀|`,
   `groupDet v₀ = p^{e₀}`) across `m ≥ 1` factors of `ZMod p` via `transferVec` yields
   `p^{p^m * e₀ + 2 * ((p^m - 1) / (p - 1))} ℤ ⊆ S(G₀ × C_p^m)`.
-/

set_option autoImplicit false

namespace TruthMines.ThreeGroupDeterminants

open scoped BigOperators
open Finset Matrix TruthMines.VandiverBernoulliGroupDeterminants

/-! ## Concrete 6-tuple integer ring `Cyc9` representing `ℤ[ζ_9] ≅ ℤ[X]/(X^6 + X^3 + 1)` -/

/-- Concrete 6-field representation of `ℤ[ζ_9] ≅ ℤ[X]/(X^6 + X^3 + 1)` with eager integer
fields for fast pure-kernel evaluation. -/
structure Cyc9 where
  c0 : ℤ
  c1 : ℤ
  c2 : ℤ
  c3 : ℤ
  c4 : ℤ
  c5 : ℤ
  deriving DecidableEq, Repr

namespace Cyc9

theorem ext {a b : Cyc9}
    (h0 : a.c0 = b.c0) (h1 : a.c1 = b.c1) (h2 : a.c2 = b.c2)
    (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4) (h5 : a.c5 = b.c5) : a = b := by
  cases a; cases b; simp_all

def zero : Cyc9 := ⟨0, 0, 0, 0, 0, 0⟩
def one : Cyc9 := ⟨1, 0, 0, 0, 0, 0⟩

def add (a b : Cyc9) : Cyc9 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩

def neg (a : Cyc9) : Cyc9 :=
  ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4, -a.c5⟩

def sub (a b : Cyc9) : Cyc9 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5⟩

/-- Multiplication in `ℤ[X]/(X^6 + X^3 + 1)` using `X^6 = -1 - X^3`, `X^7 = -X - X^4`,
`X^8 = -X^2 - X^5`, `X^9 = 1`, and `X^10 = X`. -/
def mul (a b : Cyc9) : Cyc9 :=
  let r0 := a.c0 * b.c0
  let r1 := a.c0 * b.c1 + a.c1 * b.c0
  let r2 := a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0
  let r3 := a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0
  let r4 := a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0
  let r5 := a.c0 * b.c5 + a.c1 * b.c4 + a.c2 * b.c3 + a.c3 * b.c2 + a.c4 * b.c1 + a.c5 * b.c0
  let r6 := a.c1 * b.c5 + a.c2 * b.c4 + a.c3 * b.c3 + a.c4 * b.c2 + a.c5 * b.c1
  let r7 := a.c2 * b.c5 + a.c3 * b.c4 + a.c4 * b.c3 + a.c5 * b.c2
  let r8 := a.c3 * b.c5 + a.c4 * b.c4 + a.c5 * b.c3
  let r9 := a.c4 * b.c5 + a.c5 * b.c4
  let r10 := a.c5 * b.c5
  ⟨r0 - r6 + r9, r1 - r7 + r10, r2 - r8, r3 - r6, r4 - r7, r5 - r8⟩

instance : Zero Cyc9 := ⟨zero⟩
instance : One Cyc9 := ⟨one⟩
instance : Add Cyc9 := ⟨add⟩
instance : Neg Cyc9 := ⟨neg⟩
instance : Sub Cyc9 := ⟨sub⟩
instance : Mul Cyc9 := ⟨mul⟩

@[simp] theorem zero_c0 : (0 : Cyc9).c0 = 0 := rfl
@[simp] theorem zero_c1 : (0 : Cyc9).c1 = 0 := rfl
@[simp] theorem zero_c2 : (0 : Cyc9).c2 = 0 := rfl
@[simp] theorem zero_c3 : (0 : Cyc9).c3 = 0 := rfl
@[simp] theorem zero_c4 : (0 : Cyc9).c4 = 0 := rfl
@[simp] theorem zero_c5 : (0 : Cyc9).c5 = 0 := rfl

@[simp] theorem one_c0 : (1 : Cyc9).c0 = 1 := rfl
@[simp] theorem one_c1 : (1 : Cyc9).c1 = 0 := rfl
@[simp] theorem one_c2 : (1 : Cyc9).c2 = 0 := rfl
@[simp] theorem one_c3 : (1 : Cyc9).c3 = 0 := rfl
@[simp] theorem one_c4 : (1 : Cyc9).c4 = 0 := rfl
@[simp] theorem one_c5 : (1 : Cyc9).c5 = 0 := rfl

@[simp] theorem add_c0 (a b : Cyc9) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] theorem add_c1 (a b : Cyc9) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] theorem add_c2 (a b : Cyc9) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] theorem add_c3 (a b : Cyc9) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] theorem add_c4 (a b : Cyc9) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] theorem add_c5 (a b : Cyc9) : (a + b).c5 = a.c5 + b.c5 := rfl

@[simp] theorem neg_c0 (a : Cyc9) : (-a).c0 = -a.c0 := rfl
@[simp] theorem neg_c1 (a : Cyc9) : (-a).c1 = -a.c1 := rfl
@[simp] theorem neg_c2 (a : Cyc9) : (-a).c2 = -a.c2 := rfl
@[simp] theorem neg_c3 (a : Cyc9) : (-a).c3 = -a.c3 := rfl
@[simp] theorem neg_c4 (a : Cyc9) : (-a).c4 = -a.c4 := rfl
@[simp] theorem neg_c5 (a : Cyc9) : (-a).c5 = -a.c5 := rfl

@[simp] theorem sub_c0 (a b : Cyc9) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] theorem sub_c1 (a b : Cyc9) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] theorem sub_c2 (a b : Cyc9) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] theorem sub_c3 (a b : Cyc9) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] theorem sub_c4 (a b : Cyc9) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] theorem sub_c5 (a b : Cyc9) : (a - b).c5 = a.c5 - b.c5 := rfl

@[simp] theorem mul_c0 (a b : Cyc9) : (a * b).c0 = (mul a b).c0 := rfl
@[simp] theorem mul_c1 (a b : Cyc9) : (a * b).c1 = (mul a b).c1 := rfl
@[simp] theorem mul_c2 (a b : Cyc9) : (a * b).c2 = (mul a b).c2 := rfl
@[simp] theorem mul_c3 (a b : Cyc9) : (a * b).c3 = (mul a b).c3 := rfl
@[simp] theorem mul_c4 (a b : Cyc9) : (a * b).c4 = (mul a b).c4 := rfl
@[simp] theorem mul_c5 (a b : Cyc9) : (a * b).c5 = (mul a b).c5 := rfl

instance : CommRing Cyc9 where
  add_assoc a b c := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  zero_add a := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  add_zero a := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  nsmul := nsmulRec
  sub_eq_add_neg a b := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  zsmul := zsmulRec
  neg_add_cancel a := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp
  add_comm a b := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp <;> ring
  left_distrib a b c := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [mul] <;> ring
  right_distrib a b c := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [mul] <;> ring
  zero_mul a := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [mul]
  mul_zero a := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [mul]
  mul_assoc a b c := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [mul] <;> ring
  one_mul a := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [mul]
  mul_one a := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [mul]
  mul_comm a b := by refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [mul] <;> ring

theorem natCast_eq (n : ℕ) : (n : Cyc9) = ⟨(n : ℤ), 0, 0, 0, 0, 0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.cast_succ, ih]
    refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

theorem intCast_eq (z : ℤ) : (z : Cyc9) = ⟨z, 0, 0, 0, 0, 0⟩ := by
  cases z with
  | ofNat n =>
    change ((n : ℕ) : Cyc9) = _
    exact natCast_eq n
  | negSucc n =>
    rw [Int.negSucc_eq]
    push_cast
    rw [natCast_eq]
    refine ext ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

@[simp] theorem intCast_c0 (z : ℤ) : (z : Cyc9).c0 = z := by
  rw [intCast_eq]

theorem intCast_mul_c0 (z : ℤ) (a : Cyc9) : ((z : Cyc9) * a).c0 = z * a.c0 := by
  rw [intCast_eq]
  simp [mul]

theorem natCast_pow_c0_mul (n m : ℕ) (a : Cyc9) :
    (((n : Cyc9) ^ m) * a).c0 = ((n : ℤ) ^ m) * a.c0 := by
  have hcast : ((n : Cyc9) ^ m) = (((n : ℤ) ^ m : ℤ) : Cyc9) := by
    push_cast
    rfl
  rw [hcast, intCast_mul_c0]

end Cyc9

/-! ## Powers of `ζ_9`, character pairings, and Fourier determinant diagonalization -/

/-- The primitive 9th root of unity power `k ↦ ζ_9^k` on `ZMod 9` inside `Cyc9`. -/
def zeta9Pow (k : ZMod 9) : Cyc9 :=
  match k.val with
  | 0 => ⟨1, 0, 0, 0, 0, 0⟩
  | 1 => ⟨0, 1, 0, 0, 0, 0⟩
  | 2 => ⟨0, 0, 1, 0, 0, 0⟩
  | 3 => ⟨0, 0, 0, 1, 0, 0⟩
  | 4 => ⟨0, 0, 0, 0, 1, 0⟩
  | 5 => ⟨0, 0, 0, 0, 0, 1⟩
  | 6 => ⟨-1, 0, 0, -1, 0, 0⟩
  | 7 => ⟨0, -1, 0, 0, -1, 0⟩
  | _ => ⟨0, 0, -1, 0, 0, -1⟩

theorem zeta9Pow_zero : zeta9Pow 0 = 1 := rfl

theorem zeta9Pow_add : ∀ a b : ZMod 9, zeta9Pow (a + b) = zeta9Pow a * zeta9Pow b := by
  decide

theorem sum_zeta9Pow_mul :
    ∀ b : ZMod 9,
      (∑ a : ZMod 9, zeta9Pow (a * b)) = if b = 0 then ⟨9, 0, 0, 0, 0, 0⟩ else 0 := by
  decide

theorem sum_zeta9Pow_mul_eq_natCast (b : ZMod 9) :
    (∑ a : ZMod 9, zeta9Pow (a * b)) = if b = 0 then (9 : Cyc9) else 0 := by
  rw [sum_zeta9Pow_mul b]
  have h9 : (⟨9, 0, 0, 0, 0, 0⟩ : Cyc9) = (9 : Cyc9) := by
    simpa using (Cyc9.natCast_eq 9).symm
  rw [h9]

/-- Canonical subgroup embedding `ZMod 3 → ZMod 9` (`a ↦ 3a mod 9`). -/
def zmod3ToZMod9 (a : ZMod 3) : ZMod 9 :=
  ((3 * a.val : ℕ) : ZMod 9)

theorem zmod3ToZMod9_add :
    ∀ a b : ZMod 3, zmod3ToZMod9 (a + b) = zmod3ToZMod9 a + zmod3ToZMod9 b := by
  decide

theorem zmod3ToZMod9_sub :
    ∀ a b : ZMod 3, zmod3ToZMod9 (a - b) = zmod3ToZMod9 a - zmod3ToZMod9 b := by
  decide

theorem zmod3ToZMod9_neg :
    ∀ a : ZMod 3, zmod3ToZMod9 (-a) = -zmod3ToZMod9 a := by
  decide

theorem sum_zeta9Pow_zmod3_raw :
    ∀ b : ZMod 3,
      (∑ a : ZMod 3, zeta9Pow (zmod3ToZMod9 (a * b))) =
        if b = 0 then ⟨3, 0, 0, 0, 0, 0⟩ else 0 := by
  decide

theorem sum_zeta9Pow_zmod3 (b : ZMod 3) :
    (∑ a : ZMod 3, zeta9Pow (zmod3ToZMod9 (a * b))) = if b = 0 then (3 : Cyc9) else 0 := by
  rw [sum_zeta9Pow_zmod3_raw b]
  have h3 : (⟨3, 0, 0, 0, 0, 0⟩ : Cyc9) = (3 : Cyc9) := by
    simpa using (Cyc9.natCast_eq 3).symm
  rw [h3]

/-- The `Cyc9`-valued Fourier transform explicitly casting `v g` to `⟨v g, 0, 0, 0, 0, 0⟩`
for fast pure-kernel evaluation without `Int.cast` recursion overhead. -/
def cyc9Fourier {G : Type*} [Fintype G] (pair : G → G → ZMod 9) (v : G → ℤ) (χ : G) : Cyc9 :=
  ∑ g : G, (⟨v g, 0, 0, 0, 0, 0⟩ : Cyc9) * zeta9Pow (pair g χ)

/-- **Pure-Kernel Abelian Fourier Determinant Diagonalization over `Cyc9`**:
For any finite `AddCommGroup G` equipped with a bilinear orthogonal `ZMod 9`-valued character
pairing, `groupDet v` equals the `c0` coordinate of the product of its `Cyc9` Fourier eigenvalues. -/
theorem groupDet_eq_prod_fourier_cyc9 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (pair : G → G → ZMod 9)
    (hsub_left : ∀ g₁ g₂ χ : G, pair (g₁ - g₂) χ = pair g₁ χ - pair g₂ χ)
    (hsub_right : ∀ g χ₁ χ₂ : G, pair g (χ₁ - χ₂) = pair g χ₁ - pair g χ₂)
    (hneg_right : ∀ g χ : G, pair g (-χ) = -pair g χ)
    (horth : ∀ χ : G,
      (∑ g : G, zeta9Pow (pair g χ)) = if χ = 0 then (Fintype.card G : Cyc9) else 0)
    (v : G → ℤ) :
    groupDet v = (∏ χ : G, cyc9Fourier pair v χ).c0 := by
  let N : ℕ := Fintype.card G
  let M : Matrix G G Cyc9 := (groupMatrix v).map (Int.castRingHom Cyc9)
  let F : Matrix G G Cyc9 := Matrix.of fun h χ => zeta9Pow (pair h χ)
  let Fstar : Matrix G G Cyc9 := Matrix.of fun ψ g => zeta9Pow (-pair g ψ)
  have hFstarF : Fstar * F = (N : Cyc9) • (1 : Matrix G G Cyc9) := by
    ext ψ χ
    simp only [Matrix.mul_apply, Fstar, F, Matrix.of_apply, ← zeta9Pow_add]
    have hstep : ∀ g : G, -pair g ψ + pair g χ = pair g (χ - ψ) := by
      intro g
      rw [hsub_right, sub_eq_add_neg, add_comm]
    simp_rw [hstep]
    rw [horth (χ - ψ)]
    by_cases h : ψ = χ
    · subst h
      simp [N]
    · have hne : χ - ψ ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      simp [h, hne]
  have hMF : M * F = F * Matrix.diagonal (fun χ => cyc9Fourier pair v (-χ)) := by
    ext g χ
    rw [Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, M, F, Matrix.map_apply, groupMatrix, Matrix.of_apply,
      eq_intCast]
    have hsum : (∑ h : G, (v (g - h) : Cyc9) * zeta9Pow (pair h χ)) =
        ∑ u : G, (⟨v u, 0, 0, 0, 0, 0⟩ : Cyc9) * zeta9Pow (pair (g - u) χ) := by
      refine Fintype.sum_equiv (Equiv.subLeft g)
        (fun h => (v (g - h) : Cyc9) * zeta9Pow (pair h χ))
        (fun u => (⟨v u, 0, 0, 0, 0, 0⟩ : Cyc9) * zeta9Pow (pair (g - u) χ)) ?_
      intro h
      change (v (g - h) : Cyc9) * zeta9Pow (pair h χ) =
        (⟨v (g - h), 0, 0, 0, 0, 0⟩ : Cyc9) * zeta9Pow (pair (g - (g - h)) χ)
      rw [Cyc9.intCast_eq, sub_sub_cancel]
    rw [hsum]
    have hfactor : ∀ u : G,
        (⟨v u, 0, 0, 0, 0, 0⟩ : Cyc9) * zeta9Pow (pair (g - u) χ) =
          zeta9Pow (pair g χ) * ((⟨v u, 0, 0, 0, 0, 0⟩ : Cyc9) * zeta9Pow (pair u (-χ))) := by
      intro u
      rw [hsub_left, sub_eq_add_neg, ← hneg_right, zeta9Pow_add]
      ring
    simp_rw [hfactor]
    rw [← Finset.mul_sum]
    rfl
  have hFull : Fstar * M * F = Matrix.diagonal (fun χ => (N : Cyc9) * cyc9Fourier pair v (-χ)) := by
    calc
      Fstar * M * F = Fstar * (M * F) := Matrix.mul_assoc Fstar M F
      _ = Fstar * (F * Matrix.diagonal (fun χ => cyc9Fourier pair v (-χ))) := by rw [hMF]
      _ = (Fstar * F) * Matrix.diagonal (fun χ => cyc9Fourier pair v (-χ)) :=
        (Matrix.mul_assoc Fstar F _).symm
      _ = ((N : Cyc9) • (1 : Matrix G G Cyc9)) *
          Matrix.diagonal (fun χ => cyc9Fourier pair v (-χ)) := by rw [hFstarF]
      _ = Matrix.diagonal (fun χ => (N : Cyc9) * cyc9Fourier pair v (-χ)) := by
        ext ψ χ
        rw [Matrix.mul_diagonal]
        by_cases h : ψ = χ
        · subst h; simp
        · simp [h, Matrix.diagonal]
  have hdet_lhs : (Fstar * M * F).det = (N : Cyc9) ^ N * (groupDet v : Cyc9) := by
    calc
      (Fstar * M * F).det = Fstar.det * M.det * F.det := by
        rw [Matrix.det_mul, Matrix.det_mul]
      _ = (Fstar.det * F.det) * M.det := by ring
      _ = (Fstar * F).det * M.det := by rw [Matrix.det_mul]
      _ = ((N : Cyc9) • (1 : Matrix G G Cyc9)).det * M.det := by rw [hFstarF]
      _ = (N : Cyc9) ^ N * M.det := by
        rw [Matrix.det_smul, Fintype.card_eq_nat_card]
        simp [N]
      _ = (N : Cyc9) ^ N * (groupDet v : Cyc9) := by
        have hMdet : M.det = (groupDet v : Cyc9) := by
          dsimp [M, groupDet]
          simpa using (RingHom.map_det (Int.castRingHom Cyc9) (groupMatrix v)).symm
        rw [hMdet]
  have hdet_rhs : (Fstar * M * F).det = (N : Cyc9) ^ N * ∏ χ : G, cyc9Fourier pair v χ := by
    rw [hFull, Matrix.det_diagonal, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    exact Equiv.prod_comp (Equiv.neg G) (fun χ => cyc9Fourier pair v χ)
  have heq_cyc : (N : Cyc9) ^ N * (groupDet v : Cyc9) =
      (N : Cyc9) ^ N * ∏ χ : G, cyc9Fourier pair v χ := by
    rw [← hdet_lhs, hdet_rhs]
  have heq_c0 := congrArg Cyc9.c0 heq_cyc
  rw [Cyc9.natCast_pow_c0_mul, Cyc9.natCast_pow_c0_mul, Cyc9.intCast_c0] at heq_c0
  have hN_pos : 0 < N := Fintype.card_pos
  have hpow_ne : ((N : ℤ) ^ N) ≠ 0 := pow_ne_zero N (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN_pos))
  exact mul_left_cancel₀ hpow_ne heq_c0

/-! ## Pairings for `ElemAbelianGroup 3 3`, `ZMod 9 × ZMod 3`, and `ZMod 9 × ZMod 9` -/

/-- Orthogonal character pairing on `ElemAbelianGroup 3 3 = (Fin 3 → ZMod 3)`. -/
def pairZ3Cube (g χ : ElemAbelianGroup 3 3) : ZMod 9 :=
  zmod3ToZMod9 (g 0 * χ 0 + g 1 * χ 1 + g 2 * χ 2)

theorem groupDet_z3Cube_eq_prod_fourier (v : ElemAbelianGroup 3 3 → ℤ) :
    groupDet v = (∏ χ : ElemAbelianGroup 3 3, cyc9Fourier pairZ3Cube v χ).c0 := by
  refine groupDet_eq_prod_fourier_cyc9 pairZ3Cube ?_ ?_ ?_ ?_ v
  · intro g₁ g₂ χ
    dsimp [pairZ3Cube]
    have h : (g₁ 0 - g₂ 0) * χ 0 + (g₁ 1 - g₂ 1) * χ 1 + (g₁ 2 - g₂ 2) * χ 2 =
        (g₁ 0 * χ 0 + g₁ 1 * χ 1 + g₁ 2 * χ 2) - (g₂ 0 * χ 0 + g₂ 1 * χ 1 + g₂ 2 * χ 2) := by
      ring
    rw [h, zmod3ToZMod9_sub]
  · intro g χ₁ χ₂
    dsimp [pairZ3Cube]
    have h : g 0 * (χ₁ 0 - χ₂ 0) + g 1 * (χ₁ 1 - χ₂ 1) + g 2 * (χ₁ 2 - χ₂ 2) =
        (g 0 * χ₁ 0 + g 1 * χ₁ 1 + g 2 * χ₁ 2) - (g 0 * χ₂ 0 + g 1 * χ₂ 1 + g 2 * χ₂ 2) := by
      ring
    rw [h, zmod3ToZMod9_sub]
  · intro g χ
    dsimp [pairZ3Cube]
    have h : g 0 * -χ 0 + g 1 * -χ 1 + g 2 * -χ 2 =
        -(g 0 * χ 0 + g 1 * χ 1 + g 2 * χ 2) := by
      ring
    rw [h, zmod3ToZMod9_neg]
  · intro χ
    have hcard : (Fintype.card (ElemAbelianGroup 3 3) : Cyc9) = (3 : Cyc9) * (3 : Cyc9) * (3 : Cyc9) := by
      have hc : Fintype.card (ElemAbelianGroup 3 3) = 27 := by decide
      rw [hc]
      norm_num
    let e3 : (ZMod 3 × ZMod 3) × ZMod 3 ≃ ElemAbelianGroup 3 3 :=
      { toFun := fun ⟨⟨a, b⟩, c⟩ i => match i with | 0 => a | 1 => b | 2 => c
        invFun := fun g => ((g 0, g 1), g 2)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun g => by ext i; fin_cases i <;> rfl }
    have hsum : (∑ g : ElemAbelianGroup 3 3, zeta9Pow (pairZ3Cube g χ)) =
        ∑ x : (ZMod 3 × ZMod 3) × ZMod 3, zeta9Pow (pairZ3Cube (e3 x) χ) :=
      (Fintype.sum_equiv e3 _ _ (fun _ => rfl)).symm
    rw [hsum, Fintype.sum_prod_type, Fintype.sum_prod_type]
    have hsplit : ∀ a b c : ZMod 3,
        zeta9Pow (pairZ3Cube (e3 ((a, b), c)) χ) =
          (zeta9Pow (zmod3ToZMod9 (a * χ 0)) * zeta9Pow (zmod3ToZMod9 (b * χ 1))) *
            zeta9Pow (zmod3ToZMod9 (c * χ 2)) := by
      intro a b c
      dsimp [pairZ3Cube, e3]
      rw [zmod3ToZMod9_add, zmod3ToZMod9_add, zeta9Pow_add, zeta9Pow_add]
    simp_rw [hsplit, ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_zeta9Pow_zmod3 (χ 0), sum_zeta9Pow_zmod3 (χ 1), sum_zeta9Pow_zmod3 (χ 2), hcard]
    have hzero : (χ = 0) ↔ (χ 0 = 0 ∧ χ 1 = 0 ∧ χ 2 = 0) := by
      constructor
      · intro h; subst h; exact ⟨rfl, rfl, rfl⟩
      · rintro ⟨h0, h1, h2⟩; ext i; fin_cases i <;> assumption
    by_cases h0 : χ 0 = 0 <;> by_cases h1 : χ 1 = 0 <;> by_cases h2 : χ 2 = 0 <;>
      simp [hzero, h0, h1, h2]

/-- Orthogonal character pairing on `ZMod 9 × ZMod 3`. -/
def pairZ9Z3 (g χ : ZMod 9 × ZMod 3) : ZMod 9 :=
  g.1 * χ.1 + zmod3ToZMod9 (g.2 * χ.2)

theorem groupDet_z9Z3_eq_prod_fourier (v : ZMod 9 × ZMod 3 → ℤ) :
    groupDet v = (∏ χ : ZMod 9 × ZMod 3, cyc9Fourier pairZ9Z3 v χ).c0 := by
  refine groupDet_eq_prod_fourier_cyc9 pairZ9Z3 ?_ ?_ ?_ ?_ v
  · intro g₁ g₂ χ
    dsimp [pairZ9Z3]
    have h2 : (g₁.2 - g₂.2) * χ.2 = g₁.2 * χ.2 - g₂.2 * χ.2 := sub_mul _ _ _
    rw [h2, zmod3ToZMod9_sub]
    ring
  · intro g χ₁ χ₂
    dsimp [pairZ9Z3]
    have h2 : g.2 * (χ₁.2 - χ₂.2) = g.2 * χ₁.2 - g.2 * χ₂.2 := mul_sub _ _ _
    rw [h2, zmod3ToZMod9_sub]
    ring
  · intro g χ
    dsimp [pairZ9Z3]
    have h2 : g.2 * -χ.2 = -(g.2 * χ.2) := mul_neg _ _
    rw [h2, zmod3ToZMod9_neg]
    ring
  · rintro ⟨c1, c2⟩
    have hcard : (Fintype.card (ZMod 9 × ZMod 3) : Cyc9) = (9 : Cyc9) * (3 : Cyc9) := by
      have hc : Fintype.card (ZMod 9 × ZMod 3) = 27 := by decide
      rw [hc]
      norm_num
    rw [Fintype.sum_prod_type]
    simp_rw [pairZ9Z3, zeta9Pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_zeta9Pow_mul_eq_natCast c1, sum_zeta9Pow_zmod3 c2, hcard]
    have hzero : ((c1, c2) = (0 : ZMod 9 × ZMod 3)) ↔ (c1 = 0 ∧ c2 = 0) := Prod.ext_iff
    by_cases h1 : c1 = 0 <;> by_cases h2 : c2 = 0 <;> simp [hzero, h1, h2]

/-- Orthogonal character pairing on `ZMod 9 × ZMod 9`. -/
def pairZ9Sq (g χ : ZMod 9 × ZMod 9) : ZMod 9 :=
  g.1 * χ.1 + g.2 * χ.2

theorem groupDet_z9Sq_eq_prod_fourier (v : ZMod 9 × ZMod 9 → ℤ) :
    groupDet v = (∏ χ : ZMod 9 × ZMod 9, cyc9Fourier pairZ9Sq v χ).c0 := by
  refine groupDet_eq_prod_fourier_cyc9 pairZ9Sq ?_ ?_ ?_ ?_ v
  · intro g₁ g₂ χ; dsimp [pairZ9Sq]; ring
  · intro g χ₁ χ₂; dsimp [pairZ9Sq]; ring
  · intro g χ; dsimp [pairZ9Sq]; ring
  · rintro ⟨c1, c2⟩
    have hcard : (Fintype.card (ZMod 9 × ZMod 9) : Cyc9) = (9 : Cyc9) * (9 : Cyc9) := by
      have hc : Fintype.card (ZMod 9 × ZMod 9) = 81 := by decide
      rw [hc]
      norm_num
    rw [Fintype.sum_prod_type]
    simp_rw [pairZ9Sq, zeta9Pow_add, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [sum_zeta9Pow_mul_eq_natCast c1, sum_zeta9Pow_mul_eq_natCast c2, hcard]
    have hzero : ((c1, c2) = (0 : ZMod 9 × ZMod 9)) ↔ (c1 = 0 ∧ c2 = 0) := Prod.ext_iff
    by_cases h1 : c1 = 0 <;> by_cases h2 : c2 = 0 <;> simp [hzero, h1, h2]

/-! ## General Base-Group Inductive Augmentation-Matched Transfer -/

/-- Canonical additive equivalence `G₀ × C_p^{m + 1} ≃+ (G₀ × C_p^m) × ZMod p`. -/
def prodElemAbelianSuccAddEquiv (G₀ : Type*) [AddGroup G₀] (p m : ℕ) :
    G₀ × ElemAbelianGroup p (m + 1) ≃+ (G₀ × ElemAbelianGroup p m) × ZMod p :=
  ((AddEquiv.refl G₀).prodCongr (elemAbelianSuccAddEquiv p m)).trans
    { toFun := fun x => ((x.1, x.2.1), x.2.2)
      invFun := fun y => (y.1.1, (y.1.2, y.2))
      left_inv := fun ⟨_, _, _⟩ => rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      map_add' := fun _ _ => rfl }

/-- Inductive propagation of an augmentation-matched witness `v₀ : G₀ → ℤ` (`∑ v₀ = |G₀|`,
`groupDet v₀ = p^{e₀}`) across arbitrary elementary abelian extensions `G₀ × C_p^m`. -/
theorem exists_augmentation_matched_witness_prod_elemAbelian {G₀ : Type*}
    [AddGroup G₀] [Fintype G₀] [DecidableEq G₀] {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₀ : ℕ}
    (v₀ : G₀ → ℤ)
    (hsum₀ : ∑ g : G₀, v₀ g = (Fintype.card G₀ : ℤ))
    (hdet₀ : groupDet v₀ = (p : ℤ) ^ e₀) :
    ∀ m : ℕ, ∃ v : G₀ × ElemAbelianGroup p m → ℤ,
      (∑ x : G₀ × ElemAbelianGroup p m, v x =
        (Fintype.card (G₀ × ElemAbelianGroup p m) : ℤ)) ∧
      groupDet v = (p : ℤ) ^ higherRankTransferExponent p e₀ m := by
  intro m
  induction m with
  | zero =>
    let e0 : G₀ × ElemAbelianGroup p 0 ≃+ G₀ :=
      { toFun := Prod.fst
        invFun := fun g => (g, 0)
        left_inv := fun ⟨g, f⟩ => by
          refine Prod.ext rfl ?_
          funext i
          exact Fin.elim0 i
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl }
    refine ⟨v₀ ∘ e0, ?_, ?_⟩
    · have heq : ∑ x : G₀ × ElemAbelianGroup p 0, (v₀ ∘ e0) x = ∑ g : G₀, v₀ g :=
        Fintype.sum_equiv e0.toEquiv (fun x => v₀ (e0 x)) v₀ (fun _ => rfl)
      rw [heq, hsum₀, Fintype.card_congr e0.toEquiv]
    · rw [groupDet_comp_addEquiv e0 v₀, higherRankTransferExponent_zero, hdet₀]
  | succ m ih =>
    rcases ih with ⟨vm, hsum_m, hdet_m⟩
    let e := prodElemAbelianSuccAddEquiv G₀ p m
    let w : (G₀ × ElemAbelianGroup p m) × ZMod p → ℤ := transferVec p vm 1
    refine ⟨w ∘ e, ?_, ?_⟩
    · have hsum_w := sum_transferVec_one p hp_odd vm hsum_m
      have heq : ∑ x : G₀ × ElemAbelianGroup p (m + 1), (w ∘ e) x =
          ∑ y : (G₀ × ElemAbelianGroup p m) × ZMod p, w y :=
        Fintype.sum_equiv e.toEquiv (fun x => w (e x)) w (fun _ => rfl)
      rw [heq, hsum_w, Fintype.card_congr e.toEquiv]
    · rw [groupDet_comp_addEquiv e w, groupDet_transferVec_eq hp hp_odd vm hsum_m 1,
        hdet_m, one_mul, ← pow_mul, mul_comm (higherRankTransferExponent p e₀ m) p,
        ← pow_add, add_comm 2, ← higherRankTransferExponent_succ (by omega) e₀ m]

/-- **Universal Full-Tail Realization for `G₀ × C_p^m` (`m ≥ 1`) from an Augmentation-Matched
Base Witness**:
Whenever `v₀ : G₀ → ℤ` satisfies `∑ v₀ = |G₀|` and `groupDet v₀ = p^{e₀}` for an odd prime `p`,
every `m ≥ 1` and every `k : ℤ` satisfies
`p^{p^m * e₀ + 2 * ((p^m - 1) / (p - 1))} * k ∈ S(G₀ × C_p^m)`. -/
theorem full_tail_prod_elemAbelian_of_witness {G₀ : Type*}
    [AddGroup G₀] [Fintype G₀] [DecidableEq G₀] {p : ℕ} [NeZero p]
    (hp : p.Prime) (hp_odd : 3 ≤ p) {e₀ : ℕ}
    (v₀ : G₀ → ℤ)
    (hsum₀ : ∑ g : G₀, v₀ g = (Fintype.card G₀ : ℤ))
    (hdet₀ : groupDet v₀ = (p : ℤ) ^ e₀)
    {m : ℕ} (hm : 1 ≤ m) (k : ℤ) :
    ((p : ℤ) ^ higherRankTransferExponent p e₀ m * k) ∈
      groupDetSet (G₀ × ElemAbelianGroup p m) := by
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  obtain ⟨vm, hsum_m, hdet_m⟩ :=
    exists_augmentation_matched_witness_prod_elemAbelian hp hp_odd v₀ hsum₀ hdet₀ m'
  let e := prodElemAbelianSuccAddEquiv G₀ p m'
  let w : (G₀ × ElemAbelianGroup p m') × ZMod p → ℤ := transferVec p vm k
  refine ⟨w ∘ e, ?_⟩
  rw [groupDet_comp_addEquiv e w, groupDet_transferVec_eq hp hp_odd vm hsum_m k,
    hdet_m, ← pow_mul, mul_comm (higherRankTransferExponent p e₀ m') p]
  calc
    k * (p : ℤ) ^ 2 * (p : ℤ) ^ (p * higherRankTransferExponent p e₀ m')
      = ((p : ℤ) ^ (p * higherRankTransferExponent p e₀ m') * (p : ℤ) ^ 2) * k := by ring
    _ = (p : ℤ) ^ higherRankTransferExponent p e₀ (m' + 1) * k := by
        rw [← pow_add, ← higherRankTransferExponent_succ (by omega) e₀ m']

end TruthMines.ThreeGroupDeterminants
