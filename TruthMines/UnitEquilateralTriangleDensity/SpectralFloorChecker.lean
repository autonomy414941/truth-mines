import TruthMines.UnitEquilateralTriangleDensity.BesselJZeroBounds
import TruthMines.UnitEquilateralTriangleDensity.AlgebraicProbe
import TruthMines.UnitEquilateralTriangleDensity.BesselCenterTreeData

/-!
# Pure-Kernel Fixed-Point Spectral Floor Verifier (`H(t) = ∑ w_r J₀(r t) ≥ a`)

Implements a branch-free, pure-`Nat` symmetric upper-bound interval verifier and proves its
soundness against `besselJ0`:
- An interval `(uNeg, uPos) : Nat × Nat` at bias `b` and scale `S > 0` encloses `x : ℝ` via
  `-S * x ≤ (uNeg : ℤ) - (b : ℤ)` and `S * x ≤ (uPos : ℤ) - (b : ℤ)`.
  Every interval operation (`ivAdd`, `ivNeg`, `ivMulNat`, `ivDivNat`, `ivWiden`, `ivRadAt`) uses
  only C++ kernel `Nat` primitives and is unconditionally sound for all `Nat` inputs.
- Contractive 2×2 ODE Taylor half-step marching certifies `besselCenterTree` enclosures of
  `(J₀(c), J₀'(c))` at all integer centers `c ∈ {0, …, 1523}`.
- Dyadic interval trees certify `H(t) ≥ -15700286` on `(0, 512]` via
  `secant_lower_bound_of_abs_deriv2_le`, and exact algebraic `ℤ[√33]` degree-4 witnesses certify
  `H(t) ≥ -15700286` on `[512, ∞)` via `abs_besselJ0_le_inv_sqrt`.
-/

set_option autoImplicit false

namespace TruthMines.UnitEquilateralTriangleDensity

noncomputable section

/-- Enclosure predicate for symmetric biased-`Nat` intervals `(uNeg, uPos)` at bias `b` and scale `S`:
`-S * x ≤ uNeg - b` and `S * x ≤ uPos - b`. -/
def IvEncloses (b : Nat) (S : ℝ) (iv : Nat × Nat) (x : ℝ) : Prop :=
  -S * x ≤ ((iv.1 : ℤ) - (b : ℤ) : ℝ) ∧ S * x ≤ ((iv.2 : ℤ) - (b : ℤ) : ℝ)

def ivZero (b : Nat) : Nat × Nat := (b, b)

def ivNeg (iv : Nat × Nat) : Nat × Nat := (iv.2, iv.1)

def ivAdd (b : Nat) (u v : Nat × Nat) : Nat × Nat :=
  (Nat.sub (Nat.add u.1 v.1) b, Nat.sub (Nat.add u.2 v.2) b)

def ivWiden (iv : Nat × Nat) (r : Nat) : Nat × Nat :=
  (Nat.add iv.1 r, Nat.add iv.2 r)

def bMulNatHi (b u c : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mul u c) b) (Nat.mul b c)

def ivMulNat (b : Nat) (iv : Nat × Nat) (c : Nat) : Nat × Nat :=
  (bMulNatHi b iv.1 c, bMulNatHi b iv.2 c)

def bCeilDivHi (b u d : Nat) : Nat :=
  let dm1 := Nat.sub d 1
  Nat.div (Nat.add (Nat.add u (Nat.mul b dm1)) dm1) d

def ivDivNat (b : Nat) (iv : Nat × Nat) (d : Nat) : Nat × Nat :=
  (bCeilDivHi b iv.1 d, bCeilDivHi b iv.2 d)

def ivMulSignedStep (b : Nat) (iv : Nat × Nat) (stepNeg : Bool) (stepMag argDen : Nat) :
    Nat × Nat :=
  let prod := ivMulNat b iv stepMag
  let signed := if stepNeg then ivNeg prod else prod
  ivDivNat b signed argDen

def ivAbsMax (b : Nat) (iv : Nat × Nat) : Nat :=
  let a := Nat.sub iv.1 b
  let c := Nat.sub iv.2 b
  if Nat.ble a c then c else a

def ivRadAt (b2 mid : Nat) (iv : Nat × Nat) : Nat :=
  let r1 := Nat.sub (Nat.add iv.1 mid) b2
  let r2 := Nat.sub iv.2 mid
  if Nat.ble r1 r2 then r2 else r1

def natAbsDiff (a b : Nat) : Nat :=
  Nat.add (Nat.sub a b) (Nat.sub b a)

/-! ### Unconditional Soundness of Symmetric Biased-`Nat` Interval Operations -/

@[simp] private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
@[simp] private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
@[simp] private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
@[simp] private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
@[simp] private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl

private lemma le_if_ble_left (a b : Nat) : a ≤ (if Nat.ble a b then b else a) := by
  cases h : Nat.ble a b
  · exact le_refl a
  · exact Nat.le_of_ble_eq_true h

private lemma le_if_ble_right (a b : Nat) : b ≤ (if Nat.ble a b then b else a) := by
  cases h : Nat.ble a b
  · have hnot : ¬ (a ≤ b) := fun hab => by rw [Nat.ble_eq.mpr hab] at h; cases h
    simp only [Bool.false_eq_true, ↓reduceIte]; omega
  · exact le_refl b

private lemma int_sub_le_nat_sub (a c : Nat) :
    ((a : ℤ) - (c : ℤ)) ≤ ((Nat.sub a c : Nat) : ℤ) := by
  rw [nat_sub_eq]; omega

lemma cast_natAbsDiff (a b : Nat) :
    ((natAbsDiff a b : Nat) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  unfold natAbsDiff
  rcases le_total a b with h | h
  · have h1 : Nat.sub a b = 0 := Nat.sub_eq_zero_of_le h
    have h2 : ((Nat.sub b a : Nat) : ℝ) = (b : ℝ) - (a : ℝ) := by
      rw [nat_sub_eq]; exact Nat.cast_sub h
    have hle : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
    rw [h1, show Nat.add 0 (Nat.sub b a) = Nat.sub b a from Nat.zero_add _, h2,
      abs_of_nonpos (by linarith)]
    ring
  · have h1 : Nat.sub b a = 0 := Nat.sub_eq_zero_of_le h
    have h2 : ((Nat.sub a b : Nat) : ℝ) = (a : ℝ) - (b : ℝ) := by
      rw [nat_sub_eq]; exact Nat.cast_sub h
    have hle : (b : ℝ) ≤ (a : ℝ) := by exact_mod_cast h
    rw [h1, show Nat.add (Nat.sub a b) 0 = Nat.sub a b from Nat.add_zero _, h2,
      abs_of_nonneg (by linarith)]

private lemma le_bCeilDivHi_mul (b u : Nat) {d : Nat} (hd : 1 ≤ d) :
    ((u : ℤ) - (b : ℤ)) ≤ (((bCeilDivHi b u d : Nat) : ℤ) - (b : ℤ)) * (d : ℤ) := by
  unfold bCeilDivHi
  simp only [nat_sub_eq, nat_add_eq, nat_mul_eq, nat_div_eq]
  set dm1 : Nat := d - 1
  have hdm1 : (dm1 : ℤ) = (d : ℤ) - 1 := by dsimp [dm1]; omega
  set N : Nat := u + b * dm1
  set M : Nat := N + dm1
  have hdiv : (M : ℤ) = (d : ℤ) * ((M / d : Nat) : ℤ) + ((M % d : Nat) : ℤ) := by
    have h := Nat.div_add_mod M d
    exact_mod_cast h.symm
  have hmod_lt : ((M % d : Nat) : ℤ) ≤ (dm1 : ℤ) := by
    have hd_pos : 0 < d := by omega
    have hlt := Nat.mod_lt M hd_pos
    omega
  have hN_eq : (N : ℤ) = (u : ℤ) + (b : ℤ) * ((d : ℤ) - 1) := by
    dsimp [N]; rw [hdm1]
  have hM_eq : (M : ℤ) = (N : ℤ) + (dm1 : ℤ) := by
    dsimp [M]
  linarith

lemma ivEncloses_zero (b : Nat) (S : ℝ) : IvEncloses b S (ivZero b) 0 := by
  unfold IvEncloses ivZero; simp

lemma ivEncloses_neg {b : Nat} {S : ℝ} {iv : Nat × Nat} {x : ℝ}
    (h : IvEncloses b S iv x) : IvEncloses b S (ivNeg iv) (-x) := by
  refine ⟨?_, ?_⟩
  · simpa [ivNeg, mul_neg] using h.2
  · simpa [ivNeg, mul_neg] using h.1

lemma ivEncloses_add {b : Nat} {S : ℝ} {u v : Nat × Nat} {x y : ℝ}
    (hx : IvEncloses b S u x) (hy : IvEncloses b S v y) :
    IvEncloses b S (ivAdd b u v) (x + y) := by
  unfold IvEncloses at hx hy ⊢; unfold ivAdd
  have h1 : ((u.1 : ℤ) - (b : ℤ)) + ((v.1 : ℤ) - (b : ℤ)) ≤
      ((Nat.sub (Nat.add u.1 v.1) b : Nat) : ℤ) - (b : ℤ) := by
    simp only [nat_sub_eq, nat_add_eq]; omega
  have h2 : ((u.2 : ℤ) - (b : ℤ)) + ((v.2 : ℤ) - (b : ℤ)) ≤
      ((Nat.sub (Nat.add u.2 v.2) b : Nat) : ℤ) - (b : ℤ) := by
    simp only [nat_sub_eq, nat_add_eq]; omega
  have h1r : (((u.1 : ℤ) - (b : ℤ) : ℝ)) + (((v.1 : ℤ) - (b : ℤ) : ℝ)) ≤
      (((Nat.sub (Nat.add u.1 v.1) b : Nat) : ℤ) - (b : ℤ) : ℝ) := by exact_mod_cast h1
  have h2r : (((u.2 : ℤ) - (b : ℤ) : ℝ)) + (((v.2 : ℤ) - (b : ℤ) : ℝ)) ≤
      (((Nat.sub (Nat.add u.2 v.2) b : Nat) : ℤ) - (b : ℤ) : ℝ) := by exact_mod_cast h2
  exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩

lemma ivEncloses_widen {b : Nat} {S : ℝ} {iv : Nat × Nat} {x δ : ℝ} {r : Nat}
    (hS : 0 ≤ S) (hx : IvEncloses b S iv x) (hδ : S * |δ| ≤ (r : ℝ)) :
    IvEncloses b S (ivWiden iv r) (x + δ) := by
  unfold IvEncloses at hx ⊢; unfold ivWiden
  have habs := abs_le.mp (show |S * δ| ≤ (r : ℝ) by
    simpa [abs_mul, abs_of_nonneg hS] using hδ)
  simp only [nat_add_eq]; push_cast at hx ⊢
  exact ⟨by linarith [hx.1, habs.1], by linarith [hx.2, habs.2]⟩

lemma ivEncloses_mulNat {b : Nat} {S : ℝ} {iv : Nat × Nat} {x : ℝ} (c : Nat)
    (hx : IvEncloses b S iv x) :
    IvEncloses b S (ivMulNat b iv c) ((c : ℝ) * x) := by
  unfold IvEncloses at hx ⊢; unfold ivMulNat
  have hc_nn : (0 : ℝ) ≤ (c : ℝ) := Nat.cast_nonneg c
  have h1 : ((iv.1 : ℤ) - (b : ℤ)) * (c : ℤ) ≤
      ((bMulNatHi b iv.1 c : Nat) : ℤ) - (b : ℤ) := by
    unfold bMulNatHi
    have hsub := int_sub_le_nat_sub (iv.1 * c + b) (b * c)
    simp only [nat_sub_eq, nat_add_eq, nat_mul_eq] at hsub ⊢
    push_cast at hsub ⊢; linarith
  have h2 : ((iv.2 : ℤ) - (b : ℤ)) * (c : ℤ) ≤
      ((bMulNatHi b iv.2 c : Nat) : ℤ) - (b : ℤ) := by
    unfold bMulNatHi
    have hsub := int_sub_le_nat_sub (iv.2 * c + b) (b * c)
    simp only [nat_sub_eq, nat_add_eq, nat_mul_eq] at hsub ⊢
    push_cast at hsub ⊢; linarith
  have h1r : (((iv.1 : ℤ) - (b : ℤ) : ℝ)) * (c : ℝ) ≤
      (((bMulNatHi b iv.1 c : Nat) : ℤ) - (b : ℤ) : ℝ) := by exact_mod_cast h1
  have h2r : (((iv.2 : ℤ) - (b : ℤ) : ℝ)) * (c : ℝ) ≤
      (((bMulNatHi b iv.2 c : Nat) : ℤ) - (b : ℤ) : ℝ) := by exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · have hm := mul_le_mul_of_nonneg_right hx.1 hc_nn; linarith
  · have hm := mul_le_mul_of_nonneg_right hx.2 hc_nn; linarith

lemma ivEncloses_divNat {b : Nat} {S : ℝ} {iv : Nat × Nat} {x : ℝ} {d : Nat}
    (hd : 1 ≤ d) (hx : IvEncloses b S iv x) :
    IvEncloses b S (ivDivNat b iv d) (x / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have h1 := le_bCeilDivHi_mul b iv.1 hd
  have h2 := le_bCeilDivHi_mul b iv.2 hd
  have h1r : (((iv.1 : ℤ) - (b : ℤ) : ℝ)) ≤
      (((bCeilDivHi b iv.1 d : Nat) : ℤ) - (b : ℤ) : ℝ) * (d : ℝ) := by exact_mod_cast h1
  have h2r : (((iv.2 : ℤ) - (b : ℤ) : ℝ)) ≤
      (((bCeilDivHi b iv.2 d : Nat) : ℤ) - (b : ℤ) : ℝ) * (d : ℝ) := by exact_mod_cast h2
  unfold IvEncloses at hx ⊢; unfold ivDivNat
  refine ⟨?_, ?_⟩
  · have hmul : (-S * (x / (d : ℝ))) * (d : ℝ) ≤
        ((((bCeilDivHi b iv.1 d : Nat) : ℤ) - (b : ℤ) : ℝ)) * (d : ℝ) := by
      have heq : (-S * (x / (d : ℝ))) * (d : ℝ) = -S * x := by field_simp [ne_of_gt hd_pos]
      rw [heq]; exact hx.1.trans h1r
    exact le_of_mul_le_mul_right hmul hd_pos
  · have hmul : (S * (x / (d : ℝ))) * (d : ℝ) ≤
        ((((bCeilDivHi b iv.2 d : Nat) : ℤ) - (b : ℤ) : ℝ)) * (d : ℝ) := by
      have heq : (S * (x / (d : ℝ))) * (d : ℝ) = S * x := by field_simp [ne_of_gt hd_pos]
      rw [heq]; exact hx.2.trans h2r
    exact le_of_mul_le_mul_right hmul hd_pos

lemma ivEncloses_mulSignedStep {b : Nat} {S : ℝ} {iv : Nat × Nat} {x : ℝ}
    (stepNeg : Bool) (stepMag : Nat) {argDen : Nat} (hd : 1 ≤ argDen)
    (hx : IvEncloses b S iv x) :
    let s : ℝ := (if stepNeg then (-1 : ℝ) else 1) * (stepMag : ℝ) / (argDen : ℝ)
    IvEncloses b S (ivMulSignedStep b iv stepNeg stepMag argDen) (x * s) := by
  intro s
  unfold ivMulSignedStep
  have hm : IvEncloses b S (ivMulNat b iv stepMag) ((stepMag : ℝ) * x) :=
    ivEncloses_mulNat stepMag hx
  cases stepNeg
  · dsimp [s]
    have heq : x * (1 * (stepMag : ℝ) / (argDen : ℝ)) = ((stepMag : ℝ) * x) / (argDen : ℝ) := by
      ring
    rw [heq]
    exact ivEncloses_divNat hd hm
  · dsimp [s]
    have heq : x * (-1 * (stepMag : ℝ) / (argDen : ℝ)) =
        (-((stepMag : ℝ) * x)) / (argDen : ℝ) := by ring
    rw [heq]
    exact ivEncloses_divNat hd (ivEncloses_neg hm)

lemma ivEncloses_rescale {b₁ b₂ : Nat} {S : ℝ} {iv : Nat × Nat} {x : ℝ} {d : Nat}
    (hd : 1 ≤ d) (hsh : b₁ ≤ b₂) (hx : IvEncloses b₁ (S * (d : ℝ)) iv x) :
    let dIv := ivDivNat b₁ iv d
    IvEncloses b₂ S (Nat.add dIv.1 (Nat.sub b₂ b₁), Nat.add dIv.2 (Nat.sub b₂ b₁)) x := by
  intro dIv
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hd)
  have hx_div : IvEncloses b₁ (S * (d : ℝ)) dIv (x / (d : ℝ)) := ivEncloses_divNat hd hx
  unfold IvEncloses at hx_div ⊢
  have heq1 : -(S * (d : ℝ)) * (x / (d : ℝ)) = -S * x := by field_simp [ne_of_gt hd_pos]
  have heq2 : (S * (d : ℝ)) * (x / (d : ℝ)) = S * x := by field_simp [ne_of_gt hd_pos]
  rw [heq1] at hx_div
  have h2 := hx_div.2; rw [heq2] at h2
  have hcast1 : (((Nat.add dIv.1 (Nat.sub b₂ b₁) : Nat) : ℤ) - (b₂ : ℤ)) =
      (dIv.1 : ℤ) - (b₁ : ℤ) := by simp only [nat_add_eq, nat_sub_eq]; omega
  have hcast2 : (((Nat.add dIv.2 (Nat.sub b₂ b₁) : Nat) : ℤ) - (b₂ : ℤ)) =
      (dIv.2 : ℤ) - (b₁ : ℤ) := by simp only [nat_add_eq, nat_sub_eq]; omega
  refine ⟨?_, ?_⟩
  · have hr : (((Nat.add dIv.1 (Nat.sub b₂ b₁) : Nat) : ℤ) - (b₂ : ℤ) : ℝ) =
        (((dIv.1 : ℤ) - (b₁ : ℤ) : ℝ)) := by exact_mod_cast hcast1
    rw [hr]; exact hx_div.1
  · have hr : (((Nat.add dIv.2 (Nat.sub b₂ b₁) : Nat) : ℤ) - (b₂ : ℤ) : ℝ) =
        (((dIv.2 : ℤ) - (b₁ : ℤ) : ℝ)) := by exact_mod_cast hcast2
    rw [hr]; exact h2

lemma ivEncloses_mono {b : Nat} {S : ℝ} {u v : Nat × Nat} {x : ℝ}
    (h1 : u.1 ≤ v.1) (h2 : u.2 ≤ v.2) (hu : IvEncloses b S u x) :
    IvEncloses b S v x := by
  unfold IvEncloses at hu ⊢
  have h1r : (u.1 : ℝ) ≤ (v.1 : ℝ) := by exact_mod_cast h1
  have h2r : (u.2 : ℝ) ≤ (v.2 : ℝ) := by exact_mod_cast h2
  refine ⟨?_, ?_⟩
  · push_cast at hu ⊢; linarith [hu.1]
  · push_cast at hu ⊢; linarith [hu.2]

lemma abs_mul_le_ivAbsMax {b : Nat} {S : ℝ} (hS : 0 ≤ S) {iv : Nat × Nat} {x : ℝ}
    (hx : IvEncloses b S iv x) :
    |S * x| ≤ (ivAbsMax b iv : ℝ) := by
  unfold IvEncloses at hx
  unfold ivAbsMax
  have h1 : ((iv.1 : ℤ) - (b : ℤ)) ≤ ((Nat.sub iv.1 b : Nat) : ℤ) := int_sub_le_nat_sub iv.1 b
  have h2 : ((iv.2 : ℤ) - (b : ℤ)) ≤ ((Nat.sub iv.2 b : Nat) : ℤ) := int_sub_le_nat_sub iv.2 b
  have h1r : (((iv.1 : ℤ) - (b : ℤ) : ℝ)) ≤ (Nat.sub iv.1 b : ℝ) := by exact_mod_cast h1
  have h2r : (((iv.2 : ℤ) - (b : ℤ) : ℝ)) ≤ (Nat.sub iv.2 b : ℝ) := by exact_mod_cast h2
  have hm1 : (Nat.sub iv.1 b : ℝ) ≤
      ((if Nat.ble (Nat.sub iv.1 b) (Nat.sub iv.2 b) then Nat.sub iv.2 b else Nat.sub iv.1 b : Nat) : ℝ) := by
    exact_mod_cast le_if_ble_left (Nat.sub iv.1 b) (Nat.sub iv.2 b)
  have hm2 : (Nat.sub iv.2 b : ℝ) ≤
      ((if Nat.ble (Nat.sub iv.1 b) (Nat.sub iv.2 b) then Nat.sub iv.2 b else Nat.sub iv.1 b : Nat) : ℝ) := by
    exact_mod_cast le_if_ble_right (Nat.sub iv.1 b) (Nat.sub iv.2 b)
  have _ := hS
  rw [abs_le]
  exact ⟨by linarith [hx.1, h1r, hm1], by linarith [hx.2, h2r, hm2]⟩

lemma abs_sub_mid_le_ivRadAt {b : Nat} {S : ℝ} {iv : Nat × Nat} {x : ℝ} (mid : Nat)
    (hx : IvEncloses b S iv x) :
    |S * x - (((mid : ℤ) - (b : ℤ) : ℝ))| ≤ (ivRadAt (Nat.mul 2 b) mid iv : ℝ) := by
  unfold IvEncloses at hx
  unfold ivRadAt
  set r1 : Nat := Nat.sub (Nat.add iv.1 mid) (Nat.mul 2 b)
  set r2 : Nat := Nat.sub iv.2 mid
  have h1 : ((iv.1 : ℤ) - (b : ℤ)) + ((mid : ℤ) - (b : ℤ)) ≤ (r1 : ℤ) := by
    rw [show r1 = iv.1 + mid - 2 * b from rfl]; omega
  have h2 : ((iv.2 : ℤ) - (b : ℤ)) - ((mid : ℤ) - (b : ℤ)) ≤ (r2 : ℤ) := by
    rw [show r2 = iv.2 - mid from rfl]; omega
  have h1r : (((iv.1 : ℤ) - (b : ℤ) : ℝ)) + (((mid : ℤ) - (b : ℤ) : ℝ)) ≤ (r1 : ℝ) := by
    exact_mod_cast h1
  have h2r : (((iv.2 : ℤ) - (b : ℤ) : ℝ)) - (((mid : ℤ) - (b : ℤ) : ℝ)) ≤ (r2 : ℝ) := by
    exact_mod_cast h2
  have hm1 : (r1 : ℝ) ≤ ((if Nat.ble r1 r2 then r2 else r1 : Nat) : ℝ) := by
    exact_mod_cast le_if_ble_left r1 r2
  have hm2 : (r2 : ℝ) ≤ ((if Nat.ble r1 r2 then r2 else r1 : Nat) : ℝ) := by
    exact_mod_cast le_if_ble_right r1 r2
  rw [abs_le]
  exact ⟨by linarith [hx.1, h1r, hm1], by linarith [hx.2, h2r, hm2]⟩

/-- 2×2 matrix operator norm contraction criterion:
if `p₀₀² + p₁₀² ≤ 1`, `p₀₁² + p₁₁² ≤ 1`, and `(p₀₀ p₀₁ + p₁₀ p₁₁)² ≤ (1 - p₀₀² - p₁₀²)(1 - p₀₁² - p₁₁²)`,
then `(p₀₀ u + p₀₁ v)² + (p₁₀ u + p₁₁ v)² ≤ u² + v²` for all `u, v : ℝ`. -/
theorem matrix2_contraction_of_gram {p00 p10 p01 p11 : ℝ}
    (h0 : p00 ^ 2 + p10 ^ 2 ≤ 1)
    (h1 : p01 ^ 2 + p11 ^ 2 ≤ 1)
    (hdet : (p00 * p01 + p10 * p11) ^ 2 ≤ (1 - p00 ^ 2 - p10 ^ 2) * (1 - p01 ^ 2 - p11 ^ 2))
    (u v : ℝ) :
    (p00 * u + p01 * v) ^ 2 + (p10 * u + p11 * v) ^ 2 ≤ u ^ 2 + v ^ 2 := by
  set A : ℝ := 1 - p00 ^ 2 - p10 ^ 2
  set C : ℝ := 1 - p01 ^ 2 - p11 ^ 2
  set D : ℝ := p00 * p01 + p10 * p11
  have hA : 0 ≤ A := by dsimp [A]; linarith
  have hC : 0 ≤ C := by dsimp [C]; linarith
  have hdiff : (u ^ 2 + v ^ 2) - ((p00 * u + p01 * v) ^ 2 + (p10 * u + p11 * v) ^ 2) =
      A * u ^ 2 - 2 * D * u * v + C * v ^ 2 := by
    dsimp [A, C, D]; ring
  suffices hnn : 0 ≤ A * u ^ 2 - 2 * D * u * v + C * v ^ 2 by linarith
  rcases eq_or_lt_of_le hA with hA0 | hA_pos
  · have hD0 : D = 0 := by
      have hsq : D ^ 2 ≤ 0 := by rw [← hA0, zero_mul] at hdet; exact hdet
      nlinarith [sq_nonneg D]
    rw [← hA0, hD0]
    nlinarith [sq_nonneg v]
  · have hmul : A * (A * u ^ 2 - 2 * D * u * v + C * v ^ 2) =
        (A * u - D * v) ^ 2 + (A * C - D ^ 2) * v ^ 2 := by ring
    have hprod_nn : 0 ≤ A * (A * u ^ 2 - 2 * D * u * v + C * v ^ 2) := by
      rw [hmul]
      have hac : 0 ≤ A * C - D ^ 2 := by linarith
      nlinarith [sq_nonneg (A * u - D * v), sq_nonneg v, mul_nonneg hac (sq_nonneg v)]
    exact nonneg_of_mul_nonneg_right hprod_nn hA_pos

/-! ### Bessel ODE Taylor Recurrence and Horner Evaluators -/

def nextBesselCoeff (b m n : Nat) (pp p cur : Nat × Nat) : Nat × Nat :=
  let n1 := Nat.add n 1
  let n2 := Nat.add n 2
  let den := Nat.mul m (Nat.mul n2 n1)
  let c1 := Nat.mul 2 (Nat.mul n1 n1)
  let t1 := ivMulNat b cur c1
  let t2 := ivMulNat b p m
  let t3 := if Nat.beq n 0 then ivZero b else ivMulNat b pp 2
  ivDivNat b (ivNeg (ivAdd b (ivAdd b t1 t2) t3)) den

def buildCoeffsSymAux (b m n maxN : Nat) (pp p cur : Nat × Nat)
    (acc : List (Nat × Nat)) : List (Nat × Nat) :=
  match maxN with
  | 0 => acc
  | rem + 1 =>
      let nxt := nextBesselCoeff b m n pp p cur
      buildCoeffsSymAux b m (Nat.add n 1) rem p cur nxt (nxt :: acc)

def coeffsRevSym (b m deg : Nat) (g0 g1 : Nat × Nat) : List (Nat × Nat) :=
  buildCoeffsSymAux b m 0 (Nat.sub deg 1) (ivZero b) g0 g1 [g1, g0]

def hornerHalf0 (b : Nat) : List (Nat × Nat) → Nat × Nat
  | [] => (b, b)
  | hd :: tl => tl.foldl (fun acc c => ivAdd b c (ivDivNat b acc 2)) hd

def derivCoeffsRev (b : Nat) : Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, c :: tl => ivMulNat b c (Nat.add k 1) :: derivCoeffsRev b k tl

def evalHalfLinearSym (b : Nat) (csRev : List (Nat × Nat)) (deg : Nat) :
    (Nat × Nat) × (Nat × Nat) :=
  (hornerHalf0 b csRev, hornerHalf0 b (derivCoeffsRev b deg csRev))

def hornerSignedStep (b : Nat) (stepNeg : Bool) (stepMag argDen : Nat) :
    List (Nat × Nat) → Nat × Nat
  | [] => (b, b)
  | hd :: tl =>
      tl.foldl (fun acc c => ivAdd b c (ivMulSignedStep b acc stepNeg stepMag argDen)) hd

/-- Exact real counterpart of the linear Taylor coefficient recurrence at `c = m / 2`. -/
def realNextCoeff (m n : Nat) (pp p cur : ℝ) : ℝ :=
  -(((Nat.mul 2 (Nat.mul (Nat.add n 1) (Nat.add n 1)) : Nat) : ℝ) * cur +
      (m : ℝ) * p + (if Nat.beq n 0 then 0 else (2 : ℝ) * pp)) /
    ((Nat.mul m (Nat.mul (Nat.add n 2) (Nat.add n 1)) : Nat) : ℝ)

def realSeqCoeff (m : Nat) (u v : ℝ) : Nat → ℝ
  | 0 => u
  | 1 => v
  | n + 2 =>
      realNextCoeff m n (if Nat.beq n 0 then 0 else realSeqCoeff m u v (n - 1))
        (realSeqCoeff m u v n) (realSeqCoeff m u v (n + 1))

@[simp] private lemma realSeqCoeff_zero (m : Nat) (u v : ℝ) : realSeqCoeff m u v 0 = u := by
  simp [realSeqCoeff]

@[simp] private lemma realSeqCoeff_one (m : Nat) (u v : ℝ) : realSeqCoeff m u v 1 = v := by
  simp [realSeqCoeff]

private lemma realSeqCoeff_add_two (m : Nat) (u v : ℝ) (n : Nat) :
    realSeqCoeff m u v (n + 2) =
      realNextCoeff m n (if Nat.beq n 0 then 0 else realSeqCoeff m u v (n - 1))
        (realSeqCoeff m u v n) (realSeqCoeff m u v (n + 1)) := by
  rw [realSeqCoeff]

def revCoeffs (a : Nat → ℝ) : Nat → List ℝ
  | 0 => [a 0]
  | k + 1 => a (k + 1) :: revCoeffs a k

def realHornerStep (s : ℝ) : List ℝ → ℝ
  | [] => 0
  | hd :: tl => tl.foldl (fun acc c => c + acc * s) hd

def realDerivRev : Nat → List ℝ → List ℝ
  | 0, _ => []
  | _ + 1, [] => []
  | k + 1, c :: tl => ((Nat.add k 1 : Nat) : ℝ) * c :: realDerivRev k tl

private lemma ivEncloses_nextBesselCoeff {b m n : Nat} {S : ℝ} (hm : 1 ≤ m)
    {ppIv pIv curIv : Nat × Nat} {pp p cur : ℝ}
    (hpp : IvEncloses b S ppIv pp) (hp : IvEncloses b S pIv p) (hcur : IvEncloses b S curIv cur) :
    IvEncloses b S (nextBesselCoeff b m n ppIv pIv curIv) (realNextCoeff m n pp p cur) := by
  unfold nextBesselCoeff realNextCoeff
  have hden : 1 ≤ Nat.mul m (Nat.mul (Nat.add n 2) (Nat.add n 1)) := by
    have h1 : 1 ≤ Nat.mul (Nat.add n 2) (Nat.add n 1) := by
      change 1 ≤ (n + 2) * (n + 1); nlinarith
    exact Nat.mul_le_mul hm h1
  have ht1 := ivEncloses_mulNat (Nat.mul 2 (Nat.mul (Nat.add n 1) (Nat.add n 1))) hcur
  have ht2 := ivEncloses_mulNat m hp
  have ht3 : IvEncloses b S
      (if Nat.beq n 0 then ivZero b else ivMulNat b ppIv 2)
      (if Nat.beq n 0 then 0 else (2 : ℝ) * pp) := by
    cases Nat.beq n 0
    · simpa using ivEncloses_mulNat 2 hpp
    · simpa using ivEncloses_zero b S
  have hsum := ivEncloses_add (ivEncloses_add ht1 ht2) ht3
  have hneg := ivEncloses_neg hsum
  simpa [neg_div] using ivEncloses_divNat hden hneg

private lemma buildCoeffsSymAux_encloses {b m : Nat} {S : ℝ} (hm : 1 ≤ m)
    {u v : ℝ} (maxN n : Nat)
    (ppIv pIv curIv : Nat × Nat) (acc : List (Nat × Nat))
    (hpp : IvEncloses b S ppIv (if Nat.beq n 0 then 0 else realSeqCoeff m u v (n - 1)))
    (hp : IvEncloses b S pIv (realSeqCoeff m u v n))
    (hcur : IvEncloses b S curIv (realSeqCoeff m u v (n + 1)))
    (hacc : List.Forall₂ (IvEncloses b S) acc (revCoeffs (realSeqCoeff m u v) (n + 1))) :
    List.Forall₂ (IvEncloses b S)
      (buildCoeffsSymAux b m n maxN ppIv pIv curIv acc)
      (revCoeffs (realSeqCoeff m u v) (n + 1 + maxN)) := by
  induction maxN generalizing n ppIv pIv curIv acc with
  | zero => simpa [buildCoeffsSymAux] using hacc
  | succ rem ih =>
      unfold buildCoeffsSymAux
      have hnxt : IvEncloses b S (nextBesselCoeff b m n ppIv pIv curIv)
          (realSeqCoeff m u v (n + 2)) := by
        rw [realSeqCoeff_add_two]
        exact ivEncloses_nextBesselCoeff hm hpp hp hcur
      have hpp' : IvEncloses b S pIv
          (if Nat.beq (Nat.add n 1) 0 then 0 else realSeqCoeff m u v (Nat.add n 1 - 1)) := by
        have hbeq : Nat.beq (Nat.add n 1) 0 = false := by
          rw [nat_add_eq]; rfl
        rw [hbeq]
        simpa [nat_add_eq] using hp
      have hacc' : List.Forall₂ (IvEncloses b S)
          (nextBesselCoeff b m n ppIv pIv curIv :: acc)
          (revCoeffs (realSeqCoeff m u v) (Nat.add n 1 + 1)) := by
        rw [nat_add_eq]
        exact List.Forall₂.cons hnxt hacc
      have hih := ih (Nat.add n 1) pIv curIv (nextBesselCoeff b m n ppIv pIv curIv)
        (nextBesselCoeff b m n ppIv pIv curIv :: acc) hpp' (by simpa [nat_add_eq] using hcur)
        (by simpa [nat_add_eq] using hnxt) hacc'
      have hidx : Nat.add n 1 + 1 + rem = n + 1 + (rem + 1) := by rw [nat_add_eq]; omega
      rwa [hidx] at hih

lemma coeffsRevSym_encloses {b m deg : Nat} {S : ℝ} (hm : 1 ≤ m) (hdeg : 1 ≤ deg)
    {g0 g1 : Nat × Nat} {u v : ℝ}
    (hg0 : IvEncloses b S g0 u) (hg1 : IvEncloses b S g1 v) :
    List.Forall₂ (IvEncloses b S) (coeffsRevSym b m deg g0 g1)
      (revCoeffs (realSeqCoeff m u v) deg) := by
  unfold coeffsRevSym
  have hg0' : IvEncloses b S g0 (realSeqCoeff m u v 0) := by simpa using hg0
  have hg1' : IvEncloses b S g1 (realSeqCoeff m u v 1) := by simpa using hg1
  have hacc : List.Forall₂ (IvEncloses b S) [g1, g0]
      (revCoeffs (realSeqCoeff m u v) 1) :=
    List.Forall₂.cons hg1' (List.Forall₂.cons hg0' List.Forall₂.nil)
  have h := buildCoeffsSymAux_encloses hm (Nat.sub deg 1) 0 (ivZero b) g0 g1 [g1, g0]
    (by simpa using ivEncloses_zero b S) hg0' hg1' hacc
  have hidx : 0 + 1 + Nat.sub deg 1 = deg := by rw [nat_sub_eq]; omega
  rwa [hidx] at h

private lemma hornerSignedStep_encloses {b : Nat} {S : ℝ} (stepNeg : Bool)
    (stepMag : Nat) {argDen : Nat} (hd : 1 ≤ argDen)
    {csRev : List (Nat × Nat)} {rsRev : List ℝ}
    (hcs : List.Forall₂ (IvEncloses b S) csRev rsRev) :
    let s : ℝ := (if stepNeg then (-1 : ℝ) else 1) * (stepMag : ℝ) / (argDen : ℝ)
    IvEncloses b S (hornerSignedStep b stepNeg stepMag argDen csRev)
      (realHornerStep s rsRev) := by
  intro s
  rcases hcs with _ | @⟨c0, r0, ctl, rtl, hc0, htl⟩
  · simpa [hornerSignedStep, realHornerStep, ivZero] using ivEncloses_zero b S
  · unfold hornerSignedStep realHornerStep
    suffices hfold : ∀ (accIv : Nat × Nat) (accR : ℝ),
        IvEncloses b S accIv accR →
        ∀ (cs : List (Nat × Nat)) (rs : List ℝ),
          List.Forall₂ (IvEncloses b S) cs rs →
          IvEncloses b S
            (cs.foldl (fun acc c => ivAdd b c (ivMulSignedStep b acc stepNeg stepMag argDen)) accIv)
            (rs.foldl (fun acc c => c + acc * s) accR) from
      hfold c0 r0 hc0 ctl rtl htl
    intro accIv accR hacc cs rs hlist
    induction hlist generalizing accIv accR with
    | nil => exact hacc
    | @cons c r cs' rs' hc hrs ih =>
        simp only [List.foldl_cons]
        exact ih _ _ (ivEncloses_add hc (ivEncloses_mulSignedStep stepNeg stepMag hd hacc))

private lemma hornerHalf0_encloses {b : Nat} {S : ℝ}
    {csRev : List (Nat × Nat)} {rsRev : List ℝ}
    (hcs : List.Forall₂ (IvEncloses b S) csRev rsRev) :
    IvEncloses b S (hornerHalf0 b csRev) (realHornerStep (1 / 2 : ℝ) rsRev) := by
  rcases hcs with _ | @⟨c0, r0, ctl, rtl, hc0, htl⟩
  · simpa [hornerHalf0, realHornerStep, ivZero] using ivEncloses_zero b S
  · unfold hornerHalf0 realHornerStep
    suffices hfold : ∀ (accIv : Nat × Nat) (accR : ℝ),
        IvEncloses b S accIv accR →
        ∀ (cs : List (Nat × Nat)) (rs : List ℝ),
          List.Forall₂ (IvEncloses b S) cs rs →
          IvEncloses b S
            (cs.foldl (fun acc c => ivAdd b c (ivDivNat b acc 2)) accIv)
            (rs.foldl (fun acc c => c + acc * (1 / 2 : ℝ)) accR) from
      hfold c0 r0 hc0 ctl rtl htl
    intro accIv accR hacc cs rs hlist
    induction hlist generalizing accIv accR with
    | nil => exact hacc
    | @cons c r cs' rs' hc hrs ih =>
        simp only [List.foldl_cons]
        have hdiv : IvEncloses b S (ivDivNat b accIv 2) (accR * (1 / 2 : ℝ)) := by
          have heq : accR * (1 / 2 : ℝ) = accR / (2 : ℝ) := by ring
          rw [heq]; exact ivEncloses_divNat (by decide) hacc
        exact ih _ _ (ivEncloses_add hc hdiv)

private lemma derivCoeffsRev_encloses {b : Nat} {S : ℝ} (k : Nat)
    {csRev : List (Nat × Nat)} {rsRev : List ℝ}
    (hcs : List.Forall₂ (IvEncloses b S) csRev rsRev) :
    List.Forall₂ (IvEncloses b S) (derivCoeffsRev b k csRev) (realDerivRev k rsRev) := by
  induction k generalizing csRev rsRev with
  | zero => simp [derivCoeffsRev, realDerivRev]
  | succ k' ih =>
      rcases hcs with _ | @⟨c, r, ctl, rtl, hc, htl⟩
      · simp [derivCoeffsRev, realDerivRev]
      · exact List.Forall₂.cons (ivEncloses_mulNat (Nat.add k' 1) hc) (ih htl)

private lemma evalHalfLinearSym_encloses {b : Nat} {S : ℝ} (deg : Nat)
    {csRev : List (Nat × Nat)} {rsRev : List ℝ}
    (hcs : List.Forall₂ (IvEncloses b S) csRev rsRev)
    {iv0 iv1 : Nat × Nat}
    (h0 : iv0 = (evalHalfLinearSym b csRev deg).1)
    (h1 : iv1 = (evalHalfLinearSym b csRev deg).2) :
    IvEncloses b S iv0 (realHornerStep (1 / 2 : ℝ) rsRev) ∧
    IvEncloses b S iv1 (realHornerStep (1 / 2 : ℝ) (realDerivRev deg rsRev)) := by
  subst h0; subst h1
  exact ⟨hornerHalf0_encloses hcs, hornerHalf0_encloses (derivCoeffsRev_encloses deg hcs)⟩

private lemma foldl_horner_shift (s : ℝ) (xs : List ℝ) (u v : ℝ) :
    xs.foldl (fun acc c => c + acc * s) (u + v) =
      xs.foldl (fun acc c => c + acc * s) u + v * s ^ xs.length := by
  induction xs generalizing u v with
  | nil => simp
  | cons c tl ih =>
      simp only [List.foldl_cons, List.length_cons, pow_succ]
      have h := ih (c + u * s) (v * s)
      have heq : c + (u + v) * s = (c + u * s) + v * s := by ring
      rw [heq, h]; ring

private lemma length_revCoeffs (a : Nat → ℝ) (k : Nat) :
    (revCoeffs a k).length = k + 1 := by
  induction k with
  | zero => rfl
  | succ k' ih => simp [revCoeffs, ih]

lemma realHornerStep_revCoeffs (s : ℝ) (a : Nat → ℝ) (k : Nat) :
    realHornerStep s (revCoeffs a k) =
      ∑ j ∈ Finset.range (k + 1), a j * s ^ j := by
  induction k with
  | zero => simp [revCoeffs, realHornerStep]
  | succ k' ih =>
      have hne : revCoeffs a k' ≠ [] := by
        cases k' <;> simp [revCoeffs]
      cases hrc : revCoeffs a k' with
      | nil => exact absurd hrc hne
      | cons hd tl =>
          have hlen : tl.length = k' := by
            have hl := length_revCoeffs a k'
            rw [hrc, List.length_cons] at hl; omega
          conv_lhs => rw [revCoeffs, hrc, realHornerStep, List.foldl_cons]
          rw [foldl_horner_shift s tl hd (a (k' + 1) * s), hlen]
          have hprev : realHornerStep s (revCoeffs a k') =
              tl.foldl (fun acc c => c + acc * s) hd := by
            rw [hrc]; rfl
          rw [← hprev, ih, Finset.sum_range_succ _ (k' + 1)]
          ring

lemma realDerivRev_revCoeffs (a : Nat → ℝ) (k : Nat) :
    realDerivRev (k + 1) (revCoeffs a (k + 1)) =
      revCoeffs (fun j => ((j + 1 : Nat) : ℝ) * a (j + 1)) k := by
  induction k with
  | zero => simp [revCoeffs, realDerivRev]
  | succ k' ih =>
      conv_lhs => rw [revCoeffs, realDerivRev]
      rw [nat_add_eq, ih]
      rfl

private lemma realSeqCoeff_linear (m : Nat) (α β u₁ v₁ u₂ v₂ : ℝ) (k : Nat) :
    realSeqCoeff m (α * u₁ + β * u₂) (α * v₁ + β * v₂) k =
      α * realSeqCoeff m u₁ v₁ k + β * realSeqCoeff m u₂ v₂ k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases k with _ | _ | n
      · simp
      · simp
      · rw [realSeqCoeff_add_two, realSeqCoeff_add_two, realSeqCoeff_add_two]
        unfold realNextCoeff
        have h1 := ih (n + 1) (by omega)
        have h0 := ih n (by omega)
        rw [h1, h0]
        cases hbeq : Nat.beq n 0
        · have hm1 := ih (n - 1) (by omega)
          rw [hm1]
          simp only [Bool.false_eq_true, ↓reduceIte]
          ring
        · simp only [↓reduceIte]
          ring

lemma realHorner_linear (m deg : Nat) (u₀ v₀ δu δv : ℝ) :
    let T0 := fun u v => realHornerStep (1 / 2 : ℝ) (revCoeffs (realSeqCoeff m u v) deg)
    let T1 := fun u v =>
      realHornerStep (1 / 2 : ℝ) (realDerivRev deg (revCoeffs (realSeqCoeff m u v) deg))
    T0 (u₀ + δu) (v₀ + δv) = T0 u₀ v₀ + T0 1 0 * δu + T0 0 1 * δv ∧
      (1 ≤ deg → T1 (u₀ + δu) (v₀ + δv) = T1 u₀ v₀ + T1 1 0 * δu + T1 0 1 * δv) := by
  intro T0 T1
  have hlin : ∀ k, realSeqCoeff m (u₀ + δu) (v₀ + δv) k =
      realSeqCoeff m u₀ v₀ k + δu * realSeqCoeff m 1 0 k + δv * realSeqCoeff m 0 1 k := by
    intro k
    have h1 := realSeqCoeff_linear m 1 1 u₀ v₀ δu δv k
    have h2 := realSeqCoeff_linear m δu δv 1 0 0 1 k
    simp only [one_mul, mul_one, mul_zero, add_zero, zero_add] at h1 h2
    rw [h1, h2, add_assoc]
  constructor
  · dsimp [T0]
    simp only [realHornerStep_revCoeffs, hlin]
    simp only [add_mul, Finset.sum_add_distrib]
    have hs1 : ∑ x ∈ Finset.range (deg + 1), δu * realSeqCoeff m 1 0 x * (1 / 2 : ℝ) ^ x =
        (∑ x ∈ Finset.range (deg + 1), realSeqCoeff m 1 0 x * (1 / 2 : ℝ) ^ x) * δu := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
    have hs2 : ∑ x ∈ Finset.range (deg + 1), δv * realSeqCoeff m 0 1 x * (1 / 2 : ℝ) ^ x =
        (∑ x ∈ Finset.range (deg + 1), realSeqCoeff m 0 1 x * (1 / 2 : ℝ) ^ x) * δv := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x _ => by ring
    rw [hs1, hs2]
  · intro hdeg
    rcases deg with _ | d
    · omega
    dsimp [T1]
    simp only [realDerivRev_revCoeffs, realHornerStep_revCoeffs, hlin]
    have hterm : ∀ j,
        ((j + 1 : Nat) : ℝ) *
            (realSeqCoeff m u₀ v₀ (j + 1) + δu * realSeqCoeff m 1 0 (j + 1) +
              δv * realSeqCoeff m 0 1 (j + 1)) * (1 / 2 : ℝ) ^ j =
          ((j + 1 : Nat) : ℝ) * realSeqCoeff m u₀ v₀ (j + 1) * (1 / 2 : ℝ) ^ j +
            (((j + 1 : Nat) : ℝ) * realSeqCoeff m 1 0 (j + 1) * (1 / 2 : ℝ) ^ j) * δu +
            (((j + 1 : Nat) : ℝ) * realSeqCoeff m 0 1 (j + 1) * (1 / 2 : ℝ) ^ j) * δv := by
      intro j; ring
    simp only [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]

/-- For `c = m / 2` (`m ≥ 1`), `realSeqCoeff m (besselDeriv 0 c) (besselDeriv 1 c) k` equals
the `k`-th Taylor coefficient `besselDeriv k c / k!`. -/
lemma realSeqCoeff_eq_bessel_taylor {m : Nat} (hm : 1 ≤ m) (k : Nat) :
    let c : ℝ := (m : ℝ) / 2
    realSeqCoeff m (besselDeriv 0 c) (besselDeriv 1 c) k =
      besselDeriv k c / (Nat.factorial k : ℝ) := by
  intro c
  have hm_ne : (m : ℝ) ≠ 0 := by
    have hp : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one hm)
    exact ne_of_gt hp
  induction k using Nat.strong_induction_on with
  | h k ih =>
      rcases k with _ | _ | n
      · simp
      · simp
      · rw [realSeqCoeff_add_two]
        unfold realNextCoeff
        rw [ih (n + 1) (by omega), ih n (by omega)]
        have hode := bessel_iterated_ode n c
        rcases n with _ | r
        · simp only [show Nat.beq 0 0 = true from rfl, ↓reduceIte, nat_mul_eq, nat_add_eq,
            Nat.zero_add, Nat.mul_one, Nat.factorial, Nat.cast_mul, Nat.cast_ofNat,
            Nat.cast_one, div_one, add_zero, besselPrev, Nat.cast_zero, zero_mul] at hode ⊢
          dsimp [c] at hode ⊢
          field_simp [hm_ne] at hode ⊢
          linarith
        · have hbeq : Nat.beq (r + 1) 0 = false := rfl
          rw [hbeq]
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [show r + 1 - 1 = r from Nat.add_sub_cancel r 1, ih r (by omega)]
          simp only [besselPrev] at hode
          have hfr : (Nat.factorial r : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
          have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
          have hr2 : (r : ℝ) + 2 ≠ 0 := by positivity
          have hr3 : (r : ℝ) + 3 ≠ 0 := by positivity
          have hf1 : (Nat.factorial (r + 1) : ℝ) = ((r : ℝ) + 1) * (Nat.factorial r : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hf2 : (Nat.factorial (r + 1 + 1) : ℝ) =
              ((r : ℝ) + 2) * ((r : ℝ) + 1) * (Nat.factorial r : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; rw [hf1]; ring
          have hf3 : (Nat.factorial (r + 1 + 1 + 1) : ℝ) =
              ((r : ℝ) + 3) * ((r : ℝ) + 2) * ((r : ℝ) + 1) *
                (Nat.factorial r : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; rw [hf2]; ring
          rw [hf1, hf2, hf3]
          have hcast1 : ((Nat.mul 2 (Nat.mul (Nat.add (r + 1) 1) (Nat.add (r + 1) 1)) : Nat) : ℝ) =
              2 * ((r : ℝ) + 2) * ((r : ℝ) + 2) := by
            change (((2 * ((r + 2) * (r + 2)) : Nat) : ℝ)) = _; push_cast; ring
          have hcast2' : ((Nat.mul m (Nat.mul (Nat.add (r + 1) 2) (Nat.add (r + 1) 1)) : Nat) : ℝ) =
              (m : ℝ) * ((r : ℝ) + 3) * ((r : ℝ) + 2) := by
            change (((m * ((r + 3) * (r + 2)) : Nat) : ℝ)) = _; push_cast; ring
          rw [hcast1, hcast2']
          dsimp [c] at hode ⊢
          rw [show r + 1 + 1 + 1 = r + 3 from rfl, show r + 1 + 1 = r + 2 from rfl]
          rw [show r + 1 + 2 = r + 3 from rfl, show r + 1 + 1 = r + 2 from rfl] at hode
          field_simp [hm_ne, hfr, hr1, hr2, hr3] at hode ⊢
          push_cast at hode ⊢
          linarith

/-! ### Fixed-Point Constants and Contractive ODE Half-Step March -/

def bMat : Nat := 274877906944
def bMat2 : Nat := 549755813888
def sMatNat : Nat := 67108864
def sMatSq : Nat := 4503599627370496

def bMarch : Nat := 72057594037927936
def bMarch2 : Nat := 144115188075855872
def sMarchNat : Nat := 17592186044416

def bEv : Nat := 288230376151711744
def sEvNat : Nat := 68719476736
def sValNat : Nat := 16777216

def toCenterEnclosures (ym zm er : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let yd := ivDivNat bMarch (Nat.add (Nat.sub bMarch2 ym) er, Nat.add ym er) 256
  let zd := ivDivNat bMarch (Nat.add (Nat.sub bMarch2 zm) er, Nat.add zm er) 256
  let sh := Nat.sub bEv bMarch
  ((Nat.add yd.1 sh, Nat.add yd.2 sh), (Nat.add zd.1 sh, Nat.add zd.2 sh))

def checkCenterAt (cIdx ym zm er : Nat) : Bool :=
  Bool.and (Nat.ble ym bMarch2) (Bool.and (Nat.ble zm bMarch2)
    (let (e0, e1) := toCenterEnclosures ym zm er
     let (t0, t1) := lookupCenter 1024 besselCenterTree cIdx
     Bool.and (Bool.and (Nat.ble e0.1 t0.1) (Nat.ble e0.2 t0.2))
              (Bool.and (Nat.ble e1.1 t1.1) (Nat.ble e1.2 t1.2))))

def checkMarchStepGram (m : Nat) : Bool :=
  let oneIv : Nat × Nat := (Nat.sub bMat sMatNat, Nat.add bMat sMatNat)
  let (c00, c10) := evalHalfLinearSym bMat (coeffsRevSym bMat m 12 oneIv (bMat, bMat)) 12
  let (c01, c11) := evalHalfLinearSym bMat (coeffsRevSym bMat m 12 (bMat, bMat) oneIv) 12
  let m00 := ivAbsMax bMat c00
  let m10 := ivAbsMax bMat c10
  let m01 := ivAbsMax bMat c01
  let m11 := ivAbsMax bMat c11
  let n0Hi := Nat.add (Nat.mul m00 m00) (Nat.mul m10 m10)
  let n1Hi := Nat.add (Nat.mul m01 m01) (Nat.mul m11 m11)
  let midMat (iv : Nat × Nat) : Nat := Nat.div (Nat.sub (Nat.add bMat2 iv.2) iv.1) 2
  let u00 := midMat c00
  let u10 := midMat c10
  let u01 := midMat c01
  let u11 := midMat c11
  let r00 := ivRadAt bMat2 u00 c00
  let r10 := ivRadAt bMat2 u10 c10
  let r01 := ivRadAt bMat2 u01 c01
  let r11 := ivRadAt bMat2 u11 c11
  let A := Nat.add (Nat.add (Nat.mul u00 u01) (Nat.mul u10 u11))
             (Nat.mul 2 (Nat.mul bMat bMat))
  let B := Nat.mul bMat (Nat.add (Nat.add u00 u01) (Nat.add u10 u11))
  let dotHi :=
    Nat.add (natAbsDiff A B)
      (Nat.add
        (Nat.add (Nat.mul (natAbsDiff u00 bMat) r01)
                 (Nat.mul r00 (Nat.add (natAbsDiff u01 bMat) r01)))
        (Nat.add (Nat.mul (natAbsDiff u10 bMat) r11)
                 (Nat.mul r10 (Nat.add (natAbsDiff u11 bMat) r11))))
  Bool.and (Nat.ble n0Hi sMatSq)
    (Bool.and (Nat.ble n1Hi sMatSq)
      (Nat.ble (Nat.mul dotHi dotHi) (Nat.mul (Nat.sub sMatSq n0Hi) (Nat.sub sMatSq n1Hi))))

def checkMarchChunk (m fuel yMid zMid errR expY expZ expE : Nat) : Bool :=
  match fuel with
  | 0 => Bool.and (Nat.beq yMid expY) (Bool.and (Nat.beq zMid expZ) (Nat.beq errR expE))
  | rem + 1 =>
      if !(Bool.and (Nat.ble yMid bMarch2)
           (Bool.and (Nat.ble zMid bMarch2) (checkMarchStepGram m))) then
        false
      else
        let ymIv : Nat × Nat := (Nat.sub bMarch2 yMid, yMid)
        let zmIv : Nat × Nat := (Nat.sub bMarch2 zMid, zMid)
        let (nyIv, nzIv) := evalHalfLinearSym bMarch (coeffsRevSym bMarch m 12 ymIv zmIv) 12
        let nyMid := Nat.div (Nat.sub (Nat.add bMarch2 nyIv.2) nyIv.1) 2
        let nzMid := Nat.div (Nat.sub (Nat.add bMarch2 nzIv.2) nzIv.1) 2
        let dy := Nat.add (ivRadAt bMarch2 nyMid nyIv) 1
        let dz := Nat.add (ivRadAt bMarch2 nzMid nzIv) 9
        let errNext := Nat.add errR (Nat.add dy dz)
        let mNext := Nat.add m 1
        let treeOk :=
          if Nat.beq (Nat.mod mNext 2) 0 then
            checkCenterAt (Nat.div mNext 2) nyMid nzMid errNext
          else true
        if !treeOk then false
        else checkMarchChunk mNext rem nyMid nzMid errNext expY expZ expE

/-- Euclidean error-ball predicate at `c = m / 2` in `sMarchNat = 2^44` coordinates. -/
def BallAt (m yMid zMid errR : Nat) : Prop :=
  let c : ℝ := (m : ℝ) / 2
  let S : ℝ := (sMarchNat : ℝ)
  (S * besselDeriv 0 c - (((yMid : ℤ) - (bMarch : ℤ) : ℝ))) ^ 2 +
    (S * besselDeriv 1 c - (((zMid : ℤ) - (bMarch : ℤ) : ℝ))) ^ 2 ≤ (errR : ℝ) ^ 2

/-- Center validity predicate in `besselCenterTree` at `bEv = 2^58`, `sEvNat = 2^36`. -/
def ValidCenter (cIdx : Nat) : Prop :=
  let (t0, t1) := lookupCenter 1024 besselCenterTree cIdx
  IvEncloses bEv (sEvNat : ℝ) t0 (besselDeriv 0 (cIdx : ℝ)) ∧
    IvEncloses bEv (sEvNat : ℝ) t1 (besselDeriv 1 (cIdx : ℝ))

private lemma checkCenterAt_sound {cIdx ym zm er : Nat}
    (hball : BallAt (2 * cIdx) ym zm er)
    (hok : checkCenterAt cIdx ym zm er = true) :
    ValidCenter cIdx := by
  unfold checkCenterAt at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨hym, hzm, ⟨he0_1, he0_2⟩, ⟨he1_1, he1_2⟩⟩ := hok
  unfold BallAt at hball
  have hc_eq : ((2 * cIdx : Nat) : ℝ) / 2 = (cIdx : ℝ) := by push_cast; ring
  dsimp only at hball
  rw [hc_eq] at hball
  set S : ℝ := (sMarchNat : ℝ)
  set y : ℝ := besselDeriv 0 (cIdx : ℝ)
  set z : ℝ := besselDeriv 1 (cIdx : ℝ)
  have hy_abs : |S * y - (((ym : ℤ) - (bMarch : ℤ) : ℝ))| ≤ (er : ℝ) := by
    have hsq : (S * y - (((ym : ℤ) - (bMarch : ℤ) : ℝ))) ^ 2 ≤ (er : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (S * z - (((zm : ℤ) - (bMarch : ℤ) : ℝ)))]
    have habs := sq_le_sq.mp hsq; rwa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) er)] at habs
  have hz_abs : |S * z - (((zm : ℤ) - (bMarch : ℤ) : ℝ))| ≤ (er : ℝ) := by
    have hsq : (S * z - (((zm : ℤ) - (bMarch : ℤ) : ℝ))) ^ 2 ≤ (er : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (S * y - (((ym : ℤ) - (bMarch : ℤ) : ℝ)))]
    have habs := sq_le_sq.mp hsq; rwa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) er)] at habs
  have hb2_eq : (bMarch2 : ℤ) = 2 * (bMarch : ℤ) := by decide
  have hy_iv : IvEncloses bMarch ((sEvNat : ℝ) * (256 : ℝ))
      (Nat.add (Nat.sub bMarch2 ym) er, Nat.add ym er) y := by
    have hS_eq : (sEvNat : ℝ) * (256 : ℝ) = S := by
      dsimp [S, sEvNat, sMarchNat]; norm_num
    rw [hS_eq]
    have h1 : (((Nat.add (Nat.sub bMarch2 ym) er : Nat) : ℤ) - (bMarch : ℤ)) =
        -((ym : ℤ) - (bMarch : ℤ)) + (er : ℤ) := by simp only [nat_add_eq, nat_sub_eq]; omega
    have h2 : (((Nat.add ym er : Nat) : ℤ) - (bMarch : ℤ)) =
        ((ym : ℤ) - (bMarch : ℤ)) + (er : ℤ) := by simp only [nat_add_eq]; omega
    have h1r : (((Nat.add (Nat.sub bMarch2 ym) er : Nat) : ℤ) - (bMarch : ℤ) : ℝ) =
        -(((ym : ℤ) - (bMarch : ℤ) : ℝ)) + (er : ℝ) := by exact_mod_cast h1
    have h2r : (((Nat.add ym er : Nat) : ℤ) - (bMarch : ℤ) : ℝ) =
        (((ym : ℤ) - (bMarch : ℤ) : ℝ)) + (er : ℝ) := by exact_mod_cast h2
    have hab := abs_le.mp hy_abs
    unfold IvEncloses
    exact ⟨by dsimp only; rw [h1r]; linarith [hab.1], by dsimp only; rw [h2r]; linarith [hab.2]⟩
  have hz_iv : IvEncloses bMarch ((sEvNat : ℝ) * (256 : ℝ))
      (Nat.add (Nat.sub bMarch2 zm) er, Nat.add zm er) z := by
    have hS_eq : (sEvNat : ℝ) * (256 : ℝ) = S := by
      dsimp [S, sEvNat, sMarchNat]; norm_num
    rw [hS_eq]
    have h1 : (((Nat.add (Nat.sub bMarch2 zm) er : Nat) : ℤ) - (bMarch : ℤ)) =
        -((zm : ℤ) - (bMarch : ℤ)) + (er : ℤ) := by simp only [nat_add_eq, nat_sub_eq]; omega
    have h2 : (((Nat.add zm er : Nat) : ℤ) - (bMarch : ℤ)) =
        ((zm : ℤ) - (bMarch : ℤ)) + (er : ℤ) := by simp only [nat_add_eq]; omega
    have h1r : (((Nat.add (Nat.sub bMarch2 zm) er : Nat) : ℤ) - (bMarch : ℤ) : ℝ) =
        -(((zm : ℤ) - (bMarch : ℤ) : ℝ)) + (er : ℝ) := by exact_mod_cast h1
    have h2r : (((Nat.add zm er : Nat) : ℤ) - (bMarch : ℤ) : ℝ) =
        (((zm : ℤ) - (bMarch : ℤ) : ℝ)) + (er : ℝ) := by exact_mod_cast h2
    have hab := abs_le.mp hz_abs
    unfold IvEncloses
    exact ⟨by dsimp only; rw [h1r]; linarith [hab.1], by dsimp only; rw [h2r]; linarith [hab.2]⟩
  have hsh : bMarch ≤ bEv := by decide
  have he0 := ivEncloses_rescale (by decide : 1 ≤ 256) hsh hy_iv
  have he1 := ivEncloses_rescale (by decide : 1 ≤ 256) hsh hz_iv
  exact ⟨ivEncloses_mono he0_1 he0_2 he0, ivEncloses_mono he1_1 he1_2 he1⟩

private lemma checkMarchStepGram_sound {m : Nat} (hm : 1 ≤ m)
    (hok : checkMarchStepGram m = true) (u v : ℝ) :
    let T0 := fun a b => realHornerStep (1 / 2 : ℝ) (revCoeffs (realSeqCoeff m a b) 12)
    let T1 := fun a b =>
      realHornerStep (1 / 2 : ℝ) (realDerivRev 12 (revCoeffs (realSeqCoeff m a b) 12))
    (T0 1 0 * u + T0 0 1 * v) ^ 2 + (T1 1 0 * u + T1 0 1 * v) ^ 2 ≤ u ^ 2 + v ^ 2 := by
  intro T0 T1
  set p00 : ℝ := T0 1 0
  set p10 : ℝ := T1 1 0
  set p01 : ℝ := T0 0 1
  set p11 : ℝ := T1 0 1
  set S : ℝ := (sMatNat : ℝ)
  have hS_pos : 0 < S := by dsimp [S, sMatNat]; norm_num
  have hS_nn : 0 ≤ S := le_of_lt hS_pos
  have honeIv : IvEncloses bMat S (Nat.sub bMat sMatNat, Nat.add bMat sMatNat) 1 := by
    unfold IvEncloses
    dsimp [S, bMat, sMatNat]; norm_num
  have hzeroIv : IvEncloses bMat S (bMat, bMat) 0 := by simpa [ivZero] using ivEncloses_zero bMat S
  set cs0 := coeffsRevSym bMat m 12 (Nat.sub bMat sMatNat, Nat.add bMat sMatNat) (bMat, bMat)
  set cs1 := coeffsRevSym bMat m 12 (bMat, bMat) (Nat.sub bMat sMatNat, Nat.add bMat sMatNat)
  have hcs0 : List.Forall₂ (IvEncloses bMat S) cs0 (revCoeffs (realSeqCoeff m 1 0) 12) :=
    coeffsRevSym_encloses hm (by decide : 1 ≤ 12) honeIv hzeroIv
  have hcs1 : List.Forall₂ (IvEncloses bMat S) cs1 (revCoeffs (realSeqCoeff m 0 1) 12) :=
    coeffsRevSym_encloses hm (by decide : 1 ≤ 12) hzeroIv honeIv
  set c00 := (evalHalfLinearSym bMat cs0 12).1
  set c10 := (evalHalfLinearSym bMat cs0 12).2
  set c01 := (evalHalfLinearSym bMat cs1 12).1
  set c11 := (evalHalfLinearSym bMat cs1 12).2
  obtain ⟨hc00, hc10⟩ := evalHalfLinearSym_encloses 12 hcs0 (iv0 := c00) (iv1 := c10) rfl rfl
  obtain ⟨hc01, hc11⟩ := evalHalfLinearSym_encloses 12 hcs1 (iv0 := c01) (iv1 := c11) rfl rfl
  change IvEncloses bMat S c00 p00 at hc00
  change IvEncloses bMat S c10 p10 at hc10
  change IvEncloses bMat S c01 p01 at hc01
  change IvEncloses bMat S c11 p11 at hc11
  unfold checkMarchStepGram at hok
  simp only [Bool.and_eq_true, Nat.ble_eq] at hok
  obtain ⟨hn0_le, hn1_le, hdot_le⟩ := hok
  have hm00 := abs_mul_le_ivAbsMax hS_nn hc00
  have hm10 := abs_mul_le_ivAbsMax hS_nn hc10
  have hm01 := abs_mul_le_ivAbsMax hS_nn hc01
  have hm11 := abs_mul_le_ivAbsMax hS_nn hc11
  set n0Hi : Nat := Nat.add (Nat.mul (ivAbsMax bMat c00) (ivAbsMax bMat c00))
                      (Nat.mul (ivAbsMax bMat c10) (ivAbsMax bMat c10))
  set n1Hi : Nat := Nat.add (Nat.mul (ivAbsMax bMat c01) (ivAbsMax bMat c01))
                      (Nat.mul (ivAbsMax bMat c11) (ivAbsMax bMat c11))
  have hSsq_eq : (sMatSq : ℝ) = S ^ 2 := by dsimp [sMatSq, S, sMatNat]; norm_num
  have hcol0_scaled : (S * p00) ^ 2 + (S * p10) ^ 2 ≤ (n0Hi : ℝ) := by
    have h1 : (S * p00) ^ 2 ≤ (ivAbsMax bMat c00 : ℝ) ^ 2 := by
      rw [← sq_abs (S * p00)]; exact pow_le_pow_left₀ (abs_nonneg _) hm00 2
    have h2 : (S * p10) ^ 2 ≤ (ivAbsMax bMat c10 : ℝ) ^ 2 := by
      rw [← sq_abs (S * p10)]; exact pow_le_pow_left₀ (abs_nonneg _) hm10 2
    have hcast : (n0Hi : ℝ) = (ivAbsMax bMat c00 : ℝ) ^ 2 + (ivAbsMax bMat c10 : ℝ) ^ 2 := by
      dsimp [n0Hi]; push_cast; ring
    linarith
  have hcol1_scaled : (S * p01) ^ 2 + (S * p11) ^ 2 ≤ (n1Hi : ℝ) := by
    have h1 : (S * p01) ^ 2 ≤ (ivAbsMax bMat c01 : ℝ) ^ 2 := by
      rw [← sq_abs (S * p01)]; exact pow_le_pow_left₀ (abs_nonneg _) hm01 2
    have h2 : (S * p11) ^ 2 ≤ (ivAbsMax bMat c11 : ℝ) ^ 2 := by
      rw [← sq_abs (S * p11)]; exact pow_le_pow_left₀ (abs_nonneg _) hm11 2
    have hcast : (n1Hi : ℝ) = (ivAbsMax bMat c01 : ℝ) ^ 2 + (ivAbsMax bMat c11 : ℝ) ^ 2 := by
      dsimp [n1Hi]; push_cast; ring
    linarith
  have hn0_r : (n0Hi : ℝ) ≤ S ^ 2 := by rw [← hSsq_eq]; exact_mod_cast hn0_le
  have hn1_r : (n1Hi : ℝ) ≤ S ^ 2 := by rw [← hSsq_eq]; exact_mod_cast hn1_le
  have hS2_pos : 0 < S ^ 2 := by positivity
  have hp0 : p00 ^ 2 + p10 ^ 2 ≤ 1 := by
    have hmul : S ^ 2 * (p00 ^ 2 + p10 ^ 2) ≤ S ^ 2 * 1 := by
      have heq : S ^ 2 * (p00 ^ 2 + p10 ^ 2) = (S * p00) ^ 2 + (S * p10) ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hS2_pos
  have hp1 : p01 ^ 2 + p11 ^ 2 ≤ 1 := by
    have hmul : S ^ 2 * (p01 ^ 2 + p11 ^ 2) ≤ S ^ 2 * 1 := by
      have heq : S ^ 2 * (p01 ^ 2 + p11 ^ 2) = (S * p01) ^ 2 + (S * p11) ^ 2 := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hS2_pos
  set u00 : Nat := Nat.div (Nat.sub (Nat.add bMat2 c00.2) c00.1) 2
  set u10 : Nat := Nat.div (Nat.sub (Nat.add bMat2 c10.2) c10.1) 2
  set u01 : Nat := Nat.div (Nat.sub (Nat.add bMat2 c01.2) c01.1) 2
  set u11 : Nat := Nat.div (Nat.sub (Nat.add bMat2 c11.2) c11.1) 2
  have hbMat2_eq : bMat2 = Nat.mul 2 bMat := by decide
  set r00 : Nat := ivRadAt bMat2 u00 c00
  set r10 : Nat := ivRadAt bMat2 u10 c10
  set r01 : Nat := ivRadAt bMat2 u01 c01
  set r11 : Nat := ivRadAt bMat2 u11 c11
  have hr00 : |S * p00 - (((u00 : ℤ) - (bMat : ℤ) : ℝ))| ≤ (r00 : ℝ) := by
    dsimp [r00]; rw [hbMat2_eq]; exact abs_sub_mid_le_ivRadAt u00 hc00
  have hr10 : |S * p10 - (((u10 : ℤ) - (bMat : ℤ) : ℝ))| ≤ (r10 : ℝ) := by
    dsimp [r10]; rw [hbMat2_eq]; exact abs_sub_mid_le_ivRadAt u10 hc10
  have hr01 : |S * p01 - (((u01 : ℤ) - (bMat : ℤ) : ℝ))| ≤ (r01 : ℝ) := by
    dsimp [r01]; rw [hbMat2_eq]; exact abs_sub_mid_le_ivRadAt u01 hc01
  have hr11 : |S * p11 - (((u11 : ℤ) - (bMat : ℤ) : ℝ))| ≤ (r11 : ℝ) := by
    dsimp [r11]; rw [hbMat2_eq]; exact abs_sub_mid_le_ivRadAt u11 hc11
  set M00 : ℝ := ((u00 : ℤ) - (bMat : ℤ) : ℝ)
  set M10 : ℝ := ((u10 : ℤ) - (bMat : ℤ) : ℝ)
  set M01 : ℝ := ((u01 : ℤ) - (bMat : ℤ) : ℝ)
  set M11 : ℝ := ((u11 : ℤ) - (bMat : ℤ) : ℝ)
  set d00 : ℝ := S * p00 - M00
  set d10 : ℝ := S * p10 - M10
  set d01 : ℝ := S * p01 - M01
  set d11 : ℝ := S * p11 - M11
  set A : Nat := Nat.add (Nat.add (Nat.mul u00 u01) (Nat.mul u10 u11))
                   (Nat.mul 2 (Nat.mul bMat bMat))
  set B : Nat := Nat.mul bMat (Nat.add (Nat.add u00 u01) (Nat.add u10 u11))
  set dotHi : Nat :=
    Nat.add (natAbsDiff A B)
      (Nat.add
        (Nat.add (Nat.mul (natAbsDiff u00 bMat) r01)
                 (Nat.mul r00 (Nat.add (natAbsDiff u01 bMat) r01)))
        (Nat.add (Nat.mul (natAbsDiff u10 bMat) r11)
                 (Nat.mul r10 (Nat.add (natAbsDiff u11 bMat) r11))))
  have hdot_bound : |S ^ 2 * (p00 * p01 + p10 * p11)| ≤ (dotHi : ℝ) := by
    have hsplit : S ^ 2 * (p00 * p01 + p10 * p11) =
        (M00 * M01 + M10 * M11) + (M00 * d01 + d00 * (M01 + d01)) +
          (M10 * d11 + d10 * (M11 + d11)) := by
      dsimp [d00, d10, d01, d11]; ring
    have hmid_eq : M00 * M01 + M10 * M11 = (A : ℝ) - (B : ℝ) := by
      dsimp [M00, M10, M01, M11, A, B]; push_cast; ring
    have habs_mid : |M00 * M01 + M10 * M11| = (natAbsDiff A B : ℝ) := by
      rw [hmid_eq, cast_natAbsDiff]
    have hM00_abs : |M00| = (natAbsDiff u00 bMat : ℝ) := by
      dsimp [M00]; push_cast; exact (cast_natAbsDiff u00 bMat).symm
    have hM10_abs : |M10| = (natAbsDiff u10 bMat : ℝ) := by
      dsimp [M10]; push_cast; exact (cast_natAbsDiff u10 bMat).symm
    have hM01_abs : |M01| = (natAbsDiff u01 bMat : ℝ) := by
      dsimp [M01]; push_cast; exact (cast_natAbsDiff u01 bMat).symm
    have hM11_abs : |M11| = (natAbsDiff u11 bMat : ℝ) := by
      dsimp [M11]; push_cast; exact (cast_natAbsDiff u11 bMat).symm
    have ht1 : |M00 * d01| ≤ (natAbsDiff u00 bMat : ℝ) * (r01 : ℝ) := by
      rw [abs_mul, hM00_abs]; exact mul_le_mul_of_nonneg_left hr01 (Nat.cast_nonneg _)
    have ht2 : |d00 * (M01 + d01)| ≤ (r00 : ℝ) * ((natAbsDiff u01 bMat : ℝ) + (r01 : ℝ)) := by
      rw [abs_mul]
      refine mul_le_mul hr00 ?_ (abs_nonneg _) (Nat.cast_nonneg _)
      have ha := abs_add_le M01 d01
      rw [hM01_abs] at ha; linarith
    have ht3 : |M10 * d11| ≤ (natAbsDiff u10 bMat : ℝ) * (r11 : ℝ) := by
      rw [abs_mul, hM10_abs]; exact mul_le_mul_of_nonneg_left hr11 (Nat.cast_nonneg _)
    have ht4 : |d10 * (M11 + d11)| ≤ (r10 : ℝ) * ((natAbsDiff u11 bMat : ℝ) + (r11 : ℝ)) := by
      rw [abs_mul]
      refine mul_le_mul hr10 ?_ (abs_nonneg _) (Nat.cast_nonneg _)
      have ha := abs_add_le M11 d11
      rw [hM11_abs] at ha; linarith
    have hcast_dot : (dotHi : ℝ) = (natAbsDiff A B : ℝ) +
        ((natAbsDiff u00 bMat : ℝ) * (r01 : ℝ) +
          (r00 : ℝ) * ((natAbsDiff u01 bMat : ℝ) + (r01 : ℝ))) +
        ((natAbsDiff u10 bMat : ℝ) * (r11 : ℝ) +
          (r10 : ℝ) * ((natAbsDiff u11 bMat : ℝ) + (r11 : ℝ))) := by
      dsimp [dotHi]; push_cast; ring
    rw [hsplit, hcast_dot]
    have ha1 := abs_add_le ((M00 * M01 + M10 * M11) + (M00 * d01 + d00 * (M01 + d01)))
                  (M10 * d11 + d10 * (M11 + d11))
    have ha2 := abs_add_le (M00 * M01 + M10 * M11) (M00 * d01 + d00 * (M01 + d01))
    have ha3 := abs_add_le (M00 * d01) (d00 * (M01 + d01))
    have ha4 := abs_add_le (M10 * d11) (d10 * (M11 + d11))
    linarith
  have hdet : (p00 * p01 + p10 * p11) ^ 2 ≤
      (1 - p00 ^ 2 - p10 ^ 2) * (1 - p01 ^ 2 - p11 ^ 2) := by
    have hsq1 : (S ^ 2 * (p00 * p01 + p10 * p11)) ^ 2 ≤ (dotHi : ℝ) ^ 2 := by
      rw [← sq_abs (S ^ 2 * (p00 * p01 + p10 * p11))]
      exact pow_le_pow_left₀ (abs_nonneg _) hdot_bound 2
    have hdot_r : (dotHi : ℝ) ^ 2 ≤
        ((sMatSq : ℝ) - (n0Hi : ℝ)) * ((sMatSq : ℝ) - (n1Hi : ℝ)) := by
      have hsub0 : ((Nat.sub sMatSq n0Hi : Nat) : ℝ) = (sMatSq : ℝ) - (n0Hi : ℝ) := by
        rw [nat_sub_eq]; exact Nat.cast_sub hn0_le
      have hsub1 : ((Nat.sub sMatSq n1Hi : Nat) : ℝ) = (sMatSq : ℝ) - (n1Hi : ℝ) := by
        rw [nat_sub_eq]; exact Nat.cast_sub hn1_le
      have hr : ((Nat.mul dotHi dotHi : Nat) : ℝ) ≤
          ((Nat.mul (Nat.sub sMatSq n0Hi) (Nat.sub sMatSq n1Hi) : Nat) : ℝ) := by
        exact_mod_cast hdot_le
      rw [nat_mul_eq, nat_mul_eq, Nat.cast_mul, Nat.cast_mul, hsub0, hsub1] at hr
      nlinarith
    have hrem0 : (sMatSq : ℝ) - (n0Hi : ℝ) ≤ S ^ 2 * (1 - p00 ^ 2 - p10 ^ 2) := by
      rw [hSsq_eq]
      have heq : S ^ 2 * (1 - p00 ^ 2 - p10 ^ 2) =
          S ^ 2 - ((S * p00) ^ 2 + (S * p10) ^ 2) := by ring
      linarith
    have hrem1 : (sMatSq : ℝ) - (n1Hi : ℝ) ≤ S ^ 2 * (1 - p01 ^ 2 - p11 ^ 2) := by
      rw [hSsq_eq]
      have heq : S ^ 2 * (1 - p01 ^ 2 - p11 ^ 2) =
          S ^ 2 - ((S * p01) ^ 2 + (S * p11) ^ 2) := by ring
      linarith
    have hrem_mul : ((sMatSq : ℝ) - (n0Hi : ℝ)) * ((sMatSq : ℝ) - (n1Hi : ℝ)) ≤
        (S ^ 2 * (1 - p00 ^ 2 - p10 ^ 2)) * (S ^ 2 * (1 - p01 ^ 2 - p11 ^ 2)) := by
      refine mul_le_mul hrem0 hrem1 ?_ ?_
      · rw [hSsq_eq]; linarith
      · exact mul_nonneg (sq_nonneg S) (by linarith [hp1])
    have hS4_pos : 0 < S ^ 4 := by positivity
    have hS4_le : S ^ 4 * (p00 * p01 + p10 * p11) ^ 2 ≤
        S ^ 4 * ((1 - p00 ^ 2 - p10 ^ 2) * (1 - p01 ^ 2 - p11 ^ 2)) := by
      have hl : S ^ 4 * (p00 * p01 + p10 * p11) ^ 2 =
          (S ^ 2 * (p00 * p01 + p10 * p11)) ^ 2 := by ring
      have hr : S ^ 4 * ((1 - p00 ^ 2 - p10 ^ 2) * (1 - p01 ^ 2 - p11 ^ 2)) =
          (S ^ 2 * (1 - p00 ^ 2 - p10 ^ 2)) * (S ^ 2 * (1 - p01 ^ 2 - p11 ^ 2)) := by ring
      linarith
    exact le_of_mul_le_mul_left hS4_le hS4_pos
  exact matrix2_contraction_of_gram hp0 hp1 hdet u v

/-- Triangle inequality in `ℝ²` when adding bounded perturbation `(a, b)` to a vector of norm `≤ R`. -/
private lemma norm2_add_abs_le {x y a b R ra rb : ℝ}
    (hR : 0 ≤ R) (hra : 0 ≤ ra) (hrb : 0 ≤ rb)
    (hball : x ^ 2 + y ^ 2 ≤ R ^ 2) (ha : |a| ≤ ra) (hb : |b| ≤ rb) :
    (x + a) ^ 2 + (y + b) ^ 2 ≤ (R + ra + rb) ^ 2 := by
  have hx_abs : |x| ≤ R := by
    have h := sq_le_sq.mp (show x ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg y])
    rwa [abs_of_nonneg hR] at h
  have hy_abs : |y| ≤ R := by
    have h := sq_le_sq.mp (show y ^ 2 ≤ R ^ 2 by nlinarith [sq_nonneg x])
    rwa [abs_of_nonneg hR] at h
  have hxa : x * a ≤ |x| * |a| := le_trans (le_abs_self _) (by rw [abs_mul])
  have hyb : y * b ≤ |y| * |b| := le_trans (le_abs_self _) (by rw [abs_mul])
  have hxa_le : |x| * |a| ≤ R * ra := mul_le_mul hx_abs ha (abs_nonneg _) hR
  have hyb_le : |y| * |b| ≤ R * rb := mul_le_mul hy_abs hb (abs_nonneg _) hR
  have ha2 : a ^ 2 ≤ ra ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
  have hb2 : b ^ 2 ≤ rb ^ 2 := by rw [← sq_abs b]; exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  have hexp : (R + ra + rb) ^ 2 - ((x + a) ^ 2 + (y + b) ^ 2) =
      (R ^ 2 - (x ^ 2 + y ^ 2)) + 2 * (R * ra - x * a) + 2 * (R * rb - y * b) +
        (ra ^ 2 - a ^ 2) + (rb ^ 2 - b ^ 2) + 2 * ra * rb := by ring
  nlinarith

theorem checkMarchChunk_sound (m fuel yMid zMid errR expY expZ expE : Nat)
    (hm : 1 ≤ m) (hball : BallAt m yMid zMid errR)
    (hok : checkMarchChunk m fuel yMid zMid errR expY expZ expE = true) :
    BallAt (m + fuel) expY expZ expE ∧
      ∀ c : Nat, m < 2 * c → 2 * c ≤ m + fuel → ValidCenter c := by
  induction fuel generalizing m yMid zMid errR with
  | zero =>
      unfold checkMarchChunk at hok
      simp only [Bool.and_eq_true, Nat.beq_eq] at hok
      rcases hok with ⟨rfl, rfl, rfl⟩
      refine ⟨by simpa using hball, fun c h1 h2 => by omega⟩
  | succ rem ih =>
      unfold checkMarchChunk at hok
      set cond := Bool.and (Nat.ble yMid bMarch2)
        (Bool.and (Nat.ble zMid bMarch2) (checkMarchStepGram m))
      set ymIv : Nat × Nat := (Nat.sub bMarch2 yMid, yMid)
      set zmIv : Nat × Nat := (Nat.sub bMarch2 zMid, zMid)
      set csBar := coeffsRevSym bMarch m 12 ymIv zmIv
      set pair := evalHalfLinearSym bMarch csBar 12
      set nyIv := pair.1
      set nzIv := pair.2
      set nyMid := Nat.div (Nat.sub (Nat.add bMarch2 nyIv.2) nyIv.1) 2
      set nzMid := Nat.div (Nat.sub (Nat.add bMarch2 nzIv.2) nzIv.1) 2
      set dy := Nat.add (ivRadAt bMarch2 nyMid nyIv) 1
      set dz := Nat.add (ivRadAt bMarch2 nzMid nzIv) 9
      set errNext := Nat.add errR (Nat.add dy dz)
      set mNext := Nat.add m 1
      set treeOk : Bool :=
        if Nat.beq (Nat.mod mNext 2) 0 then
          checkCenterAt (Nat.div mNext 2) nyMid nzMid errNext
        else true
      change (if !cond then false else if !treeOk then false
        else checkMarchChunk mNext rem nyMid nzMid errNext expY expZ expE) = true at hok
      cases hcond : cond
      · rw [hcond] at hok; cases hok
      rw [hcond] at hok
      change (if !treeOk then false
        else checkMarchChunk mNext rem nyMid nzMid errNext expY expZ expE) = true at hok
      cases htree : treeOk
      · rw [htree] at hok; cases hok
      rw [htree] at hok
      change checkMarchChunk mNext rem nyMid nzMid errNext expY expZ expE = true at hok
      dsimp [cond] at hcond
      simp only [Bool.and_eq_true, Nat.ble_eq] at hcond
      obtain ⟨hym_le, hzm_le, hgram⟩ := hcond
      -- Prove BallAt mNext nyMid nzMid errNext:
      have hnext_ball : BallAt mNext nyMid nzMid errNext := by
        unfold BallAt at hball ⊢
        dsimp only at hball ⊢
        set S : ℝ := (sMarchNat : ℝ)
        have hS_pos : 0 < S := by dsimp [S, sMarchNat]; norm_num
        set c : ℝ := (m : ℝ) / 2
        have hc_next : ((mNext : Nat) : ℝ) / 2 = c + 1 / 2 := by
          dsimp [mNext, c]; push_cast; ring
        rw [hc_next]
        set yBar : ℝ := (((yMid : ℤ) - (bMarch : ℤ) : ℝ)) / S
        set zBar : ℝ := (((zMid : ℤ) - (bMarch : ℤ) : ℝ)) / S
        set δy : ℝ := besselDeriv 0 c - yBar
        set δz : ℝ := besselDeriv 1 c - zBar
        have hbMarch2_eq : bMarch2 = Nat.mul 2 bMarch := by decide
        have hymIv : IvEncloses bMarch S ymIv yBar := by
          have hSy : S * yBar = (((yMid : ℤ) - (bMarch : ℤ) : ℝ)) :=
            mul_div_cancel₀ _ (ne_of_gt hS_pos)
          have h1 : (((Nat.sub bMarch2 yMid : Nat) : ℤ) - (bMarch : ℤ)) =
              -((yMid : ℤ) - (bMarch : ℤ)) := by
            have hb : (bMarch2 : ℤ) = 2 * (bMarch : ℤ) := by decide
            rw [nat_sub_eq]; omega
          have h1r : (((Nat.sub bMarch2 yMid : Nat) : ℤ) - (bMarch : ℤ) : ℝ) =
              -(((yMid : ℤ) - (bMarch : ℤ) : ℝ)) := by exact_mod_cast h1
          unfold IvEncloses
          exact ⟨by dsimp only [ymIv]; rw [h1r]; linarith [hSy], by dsimp only [ymIv]; linarith [hSy]⟩
        have hzmIv : IvEncloses bMarch S zmIv zBar := by
          have hSz : S * zBar = (((zMid : ℤ) - (bMarch : ℤ) : ℝ)) :=
            mul_div_cancel₀ _ (ne_of_gt hS_pos)
          have h1 : (((Nat.sub bMarch2 zMid : Nat) : ℤ) - (bMarch : ℤ)) =
              -((zMid : ℤ) - (bMarch : ℤ)) := by
            have hb : (bMarch2 : ℤ) = 2 * (bMarch : ℤ) := by decide
            rw [nat_sub_eq]; omega
          have h1r : (((Nat.sub bMarch2 zMid : Nat) : ℤ) - (bMarch : ℤ) : ℝ) =
              -(((zMid : ℤ) - (bMarch : ℤ) : ℝ)) := by exact_mod_cast h1
          unfold IvEncloses
          exact ⟨by dsimp only [zmIv]; rw [h1r]; linarith [hSz], by dsimp only [zmIv]; linarith [hSz]⟩
        have hcsBar : List.Forall₂ (IvEncloses bMarch S) csBar
            (revCoeffs (realSeqCoeff m yBar zBar) 12) :=
          coeffsRevSym_encloses hm (by decide : 1 ≤ 12) hymIv hzmIv
        set T0 := fun u v => realHornerStep (1 / 2 : ℝ) (revCoeffs (realSeqCoeff m u v) 12)
        set T1 := fun u v =>
          realHornerStep (1 / 2 : ℝ) (realDerivRev 12 (revCoeffs (realSeqCoeff m u v) 12))
        obtain ⟨hnyIv, hnzIv⟩ :=
          evalHalfLinearSym_encloses 12 hcsBar (iv0 := nyIv) (iv1 := nzIv) rfl rfl
        change IvEncloses bMarch S nyIv (T0 yBar zBar) at hnyIv
        change IvEncloses bMarch S nzIv (T1 yBar zBar) at hnzIv
        have hry_mid : |S * T0 yBar zBar - (((nyMid : ℤ) - (bMarch : ℤ) : ℝ))| ≤
            (ivRadAt bMarch2 nyMid nyIv : ℝ) := by
          rw [hbMarch2_eq]; exact abs_sub_mid_le_ivRadAt nyMid hnyIv
        have hrz_mid : |S * T1 yBar zBar - (((nzMid : ℤ) - (bMarch : ℤ) : ℝ))| ≤
            (ivRadAt bMarch2 nzMid nzIv : ℝ) := by
          rw [hbMarch2_eq]; exact abs_sub_mid_le_ivRadAt nzMid hnzIv
        -- Taylor remainders for J0 and J0' at s = 1/2:
        have hT0_true : T0 (besselDeriv 0 c) (besselDeriv 1 c) =
            ∑ k ∈ Finset.range 13, (besselDeriv k c / (Nat.factorial k : ℝ)) * (1 / 2 : ℝ) ^ k := by
          dsimp [T0]
          rw [realHornerStep_revCoeffs]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [realSeqCoeff_eq_bessel_taylor hm k]
        have hT1_true : T1 (besselDeriv 0 c) (besselDeriv 1 c) =
            ∑ k ∈ Finset.range 12,
              (besselDeriv (1 + k) c / (Nat.factorial k : ℝ)) * (1 / 2 : ℝ) ^ k := by
          dsimp [T1]
          rw [realDerivRev_revCoeffs, realHornerStep_revCoeffs]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [realSeqCoeff_eq_bessel_taylor hm (k + 1)]
          have hf : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : Nat) : ℝ) * (Nat.factorial k : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          have hfk : (Nat.factorial k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
          have hk1 : ((k + 1 : Nat) : ℝ) ≠ 0 := by positivity
          rw [hf, show 1 + k = k + 1 by omega]
          field_simp [hfk, hk1]
          rfl
        have hrem0 : |S * (besselDeriv 0 (c + 1 / 2) - T0 (besselDeriv 0 c) (besselDeriv 1 c))| ≤ 1 := by
          rw [abs_mul, abs_of_pos hS_pos, hT0_true]
          have ht := abs_besselDeriv_sub_taylor_le 0 12 c (1 / 2)
          simp only [Nat.zero_add] at ht
          have hbound : S * (|(1 / 2 : ℝ)| ^ 13 / (Nat.factorial 13 : ℝ)) ≤ 1 := by
            dsimp [S, sMarchNat]; norm_num [Nat.factorial]
          exact le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt hS_pos)) hbound
        have hrem1 : |S * (besselDeriv 1 (c + 1 / 2) - T1 (besselDeriv 0 c) (besselDeriv 1 c))| ≤ 9 := by
          rw [abs_mul, abs_of_pos hS_pos, hT1_true]
          have ht := abs_besselDeriv_sub_taylor_le 1 11 c (1 / 2)
          have hbound : S * (|(1 / 2 : ℝ)| ^ 12 / (Nat.factorial 12 : ℝ)) ≤ 9 := by
            dsimp [S, sMarchNat]; norm_num [Nat.factorial]
          exact le_trans (mul_le_mul_of_nonneg_left ht (le_of_lt hS_pos)) hbound
        -- Decompose via linearity of (T0, T1):
        have hlin := realHorner_linear m 12 yBar zBar δy δz
        have hy_add : yBar + δy = besselDeriv 0 c := by dsimp [δy]; ring
        have hz_add : zBar + δz = besselDeriv 1 c := by dsimp [δz]; ring
        have hlin0 : T0 (yBar + δy) (zBar + δz) = T0 yBar zBar + T0 1 0 * δy + T0 0 1 * δz := hlin.1
        rw [hy_add, hz_add] at hlin0
        have hlin1 : T1 (yBar + δy) (zBar + δz) = T1 yBar zBar + T1 1 0 * δy + T1 0 1 * δz := hlin.2 (by decide)
        rw [hy_add, hz_add] at hlin1
        have hgram_step := checkMarchStepGram_sound hm hgram (S * δy) (S * δz)
        have hball_delta : (S * δy) ^ 2 + (S * δz) ^ 2 ≤ (errR : ℝ) ^ 2 := by
          have heqy : S * δy = S * besselDeriv 0 c - (((yMid : ℤ) - (bMarch : ℤ) : ℝ)) := by
            dsimp [δy, yBar]; field_simp [ne_of_gt hS_pos]
          have heqz : S * δz = S * besselDeriv 1 c - (((zMid : ℤ) - (bMarch : ℤ) : ℝ)) := by
            dsimp [δz, zBar]; field_simp [ne_of_gt hS_pos]
          rw [heqy, heqz]; exact hball
        have hrot_le : (T0 1 0 * (S * δy) + T0 0 1 * (S * δz)) ^ 2 +
            (T1 1 0 * (S * δy) + T1 0 1 * (S * δz)) ^ 2 ≤ (errR : ℝ) ^ 2 :=
          le_trans hgram_step hball_delta
        set ay : ℝ := (S * T0 yBar zBar - (((nyMid : ℤ) - (bMarch : ℤ) : ℝ))) +
          S * (besselDeriv 0 (c + 1 / 2) - T0 (besselDeriv 0 c) (besselDeriv 1 c))
        set az : ℝ := (S * T1 yBar zBar - (((nzMid : ℤ) - (bMarch : ℤ) : ℝ))) +
          S * (besselDeriv 1 (c + 1 / 2) - T1 (besselDeriv 0 c) (besselDeriv 1 c))
        have hay : |ay| ≤ (dy : ℝ) := by
          have ha := abs_add_le (S * T0 yBar zBar - (((nyMid : ℤ) - (bMarch : ℤ) : ℝ)))
            (S * (besselDeriv 0 (c + 1 / 2) - T0 (besselDeriv 0 c) (besselDeriv 1 c)))
          have hdy_cast : (dy : ℝ) = (ivRadAt bMarch2 nyMid nyIv : ℝ) + 1 := by
            dsimp [dy]; push_cast; ring
          linarith
        have haz : |az| ≤ (dz : ℝ) := by
          have ha := abs_add_le (S * T1 yBar zBar - (((nzMid : ℤ) - (bMarch : ℤ) : ℝ)))
            (S * (besselDeriv 1 (c + 1 / 2) - T1 (besselDeriv 0 c) (besselDeriv 1 c)))
          have hdz_cast : (dz : ℝ) = (ivRadAt bMarch2 nzMid nzIv : ℝ) + 9 := by
            dsimp [dz]; push_cast; ring
          linarith
        have hdecomp_y : S * besselDeriv 0 (c + 1 / 2) - (((nyMid : ℤ) - (bMarch : ℤ) : ℝ)) =
            (T0 1 0 * (S * δy) + T0 0 1 * (S * δz)) + ay := by
          dsimp [ay]; rw [hlin0]; ring
        have hdecomp_z : S * besselDeriv 1 (c + 1 / 2) - (((nzMid : ℤ) - (bMarch : ℤ) : ℝ)) =
            (T1 1 0 * (S * δy) + T1 0 1 * (S * δz)) + az := by
          dsimp [az]; rw [hlin1]; ring
        rw [hdecomp_y, hdecomp_z]
        have herr_cast : (errNext : ℝ) = (errR : ℝ) + (dy : ℝ) + (dz : ℝ) := by
          dsimp [errNext]; push_cast; ring
        rw [herr_cast]
        exact norm2_add_abs_le (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          hrot_le hay haz
      have hih := ih mNext nyMid nzMid errNext (by dsimp [mNext]; omega) hnext_ball hok
      have hidx : mNext + rem = m + (rem + 1) := by dsimp [mNext]; omega
      rw [hidx] at hih
      refine ⟨hih.1, fun c hc1 hc2 => ?_⟩
      by_cases hnow : 2 * c = mNext
      · dsimp only [treeOk] at htree
        have hmod : Nat.beq (Nat.mod mNext 2) 0 = true := by
          rw [nat_mod_eq, ← hnow, Nat.mul_mod_right]; rfl
        have hdiv : Nat.div mNext 2 = c := by
          rw [nat_div_eq, ← hnow]; exact Nat.mul_div_right c (by decide)
        have htree' : checkCenterAt c nyMid nzMid errNext = true := by
          rw [hmod, hdiv] at htree
          exact htree
        have hball_c : BallAt (2 * c) nyMid nzMid errNext := by rwa [hnow]
        exact checkCenterAt_sound hball_c htree'
      · exact hih.2 c (by dsimp [mNext]; omega) hc2

/-! ### Initial Error Ball at `c = 1` (`m = 2`) -/

def initY0 : Nat := 72071055537990620
def initZ0 : Nat := 72049852586154557
def initE0 : Nat := 1

lemma ballAt_two_init : BallAt 2 initY0 initZ0 initE0 := by
  unfold BallAt
  dsimp [initY0, initZ0, initE0, sMarchNat, bMarch]
  rw [show (2 : ℝ) / 2 = 1 by norm_num]
  have hj0 := alternating_tail_bounds (t := j0Term 1) (L := besselJ0 1) 10
    (j0Term_nonneg (by norm_num))
    (fun k hk => j0Term_succ_le (by
      have hk1 : (11 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
      nlinarith))
    (tendsto_j0_partial_sums 1)
  have hj1 := alternating_tail_bounds (t := j1Term 1) (L := besselJ1 1) 10
    (j1Term_nonneg (by norm_num))
    (fun k hk => j1Term_succ_le (by norm_num) (by
      have hk1 : (11 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
      have hk2 : (12 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.add_le_add_right hk 2
      nlinarith))
    (tendsto_j1_partial_sums 1)
  have hp10 : (-1 : ℝ) ^ 10 = 1 := by norm_num
  rw [hp10, one_mul] at hj0 hj1
  change 0 ≤ besselDeriv 0 1 - _ ∧ besselDeriv 0 1 - _ ≤ _ at hj0
  have hj1_def : besselJ1 1 = -besselDeriv 1 1 := rfl
  rw [hj1_def] at hj1
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, j0Term, j1Term,
    Nat.factorial] at hj0 hj1
  norm_num at hj0 hj1 ⊢
  nlinarith [hj0.1, hj0.2, hj1.1, hj1.2]

theorem validCenter_one : ValidCenter 1 :=
  checkCenterAt_sound ballAt_two_init (by decide +kernel)

/-! ### Dyadic Grid Taylor Evaluator on `[0, 512]` -/

inductive TaylorTree where
  | leaf (csRev : List (Nat × Nat))
  | node (l r : TaylorTree)

def lookupTaylor : Nat → TaylorTree → Nat → List (Nat × Nat)
  | _, .leaf cs, _ => cs
  | half, .node l r, idx =>
      if Nat.ble half idx then lookupTaylor (Nat.div half 2) r (Nat.sub idx half)
      else lookupTaylor (Nat.div half 2) l idx

def cs0RevEv : List (Nat × Nat) := [
  (288230376151711744, 288230376151711744),
  (288230376181537906, 288230376121885583),
  (288230376151711744, 288230376151711744),
  (288230375077969920, 288230377225453568),
  (288230376151711744, 288230376151711744),
  (288230393331580928, 288230358971842560),
  (288230376151711744, 288230376151711744),
  (288230307432235008, 288230444871188480)
]

def CenterTree.hasDepth : Nat → CenterTree → Bool
  | 0, .leaf _ _ _ _ => true
  | 0, .node _ _ => false
  | _ + 1, .leaf _ _ _ _ => false
  | d + 1, .node l r => Bool.and (CenterTree.hasDepth d l) (CenterTree.hasDepth d r)

theorem besselCenterTree_hasDepth : CenterTree.hasDepth 11 besselCenterTree = true := by
  decide +kernel

def buildTaylorRange (cMin cMax : Nat) : Nat → Nat → CenterTree → TaylorTree
  | _, base, .leaf yNeg yPos zNeg zPos =>
      if Bool.and (Nat.ble cMin base) (Bool.and (Nat.ble base cMax) (Nat.ble base 1523)) then
        if Nat.beq base 0 then .leaf cs0RevEv
        else .leaf (coeffsRevSym bEv (Nat.mul 2 base) 7 (yNeg, yPos) (zNeg, zPos))
      else .leaf []
  | half, base, .node l r =>
      let h2 := Nat.div half 2
      .node (buildTaylorRange cMin cMax h2 base l)
            (buildTaylorRange cMin cMax h2 (Nat.add base half) r)

def evalJ0Tree (tree : TaylorTree) (arg : Nat) : Nat × Nat :=
  if Nat.beq arg 0 then (Nat.sub bEv sValNat, Nat.add bEv sValNat)
  else
    let center := Nat.div (Nat.add arg 2097152) 4194304
    if !(Nat.ble center 1523) then (Nat.add bEv sValNat, Nat.add bEv sValNat)
    else
      let csRev := lookupTaylor 1024 tree center
      match csRev with
      | [] => (Nat.add bEv sValNat, Nat.add bEv sValNat)
      | _ :: _ =>
          let cArg := Nat.mul center 4194304
          let stepNeg := Nat.ble arg cArg
          let stepMag := if stepNeg then Nat.sub cArg arg else Nat.sub arg cArg
          if !(Nat.ble stepMag 2097152) then (Nat.add bEv sValNat, Nat.add bEv sValNat)
          else
            let raw := hornerSignedStep bEv stepNeg stepMag 4194304 csRev
            ivDivNat bEv (ivWiden raw 6658) 4096

private lemma cs0RevEv_encloses :
    List.Forall₂ (IvEncloses bEv (sEvNat : ℝ)) cs0RevEv
      (revCoeffs (fun k => besselDeriv k 0 / (Nat.factorial k : ℝ)) 7) := by
  have he0 := besselDeriv_even_zero_div_fac 0
  have he1 := besselDeriv_even_zero_div_fac 1
  have he2 := besselDeriv_even_zero_div_fac 2
  have he3 := besselDeriv_even_zero_div_fac 3
  have ho0 := besselDeriv_odd_zero 0
  have ho1 := besselDeriv_odd_zero 1
  have ho2 := besselDeriv_odd_zero 2
  have ho3 := besselDeriv_odd_zero 3
  dsimp only [cs0RevEv, revCoeffs]
  simp only [Nat.mul_zero, Nat.zero_add, show 2 * 1 = 2 by rfl, show 2 * 1 + 1 = 3 by rfl,
    show 2 * 2 = 4 by rfl, show 2 * 2 + 1 = 5 by rfl, show 2 * 3 = 6 by rfl,
    show 2 * 3 + 1 = 7 by rfl] at he0 he1 he2 he3 ho0 ho1 ho2 ho3
  refine List.Forall₂.cons (by rw [ho3]; unfold IvEncloses bEv sEvNat; norm_num) ?_
  refine List.Forall₂.cons (by rw [he3]; unfold IvEncloses bEv sEvNat; norm_num [Nat.factorial]) ?_
  refine List.Forall₂.cons (by rw [ho2]; unfold IvEncloses bEv sEvNat; norm_num) ?_
  refine List.Forall₂.cons (by rw [he2]; unfold IvEncloses bEv sEvNat; norm_num [Nat.factorial]) ?_
  refine List.Forall₂.cons (by rw [ho1]; unfold IvEncloses bEv sEvNat; norm_num) ?_
  refine List.Forall₂.cons (by rw [he1]; unfold IvEncloses bEv sEvNat; norm_num [Nat.factorial]) ?_
  refine List.Forall₂.cons (by rw [ho0]; unfold IvEncloses bEv sEvNat; norm_num) ?_
  refine List.Forall₂.cons (by rw [he0]; unfold IvEncloses bEv sEvNat; norm_num [Nat.factorial])
    List.Forall₂.nil

private lemma lookupTaylor_buildTaylorRange (cMin cMax d base idx : Nat) (ct : CenterTree)
    (hd : CenterTree.hasDepth d ct = true) (hidx : idx < 2 ^ d) :
    lookupTaylor (2 ^ d / 2) (buildTaylorRange cMin cMax (2 ^ d / 2) base ct) idx =
      if Bool.and (Nat.ble cMin (base + idx))
          (Bool.and (Nat.ble (base + idx) cMax) (Nat.ble (base + idx) 1523)) then
        if Nat.beq (base + idx) 0 then cs0RevEv
        else
          let (t0, t1) := lookupCenter (2 ^ d / 2) ct idx
          coeffsRevSym bEv (Nat.mul 2 (base + idx)) 7 t0 t1
      else [] := by
  induction d generalizing base idx ct with
  | zero =>
      cases ct with
      | node _ _ => simp [CenterTree.hasDepth] at hd
      | leaf a b c e =>
          have hi0 : idx = 0 := by omega
          subst hi0
          rw [Nat.add_zero]
          unfold buildTaylorRange lookupCenter
          split_ifs <;> rfl
  | succ d' ih =>
      cases ct with
      | leaf _ _ _ _ => simp [CenterTree.hasDepth] at hd
      | node l r =>
          simp only [CenterTree.hasDepth, Bool.and_eq_true] at hd
          have hpow : 2 ^ (d' + 1) / 2 = 2 ^ d' := by
            rw [pow_succ]; exact Nat.mul_div_cancel _ (by decide)
          have hpow2 : Nat.div (2 ^ d') 2 = 2 ^ d' / 2 := rfl
          rw [hpow]
          unfold buildTaylorRange lookupTaylor lookupCenter
          rw [hpow2]
          by_cases hle : Nat.ble (2 ^ d') idx
          · simp only [hle, ↓reduceIte]
            have hge : 2 ^ d' ≤ idx := Nat.le_of_ble_eq_true hle
            have hlt : Nat.sub idx (2 ^ d') < 2 ^ d' := by
              have h2 : 2 ^ (d' + 1) = 2 ^ d' + 2 ^ d' := by rw [pow_succ]; omega
              rw [nat_sub_eq]; omega
            rw [ih (Nat.add base (2 ^ d')) (Nat.sub idx (2 ^ d')) r hd.2 hlt]
            have hsum : Nat.add base (2 ^ d') + Nat.sub idx (2 ^ d') = base + idx := by
              simp only [nat_add_eq, nat_sub_eq]; omega
            rw [hsum]
          · simp only [hle, Bool.false_eq_true, ↓reduceIte]
            have hlt : idx < 2 ^ d' := by
              have hnot : ¬ (2 ^ d' ≤ idx) := fun h => hle (Nat.ble_eq.mpr h)
              omega
            exact ih base idx l hd.1 hlt

private lemma evalJ0Tree_encloses_of_tree (ct : CenterTree)
    (hdepth : CenterTree.hasDepth 11 ct = true) (cMin cMax : Nat)
    (hcenters : ∀ c : Nat, 1 ≤ c → c ≤ 1523 →
      let (t0, t1) := lookupCenter 1024 ct c
      IvEncloses bEv (sEvNat : ℝ) t0 (besselDeriv 0 (c : ℝ)) ∧
        IvEncloses bEv (sEvNat : ℝ) t1 (besselDeriv 1 (c : ℝ))) (arg : Nat) :
    IvEncloses bEv (sValNat : ℝ)
      (evalJ0Tree (buildTaylorRange cMin cMax 1024 0 ct) arg)
      (besselJ0 ((arg : ℝ) / 4194304)) := by
  have hfallback : ∀ x : ℝ,
      IvEncloses bEv (sValNat : ℝ) (Nat.add bEv sValNat, Nat.add bEv sValNat) (besselJ0 x) := by
    intro x
    have hab := abs_le.mp (abs_besselJ0_le_one x)
    unfold IvEncloses
    simp only [nat_add_eq]
    dsimp [bEv, sValNat]
    norm_num
    exact ⟨by linarith [hab.1], by linarith [hab.2]⟩
  unfold evalJ0Tree
  by_cases harg0 : Nat.beq arg 0
  · simp only [harg0, ↓reduceIte]
    have ha0 : arg = 0 := Nat.eq_of_beq_eq_true harg0
    subst ha0
    simp only [Nat.cast_zero, zero_div, besselJ0_zero]
    unfold IvEncloses; simp only [nat_sub_eq, nat_add_eq]; dsimp [bEv, sValNat]; norm_num
  · simp only [harg0, Bool.false_eq_true, ↓reduceIte]
    set center := Nat.div (Nat.add arg 2097152) 4194304
    by_cases hc_hi : !(Nat.ble center 1523)
    · simp only [hc_hi, ↓reduceIte]; exact hfallback _
    · simp only [hc_hi, Bool.false_eq_true, ↓reduceIte]
      have hcle : center ≤ 1523 := by
        cases h : Nat.ble center 1523
        · simp [h] at hc_hi
        · exact Nat.le_of_ble_eq_true h
      have h1024 : (1024 : Nat) = 2 ^ 11 / 2 := by decide
      have hlt2048 : center < 2 ^ 11 := by omega
      have hlook := lookupTaylor_buildTaylorRange cMin cMax 11 0 center ct
        hdepth hlt2048
      rw [← h1024, Nat.zero_add] at hlook
      set csRev := lookupTaylor 1024 (buildTaylorRange cMin cMax 1024 0 ct) center
      have hcs_def : csRev = _ := hlook
      cases hcs_match : csRev with
      | nil => exact hfallback _
      | cons hd tl =>
          simp only
          set cArg := Nat.mul center 4194304
          set stepNeg := Nat.ble arg cArg
          set stepMag := if stepNeg then Nat.sub cArg arg else Nat.sub arg cArg
          by_cases hmag : !(Nat.ble stepMag 2097152)
          · simp only [hmag, ↓reduceIte]; exact hfallback _
          · simp only [hmag, Bool.false_eq_true, ↓reduceIte]
            have hmag_le : stepMag ≤ 2097152 := by
              cases h : Nat.ble stepMag 2097152
              · simp [h] at hmag
              · exact Nat.le_of_ble_eq_true h
            have hcs_encl : List.Forall₂ (IvEncloses bEv (sEvNat : ℝ)) (hd :: tl)
                (revCoeffs (fun k => besselDeriv k (center : ℝ) / (Nat.factorial k : ℝ)) 7) := by
              rw [← hcs_match, hcs_def]
              split_ifs with hrange hc0
              · have hc_eq0 : center = 0 := Nat.eq_of_beq_eq_true hc0
                rw [hc_eq0]; simpa using cs0RevEv_encloses
              · have hc_pos : 1 ≤ center := by
                  cases h : Nat.beq center 0
                  · have hne : center ≠ 0 := fun h0 => by rw [h0] at h; cases h
                    omega
                  · exact absurd h hc0
                have hvc := hcenters center hc_pos hcle
                dsimp only at hvc
                rw [h1024] at hvc
                have hseq := coeffsRevSym_encloses
                  (show 1 ≤ Nat.mul 2 center by change 1 ≤ 2 * center; omega)
                  (by decide : 1 ≤ 7) hvc.1 hvc.2
                have hc_half : ((Nat.mul 2 center : Nat) : ℝ) / 2 = (center : ℝ) := by
                  change ((2 * center : Nat) : ℝ) / 2 = _; push_cast; ring
                have hfun : realSeqCoeff (Nat.mul 2 center)
                    (besselDeriv 0 (center : ℝ)) (besselDeriv 1 (center : ℝ)) =
                    fun k => besselDeriv k (center : ℝ) / (Nat.factorial k : ℝ) := by
                  ext k
                  have h := realSeqCoeff_eq_bessel_taylor
                    (show 1 ≤ Nat.mul 2 center by change 1 ≤ 2 * center; omega) k
                  dsimp only at h
                  rwa [hc_half] at h
                rwa [hfun] at hseq
              · exfalso
                rw [hcs_match] at hcs_def
                simp [hrange] at hcs_def
            set s : ℝ := (if stepNeg then (-1 : ℝ) else 1) * (stepMag : ℝ) / (4194304 : ℝ)
            have hs_eq : (arg : ℝ) / 4194304 = (center : ℝ) + s := by
              have hsm : ((stepMag : Nat) : ℝ) * (if stepNeg then (-1 : ℝ) else 1) =
                  (arg : ℝ) - (center : ℝ) * 4194304 := by
                by_cases hle : arg ≤ cArg
                · have hble : stepNeg = true := Nat.ble_eq.mpr hle
                  have hmag_eq : stepMag = cArg - arg := by
                    simp only [stepMag, hble, ↓reduceIte, nat_sub_eq]
                  rw [hmag_eq, hble]
                  simp only [↓reduceIte, Nat.cast_sub hle]
                  dsimp [cArg]; push_cast; ring
                · have hble : stepNeg = false :=
                    Bool.eq_false_iff.mpr fun h => hle (Nat.le_of_ble_eq_true h)
                  have hgt_n : cArg ≤ arg := by omega
                  have hmag_eq : stepMag = arg - cArg := by
                    simp only [stepMag, hble, Bool.false_eq_true, ↓reduceIte, nat_sub_eq]
                  rw [hmag_eq, hble]
                  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_sub hgt_n]
                  dsimp [cArg]; push_cast; ring
              dsimp [s]
              linarith
            have hs_abs : |s| ≤ 1 / 2 := by
              dsimp [s]
              rw [abs_div, abs_mul]
              have h1 : |if stepNeg then (-1 : ℝ) else 1| = 1 := by cases stepNeg <;> norm_num
              have h2 : |(4194304 : ℝ)| = 4194304 := by norm_num
              have h3 : |(stepMag : ℝ)| ≤ 2097152 := by
                rw [abs_of_nonneg (Nat.cast_nonneg _)]; exact_mod_cast hmag_le
              rw [h1, one_mul, h2]; linarith
            have hpoly := hornerSignedStep_encloses stepNeg stepMag (by decide : 1 ≤ 4194304) hcs_encl
            dsimp only at hpoly
            rw [realHornerStep_revCoeffs] at hpoly
            set polyVal : ℝ :=
              ∑ j ∈ Finset.range 8,
                (besselDeriv j (center : ℝ) / (Nat.factorial j : ℝ)) * s ^ j
            have hrem : (sEvNat : ℝ) * |besselJ0 ((center : ℝ) + s) - polyVal| ≤ 6658 := by
              have ht := abs_besselDeriv_sub_taylor_le 0 7 (center : ℝ) s
              simp only [Nat.zero_add] at ht
              have hs8 : |s| ^ 8 ≤ (1 / 2 : ℝ) ^ 8 :=
                pow_le_pow_left₀ (abs_nonneg s) hs_abs 8
              have hnum : (sEvNat : ℝ) * ((1 / 2 : ℝ) ^ 8 / (Nat.factorial 8 : ℝ)) ≤ 6658 := by
                dsimp [sEvNat]; norm_num [Nat.factorial]
              have ht2 : |besselJ0 ((center : ℝ) + s) - polyVal| ≤
                  (1 / 2 : ℝ) ^ 8 / (Nat.factorial 8 : ℝ) := by
                unfold besselJ0
                exact le_trans ht (div_le_div_of_nonneg_right hs8 (by positivity))
              exact le_trans (mul_le_mul_of_nonneg_left ht2 (by positivity)) hnum
            have hpoly' : IvEncloses bEv (sEvNat : ℝ)
                (hornerSignedStep bEv stepNeg stepMag 4194304 (hd :: tl)) polyVal := hpoly
            have hwid := ivEncloses_widen (by positivity) hpoly' hrem
            have hsum_eq : polyVal + (besselJ0 ((center : ℝ) + s) - polyVal) =
                besselJ0 ((arg : ℝ) / 4194304) := by
              rw [hs_eq]; ring
            rw [hsum_eq] at hwid
            have hS_scale : (sEvNat : ℝ) = (sValNat : ℝ) * (4096 : ℝ) := by
              dsimp [sEvNat, sValNat]; norm_num
            rw [hS_scale] at hwid
            have hresc := ivEncloses_rescale (by decide : 1 ≤ 4096) (le_refl bEv) hwid
            simpa [nat_sub_eq, nat_add_eq] using hresc

lemma evalJ0Tree_encloses (cMin cMax : Nat)
    (hcenters : ∀ c : Nat, 1 ≤ c → c ≤ 1523 → ValidCenter c) (arg : Nat) :
    IvEncloses bEv (sValNat : ℝ)
      (evalJ0Tree (buildTaylorRange cMin cMax 1024 0 besselCenterTree) arg)
      (besselJ0 ((arg : ℝ) / 4194304)) :=
  evalJ0Tree_encloses_of_tree besselCenterTree besselCenterTree_hasDepth cMin cMax hcenters arg

/-! ### Exact 20-Pair Spectral Sum `coupledSpindleRwList`, Dyadic Bands, and `[512, ∞)` Tail -/

def coupledSpindlePairSpec : List (Int × Int × Int) := [
  (144, 0, 59310220), (216, -24, -5937424), (216, 24, -1628613),
  (288, -48, 7089077), (288, 48, -33276406), (360, -24, -5453725),
  (360, 24, -29374583), (432, 0, -15490082), (504, -72, 543480),
  (504, 72, -12081697), (576, -48, 16519264), (576, 0, 21514863),
  (576, 48, 4374297), (648, -72, 26513639), (648, 72, -20412987),
  (720, -96, -31890592), (720, 0, 17504864), (720, 96, 8939671),
  (864, -48, 7750731), (864, 48, -12150465)
]

def pairRadius (A B : Int) : ℝ :=
  Real.sqrt (((A : ℝ) + (B : ℝ) * Real.sqrt 33) / 144)

def coupledSpindleRwList : List (ℝ × ℝ) :=
  coupledSpindlePairSpec.map fun (A, B, w) => (pairRadius A B, (w : ℝ))

def radiiDataNat : List (Bool × Nat × Nat × Nat) := [
  (false, 59310220, 4294967296, 4294967297),
  (true, 5937424, 3163653470, 3163653471),
  (true, 1628613, 6732869294, 6732869295),
  (false, 7089077, 1253260745, 1253260746),
  (true, 33276406, 8498018227, 8498018228),
  (true, 5453725, 5334364756, 5334364757),
  (true, 29374583, 7986130039, 7986130040),
  (true, 15490082, 7439101573, 7439101574),
  (false, 543480, 3402846717, 3402846718),
  (true, 12081697, 10841948290, 10841948291),
  (false, 16519264, 6201947326, 6201947327),
  (false, 21514863, 8589934592, 8589934593),
  (false, 4374297, 10445563744, 10445563745),
  (false, 26513639, 5479608549, 5479608550),
  (true, 20412987, 11661671698, 11661671699),
  (true, 31890592, 4646296273, 4646296274),
  (false, 17504864, 9603838834, 9603838835),
  (false, 8939671, 12762420290, 12762420291),
  (false, 7750731, 8680877766, 8680877767),
  (true, 12150465, 12083182117, 12083182118)
]

def tailWitnessNat : List Nat := [
  2621169, 305740, 57489, 579984, 1045499, 216273, 952028, 520164, 26987, 336064,
  607538, 672342, 123964, 1037386, 547486, 1355049, 517349, 229195, 240941, 320148
]

def upperNegHTree (tree : TaylorTree) (tNum : Nat) : Nat :=
  (radiiDataNat.foldl (fun acc (wNeg, wMag, lo, hi) =>
    let arg := Nat.div (Nat.mul tNum lo) 1048576
    let diff := Nat.sub (Nat.mul tNum hi) (Nat.mul arg 1048576)
    let errNat := Nat.div (Nat.add diff 262143) 262144
    let jiv := ivWiden (evalJ0Tree tree arg) errNat
    let signed := if wNeg then ivNeg jiv else jiv
    ivAdd bEv acc (ivMulNat bEv signed wMag)) (bEv, bEv)).1

def targetUpperNegH : Nat := 288493783241195520

def checkNatTreeWith (evalFn : Nat → Nat) : NatTree → Nat → Nat → Option (Nat × Nat)
  | .leaf nxtNat, prevNat, prevHi =>
      if !(Nat.ble (Nat.add prevNat 1) nxtNat) then none
      else
        let nxtHi := evalFn nxtNat
        let hi := if Nat.ble prevHi nxtHi then nxtHi else prevHi
        let dt := Nat.sub nxtNat prevNat
        let curvLoss :=
          Nat.div (Nat.add 16777215 (Nat.mul 18502242848958402 (Nat.mul dt dt))) 16777216
        if !(Nat.ble (Nat.add hi curvLoss) targetUpperNegH) then none
        else some (nxtNat, nxtHi)
  | .node l r, prevNat, prevHi =>
      match checkNatTreeWith evalFn l prevNat prevHi with
      | none => none
      | some (midNat, midHi) => checkNatTreeWith evalFn r midNat midHi

def checkNatTree (tree : TaylorTree) : NatTree → Nat → Nat → Option (Nat × Nat) :=
  checkNatTreeWith (upperNegHTree tree)

def checkFreqBandWith (ct : CenterTree) (cMin cMax startT endT : Nat) (grid : NatTree) : Bool :=
  let tree := buildTaylorRange cMin cMax 1024 0 ct
  match checkNatTreeWith (upperNegHTree tree) grid startT (upperNegHTree tree startT) with
  | none => false
  | some (finT, _) => Nat.beq finT endT

def checkFreqBand (cMin cMax startT endT : Nat) (grid : NatTree) : Bool :=
  checkFreqBandWith besselCenterTree cMin cMax startT endT grid

private lemma sqrt33_enclosure :
    (5744562646538028 : ℝ) / 1000000000000000 ≤ Real.sqrt 33 ∧
      Real.sqrt 33 ≤ (5744562646538029 : ℝ) / 1000000000000000 := by
  constructor
  · rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  · rw [Real.sqrt_le_left (by norm_num)]
    norm_num

private def sq33Lo : Int := 5744562646538028
private def sq33Hi : Int := 5744562646538029
private def sq33Den : Int := 1000000000000000

def checkSinglePairSpec (spec : Int × Int × Int) (rad : Bool × Nat × Nat × Nat) (ei : Nat) :
    Bool :=
  let (A, B, w) := spec
  let (wNeg, wMag, rLo, rHi) := rad
  let wExp : Int := if wNeg then -Int.ofNat wMag else Int.ofNat wMag
  let numLo : Int := A * sq33Den + B * (if B < 0 then sq33Hi else sq33Lo)
  let numHi : Int := A * sq33Den + B * (if B < 0 then sq33Lo else sq33Hi)
  let pow64 : Int := Int.ofNat (2 ^ 64)
  let rLoI : Int := Int.ofNat rLo
  let rHiI : Int := Int.ofNat rHi
  let wMagI : Int := Int.ofNat wMag
  let eiI : Int := Int.ofNat ei
  decide (w == wExp ∧ 1 ≤ rLo ∧ rLo ≤ rHi ∧ 1 ≤ ei ∧ 1 ≤ numLo ∧
    144 * sq33Den * (rLoI * rLoI) ≤ pow64 * numLo ∧
    pow64 * numHi ≤ 144 * sq33Den * (rHiI * rHiI) ∧
    144 * sq33Den ≤ 262144 * numLo ∧
    144 * sq33Den * (wMagI ^ 4) ≤ 262144 * (eiI ^ 4) * numLo)

def checkAllPairsAndTail : Bool :=
  let rec loop : List (Int × Int × Int) → List (Bool × Nat × Nat × Nat) → List Nat →
      Int → Nat → Bool
    | [], [], [], curvAcc, tailAcc =>
        decide (2 * curvAcc * Int.ofNat sValNat ≤
          (18502242848958402 : Int) * 288 * sq33Den ∧ tailAcc ≤ 15700286)
    | s :: ss, r :: rs, e :: es, curvAcc, tailAcc =>
        let (A, B, _) := s
        let (_, wMag, _, _) := r
        let numHi : Int := A * sq33Den + B * (if B < 0 then sq33Lo else sq33Hi)
        Bool.and (checkSinglePairSpec s r e)
          (loop ss rs es (curvAcc + Int.ofNat wMag * numHi) (Nat.add tailAcc e))
    | _, _, _, _, _ => false
  loop coupledSpindlePairSpec radiiDataNat tailWitnessNat 0 0

theorem checkAllPairsAndTail_eq_true : checkAllPairsAndTail = true := by decide +kernel

private lemma abs_besselJ0_sub_le (x y : ℝ) : |besselJ0 y - besselJ0 x| ≤ |y - x| := by
  have h := abs_besselDeriv_sub_taylor_le 0 0 x (y - x)
  have hxy : x + (y - x) = y := by ring
  rw [hxy] at h
  simpa [besselJ0, Nat.factorial] using h

private lemma singlePairSpec_props {spec : Int × Int × Int} {rad : Bool × Nat × Nat × Nat}
    {ei : Nat} (hok : checkSinglePairSpec spec rad ei = true) :
    let (A, B, w) := spec
    let (wNeg, wMag, rLo, rHi) := rad
    let r := pairRadius A B
    let numHi : Int := A * sq33Den + B * (if B < 0 then sq33Lo else sq33Hi)
    (w : ℝ) = (if wNeg then -(wMag : ℝ) else (wMag : ℝ)) ∧
      rLo ≤ rHi ∧
      0 ≤ r ∧
      144 * r ^ 2 ≤ (numHi : ℝ) / (sq33Den : ℝ) ∧
      (rLo : ℝ) ≤ (4294967296 : ℝ) * r ∧
      (4294967296 : ℝ) * r ≤ (rHi : ℝ) ∧
      (∀ t : ℝ, 512 ≤ t → |(w : ℝ) * besselJ0 (r * t)| ≤ (ei : ℝ)) := by
  rcases spec with ⟨A, B, w⟩
  rcases rad with ⟨wNeg, wMag, rLo, rHi⟩
  unfold checkSinglePairSpec at hok
  rw [decide_eq_true_iff] at hok
  obtain ⟨hw_beq, hrlo1, hrlo_hi, hei1, hnumLo1, hlo_sq, hhi_sq, h512_1, htail4⟩ := hok
  have hw_eq : w = (if wNeg then -Int.ofNat wMag else Int.ofNat wMag) := eq_of_beq hw_beq
  dsimp only
  set r := pairRadius A B
  set numLo : Int := A * sq33Den + B * (if B < 0 then sq33Hi else sq33Lo)
  set numHi : Int := A * sq33Den + B * (if B < 0 then sq33Lo else sq33Hi)
  have hsq33 := sqrt33_enclosure
  have hden_pos : (0 : ℝ) < (sq33Den : ℝ) := by dsimp [sq33Den]; norm_num
  have hAB_bounds :
      (numLo : ℝ) / (sq33Den : ℝ) ≤ (A : ℝ) + (B : ℝ) * Real.sqrt 33 ∧
        (A : ℝ) + (B : ℝ) * Real.sqrt 33 ≤ (numHi : ℝ) / (sq33Den : ℝ) := by
    have hsqLo : (sq33Lo : ℝ) / (sq33Den : ℝ) ≤ Real.sqrt 33 := hsq33.1
    have hsqHi : Real.sqrt 33 ≤ (sq33Hi : ℝ) / (sq33Den : ℝ) := hsq33.2
    by_cases hB : B < 0
    · have hBr : (B : ℝ) ≤ 0 := by exact_mod_cast le_of_lt hB
      dsimp [numLo, numHi]; simp only [hB, ↓reduceIte]
      push_cast
      have hm1 := mul_le_mul_of_nonpos_left hsqHi hBr
      have hm2 := mul_le_mul_of_nonpos_left hsqLo hBr
      have heq1 : ((A : ℝ) * (sq33Den : ℝ) + (B : ℝ) * (sq33Hi : ℝ)) / (sq33Den : ℝ) =
          (A : ℝ) + (B : ℝ) * ((sq33Hi : ℝ) / (sq33Den : ℝ)) := by field_simp [ne_of_gt hden_pos]
      have heq2 : ((A : ℝ) * (sq33Den : ℝ) + (B : ℝ) * (sq33Lo : ℝ)) / (sq33Den : ℝ) =
          (A : ℝ) + (B : ℝ) * ((sq33Lo : ℝ) / (sq33Den : ℝ)) := by field_simp [ne_of_gt hden_pos]
      exact ⟨by linarith, by linarith⟩
    · have hBr : 0 ≤ (B : ℝ) := by
        have hnn : 0 ≤ B := not_lt.mp hB
        exact_mod_cast hnn
      dsimp [numLo, numHi]; simp only [hB, ↓reduceIte]
      push_cast
      have hm1 := mul_le_mul_of_nonneg_left hsqLo hBr
      have hm2 := mul_le_mul_of_nonneg_left hsqHi hBr
      have heq1 : ((A : ℝ) * (sq33Den : ℝ) + (B : ℝ) * (sq33Lo : ℝ)) / (sq33Den : ℝ) =
          (A : ℝ) + (B : ℝ) * ((sq33Lo : ℝ) / (sq33Den : ℝ)) := by field_simp [ne_of_gt hden_pos]
      have heq2 : ((A : ℝ) * (sq33Den : ℝ) + (B : ℝ) * (sq33Hi : ℝ)) / (sq33Den : ℝ) =
          (A : ℝ) + (B : ℝ) * ((sq33Hi : ℝ) / (sq33Den : ℝ)) := by field_simp [ne_of_gt hden_pos]
      exact ⟨by linarith, by linarith⟩
  have hnumLo_pos : (0 : ℝ) < (numLo : ℝ) := by
    have h1 : (1 : ℝ) ≤ (numLo : ℝ) := by exact_mod_cast hnumLo1
    linarith
  have hAB_pos : 0 < (A : ℝ) + (B : ℝ) * Real.sqrt 33 :=
    lt_of_lt_of_le (div_pos hnumLo_pos hden_pos) hAB_bounds.1
  have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
  have hr_sq : r ^ 2 = ((A : ℝ) + (B : ℝ) * Real.sqrt 33) / 144 :=
    Real.sq_sqrt (by positivity)
  have hr_pos : 0 < r := by
    by_contra hle
    have hr0 : r = 0 := le_antisymm (not_lt.mp hle) hr_nn
    rw [hr0] at hr_sq
    linarith
  have hw_cast : (w : ℝ) = (if wNeg then -(wMag : ℝ) else (wMag : ℝ)) := by
    rw [hw_eq]; cases wNeg <;> simp
  have hw_abs : |(w : ℝ)| = (wMag : ℝ) := by
    rw [hw_cast]; cases wNeg <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) wMag)]
  have hrLo_le : (rLo : ℝ) ≤ (4294967296 : ℝ) * r := by
    have hlo_r : (144 : ℝ) * (sq33Den : ℝ) * ((rLo : ℝ) * (rLo : ℝ)) ≤
        ((2 : ℝ) ^ 64) * (numLo : ℝ) := by exact_mod_cast hlo_sq
    have hsq_le : (rLo : ℝ) ^ 2 ≤ ((4294967296 : ℝ) * r) ^ 2 := by
      rw [mul_pow, hr_sq]
      have h264 : (4294967296 : ℝ) ^ 2 = (2 : ℝ) ^ 64 := by norm_num
      rw [h264]
      have h1 : (144 : ℝ) * (rLo : ℝ) ^ 2 ≤
          ((2 : ℝ) ^ 64) * ((numLo : ℝ) / (sq33Den : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hden_pos]
        nlinarith
      have h2 : ((2 : ℝ) ^ 64) * ((numLo : ℝ) / (sq33Den : ℝ)) ≤
          ((2 : ℝ) ^ 64) * ((A : ℝ) + (B : ℝ) * Real.sqrt 33) :=
        mul_le_mul_of_nonneg_left hAB_bounds.1 (by positivity)
      linarith
    exact abs_le_of_sq_le_sq' hsq_le (by positivity) |>.2
  have hrHi_ge : (4294967296 : ℝ) * r ≤ (rHi : ℝ) := by
    have hhi_r : ((2 : ℝ) ^ 64) * (numHi : ℝ) ≤
        (144 : ℝ) * (sq33Den : ℝ) * ((rHi : ℝ) * (rHi : ℝ)) := by exact_mod_cast hhi_sq
    have hsq_le : ((4294967296 : ℝ) * r) ^ 2 ≤ (rHi : ℝ) ^ 2 := by
      rw [mul_pow, hr_sq]
      have h264 : (4294967296 : ℝ) ^ 2 = (2 : ℝ) ^ 64 := by norm_num
      rw [h264]
      have h1 : ((2 : ℝ) ^ 64) * ((A : ℝ) + (B : ℝ) * Real.sqrt 33) ≤
          ((2 : ℝ) ^ 64) * ((numHi : ℝ) / (sq33Den : ℝ)) :=
        mul_le_mul_of_nonneg_left hAB_bounds.2 (by positivity)
      have h2 : ((2 : ℝ) ^ 64) * ((numHi : ℝ) / (sq33Den : ℝ)) ≤
          (144 : ℝ) * (rHi : ℝ) ^ 2 := by
        rw [mul_div_assoc', div_le_iff₀ hden_pos]
        nlinarith
      linarith
    exact abs_le_of_sq_le_sq' hsq_le (Nat.cast_nonneg _) |>.2
  refine ⟨hw_cast, hrlo_hi, hr_nn, ?_, hrLo_le, hrHi_ge, ?_⟩
  · rw [hr_sq]; linarith [hAB_bounds.2]
  · intro t ht512
    have h512_r : (144 : ℝ) * (sq33Den : ℝ) ≤ (262144 : ℝ) * (numLo : ℝ) := by
      exact_mod_cast h512_1
    have h512_sq : 1 ≤ (512 * r) ^ 2 := by
      rw [mul_pow, hr_sq]
      have h1 : (144 : ℝ) ≤ (262144 : ℝ) * ((numLo : ℝ) / (sq33Den : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hden_pos]; linarith
      have h2 : (262144 : ℝ) * ((numLo : ℝ) / (sq33Den : ℝ)) ≤
          (262144 : ℝ) * ((A : ℝ) + (B : ℝ) * Real.sqrt 33) :=
        mul_le_mul_of_nonneg_left hAB_bounds.1 (by norm_num)
      have h512s : (512 : ℝ) ^ 2 = 262144 := by norm_num
      rw [h512s]; linarith
    have h512_ge1 : 1 ≤ 512 * r := by
      nlinarith [show 0 ≤ 512 * r by positivity]
    have hrt_ge : 512 * r ≤ r * t := by nlinarith
    have hrt_ge1 : 1 ≤ r * t := le_trans h512_ge1 hrt_ge
    have hj0_le := abs_besselJ0_le_inv_sqrt hrt_ge1
    have hsqrt_mono : Real.sqrt (512 * r) ≤ Real.sqrt (r * t) := Real.sqrt_le_sqrt hrt_ge
    have hsqrt512_pos : 0 < Real.sqrt (512 * r) := Real.sqrt_pos.mpr (by positivity)
    have hinv_le : 1 / Real.sqrt (r * t) ≤ 1 / Real.sqrt (512 * r) :=
      one_div_le_one_div_of_le hsqrt512_pos hsqrt_mono
    have htail_r : (144 : ℝ) * (sq33Den : ℝ) * ((wMag : ℝ) ^ 4) ≤
        (262144 : ℝ) * ((ei : ℝ) ^ 4) * (numLo : ℝ) := by exact_mod_cast htail4
    have hw4_le : (wMag : ℝ) ^ 4 ≤ ((ei : ℝ) * Real.sqrt (512 * r)) ^ 4 := by
      have hrhs : ((ei : ℝ) * Real.sqrt (512 * r)) ^ 4 =
          (ei : ℝ) ^ 4 * ((512 : ℝ) ^ 2 * r ^ 2) := by
        rw [mul_pow]
        have hp4 : Real.sqrt (512 * r) ^ 4 = (Real.sqrt (512 * r) ^ 2) ^ 2 := by ring
        rw [hp4, Real.sq_sqrt (by positivity)]; ring
      rw [hrhs, hr_sq]
      have h512s : (512 : ℝ) ^ 2 = 262144 := by norm_num
      rw [h512s]
      have h1 : (144 : ℝ) * (wMag : ℝ) ^ 4 ≤
          (262144 : ℝ) * (ei : ℝ) ^ 4 * ((numLo : ℝ) / (sq33Den : ℝ)) := by
        rw [mul_div_assoc', le_div_iff₀ hden_pos]; nlinarith
      have h2 : (262144 : ℝ) * (ei : ℝ) ^ 4 * ((numLo : ℝ) / (sq33Den : ℝ)) ≤
          (262144 : ℝ) * (ei : ℝ) ^ 4 * ((A : ℝ) + (B : ℝ) * Real.sqrt 33) :=
        mul_le_mul_of_nonneg_left hAB_bounds.1 (by positivity)
      linarith
    have hw_le_ei : (wMag : ℝ) ≤ (ei : ℝ) * Real.sqrt (512 * r) := by
      by_contra hgt
      have hlt : (ei : ℝ) * Real.sqrt (512 * r) < (wMag : ℝ) := lt_of_not_ge hgt
      have hnn : 0 ≤ (ei : ℝ) * Real.sqrt (512 * r) := by positivity
      have hp4 : ((ei : ℝ) * Real.sqrt (512 * r)) ^ 4 < (wMag : ℝ) ^ 4 :=
        pow_lt_pow_left₀ hlt hnn (by decide)
      linarith
    rw [abs_mul, hw_abs]
    have hstep1 : (wMag : ℝ) * |besselJ0 (r * t)| ≤ (wMag : ℝ) * (1 / Real.sqrt (512 * r)) :=
      mul_le_mul_of_nonneg_left (le_trans hj0_le hinv_le) (Nat.cast_nonneg _)
    have hstep2 : (wMag : ℝ) * (1 / Real.sqrt (512 * r)) ≤ (ei : ℝ) := by
      rw [mul_one_div, div_le_iff₀ hsqrt512_pos]
      exact hw_le_ei
    exact le_trans hstep1 hstep2

private def HFun (t : ℝ) : ℝ :=
  (coupledSpindleRwList.map fun rw => rw.2 * besselJ0 (rw.1 * t)).sum

private def HFun' (t : ℝ) : ℝ :=
  (coupledSpindleRwList.map fun rw => rw.2 * rw.1 * besselDeriv 1 (rw.1 * t)).sum

private def HFun'' (t : ℝ) : ℝ :=
  (coupledSpindleRwList.map fun rw => rw.2 * rw.1 ^ 2 * besselDeriv 2 (rw.1 * t)).sum

private lemma hasDerivAt_list_sum {α : Type} (xs : List α) (f f' : α → ℝ → ℝ) (t : ℝ)
    (hf : ∀ a ∈ xs, HasDerivAt (f a) (f' a t) t) :
    HasDerivAt (fun x => (xs.map fun a => f a x).sum) ((xs.map fun a => f' a t).sum) t := by
  induction xs with
  | nil => simpa using hasDerivAt_const t (0 : ℝ)
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf a (List.mem_cons_self ..)).add (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

private lemma continuous_list_sum {α : Type} (xs : List α) (f : α → ℝ → ℝ)
    (hf : ∀ a ∈ xs, Continuous (f a)) :
    Continuous (fun x => (xs.map fun a => f a x).sum) := by
  induction xs with
  | nil => simpa using continuous_const
  | cons a tl ih =>
      simp only [List.map_cons, List.sum_cons]
      exact (hf a (List.mem_cons_self ..)).add (ih fun b hb => hf b (List.mem_cons_of_mem a hb))

private lemma hasDerivAt_HFun (t : ℝ) : HasDerivAt HFun (HFun' t) t := by
  unfold HFun HFun'
  refine hasDerivAt_list_sum coupledSpindleRwList
    (fun rw x => rw.2 * besselJ0 (rw.1 * x))
    (fun rw x => rw.2 * rw.1 * besselDeriv 1 (rw.1 * x)) t ?_
  intro rw _
  have h1 : HasDerivAt (fun x : ℝ => rw.1 * x) rw.1 t := by
    simpa using (hasDerivAt_id t).const_mul rw.1
  have h2 : HasDerivAt (fun x : ℝ => besselJ0 (rw.1 * x)) (besselDeriv 1 (rw.1 * t) * rw.1) t :=
    HasDerivAt.comp (h₂ := besselDeriv 0) (h := fun x : ℝ => rw.1 * x)
      t (hasDerivAt_besselDeriv 0 (rw.1 * t)) h1
  have h3 := h2.const_mul rw.2
  have heq : rw.2 * (besselDeriv 1 (rw.1 * t) * rw.1) =
      rw.2 * rw.1 * besselDeriv 1 (rw.1 * t) := by ring
  rwa [heq] at h3

private lemma hasDerivAt_HFun' (t : ℝ) : HasDerivAt HFun' (HFun'' t) t := by
  unfold HFun' HFun''
  refine hasDerivAt_list_sum coupledSpindleRwList
    (fun rw x => rw.2 * rw.1 * besselDeriv 1 (rw.1 * x))
    (fun rw x => rw.2 * rw.1 ^ 2 * besselDeriv 2 (rw.1 * x)) t ?_
  intro rw _
  have h1 : HasDerivAt (fun x : ℝ => rw.1 * x) rw.1 t := by
    simpa using (hasDerivAt_id t).const_mul rw.1
  have h2 : HasDerivAt (fun x : ℝ => besselDeriv 1 (rw.1 * x))
      (besselDeriv 2 (rw.1 * t) * rw.1) t :=
    HasDerivAt.comp (h₂ := besselDeriv 1) (h := fun x : ℝ => rw.1 * x)
      t (hasDerivAt_besselDeriv 1 (rw.1 * t)) h1
  have h3 : HasDerivAt (fun x : ℝ => (rw.2 * rw.1) * besselDeriv 1 (rw.1 * x))
      ((rw.2 * rw.1) * (besselDeriv 2 (rw.1 * t) * rw.1)) t := h2.const_mul (rw.2 * rw.1)
  have heq : (rw.2 * rw.1) * (besselDeriv 2 (rw.1 * t) * rw.1) =
      rw.2 * rw.1 ^ 2 * besselDeriv 2 (rw.1 * t) := by ring
  rwa [heq] at h3

private lemma continuous_HFun'' : Continuous HFun'' := by
  unfold HFun''
  refine continuous_list_sum coupledSpindleRwList
    (fun rw x => rw.2 * rw.1 ^ 2 * besselDeriv 2 (rw.1 * x)) ?_
  intro rw _
  exact continuous_const.mul ((continuous_besselDeriv 2).comp (continuous_const.mul continuous_id))

private lemma allPairs_global_props :
    (∀ t : ℝ, |HFun'' t| ≤ (18502242848958402 : ℝ) / (2 * (sValNat : ℝ))) ∧
    (∀ t : ℝ, 512 ≤ t → (-15700286 : ℝ) ≤ HFun t) ∧
    (∀ (tree : TaylorTree),
      (∀ arg : Nat, IvEncloses bEv (sValNat : ℝ) (evalJ0Tree tree arg)
        (besselJ0 ((arg : ℝ) / 4194304))) →
      ∀ tNum : Nat,
        -(sValNat : ℝ) * HFun ((tNum : ℝ) / 1024) ≤
          (((upperNegHTree tree tNum : ℤ) - (bEv : ℤ) : ℝ))) := by
  have hall : checkAllPairsAndTail.loop coupledSpindlePairSpec radiiDataNat tailWitnessNat 0 0 = true :=
    checkAllPairsAndTail_eq_true
  suffices hloop : ∀ (ss : List (Int × Int × Int)) (rs : List (Bool × Nat × Nat × Nat))
      (es : List Nat) (curvAcc : Int) (tailAcc : Nat),
      checkAllPairsAndTail.loop ss rs es curvAcc tailAcc = true →
      (∀ t : ℝ,
        |(ss.map fun (A, B, w) =>
            (w : ℝ) * (pairRadius A B) ^ 2 * besselDeriv 2 (pairRadius A B * t)).sum| +
          (curvAcc : ℝ) / (288 * (sq33Den : ℝ)) ≤
          (18502242848958402 : ℝ) / (2 * (sValNat : ℝ))) ∧
      (∀ t : ℝ, 512 ≤ t →
        |(ss.map fun (A, B, w) => (w : ℝ) * besselJ0 (pairRadius A B * t)).sum| +
          (tailAcc : ℝ) ≤ 15700286) ∧
      (∀ (tree : TaylorTree),
        (∀ arg : Nat, IvEncloses bEv (sValNat : ℝ) (evalJ0Tree tree arg)
          (besselJ0 ((arg : ℝ) / 4194304))) →
        ∀ (tNum : Nat) (accIv : Nat × Nat) (accR : ℝ),
          IvEncloses bEv (sValNat : ℝ) accIv accR →
          IvEncloses bEv (sValNat : ℝ)
            (rs.foldl (fun acc (wNeg, wMag, lo, hi) =>
              let arg := Nat.div (Nat.mul tNum lo) 1048576
              let diff := Nat.sub (Nat.mul tNum hi) (Nat.mul arg 1048576)
              let errNat := Nat.div (Nat.add diff 262143) 262144
              let jiv := ivWiden (evalJ0Tree tree arg) errNat
              let signed := if wNeg then ivNeg jiv else jiv
              ivAdd bEv acc (ivMulNat bEv signed wMag)) accIv)
            (accR + (ss.map fun (A, B, w) =>
              (w : ℝ) * besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024))).sum)) by
    obtain ⟨hc, ht, hev⟩ := hloop coupledSpindlePairSpec radiiDataNat tailWitnessNat 0 0 hall
    have hmap_H : ∀ t : ℝ, HFun t =
        (coupledSpindlePairSpec.map fun (A, B, w) =>
          (w : ℝ) * besselJ0 (pairRadius A B * t)).sum := by
      intro t; unfold HFun coupledSpindleRwList
      rw [List.map_map]; congr 1
    have hmap_H'' : ∀ t : ℝ, HFun'' t =
        (coupledSpindlePairSpec.map fun (A, B, w) =>
          (w : ℝ) * (pairRadius A B) ^ 2 * besselDeriv 2 (pairRadius A B * t)).sum := by
      intro t; unfold HFun'' coupledSpindleRwList
      rw [List.map_map]; congr 1
    refine ⟨?_, ?_, ?_⟩
    · intro t
      have h := hc t
      rw [← hmap_H'' t] at h
      simpa using h
    · intro t ht512
      have h := ht t ht512
      rw [← hmap_H t] at h
      simp only [Nat.cast_zero, add_zero] at h
      have hab := abs_le.mp h
      linarith [hab.1]
    · intro tree htree_encl tNum
      have hiv := hev tree htree_encl tNum (bEv, bEv) 0 (ivEncloses_zero bEv _)
      rw [zero_add, ← hmap_H ((tNum : ℝ) / 1024)] at hiv
      unfold upperNegHTree
      exact hiv.1
  intro ss
  induction ss with
  | nil =>
      intro rs es curvAcc tailAcc hloop_ok
      cases rs with
      | cons _ _ => simp [checkAllPairsAndTail.loop] at hloop_ok
      | nil =>
          cases es with
          | cons _ _ => simp [checkAllPairsAndTail.loop] at hloop_ok
          | nil =>
              simp only [checkAllPairsAndTail.loop, decide_eq_true_iff] at hloop_ok
              refine ⟨?_, ?_, ?_⟩
              · intro t
                simp only [List.map_nil, List.sum_nil, abs_zero, zero_add]
                have hr : (2 : ℝ) * (curvAcc : ℝ) * (sValNat : ℝ) ≤
                    (18502242848958402 : ℝ) * 288 * (sq33Den : ℝ) := by
                  exact_mod_cast hloop_ok.1
                have hden : (0 : ℝ) < 288 * (sq33Den : ℝ) := by dsimp [sq33Den]; norm_num
                have hs : (0 : ℝ) < 2 * (sValNat : ℝ) := by dsimp [sValNat]; norm_num
                rw [div_le_div_iff₀ hden hs]
                linarith
              · intro t _
                simp only [List.map_nil, List.sum_nil, abs_zero, zero_add]
                exact_mod_cast hloop_ok.2
              · intro tree _ tNum accIv accR hacc
                simpa using hacc
  | cons s ss' ih =>
      intro rs es curvAcc tailAcc hloop_ok
      cases rs with
      | nil => simp [checkAllPairsAndTail.loop] at hloop_ok
      | cons r rs' =>
          cases es with
          | nil => simp [checkAllPairsAndTail.loop] at hloop_ok
          | cons e es' =>
              rcases s with ⟨A, B, w⟩
              rcases r with ⟨wNeg, wMag, rLo, rHi⟩
              simp only [checkAllPairsAndTail.loop, Bool.and_eq_true] at hloop_ok
              obtain ⟨hsingle, hrest⟩ := hloop_ok
              have hprops := singlePairSpec_props hsingle
              dsimp only at hprops
              obtain ⟨hw_cast, hrlo_hi, hr_nn, hr2_hi, hrLo_le, hrHi_ge, htail_e⟩ := hprops
              set numHi : Int := A * sq33Den + B * (if B < 0 then sq33Lo else sq33Hi)
              obtain ⟨ih_c, ih_t, ih_e⟩ := ih rs' es'
                (curvAcc + Int.ofNat wMag * numHi) (Nat.add tailAcc e) hrest
              refine ⟨?_, ?_, ?_⟩
              · intro t
                simp only [List.map_cons, List.sum_cons]
                have htri := abs_add_le
                  ((w : ℝ) * (pairRadius A B) ^ 2 * besselDeriv 2 (pairRadius A B * t))
                  ((ss'.map fun (A, B, w) =>
                    (w : ℝ) * (pairRadius A B) ^ 2 * besselDeriv 2 (pairRadius A B * t)).sum)
                have hterm : |(w : ℝ) * (pairRadius A B) ^ 2 *
                    besselDeriv 2 (pairRadius A B * t)| ≤
                    ((wMag : ℝ) * (numHi : ℝ)) / (288 * (sq33Den : ℝ)) := by
                  rw [abs_mul, abs_mul, hw_cast]
                  have hw_abs : |if wNeg then -(wMag : ℝ) else (wMag : ℝ)| = (wMag : ℝ) := by
                    cases wNeg <;> simp [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) wMag)]
                  rw [hw_abs, abs_of_nonneg (sq_nonneg _)]
                  have hd2 := abs_besselDeriv_two_le_half (pairRadius A B * t)
                  have hden : (0 : ℝ) < (sq33Den : ℝ) := by dsimp [sq33Den]; norm_num
                  have hr2_div : (pairRadius A B) ^ 2 ≤ (numHi : ℝ) / (144 * (sq33Den : ℝ)) := by
                    have h144 : (0 : ℝ) < 144 := by norm_num
                    rw [div_mul_eq_div_div_swap, le_div_iff₀ h144]
                    linarith
                  have hm1 : (wMag : ℝ) * (pairRadius A B) ^ 2 *
                      |besselDeriv 2 (pairRadius A B * t)| ≤
                      (wMag : ℝ) * ((numHi : ℝ) / (144 * (sq33Den : ℝ))) * (1 / 2) := by
                    have ha : (wMag : ℝ) * (pairRadius A B) ^ 2 ≤
                        (wMag : ℝ) * ((numHi : ℝ) / (144 * (sq33Den : ℝ))) :=
                      mul_le_mul_of_nonneg_left hr2_div (Nat.cast_nonneg _)
                    have hb : 0 ≤ (wMag : ℝ) * ((numHi : ℝ) / (144 * (sq33Den : ℝ))) :=
                      le_trans (by positivity) ha
                    exact mul_le_mul ha hd2 (abs_nonneg _) hb
                  have heq : (wMag : ℝ) * ((numHi : ℝ) / (144 * (sq33Den : ℝ))) * (1 / 2) =
                      ((wMag : ℝ) * (numHi : ℝ)) / (288 * (sq33Den : ℝ)) := by
                    field_simp [ne_of_gt hden]; ring
                  linarith
                have hih_t := ih_c t
                have hacc_eq : (((curvAcc + Int.ofNat wMag * numHi : Int) : ℝ)) /
                    (288 * (sq33Den : ℝ)) =
                    (curvAcc : ℝ) / (288 * (sq33Den : ℝ)) +
                      ((wMag : ℝ) * (numHi : ℝ)) / (288 * (sq33Den : ℝ)) := by
                  simp only [Int.ofNat_eq_natCast]; push_cast; ring
                rw [hacc_eq] at hih_t
                linarith
              · intro t ht512
                simp only [List.map_cons, List.sum_cons]
                have htri := abs_add_le
                  ((w : ℝ) * besselJ0 (pairRadius A B * t))
                  ((ss'.map fun (A, B, w) =>
                    (w : ℝ) * besselJ0 (pairRadius A B * t)).sum)
                have he := htail_e t ht512
                have hih_t := ih_t t ht512
                have hacc_eq : ((Nat.add tailAcc e : Nat) : ℝ) = (tailAcc : ℝ) + (e : ℝ) := by
                  rw [nat_add_eq]; push_cast; ring
                rw [hacc_eq] at hih_t
                linarith
              · intro tree htree tNum accIv accR hacc
                simp only [List.foldl_cons, List.map_cons, List.sum_cons]
                set arg := Nat.div (Nat.mul tNum rLo) 1048576
                set diff := Nat.sub (Nat.mul tNum rHi) (Nat.mul arg 1048576)
                set errNat := Nat.div (Nat.add diff 262143) 262144
                have harg_le : arg * 1048576 ≤ tNum * rLo := by
                  dsimp [arg]; exact Nat.div_mul_le_self _ _
                have hlo_hi_mul : tNum * rLo ≤ tNum * rHi := Nat.mul_le_mul_left tNum hrlo_hi
                have hdiff_cast : (diff : ℝ) =
                    (tNum : ℝ) * (rHi : ℝ) - (arg : ℝ) * 1048576 := by
                  dsimp [diff]
                  rw [Nat.cast_sub (le_trans harg_le hlo_hi_mul)]; push_cast; ring
                have herr_bound : (sValNat : ℝ) *
                    |besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024)) -
                      besselJ0 ((arg : ℝ) / 4194304)| ≤ (errNat : ℝ) := by
                  have hlip := abs_besselJ0_sub_le ((arg : ℝ) / 4194304)
                    (pairRadius A B * ((tNum : ℝ) / 1024))
                  have hrt_lo : (arg : ℝ) / 4194304 ≤
                      pairRadius A B * ((tNum : ℝ) / 1024) := by
                    have h1 : (arg : ℝ) * 1048576 ≤ (tNum : ℝ) * (rLo : ℝ) := by
                      exact_mod_cast harg_le
                    have h2 : (tNum : ℝ) * (rLo : ℝ) ≤
                        (tNum : ℝ) * ((4294967296 : ℝ) * pairRadius A B) :=
                      mul_le_mul_of_nonneg_left hrLo_le (Nat.cast_nonneg _)
                    linarith
                  have hrt_hi : pairRadius A B * ((tNum : ℝ) / 1024) -
                      (arg : ℝ) / 4194304 ≤ (diff : ℝ) / ((4294967296 : ℝ) * 1024) := by
                    have h1 : (tNum : ℝ) * ((4294967296 : ℝ) * pairRadius A B) ≤
                        (tNum : ℝ) * (rHi : ℝ) :=
                      mul_le_mul_of_nonneg_left hrHi_ge (Nat.cast_nonneg _)
                    rw [hdiff_cast]; linarith
                  have habs_arg' : |pairRadius A B * ((tNum : ℝ) / 1024) -
                      (arg : ℝ) / 4194304| ≤ (diff : ℝ) / ((4294967296 : ℝ) * 1024) := by
                    rw [abs_of_nonneg (by linarith)]; exact hrt_hi
                  have hdiv_err : (diff : ℝ) ≤ (errNat : ℝ) * 262144 := by
                    dsimp [errNat]
                    have hmod := Nat.div_add_mod (diff + 262143) 262144
                    have hlt := Nat.mod_lt (diff + 262143) (by decide : 0 < 262144)
                    have hn : diff ≤ ((diff + 262143) / 262144) * 262144 := by omega
                    exact_mod_cast hn
                  have hsval : (sValNat : ℝ) *
                      ((diff : ℝ) / ((4294967296 : ℝ) * 1024)) = (diff : ℝ) / 262144 := by
                    dsimp [sValNat]; ring
                  have hstep : (sValNat : ℝ) *
                      |besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024)) -
                        besselJ0 ((arg : ℝ) / 4194304)| ≤ (diff : ℝ) / 262144 := by
                    rw [← hsval]
                    exact mul_le_mul_of_nonneg_left (le_trans hlip habs_arg') (by positivity)
                  linarith
                have hjiv := ivEncloses_widen (by positivity) (htree arg) herr_bound
                have hadd_eq : besselJ0 ((arg : ℝ) / 4194304) +
                    (besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024)) -
                      besselJ0 ((arg : ℝ) / 4194304)) =
                    besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024)) := by ring
                rw [hadd_eq] at hjiv
                have hterm_iv : IvEncloses bEv (sValNat : ℝ)
                    (ivMulNat bEv
                      (if wNeg then ivNeg (ivWiden (evalJ0Tree tree arg) errNat)
                       else ivWiden (evalJ0Tree tree arg) errNat) wMag)
                    ((w : ℝ) * besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024))) := by
                  rw [hw_cast]
                  cases wNeg
                  · simpa using ivEncloses_mulNat wMag hjiv
                  · have hm := ivEncloses_mulNat wMag (ivEncloses_neg hjiv)
                    simpa [mul_neg, neg_mul] using hm
                have hnext_acc := ivEncloses_add hacc hterm_iv
                have hassoc : accR + ((w : ℝ) * besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024)) +
                    (ss'.map fun (A, B, w) =>
                      (w : ℝ) * besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024))).sum) =
                    (accR + (w : ℝ) * besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024))) +
                      (ss'.map fun (A, B, w) =>
                        (w : ℝ) * besselJ0 (pairRadius A B * ((tNum : ℝ) / 1024))).sum := by ring
                rw [hassoc]
                exact ih_e tree htree tNum _ _ hnext_acc

private lemma nat_le_ceil_div_mul_left (c d x : Nat) (hc : c + 1 = d) :
    x ≤ ((c + x) / d) * d := by
  have hd : 0 < d := by omega
  have hmod := Nat.div_add_mod (c + x) d
  have hlt := Nat.mod_lt (c + x) hd
  have hcomm : d * ((c + x) / d) = ((c + x) / d) * d := Nat.mul_comm _ _
  omega

private lemma checkNatTreeWith_sound (evalFn : Nat → Nat)
    (hupper : ∀ tNum : Nat,
      -(sValNat : ℝ) * HFun ((tNum : ℝ) / 1024) ≤
        (((evalFn tNum : ℤ) - (bEv : ℤ) : ℝ)))
    (grid : NatTree) (prevNat prevHi finNat finHi : Nat)
    (hprev : prevHi = evalFn prevNat)
    (hok : checkNatTreeWith evalFn grid prevNat prevHi = some (finNat, finHi)) :
    prevNat ≤ finNat ∧
      finHi = evalFn finNat ∧
      ∀ t : ℝ, (prevNat : ℝ) / 1024 ≤ t → t ≤ (finNat : ℝ) / 1024 →
        (-15700286 : ℝ) ≤ HFun t := by
  have hcurv : ∀ t : ℝ, |HFun'' t| ≤ (18502242848958402 : ℝ) / (2 * (sValNat : ℝ)) :=
    allPairs_global_props.1
  induction grid generalizing prevNat prevHi finNat finHi with
  | leaf nxtNat =>
      unfold checkNatTreeWith at hok
      set nxtHi := evalFn nxtNat
      set hi := if Nat.ble prevHi nxtHi then nxtHi else prevHi
      set dt := Nat.sub nxtNat prevNat
      set curvLoss :=
        Nat.div (Nat.add 16777215 (Nat.mul 18502242848958402 (Nat.mul dt dt))) 16777216
      change (if !(Nat.ble (Nat.add prevNat 1) nxtNat) then none
        else if !(Nat.ble (Nat.add hi curvLoss) targetUpperNegH) then none
        else some (nxtNat, nxtHi)) = some (finNat, finHi) at hok
      cases hord : Nat.ble (Nat.add prevNat 1) nxtNat
      · rw [hord] at hok; cases hok
      rw [hord] at hok
      change (if !(Nat.ble (Nat.add hi curvLoss) targetUpperNegH) then none
        else some (nxtNat, nxtHi)) = some (finNat, finHi) at hok
      have hlt_n : prevNat + 1 ≤ nxtNat := by
        have h := Nat.le_of_ble_eq_true hord
        rw [nat_add_eq] at h; exact h
      cases hpass : Nat.ble (Nat.add hi curvLoss) targetUpperNegH
      · rw [hpass] at hok; cases hok
      rw [hpass] at hok
      change some (nxtNat, nxtHi) = some (finNat, finHi) at hok
      have hpair : (nxtNat, nxtHi) = (finNat, finHi) := Option.some.inj hok
      rcases Prod.mk.inj hpair with ⟨hfinNat, hfinHi⟩
      subst hfinNat; subst hfinHi
      have hpass_le : hi + curvLoss ≤ targetUpperNegH := by
        have h := Nat.le_of_ble_eq_true hpass
        rw [nat_add_eq] at h; exact h
      refine ⟨by omega, rfl, fun t ht_lo ht_hi => ?_⟩
      set a : ℝ := (prevNat : ℝ) / 1024
      set b : ℝ := (nxtNat : ℝ) / 1024
      set M : ℝ := (18502242848958402 : ℝ) / (2 * (sValNat : ℝ))
      set L : ℝ := -((((hi : ℤ) - (bEv : ℤ) : ℝ)) / (sValNat : ℝ))
      have hs_pos : (0 : ℝ) < (sValNat : ℝ) := by dsimp [sValNat]; norm_num
      have hprev_le_hi : (prevHi : ℝ) ≤ (hi : ℝ) := by
        dsimp [hi]; exact_mod_cast le_if_ble_left prevHi nxtHi
      have hnxt_le_hi : (nxtHi : ℝ) ≤ (hi : ℝ) := by
        dsimp [hi]; exact_mod_cast le_if_ble_right prevHi nxtHi
      have ha_L : L ≤ HFun a := by
        have hp := hupper prevNat
        rw [← hprev] at hp
        have hmul : -(sValNat : ℝ) * HFun ((prevNat : ℝ) / 1024) ≤
            (((hi : ℤ) - (bEv : ℤ) : ℝ)) := by
          push_cast at hp ⊢; linarith
        have hdiv : -(HFun ((prevNat : ℝ) / 1024)) ≤
            (((hi : ℤ) - (bEv : ℤ) : ℝ)) / (sValNat : ℝ) := by
          rw [le_div_iff₀ hs_pos]; linarith
        dsimp [L, a]; linarith
      have hb_L : L ≤ HFun b := by
        have hp := hupper nxtNat
        have hmul : -(sValNat : ℝ) * HFun ((nxtNat : ℝ) / 1024) ≤
            (((hi : ℤ) - (bEv : ℤ) : ℝ)) := by
          change -(sValNat : ℝ) * HFun ((nxtNat : ℝ) / 1024) ≤ (((nxtHi : ℤ) - (bEv : ℤ) : ℝ)) at hp
          push_cast at hp ⊢; linarith
        have hdiv : -(HFun ((nxtNat : ℝ) / 1024)) ≤
            (((hi : ℤ) - (bEv : ℤ) : ℝ)) / (sValNat : ℝ) := by
          rw [le_div_iff₀ hs_pos]; linarith
        dsimp [L, b]; linarith
      have hsec := secant_lower_bound_of_abs_deriv2_le
        (fun x _ => hasDerivAt_HFun x)
        (fun x _ => hasDerivAt_HFun' x)
        continuous_HFun''.continuousOn
        (fun x _ => hcurv x)
        (by dsimp [M, sValNat]; norm_num)
        ha_L hb_L ⟨ht_lo, ht_hi⟩
      have hdt_cast : b - a = (dt : ℝ) / 1024 := by
        dsimp [a, b, dt]
        rw [Nat.cast_sub (by omega : prevNat ≤ nxtNat)]
        ring
      have hcurv_le : M * (b - a) ^ 2 / 8 ≤ (curvLoss : ℝ) / (sValNat : ℝ) := by
        rw [hdt_cast]
        have hdiv_cl : (18502242848958402 : ℝ) * ((dt : ℝ) * (dt : ℝ)) ≤
            (curvLoss : ℝ) * 16777216 := by
          have hn := nat_le_ceil_div_mul_left 16777215 16777216 (18502242848958402 * (dt * dt)) rfl
          have hcl_eq : curvLoss = (16777215 + 18502242848958402 * (dt * dt)) / 16777216 := rfl
          rw [hcl_eq]
          exact_mod_cast hn
        dsimp [M, sValNat]
        linarith
      have hfloor_le : (-15700286 : ℝ) ≤ L - (curvLoss : ℝ) / (sValNat : ℝ) := by
        have hpass_r : (hi : ℝ) + (curvLoss : ℝ) ≤ (targetUpperNegH : ℝ) := by
          exact_mod_cast hpass_le
        have htarg : (targetUpperNegH : ℝ) - (bEv : ℝ) = 15700286 * (sValNat : ℝ) := by
          dsimp [targetUpperNegH, bEv, sValNat]; norm_num
        have hmul_s : (-15700286 : ℝ) * (sValNat : ℝ) ≤
            -((((hi : ℤ) - (bEv : ℤ) : ℝ))) - (curvLoss : ℝ) := by
          push_cast; linarith
        have hdiv_s : (-15700286 : ℝ) ≤
            (-((((hi : ℤ) - (bEv : ℤ) : ℝ))) - (curvLoss : ℝ)) / (sValNat : ℝ) := by
          rw [le_div_iff₀ hs_pos]; exact hmul_s
        have heq_rhs : (-((((hi : ℤ) - (bEv : ℤ) : ℝ))) - (curvLoss : ℝ)) / (sValNat : ℝ) =
            L - (curvLoss : ℝ) / (sValNat : ℝ) := by
          dsimp [L]; ring
        linarith
      linarith
  | node l r ihl ihr =>
      unfold checkNatTreeWith at hok
      cases hl : checkNatTreeWith evalFn l prevNat prevHi with
      | none => simp [hl] at hok
      | some midPair =>
          rcases midPair with ⟨midNat, midHi⟩
          simp only [hl] at hok
          obtain ⟨hord1, hmidHi, hband1⟩ := ihl prevNat prevHi midNat midHi hprev hl
          obtain ⟨hord2, hfinHi, hband2⟩ := ihr midNat midHi finNat finHi hmidHi hok
          refine ⟨le_trans hord1 hord2, hfinHi, fun t ht_lo ht_hi => ?_⟩
          by_cases hmid : t ≤ (midNat : ℝ) / 1024
          · exact hband1 t ht_lo hmid
          · exact hband2 t (le_of_lt (lt_of_not_ge hmid)) ht_hi

private lemma checkFreqBandWith_sound (ct : CenterTree)
    (hdepth : CenterTree.hasDepth 11 ct = true)
    (cMin cMax startT endT : Nat) (grid : NatTree)
    (hcenters : ∀ c : Nat, 1 ≤ c → c ≤ 1523 →
      let (t0, t1) := lookupCenter 1024 ct c
      IvEncloses bEv (sEvNat : ℝ) t0 (besselDeriv 0 (c : ℝ)) ∧
        IvEncloses bEv (sEvNat : ℝ) t1 (besselDeriv 1 (c : ℝ)))
    (hok : checkFreqBandWith ct cMin cMax startT endT grid = true) :
    ∀ t : ℝ, (startT : ℝ) / 1024 ≤ t → t ≤ (endT : ℝ) / 1024 →
      (-15700286 : ℝ) ≤ HFun t := by
  have htree_encl := evalJ0Tree_encloses_of_tree ct hdepth cMin cMax hcenters
  have hupper_tree := allPairs_global_props.2.2 (buildTaylorRange cMin cMax 1024 0 ct) htree_encl
  unfold checkFreqBandWith at hok
  dsimp only at hok
  generalize heval : upperNegHTree (buildTaylorRange cMin cMax 1024 0 ct) = evalFn at hok hupper_tree
  cases hres : checkNatTreeWith evalFn grid startT (evalFn startT) with
  | none => simp [hres] at hok
  | some finPair =>
      rcases finPair with ⟨finT, finHi⟩
      simp only [hres, Nat.beq_eq] at hok
      subst hok
      exact (checkNatTreeWith_sound evalFn hupper_tree grid startT
        (evalFn startT) finT finHi rfl hres).2.2

theorem checkFreqBand_sound (cMin cMax startT endT : Nat) (grid : NatTree)
    (hcenters : ∀ c : Nat, 1 ≤ c → c ≤ 1523 → ValidCenter c)
    (hok : checkFreqBand cMin cMax startT endT grid = true) :
    ∀ t : ℝ, (startT : ℝ) / 1024 ≤ t → t ≤ (endT : ℝ) / 1024 →
      (-15700286 : ℝ) ≤ HFun t :=
  checkFreqBandWith_sound besselCenterTree besselCenterTree_hasDepth
    cMin cMax startT endT grid hcenters hok

/-- Master assembly theorem: the 3 ODE march chunk certificates and 4 dyadic frequency band
certificates imply the global spectral floor `H(t) ≥ -15700286` for all `t > 0`. -/
theorem spectral_floor_of_march_and_bands
    (hm1 : checkMarchChunk 2 1016 initY0 initZ0 initE0
      72058060278088591 72058005527966175 13295 = true)
    (hm2 : checkMarchChunk 1018 1014
      72058060278088591 72058005527966175 13295
      72057203446745367 72057797601843251 26543 = true)
    (hm3 : checkMarchChunk 2032 1014
      72057203446745367 72057797601843251 26543
      72057553524334052 72057236665495160 39794 = true)
    (hb1 : checkFreqBand 0 237 0 81664 lowFreqLowerGrid = true)
    (hb2 : checkFreqBand 23 676 81664 232960 lowFreqUpperGrid = true)
    (hb3 : checkFreqBand 66 1102 232960 379904 highFreqLowerGrid = true)
    (hb4 : checkFreqBand 108 1521 379904 524288 highFreqUpperGrid = true) :
    ∀ t : ℝ, 0 < t →
      (-15700286 : ℝ) ≤
        (coupledSpindleRwList.map fun rw => rw.2 * besselJ0 (rw.1 * t)).sum := by
  obtain ⟨hball1018, hc1⟩ := checkMarchChunk_sound 2 1016 initY0 initZ0 initE0
    72058060278088591 72058005527966175 13295 (by decide) ballAt_two_init hm1
  obtain ⟨hball2032, hc2⟩ := checkMarchChunk_sound 1018 1014
    72058060278088591 72058005527966175 13295
    72057203446745367 72057797601843251 26543 (by decide) hball1018 hm2
  obtain ⟨_, hc3⟩ := checkMarchChunk_sound 2032 1014
    72057203446745367 72057797601843251 26543
    72057553524334052 72057236665495160 39794 (by decide) hball2032 hm3
  have hcenters : ∀ c : Nat, 1 ≤ c → c ≤ 1523 → ValidCenter c := by
    intro c hc_lo hc_hi
    by_cases h1 : c = 1
    · subst h1; exact validCenter_one
    · by_cases h509 : c ≤ 509
      · exact hc1 c (by omega) (by omega)
      · by_cases h1016 : c ≤ 1016
        · exact hc2 c (by omega) (by omega)
        · exact hc3 c (by omega) (by omega)
  have hf1 := checkFreqBand_sound 0 237 0 81664 lowFreqLowerGrid hcenters hb1
  have hf2 := checkFreqBand_sound 23 676 81664 232960 lowFreqUpperGrid hcenters hb2
  have hf3 := checkFreqBand_sound 66 1102 232960 379904 highFreqLowerGrid hcenters hb3
  have hf4 := checkFreqBand_sound 108 1521 379904 524288 highFreqUpperGrid hcenters hb4
  have htail := allPairs_global_props.2.1
  intro t ht_pos
  change (-15700286 : ℝ) ≤ HFun t
  by_cases ht1 : t ≤ (81664 : ℝ) / 1024
  · exact hf1 t (by norm_num; linarith) ht1
  · by_cases ht2 : t ≤ (232960 : ℝ) / 1024
    · exact hf2 t (le_of_lt (lt_of_not_ge ht1)) ht2
    · by_cases ht3 : t ≤ (379904 : ℝ) / 1024
      · exact hf3 t (le_of_lt (lt_of_not_ge ht2)) ht3
      · by_cases ht4 : t ≤ 512
        · exact hf4 t (le_of_lt (lt_of_not_ge ht3)) (by push_cast; linarith)
        · exact htail t (le_of_lt (lt_of_not_ge ht4))

end

end TruthMines.UnitEquilateralTriangleDensity
