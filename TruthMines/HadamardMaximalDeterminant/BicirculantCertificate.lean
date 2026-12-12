import TruthMines.HadamardMaximalDeterminant.ModularBicirculant

/-!
# Kernel evaluation of bicirculant certificates

The input consists of two binary masks, a modulus, a root of unity and the
claimed determinant. All finite sums and products in the modular Fourier
formula are evaluated with natural number arithmetic.
-/

set_option autoImplicit false

namespace TruthMines.HadamardMaximalDeterminant.BicirculantCertificate

open ModularFourier

variable {m p : ℕ}

def sumNat (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => Nat.add (sumNat f n) (f n)

def prodMod (p : ℕ) (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => Nat.mod (Nat.mul (prodMod p f n) (f n)) p

def allTrue (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n + 1 => Bool.and (f n) (allTrue f n)

theorem cast_sumNat (f : ℕ → ℕ) :
    (sumNat f m : ZMod p) = ∑ i : Fin m, (f i.val : ZMod p) := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (f j : ZMod p))]
  induction m with
  | zero => simp [sumNat]
  | succ n ih =>
    change ((sumNat f n + f n : ℕ) : ZMod p) = _
    rw [Nat.cast_add, ih, Finset.sum_range_succ]

theorem cast_prodMod (f : ℕ → ℕ) :
    (prodMod p f m : ZMod p) = ∏ i : Fin m, (f i.val : ZMod p) := by
  rw [Fin.prod_univ_eq_prod_range (fun j => (f j : ZMod p))]
  induction m with
  | zero => simp [prodMod]
  | succ n ih =>
    change (((prodMod p f n * f n) % p : ℕ) : ZMod p) = _
    rw [ZMod.natCast_mod, Nat.cast_mul, ih, Finset.prod_range_succ]

theorem allTrue_sound {f : ℕ → Bool} (h : allTrue f m = true) {i : ℕ} (hi : i < m) :
    f i = true := by
  induction m with
  | zero => omega
  | succ n ih =>
    rw [allTrue, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl

def phase (m w i j : ℕ) : ℕ := w ^ (i * j % m)

def checkOrthogonality (m p w : ℕ) : Bool :=
  allTrue (fun i => Nat.beq (sumNat (phase m w i) m % p)
    ((if Nat.beq i 0 then m else 0) % p)) m

variable [NeZero m]

theorem orthogonality {w : ℕ} (h : checkOrthogonality m p w = true) (i : Fin m) :
    ∑ k : Fin m, character (w : ZMod p) (i * k) =
      if i = 0 then (m : ZMod p) else 0 := by
  unfold checkOrthogonality at h
  have he := allTrue_sound h i.isLt
  rw [Nat.beq_eq] at he
  have hc := congrArg (Nat.cast : ℕ → ZMod p) he
  simp only [ZMod.natCast_mod, cast_sumNat, phase, Nat.cast_pow,
    Nat.beq_eq, Nat.cast_ite, Nat.cast_zero] at hc
  simpa only [character, Fin.val_mul, Fin.val_eq_zero_iff] using hc

/-- Bit j set means a minus sign at index j, starting at index zero. -/
def positiveBit (mask j : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.div mask (Nat.pow 2 j)) 2) 0

def signs (m mask : ℕ) (i : Fin m) : ℤ :=
  if positiveBit mask i.val then 1 else -1

omit [NeZero m] in
theorem isSign (mask : ℕ) (i : Fin m) : signs m mask i = 1 ∨ signs m mask i = -1 := by
  unfold signs
  split <;> simp

def coefficient (p mask j : ℕ) : ℕ :=
  if positiveBit mask j then 1 else Nat.sub p 1

omit [NeZero m] in
theorem cast_coefficient (hp : 0 < p) (mask : ℕ) (i : Fin m) :
    (coefficient p mask i.val : ZMod p) = (signs m mask i : ZMod p) := by
  unfold coefficient signs
  split
  · simp
  · change ((p - 1 : ℕ) : ZMod p) = _
    rw [Nat.cast_sub hp, ZMod.natCast_self]
    simp

def spectrum (m p w mask u : ℕ) : ℕ :=
  sumNat (fun j => coefficient p mask ((m - j) % m) * phase m w j u) m *
    sumNat (fun j => coefficient p mask j * phase m w j u) m

theorem cast_spectrum (hp : 0 < p) (w mask : ℕ) (u : Fin m) :
    (spectrum m p w mask u.val : ZMod p) = powerSpectrum (w : ZMod p) (signs m mask) u := by
  have hneg (j : Fin m) : (m - j.val) % m = (-j).val := by
    rw [← zero_sub, Fin.val_sub, Fin.val_zero, add_zero]
  simp only [spectrum, Nat.cast_mul, cast_sumNat, phase,
    Nat.cast_pow, hneg, cast_coefficient hp, powerSpectrum,
    transform, character, Fin.val_mul]

def residue (m p w a b : ℕ) : ℕ :=
  prodMod p (fun u => spectrum m p w a u + spectrum m p w b u) m

theorem verify {a b w D : ℕ} (hsize : D + (m + m).factorial < p)
    (hcop : Nat.Coprime m p) (hroot : w ^ m % p = 1)
    (hortho : checkOrthogonality m p w = true) (hres : residue m p w a b = D) :
    (evenBicirculant (signs m a) (signs m b)).det.natAbs = D := by
  have hp : 0 < p := by omega
  have hw : (w : ZMod p) ^ m = 1 := by
    rw [← Nat.cast_pow, ← ZMod.natCast_mod, hroot, Nat.cast_one]
  have hu := isUnit_det_table hw ((ZMod.isUnit_iff_coprime m p).mpr hcop)
    (orthogonality hortho)
  apply exact_evenBicirculant (isSign a) (isSign b) hsize
  rw [det_gramSum hw hu, ← hres]
  simp only [residue, cast_prodMod, Nat.cast_add, cast_spectrum hp]

end TruthMines.HadamardMaximalDeterminant.BicirculantCertificate
