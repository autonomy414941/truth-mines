module

public import TruthMines.TotallyRealFiniteFold.Transfer
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Signed natural coordinates in an integral basis

An input of length n in a degree d field uses 2nd natural coordinates,
two per integer coefficient. The difference map from all such tuples
is surjective. Requiring one entry of each pair to be zero makes the
lift unique, which is essential when projecting the tuple out.
-/

@[expose] public section

noncomputable section

namespace TruthMines.TotallyRealFiniteFold

open NumberField Module

variable {n d : ℕ} {K : Type*} [Field K] [NumberField K]

def slot (i : Fin n) (j : Fin d) (s : Fin 2) : Fin (n * (d * 2)) :=
  finProdFinEquiv (i, finProdFinEquiv (j, s))

def coeff (a : Fin (n * (d * 2)) → ℕ) (i : Fin n) (j : Fin d) : ℤ :=
  (a (slot i j 0) : ℤ) - a (slot i j 1)

/-- The input convention for computable enumerability is the full inverse
image under this map. The two entries at each slot may be arbitrary. -/
def decode (b : Basis (Fin d) ℤ (𝓞 K)) (a : Fin (n * (d * 2)) → ℕ) (i : Fin n) : 𝓞 K :=
  ∑ j : Fin d, coeff a i j • b j

def Reduced (a : Fin (n * (d * 2)) → ℕ) : Prop :=
  ∀ (i : Fin n) (j : Fin d), a (slot i j 0) * a (slot i j 1) = 0

def encode (b : Basis (Fin d) ℤ (𝓞 K)) (x : Fin n → 𝓞 K) (l : Fin (n * (d * 2))) : ℕ :=
  let u := finProdFinEquiv.symm l
  let v := finProdFinEquiv.symm u.2
  let c := b.repr (x u.1) v.1
  if v.2 = 0 then c.toNat else (-c).toNat

variable (b : Basis (Fin d) ℤ (𝓞 K))

omit [NumberField K] in
lemma encode_slot (x : Fin n → 𝓞 K) (i : Fin n) (j : Fin d) (s : Fin 2) :
    encode b x (slot i j s) =
      if s = 0 then (b.repr (x i) j).toNat else (-(b.repr (x i) j)).toNat := by
  simp only [encode, slot, Equiv.symm_apply_apply]

omit [NumberField K] in
lemma reduced_encode (x : Fin n → 𝓞 K) : Reduced (encode b x) := by
  intro i j
  simp only [encode_slot, ite_true, one_ne_zero, ite_false, Nat.mul_eq_zero]
  omega

omit [NumberField K] in
lemma decode_encode (x : Fin n → 𝓞 K) : decode b (encode b x) = x := by
  funext i
  have he (j : Fin d) : coeff (encode b x) i j = b.repr (x i) j := by
    simp only [coeff, encode_slot, ite_true, one_ne_zero, ite_false]
    omega
  simp only [decode, he, b.sum_repr]

omit [NumberField K] in
lemma encode_decode {a : Fin (n * (d * 2)) → ℕ} (h : Reduced a) :
    encode b (decode b a) = a := by
  funext k
  obtain ⟨⟨i, l⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨j, s⟩, rfl⟩ := finProdFinEquiv.surjective l
  change encode b (decode b a) (slot i j s) = a (slot i j s)
  have hc : b.repr (decode b a i) j = coeff a i j := by
    rw [decode, b.repr_sum_self]
  have hz := Nat.mul_eq_zero.mp (h i j)
  rw [encode_slot, hc, coeff]
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, ite_true, one_ne_zero, ite_false] <;> omega

/-- Polynomial evaluation of signed coordinates in the ring itself. -/
def assemble (z : Fin (n * (d * 2)) → 𝓞 K) (i : Fin n) : 𝓞 K :=
  ∑ j : Fin d, (z (slot i j 0) - z (slot i j 1)) * b j

omit [NumberField K] in
lemma assemble_lift (a : Fin (n * (d * 2)) → ℕ) :
    assemble b (liftNat a) = decode b a := by
  ext i
  simp [assemble, liftNat, decode, coeff, zsmul_eq_mul]

lemma reduced_lift (a : Fin (n * (d * 2)) → ℕ) :
    (∀ i : Fin n, ∀ j : Fin d,
      liftNat (K := K) a (slot i j 0) * liftNat a (slot i j 1) = 0) ↔ Reduced a := by
  simp only [Reduced, liftNat, ← Nat.cast_mul, Nat.cast_eq_zero]

end TruthMines.TotallyRealFiniteFold
