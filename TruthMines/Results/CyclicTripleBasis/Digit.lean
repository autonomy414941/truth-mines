module

public import TruthMines.Results.CyclicTripleBasis.Columns
public import TruthMines.Results.CyclicTripleBasis.Images

/-! # Small input digits and their sum and difference codes -/

@[expose] public section

namespace TruthMines.Results.CyclicTripleBasis

variable {N : ℕ}

def dig (x : Fin N) : ℤ := x.val
def delta (x y : Fin N) : ℤ := dig x - dig y

lemma delta_small (x y : Fin N) : |delta x y| < N := by
  rw [abs_lt]
  unfold delta dig
  omega

@[simp] lemma delta_zero {x y : Fin N} : delta x y = 0 ↔ x = y := by
  simp [delta, dig, sub_eq_zero, Fin.ext_iff]

def sumCode (x : Fin N × Fin N) : Fin (2 * N) :=
  ⟨x.1.val + x.2.val, by omega⟩

def diffCode (x y : Fin N) : Fin (2 * N) :=
  ⟨x.val + N - y.val, by omega⟩

lemma sumCode_eq {x y : Fin N × Fin N} (h : sumCode x = sumCode y) :
    dig x.1 + dig x.2 = dig y.1 + dig y.2 := by
  have H := congrArg Fin.val h
  simp only [sumCode] at H
  unfold dig
  omega

lemma diffCode_eq {x y a b : Fin N} (h : diffCode x y = diffCode a b) :
    delta x y = delta a b := by
  have H := congrArg Fin.val h
  simp only [diffCode] at H
  unfold delta dig
  omega

lemma cast_diff_dvd {p : ℕ} {a b : ℤ} (h : (a : ZMod p) = (b : ZMod p)) :
    (p : ℤ) ∣ a - b :=
  (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp h.symm

lemma row3_dvd {p : ℕ} {a b c : ℤ} {u v w x y z : Fin N}
    (h : ((a * dig u : ℤ) : ZMod p) + (b * dig v : ℤ) + (c * dig w : ℤ) =
      (a * dig x : ℤ) + ((b * dig y : ℤ) : ZMod p) + (c * dig z : ℤ)) :
    (p : ℤ) ∣ a * delta u x + b * delta v y + c * delta w z := by
  rw [show a * delta u x + b * delta v y + c * delta w z =
    (a * dig u + b * dig v + c * dig w) - (a * dig x + b * dig y + c * dig z)
    by unfold delta; ring]
  apply cast_diff_dvd
  simpa only [Int.cast_add] using h

end TruthMines.Results.CyclicTripleBasis
