module

public import TruthMines.BiquadraticDicksonK3.LocalComparison
public import TruthMines.BiquadraticDicksonK3.Alignment
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic.NormNum

/-!
# Comparison directly from the finite character sums

Take the same primitive fortieth root for the two primes in an
algebraic closure of the comparison field. The ratio products,
for every positive power, have an irreducible quartic in the first
case and a separable split quartic in the second. This statement
uses just the finite sums and makes no cohomological assumption.
-/

@[expose] public section
noncomputable section

namespace TruthMines.BiquadraticDicksonK3

namespace Sample

variable {K L : Type*} [Field K] [Field L]

def input (p g t : ℕ) (z : K) : K :=
  2 * (charSum p g t z * charSum p g t z⁻¹ - 2*p)

def fromSums (p g n : ℕ) (z : K) : Polynomial K :=
  tensorPoly (powerTrace (input p g 2 z) (2*p) n) (powerTrace (input p g 8 z) (2*p) n)

theorem map_seq (i : K →+* L) (a m : K) (n : ℕ) :
    i (seq a m n) = seq (i a) (i m) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [seq]
  | one => simp [seq]
  | more n ih ih' =>
    rw [seq_step, map_sub, map_mul, map_mul, map_pow, ih, ih', seq_step]

theorem map_tensor (i : K →+* L) (s t : K) :
    (tensorPoly s t).map i = tensorPoly (i s) (i t) := by
  simp [tensorPoly, map_ofNat]

theorem fromSums_map {p g k : ℕ} {u v : Coordinates} {z : L} (h : TraceData p g k u v z)
    (i : K →+* L) {x y : K} (hx : xval z = i x) (hy : yval z = i y) (n : ℕ) :
    (spectrum u v p n x y).map i = fromSums p g n z := by
  rw [spectrum, map_tensor, fromSums, input, input, h.first, h.second, hx, hy]
  simp [powerTrace, powerNumer, map_seq, Coordinates.atPoint, map_ofNat]

abbrev LocalClosure := AlgebraicClosure ℚ_[449]

/-- All comparisons use a single choice of the primitive character
and a single embedding of the real field. -/
theorem character_comparison :
    ∃ z : LocalClosure, IsPrimitiveRoot z 40 ∧
    TraceData 41 6 4 first41 second41 z ∧ TraceData 281 3 32 first281 second281 z ∧
    ∀ n : ℕ, 0 < n → ∃ F G : Polynomial ℚ_[449],
      F.natDegree = 4 ∧ G.natDegree = 4 ∧ Irreducible F ∧ G.Splits ∧ G.Separable ∧
      F.map (algebraMap ℚ_[449] LocalClosure) = fromSums 41 6 n z ∧
      G.map (algebraMap ℚ_[449] LocalClosure) = fromSums 281 3 n z := by
  obtain ⟨x,y,hx,hy,he⟩ := two_prime_comparison
  let i := algebraMap ℚ_[449] LocalClosure
  have h₁ : i x ^ 2 = 2 := by rw [← map_pow, hx, map_ofNat]
  have h₂ : i y ^ 2 = 5 := by rw [← map_pow, hy, map_ofNat]
  obtain ⟨z,hz,ex,ey⟩ := align h₁ h₂
  refine ⟨z,hz,trace41 hz,trace281 hz,?_⟩
  intro n hn
  obtain ⟨hF,hG,hs⟩ := he n hn
  exact ⟨_,_,tensor_degree _ _,tensor_degree _ _,hF,hG,hs,
    fromSums_map (trace41 hz) i ex ey n, fromSums_map (trace281 hz) i ex ey n⟩

end Sample


end TruthMines.BiquadraticDicksonK3
