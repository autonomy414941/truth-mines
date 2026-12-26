module

public import TruthMines.Results.PositiveTwists.GammaFamily

/-! # The exact logarithmic ratio to the three native reference products -/

@[expose] public section

noncomputable section

namespace TruthMines.Results.PositiveTwists

open Filter Topology Set MeasureTheory Complex DirichletCharacter TruthMines.Core.NumberTheory.Analytic TruthMines.Core.NumberTheory.Analytic.DirichletAFE
open scoped ComplexConjugate

namespace Infinity

open scoped Classical

variable {ℓ : Nat.Primes} {b : ℕ} {s z : ℂ} {U : ℝ}

def native {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  conductor q s + factor χ s

def slopeAt {q : ℕ} (χ : DirichletCharacter ℂ q) (s : ℂ) :=
  (Real.log q:ℂ)/2 + psi χ s

theorem native_deriv {q : ℕ} (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    HasDerivAt (native χ) (slopeAt χ s) s :=
  (conductor_deriv _ _).add (factor_deriv _ hs)

theorem native_conj {q : ℕ} (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    native χ⁻¹ (conj s) = conj (native χ s) := by
  rw [native, native, conductor_conj, factor_conj _ hs, map_add]

theorem native_exp {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hs : 0 < s.re) :
    exp (native χ s) = archFactor χ s := by
  rw [native, exp_add, conductor_exp, factor_exp χ hs, archFactor]

def sourceArch (Q : Quadratic ℓ) (i : Idx ℓ) (s : ℂ) : ℂ :=
  match i.1 with
  | .std => archFactor (joint Q.χ i.2.η) s
  | .sym => archFactor i.2.η s
  | .alt => 1

def sourceLog (Q : Quadratic ℓ) (i : Idx ℓ) (s : ℂ) : ℂ :=
  match i.1 with
  | .std => native (joint Q.χ i.2.η) s
  | .sym => native i.2.η s
  | .alt => 0

def sourceDeriv (Q : Quadratic ℓ) (i : Idx ℓ) (s : ℂ) : ℂ :=
  match i.1 with
  | .std => slopeAt (joint Q.χ i.2.η) s
  | .sym => slopeAt i.2.η s
  | .alt => 0

variable (Q : Quadratic ℓ) (i : Idx ℓ)

theorem source_deriv (hs : 0 < s.re) :
    HasDerivAt (sourceLog Q i) (sourceDeriv Q i s) s := by
  rcases i with ⟨v,w⟩
  cases v
  · exact native_deriv (joint Q.χ w.η) hs
  · exact native_deriv w.η hs
  · exact hasDerivAt_const _ _

theorem source_conj (hs : 0 < s.re) : sourceLog Q (turn i) (conj s) = conj (sourceLog Q i s) := by
  rcases i with ⟨v,w⟩
  cases v
  · have he := native_conj (joint Q.χ w.η) hs
    rw [joint_inv, Q.inv] at he
    exact he
  · exact native_conj w.η hs
  · exact (map_zero _).symm

theorem source_exp (hs : 0 < s.re) : exp (sourceLog Q i s) = sourceArch Q i s := by
  rcases i with ⟨v,w⟩
  cases v
  · exact native_exp (joint Q.χ w.η) hs
  · exact native_exp w.η hs
  · exact exp_zero

def ratioLog (Q : Quadratic ℓ) (b : ℕ) (U : ℝ) (i : Idx ℓ) (z : ℂ) :=
  fullLog b U i (1/2+z) - sourceLog Q i (1/2+z)

variable (b : ℕ) (U : ℝ)

/-- The reference cancels exactly including its archimedean factor. -/
theorem ratio_exp (hs : 0 < s.re) :
    sourceArch Q i s * exp (ratioLog Q b U i (s-1/2)) = i.1.arch b U i.2 s := by
  rw [ratioLog, add_sub_cancel, exp_sub, ← source_exp Q i hs, mul_div_cancel₀ _ (exp_ne_zero _),
    full_exp b U i hs]

theorem ratio_deriv (hz : 0 < (1/2+z).re) :
    HasDerivAt (ratioLog Q b U i) (fullDeriv b U i (1/2+z) - sourceDeriv Q i (1/2+z)) z := by
  have h := ((full_deriv b U i hz).sub (source_deriv Q i hz)).comp_of_eq z
    ((hasDerivAt_id z).const_add (1/2:ℂ)) rfl
  rw [mul_one] at h
  exact h

theorem ratio_conj (hz : 0 < (1/2+z).re) :
    ratioLog Q b U (turn i) (conj z) = conj (ratioLog Q b U i z) := by
  rw [ratioLog, ratioLog, map_sub, ← full_conj b U i hz, ← source_conj Q i hz, map_add,
    map_div₀, map_one, map_ofNat]

end Infinity

end TruthMines.Results.PositiveTwists
