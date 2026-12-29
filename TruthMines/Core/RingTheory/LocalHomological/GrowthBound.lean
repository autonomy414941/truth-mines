module

public import TruthMines.Core.RingTheory.LocalHomological.GrowthRate

public import TruthMines.Core.RingTheory.LocalHomological.Iteration

@[expose] public noncomputable section

namespace TruthMines.Core.RingTheory.LocalHomological

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.CategoryTheory.MonoidalCategory
open IsLocalRing Finset

universe u
variable {R : Type u} [CommRing R] [IsLocalRing R] [IsNoetherianRing R]

namespace FiniteMod

/-- A terminated minimal resolution trivially satisfies any nonnegative
polynomial bound, with an exponential rate at least one. -/
theorem finiteRank_bound (X : FiniteMod R) (N : ℕ) (h : X.rank N=0) (D : ℕ)
    {r : ℝ} (hr : 1 ≤ r) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (X.rank n:ℝ) ≤ C*((n+1:ℕ):ℝ)^D*r^n := by
  let C : ℝ := (1+∑ j∈range N, (X.rank j:ℝ))
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,fun n => ?_⟩
  by_cases hn : n < N
  · have hbound : (X.rank n:ℝ) ≤ C := by
      have hs : (X.rank n:ℝ) ≤ ∑ j∈range N, (X.rank j:ℝ) :=
        single_le_sum (fun j _ => Nat.cast_nonneg (X.rank j)) (mem_range.mpr hn)
      dsimp [C]
      linarith
    have hpow : 1 ≤ ((n+1:ℕ):ℝ)^D := one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le n))
    have hr' : 1 ≤ r^n := one_le_pow₀ hr
    calc
      _ ≤ C := hbound
      _ ≤ C*((n+1:ℕ):ℝ)^D := by simpa using mul_le_mul_of_nonneg_left hpow hC.le
      _ ≤ C*((n+1:ℕ):ℝ)^D*r^n := by
        simpa using mul_le_mul_of_nonneg_left hr' (by positivity : 0 ≤ C*((n+1:ℕ):ℝ)^D)
  · rw [X.rank_zero_tail N h n (by omega),Nat.cast_zero]
    positivity

end FiniteMod

namespace MaximalGenerators

variable (G : MaximalGenerators R) (X : FiniteMod R)

/-- The exponent is explicit in the ring-only Koszul and residue data.
No finiteness of complexity, curvature separation, or relation on the
syzygy category is assumed. -/
theorem bound (r : ℝ) (hr : 1 ≤ r) (hu : SubexpUpper (normalized (bettiSeq X) r)) :
    ∃ C : ℝ, 0 < C ∧ ∀ n, (X.rank n:ℝ) ≤ C*((n+1:ℕ):ℝ)^G.polynomialDegree*r^n := by
  by_cases hz : ∃ n, X.rank n=0
  · obtain ⟨N,hN⟩ := hz
    exact X.finiteRank_bound N hN G.polynomialDegree hr
  have hb : ∀ n, 0 < (X.rank n:ℝ) := by
    intro n
    exact_mod_cast Nat.pos_of_ne_zero (fun he => hz ⟨n,he⟩)
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  by_contra! h
  have hm : UnboundedMoment (normalized (bettiSeq X) r) G.polynomialDegree := by
    intro C hC
    obtain ⟨n,hn⟩ := h C hC
    exact ⟨n,(lt_div_iff₀ (pow_pos hr' n)).2 hn⟩
  obtain ⟨A,hA⟩ := exists_bettiMean_polynomial hb hr' hu G.polynomialDegree hm
  exact G.impossible_vanishing X hb hr' hu A hr
    (G.iter_vanishes X hb hr' hu A hA)

end MaximalGenerators

/-- Universal polynomial multiplicity at every exponential upper growth
rate for native local Betti numbers. In particular, a finite module with
subexponential Betti growth has polynomially bounded Betti numbers. -/
theorem uniformPolynomialMultiplicity :
  ∀ (R : Type u) [CommRing R] [IsLocalRing R] [IsNoetherianRing R],
    ∃ D : ℕ,
      ∀ (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M],
        (∀ n : ℕ, bettiLength R M n ≠ ⊤) ∧
        ∀ r : ℝ, 1 ≤ r → exponentialUpperRate (betti R M) r →
          ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ,
            (betti R M n : ℝ) ≤ C * ((n+1 : ℕ) : ℝ)^D * r^n := by
  intro R _ _ _
  let G := maximalGenerators R
  refine ⟨G.polynomialDegree,?_⟩
  intro M _ _ _
  let X : FiniteMod R := FiniteMod.mk (ModuleCat.of R M) inferInstance
  have hlen n : bettiLength R M n=(X.rank n:ℕ∞) := X.bettiLength_eq_rank n
  have hβ n : betti R M n=X.rank n := X.betti_eq_rank n
  refine ⟨fun n => by rw [hlen]; simp,?_⟩
  intro r hr hupper
  have hr' : 0 < r := lt_of_lt_of_le zero_lt_one hr
  have hu : SubexpUpper (normalized (bettiSeq X) r) := by
    intro γ hγ
    obtain ⟨C,hC,hC'⟩ := hupper γ hγ
    refine ⟨C,hC,fun n => ?_⟩
    have h := hC' n
    rw [hβ,mul_pow] at h
    apply (div_le_iff₀ (pow_pos hr' n)).2
    change (X.rank n:ℝ) ≤ C*γ^n*r^n
    calc
      _ ≤ C*(r^n*γ^n) := h
      _ = _ := by ring
  obtain ⟨C,hC,hB⟩ := G.bound X r hr hu
  exact ⟨C,hC,fun n => by rw [hβ]; exact hB n⟩


end TruthMines.Core.RingTheory.LocalHomological
