module

public import TruthMines.Results.TwistDivisors.Selberg.PrimeValues
public import TruthMines.Results.TwistDivisors.Selberg.Spectrum
public import TruthMines.Results.TwistDivisors.Polar.Move

/-! # The twisted Dirichlet series of each block -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Selberg

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Polar LocalTheory Cross ArithmeticFunction

structure Series (f : Coeff) : Prop where
  ramanujan : Ramanujan f
  euler : Euler f
  converges : Converges f

lemma Series.one : Series 1 :=
  ⟨ramanujan_one,euler_one,fun s _ => (one_series s).1⟩

lemma Series.mul {f g : Coeff} (hf : Series f) (hg : Series g) : Series (f*g) :=
  ⟨hf.ramanujan.mul hg.ramanujan,hf.euler.mul hg.euler hf.converges hg.converges,
    hf.converges.mul hg.converges⟩

lemma linear_product {m : ℕ} (f : Fin m → Coeff) (hf : ∀ j, Linear (f j))
    (i : Twist) (S : Finset (Fin m)) :
    Series (twist (∏ j ∈ S, f j) i) ∧
    ∀ s : ℂ, 1 < s.re → HasProd (fun p : Nat.Primes =>
      ∏ j ∈ S, (1 - f j p * atPrime i p s)⁻¹) (LSeries (twist (∏ j ∈ S, f j) i) s) := by
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty,twist_one]
    exact ⟨Series.one, fun s _ => by rw [(one_series s).2]; exact hasProd_one⟩
  | @insert j S hj ih =>
    simp only [Finset.prod_insert hj,twist_mul]
    have h₀ := (hf j).twist_linear i
    have hu : Series (twist (f j) i) := ⟨h₀.ramanujan,h₀.euler,h₀.converges⟩
    refine ⟨hu.mul ih.1,fun s hs => ?_⟩
    rw [LSeries_mul' (hu.converges _ hs) (ih.1.converges _ hs)]
    exact ((h₀.euler_prod s hs).mul (ih.2 s hs)).congr_fun fun p =>
      by rw [twist_value,atPrime,mul_assoc]

variable {n L : ℕ} {c : ℝ} {A : Step c}

structure Represents (R : Realized n L A) (f : Coeff) : Prop where
  data : ∀ i, Series (twist f i)
  agrees : ∀ i (s : ℂ), 1 < s.re → R.moved i s = G n L i s * LSeries (twist f i) s

theorem coefficients (R : Realized n L A) (he : Even n) : ∃ f, Represents R f := by
  have hm : 2 ≤ 2*n := by have := R.rank;omega
  have ht (p : Nat.Primes) : |R.t p| < 1 := lt_of_le_of_lt ((R.small p).small le_rfl) (by norm_num)
  choose a ha hb using fun p => spectrum hm (ht p)
  choose f hf hg using fun j => from_primes (fun p => a p j) fun p => (ha p j).le
  have h (i : Twist) := linear_product f hf i Finset.univ
  refine ⟨_,⟨fun i => (h i).1,fun i s hs => ?_⟩⟩
  obtain ⟨w,hw,heq⟩ := R.euler he i s (by linarith)
  have h₁ : HasProd (localFactor n R.t i s) (LSeries (twist (∏ j, f j) i) s) :=
    ((h i).2 s hs).congr_fun fun p => by
      rw [localFactor,hb p,← Finset.prod_inv_distrib]
      simp_rw [hg]
  rw [heq, hw.unique h₁]

end TruthMines.Results.TwistDivisors.Selberg
