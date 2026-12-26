module

public import TruthMines.Results.TwistDivisors.Euler.Interchange
public import TruthMines.Results.TwistDivisors.Euler.Pole

/-! # Exact agreement between the prime logarithm and the Cauchy transform -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Boundary

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch Cross Data LocalTheory
open scoped Classical

variable {L : ℕ} {h : ℝ}

lemma prime_product (h : ℝ) (x : Index) (i : Twist) (z : ℂ) (p : Nat.Primes) :
    prime h p x * atPrime i p (1/2+z) =
      primeTerm i x.1 (1+z-point h x) p - primeTerm i (dual x.1) (1+z+point h x) p := by
  rw [prime,atPrime,primeTerm,primeTerm,dual_val,conj_conj,
    show -(1+z-point h x) = point h x - 1/2 + -(1/2+z) by ring,
    show -(1+z+point h x) = -point h x - 1/2 + -(1/2+z) by ring,
    cpow_add _ _ (prime_ne_zero _),cpow_add _ _ (prime_ne_zero _)]
  ring

lemma sum_primeTerm (i j : Twist) {u : ℂ} (hu : 1 < u.re) : Summable (primeTerm i j u) :=
  (summable_log_rpow hu).of_norm_bounded fun p => term_bound i j p le_rfl

lemma diagonal (hh : 0 < h) (x : Index) (i : Twist) {z : ℂ} (hz : h < z.re) :
    ∑' p, prime h p x * atPrime i p (1/2+z) =
      probe Cross.kernel h i z x + pole h i z x + pole h (dual i) (-z) x := by
  have hl : 1 < (1+z-point h x).re := by simp [point];linarith
  have hr : 1 < (1+z+point h x).re := by simp [point];linarith
  simp_rw [prime_product]
  rw [(sum_primeTerm i x.1 hl).tsum_sub (sum_primeTerm i (dual x.1) hr), probe,
    Cross.kernel.sum_eq i x.1 _ hl, Cross.kernel.sum_eq i (dual x.1) _ hr, pole,pole,
    show 1+z-point h x-1 = z - point h x by ring,
    show 1+z+point h x-1 = z + point h x by ring,
    show -z-point h x = -(z+point h x) by ring,div_neg]
  have he : (i = dual x.1) = (dual i = x.1) := by
    apply propext
    constructor <;> rintro h₁
    · rw [h₁,dual_dual]
    · rw [← h₁,dual_dual]
  simp_rw [he]
  split_ifs <;> ring

namespace System

variable {A : System L h} {F : Frame L h} {V : Profile}

lemma recover (hv : A.Solves F V) (i : Twist) {z : ℂ} (hz : h < z.re) :
    HasSum (fun p => (increment h L V p : ℂ) * atPrime i p (1/2+z))
      (pair L V (probe Cross.kernel h i z) + A.paired F V h i z) := by
  have he := prime_interchange A.base A.pos V i hz
  have hh := A.pos
  have ht := probe_test Cross.kernel A.base A.pos A.width Cross.cost_pos.le i
    (z := z) (by unfold Polar.lo; linarith)
  have hz' : (-z).re ≠ h := by rw [neg_re]; linarith
  have h₁ := pole_test A.base i hz.ne'
  have h₂ := pole_test A.base (dual i) hz'
  simp_rw [fun x => diagonal hh x i hz] at he
  rwa [pair_add A.base (ht.add h₁) h₂, pair_add A.base ht h₁,
    pole_value hv i hz.ne', pole_value hv (dual i) hz',add_assoc] at he

end System

end TruthMines.Results.TwistDivisors.Boundary
