module

public import TruthMines.Results.TwistDivisors.Polar.Parameters

/-! # Realizing the signed displacement by a single sequence of prime traces -/

@[expose] public section
noncomputable section

namespace TruthMines.Results.TwistDivisors.Polar

open TruthMines.Results.HybridDensity
open Complex Filter Set Topology
open scoped ComplexConjugate

open Arch LocalTheory Boundary
open scoped Classical

def ratio (a : ℝ) (s : ℂ) := (s - 1/2 - a) / (s - 1/2)

def localFactor (n : ℕ) (t : Nat.Primes → ℝ) (i : Twist) (s : ℂ) (p : Nat.Primes) :=
  (block (2*n) (t p) (Cross.atPrime i p s))⁻¹

/-- The auxiliary completion has its zeros on the critical line.
Its product formula has precisely one rational correction per twist. -/
structure Realized (n L : ℕ) {c : ℝ} (A : Step c) where
  rank : 8 ≤ n
  weight : 2 ≤ (L : ℝ)
  t : Nat.Primes → ℝ
  small : ∀ p, Allowed (1/6) p (t p)
  Lam : Twist → ℂ → ℂ
  Lam_entire : ∀ i, Differentiable ℂ (Lam i)
  Lam_fe : ∀ i s, Lam i s = sign n i * Lam (dual i) (1-s)
  Lam_conj : ∀ i s, Lam (dual i) (conj s) = conj (Lam i s)
  Lam_zero_re : ∀ i {s : ℂ}, Lam i s = 0 → s.re = 1/2
  Lam_deriv_ne : ∀ i {s}, Lam i s = 0 → deriv (Lam i) s ≠ 0
  upper : ∀ i (s : ℂ), 1/2 ≤ s.re → ‖Lam i s‖ ≤
    2 * Real.exp (System.contourCost (1/6) + 1/8 * ℓ L i s.im) * ‖G n L i s‖
  product : ∀ i (s : ℂ), 2/3 < s.re →
    ∃ w, HasProd (localFactor n t i s) w ∧ G n L i s * w = Lam i s * ratio (A.a i) s

variable {n L : ℕ} {hn : 8 ≤ n} {c : ℝ}
variable (hL : Large hn L) (hc : Tiny c) (A : Step c)

lemma input_eq (i : Twist) (z : ℂ) :
    (system hL hc A).first i z = raw A i z := by
  exact tsum_congr fun p => (mul_assoc (U A p : ℂ) (i.χ p) _).symm

lemma normalize (V : Profile) (i : Twist) (s : ℂ) (hs : 1/2 ≤ s.re) :
    ‖(system hL hc A).Lam (frame hL) V i s‖ ≤
      2 * Real.exp (System.contourCost (1/6) + 1/8 * ℓ L i s.im) * ‖G n L i s‖ := by
  have he := (system hL hc A).half_plane (frame hL) V i (z := s-1/2) (by norm_num;linarith)
  change _ ≤ 2 * _ * ‖G n L i (1/2 + (s-1/2))‖ at he
  rw [add_sub_cancel, show (s-1/2).im = s.im by simp] at he
  exact he

lemma block_product {V : Profile} (hv : (system hL hc A).Solves (frame hL) V)
    (i : Twist) (s : ℂ) (hs : 2 / 3 < s.re) :
    ∃ w, HasProd (localFactor n ((system hL hc A).trace V) i s) w ∧ G n L i s * w =
      (system hL hc A).Lam (frame hL) V i s * ratio (A.a i) s := by
  let z := s-1/2
  have hz : 1/6 < z.re := by unfold z; norm_num;linarith
  have he : 1/2 + z = s := add_sub_cancel _ _
  obtain ⟨w, hw, h₀⟩ := (system hL hc A).product (frame hL) V hv i hz
  rw [he] at hw
  have h₁ : cexp ((system hL hc A).first i z - (system hL hc A).offset i z) = ratio (A.a i) s := by
    rw [input_eq]
    exact exp_raw_sub A Cross.kernel Cross.cost_pos.le hc.positive.le hc.narrow i hz
  rw [h₁, show (frame hL).factor i z = G n L i s from congrArg (G n L i) he] at h₀
  refine ⟨w, hw.congr_fun fun p => ?_, h₀⟩
  have ha := arg_le i p (z := z) (by unfold lo;linarith)
  rw [he] at ha
  exact (polynomial_eval (show 8 ≤ 2*n by omega) le_rfl ((system hL hc A).allowed V p) ha).symm

theorem realize (hL : Large hn L) (hc : Tiny c) (A : Step c) :
    Nonempty (Realized n L A) := by
  let S := system hL hc A
  let F := frame hL
  obtain ⟨V,hv⟩ := S.solve F
  exact ⟨⟨hn,hL.room.weight,S.trace V,S.allowed V,S.Lam F V,S.Lam_entire F V,
    S.Lam_fe F V,S.Lam_conj F V,fun i _ => S.Lam_zero_re F V i,
    fun i _ => S.Lam_deriv_ne F V i,normalize hL hc A V,block_product hL hc A hv⟩⟩

end TruthMines.Results.TwistDivisors.Polar
