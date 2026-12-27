module
public import Scratch15.ConeFourier

/-! Checks for the odd quadratic twist on a plane cubic. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace Projection.PairMass

/-- Partial root sum with one contribution from each level reached.
This is evaluated before integrating over points. -/
def layer (n : ℕ) : ℤ := ∑ j ∈ Finset.range n, (-1:ℤ)^(j+1)

theorem layer_succ (n : ℕ) : layer (n+1) = layer n + (-1:ℤ)^(n+1) :=
  Finset.sum_range_succ _ _

theorem same_discs (a b : ℕ) : layer (a + 2*b) = layer a := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [show a+2*(b+1) = a+2*b+1+1 by omega, layer_succ,layer_succ,ih,
      pow_succ (-1:ℤ) (a+2*b+1)]
    ring

/-- The F_p-rational points in the conjugate pair, if present, occur
twice. The root of odd multiplicity is preserved even on collision. -/
theorem odd_root {B : Type*} [DecidableEq B] (z : B) (m : B → ℕ) (x : B) :
    Odd ((if x = z then 1 else 0) + 2 * m x) ↔ x = z := by
  constructor
  · rintro ⟨a,ha⟩
    by_contra h
    rw [ite_eq_right h] at ha
    omega
  · intro h
    rw [ite_eq_left h, add_comm]
    exact ⟨m x,rfl⟩

theorem inert {K : Type*} [Field K] (q : K) (hn : 1+q ≠ 0) :
    (1+q)*(1-q/(1+q)) = 1 := by
  field_simp
  ring

theorem inert_shift {K : Type*} [Field K] (q : K) (hn : 1+q ≠ 0) (n : ℕ) :
    (1+q) * ((∑ i ∈ Finset.range n, (-q)^(i+1)) + (-q)^(n+1)/(1+q)) = -q := by
  have h := ConeFourier.one_root (-q) (by simpa using hn) n
  simpa using h

section
variable {K : Type*} [Field K]

/-- The even multiples at an inert place have primitive factor 1.
The odd ones have factor -q^2. -/
def inertRay (q : K) : ℕ → K
  | 0 => 1
  | k+1 => 1-q^2 - inertRay q k

theorem inert_even (q : K) (n : ℕ) : inertRay q (2*n) = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [show 2*(n+1) = 2*n+1+1 by omega,inertRay,inertRay,ih]; ring

theorem inert_odd (q : K) (n : ℕ) : inertRay q (2*n+1) = -q^2 := by
  rw [inertRay,inert_even]; ring

theorem inert_mode (q T : K) :
    ConeFourier.massNumerator q (1+q) (-T) - (1+q*T^2)*(1-q*T^2) =
      q^2*T^2*(T^2-1) := by
  unfold ConeFourier.massNumerator
  ring

theorem constant_mode (q a T : K) :
    ConeFourier.massNumerator q (1+q-a) T - (1-a*T+q*T^2)*(1-q*T^2) =
      q*T^2*(T-1)*(q*T+q-a) :=
  ConeFourier.euler_gap a q T
end

/-- The normalization for the box of logarithmic height H, after
division by the number of Selmer classes. The real period counts
all components. -/
theorem scale {A R T omega c₂ c₁₇ S : ℝ} (hA : A ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0)
    (hc : c₂ ≠ 0) (hS : S ≠ 0) :
    4/c₂ * T^2/R/S = 2*omega * (2*c₁₇/A) ↔
      A = omega * c₂ * c₁₇ * R * S / T^2 := by
  field_simp
  constructor <;> intro h <;> linarith

end Projection.PairMass
