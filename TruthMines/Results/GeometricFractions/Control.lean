module

public import TruthMines.Results.GeometricFractions.RealBounds
public import TruthMines.Results.GeometricFractions.QuadraticField
public import TruthMines.Results.GeometricFractions.Estimates

/-!
# Simultaneous growth bounds at both real embeddings

A fixed denominator throughout a sequence is allowed. The estimates
on a product or sum keep the constants independent of the index.
-/

@[expose] public section
noncomputable section

namespace TruthMines.GeometricFractions

open Filter Finset
open scoped Polynomial
open scoped Classical Topology
open TruthMines.SparseFractions

open Asymptotics

variable {a : ℤ} {K : Type} [Field K] {r : Root a K} {f g : ℕ → K} {B C : ℕ → ℝ}

def Control (r : Root a K) (B : ℕ → ℝ) (f : ℕ → K) :=
  ∃ d : ℤ, d ≠ 0 ∧ ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n in atTop, Box r (M * B n) (d * f n)

namespace Control

theorem of_box (h : ∀ n, Box r (B n) (f n)) : Control r B f :=
  ⟨1,one_ne_zero,1,zero_le_one,Eventually.of_forall fun n => by simpa using h n⟩

theorem const (hr : Generated r) (x : K) : Control r (fun _ => 1) (fun _ => x) := by
  obtain ⟨d,hd,z,hz⟩ := hr x
  exact ⟨d,hd,max |r.σ (d*x)| |r.σ z|,(abs_nonneg _).trans (le_max_left ..),
    Eventually.of_forall fun _ => ⟨z,hz,by rw [mul_one]; exact le_max_left ..,
      by rw [mul_one]; exact le_max_right ..⟩⟩

theorem mono (h : Control r B f) (he : ∀ᶠ n in atTop, B n ≤ C n) : Control r C f := by
  obtain ⟨d,hd,M,hM,hx⟩ := h
  refine ⟨d,hd,M,hM,?_⟩
  filter_upwards [hx,he] with n hn hm
  exact hn.mono (mul_le_mul_of_nonneg_left hm hM)

theorem add (h : Control r B f) (g' : Control r B g) : Control r B (fun n => f n + g n) := by
  obtain ⟨d,hd,M,hM,hx⟩ := h
  obtain ⟨e,he,N,hN,hy⟩ := g'
  refine ⟨d*e,mul_ne_zero hd he,|(e : ℝ)| * M+|(d : ℝ)| * N,by positivity,?_⟩
  filter_upwards [hx,hy] with n hn hm
  rw [Int.cast_mul,show (d : K)*e*(f n+g n) = e*(d*f n)+d*(e*g n) by ring,add_mul,
    mul_assoc,mul_assoc]
  exact ((Box.int r e).mul hn).add ((Box.int r d).mul hm)

theorem mul (h : Control r B f) (g' : Control r C g) :
    Control r (fun n => B n * C n) (fun n => f n * g n) := by
  obtain ⟨d,hd,M,hM,hx⟩ := h
  obtain ⟨e,he,N,hN,hy⟩ := g'
  refine ⟨d*e,mul_ne_zero hd he,M*N,by positivity,?_⟩
  filter_upwards [hx,hy] with n hn hm
  rw [Int.cast_mul,mul_mul_mul_comm,mul_mul_mul_comm (d : K) (e : K)]
  exact hn.mul hm

theorem pow (h : Control r B f) (k : ℕ) :
    Control r (fun n => B n ^ k) (fun n => f n ^ k) := by
  obtain ⟨d,hd,M,hM,hx⟩ := h
  refine ⟨d^k,pow_ne_zero _ hd,M^k,by positivity,?_⟩
  filter_upwards [hx] with n hn
  simpa only [Int.cast_pow,mul_pow] using hn.pow k

theorem sum {J : Type} {s : Finset J} {F : J → ℕ → K}
    (h : ∀ i ∈ s, Control r B (F i)) : Control r B (fun n => ∑ i ∈ s, F i n) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    refine ⟨1,one_ne_zero,0,le_rfl,Eventually.of_forall fun n => ?_⟩
    simpa using Box.int r 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem bound (h : Control r B f) : (fun n => r.σ (f n)) =O[atTop] B := by
  obtain ⟨d,hd,M,hM,hx⟩ := h
  apply IsBigO.of_bound M
  filter_upwards [hx] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  have hle := hn.upper
  rw [map_mul,map_intCast,abs_mul] at hle
  have hd' : 1 ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd
  exact (le_mul_of_one_le_left (abs_nonneg _) hd').trans
    (hle.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hM))

/-- The estimate may use a test function agreeing with the controlled
quantity only at selected indices. -/
theorem zero_of_test [CharZero K] (h : Control r B f) {v : ℕ → ℝ}
    (ht : Tendsto (fun n => |v n| * B n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, r.σ (f n) = v n → f n = 0 := by
  obtain ⟨d,hd,M,_,hx⟩ := h
  have ht' := ht.const_mul (|(d : ℝ)| * M)
  rw [mul_zero] at ht'
  filter_upwards [hx,ht'.eventually (gt_mem_nhds zero_lt_one)] with n hn hl hv
  by_contra he
  have hle := hn.lower (mul_ne_zero (show (d : K) ≠ 0 by exact_mod_cast hd) he)
  rw [map_mul,map_intCast,abs_mul,hv,mul_mul_mul_comm] at hle
  exact hl.not_ge hle

theorem zero [CharZero K] (h : Control r B f)
    (ht : Tendsto (fun n => |r.σ (f n)| * B n) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, f n = 0 :=
  (h.zero_of_test ht).mono fun _ he => he rfl

end Control

end TruthMines.GeometricFractions
