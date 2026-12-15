import TruthMines.SubcubicSynchronization.Uniform

/-!
# A kernel criterion for the full subcubic problem

The near-invariance condition is quantitative both at short times and
at arbitrarily long times. For the reverse implication the diagonal
alone detects concentration at the endpoint of a reset word.
-/

open Finset TruthMines.CernyCubicResetBound

namespace TruthMines.SubcubicSynchronization

universe u v

variable {Q : Type u} {α : Type v} [Fintype Q] [DecidableEq Q]
  {A : Automaton Q α} {k : ℕ}

/-- A test at each state and a single starting mass for all the tests. -/
structure Certificate (A : Automaton Q α) (k : ℕ) (p : Q → ℝ) (K : Q → Q → ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ p x
  cap : ∀ x, p x ≤ 9
  large : (Fintype.card Q : ℝ) ≤ 2 * k * total p
  positive : ∀ x y, 0 ≤ K x y
  symm : ∀ x y, K x y = K y x
  bounded : ∀ x y, K x y ≤ 1
  triangle : ∀ x y z, K y x + K y z ≤ K x z + K y y
  diagonal : ∀ x, Fintype.card Q * (1 - K x x) ≤ 180 * (k:ℝ)^2
  lower : ∀ x, 1 ≤ 4 * (k:ℝ) * ∑ y, K x y * p y
  upper : ∀ x, (∑ y, K x y * p y) ≤ 9
  change : ∀ u : List α, ∀ x : Q,
    (Fintype.card Q:ℝ)^2 *
      ((∑ y, K x y * push A p u y) - ∑ y, K x y * p y)^2 ≤
        90 * k * (u.length:ℝ) * (1 + ∑ y, K x y * push A p u y)

theorem Slow.certificate [Nonempty Q] {S : Finset Q} (H : Slow A k S)
    (hk : 0 < k) (hs : Fintype.card Q ≤ k * #S) (hsc : A.IsStronglyConnected)
    (hn : 100000 * k^3 ≤ Fintype.card Q) :
    ∃ p K, Certificate A k p K := by
  let c : ℝ := 90*k/(Fintype.card Q:ℝ)^2
  have hc : c * (Fintype.card Q:ℝ)^2 = 90 * k := div_mul_cancel₀ _ (by positivity)
  have hc' : 0 ≤ c := by unfold c; positivity
  obtain ⟨D⟩ := exists_game A hc'
  refine ⟨D.mass, D.kernel, D.nonneg, D.mass_le, ?_, D.kernel_nonneg, D.kernel_symm,
    fun x y => (D.kernel_le x y).trans (D.cover_le x), ?_, ?_,
    D.load_lower H hc hk hs hsc hn, D.localLoad_le, ?_⟩
  · have hs' : (Fintype.card Q : ℝ) ≤ k * (#S : ℝ) := by exact_mod_cast hs
    linarith only [hs',mul_le_mul_of_nonneg_left ((D.value_ge H hc).trans D.value_le)
      (Nat.cast_nonneg (α := ℝ) k), Nat.cast_nonneg (α := ℝ) (Fintype.card Q)]
  · intro x y z
    rw [D.kernel_self]
    exact D.kernel_triangle x y z
  · intro x
    rw [D.kernel_self]
    exact D.cover_deficit H hc hs hsc x
  · intro u x
    have hu := (D.load_shift u x).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (D.cover_le x) _) (by positivity))
    have he := mul_le_mul_of_nonneg_left hu (sq_nonneg (Fintype.card Q:ℝ))
    unfold Game.localLoad at he
    linear_combination he +
      (u.length * (1 + ∑ y, D.kernel x y * push A D.mass u y)) * hc

private lemma concentration {n k t b z : ℝ} (hn : 80 * k ≤ n) (hk : 0 < k)
    (hb : b ≤ 9) (hz : n ≤ 4 * k * z)
    (h : n^2 * (z-b)^2 ≤ 90 * k * t * (1 + z)) :
    n^3 ≤ 2880 * k^2 * t := by
  have hz' : 20 ≤ z := le_of_mul_le_mul_left (by linarith only [hn,hz] :
    4*k*20 ≤ 4*k*z) (by positivity)
  have hh : z * (1+z) ≤ 8*(z-b)^2 := by
    nlinarith only [hz',hb,sq_nonneg (z - 2*b),mul_nonneg (by linarith : 0 ≤ z)
      (by linarith : 0 ≤ z-2*b-1)]
  have he : n^2 * z ≤ 720 * k * t := by
    apply le_of_mul_le_mul_right _ (by linarith only [hz'] : 0 < 1+z)
    linarith only [mul_le_mul_of_nonneg_left hh (sq_nonneg n),h]
  linarith only [mul_le_mul_of_nonneg_left he hk.le,
    mul_le_mul_of_nonneg_left hz (sq_nonneg n)]

theorem Certificate.cubic [Nonempty Q] {p K} (C : Certificate A k p K)
    (hk : 0 < k) (hn : 360 * k^2 ≤ Fintype.card Q) (hs : A.IsSynchronizing) :
    Fintype.card Q ^ 3 ≤ 2880 * k^2 * A.resetThreshold := by
  obtain ⟨w, hw, y, hy⟩ := A.exists_resetWord_of_isSynchronizing hs
  have hn' : 360 * (k:ℝ)^2 ≤ Fintype.card Q := by exact_mod_cast hn
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hd : (1:ℝ)/2 ≤ K y y := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < Fintype.card Q by positivity)
    linarith only [C.diagonal y,hn']
  have he : (∑ x, K y x * push A p w x) = K y y * total p := by
    simp only [push,hy,← ite_sum_zero,total,mul_ite,mul_zero]
    simp
  have hp : (Fintype.card Q:ℝ) ≤ 4 * k * (∑ x, K y x * push A p w x) := by
    rw [he]
    have ht : 0 ≤ total p := sum_nonneg fun x _ => C.nonneg x
    linarith only [C.large,mul_le_mul_of_nonneg_right hd
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) k) ht)]
  have ht := concentration (by nlinarith only [hn',hk'] :
    80 * (k:ℝ) ≤ Fintype.card Q) (by positivity) (C.upper y) hp (C.change w y)
  rw [hw] at ht
  exact_mod_cast ht

/-- It is necessary and sufficient to exclude these tests in the
strongly connected case, uniformly for each fixed cost parameter. -/
theorem subcubic_iff_no_certificate : Subcubic.{u,v} ↔
    ∀ k : ℕ, 0 < k → ∃ N : ℕ, ∀ {Q : Type u} {α : Type v}
      [Fintype Q] [DecidableEq Q] [Nonempty Q] (A : Automaton Q α),
      N ≤ Fintype.card Q → A.IsStronglyConnected → A.IsSynchronizing →
      ∀ p K, ¬ Certificate A k p K := by
  constructor
  · intro h k hk
    obtain ⟨N,hN⟩ := h (2880*k^2+1) (by omega)
    refine ⟨max N (360*k^2),?_⟩
    intro Q α _ _ _ A hn _ hs p K C
    obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
    have he := hN _ hn₁ hs
    have hh := C.cubic hk hn₂ hs
    rw [add_mul,one_mul] at he
    have : 0 < Fintype.card Q ^ 3 := by positivity
    have hz : A.resetThreshold ≠ 0 := by
      intro hz
      rw [hz,mul_zero] at hh
      omega
    omega
  · intro h
    apply subcubic_iff_no_slow.mpr
    intro k hk
    obtain ⟨N,hN⟩ := h k hk
    refine ⟨max N (100000*k^3),?_⟩
    intro Q α _ _ _ A hn hc hs S hS H
    obtain ⟨hn₁,hn₂⟩ := max_le_iff.mp hn
    obtain ⟨p,K,C⟩ := H.certificate hk (hS.le.trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))) hc hn₂
    exact hN _ hn₁ hc hs p K C

end TruthMines.SubcubicSynchronization
