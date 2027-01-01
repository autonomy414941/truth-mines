module

public import TruthMines.Results.ExponentialSubspace.Lattice
public import TruthMines.Core.NumberTheory.Transcendence.Shared.RationalConstraints
public import TruthMines.Results.ExponentialSubspace.ZeroEstimate

/-! # Integral auxiliary polynomials of exponential height -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalIntegers
open TruthMines.Core.NumberTheory.Transcendence.Shared.RationalConstraints (small_solution)

open Module Finset
open TruthMines.Core.NumberTheory.Transcendence.CurvePeriods

variable {V I J : Type} [AddCommGroup V] [Module ℚ V] [Fintype I] [Fintype J]
variable {A : End ℚ V} {f : J → Dual ℚ V} {e : Basis I ℚ V} {b : J → ℕ}
  {d B R N K t : ℕ} {H L : ℝ}

private def atom (e : Basis I ℚ V) (x : Fin N × I) (n : ℕ) :=
  if n = x.1.val then e x.2 else 0

private def assemble (e : Basis I ℚ V) (x : Fin N × I → ℤ) : ℕ → V :=
  ∑ j, (x j : ℚ) • atom e j

omit [Fintype I] in
private lemma atom_good (x : Fin N × I) (n : ℕ) :
    Lattice e (atom e x n) ∧ Box e 1 (atom e x n) := by
  classical
  constructor <;> intro i <;> by_cases hi : i = x.2 <;> by_cases hn : n = x.1.val <;>
    simp [atom, hn, Basis.coord_apply, hi, integers]

private lemma assemble_coord (e : Basis I ℚ V) (x : Fin N × I → ℤ) (m : Fin N) (i : I) :
    e.coord i (assemble e x m.val) = (x (m, i) : ℚ) := by
  classical
  simp [assemble, Fintype.sum_prod_type, Finset.sum_apply, atom, Fin.val_inj,
    Basis.coord_apply, Finsupp.single_apply, apply_ite]

private lemma assemble_zero (e : Basis I ℚ V) (x : Fin N × I → ℤ) {n : ℕ} (h : N ≤ n) :
    assemble e x n = 0 := by
  rw [assemble, Finset.sum_apply]
  refine sum_eq_zero fun j _ => ?_
  rw [Pi.smul_apply, atom, ite_eq_right (by omega), smul_zero]

private lemma assemble_good {x : Fin N × I → ℤ} (hx : x ≠ 0) (hL : 0 ≤ L)
    (hx' : ∀ j, ‖(x j : ℚ)‖ ≤ L) :
    Bounded N (assemble e x) ∧ assemble e x ≠ 0 ∧
      (∀ n, Lattice e (assemble e x n)) ∧ ∀ n, Box e L (assemble e x n) := by
  refine ⟨fun _ h => assemble_zero _ _ h.le, ?_, ?_, ?_⟩
  · intro he
    apply hx
    funext j
    have hc := assemble_coord e x j.1 j.2
    simpa [he] using hc.symm
  · intro n i
    by_cases hn : n < N
    · rw [assemble_coord e x ⟨n, hn⟩]
      exact intCast_mem _ _
    · simp [assemble_zero e x (le_of_not_gt hn)]
  · intro n i
    by_cases hn : n < N
    · rw [assemble_coord e x ⟨n, hn⟩]
      exact hx' _
    · simpa [assemble_zero e x (le_of_not_gt hn)] using hL

omit [Fintype I] [Fintype J] in
private lemma atom_bound (hc : Control e A f d H) (i : J) (j : Fin N × I) {k a : ℕ}
    (hk : k+1 ≤ a) : ‖(d : ℚ)^(k+1) * f i ((D A ^ k) (atom e j) 0)‖ ≤
      ((‖(d : ℚ)‖ + 1)*H)^a := by
  have he := hc.jet zero_le_one (p := atom e j) (fun n => (atom_good j n).2) i k
  rw [mul_one] at he
  rw [norm_mul, norm_pow]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans ?_
  rw [← mul_pow]
  have hH := zero_le_one.trans hc.one
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_right zero_le_one) hH) _).trans ?_
  exact pow_le_pow_right₀ (one_le_mul_of_one_le_of_one_le (by simp) hc.one) hk

/-- The factor d^(k+1) is row-wise. It clears every denominator
without increasing the number of linear constraints. -/
lemma auxiliary [FiniteDimensional ℚ V] (hc : Control e A f d H)
    (hs : (tests f b).Spans) (hb : Budget (finrank ℚ V) (cost (tests f b)) B R N K) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : ℕ, 0 < t → ∃ p : ℕ → V, Bounded (N*t) p ∧ p ≠ 0 ∧
      (∀ n, Lattice e (p n)) ∧ (∀ n, Box e (L^t) (p n)) ∧ Vanishes A p f b (R*t) := by
  obtain ⟨u, hu⟩ := hs.exists_optimal
  obtain ⟨m, hm⟩ := Finite.exists_le b
  let C := (‖(d : ℚ)‖ + 1)*H
  have hC : 1 ≤ C := one_le_mul_of_one_le_of_one_le (by simp) hc.one
  obtain ⟨L, hL, h⟩ := small_solution hb.rows (one_le_pow₀ (n := R*m) hC)
  refine ⟨L, hL, fun t ht => ?_⟩
  let S := Σ i : Fin (finrank ℚ V), Fin (R*t*b (u i))
  let T := Fin (N*t) × I
  let a : S → T → ℚ := fun i j =>
    (d : ℚ)^(i.2.val+1) * f (u i.1) ((D A ^ i.2.val) (atom e j) 0)
  have hS : Fintype.card S = R*cost (tests f b)*t := by
    simp only [S, Fintype.card_sigma, Fintype.card_fin, ← mul_sum, weight_sum hu]
    ring
  have hT : Fintype.card T = finrank ℚ V*N*t := by
    rw [finrank_eq_card_basis e]
    simp only [T, Fintype.card_prod, Fintype.card_fin]
    ring
  have ha (i : S) (j : T) : a i j ∈ integers :=
    hc.jet_integral (fun n => (atom_good j n).1) (u i.1) i.2.val
  have ha' (i : S) (j : T) : ‖a i j‖ ≤ (C^(R*m))^t := by
    rw [← pow_mul]
    refine atom_bound hc _ _ (i.2.isLt.trans_le ?_)
    rw [mul_right_comm R m t]
    exact Nat.mul_le_mul_left _ (hm _)
  obtain ⟨x, hx, hx', he⟩ := h t ht S T hS hT a ha ha'
  obtain ⟨hp, hn, hi, ho⟩ :=
    assemble_good (e := e) hx (zero_le_one.trans (one_le_pow₀ hL)) hx'
  refine ⟨assemble e x, hp, hn, hi, ho, ?_⟩
  intro j k hk
  apply greedy_zero hu (R := R*t) (k := k) _ j hk
  intro i hi
  have hh := he ⟨i, k, hi⟩
  have hd : (d : ℚ) ≠ 0 := by exact_mod_cast hc.pos.ne'
  apply mul_right_injective₀ (pow_ne_zero (k+1) hd)
  simp only [mul_zero, assemble, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_sum]
  refine Eq.trans (sum_congr rfl fun l _ => ?_) hh
  simp only [a]
  ring

end TruthMines.ExponentialSubspace
