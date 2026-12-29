module

public import TruthMines.Results.ExponentialSubspace.Gauge
public import TruthMines.Results.ExponentialSubspace.Orders
public import TruthMines.Results.ExponentialSubspace.Spectrum
import Mathlib.Algebra.Polynomial.RingDivision

/-! # The multiplicity inequality for the auxiliary polynomial -/

@[expose] public section
noncomputable section

namespace TruthMines.ExponentialSubspace

open Polynomial Finset Module
open scoped Nat
open TruthMines.Core.Algebra.Polynomial.WronskianOrders
open TruthMines.Core.NumberTheory.Transcendence.Hermite

variable {V : Type} [AddCommGroup V] [Module ℚ V] {A : End ℚ V} {N h : ℕ} {p : ℕ → V}

/-- Multiplication by a matrix nonsingular at the center preserves local order. -/
private lemma order_le (M G : Matrix (Fin h) (Fin h) ℚ[X]) (a : ℚ) (n : ℕ)
    (hM : M.det ≠ 0) (hG : G.det.eval 0 ≠ 0)
    (hd : X ^ n ∣ (M.map (taylor a) * G).det) : n ≤ M.det.rootMultiplicity a := by
  have he : (M.map (taylor a)).det = taylor a M.det :=
    (RingHom.map_det (taylorAlgHom a).toRingHom M).symm
  rw [Matrix.det_mul, he] at hd
  have hg : G.det ≠ 0 := by intro hz; simp [hz] at hG
  have hm : taylor a M.det ≠ 0 := by simpa only [Ne, taylor_eq_zero] using hM
  have hmg := mul_ne_zero hm hg
  have hn : n ≤ rootMultiplicity 0 (taylor a M.det * G.det) := by
    rwa [le_rootMultiplicity_iff hmg, C_0, sub_zero]
  rw [rootMultiplicity_mul hmg, rootMultiplicity_eq_zero hG, add_zero,
      le_rootMultiplicity_iff hm, C_0, sub_zero] at hn
  obtain ⟨q, hq⟩ := hn
  rw [le_rootMultiplicity_iff hM]
  refine ⟨taylor (-a) q, ?_⟩
  apply taylor_injective a
  rw [hq, taylor_mul, taylor_pow, map_sub, taylor_X, taylor_C, add_sub_cancel_right,
    taylor_taylor, add_neg_cancel, taylor_zero]

lemma wr_order (hp : Bounded N p) (a : ℚ) (f g : Basis (Fin h) ℚ (Dual ℚ V))
    (hw : (wrMatrix A N p f).det ≠ 0) (m : Fin h → ℕ)
    (hm : ∀ j k, k < m j → g j (value N a ((D A ^ k) p)) = 0) :
    ∑ j, m j ≤ (wrMatrix A N p f).det.rootMultiplicity a + h*h := by
  let L := ∑ j, m j
  let d (j : Fin h) := m j - h
  let H := (wrMatrix A N p f).map (taylor a) * gauge A L f g
  have hd (i j : Fin h) : X ^ d j ∣ H i j := by
    apply X_pow_dvd_iff.mpr
    intro k hk
    have hu : m j ≤ L := single_le_sum (f := m) (fun _ _ => Nat.zero_le _) (mem_univ j)
    unfold d at hk
    unfold H
    rw [gauge_coeff A hp a L f g i j k (by omega), hm j _ (by omega),
      zero_div]
  obtain ⟨R, hR, _⟩ := det_factor_column_orders H d hd
  have hle : ∑ j, d j ≤ (wrMatrix A N p f).det.rootMultiplicity a :=
    order_le _ _ a _ hw (gauge_unit A L f g) ⟨R.det, hR⟩
  calc
    ∑ j, m j ≤ ∑ j, (d j + h) := sum_le_sum fun j _ => by unfold d; omega
    _ ≤ _ := by simpa [sum_add_distrib] using Nat.add_le_add_right hle (h*h)

variable [FiniteDimensional ℚ V]

lemma wr_nonzero (hp : Bounded N p) (hs : jetSpan A p = ⊤)
    (f : Basis (Fin (finrank ℚ V)) ℚ (Dual ℚ V)) :
    (wrMatrix A N p f).det ≠ 0 := by
  obtain ⟨d, g, hd, hg, hz⟩ := distinct_orders (fun k : ℕ => (D A ^ k) p 0) hs
  let L := ∑ j, d j
  have hL (j) : d j ≤ L := single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (mem_univ j)
  let H := (wrMatrix A N p f).map (taylor 0) * gauge A L f g
  let c (j) := g j ((D A ^ d j) p 0) / (d j)!
  have hc (j) : c j ≠ 0 := div_ne_zero (hg j) (by exact_mod_cast Nat.factorial_ne_zero _)
  have he (i j : Fin (finrank ℚ V)) (k : ℕ) (hk : k ≤ d j) :
      (X ^ i.val * H i j).coeff k =
        (k.descFactorial i.val : ℚ) * (g j ((D A ^ k) p 0) / k !) := by
    rw [coeff_X_pow_mul']
    split
    · next hi =>
      unfold H
      rw [gauge_coeff A hp 0 L f g i j _ ((Nat.sub_le _ _).trans (hk.trans (hL j))),
        Nat.sub_add_cancel hi, value_zero]
      have hfac : ((k-i.val)! : ℚ) * k.descFactorial i.val = k ! := by
        exact_mod_cast Nat.factorial_mul_descFactorial hi
      have hu (n : ℕ) : (n ! : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
      rw [← mul_div_assoc, div_eq_div_iff (hu _) (hu _), ← hfac]
      ring
    · next hi =>
      rw [Nat.descFactorial_eq_zero_iff_lt.mpr (lt_of_not_ge hi), Nat.cast_zero, zero_mul]
  have hdet : H.det ≠ 0 := by
    refine det_ne_zero_of_jets H d hd c hc ?_ (fun i j => he i j _ le_rfl)
    intro i j
    apply X_pow_dvd_iff.mpr
    intro k hk
    rw [he i j k hk.le, hz j k hk, zero_div, mul_zero]
  intro hw
  unfold H at hdet
  rw [Matrix.det_mul, taylor_zero', LinearMap.id_coe, Matrix.map_id, hw, zero_mul] at hdet
  exact hdet rfl

private lemma two_orders (q : ℚ[X]) :
    q.rootMultiplicity 0 + q.rootMultiplicity 1 ≤ q.natDegree := by
  let x (b : Bool) : ℚ := if b then 0 else 1
  have hx : Function.Injective x := by decide
  simpa [Fintype.sum_bool, x] using sum_multiplicity_le q hx

lemma origin_bound (hp : Bounded N p) (hs : jetSpan A p = ⊤)
    (f : Basis (Fin (finrank ℚ V)) ℚ (Dual ℚ V)) (m : Fin (finrank ℚ V) → ℕ)
    (hm : ∀ j k, k < m j → f j ((D A ^ k) p 0) = 0) :
    ∑ j, m j ≤ finrank ℚ V * N + finrank ℚ V * finrank ℚ V := by
  have hu := wr_order hp 0 f f (wr_nonzero hp hs f) m (by simpa only [value_zero] using hm)
  have he := (two_orders _).trans (wr_degree A N p f)
  omega

/-- If the sum of the orders at zero nearly exhausts the degree budget,
the first few derivatives at one already span the full solution space. -/
lemma two_point_bound (hp : Bounded N p) (hs : jetSpan A p = ⊤)
    (f : Basis (Fin (finrank ℚ V)) ℚ (Dual ℚ V)) (m : Fin (finrank ℚ V) → ℕ)
    (hm : ∀ j k, k < m j → f j ((D A ^ k) p 0) = 0)
    {K : ℕ} {y : Dual ℚ V} (hy : y ≠ 0)
    (hk : ∀ k, k < K → y (value N 1 ((D A ^ k) p)) = 0) :
    (∑ j, m j) + K ≤ finrank ℚ V * N + 2 * (finrank ℚ V * finrank ℚ V) := by
  have hw := wr_nonzero hp hs f
  have hu := wr_order hp 0 f f hw m (by simpa only [value_zero] using hm)
  obtain ⟨g, i, hi⟩ := dual_basis_through hy
  let l := fun j => if j = i then K else 0
  have hv := wr_order hp 1 f g hw l (by
    intro j k h
    by_cases hj : j = i
    · subst j
      rw [hi]
      exact hk k (by simpa [l] using h)
    · simp [l, hj] at h)
  rw [show ∑ j, l j = K by simp [l]] at hv
  have he := (two_orders _).trans (wr_degree A N p f)
  omega

end TruthMines.ExponentialSubspace
