module

public import TruthMines.Results.MahlerCount.Ratio
public import TruthMines.Results.MahlerCount.Sampling
public import TruthMines.Results.MahlerCount.Signs

/-!
# An economical description of the exceptional-root filter
-/

@[expose] public section

noncomputable section
namespace TruthMines.Results.MahlerCount
open scoped Classical ComplexConjugate
open Finset PowerSeries Core.NumberTheory.MahlerMeasure.SeriesFilter


abbrev Query := ℕ × ℂ × Bool
abbrev Pair (t : ℕ) := (Fin (t+1) → ℂ) × (Fin (t+1) → ℂ)

def tests (d S : ℕ) : Finset Query :=
  range (d*S) ×ˢ mesh (S^10) ×ˢ univ

def raw (d S t : ℕ) (j : Query) : Pair t →ₗ[ℝ] ℂ where
  toFun x := ∑ i, (x.1 i - j.2.1 * x.2 i) * site d S j.1 ^ (i:ℕ)
  map_add' x y := by
    simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  map_smul' c x := by
    simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
      smul_sum, Complex.real_smul]
    apply sum_congr rfl
    intro i _
    ring

def test (d S t : ℕ) (j : Query) : Pair t →ₗ[ℝ] ℝ :=
  (component j.2.2).comp (raw d S t j)

def describe (t : ℕ) (p q : Polynomial ℂ) : Pair t :=
  (fun i => p.coeff i, fun i => q.coeff i)

variable {d S t : ℕ}

theorem test_describe (d S : ℕ) (j : Query) {p q : Polynomial ℂ}
    (hp : p.natDegree ≤ t) (hq : q.natDegree ≤ t) :
    test d S t j (describe t p q) =
      component j.2.2 (p.eval (site d S j.1) - j.2.1 * q.eval (site d S j.1)) := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp),
    Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]
  simp only [test, LinearMap.comp_apply, raw, LinearMap.coe_mk, AddHom.coe_mk, describe,
    sub_mul, sum_sub_distrib, mul_assoc]
  rw [Fin.sum_univ_eq_sum_range (fun i => p.coeff i * site d S j.1 ^ i),
    ← mul_sum, Fin.sum_univ_eq_sum_range (fun i => q.coeff i * site d S j.1 ^ i)]

def pairCode (z : Fin d → ℂ) (S t : ℕ) : Pair t :=
  describe t (top (large z S) fun i => (z i)⁻¹) (bot (large z S) fun i => (z i)⁻¹)

def bits (z : Fin d → ℂ) (S t : ℕ) :=
  record (tests d S) (test d S t) (pairCode z S t)

private theorem bits_iff (hd : 0 < d) (hs : 1 ≤ S)
    {z : Fin d → ℂ} (ht : (large z S).card ≤ t) {j : ℕ} (hj : j < d*S)
    {w : ℂ} (hw : w ∈ mesh (S^10)) (c : Bool) :
    let x := site d S j
    let q := (bot (large z S) fun i => (z i)⁻¹).eval x
    (j,w,c) ∈ bits z S t ↔ 0 < component c (q * value (mask z S) x - w*q) := by
  have he := disk_value (large z S) (fun i => (z i)⁻¹)
    (fun _ hi => large_inv z hs hi) (site_inside hd hs j)
  dsimp only
  rw [bits, record, mem_filter, and_iff_right (show (j,w,c) ∈ tests d S from
    mem_product.mpr ⟨mem_range.mpr hj, mem_product.mpr ⟨hw, mem_univ _⟩⟩)]
  unfold pairCode
  rw [test_describe d S _ ((deg_top ..).trans ht) ((deg_bot ..).trans ht)]
  rw [mask, he.2.1]

theorem bits_close (hd : 0 < d) (hs : 2 ≤ S) (ha : Accurate d S)
    {z z' : Fin d → ℂ} (ht : (large z S).card ≤ t) (ht' : (large z' S).card ≤ t)
    (he : bits z S t = bits z' S t) :
    energy d (mask z S - mask z' S) ≤ (36/(S:ℝ)^10)^2 := by
  have hs' : 1 ≤ S := by omega
  apply coefficient_distance hd hs ha (mask_contractive z hs') (mask_contractive z' hs')
  intro j hj
  have hx := site_inside hd hs' j
  have h := disk_value (large z S) (fun i => (z i)⁻¹) (fun _ hi => large_inv z hs' hi) hx
  have h' := disk_value (large z' S) (fun i => (z' i)⁻¹) (fun _ hi => large_inv z' hs' hi) hx
  have hk : 0 < S^10 := pow_pos hs' _
  have hh := same_signs (u := value (mask z S) (site d S j)) hk h'.2.2 h.1 h'.1
    (fun w hw c => (bits_iff hd hs' ht hj hw c).symm.trans
      ((iff_of_eq (congrArg (fun A => (j,w,c) ∈ A) he)).trans (bits_iff hd hs' ht' hj hw c)))
  push_cast at hh
  exact hh

theorem pair_dim (t : ℕ) : Module.finrank ℝ (Pair t) = 4*(t+1) := by
  rw [Module.finrank_prod, Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, smul_eq_mul]
  omega

theorem tests_card (d : ℕ) (hs : 1 ≤ S) : (tests d S).card ≤ 162*d*S^21 := by
  rw [tests, card_product, card_product, card_range, card_univ, Fintype.card_bool]
  have h1 : 1 ≤ S^10 := one_le_pow₀ hs
  calc
    _ ≤ d*S*((9*S^10)^2*2) := by
      have hh := card_mesh (S^10)
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (hh.trans
        (Nat.pow_le_pow_left (by omega) _)))
    _ = _ := by ring

theorem bits_count (d t : ℕ) (hs : 1 ≤ S) :
    ((records (tests d S) (test d S t)).card : ℝ) ≤
      Real.exp (88*(t+1:ℝ)*Real.log S + 162*d/S) := by
  have h : (1:ℝ) ≤ S := by exact_mod_cast hs
  have h0 : (0:ℝ) < S := by linarith
  have ht := record_count (tests d S) (test d S t) (22*Real.log S)
    (mul_nonneg (by norm_num) (Real.log_nonneg h))
  apply ht.trans
  rw [pair_dim, Real.exp_le_exp, Real.exp_neg,
    show (22:ℝ)*Real.log S = ((22:ℕ):ℝ)*Real.log S by norm_num,
    Real.exp_nat_mul, Real.exp_log h0]
  have hcard : ((tests d S).card : ℝ) ≤ 162*d*(S:ℝ)^21 := by
    exact_mod_cast tests_card d hs
  push_cast
  apply add_le_add
  · exact le_of_eq (by ring)
  · exact (mul_le_mul_of_nonneg_right hcard (by positivity : 0 ≤ ((S:ℝ)^22)⁻¹)).trans
      (le_of_eq (by field_simp))

end TruthMines.Results.MahlerCount
