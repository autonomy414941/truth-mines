import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import TruthMines.OddTensorRank.Pairwise
import TruthMines.OddTensorRank.RealPrice

/-!
# General Tri-Rectangular Matrix Multiplication Rank and 3D Word-Packing Balance

This module establishes the asymptotic rank theory of general three-dimensional rectangular matrix
multiplication `⟨P, Q, R⟩` over **every** field `K`, together with the Schur–Maclaurin 3D
block-balance theorem governing word-packed matrix multiplication:

1. **General Tri-Rectangular Asymptotic Rank Upper Bound (`triMatMulTensor_asymptoticRank_le`)**:
   For every field `K` and integers `P, Q, R > 1` with `a = log₂ P`, `b = log₂ Q`, `c = log₂ R`,
   `asymptoticRank (triMatMulTensor K P Q R) ≤ 2 ^ (triRectExponent a b c)`, where
   `triRectExponent a b c` equals `a + b` when `b c + c a ≤ a b` (and cyclically `b + c`, `c + a`
   in the other two unbalanced dual-exponent cones) and `(a b + b c + c a)² / (4 a b c)` in the
   strictly balanced cone.

2. **Matching Flattening Lower Bound and Exact Rank in All Three Unbalanced Cones
   (`max_pair_le_triMatMulTensor_asymptoticRank`,
   `triMatMulTensor_asymptoticRank_eq_mul_of_unbalanced`)**:
   Over every field `K`, every Kronecker power `m` satisfies
   `max (P * Q) (max (Q * R) (R * P)) ^ m ≤ powerRank (triMatMulTensor K P Q R) m`, yielding exact
   equality `asymptoticRank (triMatMulTensor K P Q R) = P * Q` throughout the full two-dimensional
   dual-exponent regime `b * c + c * a ≤ a * b` (and cyclically).

3. **Characteristic-Free Substitution Rank Lower Bounds (`triMatMulTensor_powerRank_one_ge_substitution`,
   `two_mul_sq_sub_le_triMatMulTensor_powerRank_one`, `asymptoticRank_le_powerRank_one`)**:
   Over every field `K` and for all `P, Q, R > 0`, rank-1 pivot elimination proves
   `max ((P + R - 1) * Q) (max ((P + Q - 1) * R) ((Q + R - 1) * P)) ≤ powerRank (triMatMulTensor K P Q R) 1`
   (yielding `2 * n ^ 2 - n ≤ powerRank (triMatMulTensor K n n n) 1` in all characteristics,
   including `𝔽₂` and `𝔽_q`), together with `(asymptoticRank T) ^ m ≤ powerRank T m` and
   `asymptoticRank T ≤ powerRank T 1`.

4. **Schur–Maclaurin 3D Block-Packing Outer-Exponent Optimality (`schur_maclaurin_triRect_balance`,
   `triRect_wordPacking_achieved`)**:
   For every word-capacity exponent `γ ≥ 0` and every 3D inner-block exponent triple
   `(α₁, α₂, α₃)` with `0 ≤ αᵢ < 1` and `α₁ + α₂ + α₃ ≤ γ`, the 3D block-outer-rank upper-bound
   exponent `max 2 (triRectExponent (1 - α₁) (1 - α₂) (1 - α₃))` satisfies
   `max 2 (9 / 4 - 3 / 4 * γ) ≤ max 2 (triRectExponent (1 - α₁) (1 - α₂) (1 - α₃))`,
   with equality at balanced cube blocks `α₁ = α₂ = α₃ = min γ (1 / 3) / 3`, proving that
   `γ_* = 1 / 3` is the sharp quadratic word-length threshold for 3D block-packed outer-rank
   schemes (this optimizes the 3D block-decomposition upper-bound exponent rather than claiming an
   unconditional general Word-RAM lower bound).
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators Classical
open TruthMines.Core.NumberTheory.Transcendence
open Schanuel TensorPrice TensorRate Tensor
open TruthMines.OddTensorRank

/-! ## General tri-rectangular matrix multiplication tensor `⟨P, Q, R⟩` -/

/-- Local leg alphabets of the `(P × Q) × (Q × R) → (P × R)` matrix multiplication tensor
`⟨P, Q, R⟩` in trace-cyclic `(P × Q) × (Q × R) × (R × P)` form. -/
def TriMatLeg (P Q R : ℕ) : Fin 3 → Type
  | 0 => Fin P × Fin Q
  | 1 => Fin Q × Fin R
  | 2 => Fin R × Fin P

instance instFintypeTriMatLeg (P Q R : ℕ) (i : Fin 3) : Fintype (TriMatLeg P Q R i) :=
  match i with
  | 0 => inferInstanceAs (Fintype (Fin P × Fin Q))
  | 1 => inferInstanceAs (Fintype (Fin Q × Fin R))
  | 2 => inferInstanceAs (Fintype (Fin R × Fin P))

instance instDecidableEqTriMatLeg (P Q R : ℕ) (i : Fin 3) : DecidableEq (TriMatLeg P Q R i) :=
  match i with
  | 0 => inferInstanceAs (DecidableEq (Fin P × Fin Q))
  | 1 => inferInstanceAs (DecidableEq (Fin Q × Fin R))
  | 2 => inferInstanceAs (DecidableEq (Fin R × Fin P))

/-- Trace-cyclic matrix multiplication tensor `⟨P, Q, R⟩` over `K`:
`1` iff `(x 0).2 = (x 1).1`, `(x 1).2 = (x 2).1`, and `(x 2).2 = (x 0).1`. -/
def triMatMulTensor (K : Type) [CommSemiring K] (P Q R : ℕ) :
    (∀ i : Fin 3, TriMatLeg P Q R i) → K :=
  fun x =>
    if (x 0).2 = (x 1).1 ∧ (x 1).2 = (x 2).1 ∧ (x 2).2 = (x 0).1 then 1 else 0

/-- Closed-form exponent function `E(a, b, c)` governing `⟨2^a, 2^b, 2^c⟩` across both the
balanced interior and all three unbalanced dual-exponent cones. -/
noncomputable def triRectExponent (a b c : ℝ) : ℝ :=
  if b * c + c * a ≤ a * b then a + b
  else if c * a + a * b ≤ b * c then b + c
  else if a * b + b * c ≤ c * a then c + a
  else (a * b + b * c + c * a) ^ 2 / (4 * a * b * c)

lemma triRectExponent_nonneg {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    0 ≤ triRectExponent a b c := by
  unfold triRectExponent
  split_ifs <;> positivity

lemma max_pair_le_triRectExponent {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    max (a + b) (max (b + c) (c + a)) ≤ triRectExponent a b c := by
  unfold triRectExponent
  split_ifs with h1 h2 h3
  · refine max_le le_rfl (max_le ?_ ?_)
    · have hbc : b * c < a * b := by nlinarith
      have hca : c < a := lt_of_mul_lt_mul_left (by simpa [mul_comm] using hbc) hb.le
      linarith
    · have hca : c * a < a * b := by nlinarith
      have hcb : c < b := lt_of_mul_lt_mul_left (by simpa [mul_comm] using hca) ha.le
      linarith
  · refine max_le ?_ (max_le le_rfl ?_)
    · have hab : a * b < b * c := by nlinarith
      have hac : a < c := lt_of_mul_lt_mul_left (by simpa [mul_comm] using hab) hb.le
      linarith
    · have hca : c * a < b * c := by nlinarith
      have hab : a < b := lt_of_mul_lt_mul_left (by simpa [mul_comm] using hca) hc.le
      linarith
  · refine max_le ?_ (max_le ?_ le_rfl)
    · have hab : a * b < c * a := by nlinarith
      have hbc : b < c := lt_of_mul_lt_mul_left (by simpa [mul_comm] using hab) ha.le
      linarith
    · have hbc : b * c < c * a := by nlinarith
      have hba : b < a := lt_of_mul_lt_mul_left (by simpa [mul_comm] using hbc) hc.le
      linarith
  · have hpos : 0 < 4 * a * b * c := by positivity
    refine max_le ?_ (max_le ?_ ?_)
    · rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg (a * b - b * c - c * a)]
    · rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg (b * c - c * a - a * b)]
    · rw [le_div_iff₀ hpos]
      nlinarith [sq_nonneg (c * a - a * b - b * c)]

private lemma local_triEdge01 (P Q R : ℕ) :
    (Layout.pi fun i : Fin 3 => Layout.atom i (TriMatLeg P Q R i)).Local
      (Layout.wire (0 : Fin 3) 1 (Fin Q)) (fun x => ((x 0).2, (x 1).1)) := by
  intro s x y h
  exact ⟨fun hs => congrArg Prod.snd (h 0 hs), fun hs => congrArg Prod.fst (h 1 hs)⟩

private lemma local_triEdge12 (P Q R : ℕ) :
    (Layout.pi fun i : Fin 3 => Layout.atom i (TriMatLeg P Q R i)).Local
      (Layout.wire (1 : Fin 3) 2 (Fin R)) (fun x => ((x 1).2, (x 2).1)) := by
  intro s x y h
  exact ⟨fun hs => congrArg Prod.snd (h 1 hs), fun hs => congrArg Prod.fst (h 2 hs)⟩

private lemma local_triEdge20 (P Q R : ℕ) :
    (Layout.pi fun i : Fin 3 => Layout.atom i (TriMatLeg P Q R i)).Local
      (Layout.wire (2 : Fin 3) 0 (Fin P)) (fun x => ((x 2).2, (x 0).1)) := by
  intro s x y h
  exact ⟨fun hs => congrArg Prod.snd (h 2 hs), fun hs => congrArg Prod.fst (h 0 hs)⟩

private lemma triMatMulTensor_price_le {F : Type} [Field F] [Infinite F]
    {P Q R : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hR : 1 < R)
    (p : Price F (Fin 3)) (hw : p.width id = 1) :
    p (array (triMatMulTensor F P Q R)).obj ≤
      triRectExponent (Real.logb 2 P) (Real.logb 2 Q) (Real.logb 2 R) := by
  have : Nonempty (Fin P) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin Q) := Fin.pos_iff_nonempty.mp (by omega)
  have : Nonempty (Fin R) := Fin.pos_iff_nonempty.mp (by omega)
  let a : ℝ := Real.logb 2 P
  let b : ℝ := Real.logb 2 Q
  let c : ℝ := Real.logb 2 R
  have ha : 0 < a := Real.logb_pos (by norm_num) (by exact_mod_cast hP)
  have hb : 0 < b := Real.logb_pos (by norm_num) (by exact_mod_cast hQ)
  have hc : 0 < c := Real.logb_pos (by norm_num) (by exact_mod_cast hR)
  have hbitsP : bits (Fin P) = a := by simp [bits, a]
  have hbitsQ : bits (Fin Q) = b := by simp [bits, b]
  have hbitsR : bits (Fin R) = c := by simp [bits, c]
  let E : Fin 3 → Raw F (Fin 3)
    | 0 => Raw.edge F (0 : Fin 3) 1 (Fin Q)
    | 1 => Raw.edge F (1 : Fin 3) 2 (Fin R)
    | 2 => Raw.edge F (2 : Fin 3) 0 (Fin P)
  let join (x : ∀ i : Fin 3, TriMatLeg P Q R i) : (Raw.pi E).X := fun j =>
    match j with
    | 0 => ((x 0).2, (x 1).1)
    | 1 => ((x 1).2, (x 2).1)
    | 2 => ((x 2).2, (x 0).1)
  have hloc : (array (triMatMulTensor F P Q R)).lay.Local (Raw.pi E).lay join := by
    refine Layout.local_pi (fun j => ?_)
    fin_cases j
    · exact local_triEdge01 P Q R
    · exact local_triEdge12 P Q R
    · exact local_triEdge20 P Q R
  have hval : (fun x => (Raw.pi E).val (join x)) = triMatMulTensor F P Q R := by
    funext x
    change (∏ j : Fin 3, (E j).val (join x j)) = triMatMulTensor F P Q R x
    rw [Fin.prod_univ_three]
    by_cases h1 : (x 0).2 = (x 1).1 <;>
      by_cases h2 : (x 1).2 = (x 2).1 <;>
      by_cases h3 : (x 2).2 = (x 0).1 <;>
      simp [E, join, Tensor.wire, triMatMulTensor, h1, h2, h3]
  have hres : (Raw.pi E).obj.Res (array (triMatMulTensor F P Q R)).obj := by
    apply Obj.res_obj.mpr
    rw [← hval]
    exact Layout.res_pull (Raw.pi E).val hloc
  have cprod :
      p (array (triMatMulTensor F P Q R)).obj ≤
        p.d 0 1 * b + p.d 1 2 * c + p.d 2 0 * a := by
    refine (p.res hres).trans ?_
    rw [Raw.pi_obj]
    refine (p.prod_le _ _).trans_eq ?_
    rw [Fin.sum_univ_three]
    simp [E, p.edge, hbitsP, hbitsQ, hbitsR]
  have hsym01 : p.d 1 0 = p.d 0 1 := p.d_symm 1 0
  have hsym12 : p.d 2 1 = p.d 1 2 := p.d_symm 2 1
  have hsym20 : p.d 0 2 = p.d 2 0 := p.d_symm 0 2
  have hd00 : 0 ≤ p.d 0 0 := p.d_nonneg 0 0
  have hd11 : 0 ≤ p.d 1 1 := p.d_nonneg 1 1
  have hd22 : 0 ≤ p.d 2 2 := p.d_nonneg 2 2
  have hd01 : 0 ≤ p.d 0 1 := p.d_nonneg 0 1
  have hd12 : 0 ≤ p.d 1 2 := p.d_nonneg 1 2
  have hd20 : 0 ≤ p.d 2 0 := p.d_nonneg 2 0
  refine cprod.trans ?_
  change _ ≤ triRectExponent a b c
  unfold triRectExponent
  split_ifs with h1 h2 h3
  · let w : Fin 3 → ℝ | 0 => a + b | 1 => b | 2 => a
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i => by fin_cases i <;> dsimp [w] <;> positivity
    have hpb := TruthMines.OddTensorRank.pair_bound p id hw.le w hw_nn
    simp only [Fin.sum_univ_three, id_eq, hsym01, hsym12, hsym20] at hpb
    dsimp [w] at hpb
    have hc_le : (a + b) * c * p.d 1 2 ≤ a * b * p.d 1 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hd12
    have h00 : 0 ≤ (a + b) * (a + b) * p.d 0 0 := mul_nonneg (by positivity) hd00
    have h11 : 0 ≤ b * b * p.d 1 1 := mul_nonneg (by positivity) hd11
    have h22 : 0 ≤ a * a * p.d 2 2 := mul_nonneg (by positivity) hd22
    have hmul : 4 * (a + b) * (p.d 0 1 * b + p.d 1 2 * c + p.d 2 0 * a) ≤
        4 * (a + b) * (a + b) := by
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity : 0 < 4 * (a + b))
  · let w : Fin 3 → ℝ | 0 => b | 1 => b + c | 2 => c
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i => by fin_cases i <;> dsimp [w] <;> positivity
    have hpb := TruthMines.OddTensorRank.pair_bound p id hw.le w hw_nn
    simp only [Fin.sum_univ_three, id_eq, hsym01, hsym12, hsym20] at hpb
    dsimp [w] at hpb
    have ha_le : (b + c) * a * p.d 2 0 ≤ b * c * p.d 2 0 :=
      mul_le_mul_of_nonneg_right (by linarith) hd20
    have h00 : 0 ≤ b * b * p.d 0 0 := mul_nonneg (by positivity) hd00
    have h11 : 0 ≤ (b + c) * (b + c) * p.d 1 1 := mul_nonneg (by positivity) hd11
    have h22 : 0 ≤ c * c * p.d 2 2 := mul_nonneg (by positivity) hd22
    have hmul : 4 * (b + c) * (p.d 0 1 * b + p.d 1 2 * c + p.d 2 0 * a) ≤
        4 * (b + c) * (b + c) := by
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity : 0 < 4 * (b + c))
  · let w : Fin 3 → ℝ | 0 => a | 1 => c | 2 => c + a
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i => by fin_cases i <;> dsimp [w] <;> positivity
    have hpb := TruthMines.OddTensorRank.pair_bound p id hw.le w hw_nn
    simp only [Fin.sum_univ_three, id_eq, hsym01, hsym12, hsym20] at hpb
    dsimp [w] at hpb
    have hb_le : (c + a) * b * p.d 0 1 ≤ c * a * p.d 0 1 :=
      mul_le_mul_of_nonneg_right (by linarith) hd01
    have h00 : 0 ≤ a * a * p.d 0 0 := mul_nonneg (by positivity) hd00
    have h11 : 0 ≤ c * c * p.d 1 1 := mul_nonneg (by positivity) hd11
    have h22 : 0 ≤ (c + a) * (c + a) * p.d 2 2 := mul_nonneg (by positivity) hd22
    have hmul : 4 * (c + a) * (p.d 0 1 * b + p.d 1 2 * c + p.d 2 0 * a) ≤
        4 * (c + a) * (c + a) := by
      linarith
    exact le_of_mul_le_mul_left hmul (by positivity : 0 < 4 * (c + a))
  · let w : Fin 3 → ℝ | 0 => a * b | 1 => b * c | 2 => c * a
    have hw_nn : ∀ i : Fin 3, 0 ≤ w i := fun i => by fin_cases i <;> dsimp [w] <;> positivity
    have hpb := TruthMines.OddTensorRank.pair_bound p id hw.le w hw_nn
    simp only [Fin.sum_univ_three, id_eq, hsym01, hsym12, hsym20] at hpb
    dsimp [w] at hpb
    have hpos : 0 < 4 * a * b * c := by positivity
    have h00 : 0 ≤ a * b * (a * b) * p.d 0 0 := mul_nonneg (by positivity) hd00
    have h11 : 0 ≤ b * c * (b * c) * p.d 1 1 := mul_nonneg (by positivity) hd11
    have h22 : 0 ≤ c * a * (c * a) * p.d 2 2 := mul_nonneg (by positivity) hd22
    have hcross :
        4 * a * b * c * (p.d 0 1 * b + p.d 1 2 * c + p.d 2 0 * a) =
          2 * (a * b * (b * c) * p.d 0 1 + b * c * (c * a) * p.d 1 2 +
            b * c * (a * b) * p.d 0 1 + c * a * (a * b) * p.d 2 0 +
            c * a * (b * c) * p.d 1 2 + a * b * (c * a) * p.d 2 0) := by
      ring
    rw [le_div_iff₀ hpos]
    linarith

/-- **General Tri-Rectangular Matrix Multiplication Asymptotic Rank Bound**:
Over every field `K`, for all integers `P, Q, R > 1`,
`asymptoticRank (triMatMulTensor K P Q R) ≤ 2 ^ triRectExponent (log₂ P) (log₂ Q) (log₂ R)`. -/
theorem triMatMulTensor_asymptoticRank_le (K : Type) [Field K] {P Q R : ℕ}
    (hP : 1 < P) (hQ : 1 < Q) (hR : 1 < R) :
    asymptoticRank (triMatMulTensor K P Q R) ≤
      (2 : ℝ) ^ triRectExponent (Real.logb 2 P) (Real.logb 2 Q) (Real.logb 2 R) := by
  have ha : 0 < Real.logb 2 P := Real.logb_pos (by norm_num) (by exact_mod_cast hP)
  have hb : 0 < Real.logb 2 Q := Real.logb_pos (by norm_num) (by exact_mod_cast hQ)
  have hc : 0 < Real.logb 2 R := Real.logb_pos (by norm_num) (by exact_mod_cast hR)
  refine TruthMines.OddTensorRank.rank_of_prices (triMatMulTensor K P Q R)
    (triRectExponent_nonneg ha hb hc) ?_
  intro F _ _ σ p hw
  have hmap : (fun x => σ (triMatMulTensor K P Q R x)) = triMatMulTensor F P Q R := by
    funext x
    unfold triMatMulTensor
    split_ifs <;> simp
  rw [hmap]
  exact triMatMulTensor_price_le hP hQ hR p hw

/-! ## Flattening rank lower bounds and exact equality in all three unbalanced cones -/

private lemma card_le_of_left_inv_factor (K : Type) [Field K] {Idx : Type}
    [Fintype Idx] [DecidableEq Idx]
    {r : ℕ} (a : Fin r → Idx → K) (b : Fin r → Idx → K)
    (hid : ∀ α β : Idx, (∑ l : Fin r, a l α * b l β) = if α = β then 1 else 0) :
    Fintype.card Idx ≤ r := by
  let L : (Fin r → K) →ₗ[K] (Idx → K) :=
    { toFun := fun f α => ∑ l : Fin r, a l α * f l
      map_add' := fun f g => by
        funext α
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext α
        simp [Finset.mul_sum, mul_left_comm] }
  let M : (Idx → K) →ₗ[K] (Fin r → K) :=
    { toFun := fun g l => ∑ β : Idx, b l β * g β
      map_add' := fun f g => by
        funext l
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        funext l
        simp [Finset.mul_sum, mul_left_comm] }
  have hlinv : Function.LeftInverse L M := by
    intro g
    funext α
    change (∑ l : Fin r, a l α * ∑ β : Idx, b l β * g β) = g α
    simp_rw [Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, hid α]
    simp
  have hrank := LinearMap.finrank_le_finrank_of_injective hlinv.injective
  simpa [Module.finrank_pi] using hrank

/-- Leg-0 flattening lower bound `(P * Q) ^ m ≤ powerRank (triMatMulTensor K P Q R) m` (`R > 0`). -/
theorem mul_pow_le_triMatMulTensor_powerRank_leg0 (K : Type) [Field K]
    {P Q R : ℕ} (hR : 0 < R) (m : ℕ) :
    (P * Q) ^ m ≤ powerRank (triMatMulTensor K P Q R) m := by
  let r := powerRank (triMatMulTensor K P Q R) m
  have hdec : Decomposes (triMatMulTensor K P Q R) m r :=
    (powerRank_le_iff (triMatMulTensor K P Q R) m r).mp le_rfl
  rcases hdec with ⟨v, hv⟩
  let z₀ : Fin R := ⟨0, hR⟩
  let Idx := Fin m → Fin P × Fin Q
  let a : Fin r → Idx → K := fun l α => v l 0 α
  let b : Fin r → Idx → K := fun l β =>
    v l 1 (fun j => ((β j).2, z₀)) * v l 2 (fun j => (z₀, (β j).1))
  have hid : ∀ α β : Idx, (∑ l : Fin r, a l α * b l β) = if α = β then 1 else 0 := by
    intro α β
    let x : Fin m → ∀ s : Fin 3, TriMatLeg P Q R s := fun j s =>
      match s with
      | 0 => α j
      | 1 => ((β j).2, z₀)
      | 2 => (z₀, (β j).1)
    have hx := (hv x).symm
    simp only [Fin.prod_univ_three] at hx
    refine (Finset.sum_congr rfl fun l _ => by dsimp [a, b, x]; ring).trans (hx.trans ?_)
    by_cases hαβ : α = β
    · subst hαβ
      simp only [↓reduceIte]
      exact Finset.prod_eq_one fun j _ => by simp [triMatMulTensor, x]
    · simp only [hαβ, ↓reduceIte]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hαβ
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [triMatMulTensor, x, true_and, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro h2 h1
      exact hj (Prod.ext h1.symm h2)
  have hcard := card_le_of_left_inv_factor K a b hid
  simpa [Idx, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin] using hcard

/-- Leg-1 flattening lower bound `(Q * R) ^ m ≤ powerRank (triMatMulTensor K P Q R) m` (`P > 0`). -/
theorem mul_pow_le_triMatMulTensor_powerRank_leg1 (K : Type) [Field K]
    {P Q R : ℕ} (hP : 0 < P) (m : ℕ) :
    (Q * R) ^ m ≤ powerRank (triMatMulTensor K P Q R) m := by
  let r := powerRank (triMatMulTensor K P Q R) m
  have hdec : Decomposes (triMatMulTensor K P Q R) m r :=
    (powerRank_le_iff (triMatMulTensor K P Q R) m r).mp le_rfl
  rcases hdec with ⟨v, hv⟩
  let p₀ : Fin P := ⟨0, hP⟩
  let Idx := Fin m → Fin Q × Fin R
  let a : Fin r → Idx → K := fun l α => v l 1 α
  let b : Fin r → Idx → K := fun l β =>
    v l 0 (fun j => (p₀, (β j).1)) * v l 2 (fun j => ((β j).2, p₀))
  have hid : ∀ α β : Idx, (∑ l : Fin r, a l α * b l β) = if α = β then 1 else 0 := by
    intro α β
    let x : Fin m → ∀ s : Fin 3, TriMatLeg P Q R s := fun j s =>
      match s with
      | 0 => (p₀, (β j).1)
      | 1 => α j
      | 2 => ((β j).2, p₀)
    have hx := (hv x).symm
    simp only [Fin.prod_univ_three] at hx
    refine (Finset.sum_congr rfl fun l _ => by dsimp [a, b, x]; ring).trans (hx.trans ?_)
    by_cases hαβ : α = β
    · subst hαβ
      simp only [↓reduceIte]
      exact Finset.prod_eq_one fun j _ => by simp [triMatMulTensor, x]
    · simp only [hαβ, ↓reduceIte]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hαβ
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [triMatMulTensor, x, and_true, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro h1 h2
      exact hj (Prod.ext h1.symm h2)
  have hcard := card_le_of_left_inv_factor K a b hid
  simpa [Idx, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin] using hcard

/-- Leg-2 flattening lower bound `(R * P) ^ m ≤ powerRank (triMatMulTensor K P Q R) m` (`Q > 0`). -/
theorem mul_pow_le_triMatMulTensor_powerRank_leg2 (K : Type) [Field K]
    {P Q R : ℕ} (hQ : 0 < Q) (m : ℕ) :
    (R * P) ^ m ≤ powerRank (triMatMulTensor K P Q R) m := by
  let r := powerRank (triMatMulTensor K P Q R) m
  have hdec : Decomposes (triMatMulTensor K P Q R) m r :=
    (powerRank_le_iff (triMatMulTensor K P Q R) m r).mp le_rfl
  rcases hdec with ⟨v, hv⟩
  let q₀ : Fin Q := ⟨0, hQ⟩
  let Idx := Fin m → Fin R × Fin P
  let a : Fin r → Idx → K := fun l α => v l 2 α
  let b : Fin r → Idx → K := fun l β =>
    v l 0 (fun j => ((β j).2, q₀)) * v l 1 (fun j => (q₀, (β j).1))
  have hid : ∀ α β : Idx, (∑ l : Fin r, a l α * b l β) = if α = β then 1 else 0 := by
    intro α β
    let x : Fin m → ∀ s : Fin 3, TriMatLeg P Q R s := fun j s =>
      match s with
      | 0 => ((β j).2, q₀)
      | 1 => (q₀, (β j).1)
      | 2 => α j
    have hx := (hv x).symm
    simp only [Fin.prod_univ_three] at hx
    refine (Finset.sum_congr rfl fun l _ => by dsimp [a, b, x]; ring).trans (hx.trans ?_)
    by_cases hαβ : α = β
    · subst hαβ
      simp only [↓reduceIte]
      exact Finset.prod_eq_one fun j _ => by simp [triMatMulTensor, x]
    · simp only [hαβ, ↓reduceIte]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hαβ
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      simp only [triMatMulTensor, x, true_and, ite_eq_right_iff, one_ne_zero, imp_false, not_and]
      intro h1 h2
      exact hj (Prod.ext h1.symm h2)
  have hcard := card_le_of_left_inv_factor K a b hid
  simpa [Idx, Fintype.card_pi, Fintype.card_prod, Fintype.card_fin] using hcard

/-- Flattening asymptotic rank lower bound
`max (P * Q) (max (Q * R) (R * P)) ≤ asymptoticRank (triMatMulTensor K P Q R)` over every field `K`. -/
theorem max_pair_le_triMatMulTensor_asymptoticRank (K : Type) [Field K]
    {P Q R : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) :
    max ((P * Q : ℕ) : ℝ) (max ((Q * R : ℕ) : ℝ) ((R * P : ℕ) : ℝ)) ≤
      asymptoticRank (triMatMulTensor K P Q R) := by
  have hleg : ∀ {M : ℕ}, (∀ m : ℕ, M ^ m ≤ powerRank (triMatMulTensor K P Q R) m) →
      (M : ℝ) ≤ asymptoticRank (triMatMulTensor K P Q R) := by
    intro M hpow
    refine le_ciInf fun m => ?_
    have hm_pos : (0 : ℝ) < (m : ℕ) := Nat.cast_pos.mpr m.2
    have hcast : ((M : ℝ) ^ (m : ℕ)) ≤ (powerRank (triMatMulTensor K P Q R) m : ℝ) := by
      exact_mod_cast hpow m
    have h1 := Real.rpow_le_rpow (by positivity) hcast (by positivity : 0 ≤ 1 / ((m : ℕ) : ℝ))
    rwa [← Real.rpow_natCast_mul (Nat.cast_nonneg M), mul_one_div_cancel hm_pos.ne',
      Real.rpow_one] at h1
  exact max_le
    (hleg (mul_pow_le_triMatMulTensor_powerRank_leg0 K hR))
    (max_le
      (hleg (mul_pow_le_triMatMulTensor_powerRank_leg1 K hP))
      (hleg (mul_pow_le_triMatMulTensor_powerRank_leg2 K hQ)))

/-- **Exact Asymptotic Rank in the Unbalanced Dual-Exponent Cone**:
Whenever `log₂ Q * log₂ R + log₂ R * log₂ P ≤ log₂ P * log₂ Q` (equivalently
`1 / log₂ R ≥ 1 / log₂ P + 1 / log₂ Q`), the asymptotic rank of `⟨P, Q, R⟩` over **every** field `K`
equals `P * Q` on the nose. -/
theorem triMatMulTensor_asymptoticRank_eq_mul_of_unbalanced (K : Type) [Field K]
    {P Q R : ℕ} (hP : 1 < P) (hQ : 1 < Q) (hR : 1 < R)
    (hunbal : Real.logb 2 Q * Real.logb 2 R + Real.logb 2 R * Real.logb 2 P ≤
      Real.logb 2 P * Real.logb 2 Q) :
    asymptoticRank (triMatMulTensor K P Q R) = ((P * Q : ℕ) : ℝ) := by
  apply le_antisymm
  · refine (triMatMulTensor_asymptoticRank_le K hP hQ hR).trans_eq ?_
    have hexp : triRectExponent (Real.logb 2 P) (Real.logb 2 Q) (Real.logb 2 R) =
        Real.logb 2 P + Real.logb 2 Q := by
      unfold triRectExponent
      split_ifs
      rfl
    rw [hexp, Real.rpow_add (by norm_num),
      Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (zero_lt_one.trans hP)),
      Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast (zero_lt_one.trans hQ))]
    push_cast
    rfl
  · exact (le_max_left _ _).trans
      (max_pair_le_triMatMulTensor_asymptoticRank K
        (zero_lt_one.trans hP) (zero_lt_one.trans hQ) (zero_lt_one.trans hR))

/-! ## Asymptotic rank upper bounds from finite Kronecker powers and substitution lower bounds -/

/-- `asymptoticRank` is nonnegative for every tensor `T`. -/
theorem asymptoticRank_nonneg {K S : Type} [Field K] [Fintype S] {A : S → Type}
    (T : (∀ i, A i) → K) :
    0 ≤ asymptoticRank T := by
  refine Real.iInf_nonneg fun n => ?_
  positivity

/-- For every positive Kronecker power `m > 0`, `(asymptoticRank T) ^ m ≤ powerRank T m`. -/
theorem asymptoticRank_pow_le_powerRank {K S : Type} [Field K] [Fintype S] {A : S → Type}
    (T : (∀ i, A i) → K) {m : ℕ} (hm : 0 < m) :
    (asymptoticRank T) ^ m ≤ (powerRank T m : ℝ) := by
  let m_pos : ℕ+ := ⟨m, hm⟩
  have hbdd : BddBelow (Set.range fun n : ℕ+ => (powerRank T n : ℝ) ^ (1 / (n : ℝ))) :=
    ⟨0, by rintro _ ⟨n, rfl⟩; positivity⟩
  have hle : asymptoticRank T ≤ (powerRank T m_pos : ℝ) ^ (1 / (m_pos : ℝ)) :=
    ciInf_le hbdd m_pos
  have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpow := pow_le_pow_left₀ (asymptoticRank_nonneg T) hle m
  calc
    (asymptoticRank T) ^ m
      ≤ ((powerRank T m : ℝ) ^ (1 / (m : ℝ))) ^ m := hpow
    _ = (powerRank T m : ℝ) ^ ((1 / (m : ℝ)) * (m : ℝ)) := by
      rw [← Real.rpow_natCast ((powerRank T m : ℝ) ^ (1 / (m : ℝ))) m,
        ← Real.rpow_mul (Nat.cast_nonneg _)]
    _ = (powerRank T m : ℝ) := by
      rw [one_div_mul_cancel hm_r.ne', Real.rpow_one]

/-- Direct single-copy bridge `asymptoticRank T ≤ powerRank T 1`. -/
theorem asymptoticRank_le_powerRank_one {K S : Type} [Field K] [Fintype S] {A : S → Type}
    (T : (∀ i, A i) → K) :
    asymptoticRank T ≤ (powerRank T 1 : ℝ) := by
  simpa using asymptoticRank_pow_le_powerRank T Nat.one_pos

/-- Cyclic leg permutation `⟨P, Q, R⟩ ≃ ⟨Q, R, P⟩` preserves `powerRank` for every `m`. -/
theorem triMatMulTensor_powerRank_rotate (K : Type) [Field K] (P Q R m : ℕ) :
    powerRank (triMatMulTensor K Q R P) m ≤ powerRank (triMatMulTensor K P Q R) m := by
  let r := powerRank (triMatMulTensor K P Q R) m
  have hdec : Decomposes (triMatMulTensor K P Q R) m r :=
    (powerRank_le_iff (triMatMulTensor K P Q R) m r).mp le_rfl
  rcases hdec with ⟨v, hv⟩
  refine (powerRank_le_iff (triMatMulTensor K Q R P) m r).mpr ?_
  refine ⟨fun l s f =>
    match s with
    | 0 => v l 1 f
    | 1 => v l 2 f
    | 2 => v l 0 f, ?_⟩
  intro x
  let x' : Fin m → ∀ s : Fin 3, TriMatLeg P Q R s := fun j s =>
    match s with
    | 0 => x j 2
    | 1 => x j 0
    | 2 => x j 1
  have hx := hv x'
  have hprod_lhs : (∏ j : Fin m, triMatMulTensor K Q R P (x j)) =
      ∏ j : Fin m, triMatMulTensor K P Q R (x' j) := by
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp [triMatMulTensor, x']
    by_cases h1 : (x j 0).2 = (x j 1).1 <;>
      by_cases h2 : (x j 1).2 = (x j 2).1 <;>
      by_cases h3 : (x j 2).2 = (x j 0).1 <;>
      simp [h1, h2, h3]
  rw [hprod_lhs, hx]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fin.prod_univ_three]
  dsimp [x']
  ring

/-- Partial-row bilinear decomposition predicate on `⟨P + 1, Q, R⟩` where only the first `k ≤ Q`
entries of row `Fin.last P` remain active. -/
private def PartialLastRowDecomp (K : Type) [Field K] (P Q R k r : ℕ) : Prop :=
  ∃ (u : Fin r → Fin (P + 1) × Fin Q → K)
    (v : Fin r → Fin Q × Fin R → K)
    (w : Fin r → Fin R × Fin (P + 1) → K),
    ∀ (ab : Fin (P + 1) × Fin Q) (cd : Fin Q × Fin R) (ef : Fin R × Fin (P + 1)),
      (ab.1 = Fin.last P → ab.2.1 < k) →
      (ef.2 = Fin.last P → cd.1.1 < k) →
      (∑ l : Fin r, u l ab * v l cd * w l ef) =
        if ab.2 = cd.1 ∧ cd.2 = ef.1 ∧ ef.2 = ab.1 then 1 else 0

private lemma partialLastRowDecomp_step (K : Type) [Field K] {P Q R k r : ℕ}
    (hR : 0 < R) (hk : k < Q)
    (hdec : PartialLastRowDecomp K P Q R (k + 1) r) :
    1 ≤ r ∧ PartialLastRowDecomp K P Q R k (r - 1) := by
  rcases hdec with ⟨u, v, w, hv⟩
  let b₀ : Fin Q := ⟨k, hk⟩
  let r₀ : Fin R := ⟨0, hR⟩
  let lastP : Fin (P + 1) := Fin.last P
  have hex_l : ∃ l₀ : Fin r, u l₀ (lastP, b₀) ≠ 0 := by
    by_contra! hall
    have h1 := hv (lastP, b₀) (b₀, r₀) (r₀, lastP)
      (fun _ => Nat.lt_succ_self k) (fun _ => Nat.lt_succ_self k)
    simp only [hall, zero_mul, Finset.sum_const_zero, and_self, ↓reduceIte] at h1
    exact zero_ne_one h1
  rcases hex_l with ⟨l₀, hl₀⟩
  have hr_pos : 1 ≤ r := by have := l₀.isLt; omega
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0) with ⟨r', hr'⟩
  subst hr'
  have hsub_r : r' + 1 - 1 = r' := Nat.add_sub_cancel r' 1
  rw [hsub_r]
  refine ⟨hr_pos, ?_⟩
  let c₀ : K := u l₀ (lastP, b₀)
  let u' : Fin r' → Fin (P + 1) × Fin Q → K := fun l' ab =>
    let l := l₀.succAbove l'
    u l ab - (u l (lastP, b₀) / c₀) * u l₀ ab
  let v' : Fin r' → Fin Q × Fin R → K := fun l' => v (l₀.succAbove l')
  let w' : Fin r' → Fin R × Fin (P + 1) → K := fun l' => w (l₀.succAbove l')
  refine ⟨u', v', w', ?_⟩
  intro ab cd ef hab hef
  have hab_lt : ab.1 = lastP → ab.2.1 < k + 1 := fun h => Nat.lt_succ_of_lt (hab h)
  have hef_lt : ef.2 = lastP → cd.1.1 < k + 1 := fun h => Nat.lt_succ_of_lt (hef h)
  have hmain := hv ab cd ef hab_lt hef_lt
  have hpivot := hv (lastP, b₀) cd ef (fun _ => Nat.lt_succ_self k) hef_lt
  have hpivot_zero : (if b₀ = cd.1 ∧ cd.2 = ef.1 ∧ ef.2 = lastP then (1 : K) else 0) = 0 := by
    simp only [ite_eq_right_iff, one_ne_zero, imp_false, not_and]
    intro hbc _ hefl
    have hlt := hef hefl
    rw [← hbc] at hlt
    exact (Nat.lt_irrefl k hlt).elim
  rw [hpivot_zero] at hpivot
  have hfull_sum :
      (∑ l : Fin (r' + 1),
          (u l ab - (u l (lastP, b₀) / c₀) * u l₀ ab) * v l cd * w l ef) =
        if ab.2 = cd.1 ∧ cd.2 = ef.1 ∧ ef.2 = ab.1 then 1 else 0 := by
    have hsplit :
        (∑ l : Fin (r' + 1),
            (u l ab - (u l (lastP, b₀) / c₀) * u l₀ ab) * v l cd * w l ef) =
          (∑ l : Fin (r' + 1), u l ab * v l cd * w l ef) -
            (u l₀ ab / c₀) * (∑ l : Fin (r' + 1), u l (lastP, b₀) * v l cd * w l ef) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hsplit, hmain, hpivot, mul_zero, sub_zero]
  rw [Fin.sum_univ_succAbove _ l₀] at hfull_sum
  have hzero_l0 :
      (u l₀ ab - (u l₀ (lastP, b₀) / c₀) * u l₀ ab) * v l₀ cd * w l₀ ef = 0 := by
    have hdiv : u l₀ (lastP, b₀) / c₀ = 1 := div_self hl₀
    rw [hdiv, one_mul, sub_self, zero_mul, zero_mul]
  rw [hzero_l0, zero_add] at hfull_sum
  exact hfull_sum

private lemma partialLastRowDecomp_elim_all (K : Type) [Field K] {P Q R : ℕ} (hR : 0 < R) :
    ∀ (k : ℕ) (_hk : k ≤ Q) {r : ℕ},
      PartialLastRowDecomp K P Q R k r →
      k ≤ r ∧ PartialLastRowDecomp K P Q R 0 (r - k)
  | 0, _, r, hdec => ⟨Nat.zero_le r, by simpa using hdec⟩
  | k + 1, hk, r, hdec => by
    obtain ⟨hr1, hdec1⟩ := partialLastRowDecomp_step K hR (Nat.lt_of_succ_le hk) hdec
    obtain ⟨hkr, hdec0⟩ := partialLastRowDecomp_elim_all K hR k (Nat.le_of_succ_le hk) hdec1
    refine ⟨by omega, ?_⟩
    have hsub : r - 1 - k = r - (k + 1) := by omega
    rwa [← hsub]

/-- Characteristic-free Alder–Strassen / Brockett–Dobkin row-elimination lower bound
`(P + R - 1) * Q ≤ powerRank (triMatMulTensor K P Q R) 1` over every field `K` (`P, R > 0`). -/
theorem triMatMulTensor_powerRank_one_ge_sub_mid (K : Type) [Field K] :
    ∀ {P Q R : ℕ}, 0 < P → 0 < R →
      (P + R - 1) * Q ≤ powerRank (triMatMulTensor K P Q R) 1
  | 0, _, _, hP, _ => (Nat.not_lt_zero 0 hP).elim
  | 1, Q, R, _, _ => by
    have h := mul_pow_le_triMatMulTensor_powerRank_leg1 K (P := 1) (Q := Q) (R := R) Nat.one_pos 1
    have hrew : (1 + R - 1) * Q = (Q * R) ^ 1 := by
      rw [Nat.add_sub_cancel_left, pow_one, mul_comm]
    rwa [hrew]
  | P + 2, Q, R, _, hR => by
    let r := powerRank (triMatMulTensor K (P + 2) Q R) 1
    have hdec : Decomposes (triMatMulTensor K (P + 2) Q R) 1 r :=
      (powerRank_le_iff (triMatMulTensor K (P + 2) Q R) 1 r).mp le_rfl
    rcases hdec with ⟨v, hv⟩
    have hpartQ : PartialLastRowDecomp K (P + 1) Q R Q r := by
      refine ⟨fun l ab => v l 0 (fun _ => ab),
              fun l cd => v l 1 (fun _ => cd),
              fun l ef => v l 2 (fun _ => ef), ?_⟩
      intro ab cd ef _ _
      let x : Fin 1 → ∀ s : Fin 3, TriMatLeg (P + 2) Q R s := fun _ s =>
        match s with
        | 0 => ab
        | 1 => cd
        | 2 => ef
      have hx := (hv x).symm
      rw [Fin.prod_univ_one] at hx
      refine (Finset.sum_congr rfl fun l _ => ?_).trans hx
      rw [Fin.prod_univ_three]
    obtain ⟨hQr, hpart0⟩ := partialLastRowDecomp_elim_all K hR Q le_rfl hpartQ
    rcases hpart0 with ⟨u₀, v₀, w₀, hv₀⟩
    have hred : powerRank (triMatMulTensor K (P + 1) Q R) 1 ≤ r - Q := by
      refine (powerRank_le_iff (triMatMulTensor K (P + 1) Q R) 1 (r - Q)).mpr ?_
      refine ⟨fun l s f =>
        match s with
        | 0 => u₀ l ((f 0).1.castSucc, (f 0).2)
        | 1 => v₀ l (f 0)
        | 2 => w₀ l ((f 0).1, (f 0).2.castSucc), ?_⟩
      intro x
      rw [Fin.prod_univ_one]
      symm
      have hcast_ne : ∀ a : Fin (P + 1), a.castSucc ≠ Fin.last (P + 1) :=
        fun a => Fin.castSucc_ne_last a
      have hval := hv₀ ((x 0 0).1.castSucc, (x 0 0).2) (x 0 1) ((x 0 2).1, (x 0 2).2.castSucc)
        (fun h => (hcast_ne _ h).elim) (fun h => (hcast_ne _ h).elim)
      refine (Finset.sum_congr rfl fun l _ => ?_).trans (hval.trans ?_)
      · rw [Fin.prod_univ_three]
      · simp [triMatMulTensor, Fin.castSucc_inj]
    have ih := triMatMulTensor_powerRank_one_ge_sub_mid K
      (P := P + 1) (Q := Q) (R := R) (Nat.succ_pos P) hR
    have hstep : (P + 2 + R - 1) * Q = (P + 1 + R - 1) * Q + Q := by
      have h1 : P + 2 + R - 1 = (P + 1 + R - 1) + 1 := by omega
      rw [h1, Nat.add_mul, one_mul]
    omega

/-- **Characteristic-Free Substitution Tensor Rank Lower Bound**:
Over **every** field `K` (including `𝔽₂` and all `𝔽_q`) and for all positive dimensions
`P, Q, R > 0`,
`max ((P + R - 1) * Q) (max ((P + Q - 1) * R) ((Q + R - 1) * P)) ≤ powerRank (triMatMulTensor K P Q R) 1`. -/
theorem triMatMulTensor_powerRank_one_ge_substitution (K : Type) [Field K]
    {P Q R : ℕ} (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R) :
    max ((P + R - 1) * Q) (max ((P + Q - 1) * R) ((Q + R - 1) * P)) ≤
      powerRank (triMatMulTensor K P Q R) 1 := by
  refine max_le (triMatMulTensor_powerRank_one_ge_sub_mid K hP hR) (max_le ?_ ?_)
  · have h1 := triMatMulTensor_powerRank_one_ge_sub_mid K (P := Q) (Q := R) (R := P) hQ hP
    have hrot := triMatMulTensor_powerRank_rotate K P Q R 1
    have hrew : (P + Q - 1) * R = (Q + P - 1) * R := by rw [Nat.add_comm P Q]
    omega
  · have h1 := triMatMulTensor_powerRank_one_ge_sub_mid K (P := R) (Q := P) (R := Q) hR hQ
    have hrot1 := triMatMulTensor_powerRank_rotate K P Q R 1
    have hrot2 := triMatMulTensor_powerRank_rotate K Q R P 1
    have hrew : (Q + R - 1) * P = (R + Q - 1) * P := by rw [Nat.add_comm Q R]
    omega

/-- **Square `2 n² - n` Characteristic-Free Tensor Rank Lower Bound**:
Over **every** field `K` (including `𝔽₂ = ZMod 2` and all positive-characteristic fields), for
every `n : ℕ`, `2 * n ^ 2 - n ≤ powerRank (triMatMulTensor K n n n) 1`. -/
theorem two_mul_sq_sub_le_triMatMulTensor_powerRank_one (K : Type) [Field K] (n : ℕ) :
    2 * n ^ 2 - n ≤ powerRank (triMatMulTensor K n n n) 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h := triMatMulTensor_powerRank_one_ge_sub_mid K (P := n) (Q := n) (R := n) hn hn
    have hrew : (n + n - 1) * n = 2 * n ^ 2 - n := by
      calc
        (n + n - 1) * n = (2 * n - 1) * n := by rw [Nat.two_mul]
        _ = 2 * n * n - 1 * n := Nat.sub_mul (2 * n) 1 n
        _ = 2 * n ^ 2 - n := by rw [sq, mul_assoc, one_mul]
    rwa [← hrew]

/-! ## Schur–Maclaurin 3D word-packing balance optimality and the `γ_* = 1 / 3` threshold -/

/-- Exact homogeneous degree-4 Schur–Maclaurin identity underlying 3D rectangular block balance. -/
theorem schur_maclaurin_cubic_identity (x y z : ℝ) :
    (x * y + y * z + z * x) ^ 2 - 3 * (x + y + z) * (x * y * z) =
      ((z * (x - y)) ^ 2 + (x * (y - z)) ^ 2 + (y * (z - x)) ^ 2) / 2 := by
  ring

/-- **Schur–Maclaurin 3D Block-Packing Outer-Exponent Optimality**:
For every word-capacity exponent `γ ≥ 0` and every 3D inner-block exponent triple `(α₁, α₂, α₃)`
with `0 ≤ αᵢ < 1` and `α₁ + α₂ + α₃ ≤ γ`, the 3D block-outer-rank upper-bound exponent combined
with quadratic I/O satisfies
`max 2 (9 / 4 - 3 / 4 * γ) ≤ max 2 (triRectExponent (1 - α₁) (1 - α₂) (1 - α₃))`
(optimizing the 3D block-outer-rank scheme family rather than asserting a general Word-RAM lower
bound). -/
theorem schur_maclaurin_triRect_balance {γ α₁ α₂ α₃ : ℝ}
    (h₁ : 0 ≤ α₁) (h₂ : 0 ≤ α₂) (h₃ : 0 ≤ α₃)
    (h₁_lt : α₁ < 1) (h₂_lt : α₂ < 1) (h₃_lt : α₃ < 1)
    (hsum : α₁ + α₂ + α₃ ≤ γ) :
    max (2 : ℝ) (9 / 4 - 3 / 4 * γ) ≤
      max (2 : ℝ) (triRectExponent (1 - α₁) (1 - α₂) (1 - α₃)) := by
  by_cases hγ : 1 / 3 ≤ γ
  · have hle : 9 / 4 - 3 / 4 * γ ≤ 2 := by linarith
    rw [max_eq_left hle]
    exact le_max_left _ _
  · have hγ' : γ < 1 / 3 := not_le.mp hγ
    refine max_le (le_max_left _ _) ((?_ : 9 / 4 - 3 / 4 * γ ≤ _).trans (le_max_right _ _))
    let x := 1 - α₁
    let y := 1 - α₂
    let z := 1 - α₃
    have hx_pos : 0 < x := by dsimp [x]; linarith
    have hy_pos : 0 < y := by dsimp [y]; linarith
    have hz_pos : 0 < z := by dsimp [z]; linarith
    have hx_le : x ≤ 1 := by dsimp [x]; linarith
    have hy_le : y ≤ 1 := by dsimp [y]; linarith
    have hz_le : z ≤ 1 := by dsimp [z]; linarith
    have hx_gt : 1 / 2 < x := by dsimp [x]; linarith
    have hy_gt : 1 / 2 < y := by dsimp [y]; linarith
    have hz_gt : 1 / 2 < z := by dsimp [z]; linarith
    have hbal1 : ¬ (y * z + z * x ≤ x * y) := by
      have h2xy : 2 * (x * y) ≤ x + y := by nlinarith
      have h2z : x + y < 2 * (z * (x + y)) := by nlinarith
      linarith
    have hbal2 : ¬ (z * x + x * y ≤ y * z) := by
      have h2yz : 2 * (y * z) ≤ y + z := by nlinarith
      have h2x : y + z < 2 * (x * (y + z)) := by nlinarith
      linarith
    have hbal3 : ¬ (x * y + y * z ≤ z * x) := by
      have h2zx : 2 * (z * x) ≤ z + x := by nlinarith
      have h2y : z + x < 2 * (y * (z + x)) := by nlinarith
      linarith
    change 9 / 4 - 3 / 4 * γ ≤ triRectExponent x y z
    have hexp : triRectExponent x y z = (x * y + y * z + z * x) ^ 2 / (4 * x * y * z) := by
      unfold triRectExponent
      simp [hbal1, hbal2, hbal3]
    rw [hexp]
    have hpos : 0 < 4 * x * y * z := by positivity
    rw [le_div_iff₀ hpos]
    have hid := schur_maclaurin_cubic_identity x y z
    have hnn : 0 ≤ ((z * (x - y)) ^ 2 + (x * (y - z)) ^ 2 + (y * (z - x)) ^ 2) / 2 := by
      positivity
    have hxyz : 3 - γ ≤ x + y + z := by dsimp [x, y, z]; linarith
    have hmul : (9 / 4 - 3 / 4 * γ) * (4 * x * y * z) ≤ 3 * (x + y + z) * (x * y * z) := by
      have hpxyz : 0 < x * y * z := by positivity
      nlinarith
    linarith

/-- **Attainment of the Optimal Word-Packing Exponent at Balanced Cube Blocks**:
Choosing `α₁ = α₂ = α₃ = min γ (1 / 3) / 3` satisfies `0 ≤ αᵢ < 1`, `α₁ + α₂ + α₃ ≤ γ`, and
attains `max 2 (triRectExponent (1 - α) (1 - α) (1 - α)) = max 2 (9 / 4 - 3 / 4 * γ)`, hitting
the quadratic exponent `2` on the nose at cube-root word length `γ = 1 / 3`. -/
theorem triRect_wordPacking_achieved {γ : ℝ} (hγ : 0 ≤ γ) :
    let α := min γ (1 / 3) / 3
    0 ≤ α ∧ α < 1 ∧ α + α + α ≤ γ ∧
      max (2 : ℝ) (triRectExponent (1 - α) (1 - α) (1 - α)) =
        max (2 : ℝ) (9 / 4 - 3 / 4 * γ) := by
  intro α
  have hmin_nn : 0 ≤ min γ (1 / 3) := le_min hγ (by norm_num)
  have hmin_le : min γ (1 / 3) ≤ 1 / 3 := min_le_right _ _
  have hmin_γ : min γ (1 / 3) ≤ γ := min_le_left _ _
  have hα_nn : 0 ≤ α := by dsimp [α]; linarith
  have hα_lt : α < 1 := by dsimp [α]; linarith
  have hα_sum : α + α + α ≤ γ := by dsimp [α]; linarith
  refine ⟨hα_nn, hα_lt, hα_sum, ?_⟩
  let u := 1 - α
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hnot : ¬ (u * u + u * u ≤ u * u) := by nlinarith [mul_self_pos.mpr hu_pos.ne']
  have hval : triRectExponent u u u = 9 / 4 * u := by
    have hexp : triRectExponent u u u = (u * u + u * u + u * u) ^ 2 / (4 * u * u * u) := by
      unfold triRectExponent
      simp [hnot]
    rw [hexp]
    field_simp [hu_pos.ne']
    ring
  change max (2 : ℝ) (triRectExponent u u u) = max (2 : ℝ) (9 / 4 - 3 / 4 * γ)
  rw [hval]
  have hu_eq : 9 / 4 * u = 9 / 4 - 3 / 4 * min γ (1 / 3) := by dsimp [u, α]; ring
  rw [hu_eq]
  by_cases h : γ ≤ 1 / 3
  · rw [min_eq_left h]
  · have h' : 1 / 3 < γ := not_le.mp h
    rw [min_eq_right h'.le]
    have h1 : (9 / 4 - 3 / 4 * (1 / 3 : ℝ)) = 2 := by norm_num
    have h2 : 9 / 4 - 3 / 4 * γ ≤ 2 := by linarith
    rw [h1, max_self, max_eq_left h2]

end TruthMines.BitLevelMatrixMultiplication
