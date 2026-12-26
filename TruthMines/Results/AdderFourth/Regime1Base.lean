module

public import TruthMines.Results.AdderFourth.Param
public import TruthMines.Results.AdderFourth.Affine
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.MeanInequalities

/-!
# Gu's Conjecture 5.4 for `h = 4` in Regime 1: `a ∈ (1, 61/50]`

Proves the 1D PSD-kernel existence, attainment, and dual `ℓ² → ℓ^q` operator bound for all
`a = 1 + b ∈ (1, 61/50]` (`b ∈ (0, 11/50]`, `q = 1 + 1/b ∈ [61/11, ∞)`):
1. **Factored Krawtchouk PSD Kernel `κ1 : Kernel 3 5 8`**:
   Row 0 of `W` is `g`, rows `1..2` and `3..4` are built from lower-triangular `2 × 2` factors on
   the even (`K₂, K₄`) and odd (`K₁, K₃`) Krawtchouk subspaces orthogonal to `bin (1/2)`,
   and the shifted kernel `R((i, x), (j, y)) = K(i + y, j + x)` decomposes into two `4 × 4`
   blocks `M_e` and `M_o` whose `LDLᵀ` pivots are certified positive across `(0, 11/50]`.
2. **Non-Singular `1/b` Cancellation & Compact/Tail Fixed-Point Verification**:
   Cancels `1/b` analytically as `b → 0⁺` and partitions `c ≥ 0` at `c = 7/4` across `88`
   parameter steps on `b ∈ (0, 11/50]` (`D = 400`) at fixed-point scale `S = 10^9`: `c ∈ [0, 7/4]`
   is certified in `Regime1Compact.lean` (`Regime1Cert00`–`Regime1Cert47`), and `c ≥ 7/4` is
   certified in `Regime1Tail.lean` across 8 dyadic slices (`[7/4, 4)` plus `[4, ∞)` via
   Cauchy–Schwarz).
-/

@[expose] public section

namespace TruthMines.Results.AdderFourth

open Finset Function Real Filter Topology
open scoped Classical

open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

namespace Regime1

/-! ### 1. Elementary analytic inequalities (SOS & log majorants) -/

/-- For `u ∈ [0, 3/2]`, `Real.log (1 + u) ≤ u - u^2 / 5`. -/
theorem log_one_add_le_quint {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 3 / 2) :
    Real.log (1 + u) ≤ u - u ^ 2 / 5 := by
  let F (x : ℝ) : ℝ := x - x ^ 2 / 5 - Real.log (1 + x)
  let F' (x : ℝ) : ℝ := x * (3 - 2 * x) / (5 * (1 + x))
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (3 / 2), HasDerivAt F (F' x) x := by
    intro x hx
    have hxp : 0 < 1 + x := by linarith [hx.1]
    have h1 : HasDerivAt (fun z : ℝ ↦ z - z ^ 2 / 5) (1 - 2 * x / 5) x := by
      convert (hasDerivAt_id' x).sub (((hasDerivAt_id' x).pow 2).div_const 5) using 1; ring
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 + x)⁻¹ x := by
      convert ((hasDerivAt_id' x).const_add 1).log hxp.ne' using 1; ring
    convert h1.sub h2 using 1
    simp only [F']; field_simp [hxp.ne']; ring
  have hmono : MonotoneOn F (Set.Icc 0 (3 / 2)) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (3 / 2))
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv x (interior_subset hx)).hasDerivWithinAt)
      (fun x hx ↦ by
        have hx_in := interior_subset hx
        simp only [F']
        exact div_nonneg (by nlinarith [hx_in.1, hx_in.2]) (by linarith [hx_in.1]))
  have h0 : F 0 = 0 := by simp [F]
  have hle := hmono ⟨le_rfl, by norm_num⟩ ⟨hu0, hu⟩ hu0
  rw [h0] at hle
  simp only [F] at hle; linarith


/-! ### 2. Factored Krawtchouk PSD Kernel `κ1 : Kernel 3 5 8` -/

noncomputable section

def K0Vec : Count 4 → ℝ := ![1, 1, 1, 1, 1]
def K1Vec : Count 4 → ℝ := ![-4, -2, 0, 2, 4]
def K2Vec : Count 4 → ℝ := ![6, 0, -2, 0, 6]
def K3Vec : Count 4 → ℝ := ![-4, 2, 0, -2, 4]
def K4Vec : Count 4 → ℝ := ![1, -1, 1, -1, 1]

def Le00 : ℝ := Real.sqrt (3 / 500)
def Le10 : ℝ := -(1 / Real.sqrt 60)
def Le11 (b : ℝ) : ℝ := Real.sqrt ((43 + 30 * b) / 300)
def Lo00 (b : ℝ) : ℝ := Real.sqrt ((236 - 150 * b) / 1000)
def Lo10 (b : ℝ) : ℝ := (-50 * b / 1000) / Lo00 b
def Lo11 (b : ℝ) : ℝ := Real.sqrt (26 / 1000 - Lo10 b ^ 2)

/-- The 4 Krawtchouk rows `Eta b : Fin 4 → Count 4 → ℝ`, each orthogonal to the fair binomial
vector `bin (1 / 2)` (see `Eta_orth_bin` and `Eta_orth_g_q1`). -/
def Eta (b : ℝ) : Fin 4 → Count 4 → ℝ
  | 0 => fun k ↦ Le00 * K2Vec k + Le10 * K4Vec k
  | 1 => fun k ↦ Le11 b * K4Vec k
  | 2 => fun k ↦ Lo00 b * K1Vec k + Lo10 b * K3Vec k
  | 3 => fun k ↦ Lo11 b * K3Vec k

/-- The 5-row factor `W1 v : Fin 5 → Count 4 → ℝ` of `K`. -/
def W1 (v : Param) : Fin 5 → Count 4 → ℝ :=
  Fin.cons v.g (fun r k ↦ Real.sqrt v.b * Eta v.b r k)

private theorem g_krawtchouk (v : Param) (k : Count 4) :
    v.g k = K0Vec k + v.m2 * K2Vec k + v.m4 * K4Vec k := by
  have hZ : v.Z ≠ 0 := v.Z_pos.ne'
  have hZdef : v.Z = 2 + 8 * v.t1 + 6 * v.t2 := rfl
  fin_cases k <;> simp [Param.g, K0Vec, K2Vec, K4Vec, Param.c, Param.m2, Param.m4] <;>
    (field_simp [hZ]; linarith [hZdef])

private theorem Eta_orth_bin (b : ℝ) (r : Fin 4) :
    ∑ k : Count 4, Eta b r k * bin (1 / 2) k = 0 := by
  rw [Fin.sum_univ_five]
  fin_cases r <;>
    simp [Eta, K1Vec, K2Vec, K3Vec, K4Vec, bin, ways, term, Nat.choose] <;> ring

private theorem Eta_orth_g_q1 (v : Param) (r : Fin 4) :
    ∑ k : Count 4, v.g k ^ (v.q - 1) * Eta v.b r k = 0 := by
  have hgq (k : Count 4) : v.g k ^ (v.q - 1) = v.c ^ (v.q - 1) * (ways k : ℝ) := by
    have h4 : v.t1 ^ (v.q - 1) = 4 := by
      unfold Param.t1; rw [← rpow_mul (by norm_num), mul_comm, v.q_sub_one_mul_b, rpow_one]
    have h6 : v.t2 ^ (v.q - 1) = 6 := by
      unfold Param.t2; rw [← rpow_mul (by norm_num), mul_comm, v.q_sub_one_mul_b, rpow_one]
    fin_cases k <;> simp [Param.g, ways, Nat.choose] <;>
      rw [mul_rpow v.c_pos.le (by positivity [v.t1_pos, v.t2_pos])] <;> simp [h4, h6]
  simp_rw [hgq]; rw [Fin.sum_univ_five]
  fin_cases r <;>
    simp [Eta, K1Vec, K2Vec, K3Vec, K4Vec, ways, Nat.choose] <;> ring

private theorem W1_refl (v : Param) (i j : Count 4) :
    (∑ c : Fin 5, W1 v c i.rev * W1 v c j.rev) = ∑ c : Fin 5, W1 v c i * W1 v c j := by
  have hrev_g : ∀ k : Count 4, v.g k.rev = v.g k := by
    intro k; fin_cases k <;> rfl
  have hrev0 : ∀ k : Count 4, Eta v.b 0 k.rev = Eta v.b 0 k := by
    intro k; fin_cases k <;> simp [Eta, K2Vec, K4Vec, Fin.rev]
  have hrev1 : ∀ k : Count 4, Eta v.b 1 k.rev = Eta v.b 1 k := by
    intro k; fin_cases k <;> simp [Eta, K4Vec, Fin.rev]
  have hrev2 : ∀ k : Count 4, Eta v.b 2 k.rev = -Eta v.b 2 k := by
    intro k; fin_cases k <;> simp [Eta, K1Vec, K3Vec, Fin.rev] <;> ring
  have hrev3 : ∀ k : Count 4, Eta v.b 3 k.rev = -Eta v.b 3 k := by
    intro k; fin_cases k <;> simp [Eta, K3Vec, Fin.rev]
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [W1, Fin.cons_zero, Fin.cons_succ, Fin.isValue,
    show (1 : Fin 5) = Fin.succ 0 from rfl,
    show (2 : Fin 5) = Fin.succ 1 from rfl,
    show (3 : Fin 5) = Fin.succ 2 from rfl,
    show (4 : Fin 5) = Fin.succ 3 from rfl]
  rw [hrev_g i, hrev_g j, hrev0 i, hrev0 j, hrev1 i, hrev1 j, hrev2 i, hrev2 j, hrev3 i, hrev3 j]
  ring

/-! #### Shifted 8-point Krawtchouk decomposition `R = Φ_eᵀ M_e Φ_e + Φ_oᵀ M_o Φ_o` -/

def sigBool (x : Bool) : ℝ := if x then 1 else -1
def J0Vec : Count 3 → ℝ := ![1, 1, 1, 1]
def J1Vec : Count 3 → ℝ := ![-3, -1, 1, 3]
def J2Vec : Count 3 → ℝ := ![3, -1, -1, 3]
def J3Vec : Count 3 → ℝ := ![-1, 1, -1, 1]

def PhiE : Fin 4 → Count 3 × Bool → ℝ
  | 0 => fun z ↦ J0Vec z.1
  | 1 => fun z ↦ J1Vec z.1 * sigBool z.2
  | 2 => fun z ↦ J2Vec z.1
  | 3 => fun z ↦ J3Vec z.1 * sigBool z.2

def PhiO : Fin 4 → Count 3 × Bool → ℝ
  | 0 => fun z ↦ J0Vec z.1 * sigBool z.2
  | 1 => fun z ↦ J1Vec z.1
  | 2 => fun z ↦ J2Vec z.1 * sigBool z.2
  | 3 => fun z ↦ J3Vec z.1

def o11Val (b : ℝ) : ℝ := (236 - 150 * b) / 1000
def o13Val (b : ℝ) : ℝ := -50 * b / 1000
def e44Val (b : ℝ) : ℝ := (16 + 10 * b) / 100

def MeCol0 (v : Param) : Fin 3 → ℝ := ![v.b * o11Val v.b, v.m2, v.b * o13Val v.b]

def SeDivB (v : Param) : Fin 3 → Fin 3 → ℝ :=
  let m2b := v.m2 / v.b
  let m4b := v.m4 / v.b
  let o11 := o11Val v.b
  let o13 := o13Val v.b
  ![![v.b * m2b ^ 2 + 3 / 500 - v.b * o11 ^ 2, o13 - v.b * m2b * o11, v.b * m2b * m4b - 1 / 100 - v.b * o11 * o13],
    ![o13 - v.b * m2b * o11,                   3 / 500,               13 / 500 - v.b * m2b * o13],
    ![v.b * m2b * m4b - 1 / 100 - v.b * o11 * o13, 13 / 500 - v.b * m2b * o13, v.b * m4b ^ 2 + e44Val v.b - v.b * o13 ^ 2]]

def MoDivB (v : Param) : Fin 4 → Fin 4 → ℝ :=
  let m2b := v.m2 / v.b
  let m4b := v.m4 / v.b
  let o11 := o11Val v.b
  let o13 := o13Val v.b
  ![![o11, m2b, o13, m4b],
    ![m2b, o11, v.b * m2b ^ 2 + 3 / 500, o13],
    ![o13, v.b * m2b ^ 2 + 3 / 500, 13 / 500, v.b * m2b * m4b - 1 / 100],
    ![m4b, o13, v.b * m2b * m4b - 1 / 100, 13 / 500]]

/-- Direct polynomial form of `M_e` (zero division by `b`, for fast `ring` reduction). -/
def MeRaw (v : Param) : Fin 4 → Fin 4 → ℝ :=
  let o11 := o11Val v.b
  let o13 := o13Val v.b
  ![![1, v.b * o11, v.m2, v.b * o13],
    ![v.b * o11, v.m2 ^ 2 + v.b * (3 / 500), v.b * o13, v.m2 * v.m4 - v.b * (1 / 100)],
    ![v.m2, v.b * o13, v.m2 ^ 2 + v.b * (3 / 500), v.b * (13 / 500)],
    ![v.b * o13, v.m2 * v.m4 - v.b * (1 / 100), v.b * (13 / 500), v.m4 ^ 2 + v.b * e44Val v.b]]

/-- Direct polynomial form of `M_o` (zero division by `b`, for fast `ring` reduction). -/
def MoRaw (v : Param) : Fin 4 → Fin 4 → ℝ :=
  let o11 := o11Val v.b
  let o13 := o13Val v.b
  ![![v.b * o11, v.m2, v.b * o13, v.m4],
    ![v.m2, v.b * o11, v.m2 ^ 2 + v.b * (3 / 500), v.b * o13],
    ![v.b * o13, v.m2 ^ 2 + v.b * (3 / 500), v.b * (13 / 500), v.m2 * v.m4 - v.b * (1 / 100)],
    ![v.m4, v.b * o13, v.m2 * v.m4 - v.b * (1 / 100), v.b * (13 / 500)]]

def MeSchur (v : Param) : Fin 4 → Fin 4 → ℝ :=
  let c := MeCol0 v
  let S := SeDivB v
  ![![1, c 0, c 1, c 2],
    ![c 0, c 0 * c 0 + v.b * S 0 0, c 0 * c 1 + v.b * S 0 1, c 0 * c 2 + v.b * S 0 2],
    ![c 1, c 1 * c 0 + v.b * S 1 0, c 1 * c 1 + v.b * S 1 1, c 1 * c 2 + v.b * S 1 2],
    ![c 2, c 2 * c 0 + v.b * S 2 0, c 2 * c 1 + v.b * S 2 1, c 2 * c 2 + v.b * S 2 2]]

private theorem MeRaw_eq_schur (v : Param) (p q : Fin 4) :
    MeRaw v p q = MeSchur v p q := by
  have hb : v.b ≠ 0 := v.hb0.ne'
  fin_cases p <;> fin_cases q <;>
    simp [MeRaw, MeSchur, MeCol0, SeDivB] <;> field_simp [hb] <;> ring

private theorem MoRaw_eq_divB (v : Param) (p q : Fin 4) :
    MoRaw v p q = v.b * MoDivB v p q := by
  have hb : v.b ≠ 0 := v.hb0.ne'
  fin_cases p <;> fin_cases q <;>
    simp [MoRaw, MoDivB] <;> field_simp [hb]

set_option maxHeartbeats 800000 in
private theorem krawtchouk_shifted_poly (b m2 m4 : ℝ)
    (i : Count 3) (x : Bool) (j : Count 3) (y : Bool) :
    let a := step i y
    let b' := step j x
    let g_a := K0Vec a + m2 * K2Vec a + m4 * K4Vec a
    let g_b := K0Vec b' + m2 * K2Vec b' + m4 * K4Vec b'
    let o11 := o11Val b
    let o13 := o13Val b
    let Me : Fin 4 → Fin 4 → ℝ :=
      ![![1, b * o11, m2, b * o13],
        ![b * o11, m2 ^ 2 + b * (3 / 500), b * o13, m2 * m4 - b * (1 / 100)],
        ![m2, b * o13, m2 ^ 2 + b * (3 / 500), b * (13 / 500)],
        ![b * o13, m2 * m4 - b * (1 / 100), b * (13 / 500), m4 ^ 2 + b * e44Val b]]
    let Mo : Fin 4 → Fin 4 → ℝ :=
      ![![b * o11, m2, b * o13, m4],
        ![m2, b * o11, m2 ^ 2 + b * (3 / 500), b * o13],
        ![b * o13, m2 ^ 2 + b * (3 / 500), b * (13 / 500), m2 * m4 - b * (1 / 100)],
        ![m4, b * o13, m2 * m4 - b * (1 / 100), b * (13 / 500)]]
    g_a * g_b +
      b * ((3 / 500 : ℝ) * K2Vec a * K2Vec b' - (1 / 100 : ℝ) * (K2Vec a * K4Vec b' + K4Vec a * K2Vec b') +
        e44Val b * K4Vec a * K4Vec b') +
      b * (o11 * K1Vec a * K1Vec b' + o13 * (K1Vec a * K3Vec b' + K3Vec a * K1Vec b') +
        (26 / 1000 : ℝ) * K3Vec a * K3Vec b') =
      (∑ p : Fin 4, ∑ q : Fin 4, PhiE p (i, x) * Me p q * PhiE q (j, y)) +
      (∑ p : Fin 4, ∑ q : Fin 4, PhiO p (i, x) * Mo p q * PhiO q (j, y)) := by
  intro a b' g_a g_b o11 o13 Me Mo
  fin_cases i <;> cases x <;> fin_cases j <;> cases y <;>
    simp [a, b', g_a, g_b, o11, o13, Me, Mo, step, Bool.toNat,
      Fin.sum_univ_four, K0Vec, K1Vec, K2Vec, K3Vec, K4Vec,
      PhiE, PhiO, sigBool, J0Vec, J1Vec, J2Vec, J3Vec, o11Val, o13Val, e44Val] <;>
    ring

private theorem W1_shifted_eq_blocks (v : Param) (hb : v.b ≤ 11 / 50)
    (i : Count 3) (x : Bool) (j : Count 3) (y : Bool) :
    (∑ c : Fin 5, W1 v c (step i y) * W1 v c (step j x)) =
      (∑ p : Fin 4, ∑ q : Fin 4, PhiE p (i, x) * MeRaw v p q * PhiE q (j, y)) +
      (∑ p : Fin 4, ∑ q : Fin 4, PhiO p (i, x) * MoRaw v p q * PhiO q (j, y)) := by
  have hb0 : 0 < v.b := v.hb0
  have hsb : Real.sqrt v.b ^ 2 = v.b := Real.sq_sqrt hb0.le
  have hle00 : Le00 ^ 2 = 3 / 500 := Real.sq_sqrt (by norm_num)
  have hle10 : Le10 ^ 2 = 1 / 60 := by
    unfold Le10; rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hle01 : Le00 * Le10 = -1 / 100 := by
    unfold Le00 Le10
    have h1 : (1 : ℝ) / Real.sqrt 60 = Real.sqrt (1 / 60) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [h1, mul_neg, ← Real.sqrt_mul (by norm_num),
      show (3 / 500 : ℝ) * (1 / 60) = (1 / 100 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  have hle11 : Le11 v.b ^ 2 = (43 + 30 * v.b) / 300 := Real.sq_sqrt (by positivity)
  have hlo00_pos : 0 < (236 - 150 * v.b) / 1000 := by linarith
  have hlo00 : Lo00 v.b ^ 2 = (236 - 150 * v.b) / 1000 := Real.sq_sqrt hlo00_pos.le
  have hlo00_ne : Lo00 v.b ≠ 0 := (Real.sqrt_pos.mpr hlo00_pos).ne'
  have hlo01 : Lo00 v.b * Lo10 v.b = -50 * v.b / 1000 := by
    unfold Lo10; exact mul_div_cancel₀ _ hlo00_ne
  have hlo10_sq_le : Lo10 v.b ^ 2 ≤ 26 / 1000 := by
    unfold Lo10; rw [div_pow, hlo00, div_le_iff₀ hlo00_pos]; nlinarith [hb0, hb]
  have hlo11 : Lo11 v.b ^ 2 = 26 / 1000 - Lo10 v.b ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hlo10_sq_le)
  have hK (a b' : Count 4) :
      (∑ c : Fin 5, W1 v c a * W1 v c b') =
        v.g a * v.g b' +
        v.b * ((3 / 500 : ℝ) * K2Vec a * K2Vec b' - (1 / 100 : ℝ) * (K2Vec a * K4Vec b' + K4Vec a * K2Vec b') +
          e44Val v.b * K4Vec a * K4Vec b') +
        v.b * (o11Val v.b * K1Vec a * K1Vec b' + o13Val v.b * (K1Vec a * K3Vec b' + K3Vec a * K1Vec b') +
          (26 / 1000 : ℝ) * K3Vec a * K3Vec b') := by
    rw [Fin.sum_univ_five]
    simp only [W1, Fin.cons_zero, Fin.cons_succ,
      show (1 : Fin 5) = Fin.succ 0 from rfl,
      show (2 : Fin 5) = Fin.succ 1 from rfl,
      show (3 : Fin 5) = Fin.succ 2 from rfl,
      show (4 : Fin 5) = Fin.succ 3 from rfl, Eta, e44Val, o11Val, o13Val]
    linear_combination
      v.b * K2Vec a * K2Vec b' * hle00 +
      v.b * (K2Vec a * K4Vec b' + K4Vec a * K2Vec b') * hle01 +
      v.b * K4Vec a * K4Vec b' * (hle10 + hle11) +
      v.b * K1Vec a * K1Vec b' * hlo00 +
      v.b * (K1Vec a * K3Vec b' + K3Vec a * K1Vec b') * hlo01 +
      v.b * K3Vec a * K3Vec b' * hlo11 +
      ((Le00 * K2Vec a + Le10 * K4Vec a) * (Le00 * K2Vec b' + Le10 * K4Vec b') +
       Le11 v.b * K4Vec a * (Le11 v.b * K4Vec b') +
       (Lo00 v.b * K1Vec a + Lo10 v.b * K3Vec a) * (Lo00 v.b * K1Vec b' + Lo10 v.b * K3Vec b') +
       Lo11 v.b * K3Vec a * (Lo11 v.b * K3Vec b')) * hsb
  rw [hK, g_krawtchouk v (step i y), g_krawtchouk v (step j x)]
  exact krawtchouk_shifted_poly v.b v.m2 v.m4 i x j y

/-! #### `3 × 3` and `4 × 4` `LDLᵀ` factorizations -/

def LDL3Pos (S : Fin 3 → Fin 3 → ℝ) : Prop :=
  let d0 := S 0 0
  let l10 := S 1 0 / d0
  let l20 := S 2 0 / d0
  let d1 := S 1 1 - l10 ^ 2 * d0
  let l21 := (S 2 1 - l20 * l10 * d0) / d1
  let d2 := S 2 2 - l20 ^ 2 * d0 - l21 ^ 2 * d1
  0 < d0 ∧ 0 < d1 ∧ 0 < d2

def LDL4Pos (M : Fin 4 → Fin 4 → ℝ) : Prop :=
  let d0 := M 0 0
  let l10 := M 1 0 / d0
  let l20 := M 2 0 / d0
  let l30 := M 3 0 / d0
  let d1 := M 1 1 - l10 ^ 2 * d0
  let l21 := (M 2 1 - l20 * l10 * d0) / d1
  let l31 := (M 3 1 - l30 * l10 * d0) / d1
  let d2 := M 2 2 - l20 ^ 2 * d0 - l21 ^ 2 * d1
  let l32 := (M 3 2 - l30 * l20 * d0 - l31 * l21 * d1) / d2
  let d3 := M 3 3 - l30 ^ 2 * d0 - l31 ^ 2 * d1 - l32 ^ 2 * d2
  0 < d0 ∧ 0 < d1 ∧ 0 < d2 ∧ 0 < d3

private theorem ldl3_factor {S : Fin 3 → Fin 3 → ℝ} (hsym : ∀ i j, S i j = S j i)
    (hpos : LDL3Pos S) :
    ∃ L : Fin 3 → Fin 3 → ℝ, ∀ i j : Fin 3, S i j = ∑ t : Fin 3, L i t * L j t := by
  rcases hpos with ⟨hd0, hd1, hd2⟩
  set d0 := S 0 0
  set l10 := S 1 0 / d0
  set l20 := S 2 0 / d0
  set d1 := S 1 1 - l10 ^ 2 * d0
  set l21 := (S 2 1 - l20 * l10 * d0) / d1
  set d2 := S 2 2 - l20 ^ 2 * d0 - l21 ^ 2 * d1
  refine ⟨![![Real.sqrt d0, 0, 0],
            ![Real.sqrt d0 * l10, Real.sqrt d1, 0],
            ![Real.sqrt d0 * l20, Real.sqrt d1 * l21, Real.sqrt d2]], ?_⟩
  have s0 : Real.sqrt d0 ^ 2 = d0 := Real.sq_sqrt hd0.le
  have s1 : Real.sqrt d1 ^ 2 = d1 := Real.sq_sqrt hd1.le
  have s2 : Real.sqrt d2 ^ 2 = d2 := Real.sq_sqrt hd2.le
  have h01 : S 0 1 = S 1 0 := hsym 0 1
  have h02 : S 0 2 = S 2 0 := hsym 0 2
  have h12 : S 1 2 = S 2 1 := hsym 1 2
  intro i j
  rw [Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp
  · linarith [s0]
  · rw [h01]; calc S 1 0 = d0 * l10 := (mul_div_cancel₀ _ hd0.ne').symm
      _ = Real.sqrt d0 * (Real.sqrt d0 * l10) := by linear_combination -l10 * s0
  · rw [h02]; calc S 2 0 = d0 * l20 := (mul_div_cancel₀ _ hd0.ne').symm
      _ = Real.sqrt d0 * (Real.sqrt d0 * l20) := by linear_combination -l20 * s0
  · calc S 1 0 = d0 * l10 := (mul_div_cancel₀ _ hd0.ne').symm
      _ = Real.sqrt d0 * l10 * Real.sqrt d0 := by linear_combination -l10 * s0
  · linear_combination -l10 ^ 2 * s0 - s1
  · rw [h12]
    have hl21 : d1 * l21 = S 2 1 - l20 * l10 * d0 := mul_div_cancel₀ _ hd1.ne'
    linear_combination -hl21 - l10 * l20 * s0 - l21 * s1
  · calc S 2 0 = d0 * l20 := (mul_div_cancel₀ _ hd0.ne').symm
      _ = Real.sqrt d0 * l20 * Real.sqrt d0 := by linear_combination -l20 * s0
  · have hl21 : d1 * l21 = S 2 1 - l20 * l10 * d0 := mul_div_cancel₀ _ hd1.ne'
    linear_combination -hl21 - l10 * l20 * s0 - l21 * s1
  · linear_combination -l20 ^ 2 * s0 - l21 ^ 2 * s1 - s2

private theorem ldl4_factor {M : Fin 4 → Fin 4 → ℝ} (hsym : ∀ i j, M i j = M j i)
    (hpos : LDL4Pos M) :
    ∃ L : Fin 4 → Fin 4 → ℝ, ∀ i j : Fin 4, M i j = ∑ t : Fin 4, L i t * L j t := by
  rcases hpos with ⟨hd0, hd1, hd2, hd3⟩
  set d0 := M 0 0
  set l10 := M 1 0 / d0
  set l20 := M 2 0 / d0
  set l30 := M 3 0 / d0
  set d1 := M 1 1 - l10 ^ 2 * d0
  set l21 := (M 2 1 - l20 * l10 * d0) / d1
  set l31 := (M 3 1 - l30 * l10 * d0) / d1
  set d2 := M 2 2 - l20 ^ 2 * d0 - l21 ^ 2 * d1
  set l32 := (M 3 2 - l30 * l20 * d0 - l31 * l21 * d1) / d2
  set d3 := M 3 3 - l30 ^ 2 * d0 - l31 ^ 2 * d1 - l32 ^ 2 * d2
  refine ⟨![![Real.sqrt d0, 0, 0, 0],
            ![Real.sqrt d0 * l10, Real.sqrt d1, 0, 0],
            ![Real.sqrt d0 * l20, Real.sqrt d1 * l21, Real.sqrt d2, 0],
            ![Real.sqrt d0 * l30, Real.sqrt d1 * l31, Real.sqrt d2 * l32, Real.sqrt d3]], ?_⟩
  have s0 : Real.sqrt d0 ^ 2 = d0 := Real.sq_sqrt hd0.le
  have s1 : Real.sqrt d1 ^ 2 = d1 := Real.sq_sqrt hd1.le
  have s2 : Real.sqrt d2 ^ 2 = d2 := Real.sq_sqrt hd2.le
  have s3 : Real.sqrt d3 ^ 2 = d3 := Real.sq_sqrt hd3.le
  have h10 : d0 * l10 = M 1 0 := mul_div_cancel₀ _ hd0.ne'
  have h20 : d0 * l20 = M 2 0 := mul_div_cancel₀ _ hd0.ne'
  have h30 : d0 * l30 = M 3 0 := mul_div_cancel₀ _ hd0.ne'
  have h21 : d1 * l21 = M 2 1 - l20 * l10 * d0 := mul_div_cancel₀ _ hd1.ne'
  have h31 : d1 * l31 = M 3 1 - l30 * l10 * d0 := mul_div_cancel₀ _ hd1.ne'
  have h32 : d2 * l32 = M 3 2 - l30 * l20 * d0 - l31 * l21 * d1 := mul_div_cancel₀ _ hd2.ne'
  have sym01 : M 0 1 = M 1 0 := hsym 0 1
  have sym02 : M 0 2 = M 2 0 := hsym 0 2
  have sym03 : M 0 3 = M 3 0 := hsym 0 3
  have sym12 : M 1 2 = M 2 1 := hsym 1 2
  have sym13 : M 1 3 = M 3 1 := hsym 1 3
  have sym23 : M 2 3 = M 3 2 := hsym 2 3
  intro i j
  rw [Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp
  · linarith [s0]
  · linear_combination sym01 - h10 - l10 * s0
  · linear_combination sym02 - h20 - l20 * s0
  · linear_combination sym03 - h30 - l30 * s0
  · linear_combination -h10 - l10 * s0
  · linear_combination -l10 ^ 2 * s0 - s1
  · linear_combination sym12 - h21 - l10 * l20 * s0 - l21 * s1
  · linear_combination sym13 - h31 - l10 * l30 * s0 - l31 * s1
  · linear_combination -h20 - l20 * s0
  · linear_combination -h21 - l10 * l20 * s0 - l21 * s1
  · linear_combination -l20 ^ 2 * s0 - l21 ^ 2 * s1 - s2
  · linear_combination sym23 - h32 - l20 * l30 * s0 - l21 * l31 * s1 - l32 * s2
  · linear_combination -h30 - l30 * s0
  · linear_combination -h31 - l10 * l30 * s0 - l31 * s1
  · linear_combination -h32 - l20 * l30 * s0 - l21 * l31 * s1 - l32 * s2
  · linear_combination -l30 ^ 2 * s0 - l31 ^ 2 * s1 - l32 ^ 2 * s2 - s3

/-- Given `LDL3Pos (SeDivB v)` and `LDL4Pos (MoDivB v)`, constructs `κ1 : Kernel 3 5 8`
with `κ1.W = W1 v` and `κ1.Attains v.a v.C`. -/
theorem exists_kernel1 (v : Param) (hb : v.b ≤ 11 / 50)
    (hSe : LDL3Pos (SeDivB v)) (hMo : LDL4Pos (MoDivB v)) :
    ∃ κ : Kernel 3 5 8, κ.W = W1 v ∧ κ.Attains v.a v.C := by
  have hSe_sym : ∀ i j, SeDivB v i j = SeDivB v j i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [SeDivB]
  have hMo_sym : ∀ i j, MoDivB v i j = MoDivB v j i := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [MoDivB]
  obtain ⟨Ls, hLs⟩ := ldl3_factor hSe_sym hSe
  obtain ⟨Lo, hLo⟩ := ldl4_factor hMo_sym hMo
  let c := MeCol0 v
  let sb := Real.sqrt v.b
  let Le4 : Fin 4 → Fin 4 → ℝ :=
    ![![1, 0, 0, 0],
      ![c 0, sb * Ls 0 0, sb * Ls 0 1, sb * Ls 0 2],
      ![c 1, sb * Ls 1 0, sb * Ls 1 1, sb * Ls 1 2],
      ![c 2, sb * Ls 2 0, sb * Ls 2 1, sb * Ls 2 2]]
  let Lo4 : Fin 4 → Fin 4 → ℝ := fun p t ↦ sb * Lo p t
  have hsb : sb ^ 2 = v.b := Real.sq_sqrt v.hb0.le
  have hLs' : ∀ i j : Fin 3, SeDivB v i j = Ls i 0 * Ls j 0 + Ls i 1 * Ls j 1 + Ls i 2 * Ls j 2 := by
    intro i j; simpa [Fin.sum_univ_three] using hLs i j
  have hMe_fac (p q : Fin 4) : MeRaw v p q = ∑ t : Fin 4, Le4 p t * Le4 q t := by
    rw [MeRaw_eq_schur, Fin.sum_univ_four]
    fin_cases p <;> fin_cases q <;> simp [MeSchur, Le4, c]
    · linear_combination v.b * hLs' 0 0 - (Ls 0 0 * Ls 0 0 + Ls 0 1 * Ls 0 1 + Ls 0 2 * Ls 0 2) * hsb
    · linear_combination v.b * hLs' 0 1 - (Ls 0 0 * Ls 1 0 + Ls 0 1 * Ls 1 1 + Ls 0 2 * Ls 1 2) * hsb
    · linear_combination v.b * hLs' 0 2 - (Ls 0 0 * Ls 2 0 + Ls 0 1 * Ls 2 1 + Ls 0 2 * Ls 2 2) * hsb
    · linear_combination v.b * hLs' 1 0 - (Ls 1 0 * Ls 0 0 + Ls 1 1 * Ls 0 1 + Ls 1 2 * Ls 0 2) * hsb
    · linear_combination v.b * hLs' 1 1 - (Ls 1 0 * Ls 1 0 + Ls 1 1 * Ls 1 1 + Ls 1 2 * Ls 1 2) * hsb
    · linear_combination v.b * hLs' 1 2 - (Ls 1 0 * Ls 2 0 + Ls 1 1 * Ls 2 1 + Ls 1 2 * Ls 2 2) * hsb
    · linear_combination v.b * hLs' 2 0 - (Ls 2 0 * Ls 0 0 + Ls 2 1 * Ls 0 1 + Ls 2 2 * Ls 0 2) * hsb
    · linear_combination v.b * hLs' 2 1 - (Ls 2 0 * Ls 1 0 + Ls 2 1 * Ls 1 1 + Ls 2 2 * Ls 1 2) * hsb
    · linear_combination v.b * hLs' 2 2 - (Ls 2 0 * Ls 2 0 + Ls 2 1 * Ls 2 1 + Ls 2 2 * Ls 2 2) * hsb
  have hMo_fac (p q : Fin 4) : MoRaw v p q = ∑ t : Fin 4, Lo4 p t * Lo4 q t := by
    rw [MoRaw_eq_divB, hLo p q, mul_sum]
    refine sum_congr rfl fun t _ ↦ ?_
    dsimp only [Lo4]
    linear_combination -(Lo p t * Lo q t) * hsb
  let U1 : Fin 8 → Count 3 × Bool → ℝ := fun t z ↦
    if ht : t.val < 4 then
      ∑ p : Fin 4, Le4 p ⟨t.val, ht⟩ * PhiE p z
    else
      ∑ p : Fin 4, Lo4 p ⟨t.val - 4, by omega⟩ * PhiO p z
  let κ : Kernel 3 5 8 :=
    { W := W1 v
      U := U1
      refl := W1_refl v
      cross := by
        intro i x j y
        rw [W1_shifted_eq_blocks v hb i x j y]
        simp_rw [hMe_fac, hMo_fac, Fin.sum_univ_eight, Fin.sum_univ_four]
        dsimp only [U1, Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two]
        norm_num [Fin.sum_univ_four]
        ring }
  refine ⟨κ, rfl, ?_⟩
  unfold Kernel.Attains
  have hrhs : v.C ^ 2 * lp v.a (fun i : Count 4 ↦ bin (1 / 2) i) ^ 2 = 1 := by
    have hlp : 0 < lp v.a (fun i : Count 4 ↦ bin (1 / 2) i) :=
      rpow_pos_of_pos (binPowers_pos 4 v.a (by norm_num) (by norm_num)) _
    unfold Param.C
    rw [← mul_pow, inv_mul_cancel₀ hlp.ne', one_pow]
  rw [hrhs, Fin.sum_univ_succ]
  have hg_bin : ∑ i : Count 4, v.g i * bin (1 / 2) i = 1 := by
    have hZ : v.Z ≠ 0 := v.Z_pos.ne'
    have hZdef : v.Z = 2 + 8 * v.t1 + 6 * v.t2 := rfl
    rw [Fin.sum_univ_five]
    simp [Param.g, Param.c, bin, ways, term, Nat.choose]
    field_simp [hZ]; linarith [hZdef]
  have hrest : ∑ r : Fin 4, (∑ i : Count 4, κ.W r.succ i * bin (1 / 2) i) ^ 2 = 0 := by
    refine sum_eq_zero fun r _ ↦ ?_
    have h0 : ∑ i : Count 4, κ.W r.succ i * bin (1 / 2) i = 0 := by
      change ∑ i : Count 4, (Real.sqrt v.b * Eta v.b r i) * bin (1 / 2) i = 0
      simp_rw [mul_assoc, ← mul_sum, Eta_orth_bin, mul_zero]
    rw [h0, sq, mul_zero]
  change (∑ i : Count 4, v.g i * bin (1 / 2) i) ^ 2 + _ = 1
  rw [hg_bin, hrest]; norm_num

/-! ### 3. Analytic reductions for the dual `ℓ² → ℓ^q` bound of `W1` -/

theorem g_rpow_q_sub_two_div_G0 (v : Param) (k : Count 4) :
    v.g k ^ (v.q - 2) / v.G0 = (ways k : ℝ) / (16 * v.g k) := by
  have hgk : 0 < v.g k := v.g_pos k
  have hZ : v.Z ≠ 0 := v.Z_pos.ne'
  have hc : 0 < v.c := v.c_pos
  have hcq : 0 < v.c ^ (v.q - 1) := rpow_pos_of_pos hc _
  have hgq1 : v.g k ^ (v.q - 1) = v.c ^ (v.q - 1) * (ways k : ℝ) := by
    have h4 : v.t1 ^ (v.q - 1) = 4 := by
      unfold Param.t1; rw [← rpow_mul (by norm_num), mul_comm, v.q_sub_one_mul_b, rpow_one]
    have h6 : v.t2 ^ (v.q - 1) = 6 := by
      unfold Param.t2; rw [← rpow_mul (by norm_num), mul_comm, v.q_sub_one_mul_b, rpow_one]
    fin_cases k <;> simp [Param.g, ways, Nat.choose] <;>
      rw [mul_rpow hc.le (by positivity [v.t1_pos, v.t2_pos])] <;> simp [h4, h6]
  have hsplit_g : v.g k ^ (v.q - 1) = v.g k ^ (v.q - 2) * v.g k := by
    rw [← rpow_add_one hgk.ne']; congr 1; ring
  have hG0 : v.G0 = 16 * v.c ^ (v.q - 1) := by
    rw [v.G0_eq]
    have hsplit_c : v.c ^ v.q = v.c ^ (v.q - 1) * v.c := by
      rw [← rpow_add_one hc.ne']; congr 1; ring
    rw [hsplit_c]
    unfold Param.c
    field_simp [hZ]
  rw [hG0, div_eq_div_iff (mul_ne_zero (by norm_num) hcq.ne') (mul_ne_zero (by norm_num) hgk.ne')]
  linear_combination 16 * (hgq1.symm.trans hsplit_g).symm

private theorem diff_grad_gt_two {q : ℝ} (hq : 2 < q) (x : ℝ) :
    HasDerivAt (AdderCube.grad q) ((q - 1) * |x| ^ (q - 2)) x := by
  by_cases hx : x = 0
  · subst hx
    rw [hasDerivAt_iff_tendsto_slope]
    have hq2 : q - 2 ≠ 0 := by linarith
    simp only [abs_zero, Real.zero_rpow hq2, mul_zero]
    refine Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_
    have hqp : 0 < q - 2 := by linarith
    refine ⟨ε ^ (1 / (q - 2)), rpow_pos_of_pos hε _, fun y hy hdist ↦ ?_⟩
    have hy0 : y ≠ 0 := hy
    simp only [Real.dist_eq, sub_zero, slope_def_field, AdderCube.grad, zero_pow (by norm_num : 2 ≠ 0),
      Real.zero_rpow (by linarith : (q - 2) / 2 ≠ 0), mul_zero] at hdist ⊢
    have hval : y * (y ^ 2) ^ ((q - 2) / 2) / y = |y| ^ (q - 2) := by
      rw [mul_div_cancel_left₀ _ hy0, ← AdderSquare.sq_power]
    rw [hval, abs_of_nonneg (rpow_nonneg (abs_nonneg y) _)]
    calc |y| ^ (q - 2) < (ε ^ (1 / (q - 2))) ^ (q - 2) :=
          rpow_lt_rpow (abs_nonneg y) hdist hqp
      _ = ε := by rw [← rpow_mul hε.le, one_div_mul_cancel hq2, rpow_one]
  · have hp : 0 < x ^ 2 := sq_pos_of_ne_zero hx
    have he : x ^ 2 * (x ^ 2) ^ ((q - 2) / 2 - 1) = (x ^ 2) ^ ((q - 2) / 2) := by
      rw [mul_comm, ← rpow_add_one hp.ne', sub_add_cancel]
    rw [← AdderSquare.sq_power]
    convert (hasDerivAt_id' x).mul (((hasDerivAt_pow 2 x)).rpow_const
      (p := (q - 2) / 2) (.inl hp.ne')) using 1
    · ext z; simp only [AdderCube.grad]; rfl
    · norm_num; linear_combination -(q - 2) * he

/-- Homogeneous second-derivative reduction for any kernel `κ` with `κ.W = W1 v`. -/
theorem bounded_of_W1_second_deriv (v : Param) (hb_lt : v.b < 1)
    {κ : Kernel 3 5 8} (hW : κ.W = W1 v)
    (h2 : ∀ (w : Fin 4 → ℝ), ∑ r : Fin 4, w r ^ 2 = 1 → ∀ c : ℝ, 0 ≤ c →
      ∑ k : Count 4, ((ways k : ℝ) / (16 * v.g k)) * (∑ r : Fin 4, w r * Eta v.b r k) ^ 2 *
        (|1 + v.b * c * ((∑ r : Fin 4, w r * Eta v.b r k) / v.g k)| /
          Real.sqrt (1 + v.b * c ^ 2)) ^ ((1 - v.b) / v.b) ≤
        (1 + c ^ 2) / (1 + v.b * c ^ 2)) :
    κ.Bounded v.a v.C := by
  have hq_gt2 : 2 < v.q := by
    unfold Param.q
    have : 1 < v.b⁻¹ := one_lt_inv₀ v.hb0 |>.mpr hb_lt
    linarith
  have hq_sub2 : v.q - 2 = (1 - v.b) / v.b := by
    unfold Param.q; have hb := v.hb0.ne'; field_simp [hb]; ring
  have hsb_pos : 0 < Real.sqrt v.b := Real.sqrt_pos.mpr v.hb0
  have hsb_sq : Real.sqrt v.b ^ 2 = v.b := Real.sq_sqrt v.hb0.le
  have hline_one : ∀ (w : Fin 4 → ℝ), ∑ r : Fin 4, w r ^ 2 = 1 → ∀ t : ℝ,
      (∑ k : Count 4, |v.g k + t * (Real.sqrt v.b * ∑ r : Fin 4, w r * Eta v.b r k)| ^ v.q) ≤
        v.G0 * (1 + t ^ 2) ^ (v.q / 2) := by
    intro w hw t
    let d (k : Count 4) : ℝ := Real.sqrt v.b * ∑ r : Fin 4, w r * Eta v.b r k
    let F (z : ℝ) : ℝ := ∑ k : Count 4, |v.g k + z * d k| ^ v.q
    let F' (z : ℝ) : ℝ := v.q * ∑ k : Count 4, d k * AdderCube.grad v.q (v.g k + z * d k)
    let F'' (z : ℝ) : ℝ :=
      v.q * (v.q - 1) * ∑ k : Count 4, d k ^ 2 * |v.g k + z * d k| ^ (v.q - 2)
    let G (z : ℝ) : ℝ := v.G0 * (1 + z ^ 2) ^ (v.q / 2)
    let G' (z : ℝ) : ℝ := v.q * v.G0 * z * (1 + z ^ 2) ^ (v.q / 2 - 1)
    let G'' (z : ℝ) : ℝ :=
      v.q * v.G0 * (1 + z ^ 2) ^ (v.q / 2 - 2) * (1 + (v.q - 1) * z ^ 2)
    have hF : ∀ z, HasDerivAt F (F' z) z := by
      intro z
      have hterm (k : Count 4) :
          HasDerivAt (fun r : ℝ ↦ |v.g k + r * d k| ^ v.q)
            (v.q * (d k * AdderCube.grad v.q (v.g k + z * d k))) z := by
        have hd1 := AdderCube.diff_abs hq_gt2.le (v.g k + z * d k)
        have hd2 : HasDerivAt (fun r : ℝ ↦ v.g k + r * d k) (d k) z := by
          simpa using ((hasDerivAt_id' z).mul_const (d k)).const_add (v.g k)
        convert hd1.comp z hd2 using 1
        · ext r; rfl
        · simp only [AdderCube.grad, AdderSquare.sq_power]; ring
      convert HasDerivAt.fun_sum (u := univ) (fun k _ ↦ hterm k) using 1
      simp only [F', mul_sum]
    have hF' : ∀ z, HasDerivAt F' (F'' z) z := by
      intro z
      have hterm (k : Count 4) :
          HasDerivAt (fun r : ℝ ↦ d k * AdderCube.grad v.q (v.g k + r * d k))
            ((v.q - 1) * (d k ^ 2 * |v.g k + z * d k| ^ (v.q - 2))) z := by
        have hd1 := diff_grad_gt_two hq_gt2 (v.g k + z * d k)
        have hd2 : HasDerivAt (fun r : ℝ ↦ v.g k + r * d k) (d k) z := by
          simpa using ((hasDerivAt_id' z).mul_const (d k)).const_add (v.g k)
        convert (hd1.comp z hd2).const_mul (d k) using 1
        · ext r; rfl
        · ring
      convert (HasDerivAt.fun_sum (u := univ) (fun k _ ↦ hterm k)).const_mul v.q using 1
      simp only [F'', mul_sum, mul_assoc]
    have hG : ∀ z, HasDerivAt G (G' z) z := by
      intro z
      have hp : 0 < 1 + z ^ 2 := by positivity
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * z) z := by
        simpa using ((hasDerivAt_id' z).pow 2).const_add (1 : ℝ)
      convert (hd1.rpow_const (p := v.q / 2) (.inl hp.ne')).const_mul v.G0 using 1
      simp only [G']; ring
    have hG' : ∀ z, HasDerivAt G' (G'' z) z := by
      intro z
      have hp : 0 < 1 + z ^ 2 := by positivity
      have hd1 : HasDerivAt (fun r : ℝ ↦ 1 + r ^ 2) (2 * z) z := by
        simpa using ((hasDerivAt_id' z).pow 2).const_add (1 : ℝ)
      have hd2 := hd1.rpow_const (p := v.q / 2 - 1) (.inl hp.ne')
      have hd3 := (hasDerivAt_id' z).mul hd2
      convert hd3.const_mul (v.q * v.G0) using 1
      · ext r; simp only [G', Pi.mul_apply]; ring
      · have hexp : (1 + z ^ 2) ^ (v.q / 2 - 1) = (1 + z ^ 2) ^ (v.q / 2 - 2) * (1 + z ^ 2) := by
          rw [← rpow_add_one hp.ne']; congr 1; ring
        have hexp2 : (v.q / 2 - 1) - 1 = v.q / 2 - 2 := by ring
        rw [hexp2, hexp]; simp only [G'']; ring
    have h0 : F 0 = G 0 := by
      simp only [F, G, Param.G0, zero_mul, add_zero, zero_pow (by norm_num : 2 ≠ 0), one_rpow, mul_one]
      exact sum_congr rfl fun k _ ↦ by rw [abs_of_pos (v.g_pos k)]
    have h0' : F' 0 = G' 0 := by
      simp only [F', G', zero_mul, add_zero, mul_zero]
      have hgrad (k : Count 4) : AdderCube.grad v.q (v.g k) = v.g k ^ (v.q - 1) := by
        unfold AdderCube.grad
        rw [AdderSquare.sq_power, abs_of_pos (v.g_pos k), ← rpow_one_add' (v.g_pos k).le (by linarith)]
        congr 1; ring
      have hsum : ∑ k : Count 4, d k * AdderCube.grad v.q (v.g k) = 0 := by
        simp_rw [hgrad, d, mul_assoc, sum_mul]
        rw [← mul_sum, sum_comm]
        have horth : ∑ y : Fin 4, ∑ x : Count 4, w y * (Eta v.b y x * v.g x ^ (v.q - 1)) = 0 := by
          refine sum_eq_zero fun r _ ↦ ?_
          rw [← mul_sum]
          have h1 := Eta_orth_g_q1 v r
          have h2 : ∑ x : Count 4, Eta v.b r x * v.g x ^ (v.q - 1) =
              ∑ x : Count 4, v.g x ^ (v.q - 1) * Eta v.b r x :=
            sum_congr rfl fun x _ ↦ mul_comm _ _
          rw [h2, h1, mul_zero]
        simp_rw [mul_assoc] at *
        rw [horth, mul_zero]
      rw [hsum, mul_zero]
    have h2z : ∀ z, F'' z ≤ G'' z := by
      intro z
      let c : ℝ := |z| / Real.sqrt v.b
      let w' : Fin 4 → ℝ := fun r ↦ if 0 ≤ z then w r else -w r
      have hc0 : 0 ≤ c := div_nonneg (abs_nonneg z) hsb_pos.le
      have hw' : ∑ r : Fin 4, w' r ^ 2 = 1 := by
        by_cases hz : 0 ≤ z
        · simp only [w', hz, ↓reduceIte]; exact hw
        · simp only [w', hz, ↓reduceIte, neg_sq]; exact hw
      have hbc2 : v.b * c ^ 2 = z ^ 2 := by
        simp only [c, div_pow, sq_abs, hsb_sq]
        field_simp [v.hb0.ne']
      have hzd (k : Count 4) : z * d k = v.b * c * ∑ r : Fin 4, w' r * Eta v.b r k := by
        simp only [d, c]
        by_cases hz : 0 ≤ z
        · simp only [w', hz, ↓reduceIte, abs_of_nonneg hz]
          have h1 : v.b * (z / Real.sqrt v.b) = z * Real.sqrt v.b := by
            calc v.b * (z / Real.sqrt v.b) = Real.sqrt v.b ^ 2 * (z / Real.sqrt v.b) := by rw [hsb_sq]
              _ = z * Real.sqrt v.b := by field_simp [hsb_pos.ne']
          rw [h1]; ring
        · have hzn : z < 0 := lt_of_not_ge hz
          simp only [w', hz, ↓reduceIte, abs_of_neg hzn, neg_mul, sum_neg_distrib, mul_neg]
          have h1 : v.b * (-z / Real.sqrt v.b) = -z * Real.sqrt v.b := by
            calc v.b * (-z / Real.sqrt v.b) = Real.sqrt v.b ^ 2 * (-z / Real.sqrt v.b) := by rw [hsb_sq]
              _ = -z * Real.sqrt v.b := by field_simp [hsb_pos.ne']
          rw [h1]; ring
      have hd_sq (k : Count 4) : (v.q - 1) * d k ^ 2 = (∑ r : Fin 4, w' r * Eta v.b r k) ^ 2 := by
        have h1 : d k ^ 2 = v.b * (∑ r : Fin 4, w' r * Eta v.b r k) ^ 2 := by
          simp only [d, mul_pow, hsb_sq]
          by_cases hz : 0 ≤ z
          · simp only [w', hz, ↓reduceIte]
          · simp only [w', hz, ↓reduceIte, neg_mul, sum_neg_distrib, neg_sq]
        rw [h1, ← mul_assoc, v.q_sub_one_mul_b, one_mul]
      have hp : 0 < 1 + z ^ 2 := by positivity
      set R := Real.sqrt (1 + v.b * c ^ 2)
      have hR_pos : 0 < R := Real.sqrt_pos.mpr (by rw [hbc2]; exact hp)
      have hstep := h2 w' hw' c hc0
      have hscale : 0 < v.q * v.G0 * R ^ (v.q - 2) :=
        mul_pos (mul_pos v.q_pos v.G0_pos) (rpow_pos_of_pos hR_pos _)
      have hmul := mul_le_mul_of_nonneg_left hstep hscale.le
      have hlhs :
          v.q * v.G0 * R ^ (v.q - 2) *
            (∑ k : Count 4, ((ways k : ℝ) / (16 * v.g k)) * (∑ r : Fin 4, w' r * Eta v.b r k) ^ 2 *
              (|1 + v.b * c * ((∑ r : Fin 4, w' r * Eta v.b r k) / v.g k)| / R) ^ ((1 - v.b) / v.b)) =
            F'' z := by
        simp only [F'']
        rw [mul_sum, mul_assoc v.q (v.q - 1), mul_sum, mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        have hgk := v.g_pos k
        rw [← mul_assoc (v.q - 1), ← g_rpow_q_sub_two_div_G0 v k, ← hq_sub2, hd_sq k, hzd k]
        have habs_eq : |v.g k + v.b * c * ∑ r : Fin 4, w' r * Eta v.b r k| ^ (v.q - 2) =
            v.g k ^ (v.q - 2) * R ^ (v.q - 2) *
              (|1 + v.b * c * ((∑ r : Fin 4, w' r * Eta v.b r k) / v.g k)| / R) ^ (v.q - 2) := by
          rw [div_rpow (abs_nonneg _) hR_pos.le]
          have hR_ne : (R ^ (v.q - 2)) ≠ 0 := (rpow_pos_of_pos hR_pos _).ne'
          rw [mul_assoc (v.g k ^ (v.q - 2)), mul_div_cancel₀ _ hR_ne]
          rw [← mul_rpow hgk.le (abs_nonneg _), ← abs_of_pos hgk, ← abs_mul]
          congr 2; rw [abs_of_pos hgk]; field_simp [hgk.ne']
        rw [habs_eq]
        field_simp [v.G0_pos.ne']
      have hrhs :
          v.q * v.G0 * R ^ (v.q - 2) * ((1 + c ^ 2) / (1 + v.b * c ^ 2)) = G'' z := by
        have hR_eq : R = (1 + z ^ 2) ^ (1 / 2 : ℝ) := by
          simp only [R, hbc2, Real.sqrt_eq_rpow]
        have hRq : R ^ (v.q - 2) = (1 + z ^ 2) ^ (v.q / 2 - 2) * (1 + z ^ 2) := by
          rw [hR_eq, ← rpow_mul hp.le, ← rpow_add_one hp.ne']
          congr 1; ring
        have hqz : 1 + (v.q - 1) * z ^ 2 = 1 + c ^ 2 := by
          rw [← hbc2, ← mul_assoc, v.q_sub_one_mul_b, one_mul]
        rw [hRq, hbc2, ← hqz]
        simp only [G'']
        field_simp [hp.ne']
      linarith only [hmul, hlhs, hrhs]
    exact le_of_second_deriv_le hF hG hF' hG' h0 h0' h2z t
  have hline_ne : ∀ (s : ℝ) (a : Fin 4 → ℝ), s ≠ 0 →
      (∑ k : Count 4, |s * v.g k + Real.sqrt v.b * ∑ r : Fin 4, a r * Eta v.b r k| ^ v.q) ≤
        v.G0 * (s ^ 2 + ∑ r : Fin 4, a r ^ 2) ^ (v.q / 2) := by
    intro s a hs
    by_cases ha : ∑ r : Fin 4, a r ^ 2 = 0
    · have ha0 : ∀ r : Fin 4, a r = 0 := by
        intro r
        have hsum4 : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 + a 3 ^ 2 = 0 := by
          simpa [Fin.sum_univ_four, add_assoc] using ha
        have h0 : a 0 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
        have h1 : a 1 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
        have h2 : a 2 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
        have h3 : a 3 = 0 := by nlinarith [sq_nonneg (a 0), sq_nonneg (a 1), sq_nonneg (a 2), sq_nonneg (a 3)]
        fin_cases r <;> [exact h0; exact h1; exact h2; exact h3]
      simp only [ha0, zero_mul, sum_const_zero, mul_zero, add_zero, zero_pow (by norm_num : 2 ≠ 0)]
      have hl : (∑ k : Count 4, |s * v.g k| ^ v.q) = |s| ^ v.q * v.G0 := by
        simp_rw [abs_mul, mul_rpow (abs_nonneg _) (abs_nonneg _), ← mul_sum]
        congr 1; exact sum_congr rfl fun k _ ↦ by rw [abs_of_pos (v.g_pos k)]
      rw [hl, ← AdderSquare.sq_power, mul_comm]
    · have ha_pos : 0 < ∑ r : Fin 4, a r ^ 2 :=
        lt_of_le_of_ne (sum_nonneg fun r _ ↦ sq_nonneg _) (Ne.symm ha)
      set rn := Real.sqrt (∑ r : Fin 4, a r ^ 2)
      have hrn : 0 < rn := Real.sqrt_pos.mpr ha_pos
      have hrn2 : rn ^ 2 = ∑ r : Fin 4, a r ^ 2 := Real.sq_sqrt ha_pos.le
      let w : Fin 4 → ℝ := fun r ↦ a r / rn
      have hw : ∑ r : Fin 4, w r ^ 2 = 1 := by
        simp_rw [w, div_pow, ← sum_div, hrn2, div_self ha_pos.ne']
      have hstep := hline_one w hw (rn / s)
      have hs_pos : 0 < |s| ^ v.q := rpow_pos_of_pos (abs_pos.mpr hs) _
      have hmul := mul_le_mul_of_nonneg_left hstep hs_pos.le
      have hlhs :
          |s| ^ v.q * (∑ k : Count 4, |v.g k + (rn / s) * (Real.sqrt v.b * ∑ r : Fin 4, w r * Eta v.b r k)| ^ v.q) =
            ∑ k : Count 4, |s * v.g k + Real.sqrt v.b * ∑ r : Fin 4, a r * Eta v.b r k| ^ v.q := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ ↦ ?_
        rw [← mul_rpow (abs_nonneg _) (abs_nonneg _), ← abs_mul]
        congr 2
        have hw_sum : rn * ∑ r : Fin 4, w r * Eta v.b r k = ∑ r : Fin 4, a r * Eta v.b r k := by
          rw [mul_sum]; refine sum_congr rfl fun r _ ↦ ?_
          simp only [w]; field_simp [hrn.ne']
        calc s * (v.g k + rn / s * (Real.sqrt v.b * ∑ r : Fin 4, w r * Eta v.b r k))
            = s * v.g k + Real.sqrt v.b * (rn * ∑ r : Fin 4, w r * Eta v.b r k) := by
              field_simp [hs]
          _ = s * v.g k + Real.sqrt v.b * ∑ r : Fin 4, a r * Eta v.b r k := by rw [hw_sum]
      have hrhs :
          |s| ^ v.q * (v.G0 * (1 + (rn / s) ^ 2) ^ (v.q / 2)) =
            v.G0 * (s ^ 2 + ∑ r : Fin 4, a r ^ 2) ^ (v.q / 2) := by
        have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
        rw [← AdderSquare.sq_power, mul_left_comm, ← mul_rpow hs2.le (by positivity)]
        congr 2; rw [div_pow, hrn2]; field_simp [hs2.ne']
      linarith only [hmul, hlhs, hrhs]
  have hline : ∀ (s : ℝ) (a : Fin 4 → ℝ),
      (∑ k : Count 4, |s * v.g k + Real.sqrt v.b * ∑ r : Fin 4, a r * Eta v.b r k| ^ v.q) ≤
        v.G0 * (s ^ 2 + ∑ r : Fin 4, a r ^ 2) ^ (v.q / 2) := by
    intro s a
    by_cases hs : s = 0
    · subst hs
      have hcontL : Continuous (fun z : ℝ ↦
          ∑ k : Count 4, |z * v.g k + Real.sqrt v.b * ∑ r : Fin 4, a r * Eta v.b r k| ^ v.q) := by
        refine continuous_finsetSum _ fun k _ ↦ ?_
        exact Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr v.q_pos.le)
      have hcontR : Continuous (fun z : ℝ ↦ v.G0 * (z ^ 2 + ∑ r : Fin 4, a r ^ 2) ^ (v.q / 2)) := by
        refine continuous_const.mul ?_
        exact Continuous.rpow_const (by fun_prop) (fun _ ↦ Or.inr (by positivity [v.q_pos]))
      have hL := (hcontL.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      have hR := (hcontR.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
      exact le_of_tendsto_of_tendsto hL hR
        (eventually_nhdsWithin_of_forall fun z hz ↦ hline_ne z a hz)
    · exact hline_ne s a hs
  refine κ.bounded_of_dual v.a_gt_one v.q_gt_one v.holder_conj v.C_pos.le fun wf ↦ ?_
  rw [v.C_rpow_q]
  have hwf_entry (k : Count 4) :
      ∑ c : Fin 5, κ.W c k * wf c =
        wf 0 * v.g k + Real.sqrt v.b * ∑ r : Fin 4, wf r.succ * Eta v.b r k := by
    rw [hW, Fin.sum_univ_succ]
    simp only [W1, Fin.cons_zero, Fin.cons_succ, mul_sum]
    rw [mul_comm (v.g k) (wf 0)]
    congr 1; refine sum_congr rfl fun r _ ↦ by ring
  have hwf_norm : ∑ c : Fin 5, wf c ^ 2 = wf 0 ^ 2 + ∑ r : Fin 4, wf r.succ ^ 2 :=
    Fin.sum_univ_succ _
  simp_rw [hwf_entry, hwf_norm]
  exact hline (wf 0) (fun r ↦ wf r.succ)

/-! #### Even/odd `S³` Cauchy–Schwarz, Sylvester, Bernstein, and Taylor lemmas -/

def meVal (b : ℝ) : Count 4 → ℝ :=
  ![(256 + 100 * b) / 1000, (160 + 100 * b) / 1000, (224 + 100 * b) / 1000,
    (160 + 100 * b) / 1000, (256 + 100 * b) / 1000]

def moVal (b : ℝ) : Count 4 → ℝ :=
  ![(4192 - 4000 * b) / 1000, (1048 - 200 * b) / 1000, 0,
    (1048 - 200 * b) / 1000, (4192 - 4000 * b) / 1000]

def eVec (b : ℝ) (w : Fin 4 → ℝ) (k : Count 4) : ℝ :=
  w 0 * Eta b 0 k + w 1 * Eta b 1 k

def oVec (b : ℝ) (w : Fin 4 → ℝ) (k : Count 4) : ℝ :=
  w 2 * Eta b 2 k + w 3 * Eta b 3 k

theorem d_eq_eVec_add_oVec (b : ℝ) (w : Fin 4 → ℝ) (k : Count 4) :
    ∑ r : Fin 4, w r * Eta b r k = eVec b w k + oVec b w k := by
  rw [Fin.sum_univ_four]; simp only [eVec, oVec]; ring

theorem eVec_rev (b : ℝ) (w : Fin 4 → ℝ) (k : Count 4) :
    eVec b w k.rev = eVec b w k := by
  fin_cases k <;> simp [eVec, Eta, K2Vec, K4Vec, Fin.rev]

theorem oVec_rev (b : ℝ) (w : Fin 4 → ℝ) (k : Count 4) :
    oVec b w k.rev = -oVec b w k := by
  fin_cases k <;> simp [oVec, Eta, K1Vec, K3Vec, Fin.rev] <;> ring

theorem oVec_two (b : ℝ) (w : Fin 4 → ℝ) : oVec b w 2 = 0 := by
  change w 2 * (Lo00 b * K1Vec 2 + Lo10 b * K3Vec 2) + w 3 * (Lo11 b * K3Vec 2) = 0
  have h1 : K1Vec 2 = 0 := rfl
  have h3 : K3Vec 2 = 0 := rfl
  rw [h1, h3]; ring

theorem Eta_even_sq_sum {b : ℝ} (hb0 : 0 ≤ b) (k : Count 4) :
    Eta b 0 k ^ 2 + Eta b 1 k ^ 2 = meVal b k := by
  have hle00 : Le00 ^ 2 = 3 / 500 := Real.sq_sqrt (by norm_num)
  have hle10 : Le10 ^ 2 = 1 / 60 := by
    unfold Le10; rw [neg_sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hle01 : Le00 * Le10 = -1 / 100 := by
    unfold Le00 Le10
    have h1 : (1 : ℝ) / Real.sqrt 60 = Real.sqrt (1 / 60) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    rw [h1, mul_neg, ← Real.sqrt_mul (by norm_num),
      show (3 / 500 : ℝ) * (1 / 60) = (1 / 100 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]; ring
  have hle11 : Le11 b ^ 2 = (43 + 30 * b) / 300 := Real.sq_sqrt (by positivity)
  fin_cases k <;> simp [Eta, K2Vec, K4Vec, meVal]
  · linear_combination 36 * hle00 + 12 * hle01 + hle10 + hle11
  · linear_combination hle10 + hle11
  · linear_combination 4 * hle00 - 4 * hle01 + hle10 + hle11
  · linear_combination hle10 + hle11
  · linear_combination 36 * hle00 + 12 * hle01 + hle10 + hle11

theorem Eta_odd_sq_sum {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 11 / 50) (k : Count 4) :
    Eta b 2 k ^ 2 + Eta b 3 k ^ 2 = moVal b k := by
  have hlo00_pos : 0 < (236 - 150 * b) / 1000 := by linarith
  have hlo00 : Lo00 b ^ 2 = (236 - 150 * b) / 1000 := Real.sq_sqrt hlo00_pos.le
  have hlo00_ne : Lo00 b ≠ 0 := (Real.sqrt_pos.mpr hlo00_pos).ne'
  have hlo01 : Lo00 b * Lo10 b = -50 * b / 1000 := by
    unfold Lo10; exact mul_div_cancel₀ _ hlo00_ne
  have hlo10_sq_le : Lo10 b ^ 2 ≤ 26 / 1000 := by
    unfold Lo10; rw [div_pow, hlo00, div_le_iff₀ hlo00_pos]; nlinarith
  have hlo11 : Lo11 b ^ 2 = 26 / 1000 - Lo10 b ^ 2 :=
    Real.sq_sqrt (sub_nonneg.mpr hlo10_sq_le)
  fin_cases k <;> simp [Eta, K1Vec, K3Vec, moVal]
  · linear_combination 16 * hlo00 + 32 * hlo01 + 16 * hlo11
  · linear_combination 4 * hlo00 - 8 * hlo01 + 4 * hlo11
  · linear_combination 4 * hlo00 - 8 * hlo01 + 4 * hlo11
  · linear_combination 16 * hlo00 + 32 * hlo01 + 16 * hlo11

theorem eVec_sq_le {b : ℝ} (hb0 : 0 ≤ b) (w : Fin 4 → ℝ) (k : Count 4) :
    eVec b w k ^ 2 ≤ meVal b k * (w 0 ^ 2 + w 1 ^ 2) := by
  rw [← Eta_even_sq_sum hb0 k]
  unfold eVec
  nlinarith [sq_nonneg (w 0 * Eta b 1 k - w 1 * Eta b 0 k)]

theorem oVec_sq_le {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 11 / 50) (w : Fin 4 → ℝ) (k : Count 4) :
    oVec b w k ^ 2 ≤ moVal b k * (w 2 ^ 2 + w 3 ^ 2) := by
  rw [← Eta_odd_sq_sum hb0 hb k]
  unfold oVec
  nlinarith [sq_nonneg (w 2 * Eta b 3 k - w 3 * Eta b 2 k)]

theorem d_sq_le_sum {b : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 11 / 50)
    {w : Fin 4 → ℝ} (hw : ∑ r : Fin 4, w r ^ 2 = 1) (k : Count 4) :
    (eVec b w k + oVec b w k) ^ 2 ≤ meVal b k + moVal b k ∧
    (eVec b w k - oVec b w k) ^ 2 ≤ meVal b k + moVal b k := by
  have he := eVec_sq_le hb0 w k
  have ho := oVec_sq_le hb0 hb w k
  have hme_nn : 0 ≤ meVal b k := by fin_cases k <;> simp [meVal] <;> linarith
  have hmo_nn : 0 ≤ moVal b k := by fin_cases k <;> simp [moVal] <;> linarith
  have hw4 : (w 0 ^ 2 + w 1 ^ 2) + (w 2 ^ 2 + w 3 ^ 2) = 1 := by
    have := hw; rw [Fin.sum_univ_four] at this; linarith
  set re2 := w 0 ^ 2 + w 1 ^ 2
  set ro2 := w 2 ^ 2 + w 3 ^ 2
  have hcs : (meVal b k * re2) * (moVal b k * ro2) ≤
      ((meVal b k * ro2 + moVal b k * re2) / 2) ^ 2 := by
    nlinarith [sq_nonneg (meVal b k * ro2 - moVal b k * re2),
      show (meVal b k * re2) * (moVal b k * ro2) = (meVal b k * ro2) * (moVal b k * re2) by ring]
  have heo : |eVec b w k * oVec b w k| ≤ (meVal b k * ro2 + moVal b k * re2) / 2 := by
    have h1 : (eVec b w k * oVec b w k) ^ 2 ≤ ((meVal b k * ro2 + moVal b k * re2) / 2) ^ 2 :=
      (by nlinarith [sq_nonneg (eVec b w k), sq_nonneg (oVec b w k)] :
        (eVec b w k * oVec b w k) ^ 2 ≤ (meVal b k * re2) * (moVal b k * ro2)).trans hcs
    have h2 : 0 ≤ (meVal b k * ro2 + moVal b k * re2) / 2 := by
      have : 0 ≤ re2 := by positivity
      have : 0 ≤ ro2 := by positivity
      positivity
    exact abs_le.mpr (abs_le_of_sq_le_sq' h1 h2)
  have habs := abs_le.mp heo
  have htot : meVal b k * re2 + moVal b k * ro2 + (meVal b k * ro2 + moVal b k * re2) =
      meVal b k + moVal b k := by
    linear_combination (meVal b k + moVal b k) * hw4
  constructor <;> nlinarith

/-- Unit-circle parameterization of the odd pair `(oVec b w 0, oVec b w 1)`. -/
theorem exists_odd_unit (b : ℝ) {w : Fin 4 → ℝ} (hw : ∑ r : Fin 4, w r ^ 2 = 1) :
    ∃ u0 u1 : ℝ, u0 ^ 2 + u1 ^ 2 = 1 ∧
      oVec b w 0 ^ 2 = (1 - (w 0 ^ 2 + w 1 ^ 2)) *
        (u0 * (-4 * Lo00 b - 4 * Lo10 b) + u1 * (-4 * Lo11 b)) ^ 2 ∧
      oVec b w 1 ^ 2 = (1 - (w 0 ^ 2 + w 1 ^ 2)) *
        (u0 * (-2 * Lo00 b + 2 * Lo10 b) + u1 * (2 * Lo11 b)) ^ 2 := by
  have hw4 : (w 0 ^ 2 + w 1 ^ 2) + (w 2 ^ 2 + w 3 ^ 2) = 1 := by
    have := hw; rw [Fin.sum_univ_four] at this; linarith
  have hro_eq : 1 - (w 0 ^ 2 + w 1 ^ 2) = w 2 ^ 2 + w 3 ^ 2 := by linarith
  rw [hro_eq]
  by_cases h0 : w 2 ^ 2 + w 3 ^ 2 = 0
  · have hw2 : w 2 = 0 := by nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
    have hw3 : w 3 = 0 := by nlinarith [sq_nonneg (w 2), sq_nonneg (w 3)]
    refine ⟨1, 0, by norm_num, ?_, ?_⟩ <;> simp [oVec, hw2, hw3]
  · have hpos : 0 < w 2 ^ 2 + w 3 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm h0)
    set ro := Real.sqrt (w 2 ^ 2 + w 3 ^ 2)
    have hro : 0 < ro := Real.sqrt_pos.mpr hpos
    have hro2 : ro ^ 2 = w 2 ^ 2 + w 3 ^ 2 := Real.sq_sqrt hpos.le
    refine ⟨w 2 / ro, w 3 / ro, ?_, ?_, ?_⟩
    · rw [div_pow, div_pow, ← add_div, hro2, div_self hpos.ne']
    · simp only [oVec, Eta, K1Vec, K3Vec, Matrix.cons_val_zero]
      rw [← hro2, ← mul_pow]; congr 1; field_simp [hro.ne']; ring
    · simp only [oVec, Eta, K1Vec, K3Vec, Matrix.cons_val_one, Matrix.cons_val_zero]
      rw [← hro2, ← mul_pow]; congr 1; field_simp [hro.ne']

/-- Upper bound on a `2 × 2` quadratic form on `S¹` from trace and discriminant bounds. -/
theorem quad_form_s1_le {A B C lam u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1)
    (htr : A + C ≤ 2 * lam) (hdisc : (A - C) ^ 2 + 4 * B ^ 2 ≤ (2 * lam - (A + C)) ^ 2) :
    A * u ^ 2 + 2 * B * u * v + C * v ^ 2 ≤ lam := by
  have hdet : B ^ 2 ≤ (lam - A) * (lam - C) := by nlinarith
  have hsum : 0 ≤ (lam - A) + (lam - C) := by linarith
  have hA : 0 ≤ lam - A := by nlinarith [sq_nonneg B]
  have hC : 0 ≤ lam - C := by nlinarith [sq_nonneg B]
  by_cases hA0 : lam - A = 0
  · have hB0 : B = 0 := by nlinarith [sq_nonneg B]
    have hlam : lam = A := by linarith
    subst hB0 hlam
    have hid0 : lam * u ^ 2 + 2 * 0 * u * v + C * v ^ 2 = lam * (u ^ 2 + v ^ 2) - (lam - C) * v ^ 2 := by ring
    rw [hid0, huv, mul_one]
    linarith [mul_nonneg hC (sq_nonneg v)]
  · have hAp : 0 < lam - A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hsos : 0 ≤ (lam - A) * (lam * (u ^ 2 + v ^ 2) - (A * u ^ 2 + 2 * B * u * v + C * v ^ 2)) := by
      have hid : (lam - A) * (lam * (u ^ 2 + v ^ 2) - (A * u ^ 2 + 2 * B * u * v + C * v ^ 2)) =
          ((lam - A) * u - B * v) ^ 2 + ((lam - A) * (lam - C) - B ^ 2) * v ^ 2 := by ring
      rw [hid]; nlinarith [sq_nonneg ((lam - A) * u - B * v), sq_nonneg v]
    rw [huv, mul_one] at hsos
    nlinarith

/-- Sylvester criterion for `u₀² P₀₀ + 2 u₀ u₁ P₀₁ + u₁² P₁₁ ≤ rhs` on `u₀² + u₁² = 1`. -/
theorem sylv_s1_le {p00 p01 p11 rhs u0 u1 : ℝ} (hu : u0 ^ 2 + u1 ^ 2 = 1)
    (hA : 0 < rhs - p00) (hD : 0 < (rhs - p00) * (rhs - p11) - p01 ^ 2) :
    u0 ^ 2 * p00 + 2 * u0 * u1 * p01 + u1 ^ 2 * p11 ≤ rhs := by
  have hsos : 0 ≤ (rhs - p00) *
      (rhs * (u0 ^ 2 + u1 ^ 2) - (u0 ^ 2 * p00 + 2 * u0 * u1 * p01 + u1 ^ 2 * p11)) := by
    have hid : (rhs - p00) *
        (rhs * (u0 ^ 2 + u1 ^ 2) - (u0 ^ 2 * p00 + 2 * u0 * u1 * p01 + u1 ^ 2 * p11)) =
        ((rhs - p00) * u0 - p01 * u1) ^ 2 + ((rhs - p00) * (rhs - p11) - p01 ^ 2) * u1 ^ 2 := by
      ring
    rw [hid]; nlinarith [sq_nonneg ((rhs - p00) * u0 - p01 * u1), sq_nonneg u1]
  rw [hu, mul_one] at hsos
  nlinarith

/-- Degree-4 Bernstein positivity on `s ∈ [0, 1]`. -/
theorem bern4_pos_of_coeffs {a0 a1 a2 a3 a4 s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb0 : 0 < 12 * a0)
    (hb1 : 0 < 12 * a0 + 3 * a1)
    (hb2 : 0 < 12 * a0 + 6 * a1 + 2 * a2)
    (hb3 : 0 < 12 * a0 + 9 * a1 + 6 * a2 + 3 * a3)
    (hb4 : 0 < 12 * (a0 + a1 + a2 + a3 + a4)) :
    0 < a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4 := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hid : 12 * (a0 + a1 * s + a2 * s ^ 2 + a3 * s ^ 3 + a4 * s ^ 4) =
      (12 * a0) * (1 - s) ^ 4 +
      4 * (12 * a0 + 3 * a1) * s * (1 - s) ^ 3 +
      6 * (12 * a0 + 6 * a1 + 2 * a2) * s ^ 2 * (1 - s) ^ 2 +
      4 * (12 * a0 + 9 * a1 + 6 * a2 + 3 * a3) * s ^ 3 * (1 - s) +
      (12 * (a0 + a1 + a2 + a3 + a4)) * s ^ 4 := by ring
  have hpart : (1 - s) ^ 4 + 4 * s * (1 - s) ^ 3 + 6 * s ^ 2 * (1 - s) ^ 2 +
      4 * s ^ 3 * (1 - s) + s ^ 4 = 1 := by
    calc _ = ((1 - s) + s) ^ 4 := by ring
      _ = 1 := by norm_num
  by_cases hs_zero : s = 0
  · subst hs_zero; linarith
  · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    have ht0 : 0 ≤ (12 * a0) * (1 - s) ^ 4 := by positivity
    have ht1 : 0 ≤ 4 * (12 * a0 + 3 * a1) * s * (1 - s) ^ 3 := by positivity
    have ht2 : 0 ≤ 6 * (12 * a0 + 6 * a1 + 2 * a2) * s ^ 2 * (1 - s) ^ 2 := by positivity
    have ht3 : 0 ≤ 4 * (12 * a0 + 9 * a1 + 6 * a2 + 3 * a3) * s ^ 3 * (1 - s) := by positivity
    have ht4 : 0 < (12 * (a0 + a1 + a2 + a3 + a4)) * s ^ 4 := mul_pos hb4 (pow_pos hsp 4)
    linarith

/-- Degree-8 Bernstein positivity on `s ∈ [0, 1]`. -/
theorem bern8_pos_of_coeffs {d0 d1 d2 d3 d4 d5 d6 d7 d8 s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hb0 : 0 < 280 * d0)
    (hb1 : 0 < 280 * d0 + 35 * d1)
    (hb2 : 0 < 280 * d0 + 70 * d1 + 10 * d2)
    (hb3 : 0 < 280 * d0 + 105 * d1 + 30 * d2 + 5 * d3)
    (hb4 : 0 < 280 * d0 + 140 * d1 + 60 * d2 + 20 * d3 + 4 * d4)
    (hb5 : 0 < 280 * d0 + 175 * d1 + 100 * d2 + 50 * d3 + 20 * d4 + 5 * d5)
    (hb6 : 0 < 280 * d0 + 210 * d1 + 150 * d2 + 100 * d3 + 60 * d4 + 30 * d5 + 10 * d6)
    (hb7 : 0 < 280 * d0 + 245 * d1 + 210 * d2 + 175 * d3 + 140 * d4 + 105 * d5 + 70 * d6 + 35 * d7)
    (hb8 : 0 < 280 * (d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8)) :
    0 < d0 + d1 * s + d2 * s ^ 2 + d3 * s ^ 3 + d4 * s ^ 4 +
        d5 * s ^ 5 + d6 * s ^ 6 + d7 * s ^ 7 + d8 * s ^ 8 := by
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs1
  have hid : 280 * (d0 + d1 * s + d2 * s ^ 2 + d3 * s ^ 3 + d4 * s ^ 4 +
      d5 * s ^ 5 + d6 * s ^ 6 + d7 * s ^ 7 + d8 * s ^ 8) =
      (280 * d0) * (1 - s) ^ 8 +
      8 * (280 * d0 + 35 * d1) * s * (1 - s) ^ 7 +
      28 * (280 * d0 + 70 * d1 + 10 * d2) * s ^ 2 * (1 - s) ^ 6 +
      56 * (280 * d0 + 105 * d1 + 30 * d2 + 5 * d3) * s ^ 3 * (1 - s) ^ 5 +
      70 * (280 * d0 + 140 * d1 + 60 * d2 + 20 * d3 + 4 * d4) * s ^ 4 * (1 - s) ^ 4 +
      56 * (280 * d0 + 175 * d1 + 100 * d2 + 50 * d3 + 20 * d4 + 5 * d5) * s ^ 5 * (1 - s) ^ 3 +
      28 * (280 * d0 + 210 * d1 + 150 * d2 + 100 * d3 + 60 * d4 + 30 * d5 + 10 * d6) * s ^ 6 * (1 - s) ^ 2 +
      8 * (280 * d0 + 245 * d1 + 210 * d2 + 175 * d3 + 140 * d4 + 105 * d5 + 70 * d6 + 35 * d7) * s ^ 7 * (1 - s) +
      (280 * (d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8)) * s ^ 8 := by ring
  by_cases hs_zero : s = 0
  · subst hs_zero; linarith
  · have hsp : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    have ht0 : 0 ≤ (280 * d0) * (1 - s) ^ 8 := by positivity
    have ht1 : 0 ≤ 8 * (280 * d0 + 35 * d1) * s * (1 - s) ^ 7 := by positivity
    have ht2 : 0 ≤ 28 * (280 * d0 + 70 * d1 + 10 * d2) * s ^ 2 * (1 - s) ^ 6 := by positivity
    have ht3 : 0 ≤ 56 * (280 * d0 + 105 * d1 + 30 * d2 + 5 * d3) * s ^ 3 * (1 - s) ^ 5 := by positivity
    have ht4 : 0 ≤ 70 * (280 * d0 + 140 * d1 + 60 * d2 + 20 * d3 + 4 * d4) * s ^ 4 * (1 - s) ^ 4 := by positivity
    have ht5 : 0 ≤ 56 * (280 * d0 + 175 * d1 + 100 * d2 + 50 * d3 + 20 * d4 + 5 * d5) * s ^ 5 * (1 - s) ^ 3 := by positivity
    have ht6 : 0 ≤ 28 * (280 * d0 + 210 * d1 + 150 * d2 + 100 * d3 + 60 * d4 + 30 * d5 + 10 * d6) * s ^ 6 * (1 - s) ^ 2 := by positivity
    have ht7 : 0 ≤ 8 * (280 * d0 + 245 * d1 + 210 * d2 + 175 * d3 + 140 * d4 + 105 * d5 + 70 * d6 + 35 * d7) * s ^ 7 * (1 - s) := by positivity
    have ht8 : 0 < (280 * (d0 + d1 + d2 + d3 + d4 + d5 + d6 + d7 + d8)) * s ^ 8 := mul_pos hb8 (pow_pos hsp 8)
    linarith

/-- Secant-tangent quadratic majorant for `x ↦ (α + β x)^p` when `p ≥ 3`, `β ≥ 0`, `x₀ < x₁`. -/
theorem secant_tangent_rpow_affine {p α β x0 x1 x : ℝ} (hp : 3 ≤ p) (hβ : 0 ≤ β)
    (hx01 : x0 < x1) (hu0_pos : 0 < α + β * x0) (hu_pos : 0 < α + β * x) (hxx1 : x ≤ x1) :
    let phi0 := (α + β * x0) ^ p
    let phi1 := (α + β * x1) ^ p
    let dphi0 := p * β * (α + β * x0) ^ (p - 1)
    let C2 := (phi1 - phi0 - dphi0 * (x1 - x0)) / (x1 - x0) ^ 2
    0 ≤ C2 ∧ (α + β * x) ^ p ≤ phi0 + dphi0 * (x - x0) + C2 * (x - x0) ^ 2 := by
  intro phi0 phi1 dphi0 C2
  have hL : 0 < x1 - x0 := sub_pos.mpr hx01
  by_cases hβ0 : β = 0
  · subst hβ0
    have hp0 : phi0 = α ^ p := by simp [phi0]
    have hp1 : phi1 = α ^ p := by simp [phi1]
    have hdp0 : dphi0 = 0 := by simp [dphi0]
    have hC2 : C2 = 0 := by simp [C2, hp0, hp1, hdp0]
    simp [hC2, hp0, hdp0]
  · have hβp : 0 < β := lt_of_le_of_ne hβ (Ne.symm hβ0)
    set u0 := α + β * x0
    set u1 := α + β * x1
    set u := α + β * x
    have hu01 : u0 < u1 := by simp only [u0, u1]; nlinarith
    have huu1 : u ≤ u1 := by simp only [u, u1]; nlinarith
    have hu1_pos : 0 < u1 := lt_trans hu0_pos hu01
    set M0 : ℝ := p * (p - 1) / 2 * u0 ^ (p - 2)
    set Cu : ℝ := (u1 ^ p - u0 ^ p - p * u0 ^ (p - 1) * (u1 - u0)) / (u1 - u0) ^ 2
    have hC2_eq : C2 = β ^ 2 * Cu := by
      simp only [C2, Cu, phi0, phi1, dphi0, u0, u1]
      have h1 : α + β * x1 - (α + β * x0) = β * (x1 - x0) := by ring
      rw [h1]; field_simp [hL.ne', hβp.ne']
    have hQ_eq : phi0 + dphi0 * (x - x0) + C2 * (x - x0) ^ 2 =
        u0 ^ p + p * u0 ^ (p - 1) * (u - u0) + Cu * (u - u0) ^ 2 := by
      rw [hC2_eq]; simp only [phi0, dphi0, u0, u]; ring
    let psi (z : ℝ) : ℝ := z ^ p - u0 ^ p - p * u0 ^ (p - 1) * (z - u0) - M0 * (z - u0) ^ 2
    let psi' (z : ℝ) : ℝ := p * z ^ (p - 1) - p * u0 ^ (p - 1) - 2 * M0 * (z - u0)
    let psi'' (z : ℝ) : ℝ := p * (p - 1) * (z ^ (p - 2) - u0 ^ (p - 2))
    have hd_psi : ∀ z > 0, HasDerivAt psi (psi' z) z := by
      intro z hz
      have h1 : HasDerivAt (fun r : ℝ ↦ r ^ p) (p * z ^ (p - 1)) z :=
        Real.hasDerivAt_rpow_const (.inl hz.ne')
      have h2 : HasDerivAt (fun r : ℝ ↦ p * u0 ^ (p - 1) * (r - u0)) (p * u0 ^ (p - 1)) z := by
        simpa using ((hasDerivAt_id' z).sub_const u0).const_mul (p * u0 ^ (p - 1))
      have h3 : HasDerivAt (fun r : ℝ ↦ M0 * (r - u0) ^ 2) (2 * M0 * (z - u0)) z := by
        have hsub : HasDerivAt (fun r : ℝ ↦ r - u0) 1 z := by simpa using (hasDerivAt_id' z).sub_const u0
        convert ((hasDerivAt_pow 2 (z - u0)).comp z hsub).const_mul M0 using 1
        · ext r; dsimp
        · push_cast; ring
      convert ((h1.sub_const (u0 ^ p)).sub h2).sub h3 using 1
    have hd_psi' : ∀ z > 0, HasDerivAt psi' (psi'' z) z := by
      intro z hz
      have h1 : HasDerivAt (fun r : ℝ ↦ p * r ^ (p - 1)) (p * ((p - 1) * z ^ (p - 1 - 1))) z :=
        (Real.hasDerivAt_rpow_const (.inl hz.ne')).const_mul p
      have h2 : HasDerivAt (fun r : ℝ ↦ 2 * M0 * (r - u0)) (2 * M0) z := by
        simpa using ((hasDerivAt_id' z).sub_const u0).const_mul (2 * M0)
      convert (h1.sub_const (p * u0 ^ (p - 1))).sub h2 using 1
      simp only [psi'', M0, show p - 1 - 1 = p - 2 by ring]
      ring
    have hpsi0 : psi u0 = 0 := by simp [psi]
    have hpsi'0 : psi' u0 = 0 := by simp [psi']
    have hM0_le_Cu : M0 ≤ Cu := by
      have hm_psi' : MonotoneOn psi' (Set.Icc u0 u1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u0 u1)
          (fun z hz ↦ (hd_psi' z (lt_of_lt_of_le hu0_pos hz.1)).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hd_psi' z (lt_of_lt_of_le hu0_pos (interior_subset hz).1)).hasDerivWithinAt)
          (fun z hz ↦ by
            have hzin := interior_subset hz
            simp only [psi'']
            exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (sub_nonneg.mpr (rpow_le_rpow hu0_pos.le hzin.1 (by linarith))))
      have hm_psi : MonotoneOn psi (Set.Icc u0 u1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u0 u1)
          (fun z hz ↦ (hd_psi z (lt_of_lt_of_le hu0_pos hz.1)).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hd_psi z (lt_of_lt_of_le hu0_pos (interior_subset hz).1)).hasDerivWithinAt)
          (fun z hz ↦ by
            have hzin := interior_subset hz
            rw [← hpsi'0]
            exact hm_psi' ⟨le_rfl, hu01.le⟩ hzin hzin.1)
      have hle := hm_psi ⟨le_rfl, hu01.le⟩ ⟨hu01.le, le_rfl⟩ hu01.le
      rw [hpsi0] at hle
      simp only [psi] at hle
      have hdu1 : 0 < (u1 - u0) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu01)
      rw [le_div_iff₀ hdu1]; linarith
    have hM0_nn : 0 ≤ M0 := mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)) (rpow_nonneg hu0_pos.le _)
    have hCu_nn : 0 ≤ Cu := hM0_nn.trans hM0_le_Cu
    refine ⟨by rw [hC2_eq]; positivity, ?_⟩
    rw [hQ_eq]
    rcases le_or_gt u u0 with hu_le | hu_gt
    · have ha_psi' : AntitoneOn psi' (Set.Icc u u0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc u u0)
          (fun z hz ↦ (hd_psi' z (lt_of_lt_of_le hu_pos hz.1)).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hd_psi' z (lt_of_lt_of_le hu_pos (interior_subset hz).1)).hasDerivWithinAt)
          (fun z hz ↦ by
            have hzin := interior_subset hz
            simp only [psi'']
            exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) (by linarith))
              (sub_nonpos.mpr (rpow_le_rpow (lt_of_lt_of_le hu_pos hzin.1).le hzin.2 (by linarith))))
      have hm_psi : MonotoneOn psi (Set.Icc u u0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u u0)
          (fun z hz ↦ (hd_psi z (lt_of_lt_of_le hu_pos hz.1)).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hd_psi z (lt_of_lt_of_le hu_pos (interior_subset hz).1)).hasDerivWithinAt)
          (fun z hz ↦ by
            have hzin := interior_subset hz
            rw [← hpsi'0]
            exact ha_psi' hzin ⟨hu_le, le_rfl⟩ hzin.2)
      have hle := hm_psi ⟨le_rfl, hu_le⟩ ⟨hu_le, le_rfl⟩ hu_le
      rw [hpsi0] at hle; simp only [psi] at hle
      nlinarith [sq_nonneg (u - u0), hM0_le_Cu]
    · let N (z : ℝ) : ℝ := (p - 2) * z ^ p - p * u0 * z ^ (p - 1) + p * u0 ^ (p - 1) * z - (p - 2) * u0 ^ p
      let N' (z : ℝ) : ℝ := p * (p - 2) * z ^ (p - 1) - p * (p - 1) * u0 * z ^ (p - 2) + p * u0 ^ (p - 1)
      let N'' (z : ℝ) : ℝ := p * (p - 1) * (p - 2) * z ^ (p - 3) * (z - u0)
      have hd_N : ∀ z > 0, HasDerivAt N (N' z) z := by
        intro z hz
        have h1 := (Real.hasDerivAt_rpow_const (p := p) (.inl hz.ne')).const_mul (p - 2)
        have h2 := (Real.hasDerivAt_rpow_const (p := p - 1) (.inl hz.ne')).const_mul (p * u0)
        have h3 := (hasDerivAt_id' z).const_mul (p * u0 ^ (p - 1))
        convert ((h1.sub h2).add h3).sub_const ((p - 2) * u0 ^ p) using 1
        simp only [N', show p - 1 - 1 = p - 2 by ring]; ring
      have hd_N' : ∀ z > 0, HasDerivAt N' (N'' z) z := by
        intro z hz
        have h1 := (Real.hasDerivAt_rpow_const (p := p - 1) (.inl hz.ne')).const_mul (p * (p - 2))
        have h2 := (Real.hasDerivAt_rpow_const (p := p - 2) (.inl hz.ne')).const_mul (p * (p - 1) * u0)
        convert (h1.sub h2).add_const (p * u0 ^ (p - 1)) using 1
        simp only [N'', show p - 1 - 1 = p - 2 by ring, show p - 2 - 1 = p - 3 by ring]
        have hz_split : z ^ (p - 2) = z ^ (p - 3) * z := by
          rw [← rpow_add_one hz.ne']; congr 1; ring
        rw [hz_split]; ring
      have hN'0 : N' u0 = 0 := by
        simp only [N']
        have hs1 : u0 * u0 ^ (p - 2) = u0 ^ (p - 1) := by
          rw [mul_comm, ← rpow_add_one hu0_pos.ne']; congr 1; ring
        linear_combination -p * (p - 1) * hs1
      have hN0 : N u0 = 0 := by
        simp only [N]
        have hs1 : u0 * u0 ^ (p - 1) = u0 ^ p := by
          rw [mul_comm, ← rpow_add_one hu0_pos.ne']; congr 1; ring
        have hs2 : u0 ^ (p - 1) * u0 = u0 ^ p := by
          rw [← rpow_add_one hu0_pos.ne']; congr 1; ring
        linear_combination -p * hs1 + p * hs2
      have hm_N' : MonotoneOn N' (Set.Icc u0 u1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u0 u1)
          (fun z hz ↦ (hd_N' z (lt_of_lt_of_le hu0_pos hz.1)).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hd_N' z (lt_of_lt_of_le hu0_pos (interior_subset hz).1)).hasDerivWithinAt)
          (fun z hz ↦ by
            have hzin := interior_subset hz
            simp only [N'']
            exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith))
              (rpow_nonneg (lt_of_lt_of_le hu0_pos hzin.1).le _)) (sub_nonneg.mpr hzin.1))
      have hm_N : MonotoneOn N (Set.Icc u0 u1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u0 u1)
          (fun z hz ↦ (hd_N z (lt_of_lt_of_le hu0_pos hz.1)).continuousAt.continuousWithinAt)
          (fun z hz ↦ (hd_N z (lt_of_lt_of_le hu0_pos (interior_subset hz).1)).hasDerivWithinAt)
          (fun z hz ↦ by
            have hzin := interior_subset hz
            rw [← hN'0]; exact hm_N' ⟨le_rfl, hu01.le⟩ hzin hzin.1)
      let Phi (z : ℝ) : ℝ := (z ^ p - u0 ^ p - p * u0 ^ (p - 1) * (z - u0)) / (z - u0) ^ 2
      have hm_Phi : MonotoneOn Phi (Set.Icc u u1) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u u1)
          (fun z hz ↦ by
            have hzp : 0 < z := lt_of_lt_of_le hu_pos hz.1
            have hzne : (z - u0) ^ 2 ≠ 0 := pow_ne_zero 2 (by linarith [hu_gt, hz.1])
            refine ContinuousAt.continuousWithinAt ?_
            exact (((Real.continuousAt_rpow_const z p (.inl hzp.ne')).sub continuousAt_const).sub
              (continuousAt_const.mul (continuousAt_id.sub continuousAt_const))).div
              ((continuousAt_id.sub continuousAt_const).pow 2) hzne)
          (fun z hz ↦ by
            have hzin := interior_subset hz
            have hzp : 0 < z := lt_of_lt_of_le hu_pos hzin.1
            have hzd : z - u0 ≠ 0 := by linarith [hu_gt, hzin.1]
            have hnum : HasDerivAt (fun r : ℝ ↦ r ^ p - u0 ^ p - p * u0 ^ (p - 1) * (r - u0))
                (p * z ^ (p - 1) - p * u0 ^ (p - 1)) z := by
              have h1 : HasDerivAt (fun r : ℝ ↦ r ^ p) (p * z ^ (p - 1)) z :=
                Real.hasDerivAt_rpow_const (.inl hzp.ne')
              have h2 : HasDerivAt (fun r : ℝ ↦ p * u0 ^ (p - 1) * (r - u0)) (p * u0 ^ (p - 1)) z := by
                simpa using ((hasDerivAt_id' z).sub_const u0).const_mul (p * u0 ^ (p - 1))
              convert (h1.sub_const (u0 ^ p)).sub h2 using 1
            have hden : HasDerivAt (fun r : ℝ ↦ (r - u0) ^ 2) (2 * (z - u0)) z := by
              have hsub : HasDerivAt (fun r : ℝ ↦ r - u0) 1 z := by simpa using (hasDerivAt_id' z).sub_const u0
              convert (hasDerivAt_pow 2 (z - u0)).comp z hsub using 1
              · ext r; dsimp
              · push_cast; ring
            have hq := (hnum.div hden (pow_ne_zero 2 hzd)).hasDerivWithinAt (s := interior (Set.Icc u u1))
            refine hq.congr_deriv ?_
            show _ = N z / (z - u0) ^ 3
            have hzz : z ^ (p - 1) * z = z ^ p := by rw [← rpow_add_one hzp.ne']; congr 1; ring
            have huu : u0 ^ (p - 1) * u0 = u0 ^ p := by rw [← rpow_add_one hu0_pos.ne']; congr 1; ring
            simp only [N]; field_simp [hzd]
            linear_combination p * hzz - p * huu)
          (fun z hz ↦ by
            have hzin := interior_subset hz
            have hN_nn : 0 ≤ N z := by
              rw [← hN0]; exact hm_N ⟨le_rfl, hu01.le⟩ ⟨(hu_gt.le.trans hzin.1), hzin.2⟩ (hu_gt.le.trans hzin.1)
            exact div_nonneg hN_nn (pow_nonneg (by linarith [hu_gt, hzin.1]) 3))
      have hPhi_le : Phi u ≤ Phi u1 := hm_Phi ⟨le_rfl, huu1⟩ ⟨huu1, le_rfl⟩ huu1
      have hPhi_u1 : Phi u1 = Cu := rfl
      rw [hPhi_u1] at hPhi_le
      have hdu : 0 < (u - u0) ^ 2 := sq_pos_of_pos (sub_pos.mpr hu_gt)
      have := (div_le_iff₀ hdu).mp hPhi_le
      linarith

/-- Degree-5 Taylor approximation to `Real.log (1 + u)` on `|u| ≤ 3/4`. -/
theorem log1p_taylor5_bound {u : ℝ} (hu : |u| ≤ 3 / 4) :
    |Real.log (1 + u) - (u - u ^ 2 / 2 + u ^ 3 / 3 - u ^ 4 / 4 + u ^ 5 / 5)| ≤ u ^ 6 := by
  have huL : -3 / 4 ≤ u := by linarith [(abs_le.mp hu).1]
  have huR : u ≤ 3 / 4 := (abs_le.mp hu).2
  let P (x : ℝ) : ℝ := x - x ^ 2 / 2 + x ^ 3 / 3 - x ^ 4 / 4 + x ^ 5 / 5
  let Fp (x : ℝ) : ℝ := x ^ 6 - (Real.log (1 + x) - P x)
  let Fm (x : ℝ) : ℝ := x ^ 6 + (Real.log (1 + x) - P x)
  have hdP : ∀ x, HasDerivAt P (1 - x + x ^ 2 - x ^ 3 + x ^ 4) x := by
    intro x
    convert (((((hasDerivAt_id' x).sub ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 3 x).div_const 3)).sub ((hasDerivAt_pow 4 x).div_const 4)).add
      ((hasDerivAt_pow 5 x).div_const 5)) using 1
    push_cast; ring
  have hdFp : ∀ x ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4), HasDerivAt Fp (x ^ 5 * (7 + 6 * x) / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hl : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 + x)⁻¹ x := by
      convert ((hasDerivAt_id' x).const_add 1).log h1x.ne' using 1; ring
    convert ((hasDerivAt_pow 6 x).sub (hl.sub (hdP x))) using 1
    push_cast
    field_simp [h1x.ne']; ring
  have hdFm : ∀ x ∈ Set.Icc (-3 / 4 : ℝ) (3 / 4), HasDerivAt Fm (x ^ 5 * (5 + 6 * x) / (1 + x)) x := by
    intro x hx
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hl : HasDerivAt (fun z : ℝ ↦ Real.log (1 + z)) (1 + x)⁻¹ x := by
      convert ((hasDerivAt_id' x).const_add 1).log h1x.ne' using 1; ring
    convert ((hasDerivAt_pow 6 x).add (hl.sub (hdP x))) using 1
    push_cast
    field_simp [h1x.ne']; ring
  have hFp0 : Fp 0 = 0 := by simp [Fp, P]
  have hFm0 : Fm 0 = 0 := by simp [Fm, P]
  have hFp_nn : 0 ≤ Fp u := by
    rcases le_or_gt 0 u with hu0 | hu0
    · have hm : MonotoneOn Fp (Set.Icc 0 (3 / 4)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (3 / 4))
          (fun x hx ↦ (hdFp x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hdFp x ⟨by linarith [(interior_subset hx).1], (interior_subset hx).2⟩).hasDerivWithinAt)
          (fun x hx ↦ by
            have hxin := interior_subset hx
            exact div_nonneg (mul_nonneg (pow_nonneg hxin.1 5) (by linarith [hxin.1])) (by linarith [hxin.1]))
      rw [← hFp0]; exact hm ⟨le_rfl, by norm_num⟩ ⟨hu0, huR⟩ hu0
    · have ha : AntitoneOn Fp (Set.Icc (-3 / 4) 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-3 / 4) 0)
          (fun x hx ↦ (hdFp x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hdFp x ⟨(interior_subset hx).1, by linarith [(interior_subset hx).2]⟩).hasDerivWithinAt)
          (fun x hx ↦ by
            have hxin := interior_subset hx
            have hx5 : x ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hxin.2
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx5 (by linarith [hxin.1]))
              (by linarith [hxin.1]))
      rw [← hFp0]; exact ha ⟨huL, hu0.le⟩ ⟨by norm_num, le_rfl⟩ hu0.le
  have hFm_nn : 0 ≤ Fm u := by
    rcases le_or_gt 0 u with hu0 | hu0
    · have hm : MonotoneOn Fm (Set.Icc 0 (3 / 4)) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 (3 / 4))
          (fun x hx ↦ (hdFm x ⟨by linarith [hx.1], hx.2⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hdFm x ⟨by linarith [(interior_subset hx).1], (interior_subset hx).2⟩).hasDerivWithinAt)
          (fun x hx ↦ by
            have hxin := interior_subset hx
            exact div_nonneg (mul_nonneg (pow_nonneg hxin.1 5) (by linarith [hxin.1])) (by linarith [hxin.1]))
      rw [← hFm0]; exact hm ⟨le_rfl, by norm_num⟩ ⟨hu0, huR⟩ hu0
    · have ha : AntitoneOn Fm (Set.Icc (-3 / 4) 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (-3 / 4) 0)
          (fun x hx ↦ (hdFm x ⟨hx.1, by linarith [hx.2]⟩).continuousAt.continuousWithinAt)
          (fun x hx ↦ (hdFm x ⟨(interior_subset hx).1, by linarith [(interior_subset hx).2]⟩).hasDerivWithinAt)
          (fun x hx ↦ by
            have hxin := interior_subset hx
            have hx5 : x ^ 5 ≤ 0 := Odd.pow_nonpos (by decide) hxin.2
            exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hx5 (by linarith [hxin.1]))
              (by linarith [hxin.1]))
      rw [← hFm0]; exact ha ⟨huL, hu0.le⟩ ⟨by norm_num, le_rfl⟩ hu0.le
  rw [abs_le]
  simp only [Fp, Fm, P] at hFp_nn hFm_nn
  constructor <;> linarith

/-- Quadratic remainder bound `|exp dx - (1 + dx)| ≤ (1/2) M² exp M` for `|dx| ≤ M`. -/
theorem exp_dx_bound {dx M : ℝ} (hdx : |dx| ≤ M) :
    |Real.exp dx - (1 + dx)| ≤ (1 / 2 : ℝ) * M ^ 2 * Real.exp M := by
  have hM0 : 0 ≤ M := (abs_nonneg dx).trans hdx
  have hlo : 0 ≤ Real.exp dx - (1 + dx) := by linarith [Real.add_one_le_exp dx]
  rw [abs_of_nonneg hlo]
  rcases le_or_gt 0 dx with h0 | h0
  · let F (z : ℝ) : ℝ := 1 + z + (1 / 2 : ℝ) * Real.exp M * z ^ 2 - Real.exp z
    let F' (z : ℝ) : ℝ := 1 + Real.exp M * z - Real.exp z
    have hdF : ∀ z, HasDerivAt F (F' z) z := by
      intro z
      have h2 := (hasDerivAt_pow 2 z).const_mul ((1 / 2 : ℝ) * Real.exp M)
      convert (((hasDerivAt_id' z).const_add 1).add h2).sub (Real.hasDerivAt_exp z) using 1
      simp only [F']; push_cast; ring
    have hdF' : ∀ z, HasDerivAt F' (Real.exp M - Real.exp z) z := by
      intro z
      convert (((hasDerivAt_id' z).const_mul (Real.exp M)).const_add 1).sub (Real.hasDerivAt_exp z) using 1
      ring
    have hm' : MonotoneOn F' (Set.Icc 0 M) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 M)
        (fun z _ ↦ (hdF' z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hdF' z).hasDerivWithinAt)
        (fun z hz ↦ sub_nonneg.mpr (Real.exp_le_exp.mpr (interior_subset hz).2))
    have hF'0 : F' 0 = 0 := by simp [F']
    have hm : MonotoneOn F (Set.Icc 0 M) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 M)
        (fun z _ ↦ (hdF z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hdF z).hasDerivWithinAt)
        (fun z hz ↦ by rw [← hF'0]; exact hm' ⟨le_rfl, hM0⟩ (interior_subset hz) (interior_subset hz).1)
    have hF0 : F 0 = 0 := by simp [F]
    have hdxM : dx ≤ M := (abs_le.mp hdx).2
    have hle := hm ⟨le_rfl, hM0⟩ ⟨h0, hdxM⟩ h0
    rw [hF0] at hle; simp only [F] at hle
    have h1 : dx ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ h0 hdxM 2
    have h3 : Real.exp M * dx ^ 2 ≤ Real.exp M * M ^ 2 :=
      mul_le_mul_of_nonneg_left h1 (Real.exp_pos M).le
    linarith
  · set y := -dx
    have hy0 : 0 ≤ y := by linarith
    have hyM : y ≤ M := by linarith [(abs_le.mp hdx).1]
    let G (z : ℝ) : ℝ := 1 - z + (1 / 2 : ℝ) * z ^ 2 - Real.exp (-z)
    have hdG : ∀ z, HasDerivAt G (Real.exp (-z) - (1 - z)) z := by
      intro z
      have he : HasDerivAt (fun r : ℝ ↦ Real.exp (-r)) (-Real.exp (-z)) z := by
        convert (Real.hasDerivAt_exp (-z)).comp z (hasDerivAt_neg z) using 1
        · ext r; rfl
        · ring
      convert (((hasDerivAt_const z (1 : ℝ)).sub (hasDerivAt_id' z)).add
        ((hasDerivAt_pow 2 z).const_mul (1 / 2 : ℝ))).sub he using 1
      push_cast; ring
    have hm : MonotoneOn G (Set.Icc 0 M) :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 M)
        (fun z _ ↦ (hdG z).continuousAt.continuousWithinAt)
        (fun z _ ↦ (hdG z).hasDerivWithinAt)
        (fun z _ ↦ by linarith [Real.add_one_le_exp (-z)])
    have hG0 : G 0 = 0 := by simp [G]
    have hle := hm ⟨le_rfl, hM0⟩ ⟨hy0, hyM⟩ hy0
    rw [hG0] at hle; simp only [G, y, neg_neg] at hle
    have h1 : (-dx) ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hy0 hyM 2
    have h2 : (1 : ℝ) ≤ Real.exp M := Real.one_le_exp hM0
    nlinarith [sq_nonneg M]

/-- Monotonicity of `(c - X)² / (1 + b c²)` for `c ≥ cL ≥ X ≥ 0` and `b > 0`. -/
theorem ratio_sq_sub_one_div_b_le {b c cL X : ℝ} (hb : 0 < b) (hX : 0 ≤ X)
    (hcL : X ≤ cL) (hc : cL ≤ c) {x : ℝ} (hx : |x| ≤ X) :
    (((1 + b * c * x) ^ 2 / (1 + b * c ^ 2)) - 1) / b ≤
      X ^ 2 - (cL - X) ^ 2 / (1 + b * cL ^ 2) := by
  have hc0 : 0 ≤ c := (hX.trans hcL).trans hc
  have hbc : 0 ≤ b * c := mul_nonneg hb.le hc0
  have habs_le : (1 + b * c * x) ^ 2 ≤ (1 + b * c * X) ^ 2 := by
    have h1 : |1 + b * c * x| ≤ 1 + b * c * X := by
      refine (abs_add_le 1 (b * c * x)).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg hbc]
      linarith [mul_le_mul_of_nonneg_left hx hbc]
    rw [← sq_abs (1 + b * c * x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hden_c : 0 < 1 + b * c ^ 2 := by positivity
  have hden_cL : 0 < 1 + b * cL ^ 2 := by positivity
  have hid : (((1 + b * c * X) ^ 2 / (1 + b * c ^ 2)) - 1) / b =
      X ^ 2 - (c - X) ^ 2 / (1 + b * c ^ 2) := by
    field_simp [hb.ne', hden_c.ne']; ring
  have hstep1 : (((1 + b * c * x) ^ 2 / (1 + b * c ^ 2)) - 1) / b ≤
      (((1 + b * c * X) ^ 2 / (1 + b * c ^ 2)) - 1) / b := by
    exact div_le_div_of_nonneg_right (sub_le_sub_right (div_le_div_of_nonneg_right habs_le hden_c.le) 1) hb.le
  rw [hid] at hstep1
  suffices hsub : (cL - X) ^ 2 / (1 + b * cL ^ 2) ≤ (c - X) ^ 2 / (1 + b * c ^ 2) by linarith
  rw [div_le_div_iff₀ hden_cL hden_c]
  suffices hnn : 0 ≤ (c - X) ^ 2 * (1 + b * cL ^ 2) - (cL - X) ^ 2 * (1 + b * c ^ 2) by linarith
  have hexact : (c - X) ^ 2 * (1 + b * cL ^ 2) - (cL - X) ^ 2 * (1 + b * c ^ 2) =
      (c - cL) * ((c - X) + (cL - X) + b * X * (c * (cL - X) + (c - X) * cL)) := by ring
  rw [hexact]
  have : 0 ≤ c - cL := sub_nonneg.mpr hc
  have : 0 ≤ cL - X := sub_nonneg.mpr hcL
  have : 0 ≤ c - X := by linarith
  have : 0 ≤ cL := hX.trans hcL
  positivity

/-- Global Cauchy–Schwarz bound `(((1 + b c x)² / (1 + b c²)) - 1) / b ≤ X²` for `|x| ≤ X`. -/
theorem ratio_sq_sub_one_div_b_le_sq {b c X x : ℝ} (hb : 0 < b) (hc : 0 ≤ c) (hx : |x| ≤ X) :
    (((1 + b * c * x) ^ 2 / (1 + b * c ^ 2)) - 1) / b ≤ X ^ 2 := by
  have hbc : 0 ≤ b * c := mul_nonneg hb.le hc
  have habs_le : (1 + b * c * x) ^ 2 ≤ (1 + b * c * X) ^ 2 := by
    have h1 : |1 + b * c * x| ≤ 1 + b * c * X := by
      refine (abs_add_le 1 (b * c * x)).trans ?_
      rw [abs_one, abs_mul, abs_of_nonneg hbc]
      linarith [mul_le_mul_of_nonneg_left hx hbc]
    rw [← sq_abs (1 + b * c * x)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hden : 0 < 1 + b * c ^ 2 := by positivity
  have hid : (((1 + b * c * X) ^ 2 / (1 + b * c ^ 2)) - 1) / b =
      X ^ 2 - (c - X) ^ 2 / (1 + b * c ^ 2) := by
    field_simp [hb.ne', hden.ne']; ring
  have hstep := div_le_div_of_nonneg_right
    (sub_le_sub_right (div_le_div_of_nonneg_right habs_le hden.le) 1) hb.le
  rw [hid] at hstep
  have hnn : 0 ≤ (c - X) ^ 2 / (1 + b * c ^ 2) := by positivity
  linarith

/-- Constructive/destructive pair bound for `(e + o)² φ₊ + (e - o)² φ₋`. -/
theorem pair_tail_bound {e o phip phim fc fn fde : ℝ}
    (hfc_p : phip ≤ fc) (hfc_m : phim ≤ fc) (hfn_le : fn ≤ fc)
    (hneg_p : e + o ≤ 0 → phip ≤ fn) (hneg_m : e - o ≤ 0 → phim ≤ fn)
    (hpos_p : 0 < e + o → e + o ≤ |e| → phip ≤ fde)
    (hpos_m : 0 < e - o → e - o ≤ |e| → phim ≤ fde) :
    (e + o) ^ 2 * phip + (e - o) ^ 2 * phim ≤
      (fc + fn + max 0 (fde - fn)) * e ^ 2 + 2 * (fc - fn) * (|e| * |o|) + (fc + fn) * o ^ 2 := by
  set ex := max 0 (fde - fn)
  have hex0 : 0 ≤ ex := le_max_left 0 _
  have hex1 : fde - fn ≤ ex := le_max_right 0 _
  have hex_e2 : 0 ≤ ex * e ^ 2 := mul_nonneg hex0 (sq_nonneg e)
  by_cases heo : |e| ≤ |o|
  · rcases le_or_gt 0 o with ho0 | ho0
    · rw [abs_of_nonneg ho0] at heo ⊢
      rcases le_or_gt 0 e with he0 | he0
      · rw [abs_of_nonneg he0] at heo ⊢
        have hm : phim ≤ fn := hneg_m (by linarith)
        have hp1 : (e + o) ^ 2 * phip ≤ (e + o) ^ 2 * fc := mul_le_mul_of_nonneg_left hfc_p (sq_nonneg _)
        have hm1 : (e - o) ^ 2 * phim ≤ (e - o) ^ 2 * fn := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
        nlinarith
      · rw [abs_of_neg he0] at heo ⊢
        have hm : phim ≤ fn := hneg_m (by linarith)
        have hp1 : (e + o) ^ 2 * phip ≤ (e + o) ^ 2 * fc := mul_le_mul_of_nonneg_left hfc_p (sq_nonneg _)
        have hm1 : (e - o) ^ 2 * phim ≤ (e - o) ^ 2 * fn := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
        have hcross : 0 ≤ (fc - fn) * ((-e) * o) :=
          mul_nonneg (by linarith) (mul_nonneg (by linarith) ho0)
        nlinarith
    · rw [abs_of_neg ho0] at heo ⊢
      rcases le_or_gt 0 e with he0 | he0
      · rw [abs_of_nonneg he0] at heo ⊢
        have hp : phip ≤ fn := hneg_p (by linarith)
        have hp1 : (e + o) ^ 2 * phip ≤ (e + o) ^ 2 * fn := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        have hm1 : (e - o) ^ 2 * phim ≤ (e - o) ^ 2 * fc := mul_le_mul_of_nonneg_left hfc_m (sq_nonneg _)
        have hcross : 0 ≤ (fc - fn) * (e * (-o)) :=
          mul_nonneg (by linarith) (mul_nonneg he0 (by linarith))
        nlinarith
      · rw [abs_of_neg he0] at heo ⊢
        have hp : phip ≤ fn := hneg_p (by linarith)
        have hp1 : (e + o) ^ 2 * phip ≤ (e + o) ^ 2 * fn := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        have hm1 : (e - o) ^ 2 * phim ≤ (e - o) ^ 2 * fc := mul_le_mul_of_nonneg_left hfc_m (sq_nonneg _)
        have hcross : 0 ≤ (fc - fn) * ((-e) * (-o)) :=
          mul_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
        nlinarith
  · have hoe : |o| < |e| := lt_of_not_ge heo
    rcases lt_or_ge e 0 with hen | he0
    · rw [abs_of_neg hen] at hoe ⊢
      have habs_o := abs_lt.mp hoe
      have hp : phip ≤ fn := hneg_p (by linarith)
      have hm : phim ≤ fn := hneg_m (by linarith)
      have hp1 : (e + o) ^ 2 * phip ≤ (e + o) ^ 2 * fn := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
      have hm1 : (e - o) ^ 2 * phim ≤ (e - o) ^ 2 * fn := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
      have hcross : 0 ≤ (fc - fn) * ((-e) * |o|) :=
        mul_nonneg (by linarith) (mul_nonneg (by linarith) (abs_nonneg o))
      nlinarith [sq_nonneg e, sq_nonneg o]
    · rw [abs_of_nonneg he0] at hoe hpos_p hpos_m ⊢
      rcases le_or_gt 0 o with ho0 | ho0
      · rw [abs_of_nonneg ho0] at hoe ⊢
        have hm : phim ≤ fde := hpos_m (by linarith) (by linarith)
        have hp1 : (e + o) ^ 2 * phip ≤ (e + o) ^ 2 * fc := mul_le_mul_of_nonneg_left hfc_p (sq_nonneg _)
        have hm1 : (e - o) ^ 2 * phim ≤ (e - o) ^ 2 * fde := mul_le_mul_of_nonneg_left hm (sq_nonneg _)
        have hm2 : (fde - fn) * (e - o) ^ 2 ≤ ex * e ^ 2 :=
          (mul_le_mul_of_nonneg_right hex1 (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (by nlinarith : (e - o) ^ 2 ≤ e ^ 2) hex0)
        nlinarith
      · rw [abs_of_neg ho0] at hoe ⊢
        have hp : phip ≤ fde := hpos_p (by linarith) (by linarith)
        have hp1 : (e + o) ^ 2 * phip ≤ (e + o) ^ 2 * fde := mul_le_mul_of_nonneg_left hp (sq_nonneg _)
        have hm1 : (e - o) ^ 2 * phim ≤ (e - o) ^ 2 * fc := mul_le_mul_of_nonneg_left hfc_m (sq_nonneg _)
        have hp2 : (fde - fn) * (e + o) ^ 2 ≤ ex * e ^ 2 :=
          (mul_le_mul_of_nonneg_right hex1 (sq_nonneg _)).trans
            (mul_le_mul_of_nonneg_left (by nlinarith : (e + o) ^ 2 ≤ e ^ 2) hex0)
        nlinarith

end

end Regime1

end TruthMines.Results.AdderFourth
