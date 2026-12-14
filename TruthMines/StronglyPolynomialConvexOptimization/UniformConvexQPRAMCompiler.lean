module

public import TruthMines.StronglyPolynomialConvexOptimization.UniformAVIRAMCompiler
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform Ordered-Field RAM Compiler for General Convex Quadratic Programming (`Corollary 6.2(2)`)

Compiles any uniform `OrderedFieldRAM.Program` deciding linear inequality feasibility `A x ≤ b`
(`pLP`, with step bound `polyBound cLP eLP`) together with any uniform `OrderedFieldRAM.Program`
solving Monotone Linear Complementarity (`pLCP`, `Theorem 6.1`) into a single explicit uniform
`OrderedFieldRAM.Program` (`compileConvexQP pLP cLP eLP pLCP`) solving General Convex Quadratic
Programming `min {(1/2) xᵀ G x + cᵀ x : A x ≤ b}` (`G` symmetric positive semidefinite):

1. **Stage 1 — Primal Polyhedron Feasibility (`pLP` on `(A, b)`)**:
   If `pLP` returns `tag = 1` (`LPCertificate A b y`), exports `y` and halts with `tag = 0`
   (sparse Farkas infeasibility certificate). If `pLP` returns `tag = 0` (`LPFeasible A b x₀`),
   saves `x₀` in the caller's odd register bank (`x0Odd = index[43]`) and clears the entire touched
   even bank using `Footprint` + `Frame.addrPowConst` + `Frame.clearEvenBank`.
2. **Stage 2 — Quadratic Recession-Ray Detection (`pLP` on `qpRecessionMatrix A G c · dir ≤ rhs`)**:
   Assembles the `(((m + d) + d) + 1) × d` linear feasibility system `A dir ≤ 0`, `G dir ≤ 0`,
   `-G dir ≤ 0`, `cᵀ dir ≤ -1` using zero multiplications (`ratBits (-1) = 3`, `ratBits (-q) = ratBits q`).
   If `pLP` returns `tag = 0`, exports `(x₀, dir)` and halts with `tag = 2` (`IsQPRecessionRay A G c dir`).
   If `pLP` returns `tag = 1`, `lpCertificate_excludes_feasible` certifies
   `¬ ∃ dir, IsQPRecessionRay A G c dir`, and the even bank is cleared again.
3. **Stage 3 — Split-Variable Block Monotone LCP (`pLCP` on `(aviBlockMatrix A G, aviBlockVec c b)`)**:
   Runs `assembleAVIBlockLCP` and inlines `pLCP`. Because `x₀` is feasible and no quadratic recession
   ray exists, `aviBlockLCP_no_certificate_of_feasible_no_recessionRay` rules out `tag = 1`
   (`MonotoneLCPCertificate`), forcing `pLCP` to halt with `tag = 0` (`MonotoneLCPSolution`), which
   `unpackAVIKKTAndExport` unpacks into a primal-KKT optimal pair `(x, μ)` (`halt 1`).

Proves `stronglyPolynomialOrderedFieldConvexQP_of_lp_and_monotoneLCP`,
`stronglyPolynomialRealConvexQP_of_lp_and_monotoneLCP`, and
`stronglyPolynomialRationalConvexQP_of_lp_and_monotoneLCP` (including polynomial intermediate
rational bit-size bounds `scalarBound`).
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.StronglyPolynomialConvexOptimization

open Matrix TruthMines.Core.Optimization TruthMines.Core.Optimization.OrderedFieldRAM
open TruthMines.Core.Optimization.StructuredRAM

/-! ## Arithmetic Helpers and Row-Stacked Quadratic Recession-Ray Linear System -/

section RecessionLP

private theorem fin_addCases_lt_qp {m₁ m₂ : Nat} {α : Sort*}
    (f : Fin m₁ → α) (g : Fin m₂ → α) {r : Nat} (hr : r < m₁ + m₂) (h : r < m₁) :
    Fin.addCases (m := m₁) (n := m₂) (motive := fun _ => α) f g ⟨r, hr⟩ = f ⟨r, h⟩ := by
  simp [Fin.addCases, h]

private theorem fin_addCases_ge_qp {m₁ m₂ : Nat} {α : Sort*}
    (f : Fin m₁ → α) (g : Fin m₂ → α) {r : Nat} (hr : r < m₁ + m₂) (h : m₁ ≤ r) :
    Fin.addCases (m := m₁) (n := m₂) (motive := fun _ => α) f g ⟨r, hr⟩ =
      g ⟨r - m₁, by omega⟩ := by
  have hnot : ¬ (r < m₁) := Nat.not_lt.mpr h
  simp [Fin.addCases, hnot, Fin.subNat]

private theorem list_sum_le_length_mul_qp {xs : List Nat} {B : Nat}
    (h : ∀ x ∈ xs, x ≤ B) : xs.sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a t ih =>
    simp only [List.sum_cons, List.length_cons, Nat.succ_mul]
    have ha : a ≤ B := h a (List.mem_cons_self ..)
    have ht : t.sum ≤ t.length * B := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    omega

/-- Vertically stack two matrices with `d` columns into `Fin (m₁ + m₂) × Fin d`. -/
def stackRows {R : Type*} {m₁ m₂ d : Nat}
    (M₁ : Matrix (Fin m₁) (Fin d) R) (M₂ : Matrix (Fin m₂) (Fin d) R) :
    Matrix (Fin (m₁ + m₂)) (Fin d) R :=
  Matrix.of fun r j => Fin.addCases (fun i => M₁ i j) (fun i => M₂ i j) r

/-- Recession-ray constraint matrix with rows `A` (`m` rows), `G` (`d` rows), `-G` (`d` rows), and
`cᵀ` (`1` row), encoding `A dir ≤ 0`, `G dir = 0`, `cᵀ dir ≤ -1`. -/
def qpRecessionMatrix {K : Type*} [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K) :
    Matrix (Fin (((m + d) + d) + 1)) (Fin d) K :=
  stackRows (stackRows (stackRows A G) (-G)) (Matrix.of fun _ : Fin 1 => c)

/-- Recession-ray right-hand side `(0, ..., 0, -1)` on `Fin (((m + d) + d) + 1)`. -/
def qpRecessionRHS (K : Type*) [Zero K] [One K] [Neg K] (m d : Nat) :
    Fin (((m + d) + d) + 1) → K :=
  Fin.addCases (fun _ : Fin ((m + d) + d) => (0 : K)) (fun _ : Fin 1 => (-1 : K))

theorem qpRecessionMatrix_apply_A {K : Type*} [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    {r : Nat} (hr : r < (((m + d) + d) + 1)) (hA : r < m) (j : Fin d) :
    qpRecessionMatrix A G c ⟨r, hr⟩ j = A ⟨r, hA⟩ j := by
  unfold qpRecessionMatrix stackRows
  simp only [Matrix.of_apply]
  rw [fin_addCases_lt_qp _ _ hr (by omega), fin_addCases_lt_qp _ _ (by omega) (by omega),
    fin_addCases_lt_qp _ _ (by omega) hA]

theorem qpRecessionMatrix_apply_G {K : Type*} [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    {r : Nat} (hr : r < (((m + d) + d) + 1)) (hlo : m ≤ r) (hhi : r < m + d) (j : Fin d) :
    qpRecessionMatrix A G c ⟨r, hr⟩ j = G ⟨r - m, by omega⟩ j := by
  unfold qpRecessionMatrix stackRows
  simp only [Matrix.of_apply]
  rw [fin_addCases_lt_qp _ _ hr (by omega), fin_addCases_lt_qp _ _ (by omega) hhi,
    fin_addCases_ge_qp _ _ hhi hlo]

theorem qpRecessionMatrix_apply_negG {K : Type*} [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    {r : Nat} (hr : r < (((m + d) + d) + 1)) (hlo : m + d ≤ r) (hhi : r < (m + d) + d)
    (j : Fin d) :
    qpRecessionMatrix A G c ⟨r, hr⟩ j = -G ⟨r - (m + d), by omega⟩ j := by
  unfold qpRecessionMatrix stackRows
  simp only [Matrix.of_apply]
  rw [fin_addCases_lt_qp _ _ hr hhi, fin_addCases_ge_qp _ _ hhi hlo]
  rfl

theorem qpRecessionMatrix_apply_c {K : Type*} [Neg K] {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    {r : Nat} (hr : r < (((m + d) + d) + 1)) (heq : r = (m + d) + d) (j : Fin d) :
    qpRecessionMatrix A G c ⟨r, hr⟩ j = c j := by
  unfold qpRecessionMatrix stackRows
  simp only [Matrix.of_apply]
  rw [fin_addCases_ge_qp _ _ hr (by omega)]

theorem qpRecessionRHS_apply_zero {K : Type*} [Zero K] [One K] [Neg K] {m d r : Nat}
    (hr : r < (((m + d) + d) + 1)) (h0 : r < (m + d) + d) :
    qpRecessionRHS K m d ⟨r, hr⟩ = 0 := by
  unfold qpRecessionRHS
  exact fin_addCases_lt_qp _ _ hr h0

theorem qpRecessionRHS_apply_last {K : Type*} [Zero K] [One K] [Neg K] {m d r : Nat}
    (hr : r < (((m + d) + d) + 1)) (heq : r = (m + d) + d) :
    qpRecessionRHS K m d ⟨r, hr⟩ = -1 := by
  unfold qpRecessionRHS
  exact fin_addCases_ge_qp _ _ hr (by omega)

/-- Any feasible solution of the linear system `qpRecessionMatrix A G c *ᵥ dir ≤ qpRecessionRHS`
is a genuine quadratic recession ray `IsQPRecessionRay A G c dir`. -/
theorem isQPRecessionRay_of_lpFeasible_qpRecession {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {G : Matrix (Fin d) (Fin d) K} {c dir : Fin d → K}
    (h : LPFeasible (qpRecessionMatrix A G c) (qpRecessionRHS K m d) dir) :
    IsQPRecessionRay A G c dir := by
  refine ⟨fun k => ?_, funext fun i => ?_, ?_⟩
  · have hk := h (Fin.castAdd 1 (Fin.castAdd d (Fin.castAdd d k)))
    simpa [qpRecessionMatrix, qpRecessionRHS, stackRows, Matrix.mulVec, dotProduct] using hk
  · have hpos := h (Fin.castAdd 1 (Fin.castAdd d (Fin.natAdd m i)))
    have hneg := h (Fin.castAdd 1 (Fin.natAdd (m + d) i))
    have h1 : (G *ᵥ dir) i ≤ 0 := by
      simpa [qpRecessionMatrix, qpRecessionRHS, stackRows, Matrix.mulVec, dotProduct] using hpos
    have h2 : -(G *ᵥ dir) i ≤ 0 := by
      have hval : ((qpRecessionMatrix A G c) *ᵥ dir) (Fin.castAdd 1 (Fin.natAdd (m + d) i)) =
          -(G *ᵥ dir) i := by
        simp [qpRecessionMatrix, stackRows, Matrix.mulVec, dotProduct, neg_mul,
          Finset.sum_neg_distrib]
      have hrhs : qpRecessionRHS K m d (Fin.castAdd 1 (Fin.natAdd (m + d) i)) = 0 := by
        simp [qpRecessionRHS]
      change ((qpRecessionMatrix A G c) *ᵥ dir) _ ≤ _ at hneg
      rwa [hval, hrhs] at hneg
    change (G *ᵥ dir) i = 0
    linarith
  · have hlast := h (Fin.natAdd ((m + d) + d) (0 : Fin 1))
    have hle : c ⬝ᵥ dir ≤ -1 := by
      simpa [qpRecessionMatrix, qpRecessionRHS, stackRows, Matrix.mulVec, dotProduct] using hlast
    linarith

/-- Conversely, any quadratic recession ray `IsQPRecessionRay A G c dir` rescales by
`(-(c ⬝ᵥ dir))⁻¹ > 0` to a feasible solution of `(qpRecessionMatrix A G c, qpRecessionRHS)`. -/
theorem exists_lpFeasible_qpRecession_of_recessionRay {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {G : Matrix (Fin d) (Fin d) K} {c dir : Fin d → K}
    (hray : IsQPRecessionRay A G c dir) :
    ∃ dir' : Fin d → K, LPFeasible (qpRecessionMatrix A G c) (qpRecessionRHS K m d) dir' := by
  rcases hray with ⟨hAd, hGd, hcd⟩
  let s : K := (-(c ⬝ᵥ dir))⁻¹
  have hneg_pos : 0 < -(c ⬝ᵥ dir) := neg_pos.mpr hcd
  have hs_pos : 0 < s := inv_pos.mpr hneg_pos
  refine ⟨s • dir, fun r => ?_⟩
  refine Fin.addCases (fun r₂ => ?_) (fun z => ?_) r
  · refine Fin.addCases (fun r₁ => ?_) (fun i => ?_) r₂
    · refine Fin.addCases (fun k => ?_) (fun i => ?_) r₁
      · have hrow : ((qpRecessionMatrix A G c) *ᵥ (s • dir))
            (Fin.castAdd 1 (Fin.castAdd d (Fin.castAdd d k))) = s * (A *ᵥ dir) k := by
          have hA : (A *ᵥ (s • dir)) k = s * (A *ᵥ dir) k := by
            rw [Matrix.mulVec_smul]; rfl
          simpa [qpRecessionMatrix, stackRows, Matrix.mulVec, dotProduct] using hA
        have hrhs : qpRecessionRHS K m d (Fin.castAdd 1 (Fin.castAdd d (Fin.castAdd d k))) = 0 := by
          simp [qpRecessionRHS]
        rw [hrow, hrhs]
        exact mul_nonpos_of_nonneg_of_nonpos hs_pos.le (hAd k)
      · have hrow : ((qpRecessionMatrix A G c) *ᵥ (s • dir))
            (Fin.castAdd 1 (Fin.castAdd d (Fin.natAdd m i))) = (G *ᵥ (s • dir)) i := by
          simp [qpRecessionMatrix, stackRows, Matrix.mulVec, dotProduct]
        rw [hrow, Matrix.mulVec_smul, hGd]
        simp [qpRecessionRHS]
    · have hrow : ((qpRecessionMatrix A G c) *ᵥ (s • dir))
          (Fin.castAdd 1 (Fin.natAdd (m + d) i)) = -((G *ᵥ (s • dir)) i) := by
        simp [qpRecessionMatrix, stackRows, Matrix.mulVec, dotProduct, neg_mul,
          Finset.sum_neg_distrib]
      rw [hrow, Matrix.mulVec_smul, hGd]
      simp [qpRecessionRHS]
  · have hrow : ((qpRecessionMatrix A G c) *ᵥ (s • dir))
        (Fin.natAdd ((m + d) + d) z) = c ⬝ᵥ (s • dir) := by
      simp [qpRecessionMatrix, stackRows, Matrix.mulVec, dotProduct]
    have hrhs : qpRecessionRHS K m d (Fin.natAdd ((m + d) + d) z) = -1 := by
      simp [qpRecessionRHS]
    rw [hrow, hrhs, dotProduct_smul, smul_eq_mul]
    have heq : s * (c ⬝ᵥ dir) = -1 := by
      dsimp [s]
      have hcne : c ⬝ᵥ dir ≠ 0 := hcd.ne
      rw [inv_neg, neg_mul, mul_comm, mul_inv_cancel₀ hcne]
    rw [heq]

/-- Any `LPCertificate` on `(qpRecessionMatrix A G c, qpRecessionRHS K m d)` excludes all quadratic
recession rays `IsQPRecessionRay A G c dir`. -/
theorem no_recessionRay_of_lpCertificate_qpRecession {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    {y : Fin (((m + d) + d) + 1) → K}
    (hy : LPCertificate (qpRecessionMatrix A G c) (qpRecessionRHS K m d) y) :
    ¬ ∃ dir : Fin d → K, IsQPRecessionRay A G c dir := by
  rintro ⟨dir, hray⟩
  exact lpCertificate_excludes_feasible _ _ hy (exists_lpFeasible_qpRecession_of_recessionRay hray)

/-- `NormalizedLPFeasibilityOutput` implies `LPFeasibilityOutput`. -/
theorem normalizedLPFeasibilityOutput_to_plain {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] {m d : Nat} (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    {s : State K} (h : NormalizedLPFeasibilityOutput A b s) :
    LPFeasibilityOutput A b s := by
  rcases h with h0 | ⟨htag, hcert, _⟩
  · exact Or.inl h0
  · exact Or.inr ⟨htag, hcert⟩

/-- Bit-size bound for Call 1: `totalBits (lpInput A b) ≤ totalBits (qpInput A b G c)`. -/
theorem totalBits_initialLP_le {m d : Nat} (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (G : Matrix (Fin d) (Fin d) ℚ) (c : Fin d → ℚ) :
    totalBits (lpInput A b) ≤ totalBits (qpInput A b G c) := by
  unfold qpInput
  rw [totalBits_append, totalBits_append]
  omega

/-- Bit-size bound for Call 2: `totalBits (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS ℚ m d))`
is bounded by `polyBound 8 3 (totalBits (qpInput A b G c))`. -/
theorem totalBits_qpRecession_le {m d : Nat} (_hm : 0 < m) (_hd : 0 < d)
    (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
    (G : Matrix (Fin d) (Fin d) ℚ) (c : Fin d → ℚ) :
    totalBits (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS ℚ m d)) ≤
      polyBound 8 3 (totalBits (qpInput A b G c)) := by
  let T := totalBits (qpInput A b G c)
  let m_rec := ((m + d) + d) + 1
  have hmd_le_len : m + d ≤ (qpInput A b G c).length := by
    rw [qpInput_length]
    have : m ≤ m * d + m := Nat.le_add_left m (m * d)
    omega
  have hmd_le_T : m + d ≤ T :=
    hmd_le_len.trans (entry_count_le_totalBits (qpInput A b G c))
  have hA_bits (k : Fin m) (j : Fin d) : ratBits (A k j) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (qpInput_getElem?_A A b G c k.isLt j.isLt))
  have hG_bits (i j : Fin d) : ratBits (G i j) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (qpInput_getElem?_G A b G c i.isLt j.isLt))
  have hc_bits (j : Fin d) : ratBits (c j) ≤ T :=
    member_bits_le_totalBits (List.mem_of_getElem? (qpInput_getElem?_c A b G c j.isLt))
  have hentry :
      ∀ q ∈ lpInput (qpRecessionMatrix A G c) (qpRecessionRHS ℚ m d), ratBits q ≤ T + 3 := by
    intro q hq
    unfold lpInput at hq
    rcases List.mem_append.mp hq with hM | hrhs
    · unfold matrixEntries at hM
      rcases List.mem_flatten.mp hM with ⟨rowL, hrowL, hq_row⟩
      rcases List.mem_ofFn.mp hrowL with ⟨r, rfl⟩
      rcases List.mem_ofFn.mp hq_row with ⟨col, rfl⟩
      by_cases hr1 : r.val < m
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl, qpRecessionMatrix_apply_A A G c r.isLt hr1 col]
        exact (hA_bits ⟨r.val, hr1⟩ col).trans (Nat.le_add_right T 3)
      · by_cases hr2 : r.val < m + d
        · rw [show r = ⟨r.val, r.isLt⟩ from rfl,
            qpRecessionMatrix_apply_G A G c r.isLt (Nat.le_of_not_lt hr1) hr2 col]
          exact (hG_bits ⟨r.val - m, by omega⟩ col).trans (Nat.le_add_right T 3)
        · by_cases hr3 : r.val < (m + d) + d
          · rw [show r = ⟨r.val, r.isLt⟩ from rfl,
              qpRecessionMatrix_apply_negG A G c r.isLt (Nat.le_of_not_lt hr2) hr3 col,
              ratBits_neg]
            exact (hG_bits ⟨r.val - (m + d), by omega⟩ col).trans (Nat.le_add_right T 3)
          · have heq : r.val = (m + d) + d := by have := r.isLt; omega
            rw [show r = ⟨r.val, r.isLt⟩ from rfl,
              qpRecessionMatrix_apply_c A G c r.isLt heq col]
            exact (hc_bits col).trans (Nat.le_add_right T 3)
    · rcases List.mem_ofFn.mp hrhs with ⟨r, rfl⟩
      by_cases hr0 : r.val < (m + d) + d
      · rw [show r = ⟨r.val, r.isLt⟩ from rfl, qpRecessionRHS_apply_zero r.isLt hr0, ratBits_zero]
        omega
      · have heq : r.val = (m + d) + d := by have := r.isLt; omega
        rw [show r = ⟨r.val, r.isLt⟩ from rfl, qpRecessionRHS_apply_last r.isLt heq,
          ratBits_neg_one]
        omega
  have hsum : totalBits (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS ℚ m d)) ≤
      (m_rec * d + m_rec) * (T + 3) := by
    unfold totalBits
    have hmap : ∀ x ∈ (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS ℚ m d)).map ratBits,
        x ≤ T + 3 := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      exact hentry q hq
    have := list_sum_le_length_mul_qp hmap
    simpa [List.length_map, lpInput_length, m_rec] using this
  have hmrec_le : m_rec ≤ 2 * (T + 1) := by dsimp [m_rec]; omega
  have hd1_le : d + 1 ≤ T + 1 := by omega
  have hlen_le : m_rec * d + m_rec ≤ 2 * (T + 1) ^ 2 := by
    calc
      m_rec * d + m_rec = m_rec * (d + 1) := by ring
      _ ≤ (2 * (T + 1)) * (T + 1) := Nat.mul_le_mul hmrec_le hd1_le
      _ = 2 * (T + 1) ^ 2 := by ring
  have hT3 : T + 3 ≤ 4 * (T + 1) := by omega
  calc
    totalBits (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS ℚ m d))
      ≤ (m_rec * d + m_rec) * (T + 3) := hsum
    _ ≤ (2 * (T + 1) ^ 2) * (4 * (T + 1)) := Nat.mul_le_mul hlen_le hT3
    _ = polyBound 8 3 T := by unfold polyBound; ring

end RecessionLP

/-! ## Frame Blocks for Stage 1, Footprint-Driven Even-Bank Reset, and Stage 2 Assembly -/

section StageBlocks

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem odd_ne_two_mul_qp {idx x : Nat} (hodd : idx % 2 = 1) : idx ≠ 2 * x := by
  omega

private theorem odd_ne_even_sum2_qp {idx a b : Nat} (hodd : idx % 2 = 1) :
    idx ≠ 2 * a + 2 * b := by
  omega

private theorem odd_ne_even_sum3_qp {idx a b c : Nat} (hodd : idx % 2 = 1) :
    idx ≠ 2 * a + 2 * b + 2 * c := by
  omega

private theorem odd_ne_even_sum4_qp {idx a b c e : Nat} (hodd : idx % 2 = 1) :
    idx ≠ 2 * a + 2 * b + 2 * c + 2 * e := by
  omega

private theorem two_mul_ne_odd_qp {x idx : Nat} (hodd : idx % 2 = 1) : 2 * x ≠ idx := by
  omega

private theorem even_lt_base_ne_qp {idx base off : Nat} (h : idx < base) :
    2 * idx ≠ 2 * base + off := by
  omega

private theorem even_gt_end_ne_qp {idx base cnt j : Nat} (hj : j < cnt) (h : base + cnt ≤ idx) :
    2 * idx ≠ 2 * base + 2 * j := by
  omega

private theorem bodd_even_ne_one_qp {L a b : Nat} : (2 * L + 11) + 2 * a + 2 * b ≠ 1 := by
  omega

private theorem bodd_even_mod_two_qp {L a b : Nat} : ((2 * L + 11) + 2 * a + 2 * b) % 2 = 1 := by
  omega

private theorem L0_le_2S2_qp (m d : Nat) :
    m * d + m + d * d + d ≤ 2 * (m + d + 1) ^ 2 := by
  have h1 : m * d ≤ (m + d + 1) * (m + d + 1) :=
    Nat.mul_le_mul (by omega : m ≤ m + d + 1) (by omega : d ≤ m + d + 1)
  have hd_le : d ≤ m + d + 1 := by omega
  have hmd_le : m + d ≤ m + d + 1 := by omega
  have h2 : d * d + (m + d) ≤ (m + d + 1) * (m + d + 1) := by
    calc
      d * d + (m + d) ≤ d * (m + d + 1) + (m + d + 1) :=
        Nat.add_le_add (Nat.mul_le_mul_left d hd_le) hmd_le
      _ = (d + 1) * (m + d + 1) := by ring
      _ ≤ (m + d + 1) * (m + d + 1) := Nat.mul_le_mul_right _ (by omega : d + 1 ≤ m + d + 1)
  have hsq : (m + d + 1) * (m + d + 1) = (m + d + 1) ^ 2 := (sq _).symm
  omega

private theorem step_addrCopy_qp {P : K → Prop} (dst src : Nat) (s : Memory K) (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.addrCopy dst src)) s 1 t ∧
      t.data = s.data ∧ t.index dst = s.index src ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst (s.index src), Block.Eval.op_addrCopy s dst src hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_addrConst_qp {P : K → Prop} (dst val : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.addrConst dst val)) s 1 t ∧
      t.data = s.data ∧ t.index dst = val ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst val, Block.Eval.op_addrConst s dst val hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_incr_qp {P : K → Prop} (dst src : Nat) (s : Memory K) (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.incr dst src)) s 1 t ∧
      t.data = s.data ∧ t.index dst = s.index src + 1 ∧ ∀ r, r ≠ dst → t.index r = s.index r :=
  ⟨s.putIndex dst (s.index src + 1), Block.Eval.op_incr s dst src hs hs, rfl,
    by simp, fun _ hr => by simp [hr]⟩

private theorem step_const_qp {P : K → Prop} (dst : Nat) (q : ℚ) (s : Memory K)
    (hs : s.AllData P) (hq : P (q : K)) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.const dst q)) s 1 t ∧
      t.data = Function.update s.data dst (q : K) ∧ t.index = s.index :=
  ⟨s.putData dst (q : K), Block.Eval.op_const s dst q hs (hs.putData dst hq), rfl, rfl⟩

private theorem step_store_qp {P : K → Prop} (addrReg valReg : Nat) (s : Memory K)
    (hs : s.AllData P) :
    ∃ t, Block.Eval (Memory.AllData P) (.op (.store addrReg valReg)) s 1 t ∧
      t.data = Function.update s.data (s.index addrReg) (s.data valReg) ∧ t.index = s.index :=
  ⟨s.putData (s.index addrReg) (s.data valReg),
    Block.Eval.op_store s addrReg valReg hs (hs.putData _ (hs valReg)), rfl, rfl⟩

/-- Odd-bank invariant recording that feasible base point `x₀ : Fin d → K` is stored at strided
odd slots `data[index[43] + 2 * j]` (`0 ≤ j < d`). -/
def SavedX0 {d : Nat} (x₀ : Fin d → K) (s : Memory K) : Prop :=
  ∀ j (hj : j < d), s.data (s.index 43 + 2 * j) = x₀ ⟨j, hj⟩

/-- Assemble `(start [m, d] (lpInput A b)).memory` inside the even bank (`2 * r`) from an
initialized `QPFrameState` with cleared even bank. -/
def assembleInitialLP : Block :=
  .seq (Frame.copyStrided2 25 3 17 false)
  (.seq (Frame.addrDouble 0 11 5)
    (Frame.addrDouble 2 13 5))

theorem assembleInitialLP_correct {P : K → Prop} {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    (s : Memory K) (hframe : QPFrameState A b G c P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 40 2 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleInitialLP s k t ∧
      QPFrameState A b G c P t ∧
      Call.pack (start [m, d] (lpInput A b)).memory (Call.oddFrame t) = t := by
  let L₀ := m * d + m + d * d + d
  let Bodd := 2 * L₀ + 11
  obtain ⟨m1, k1, hk1, e1, hcp1, hrest1, hoth1⟩ :=
    Frame.copyStrided2_correct (srcReg := 25) (dstReg := 3) (countReg := 17) (negate := false)
      (by decide) (by decide) (by decide) s
      (by rw [hframe.idxBaseOdd, hframe.indexZero3]; omega)
      (fun a _ => by rw [hframe.idxBaseOdd]; omega)
      (fun a _ => by rw [hframe.indexZero3]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hframe.allData
  rw [hframe.idxLP] at hk1
  rw [hframe.idxBaseOdd, hframe.indexZero3, hframe.idxLP] at hcp1
  rw [hframe.indexZero3, hframe.idxLP] at hrest1
  have hm1_11 : m1.index 11 = m := (hoth1 11 (by decide) (by decide) (by decide)).trans hframe.idxM
  obtain ⟨m2, k2, hk2, e2, hd2, hi0_2, hoth2⟩ :=
    Frame.addrDouble_correct (dst := 0) (src := 11) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_11] at hk2 hi0_2
  have hm2_13 : m2.index 13 = d :=
    (hoth2 13 (by decide) (by decide)).trans
      ((hoth1 13 (by decide) (by decide) (by decide)).trans hframe.idxD)
  obtain ⟨t, k3, hk3, e3, hd3, hi2_3, hoth3⟩ :=
    Frame.addrDouble_correct (dst := 2) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_13] at hk3 hi2_3
  have hkeepI (r : Nat) (hr0 : r ≠ 0) (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hr7 : r ≠ 7) (hr9 : r ≠ 9) :
      t.index r = s.index r := by
    rw [hoth3 r hr2 hr5, hoth2 r hr0 hr5, hoth1 r hr5 hr7 hr9]
  have ht_data : t.data = m1.data := hd3.trans hd2
  have ht_oddD (idx : Nat) (hodd : idx % 2 = 1) (h1 : idx ≠ 1) (_h5 : idx ≠ 5) :
      t.data idx = s.data idx := by
    rw [ht_data, hrest1 idx h1 (fun j _ => by simp; exact odd_ne_two_mul_qp hodd)]
  have hfr_t : QPFrameState A b G c P t :=
    QPFrameState.preserve_scratch hframe e3.safe_end ht_oddD
      (fun r hodd hr5 hr7 hr9 _ _ _ _ _ _ => hkeepI r (by omega) (by omega) hr5 hr7 hr9)
  have hpack : Call.pack (start [m, d] (lpInput A b)).memory (Call.oddFrame t) = t := by
    apply Call.pack_oddFrame_eq
    · intro idx
      rw [ht_data]
      by_cases hlt : idx < m * d + m
      · rw [show 2 * idx = 0 + 2 * idx by omega, hcp1 idx hlt]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hidx_L0 : idx < L₀ := by dsimp [L₀]; omega
        rw [hframe.savedTape idx hidx_L0]
        change ((qpInput A b G c)[idx]?).getD 0 = ((lpInput A b)[idx]?).getD 0
        unfold qpInput
        rw [List.getElem?_append_left (by simp [lpInput_length]; omega),
          List.getElem?_append_left (by rw [lpInput_length]; exact hlt)]
      · rw [hrest1 (2 * idx) (two_mul_ne_odd_qp (by decide)) (fun j hj => by omega),
          (heven idx).1]
        change 0 = ((lpInput A b)[idx]?).getD 0
        rw [List.getElem?_eq_none (by rw [lpInput_length]; omega)]
        rfl
    · intro j
      cases j with
      | zero =>
        have : t.index 0 = 2 * m := (hoth3 0 (by decide) (by decide)).trans hi0_2
        simpa [start, State.memory] using this
      | succ j₁ =>
        cases j₁ with
        | zero =>
          simpa [start, State.memory] using hi2_3
        | succ j₂ =>
          have : t.index (2 * (j₂ + 2)) = 0 :=
            (hkeepI (2 * (j₂ + 2)) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
              (heven (j₂ + 2)).2
          simpa [start, State.memory] using this
  refine ⟨t, k1 + (k2 + k3), ?_, e1.seq (e2.seq e3), hfr_t, hpack⟩
  let S := m + d + 1
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS1_2 : S ≤ S ^ 2 := by simpa using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2)
  have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
  have hLP_S2 : m * d + m ≤ 2 * S ^ 2 :=
    (by omega : m * d + m ≤ m * d + m + d * d + d).trans (L0_le_2S2_qp m d)
  have hmS : m ≤ S := by dsimp [S]; omega
  have hdS : d ≤ S := by dsimp [S]; omega
  change k1 + (k2 + k3) ≤ 40 * S ^ 2
  dsimp only [S] at *
  linarith only [hk1, hk2, hk3, hLP_S2, hmS, hdS, hS1_2, hS2]

/-- Save feasible witness `x₀` (`d = index[13]` entries) from the even bank (`0 = index[3]`) into
the dedicated odd buffer `x0Odd = index[43]`, leaving the entire even bank untouched. -/
def saveX0FromEven : Block :=
  Frame.copyStrided2 3 43 13 false

theorem saveX0FromEven_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (s : Memory K) (hframe : QPFrameState A b G c P s) :
    ∃ t k, k ≤ polyBound 14 1 (m + d) ∧
      Block.Eval (Memory.AllData P) saveX0FromEven s k t ∧
      QPFrameState A b G c P t ∧
      SavedX0 (fun i : Fin d => s.data (2 * i.val)) t ∧
      (∀ idx, t.data (2 * idx) = s.data (2 * idx) ∧ t.index (2 * idx) = s.index (2 * idx)) := by
  let L₀ := m * d + m + d * d + d
  let x0Odd := (2 * L₀ + 11) + 2 * L₀ + 10
  obtain ⟨t, k, hk, e, hcp, hrest, hoth⟩ :=
    Frame.copyStrided2_correct (srcReg := 3) (dstReg := 43) (countReg := 13) (negate := false)
      (by decide) (by decide) (by decide) s
      (by rw [hframe.indexZero3, hframe.idxX0Odd]; omega)
      (fun a _ => by rw [hframe.indexZero3]; omega)
      (fun a _ => by rw [hframe.idxX0Odd]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hframe.allData
  rw [hframe.idxD] at hk
  rw [hframe.indexZero3, hframe.idxX0Odd, hframe.idxD] at hcp
  rw [hframe.idxX0Odd, hframe.idxD] at hrest
  have ht_43 : t.index 43 = x0Odd :=
    (hoth 43 (by decide) (by decide) (by decide)).trans hframe.idxX0Odd
  have hfr_t : QPFrameState A b G c P t :=
    { allData := e.safe_end
      dataZero3 := (hrest 3 (by decide) (fun j _ => by dsimp [x0Odd]; omega)).trans hframe.dataZero3
      indexZero3 := (hoth 3 (by decide) (by decide) (by decide)).trans hframe.indexZero3
      idxM := (hoth 11 (by decide) (by decide) (by decide)).trans hframe.idxM
      idxD := (hoth 13 (by decide) (by decide) (by decide)).trans hframe.idxD
      idxMD := (hoth 15 (by decide) (by decide) (by decide)).trans hframe.idxMD
      idxLP := (hoth 17 (by decide) (by decide) (by decide)).trans hframe.idxLP
      idxDD := (hoth 19 (by decide) (by decide) (by decide)).trans hframe.idxDD
      idxOffC := (hoth 21 (by decide) (by decide) (by decide)).trans hframe.idxOffC
      idxL0 := (hoth 23 (by decide) (by decide) (by decide)).trans hframe.idxL0
      idxBaseOdd := (hoth 25 (by decide) (by decide) (by decide)).trans hframe.idxBaseOdd
      idxN := (hoth 27 (by decide) (by decide) (by decide)).trans hframe.idxN
      idxNN := (hoth 29 (by decide) (by decide) (by decide)).trans hframe.idxNN
      idxOutOdd := (hoth 41 (by decide) (by decide) (by decide)).trans hframe.idxOutOdd
      idxX0Odd := ht_43
      idx2D := (hoth 45 (by decide) (by decide) (by decide)).trans hframe.idx2D
      idxDM := (hoth 47 (by decide) (by decide) (by decide)).trans hframe.idxDM
      savedTape := fun j hj => by
        rw [hrest _ (by omega) (fun a _ => by dsimp [x0Odd, L₀] at *; omega)]
        exact hframe.savedTape j hj }
  have hsaved : SavedX0 (fun i : Fin d => s.data (2 * i.val)) t := by
    intro j hj
    rw [ht_43, hcp j hj]
    simp
  have heven_eq (idx : Nat) :
      t.data (2 * idx) = s.data (2 * idx) ∧ t.index (2 * idx) = s.index (2 * idx) :=
    ⟨hrest (2 * idx) (two_mul_ne_odd_qp (by decide))
        (fun j _ => two_mul_ne_odd_qp (by omega)),
      hoth (2 * idx) (two_mul_ne_odd_qp (by decide))
        (two_mul_ne_odd_qp (by decide)) (two_mul_ne_odd_qp (by decide))⟩
  refine ⟨t, k, ?_, e, hfr_t, hsaved, heven_eq⟩
  simp only [polyBound, pow_one]; omega

/-- Compile-time exponent for post-subroutine even-bank reset. -/
def clearExp (eLP : Nat) : Nat := max eLP 2

/-- Compile-time coefficient for post-subroutine even-bank reset. -/
def clearCoef (pLP : Program) (cLP eLP : Nat) : Nat :=
  addressBudget pLP + cLP * 3 ^ clearExp eLP + 13

/-- Step-bound polynomial coefficient for `resetEvenBank pLP cLP eLP`. -/
def resetBoundCoef (pLP : Program) (cLP eLP : Nat) : Nat :=
  16 * clearCoef pLP cLP eLP +
    (clearExp eLP + 1) * (2 ^ (clearExp eLP + 1) * 9 + 5) + 12

/-- Every even address `2 * i` with `i ≥ clearCoef pLP cLP eLP * (m + d + 1) ^ clearExp eLP` is
provably zero after simulating any `pLP` trace on a linear system of dimension `(M_dim, d)` with
`M_dim + d + 1 ≤ 3 * (m + d + 1)` and `k_lp ≤ polyBound cLP eLP (M_dim + d)`. -/
theorem even_zero_above_clearBound {pLP : Program} {cLP eLP m d M_dim k_lp : Nat}
    {tape : List K} {trace_lp : Fin (k_lp + 1) → State K}
    (htape : tape.length = M_dim * d + M_dim)
    (hdim : M_dim + d + 1 ≤ 3 * (m + d + 1))
    (htrace : Trace pLP (start [M_dim, d] tape) k_lp trace_lp)
    (hk_lp : k_lp ≤ polyBound cLP eLP (M_dim + d))
    (f : Memory K) {i : Nat}
    (hi : clearCoef pLP cLP eLP * (m + d + 1) ^ clearExp eLP ≤ i) :
    (Call.pack (trace_lp (Fin.last k_lp)).memory f).data (2 * i) = 0 ∧
      (Call.pack (trace_lp (Fin.last k_lp)).memory f).index (2 * i) = 0 := by
  let S := m + d + 1
  let S' := M_dim + d + 1
  let E := clearExp eLP
  let B_init := addressBudget pLP + S' ^ 2 + 2
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS'1 : 1 ≤ S' := by dsimp [S']; omega
  have hSE : 1 ≤ S ^ E := Nat.one_le_pow E S hS1
  have hlen_le : tape.length ≤ B_init := by
    have h1 : M_dim * d + M_dim ≤ S' ^ 2 := by
      calc
        M_dim * d + M_dim ≤ (M_dim + 1) * (d + 1) := by ring_nf; omega
        _ ≤ S' * S' := Nat.mul_le_mul (by dsimp [S']; omega) (by dsimp [S']; omega)
        _ = S' ^ 2 := (sq S').symm
    rw [htape]; dsimp [B_init]; omega
  have hinit_fp : Footprint B_init (start [M_dim, d] tape) :=
    Footprint.initial [M_dim, d] tape hlen_le (by dsimp [B_init]; omega)
      (fun a ha => by
        have haS' : a ≤ S' := by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
          rcases ha with rfl | rfl <;> (dsimp [S']; omega)
        have hS'2 : S' ≤ S' ^ 2 := by simpa using Nat.pow_le_pow_right hS'1 (by decide : 1 ≤ 2)
        dsimp [B_init]; omega)
  have hend_fp : Footprint (B_init + k_lp) (trace_lp (Fin.last k_lp)) :=
    by
      simpa using
        trace_footprint (by dsimp [B_init]; omega : addressBudget pLP ≤ B_init)
          hinit_fp htrace (Fin.last k_lp)
  have hS'2_le : S' ^ 2 ≤ 9 * S ^ E := by
    calc
      S' ^ 2 ≤ (3 * S) ^ 2 := Nat.pow_le_pow_left hdim 2
      _ = 9 * S ^ 2 := by ring
      _ ≤ 9 * S ^ E := Nat.mul_le_mul_left 9 (Nat.pow_le_pow_right hS1 (le_max_right eLP 2))
  have hk_le : k_lp ≤ (cLP * 3 ^ E) * S ^ E := by
    have h1 : S' ^ eLP ≤ (3 * S) ^ E :=
      (Nat.pow_le_pow_left hdim eLP).trans
        (Nat.pow_le_pow_right (by omega : 1 ≤ 3 * S) (le_max_left eLP 2))
    calc
      k_lp ≤ cLP * S' ^ eLP := hk_lp
      _ ≤ cLP * (3 * S) ^ E := Nat.mul_le_mul_left cLP h1
      _ = (cLP * 3 ^ E) * S ^ E := by rw [Nat.mul_pow, Nat.mul_assoc]
  have hbudget_le : addressBudget pLP + 3 ≤ (addressBudget pLP + 3) * S ^ E := by
    simpa using Nat.mul_le_mul_left (addressBudget pLP + 3) hSE
  have hlt_W : B_init + k_lp < clearCoef pLP cLP eLP * S ^ E := by
    have hsum : B_init + k_lp + 1 ≤ clearCoef pLP cLP eLP * S ^ E := by
      calc
        B_init + k_lp + 1 = (addressBudget pLP + 3) + S' ^ 2 + k_lp := by dsimp [B_init]; omega
        _ ≤ (addressBudget pLP + 3) * S ^ E + 9 * S ^ E + (cLP * 3 ^ E) * S ^ E :=
          Nat.add_le_add (Nat.add_le_add hbudget_le hS'2_le) hk_le
        _ ≤ (addressBudget pLP + cLP * 3 ^ E + 13) * S ^ E := by ring_nf; omega
    exact Nat.lt_of_succ_le hsum
  have hlt_i : B_init + k_lp < i := lt_of_lt_of_le hlt_W hi
  refine ⟨?_, ?_⟩
  · rw [Call.data_even]
    exact hend_fp.data_zero i hlt_i
  · rw [Call.index_even]
    change 2 * (trace_lp (Fin.last k_lp)).index i = 0
    simp [hend_fp.index_zero i hlt_i]

/-- Compute `W = clearCoef pLP cLP eLP * (m + d + 1) ^ clearExp eLP` at runtime in odd scratch
register `39` and clear `data[2 * j]` and `index[2 * j]` for all `0 ≤ j < W`. -/
def resetEvenBank (pLP : Program) (cLP eLP : Nat) : Block :=
  .seq (.op (.addrCopy 35 47))
  (.seq (.op (.incr 35 35))
  (.seq (Frame.addrPowConst (clearExp eLP) 37 35 39 5 7)
  (.seq (.op (.addrConst 35 (clearCoef pLP cLP eLP)))
  (.seq (Frame.addrMul 39 35 37 5 7)
    (Frame.clearEvenBank 39)))))

theorem resetEvenBank_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (pLP : Program) (cLP eLP : Nat)
    (hP0 : P 0) (s : Memory K) (hframe : QPFrameState A b G c P s)
    (hfar_zero : ∀ i, clearCoef pLP cLP eLP * (m + d + 1) ^ clearExp eLP ≤ i →
      s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound (resetBoundCoef pLP cLP eLP) (clearExp eLP + 1) (m + d) ∧
      Block.Eval (Memory.AllData P) (resetEvenBank pLP cLP eLP) s k t ∧
      QPFrameState A b G c P t ∧
      (∀ i, t.data (2 * i) = 0 ∧ t.index (2 * i) = 0) ∧
      (∀ j, 2 * j + 1 ≠ 3 → t.data (2 * j + 1) = s.data (2 * j + 1)) ∧
      t.index 43 = s.index 43 := by
  let S := m + d + 1
  let E := clearExp eLP
  let C := clearCoef pLP cLP eLP
  obtain ⟨m1, e1, hd1, hi35_1, hoth1⟩ := step_addrCopy_qp 35 47 s hframe.allData
  rw [hframe.idxDM] at hi35_1
  obtain ⟨m2, e2, hd2, hi35_2, hoth2⟩ := step_incr_qp 35 35 m1 e1.safe_end
  have hS_eq : (d + m) + 1 = S := by dsimp [S]; omega
  rw [hi35_1, hS_eq] at hi35_2
  obtain ⟨m3, k3, hk3, e3, hd3, hi37_3, hoth3⟩ :=
    Frame.addrPowConst_correct E (dst := 37) (base := 35) (acc := 39) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hi35_2] at hk3 hi37_3
  obtain ⟨m4, e4, hd4, hi35_4, hoth4⟩ := step_addrConst_qp 35 C m3 e3.safe_end
  have hm4_37 : m4.index 37 = S ^ E := (hoth4 37 (by decide)).trans hi37_3
  obtain ⟨m5, k5, hk5, e5, hd5, hi39_5, hoth5⟩ :=
    Frame.addrMul_correct (dst := 39) (a := 35) (b := 37) (tmp1 := 5) (tmp2 := 7)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) m4 e4.safe_end
  rw [hi35_4, hm4_37] at hk5 hi39_5
  obtain ⟨t, k6, hk6, e6, hd3_t, hi3_t, heven_lt, heven_ge, hoddD_t, hoddI_t⟩ :=
    Frame.clearEvenBank_correct (countReg := 39)
      (by decide) (by decide) (by decide) (by decide) m5 hP0 e5.safe_end
  rw [hi39_5] at hk6 heven_lt heven_ge
  have hm5_data : m5.data = s.data := hd5.trans (hd4.trans (hd3.trans (hd2.trans hd1)))
  have hkeepI (r : Nat) (hodd : r % 2 = 1) (hr3 : r ≠ 3) (hr5 : r ≠ 5) (hr7 : r ≠ 7)
      (hr35 : r ≠ 35) (hr37 : r ≠ 37) (hr39 : r ≠ 39) : t.index r = s.index r := by
    rw [hoddI_t r hodd hr3 hr5 hr7, hoth5 r hr39 hr5 hr7, hoth4 r hr35,
      hoth3 r hr37 hr39 hr5 hr7, hoth2 r hr35, hoth1 r hr35]
  have ht_oddD_no3 (j : Nat) (hj3 : 2 * j + 1 ≠ 3) : t.data (2 * j + 1) = s.data (2 * j + 1) :=
    (hoddD_t j hj3).trans (congrFun hm5_data (2 * j + 1))
  have hfr_t : QPFrameState A b G c P t :=
    QPFrameState.preserve_scratch hframe e6.safe_end
      (fun idx hodd _ _ => by
        by_cases h3 : idx = 3
        · subst h3; exact hd3_t.trans hframe.dataZero3.symm
        · have hdecomp : 2 * (idx / 2) + 1 = idx := by omega
          rw [← hdecomp] at h3 ⊢
          exact ht_oddD_no3 (idx / 2) h3)
      (fun r hodd hr5 hr7 _ _ _ hr35 hr37 hr39 _ => by
        by_cases hr3 : r = 3
        · subst hr3; exact hi3_t.trans hframe.indexZero3.symm
        · exact hkeepI r hodd hr3 hr5 hr7 hr35 hr37 hr39)
  have heven_all (i : Nat) : t.data (2 * i) = 0 ∧ t.index (2 * i) = 0 := by
    by_cases hlt : i < C * S ^ E
    · exact heven_lt i hlt
    · obtain ⟨hd_eq, hi_eq⟩ := heven_ge i (Nat.le_of_not_lt hlt)
      obtain ⟨hfd, hfi⟩ := hfar_zero i (Nat.le_of_not_lt hlt)
      refine ⟨?_, ?_⟩
      · rw [hd_eq, hm5_data, hfd]
      · rw [hi_eq, hoth5 (2 * i) (by omega) (by omega) (by omega), hoth4 (2 * i) (by omega),
          hoth3 (2 * i) (by omega) (by omega) (by omega) (by omega),
          hoth2 (2 * i) (by omega), hoth1 (2 * i) (by omega), hfi]
  refine ⟨t, 1 + (1 + (k3 + (1 + (k5 + k6)))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))), hfr_t, heven_all, ht_oddD_no3,
    hkeepI 43 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)⟩
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE1 : 1 ≤ S ^ E := Nat.one_le_pow E S hS1
  have hSE_succ : S ^ E ≤ S ^ (E + 1) := Nat.pow_le_pow_right hS1 (Nat.le_succ E)
  have hSE1_pos : 1 ≤ S ^ (E + 1) := Nat.one_le_pow (E + 1) S hS1
  have hpow_S1 : (S + 1) ^ (E + 1) ≤ 2 ^ (E + 1) * S ^ (E + 1) := by
    calc
      (S + 1) ^ (E + 1) ≤ (2 * S) ^ (E + 1) := Nat.pow_le_pow_left (by omega) (E + 1)
      _ = 2 ^ (E + 1) * S ^ (E + 1) := Nat.mul_pow 2 S (E + 1)
  have hk3_bound : k3 ≤ ((E + 1) * (2 ^ (E + 1) * 9 + 5)) * S ^ (E + 1) := by
    have hinner : (S + 1) ^ (E + 1) * 9 + 5 ≤ (2 ^ (E + 1) * 9 + 5) * S ^ (E + 1) := by
      calc
        (S + 1) ^ (E + 1) * 9 + 5
          ≤ (2 ^ (E + 1) * S ^ (E + 1)) * 9 + 5 * S ^ (E + 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right 9 hpow_S1) (by omega)
        _ = (2 ^ (E + 1) * 9 + 5) * S ^ (E + 1) := by ring
    calc
      k3 ≤ (E + 1) * ((S + 1) ^ (E + 1) * 9 + 5) := hk3
      _ ≤ (E + 1) * ((2 ^ (E + 1) * 9 + 5) * S ^ (E + 1)) := Nat.mul_le_mul_left (E + 1) hinner
      _ = ((E + 1) * (2 ^ (E + 1) * 9 + 5)) * S ^ (E + 1) := (Nat.mul_assoc _ _ _).symm
  have hk5_bound : k5 ≤ (9 * C + 3) * S ^ (E + 1) := by
    have hfac : S ^ E * 4 + 5 ≤ 9 * S ^ E := by omega
    calc
      k5 ≤ C * (S ^ E * 4 + 5) + 3 := hk5
      _ ≤ C * (9 * S ^ E) + 3 * S ^ E := Nat.add_le_add (Nat.mul_le_mul_left C hfac) (by omega)
      _ = (9 * C + 3) * S ^ E := by ring
      _ ≤ (9 * C + 3) * S ^ (E + 1) := Nat.mul_le_mul_left _ hSE_succ
  have hk6_bound : k6 ≤ (7 * C + 5) * S ^ (E + 1) := by
    calc
      k6 ≤ (C * S ^ E) * 7 + 5 := hk6
      _ ≤ (7 * C) * S ^ E + 5 * S ^ E := by
        refine Nat.add_le_add ?_ (by omega)
        rw [Nat.mul_comm (C * S ^ E) 7, ← Nat.mul_assoc]
      _ = (7 * C + 5) * S ^ E := by ring
      _ ≤ (7 * C + 5) * S ^ (E + 1) := Nat.mul_le_mul_left _ hSE_succ
  change 1 + (1 + (k3 + (1 + (k5 + k6)))) ≤ resetBoundCoef pLP cLP eLP * S ^ (E + 1)
  unfold resetBoundCoef
  change 1 + (1 + (k3 + (1 + (k5 + k6)))) ≤
    (16 * C + (E + 1) * (2 ^ (E + 1) * 9 + 5) + 12) * S ^ (E + 1)
  have hconst : 3 ≤ 4 * S ^ (E + 1) := by omega
  calc
    1 + (1 + (k3 + (1 + (k5 + k6)))) = k3 + k5 + k6 + 3 := by omega
    _ ≤ ((E + 1) * (2 ^ (E + 1) * 9 + 5)) * S ^ (E + 1) + (9 * C + 3) * S ^ (E + 1) +
        (7 * C + 5) * S ^ (E + 1) + 4 * S ^ (E + 1) :=
      Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hk3_bound hk5_bound) hk6_bound) hconst
    _ = (16 * C + (E + 1) * (2 ^ (E + 1) * 9 + 5) + 12) * S ^ (E + 1) := by ring

omit [Field K] [LinearOrder K] [IsStrictOrderedRing K] in
theorem SavedX0.of_odd_preserve {m d : Nat} {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c x₀ : Fin d → K} {P Q : K → Prop} {s t : Memory K}
    [Field K] (hs : QPFrameState A b G c P s) (ht : QPFrameState A b G c Q t)
    (hx0 : SavedX0 x₀ s)
    (hd : ∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → t.data idx = s.data idx) :
    SavedX0 x₀ t := by
  intro j hj
  rw [ht.idxX0Odd]
  have hs43 : s.index 43 =
      (2 * (m * d + m + d * d + d) + 11) + 2 * (m * d + m + d * d + d) + 10 := hs.idxX0Odd
  have hx := hx0 j hj
  rw [hs43] at hx
  rw [hd _ (by omega) (by omega) (by omega) (by omega), hx]

/-- Sub-block 1 of `assembleRecessionLP`: copy `matrixEntries A` (`m * d` entries) and
`matrixEntries G` (`d * d` entries) into `even[0 .. m * d + d * d - 1]`. -/
def assembleRecessionAG : Block :=
  .seq (Frame.copyStrided2 25 3 15 false)
  (.seq (Frame.addrDouble 39 17 5)
  (.seq (Frame.addrAdd 39 25 5)
  (.seq (Frame.addrDouble 49 15 5)
    (Frame.copyStrided2 39 49 19 false))))

private theorem assembleRecessionAG_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (s : Memory K) (hframe : QPFrameState A b G c P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 150 2 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleRecessionAG s k t ∧
      QPFrameState A b G c P t ∧
      t.index 39 = (2 * (m * d + m + d * d + d) + 11) + 2 * (m * d + m) ∧
      t.index 49 = 2 * (m * d) ∧
      (∀ idx, t.index (2 * idx) = 0) ∧
      (∀ idx < m * d, t.data (2 * idx) = ((qpInput A b G c)[idx]?).getD 0) ∧
      (∀ u < d * d,
        t.data (2 * (m * d + u)) = ((qpInput A b G c)[(m * d + m) + u]?).getD 0) ∧
      (∀ idx, m * d + d * d ≤ idx → t.data (2 * idx) = 0) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → t.data idx = s.data idx) := by
  let L₀ := m * d + m + d * d + d
  let Bodd := 2 * L₀ + 11
  obtain ⟨m1, k1, hk1, e1, hcp1, hrest1, hoth1⟩ :=
    Frame.copyStrided2_correct (srcReg := 25) (dstReg := 3) (countReg := 15) (negate := false)
      (by decide) (by decide) (by decide) s
      (by rw [hframe.idxBaseOdd, hframe.indexZero3]; omega)
      (fun a _ => by rw [hframe.idxBaseOdd]; omega)
      (fun a _ => by rw [hframe.indexZero3]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) hframe.allData
  rw [hframe.idxMD] at hk1
  rw [hframe.idxBaseOdd, hframe.indexZero3, hframe.idxMD] at hcp1
  rw [hframe.indexZero3, hframe.idxMD] at hrest1
  have hm1_17 : m1.index 17 = m * d + m :=
    (hoth1 17 (by decide) (by decide) (by decide)).trans hframe.idxLP
  obtain ⟨m2, k2, hk2, e2, hd2, hi39_2, hoth2⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 17) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hm1_17] at hk2 hi39_2
  have hm2_25 : m2.index 25 = Bodd :=
    (hoth2 25 (by decide) (by decide)).trans
      ((hoth1 25 (by decide) (by decide) (by decide)).trans hframe.idxBaseOdd)
  obtain ⟨m3, k3, hk3, e3, hd3, hi39_3, hoth3⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 25) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_25] at hk3
  rw [hi39_2, hm2_25, Nat.add_comm _ Bodd] at hi39_3
  have hm3_15 : m3.index 15 = m * d :=
    (hoth3 15 (by decide) (by decide)).trans
      ((hoth2 15 (by decide) (by decide)).trans
        ((hoth1 15 (by decide) (by decide) (by decide)).trans hframe.idxMD))
  obtain ⟨m4, k4, hk4, e4, hd4, hi49_4, hoth4⟩ :=
    Frame.addrDouble_correct (dst := 49) (src := 15) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hm3_15] at hk4 hi49_4
  have hm4_39 : m4.index 39 = Bodd + 2 * (m * d + m) :=
    (hoth4 39 (by decide) (by decide)).trans hi39_3
  have hm4_19 : m4.index 19 = d * d :=
    (hoth4 19 (by decide) (by decide)).trans
      ((hoth3 19 (by decide) (by decide)).trans
        ((hoth2 19 (by decide) (by decide)).trans
          ((hoth1 19 (by decide) (by decide) (by decide)).trans hframe.idxDD)))
  have hm4_data : m4.data = m1.data := hd4.trans (hd3.trans hd2)
  obtain ⟨t, k5, hk5, e5, hcp5, hrest5, hoth5⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := 49) (countReg := 19) (negate := false)
      (by decide) (by decide) (by decide) m4
      (by rw [hm4_39, hi49_4]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hm4_39]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hi49_4]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e4.safe_end
  rw [hm4_19] at hk5
  rw [hm4_39, hi49_4, hm4_19] at hcp5
  rw [hi49_4, hm4_19] at hrest5
  have hkeepI (r : Nat) (hr5 : r ≠ 5) (hr7 : r ≠ 7) (hr9 : r ≠ 9) (hr39 : r ≠ 39) (hr49 : r ≠ 49) :
      t.index r = s.index r := by
    rw [hoth5 r hr5 hr7 hr9, hoth4 r hr49 hr5, hoth3 r hr39 hr5, hoth2 r hr39 hr5,
      hoth1 r hr5 hr7 hr9]
  have ht_oddD (idx : Nat) (hodd : idx % 2 = 1) (h1 : idx ≠ 1) (_h5 : idx ≠ 5) :
      t.data idx = s.data idx := by
    rw [hrest5 idx h1 (fun j _ => odd_ne_even_sum2_qp hodd), hm4_data,
      hrest1 idx h1 (fun j _ => by simp; exact odd_ne_two_mul_qp hodd)]
  have hfr_t : QPFrameState A b G c P t :=
    QPFrameState.preserve_scratch hframe e5.safe_end ht_oddD
      (fun r _ hr5 hr7 hr9 _ _ _ _ hr39 hr49 => hkeepI r hr5 hr7 hr9 hr39 hr49)
  refine ⟨t, k1 + (k2 + (k3 + (k4 + k5))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq e5))), hfr_t,
    (hoth5 39 (by decide) (by decide) (by decide)).trans hm4_39,
    (hoth5 49 (by decide) (by decide) (by decide)).trans hi49_4,
    fun idx => (hkeepI (2 * idx) (by omega) (by omega) (by omega) (by omega) (by omega)).trans
      (heven idx).2,
    ?_, ?_, ?_, fun idx hodd h1 _ h5 => ht_oddD idx hodd h1 h5⟩
  · let S := m + d + 1
    have hS1 : 1 ≤ S := by dsimp [S]; omega
    have hS1_2 : S ≤ S ^ 2 := by simpa using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2)
    have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
    have hL0 : L₀ ≤ 2 * S ^ 2 := L0_le_2S2_qp m d
    have hmd_L0 : m * d ≤ L₀ := by dsimp [L₀]; omega
    have hlp_L0 : m * d + m ≤ L₀ := by dsimp [L₀]; omega
    have hdd_L0 : d * d ≤ L₀ := by dsimp [L₀]; omega
    have hBodd_eq : Bodd = 2 * L₀ + 11 := rfl
    change k1 + (k2 + (k3 + (k4 + k5))) ≤ 150 * S ^ 2
    dsimp only [S] at *
    linarith only [hk1, hk2, hk3, hk4, hk5, hL0, hmd_L0, hlp_L0, hdd_L0, hBodd_eq, hS1_2, hS2]
  · intro idx hidx
    rw [hrest5 (2 * idx) (two_mul_ne_odd_qp (by decide)) (fun j _ => even_lt_base_ne_qp hidx),
      hm4_data, show 2 * idx = 0 + 2 * idx by omega, hcp1 idx hidx]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact hframe.savedTape idx (by omega)
  · intro u hu
    rw [Nat.mul_add, hcp5 u hu]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hm4_data,
      hrest1 _ bodd_even_ne_one_qp
        (fun j _ => by simp; exact odd_ne_two_mul_qp bodd_even_mod_two_qp),
      show Bodd + 2 * (m * d + m) + 2 * u = Bodd + 2 * ((m * d + m) + u) by omega]
    exact hframe.savedTape ((m * d + m) + u) (by omega)
  · intro idx hidx
    rw [hrest5 (2 * idx) (two_mul_ne_odd_qp (by decide))
        (fun j hj => even_gt_end_ne_qp (idx := idx) (base := m * d) (cnt := d * d) hj hidx),
      hm4_data,
      hrest1 (2 * idx) (two_mul_ne_odd_qp (by decide))
        (fun j hj => by
          have := even_gt_end_ne_qp (idx := idx) (base := 0) (cnt := m * d) hj (by omega)
          simpa using this),
      (heven idx).1]

/-- Sub-block 2 of `assembleRecessionLP`: copy `-matrixEntries G` (`d * d` entries) and `List.ofFn c`
(`d` entries) into `even[m * d + d * d .. (((m + d) + d) + 1) * d - 1]`. -/
def assembleRecessionNegGC : Block :=
  .seq (Frame.addrDouble 35 19 5)
  (.seq (Frame.addrAdd 49 35 5)
  (.seq (Frame.copyStrided2 39 49 19 true)
  (.seq (Frame.addrAdd 49 35 5)
  (.seq (Frame.addrDouble 39 21 5)
  (.seq (Frame.addrAdd 39 25 5)
    (Frame.copyStrided2 39 49 13 false))))))

private theorem assembleRecessionNegGC_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (hPneg : ∀ x, P x → P (-x)) (s : Memory K)
    (hframe : QPFrameState A b G c P s)
    (hi39 : s.index 39 = (2 * (m * d + m + d * d + d) + 11) + 2 * (m * d + m))
    (hi49 : s.index 49 = 2 * (m * d))
    (hevenI : ∀ idx, s.index (2 * idx) = 0)
    (htail0 : ∀ idx, m * d + d * d ≤ idx → s.data (2 * idx) = 0) :
    ∃ t k, k ≤ polyBound 180 2 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleRecessionNegGC s k t ∧
      QPFrameState A b G c P t ∧
      t.index 49 = 2 * (m * d) + 2 * (d * d) + 2 * (d * d) ∧
      (∀ idx, t.index (2 * idx) = 0) ∧
      (∀ idx < m * d + d * d, t.data (2 * idx) = s.data (2 * idx)) ∧
      (∀ u < d * d,
        t.data (2 * (m * d + d * d + u)) = -(((qpInput A b G c)[(m * d + m) + u]?).getD 0)) ∧
      (∀ j < d,
        t.data (2 * (m * d + d * d + d * d + j)) =
          ((qpInput A b G c)[(m * d + m + d * d) + j]?).getD 0) ∧
      (∀ idx, m * d + d * d + d * d + d ≤ idx → t.data (2 * idx) = 0) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → t.data idx = s.data idx) := by
  let L₀ := m * d + m + d * d + d
  let Bodd := 2 * L₀ + 11
  obtain ⟨m1, k1, hk1, e1, hd1, hi35_1, hoth1⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 19) (tmp := 5)
      (by decide) (by decide) (by decide) s hframe.allData
  rw [hframe.idxDD] at hk1 hi35_1
  have hm1_49 : m1.index 49 = 2 * (m * d) := (hoth1 49 (by decide) (by decide)).trans hi49
  obtain ⟨m2, k2, hk2, e2, hd2, hi49_2, hoth2⟩ :=
    Frame.addrAdd_correct (dst := 49) (addend := 35) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hi35_1] at hk2
  rw [hm1_49, hi35_1] at hi49_2
  have hm2_39 : m2.index 39 = Bodd + 2 * (m * d + m) :=
    (hoth2 39 (by decide) (by decide)).trans ((hoth1 39 (by decide) (by decide)).trans hi39)
  have hm2_19 : m2.index 19 = d * d :=
    (hoth2 19 (by decide) (by decide)).trans ((hoth1 19 (by decide) (by decide)).trans hframe.idxDD)
  have hm2_data : m2.data = s.data := hd2.trans hd1
  have hm2_d3 : m2.data 3 = 0 := by rw [hm2_data, hframe.dataZero3]
  obtain ⟨m3, k3, hk3, e3, hcp3, hrest3, hoth3⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := 49) (countReg := 19) (negate := true)
      (by decide) (by decide) (by decide) m2
      (by rw [hm2_39, hi49_2]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hm2_39]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hi49_2]; omega)
      (fun _ => hm2_d3) (fun _ => hPneg) e2.safe_end
  rw [hm2_19] at hk3
  rw [hm2_39, hi49_2, hm2_19] at hcp3
  rw [hi49_2, hm2_19] at hrest3
  have hm3_35 : m3.index 35 = 2 * (d * d) :=
    (hoth3 35 (by decide) (by decide) (by decide)).trans
      ((hoth2 35 (by decide) (by decide)).trans hi35_1)
  have hm3_49 : m3.index 49 = 2 * (m * d) + 2 * (d * d) :=
    (hoth3 49 (by decide) (by decide) (by decide)).trans hi49_2
  obtain ⟨m4, k4, hk4, e4, hd4, hi49_4, hoth4⟩ :=
    Frame.addrAdd_correct (dst := 49) (addend := 35) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hm3_35] at hk4
  rw [hm3_49, hm3_35] at hi49_4
  have hm4_21 : m4.index 21 = m * d + m + d * d := by
    rw [hoth4 21 (by decide) (by decide), hoth3 21 (by decide) (by decide) (by decide),
      hoth2 21 (by decide) (by decide), hoth1 21 (by decide) (by decide), hframe.idxOffC]
  obtain ⟨m5, k5, hk5, e5, hd5, hi39_5, hoth5⟩ :=
    Frame.addrDouble_correct (dst := 39) (src := 21) (tmp := 5)
      (by decide) (by decide) (by decide) m4 e4.safe_end
  rw [hm4_21] at hk5 hi39_5
  have hm5_25 : m5.index 25 = Bodd := by
    rw [hoth5 25 (by decide) (by decide), hoth4 25 (by decide) (by decide),
      hoth3 25 (by decide) (by decide) (by decide), hoth2 25 (by decide) (by decide),
      hoth1 25 (by decide) (by decide), hframe.idxBaseOdd]
  obtain ⟨m6, k6, hk6, e6, hd6, hi39_6, hoth6⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 25) (tmp := 5)
      (by decide) (by decide) (by decide) m5 e5.safe_end
  rw [hm5_25] at hk6
  rw [hi39_5, hm5_25, Nat.add_comm _ Bodd] at hi39_6
  have hm6_49 : m6.index 49 = 2 * (m * d) + 2 * (d * d) + 2 * (d * d) :=
    (hoth6 49 (by decide) (by decide)).trans
      ((hoth5 49 (by decide) (by decide)).trans hi49_4)
  have hm6_13 : m6.index 13 = d := by
    rw [hoth6 13 (by decide) (by decide), hoth5 13 (by decide) (by decide),
      hoth4 13 (by decide) (by decide), hoth3 13 (by decide) (by decide) (by decide),
      hoth2 13 (by decide) (by decide), hoth1 13 (by decide) (by decide), hframe.idxD]
  have hm6_data : m6.data = m3.data := hd6.trans (hd5.trans hd4)
  obtain ⟨t, k7, hk7, e7, hcp7, hrest7, hoth7⟩ :=
    Frame.copyStrided2_correct (srcReg := 39) (dstReg := 49) (countReg := 13) (negate := false)
      (by decide) (by decide) (by decide) m6
      (by rw [hi39_6, hm6_49]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hi39_6]; dsimp [Bodd]; omega)
      (fun a _ => by rw [hm6_49]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e6.safe_end
  rw [hm6_13] at hk7
  rw [hi39_6, hm6_49, hm6_13] at hcp7
  rw [hm6_49, hm6_13] at hrest7
  have hkeepI (r : Nat) (hr5 : r ≠ 5) (hr7 : r ≠ 7) (hr9 : r ≠ 9) (hr35 : r ≠ 35)
      (hr39 : r ≠ 39) (hr49 : r ≠ 49) : t.index r = s.index r := by
    rw [hoth7 r hr5 hr7 hr9, hoth6 r hr39 hr5, hoth5 r hr39 hr5, hoth4 r hr49 hr5,
      hoth3 r hr5 hr7 hr9, hoth2 r hr49 hr5, hoth1 r hr35 hr5]
  have ht_oddD (idx : Nat) (hodd : idx % 2 = 1) (h1 : idx ≠ 1) (_h5 : idx ≠ 5) :
      t.data idx = s.data idx := by
    rw [hrest7 idx h1 (fun j _ => odd_ne_even_sum4_qp hodd), hm6_data,
      hrest3 idx h1 (fun j _ => odd_ne_even_sum3_qp hodd), hm2_data]
  have hfr_t : QPFrameState A b G c P t :=
    QPFrameState.preserve_scratch hframe e7.safe_end ht_oddD
      (fun r _ hr5 hr7 hr9 _ _ hr35 _ hr39 hr49 => hkeepI r hr5 hr7 hr9 hr35 hr39 hr49)
  refine ⟨t, k1 + (k2 + (k3 + (k4 + (k5 + (k6 + k7))))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7))))), hfr_t,
    (hoth7 49 (by decide) (by decide) (by decide)).trans hm6_49,
    fun idx => (hkeepI (2 * idx) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega)).trans (hevenI idx),
    ?_, ?_, ?_, ?_, fun idx hodd h1 _ h5 => ht_oddD idx hodd h1 h5⟩
  · let S := m + d + 1
    have hS1 : 1 ≤ S := by dsimp [S]; omega
    have hS1_2 : S ≤ S ^ 2 := by simpa using Nat.pow_le_pow_right hS1 (by decide : 1 ≤ 2)
    have hS2 : 1 ≤ S ^ 2 := Nat.one_le_pow 2 S hS1
    have hL0 : L₀ ≤ 2 * S ^ 2 := L0_le_2S2_qp m d
    have hdd_L0 : d * d ≤ L₀ := by dsimp [L₀]; omega
    have hoff_L0 : m * d + m + d * d ≤ L₀ := by dsimp [L₀]; omega
    have hdS : d ≤ S := by dsimp [S]; omega
    have hBodd_eq : Bodd = 2 * L₀ + 11 := rfl
    change k1 + (k2 + (k3 + (k4 + (k5 + (k6 + k7))))) ≤ 180 * S ^ 2
    dsimp only [S] at *
    linarith only [hk1, hk2, hk3, hk4, hk5, hk6, hk7, hL0, hdd_L0, hoff_L0, hdS, hBodd_eq,
      hS1_2, hS2]
  · intro idx hidx
    rw [hrest7 (2 * idx) (two_mul_ne_odd_qp (by decide))
        (fun j _ => by
          have := even_lt_base_ne_qp (off := 2 * (d * d) + 2 * j) hidx
          simpa only [Nat.mul_add, Nat.add_assoc] using this),
      hm6_data,
      hrest3 (2 * idx) (two_mul_ne_odd_qp (by decide))
        (fun j _ => by
          have := even_lt_base_ne_qp (off := 2 * j) hidx
          simpa only [Nat.mul_add, Nat.add_assoc] using this),
      hm2_data]
  · intro u hu
    have hlt : m * d + d * d + u < m * d + d * d + d * d :=
      Nat.add_lt_add_left hu (m * d + d * d)
    rw [hrest7 (2 * (m * d + d * d + u)) (two_mul_ne_odd_qp (by decide))
        (fun j _ => by
          have := even_lt_base_ne_qp (off := 2 * j) hlt
          simpa only [Nat.mul_add, Nat.add_assoc] using this),
      hm6_data,
      show 2 * (m * d + d * d + u) = (2 * (m * d) + 2 * (d * d)) + 2 * u by omega,
      hcp3 u hu]
    simp only [↓reduceIte]
    rw [hm2_data,
      show Bodd + 2 * (m * d + m) + 2 * u = Bodd + 2 * ((m * d + m) + u) by omega,
      hframe.savedTape ((m * d + m) + u) (by omega)]
    rfl
  · intro j hj
    rw [show 2 * (m * d + d * d + d * d + j) =
        (2 * (m * d) + 2 * (d * d) + 2 * (d * d)) + 2 * j by omega,
      hcp7 j hj]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hm6_data,
      hrest3 _ bodd_even_ne_one_qp (fun _ _ => odd_ne_even_sum3_qp bodd_even_mod_two_qp),
      hm2_data,
      show Bodd + 2 * (m * d + m + d * d) + 2 * j =
        Bodd + 2 * ((m * d + m + d * d) + j) by omega,
      hframe.savedTape ((m * d + m + d * d) + j) (by omega)]
    rfl
  · intro idx hidx
    rw [hrest7 (2 * idx) (two_mul_ne_odd_qp (by decide))
        (fun j hj => by
          have := even_gt_end_ne_qp (idx := idx) (base := m * d + d * d + d * d) (cnt := d)
            hj hidx
          simpa only [Nat.mul_add, Nat.add_assoc] using this),
      hm6_data,
      hrest3 (2 * idx) (two_mul_ne_odd_qp (by decide))
        (fun j hj => by
          have := even_gt_end_ne_qp (idx := idx) (base := m * d + d * d) (cnt := d * d)
            hj (by omega)
          simpa only [Nat.mul_add, Nat.add_assoc] using this),
      hm2_data, htail0 idx (by omega)]

/-- Sub-block 3 of `assembleRecessionLP`: write `-1` at the final RHS entry
`even[m_rec * d + ((m + d) + d)]` and set `index[0] = 2 * m_rec` and `index[2] = 2 * d`. -/
def assembleRecessionRHSAndDims : Block :=
  .seq (Frame.addrDouble 35 13 5)
  (.seq (Frame.addrAdd 49 35 5)
  (.seq (Frame.addrDouble 35 27 5)
  (.seq (Frame.addrAdd 49 35 5)
  (.seq (.op (.const 1 (-1)))
  (.seq (.op (.store 49 1))
  (.seq (Frame.addrDouble 0 27 5)
  (.seq (.op (.incr 0 0))
  (.seq (.op (.incr 0 0))
    (Frame.addrDouble 2 13 5)))))))))

private theorem assembleRecessionRHSAndDims_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c : Fin d → K}
    (hPm1 : P (-1)) (s : Memory K) (hframe : QPFrameState A b G c P s)
    (hi49 : s.index 49 = 2 * (m * d) + 2 * (d * d) + 2 * (d * d))
    (hevenI : ∀ idx, s.index (2 * idx) = 0)
    (htail0 : ∀ idx, m * d + d * d + d * d + d ≤ idx → s.data (2 * idx) = 0) :
    ∃ t k, k ≤ polyBound 80 1 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleRecessionRHSAndDims s k t ∧
      QPFrameState A b G c P t ∧
      t.index 0 = 2 * (((m + d) + d) + 1) ∧
      t.index 2 = 2 * d ∧
      (∀ j, 2 ≤ j → t.index (2 * j) = 0) ∧
      (∀ idx < m * d + d * d + d * d + d, t.data (2 * idx) = s.data (2 * idx)) ∧
      (∀ r < (m + d) + d, t.data (2 * ((((m + d) + d) + 1) * d + r)) = 0) ∧
      t.data (2 * ((((m + d) + d) + 1) * d + ((m + d) + d))) = -1 ∧
      (∀ idx, (((m + d) + d) + 1) * d + (((m + d) + d) + 1) ≤ idx → t.data (2 * idx) = 0) ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → t.data idx = s.data idx) := by
  let N := d + (d + m)
  let m_rec := ((m + d) + d) + 1
  have hmrec_d : m * d + d * d + d * d + d = m_rec * d := by dsimp [m_rec]; ring
  have hN_eq : N = (m + d) + d := by dsimp [N]; omega
  obtain ⟨m1, k1, hk1, e1, hd1, hi35_1, hoth1⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) s hframe.allData
  rw [hframe.idxD] at hk1 hi35_1
  have hm1_49 : m1.index 49 = 2 * (m * d) + 2 * (d * d) + 2 * (d * d) :=
    (hoth1 49 (by decide) (by decide)).trans hi49
  obtain ⟨m2, k2, hk2, e2, hd2, hi49_2, hoth2⟩ :=
    Frame.addrAdd_correct (dst := 49) (addend := 35) (tmp := 5)
      (by decide) (by decide) (by decide) m1 e1.safe_end
  rw [hi35_1] at hk2
  rw [hm1_49, hi35_1] at hi49_2
  have hm2_27 : m2.index 27 = N :=
    (hoth2 27 (by decide) (by decide)).trans ((hoth1 27 (by decide) (by decide)).trans hframe.idxN)
  obtain ⟨m3, k3, hk3, e3, hd3, hi35_3, hoth3⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 27) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_27] at hk3 hi35_3
  have hm3_49 : m3.index 49 = 2 * (m * d) + 2 * (d * d) + 2 * (d * d) + 2 * d :=
    (hoth3 49 (by decide) (by decide)).trans hi49_2
  obtain ⟨m4, k4, hk4, e4, hd4, hi49_4, hoth4⟩ :=
    Frame.addrAdd_correct (dst := 49) (addend := 35) (tmp := 5)
      (by decide) (by decide) (by decide) m3 e3.safe_end
  rw [hi35_3] at hk4
  have hlast_pos :
      2 * (m * d) + 2 * (d * d) + 2 * (d * d) + 2 * d + 2 * N =
        2 * (m_rec * d + ((m + d) + d)) := by
    rw [hN_eq]; dsimp [m_rec]; ring
  rw [hm3_49, hi35_3, hlast_pos] at hi49_4
  have hm4_data : m4.data = s.data := hd4.trans (hd3.trans (hd2.trans hd1))
  obtain ⟨m5, e5, hd5, hi_m5⟩ := step_const_qp 1 (-1) m4 e4.safe_end (by simpa using hPm1)
  simp only [Rat.cast_neg, Rat.cast_one] at hd5
  have hm5_49 : m5.index 49 = 2 * (m_rec * d + ((m + d) + d)) := by rw [hi_m5, hi49_4]
  have hm5_d1 : m5.data 1 = -1 := by rw [hd5, Function.update_self]
  obtain ⟨m6, e6, hd6, hi_m6⟩ := step_store_qp 49 1 m5 e5.safe_end
  rw [hm5_49, hm5_d1] at hd6
  have hm6_27 : m6.index 27 = N := by
    rw [hi_m6, hi_m5, hoth4 27 (by decide) (by decide), hoth3 27 (by decide) (by decide), hm2_27]
  obtain ⟨m7, k7, hk7, e7, hd7, hi0_7, hoth7⟩ :=
    Frame.addrDouble_correct (dst := 0) (src := 27) (tmp := 5)
      (by decide) (by decide) (by decide) m6 e6.safe_end
  rw [hm6_27] at hk7 hi0_7
  obtain ⟨m8, e8, hd8, hi0_8, hoth8⟩ := step_incr_qp 0 0 m7 e7.safe_end
  rw [hi0_7] at hi0_8
  obtain ⟨m9, e9, hd9, hi0_9, hoth9⟩ := step_incr_qp 0 0 m8 e8.safe_end
  have h2mrec : (2 * N + 1) + 1 = 2 * m_rec := by rw [hN_eq]; dsimp [m_rec]; omega
  rw [hi0_8, h2mrec] at hi0_9
  have hm9_13 : m9.index 13 = d := by
    rw [hoth9 13 (by decide), hoth8 13 (by decide), hoth7 13 (by decide) (by decide),
      hi_m6, hi_m5, hoth4 13 (by decide) (by decide), hoth3 13 (by decide) (by decide),
      hoth2 13 (by decide) (by decide), hoth1 13 (by decide) (by decide), hframe.idxD]
  obtain ⟨t, k10, hk10, e10, hd10, hi2_10, hoth10⟩ :=
    Frame.addrDouble_correct (dst := 2) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) m9 e9.safe_end
  rw [hm9_13] at hk10 hi2_10
  have ht_data : t.data = m6.data := hd10.trans (hd9.trans (hd8.trans hd7))
  have hkeepI (r : Nat) (hr0 : r ≠ 0) (hr2 : r ≠ 2) (hr5 : r ≠ 5) (hr35 : r ≠ 35)
      (hr49 : r ≠ 49) : t.index r = s.index r := by
    rw [hoth10 r hr2 hr5, hoth9 r hr0, hoth8 r hr0, hoth7 r hr0 hr5, hi_m6, hi_m5,
      hoth4 r hr49 hr5, hoth3 r hr35 hr5, hoth2 r hr49 hr5, hoth1 r hr35 hr5]
  have ht_oddD (idx : Nat) (hodd : idx % 2 = 1) (h1 : idx ≠ 1) (_h5 : idx ≠ 5) :
      t.data idx = s.data idx := by
    rw [ht_data, hd6, Function.update_of_ne (odd_ne_two_mul_qp hodd),
      hd5, Function.update_of_ne h1, hm4_data]
  have hfr_t : QPFrameState A b G c P t :=
    QPFrameState.preserve_scratch hframe e10.safe_end ht_oddD
      (fun r hodd hr5 _ _ _ _ hr35 _ _ hr49 => hkeepI r (by omega) (by omega) hr5 hr35 hr49)
  refine ⟨t, k1 + (k2 + (k3 + (k4 + (1 + (1 + (k7 + (1 + (1 + k10)))))))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq e10)))))))),
    hfr_t, (hoth10 0 (by decide) (by decide)).trans hi0_9, hi2_10,
    fun j hj =>
      (hkeepI (2 * j) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (hevenI j),
    ?_, ?_, ?_, ?_, fun idx hodd h1 _ h5 => ht_oddD idx hodd h1 h5⟩
  · simp only [polyBound, pow_one]
    dsimp [N] at hk3 hk4 hk7
    omega
  · intro idx hidx
    rw [ht_data, hd6, Function.update_of_ne (by rw [← hmrec_d]; omega),
      hd5, Function.update_of_ne (two_mul_ne_odd_qp (by decide)), hm4_data]
  · intro r hr
    change t.data (2 * (m_rec * d + r)) = 0
    rw [ht_data, hd6, Function.update_of_ne (by omega),
      hd5, Function.update_of_ne (two_mul_ne_odd_qp (by decide)), hm4_data,
      htail0 _ (by rw [hmrec_d]; omega)]
  · rw [ht_data, hd6, Function.update_self]
  · intro idx hidx
    change m_rec * d + m_rec ≤ idx at hidx
    have hge_last : m_rec * d + ((m + d) + d) + 1 ≤ idx := by
      have : m_rec = ((m + d) + d) + 1 := rfl
      omega
    rw [ht_data, hd6, Function.update_of_ne (by omega),
      hd5, Function.update_of_ne (two_mul_ne_odd_qp (by decide)), hm4_data,
      htail0 idx (by rw [hmrec_d]; omega)]

/-- Assemble `(start [((m + d) + d) + 1, d] (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))).memory`
directly inside the even register bank (`2 * r`) from an initialized `QPFrameState` with cleared
even bank, preserving `QPFrameState` and any `SavedX0 x₀` in the odd bank. -/
def assembleRecessionLP : Block :=
  .seq assembleRecessionAG (.seq assembleRecessionNegGC assembleRecessionRHSAndDims)

theorem assembleRecessionLP_correct {P : K → Prop} {m d : Nat}
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    (hPm1 : P (-1)) (hPneg : ∀ x, P x → P (-x))
    (s : Memory K) (hframe : QPFrameState A b G c P s)
    (heven : ∀ i, s.data (2 * i) = 0 ∧ s.index (2 * i) = 0) :
    ∃ t k, k ≤ polyBound 420 2 (m + d) ∧
      Block.Eval (Memory.AllData P) assembleRecessionLP s k t ∧
      QPFrameState A b G c P t ∧
      Call.pack
        (start [((m + d) + d) + 1, d]
          (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))).memory
        (Call.oddFrame t) = t ∧
      (∀ idx, idx % 2 = 1 → idx ≠ 1 → idx ≠ 3 → idx ≠ 5 → t.data idx = s.data idx) := by
  let m_rec := ((m + d) + d) + 1
  obtain ⟨t1, k1, hk1, e1, hfr1, hi39_1, hi49_1, hevI1, hA1, hG1, htail1, hodd1⟩ :=
    assembleRecessionAG_correct s hframe heven
  obtain ⟨t2, k2, hk2, e2, hfr2, hi49_2, hevI2, hkeep2, hnegG2, hc2, htail2, hodd2⟩ :=
    assembleRecessionNegGC_correct hPneg t1 hfr1 hi39_1 hi49_1 hevI1 htail1
  obtain ⟨t, k3, hk3, e3, hfr3, hi0, hi2, hevI3, hkeep3, hrhs0, hrhsLast, htail3, hodd3⟩ :=
    assembleRecessionRHSAndDims_correct hPm1 t2 hfr2 hi49_2 hevI2 htail2
  have hmrec_d : m * d + d * d + d * d + d = m_rec * d := by dsimp [m_rec]; ring
  have hpack :
      Call.pack
        (start [m_rec, d] (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))).memory
        (Call.oddFrame t) = t := by
    apply Call.pack_oddFrame_eq
    · intro idx
      by_cases hmat : idx < m_rec * d
      · have hd_pos : 0 < d := by
          rcases Nat.eq_zero_or_pos d with rfl | hp
          · simp at hmat
          · exact hp
        have hidx_lt' : idx < m * d + d * d + d * d + d := by rw [hmrec_d]; exact hmat
        rw [hkeep3 idx hidx_lt']
        by_cases h1 : idx < m * d
        · let r := idx / d
          let col := idx % d
          have hr : r < m := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using h1)
          have hc : col < d := Nat.mod_lt idx hd_pos
          have hdecomp : r * d + col = idx := by
            dsimp [r, col]; rw [Nat.mul_comm, Nat.div_add_mod]
          rw [hkeep2 idx (by omega), hA1 idx h1, ← hdecomp,
            qpInput_getElem?_A A b G c hr hc]
          change A ⟨r, hr⟩ ⟨col, hc⟩ =
            ((lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))[r * d + col]?).getD 0
          have hr_rec : r < m_rec := by dsimp [m_rec]; omega
          rw [lpInput_getElem?_A _ _ hr_rec hc]
          simp [qpRecessionMatrix_apply_A A G c hr_rec hr ⟨col, hc⟩]
        · by_cases h2 : idx < m * d + d * d
          · let u := idx - m * d
            have hu : u < d * d := by dsimp [u]; omega
            let i := u / d
            let col := u % d
            have hi : i < d := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hu)
            have hc : col < d := Nat.mod_lt u hd_pos
            have hu_eq : i * d + col = u := by
              dsimp [i, col]; rw [Nat.mul_comm, Nat.div_add_mod]
            have hidx_eq : m * d + u = idx := by dsimp [u]; omega
            rw [hkeep2 idx h2, ← hidx_eq, hG1 u hu, ← hu_eq,
              qpInput_getElem?_G A b G c hi hc]
            have hrow_eq : m * d + (i * d + col) = (m + i) * d + col := by ring
            rw [hrow_eq]
            have hr_rec : m + i < m_rec := by dsimp [m_rec]; omega
            change G ⟨i, hi⟩ ⟨col, hc⟩ =
              ((lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))[(m + i) * d + col]?).getD 0
            rw [lpInput_getElem?_A _ _ hr_rec hc]
            simp only [Option.getD_some]
            rw [qpRecessionMatrix_apply_G A G c hr_rec (Nat.le_add_right m i)
              (Nat.add_lt_add_left hi m) ⟨col, hc⟩]
            congr 1; ext; exact (Nat.add_sub_cancel_left m i).symm
          · by_cases h3 : idx < m * d + d * d + d * d
            · let u := idx - (m * d + d * d)
              have hu : u < d * d := by dsimp [u]; omega
              let i := u / d
              let col := u % d
              have hi : i < d := Nat.div_lt_of_lt_mul (by simpa [Nat.mul_comm] using hu)
              have hc : col < d := Nat.mod_lt u hd_pos
              have hu_eq : i * d + col = u := by
                dsimp [i, col]; rw [Nat.mul_comm, Nat.div_add_mod]
              have hidx_eq : m * d + d * d + u = idx := by dsimp [u]; omega
              rw [← hidx_eq, hnegG2 u hu, ← hu_eq,
                qpInput_getElem?_G A b G c hi hc]
              have hrow_eq : m * d + d * d + (i * d + col) = ((m + d) + i) * d + col := by ring
              rw [hrow_eq]
              have hr_rec : (m + d) + i < m_rec := by dsimp [m_rec]; omega
              change -G ⟨i, hi⟩ ⟨col, hc⟩ =
                ((lpInput (qpRecessionMatrix A G c)
                  (qpRecessionRHS K m d))[((m + d) + i) * d + col]?).getD 0
              rw [lpInput_getElem?_A _ _ hr_rec hc]
              simp only [Option.getD_some]
              rw [qpRecessionMatrix_apply_negG A G c hr_rec (Nat.le_add_right (m + d) i)
                (Nat.add_lt_add_left hi (m + d)) ⟨col, hc⟩]
              congr 2; ext; exact (Nat.add_sub_cancel_left (m + d) i).symm
            · let col := idx - (m * d + d * d + d * d)
              have hc : col < d := by dsimp [col]; omega
              have hidx_eq : m * d + d * d + d * d + col = idx := by dsimp [col]; omega
              rw [← hidx_eq, hc2 col hc, qpInput_getElem?_c A b G c hc]
              have hrow_eq : m * d + d * d + d * d + col = ((m + d) + d) * d + col := by ring
              rw [hrow_eq]
              have hr_rec : (m + d) + d < m_rec := by dsimp [m_rec]; omega
              change c ⟨col, hc⟩ =
                ((lpInput (qpRecessionMatrix A G c)
                  (qpRecessionRHS K m d))[((m + d) + d) * d + col]?).getD 0
              rw [lpInput_getElem?_A _ _ hr_rec hc]
              simp only [Option.getD_some]
              rw [qpRecessionMatrix_apply_c A G c hr_rec rfl ⟨col, hc⟩]
      · by_cases hr0_lt : idx < m_rec * d + ((m + d) + d)
        · let r := idx - m_rec * d
          have hr_lt : r < (m + d) + d := by dsimp [r]; omega
          have hr_rec : r < m_rec := by dsimp [m_rec]; omega
          have hidx_eq : m_rec * d + r = idx := by dsimp [r]; omega
          rw [← hidx_eq, hrhs0 r hr_lt]
          change 0 =
            ((lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))[m_rec * d + r]?).getD 0
          rw [lpInput_getElem?_b _ _ hr_rec]
          simp only [Option.getD_some]
          exact (qpRecessionRHS_apply_zero hr_rec hr_lt).symm
        · by_cases hlast_eq : idx = m_rec * d + ((m + d) + d)
          · subst hlast_eq
            rw [hrhsLast]
            have hr_rec : (m + d) + d < m_rec := by dsimp [m_rec]; omega
            change -1 =
              ((lpInput (qpRecessionMatrix A G c)
                (qpRecessionRHS K m d))[m_rec * d + ((m + d) + d)]?).getD 0
            rw [lpInput_getElem?_b _ _ hr_rec]
            simp only [Option.getD_some]
            exact (qpRecessionRHS_apply_last hr_rec rfl).symm
          · have hge : m_rec * d + m_rec ≤ idx := by dsimp [m_rec] at *; omega
            rw [htail3 idx hge]
            change 0 =
              ((lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))[idx]?).getD 0
            rw [List.getElem?_eq_none (by rw [lpInput_length]; exact hge)]
            rfl
    · intro j
      cases j with
      | zero => simpa [start, State.memory, m_rec] using hi0
      | succ j₁ =>
        cases j₁ with
        | zero => simpa [start, State.memory] using hi2
        | succ j₂ => simpa [start, State.memory] using hevI3 (j₂ + 2) (by omega)
  refine ⟨t, k1 + (k2 + k3), ?_, e1.seq (e2.seq e3), hfr3, hpack,
    fun idx hodd h1 h3 h5 =>
      (hodd3 idx hodd h1 h3 h5).trans ((hodd2 idx hodd h1 h3 h5).trans (hodd1 idx hodd h1 h3 h5))⟩
  let S := m + d + 1
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hS1_2 : S ^ 1 ≤ S ^ 2 := Nat.pow_le_pow_right hS1 (by decide)
  change k1 ≤ 150 * S ^ 2 at hk1
  change k2 ≤ 180 * S ^ 2 at hk2
  change k3 ≤ 80 * S ^ 1 at hk3
  change k1 + (k2 + k3) ≤ 420 * S ^ 2
  omega

/-- Export saved base point `x₀` (`d` entries from `x0Odd = index[43]`) and recession ray `dir`
(`d` entries from `even[0 .. d - 1]`) into contiguous output registers `data[0 .. d - 1] = x₀` and
`data[d .. d + d - 1] = dir` for `ConvexQPOutput` tag `2`. -/
def exportX0AndDir : Block :=
  .seq (Frame.addrDouble 35 13 5)
  (.seq (.op (.addrCopy 39 41))
  (.seq (Frame.addrAdd 39 35 5)
  (.seq (Frame.copyStrided2 3 39 13 false)
  (.seq (Frame.copyStrided2 43 3 13 false)
  (.seq (Frame.copyStrided2 3 41 13 false)
    (Frame.exportOddToDirect 41 45))))))

theorem exportX0AndDir_correct {P : K → Prop} {m d : Nat}
    {A : Matrix (Fin m) (Fin d) K} {b : Fin m → K}
    {G : Matrix (Fin d) (Fin d) K} {c x₀ : Fin d → K}
    (s : Memory K) (hframe : QPFrameState A b G c P s) (hx0 : SavedX0 x₀ s) :
    ∃ t k, k ≤ polyBound 80 1 (m + d) ∧
      Block.Eval (Memory.AllData P) exportX0AndDir s k t ∧
      (∀ j (hj : j < d), t.data j = x₀ ⟨j, hj⟩) ∧
      (∀ j < d, t.data (d + j) = s.data (2 * j)) := by
  let L₀ := m * d + m + d * d + d
  let outOdd := (2 * L₀ + 11) + 2 * L₀ + 2 * (d + (d + m)) + 20
  let x0Odd := (2 * L₀ + 11) + 2 * L₀ + 10
  obtain ⟨m1, k1, hk1, e1, hd1, hi35_1, hoth1⟩ :=
    Frame.addrDouble_correct (dst := 35) (src := 13) (tmp := 5)
      (by decide) (by decide) (by decide) s hframe.allData
  rw [hframe.idxD] at hk1 hi35_1
  obtain ⟨m2, e2, hd2, hi39_2, hoth2⟩ := step_addrCopy_qp 39 41 m1 e1.safe_end
  have hm1_41 : m1.index 41 = outOdd := (hoth1 41 (by decide) (by decide)).trans hframe.idxOutOdd
  rw [hm1_41] at hi39_2
  have hm2_35 : m2.index 35 = 2 * d := (hoth2 35 (by decide)).trans hi35_1
  obtain ⟨m3, k3, hk3, e3, hd3, hi39_3, hoth3⟩ :=
    Frame.addrAdd_correct (dst := 39) (addend := 35) (tmp := 5)
      (by decide) (by decide) (by decide) m2 e2.safe_end
  rw [hm2_35] at hk3
  rw [hi39_2, hm2_35] at hi39_3
  have hm3_data : m3.data = s.data := hd3.trans (hd2.trans hd1)
  have hm3_3 : m3.index 3 = 0 :=
    (hoth3 3 (by decide) (by decide)).trans
      ((hoth2 3 (by decide)).trans ((hoth1 3 (by decide) (by decide)).trans hframe.indexZero3))
  have hm3_13 : m3.index 13 = d :=
    (hoth3 13 (by decide) (by decide)).trans
      ((hoth2 13 (by decide)).trans ((hoth1 13 (by decide) (by decide)).trans hframe.idxD))
  obtain ⟨m4, k4, hk4, e4, hcp4, hrest4, hoth4⟩ :=
    Frame.copyStrided2_correct (srcReg := 3) (dstReg := 39) (countReg := 13) (negate := false)
      (by decide) (by decide) (by decide) m3
      (by rw [hm3_3, hi39_3]; dsimp [outOdd]; omega)
      (fun a _ => by rw [hm3_3]; omega)
      (fun a _ => by rw [hi39_3]; dsimp [outOdd]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e3.safe_end
  rw [hm3_13] at hk4
  rw [hm3_3, hi39_3, hm3_13] at hcp4
  rw [hi39_3, hm3_13] at hrest4
  have hm4_43 : m4.index 43 = x0Odd := by
    rw [hoth4 43 (by decide) (by decide) (by decide), hoth3 43 (by decide) (by decide),
      hoth2 43 (by decide), hoth1 43 (by decide) (by decide), hframe.idxX0Odd]
  have hm4_3 : m4.index 3 = 0 := (hoth4 3 (by decide) (by decide) (by decide)).trans hm3_3
  have hm4_13 : m4.index 13 = d := (hoth4 13 (by decide) (by decide) (by decide)).trans hm3_13
  obtain ⟨m5, k5, hk5, e5, hcp5, hrest5, hoth5⟩ :=
    Frame.copyStrided2_correct (srcReg := 43) (dstReg := 3) (countReg := 13) (negate := false)
      (by decide) (by decide) (by decide) m4
      (by rw [hm4_43, hm4_3]; dsimp [x0Odd]; omega)
      (fun a _ => by rw [hm4_43]; dsimp [x0Odd]; omega)
      (fun a _ => by rw [hm4_3]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e4.safe_end
  rw [hm4_13] at hk5
  rw [hm4_43, hm4_3, hm4_13] at hcp5
  rw [hm4_3, hm4_13] at hrest5
  have hm5_3 : m5.index 3 = 0 := (hoth5 3 (by decide) (by decide) (by decide)).trans hm4_3
  have hm5_41 : m5.index 41 = outOdd := by
    rw [hoth5 41 (by decide) (by decide) (by decide), hoth4 41 (by decide) (by decide) (by decide),
      hoth3 41 (by decide) (by decide), hoth2 41 (by decide), hm1_41]
  have hm5_13 : m5.index 13 = d := (hoth5 13 (by decide) (by decide) (by decide)).trans hm4_13
  obtain ⟨m6, k6, hk6, e6, hcp6, hrest6, hoth6⟩ :=
    Frame.copyStrided2_correct (srcReg := 3) (dstReg := 41) (countReg := 13) (negate := false)
      (by decide) (by decide) (by decide) m5
      (by rw [hm5_3, hm5_41]; dsimp [outOdd]; omega)
      (fun a _ => by rw [hm5_3]; omega)
      (fun a _ => by rw [hm5_41]; dsimp [outOdd]; omega)
      (fun h => Bool.noConfusion h) (fun h => Bool.noConfusion h) e5.safe_end
  rw [hm5_13] at hk6
  rw [hm5_3, hm5_41, hm5_13] at hcp6
  rw [hm5_41, hm5_13] at hrest6
  have hm6_41 : m6.index 41 = outOdd := (hoth6 41 (by decide) (by decide) (by decide)).trans hm5_41
  have hm6_45 : m6.index 45 = d + d := by
    rw [hoth6 45 (by decide) (by decide) (by decide), hoth5 45 (by decide) (by decide) (by decide),
      hoth4 45 (by decide) (by decide) (by decide), hoth3 45 (by decide) (by decide),
      hoth2 45 (by decide), hoth1 45 (by decide) (by decide), hframe.idx2D]
  obtain ⟨t, k7, hk7, e7, hexp⟩ :=
    Frame.exportOddToDirect_correct (srcOddReg := 41) (countReg := 45)
      (by decide) (by decide) m6 (by rw [hm6_45, hm6_41]; dsimp [outOdd]; omega) e6.safe_end
  rw [hm6_45] at hk7
  rw [hm6_41, hm6_45] at hexp
  refine ⟨t, k1 + (1 + (k3 + (k4 + (k5 + (k6 + k7))))), ?_,
    e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e7))))), ?_, ?_⟩
  · simp only [polyBound, pow_one]; omega
  · intro j hj
    rw [hexp j (by omega), hcp6 j hj]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hcp5 j hj]
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hrest4 (x0Odd + 2 * j) (by dsimp [x0Odd]; omega)
        (fun a _ => by dsimp [x0Odd, outOdd]; omega),
      hm3_data]
    have hs43 : s.index 43 = x0Odd := hframe.idxX0Odd
    rw [← hs43]
    exact hx0 j hj
  · intro j hj
    rw [hexp (d + j) (by omega),
      show outOdd + 2 * (d + j) = (outOdd + 2 * d) + 2 * j by omega,
      hrest6 ((outOdd + 2 * d) + 2 * j) (by dsimp [outOdd]; omega)
        (fun a ha => by omega),
      hrest5 ((outOdd + 2 * d) + 2 * j) (by dsimp [outOdd]; omega)
        (fun a _ => by simp; exact odd_ne_two_mul_qp (by dsimp [outOdd]; omega)),
      hcp4 j hj]
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, hm3_data]

end StageBlocks

/-! ## Uniform Three-Call Convex QP RAM Compiler (`compileConvexQP`, `Corollary 6.2(2)`) -/

section ConvexQPCompiler

/-- Total step-bound exponent for `compileConvexQP`. -/
def qpStepExp (eLP eLCP : Nat) : Nat :=
  max (max (clearExp eLP + 1) (max eLP eLCP)) 4

/-- Total step-bound coefficient for `compileConvexQP`. -/
def qpStepCoef (pLP : Program) (cLP eLP cLCP eLCP : Nat) : Nat :=
  2 * cLP + 2 * (cLP * 4 ^ eLP) + 2 * (cLCP * 3 ^ eLCP) +
    2 * resetBoundCoef pLP cLP eLP + 3100

private theorem codeAt_12
    (s1 s2 s3 : Program) (i4 : Instr)
    (s5 s6 s7 : Program) (i8 : Instr)
    (s9 s10 s11 : Program) (i12 i13 : Instr)
    {p1 p2 p3 p4 p5 p6 p7 p8 p9 p10 p11 : Nat}
    (h1 : p1 = s1.length)
    (h2 : p2 = p1 + s2.length)
    (h3 : p3 = p2 + s3.length)
    (h4 : p4 = p3 + 1)
    (h5 : p5 = p4 + s5.length)
    (h6 : p6 = p5 + s6.length)
    (h7 : p7 = p6 + s7.length)
    (h8 : p8 = p7 + 1)
    (h9 : p9 = p8 + s9.length)
    (h10 : p10 = p9 + s10.length)
    (h11 : p11 = p10 + s11.length) :
    let prog := s1 ++ (s2 ++ (s3 ++ ([i4] ++ (s5 ++ (s6 ++ (s7 ++ ([i8] ++
      (s9 ++ (s10 ++ (s11 ++ ([i12] ++ [i13])))))))))))
    CodeAt prog 0 s1 ∧
    CodeAt prog p1 s2 ∧
    CodeAt prog p2 s3 ∧
    prog[p3]? = some i4 ∧
    CodeAt prog p4 s5 ∧
    CodeAt prog p5 s6 ∧
    CodeAt prog p6 s7 ∧
    prog[p7]? = some i8 ∧
    CodeAt prog p8 s9 ∧
    CodeAt prog p9 s10 ∧
    CodeAt prog p10 s11 ∧
    prog[p11]? = some i12 := by
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
  intro prog
  have w0 := CodeAt.whole prog
  have w1 := w0.right; rw [Nat.zero_add] at w1
  have w2 := w1.right
  have w3 := w2.right
  have w4 := w3.right; simp only [List.length_singleton] at w4
  have w5 := w4.right
  have w6 := w5.right
  have w7 := w6.right
  have w8 := w7.right; simp only [List.length_singleton] at w8
  have w9 := w8.right
  have w10 := w9.right
  have w11 := w10.right
  exact ⟨w0.left, w1.left, w2.left, w3.left.head, w4.left, w5.left, w6.left, w7.left.head,
    w8.left, w9.left, w10.left, w11.left.head⟩

/-- Compile any uniform LP-feasibility solver `(pLP, cLP, eLP)` and Monotone-LCP solver `pLCP`
into a single uniform `OrderedFieldRAM.Program` solving General Convex Quadratic Programming
(`Corollary 6.2(2)`). -/
def compileConvexQP (pLP : Program) (cLP eLP : Nat) (pLCP : Program) : Program :=
  let pre1 := Block.seq initQPFrameBlock assembleInitialLP
  let subLP := (pLP.map Call.width).sum
  let subLCP := (pLCP.map Call.width).sum
  let epiCert1 := exportEvenVector 11 41
  let mid12 := Block.seq saveX0FromEven (.seq (resetEvenBank pLP cLP eLP) assembleRecessionLP)
  let epiRay2 := exportX0AndDir
  let mid23 := Block.seq (resetEvenBank pLP cLP eLP) assembleAVIBlockLCP
  let epiOpt3 := unpackAVIKKTAndExport
  let pcCall1 := pre1.size
  let pcCert1 := pcCall1 + subLP
  let pcHalt0 := pcCert1 + epiCert1.size
  let pcFeas1 := pcHalt0 + 1
  let pcCall2 := pcFeas1 + mid12.size
  let pcRay2 := pcCall2 + subLP
  let pcHalt2 := pcRay2 + epiRay2.size
  let pcBounded2 := pcHalt2 + 1
  let pcCall3 := pcBounded2 + mid23.size
  let pcOpt3 := pcCall3 + subLCP
  let pcHalt1 := pcOpt3 + epiOpt3.size
  let pcDead3 := pcHalt1 + 1
  pre1.compile 0 ++
    (Call.subroutine pLP pcCall1 (retAVI pcFeas1 pcCert1) ++
      (epiCert1.compile pcCert1 ++
        ([.halt 0] ++
          (mid12.compile pcFeas1 ++
            (Call.subroutine pLP pcCall2 (retAVI pcRay2 pcBounded2) ++
              (epiRay2.compile pcRay2 ++
                ([.halt 2] ++
                  (mid23.compile pcBounded2 ++
                    (Call.subroutine pLCP pcCall3 (retAVI pcOpt3 pcDead3) ++
                      (epiOpt3.compile pcOpt3 ++
                        ([.halt 1] ++ [.halt 1])))))))))))

private theorem pow_le_qpStepExp {S eLP eLCP p : Nat} (hS : 1 ≤ S)
    (hp : p ≤ qpStepExp eLP eLCP) : S ^ p ≤ S ^ qpStepExp eLP eLCP :=
  Nat.pow_le_pow_right hS hp

private theorem mul_pow_le_qpStepExp {c S eLP eLCP p : Nat} (hS : 1 ≤ S)
    (hp : p ≤ qpStepExp eLP eLCP) : c * S ^ p ≤ c * S ^ qpStepExp eLP eLCP :=
  Nat.mul_le_mul_left c (pow_le_qpStepExp hS hp)

theorem compileConvexQP_trace {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    {P_call P_out : K → Prop} {m d : Nat}
    (pLP : Program) (cLP eLP : Nat) (pLCP : Program) (cLCP eLCP : Nat)
    (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
    (G : Matrix (Fin d) (Fin d) K) (c : Fin d → K)
    (hSymm : G.IsSymm) (hPSD : IsMonotoneMatrix G)
    (hP0 : P_call 0) (hPm1 : P_call (-1)) (hPneg : ∀ x, P_call x → P_call (-x))
    (hs₀ : (start [m, d] (qpInput A b G c)).memory.AllData P_call)
    (hcall_out : ∀ x, P_call x → P_out x)
    (hsub_out : ∀ x y, P_call x → P_call y → P_out (x - y))
    (hLP1 : ∃ (k₁ : Nat) (tr₁ : Fin (k₁ + 1) → State K),
      Trace pLP (start [m, d] (lpInput A b)) k₁ tr₁ ∧
      k₁ ≤ polyBound cLP eLP (m + d) ∧
      (∀ i, (tr₁ i).memory.AllData P_call) ∧
      LPFeasibilityOutput A b (tr₁ (Fin.last k₁)))
    (hLP2 : ∃ (k₂ : Nat) (tr₂ : Fin (k₂ + 1) → State K),
      Trace pLP (start [((m + d) + d) + 1, d]
        (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))) k₂ tr₂ ∧
      k₂ ≤ polyBound cLP eLP ((((m + d) + d) + 1) + d) ∧
      (∀ i, (tr₂ i).memory.AllData P_call) ∧
      LPFeasibilityOutput (qpRecessionMatrix A G c) (qpRecessionRHS K m d) (tr₂ (Fin.last k₂)))
    (hLCP : ∃ (k₃ : Nat) (tr₃ : Fin (k₃ + 1) → State K),
      Trace pLCP (start [d + (d + m)] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))) k₃ tr₃ ∧
      k₃ ≤ polyBound cLCP eLCP (d + (d + m)) ∧
      (∀ i, (tr₃ i).memory.AllData P_call) ∧
      MonotoneLCPOutput (aviBlockMatrix A G) (aviBlockVec c b) (tr₃ (Fin.last k₃))) :
    ∃ (k_tot : Nat) (trace_tot : Fin (k_tot + 1) → State K),
      Trace (compileConvexQP pLP cLP eLP pLCP) (start [m, d] (qpInput A b G c)) k_tot trace_tot ∧
      k_tot ≤ polyBound (qpStepCoef pLP cLP eLP cLCP eLCP) (qpStepExp eLP eLCP) (m + d) ∧
      (∀ i, (trace_tot i).memory.AllData P_out) ∧
      ConvexQPOutput A b G c (trace_tot (Fin.last k_tot)) := by
  let prog := compileConvexQP pLP cLP eLP pLCP
  let pre1 := Block.seq initQPFrameBlock assembleInitialLP
  let subLP := (pLP.map Call.width).sum
  let subLCP := (pLCP.map Call.width).sum
  let epiCert1 := exportEvenVector 11 41
  let mid12 := Block.seq saveX0FromEven (.seq (resetEvenBank pLP cLP eLP) assembleRecessionLP)
  let epiRay2 := exportX0AndDir
  let mid23 := Block.seq (resetEvenBank pLP cLP eLP) assembleAVIBlockLCP
  let epiOpt3 := unpackAVIKKTAndExport
  let pcCall1 := pre1.size
  let pcCert1 := pcCall1 + subLP
  let pcHalt0 := pcCert1 + epiCert1.size
  let pcFeas1 := pcHalt0 + 1
  let pcCall2 := pcFeas1 + mid12.size
  let pcRay2 := pcCall2 + subLP
  let pcHalt2 := pcRay2 + epiRay2.size
  let pcBounded2 := pcHalt2 + 1
  let pcCall3 := pcBounded2 + mid23.size
  let pcOpt3 := pcCall3 + subLCP
  let pcHalt1 := pcOpt3 + epiOpt3.size
  let pcDead3 := pcHalt1 + 1
  let S := m + d + 1
  let E_tot := qpStepExp eLP eLCP
  have hS1 : 1 ≤ S := by dsimp [S]; omega
  have hSE_pos : 1 ≤ S ^ E_tot := Nat.one_le_pow E_tot S hS1
  have he1 : 1 ≤ E_tot := le_trans (by decide : 1 ≤ 4) (le_max_right _ 4)
  have he2 : 2 ≤ E_tot := le_trans (by decide : 2 ≤ 4) (le_max_right _ 4)
  have he3 : 3 ≤ E_tot := le_trans (by decide : 3 ≤ 4) (le_max_right _ 4)
  have he4 : 4 ≤ E_tot := le_max_right _ 4
  have heRst : clearExp eLP + 1 ≤ E_tot :=
    le_trans (le_max_left _ _) (le_max_left _ 4)
  have heLP_tot : eLP ≤ E_tot :=
    le_trans (le_trans (le_max_left eLP eLCP) (le_max_right _ _)) (le_max_left _ 4)
  have heLCP_tot : eLCP ≤ E_tot :=
    le_trans (le_trans (le_max_right eLP eLCP) (le_max_right _ _)) (le_max_left _ 4)
  -- Static code segments (opaque list variables in `codeAt_12` avoid unfolding `.compile`)
  obtain ⟨hcode_pre1, hcode_sub1, hcode_epiCert1, hhalt0_at, hcode_mid12, hcode_sub2,
      hcode_epiRay2, hhalt2_at, hcode_mid23, hcode_sub3, hcode_epiOpt3, hhalt1_at⟩ :
      CodeAt prog 0 (pre1.compile 0) ∧
      CodeAt prog pcCall1 (Call.subroutine pLP pcCall1 (retAVI pcFeas1 pcCert1)) ∧
      CodeAt prog pcCert1 (epiCert1.compile pcCert1) ∧
      prog[pcHalt0]? = some (.halt 0) ∧
      CodeAt prog pcFeas1 (mid12.compile pcFeas1) ∧
      CodeAt prog pcCall2 (Call.subroutine pLP pcCall2 (retAVI pcRay2 pcBounded2)) ∧
      CodeAt prog pcRay2 (epiRay2.compile pcRay2) ∧
      prog[pcHalt2]? = some (.halt 2) ∧
      CodeAt prog pcBounded2 (mid23.compile pcBounded2) ∧
      CodeAt prog pcCall3 (Call.subroutine pLCP pcCall3 (retAVI pcOpt3 pcDead3)) ∧
      CodeAt prog pcOpt3 (epiOpt3.compile pcOpt3) ∧
      prog[pcHalt1]? = some (.halt 1) :=
    codeAt_12
      (pre1.compile 0)
      (Call.subroutine pLP pcCall1 (retAVI pcFeas1 pcCert1))
      (epiCert1.compile pcCert1)
      (.halt 0)
      (mid12.compile pcFeas1)
      (Call.subroutine pLP pcCall2 (retAVI pcRay2 pcBounded2))
      (epiRay2.compile pcRay2)
      (.halt 2)
      (mid23.compile pcBounded2)
      (Call.subroutine pLCP pcCall3 (retAVI pcOpt3 pcDead3))
      (epiOpt3.compile pcOpt3)
      (.halt 1)
      (.halt 1)
      (Block.length_compile pre1 0).symm
      (by dsimp only [pcCert1, subLP]; rw [Call.subroutine_length])
      (by dsimp only [pcHalt0]; rw [Block.length_compile])
      rfl
      (by dsimp only [pcCall2]; rw [Block.length_compile])
      (by dsimp only [pcRay2, subLP]; rw [Call.subroutine_length])
      (by dsimp only [pcHalt2]; rw [Block.length_compile])
      rfl
      (by dsimp only [pcCall3]; rw [Block.length_compile])
      (by dsimp only [pcOpt3, subLCP]; rw [Call.subroutine_length])
      (by dsimp only [pcHalt1]; rw [Block.length_compile])
  -- Stage 1: initQPFrameBlock + assembleInitialLP + Call 1
  obtain ⟨t_init, k_init, hk_init, e_init, hfr_init, hev_init⟩ :=
    initQPFrameBlock_correct A b G c hP0 hs₀
  obtain ⟨t_pre1, k_asm1, hk_asm1, e_asm1, hfr_pre1, hpack_pre1⟩ :=
    assembleInitialLP_correct A b G c t_init hfr_init hev_init
  have hexec_pre1 : Execution prog (fun st => st.memory.AllData P_out)
      (start [m, d] (qpInput A b G c)) (k_init + k_asm1) (t_pre1.atPC pcCall1) := by
    have h0 : (start [m, d] (qpInput A b G c)).memory.atPC 0 = start [m, d] (qpInput A b G c) := rfl
    have hc := (e_init.seq e_asm1).compile_correct hcode_pre1
    rw [h0, Nat.zero_add] at hc
    exact hc.weaken (fun _ h j => hcall_out _ (h j))
  obtain ⟨k_lp1, tr_lp1, htr_lp1, hk_lp1, hbits_lp1, hout_lp1⟩ := hLP1
  let f1 := Call.oddFrame t_pre1
  have hf1_call : f1.AllData P_call := fun j => hfr_pre1.allData (2 * j + 1)
  have hexec_virt1 : Execution pLP
      (fun st => (fun d => ∀ j, P_call (d j)) (Call.pack st.memory f1).data)
      (start [m, d] (lpInput A b)) k_lp1 (tr_lp1 (Fin.last k_lp1)) :=
    Execution.of_trace htr_lp1 (fun i => Call.pack_allData _ f1 (hbits_lp1 i) hf1_call)
  obtain ⟨l_sub1, hl_sub1, hexec_sub1_raw⟩ :=
    Call.simulate_execution (good := fun d => ∀ j, P_call (d j)) hcode_sub1 hexec_virt1
  have himg_start1 :
      Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1)
        (start [m, d] (lpInput A b)) = t_pre1.atPC pcCall1 := by
    change (Call.pack (start [m, d] (lpInput A b)).memory f1).atPC
      (Layout.addr pLP Call.width pcCall1 0) = t_pre1.atPC pcCall1
    rw [Layout.addr_zero, hpack_pre1]
  rw [himg_start1] at hexec_sub1_raw
  have hexec_sub1 : Execution prog (fun st => st.memory.AllData P_out)
      (t_pre1.atPC pcCall1) l_sub1
      (Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1)
        (tr_lp1 (Fin.last k_lp1))) :=
    hexec_sub1_raw.weaken (fun _ h j => hcall_out _ (h j))
  let s_end1 := tr_lp1 (Fin.last k_lp1)
  let m_ret1 := Call.pack s_end1.memory f1
  have hm_ret1_call : m_ret1.AllData P_call :=
    Call.pack_allData s_end1.memory f1 (hbits_lp1 (Fin.last k_lp1)) hf1_call
  have hfr_ret1 : QPFrameState A b G c P_call m_ret1 :=
    QPFrameState.preserve_scratch hfr_pre1 hm_ret1_call
      (fun i hodd _ _ => by
        have : 2 * (i / 2) + 1 = i := by omega
        rw [← this]; simp [m_ret1, f1, Call.oddFrame])
      (fun r hodd _ _ _ _ _ _ _ _ _ => by
        have : 2 * (r / 2) + 1 = r := by omega
        rw [← this]; simp [m_ret1, f1, Call.oddFrame])
  have hk_pre1_bound : k_init + k_asm1 ≤ 540 * S ^ E_tot := by
    have h1 : k_init ≤ 500 * S ^ E_tot :=
      (hk_init : k_init ≤ 500 * S ^ 3).trans (mul_pow_le_qpStepExp hS1 he3)
    have h2 : k_asm1 ≤ 40 * S ^ E_tot :=
      (hk_asm1 : k_asm1 ≤ 40 * S ^ 2).trans (mul_pow_le_qpStepExp hS1 he2)
    linarith only [h1, h2]
  have hl_sub1_bound : l_sub1 ≤ (2 * cLP) * S ^ E_tot := by
    have h1 : k_lp1 ≤ cLP * S ^ E_tot :=
      (hk_lp1 : k_lp1 ≤ cLP * S ^ eLP).trans (mul_pow_le_qpStepExp hS1 heLP_tot)
    calc
      l_sub1 ≤ 2 * k_lp1 := hl_sub1
      _ ≤ 2 * (cLP * S ^ E_tot) := Nat.mul_le_mul_left 2 h1
      _ = (2 * cLP) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
  rcases hout_lp1 with ⟨hout1_0, hx0_feas⟩ | ⟨hout1_1, hcert1⟩
  · -- Stage 1 feasible (`tag = 0`): save `x₀`, reset even bank, assemble recession LP, run Call 2
    have himg_end1 :
        Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1) s_end1 =
          m_ret1.atPC pcFeas1 := by
      simp [Call.image, Call.position, s_end1, hout1_0, retAVI, m_ret1]
    rw [himg_end1] at hexec_sub1
    let x₀ : Fin d → K := readVector s_end1 0 d
    obtain ⟨t_save, k_save, hk_save, e_save, hfr_save, hsaved_save, hev_save⟩ :=
      saveX0FromEven_correct m_ret1 hfr_ret1
    have hsaved_x0_save : SavedX0 x₀ t_save := by
      intro j hj
      exact (hsaved_save j hj).trans (by simp [x₀, m_ret1, State.memory, readVector])
    have hfar1 : ∀ i, clearCoef pLP cLP eLP * (m + d + 1) ^ clearExp eLP ≤ i →
        t_save.data (2 * i) = 0 ∧ t_save.index (2 * i) = 0 := by
      intro i hi
      obtain ⟨hd_eq, hi_eq⟩ := hev_save i
      obtain ⟨hd0, hi0⟩ := even_zero_above_clearBound (lpInput_length A b)
        (by omega : m + d + 1 ≤ 3 * (m + d + 1)) htr_lp1 hk_lp1 f1 hi
      exact ⟨hd_eq.trans hd0, hi_eq.trans hi0⟩
    obtain ⟨t_rst1, k_rst1, hk_rst1, e_rst1, hfr_rst1, hev_rst1, hodd_rst1, _⟩ :=
      resetEvenBank_correct pLP cLP eLP hP0 t_save hfr_save hfar1
    have hsaved_x0_rst1 : SavedX0 x₀ t_rst1 :=
      SavedX0.of_odd_preserve hfr_save hfr_rst1 hsaved_x0_save
        (fun idx hodd _ h3 _ => by
          have hdecomp : 2 * (idx / 2) + 1 = idx := by omega
          rw [← hdecomp] at h3 ⊢
          exact hodd_rst1 (idx / 2) h3)
    obtain ⟨t_pre2, k_asm2, hk_asm2, e_asm2, hfr_pre2, hpack_pre2, hodd_asm2⟩ :=
      assembleRecessionLP_correct A b G c hPm1 hPneg t_rst1 hfr_rst1 hev_rst1
    have hsaved_x0_pre2 : SavedX0 x₀ t_pre2 :=
      SavedX0.of_odd_preserve hfr_rst1 hfr_pre2 hsaved_x0_rst1 hodd_asm2
    have hexec_mid12 : Execution prog (fun st => st.memory.AllData P_out)
        (m_ret1.atPC pcFeas1) (k_save + (k_rst1 + k_asm2)) (t_pre2.atPC pcCall2) :=
      ((e_save.seq (e_rst1.seq e_asm2)).compile_correct hcode_mid12).weaken
        (fun _ h j => hcall_out _ (h j))
    have hk_mid12_bound :
        k_save + (k_rst1 + k_asm2) ≤
          resetBoundCoef pLP cLP eLP * S ^ E_tot + 434 * S ^ E_tot := by
      have h1 : k_save ≤ 14 * S ^ E_tot :=
        (hk_save : k_save ≤ 14 * S ^ 1).trans (mul_pow_le_qpStepExp hS1 he1)
      have h2 : k_rst1 ≤ resetBoundCoef pLP cLP eLP * S ^ E_tot :=
        (hk_rst1 : k_rst1 ≤ resetBoundCoef pLP cLP eLP * S ^ (clearExp eLP + 1)).trans
          (mul_pow_le_qpStepExp hS1 heRst)
      have h3 : k_asm2 ≤ 420 * S ^ E_tot :=
        (hk_asm2 : k_asm2 ≤ 420 * S ^ 2).trans (mul_pow_le_qpStepExp hS1 he2)
      linarith only [h1, h2, h3]
    -- Call 2: pLP on recession-ray LP
    obtain ⟨k_lp2, tr_lp2, htr_lp2, hk_lp2, hbits_lp2, hout_lp2⟩ := hLP2
    let m_rec := ((m + d) + d) + 1
    let f2 := Call.oddFrame t_pre2
    have hf2_call : f2.AllData P_call := fun j => hfr_pre2.allData (2 * j + 1)
    have hexec_virt2 : Execution pLP
        (fun st => (fun d => ∀ j, P_call (d j)) (Call.pack st.memory f2).data)
        (start [m_rec, d] (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d)))
        k_lp2 (tr_lp2 (Fin.last k_lp2)) :=
      Execution.of_trace htr_lp2 (fun i => Call.pack_allData _ f2 (hbits_lp2 i) hf2_call)
    obtain ⟨l_sub2, hl_sub2, hexec_sub2_raw⟩ :=
      Call.simulate_execution (good := fun d => ∀ j, P_call (d j)) hcode_sub2 hexec_virt2
    have himg_start2 :
        Call.image f2 (retAVI pcRay2 pcBounded2) (Layout.addr pLP Call.width pcCall2)
          (start [m_rec, d] (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))) =
          t_pre2.atPC pcCall2 := by
      change (Call.pack
        (start [m_rec, d] (lpInput (qpRecessionMatrix A G c) (qpRecessionRHS K m d))).memory
        f2).atPC (Layout.addr pLP Call.width pcCall2 0) = t_pre2.atPC pcCall2
      rw [Layout.addr_zero, hpack_pre2]
    rw [himg_start2] at hexec_sub2_raw
    have hexec_sub2 : Execution prog (fun st => st.memory.AllData P_out)
        (t_pre2.atPC pcCall2) l_sub2
        (Call.image f2 (retAVI pcRay2 pcBounded2) (Layout.addr pLP Call.width pcCall2)
          (tr_lp2 (Fin.last k_lp2))) :=
      hexec_sub2_raw.weaken (fun _ h j => hcall_out _ (h j))
    let s_end2 := tr_lp2 (Fin.last k_lp2)
    let m_ret2 := Call.pack s_end2.memory f2
    have hm_ret2_call : m_ret2.AllData P_call :=
      Call.pack_allData s_end2.memory f2 (hbits_lp2 (Fin.last k_lp2)) hf2_call
    have hfr_ret2 : QPFrameState A b G c P_call m_ret2 :=
      QPFrameState.preserve_scratch hfr_pre2 hm_ret2_call
        (fun i hodd _ _ => by
          have : 2 * (i / 2) + 1 = i := by omega
          rw [← this]; simp [m_ret2, f2, Call.oddFrame])
        (fun r hodd _ _ _ _ _ _ _ _ _ => by
          have : 2 * (r / 2) + 1 = r := by omega
          rw [← this]; simp [m_ret2, f2, Call.oddFrame])
    have hsaved_x0_ret2 : SavedX0 x₀ m_ret2 :=
      SavedX0.of_odd_preserve hfr_pre2 hfr_ret2 hsaved_x0_pre2
        (fun idx hodd _ _ _ => by
          have : 2 * (idx / 2) + 1 = idx := by omega
          rw [← this]; simp [m_ret2, f2, Call.oddFrame])
    have hl_sub2_bound : l_sub2 ≤ (2 * (cLP * 4 ^ eLP)) * S ^ E_tot := by
      have hmrec_S : m_rec + d + 1 ≤ 4 * S := by dsimp [m_rec, S]; omega
      have hpow : (m_rec + d + 1) ^ eLP ≤ 4 ^ eLP * S ^ E_tot := by
        calc
          (m_rec + d + 1) ^ eLP ≤ (4 * S) ^ eLP := Nat.pow_le_pow_left hmrec_S eLP
          _ = 4 ^ eLP * S ^ eLP := Nat.mul_pow 4 S eLP
          _ ≤ 4 ^ eLP * S ^ E_tot := mul_pow_le_qpStepExp hS1 heLP_tot
      have hk2 : k_lp2 ≤ (cLP * 4 ^ eLP) * S ^ E_tot := by
        calc
          k_lp2 ≤ cLP * (m_rec + d + 1) ^ eLP := hk_lp2
          _ ≤ cLP * (4 ^ eLP * S ^ E_tot) := Nat.mul_le_mul_left cLP hpow
          _ = (cLP * 4 ^ eLP) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
      calc
        l_sub2 ≤ 2 * k_lp2 := hl_sub2
        _ ≤ 2 * ((cLP * 4 ^ eLP) * S ^ E_tot) := Nat.mul_le_mul_left 2 hk2
        _ = (2 * (cLP * 4 ^ eLP)) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
    rcases hout_lp2 with ⟨hout2_0, hdir_lp⟩ | ⟨hout2_1, hcert2⟩
    · -- Stage 2 feasible (`tag = 0`): export `(x₀, dir)` and halt with tag `2`
      have himg_end2 :
          Call.image f2 (retAVI pcRay2 pcBounded2) (Layout.addr pLP Call.width pcCall2) s_end2 =
            m_ret2.atPC pcRay2 := by
        simp [Call.image, Call.position, s_end2, hout2_0, retAVI, m_ret2]
      rw [himg_end2] at hexec_sub2
      obtain ⟨t_epi2, k_epi2, hk_epi2, e_epi2, hexp_x0, hexp_dir⟩ :=
        exportX0AndDir_correct m_ret2 hfr_ret2 hsaved_x0_ret2
      have hexec_epi2 : Execution prog (fun st => st.memory.AllData P_out)
          (m_ret2.atPC pcRay2) k_epi2 (t_epi2.atPC pcHalt2) :=
        (e_epi2.compile_correct hcode_epiRay2).weaken (fun _ h j => hcall_out _ (h j))
      let st_final : State K := ⟨pcHalt2, t_epi2.data, t_epi2.index, some 2⟩
      have ht_epi2_out : t_epi2.AllData P_out := fun j => hcall_out _ (e_epi2.safe_end j)
      have hexec_halt2 : Execution prog (fun st => st.memory.AllData P_out)
          (t_epi2.atPC pcHalt2) 1 st_final :=
        Execution.halt_at hhalt2_at ht_epi2_out ht_epi2_out
      have hexec_all :=
        ((((hexec_pre1.append hexec_sub1).append hexec_mid12).append hexec_sub2).append
          hexec_epi2).append hexec_halt2
      obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
      refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
      · have hk_epi2' : k_epi2 ≤ 80 * S ^ E_tot :=
          (hk_epi2 : k_epi2 ≤ 80 * S ^ 1).trans (mul_pow_le_qpStepExp hS1 he1)
        unfold polyBound qpStepCoef
        change ((k_init + k_asm1) + l_sub1 + (k_save + (k_rst1 + k_asm2)) + l_sub2 + k_epi2 + 1) ≤
          (2 * cLP + 2 * (cLP * 4 ^ eLP) + 2 * (cLCP * 3 ^ eLCP) +
            2 * resetBoundCoef pLP cLP eLP + 3100) * S ^ E_tot
        have hsum_le :
            (k_init + k_asm1) + l_sub1 + (k_save + (k_rst1 + k_asm2)) + l_sub2 + k_epi2 + 1 ≤
              (2 * cLP) * S ^ E_tot + (2 * (cLP * 4 ^ eLP)) * S ^ E_tot +
                resetBoundCoef pLP cLP eLP * S ^ E_tot + 3100 * S ^ E_tot := by
          linarith only [hk_pre1_bound, hl_sub1_bound, hk_mid12_bound, hl_sub2_bound, hk_epi2',
            hSE_pos]
        refine hsum_le.trans ?_
        have hnonneg : 0 ≤ (2 * (cLCP * 3 ^ eLCP) + resetBoundCoef pLP cLP eLP) * S ^ E_tot :=
          Nat.zero_le _
        linarith
      · rw [hend_tot]
        refine Or.inr (Or.inr ⟨rfl, ?_, ?_⟩)
        · have hx_eq : readVector st_final 0 d = x₀ := by
            funext i
            change t_epi2.data (0 + i.val) = x₀ i
            rw [Nat.zero_add, hexp_x0 i.val i.isLt]
          rw [hx_eq]
          exact hx0_feas
        · have hdir_eq : readVector st_final d d = readVector s_end2 0 d := by
            funext i
            change t_epi2.data (d + i.val) = _
            rw [hexp_dir i.val i.isLt]
            simp [m_ret2, State.memory, readVector]
          rw [hdir_eq]
          exact isQPRecessionRay_of_lpFeasible_qpRecession hdir_lp
    · -- Stage 2 certificate (`tag = 1`): no recession ray! Reset even bank, assemble block LCP, run Call 3
      have himg_end2 :
          Call.image f2 (retAVI pcRay2 pcBounded2) (Layout.addr pLP Call.width pcCall2) s_end2 =
            m_ret2.atPC pcBounded2 := by
        simp [Call.image, Call.position, s_end2, hout2_1, retAVI, m_ret2]
      rw [himg_end2] at hexec_sub2
      have hno_ray : ¬ ∃ dir : Fin d → K, IsQPRecessionRay A G c dir :=
        no_recessionRay_of_lpCertificate_qpRecession hcert2
      have hfar2 : ∀ i, clearCoef pLP cLP eLP * (m + d + 1) ^ clearExp eLP ≤ i →
          m_ret2.data (2 * i) = 0 ∧ m_ret2.index (2 * i) = 0 :=
        fun i hi =>
          even_zero_above_clearBound
            (lpInput_length (qpRecessionMatrix A G c) (qpRecessionRHS K m d))
            (by dsimp [m_rec]; omega : m_rec + d + 1 ≤ 3 * (m + d + 1))
            htr_lp2 hk_lp2 f2 hi
      obtain ⟨t_rst2, k_rst2, hk_rst2, e_rst2, hfr_rst2, hev_rst2, _, _⟩ :=
        resetEvenBank_correct pLP cLP eLP hP0 m_ret2 hfr_ret2 hfar2
      obtain ⟨t_pre3, k_asm3, hk_asm3, e_asm3, hfr_pre3, hpack_pre3⟩ :=
        assembleAVIBlockLCP_correct A b G c hPneg t_rst2 hfr_rst2 hev_rst2
      have hexec_mid23 : Execution prog (fun st => st.memory.AllData P_out)
          (m_ret2.atPC pcBounded2) (k_rst2 + k_asm3) (t_pre3.atPC pcCall3) :=
        ((e_rst2.seq e_asm3).compile_correct hcode_mid23).weaken
          (fun _ h j => hcall_out _ (h j))
      have hk_mid23_bound :
          k_rst2 + k_asm3 ≤
            resetBoundCoef pLP cLP eLP * S ^ E_tot + 1950 * S ^ E_tot := by
        have h1 : k_rst2 ≤ resetBoundCoef pLP cLP eLP * S ^ E_tot :=
          (hk_rst2 : k_rst2 ≤ resetBoundCoef pLP cLP eLP * S ^ (clearExp eLP + 1)).trans
            (mul_pow_le_qpStepExp hS1 heRst)
        have h2 : k_asm3 ≤ 1950 * S ^ E_tot :=
          (hk_asm3 : k_asm3 ≤ 1950 * S ^ 4).trans (mul_pow_le_qpStepExp hS1 he4)
        linarith only [h1, h2]
      -- Call 3: pLCP on `(aviBlockMatrix A G, aviBlockVec c b)`
      obtain ⟨k_lcp, tr_lcp, htr_lcp, hk_lcp, hbits_lcp, hout_lcp⟩ := hLCP
      let N := d + (d + m)
      let f3 := Call.oddFrame t_pre3
      have hf3_call : f3.AllData P_call := fun j => hfr_pre3.allData (2 * j + 1)
      have hexec_virt3 : Execution pLCP
          (fun st => (fun d => ∀ j, P_call (d j)) (Call.pack st.memory f3).data)
          (start [N] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b)))
          k_lcp (tr_lcp (Fin.last k_lcp)) :=
        Execution.of_trace htr_lcp (fun i => Call.pack_allData _ f3 (hbits_lcp i) hf3_call)
      obtain ⟨l_sub3, hl_sub3, hexec_sub3_raw⟩ :=
        Call.simulate_execution (good := fun d => ∀ j, P_call (d j)) hcode_sub3 hexec_virt3
      have himg_start3 :
          Call.image f3 (retAVI pcOpt3 pcDead3) (Layout.addr pLCP Call.width pcCall3)
            (start [N] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))) =
            t_pre3.atPC pcCall3 := by
        change (Call.pack
          (start [N] (lcpInput (aviBlockMatrix A G) (aviBlockVec c b))).memory f3).atPC
          (Layout.addr pLCP Call.width pcCall3 0) = t_pre3.atPC pcCall3
        rw [Layout.addr_zero, hpack_pre3]
      rw [himg_start3] at hexec_sub3_raw
      have hexec_sub3 : Execution prog (fun st => st.memory.AllData P_out)
          (t_pre3.atPC pcCall3) l_sub3
          (Call.image f3 (retAVI pcOpt3 pcDead3) (Layout.addr pLCP Call.width pcCall3)
            (tr_lcp (Fin.last k_lcp))) :=
        hexec_sub3_raw.weaken (fun _ h j => hcall_out _ (h j))
      let s_end3 := tr_lcp (Fin.last k_lcp)
      let m_ret3 := Call.pack s_end3.memory f3
      have hm_ret3_call : m_ret3.AllData P_call :=
        Call.pack_allData s_end3.memory f3 (hbits_lcp (Fin.last k_lcp)) hf3_call
      have hfr_ret3 : QPFrameState A b G c P_call m_ret3 :=
        QPFrameState.preserve_scratch hfr_pre3 hm_ret3_call
          (fun i hodd _ _ => by
            have : 2 * (i / 2) + 1 = i := by omega
            rw [← this]; simp [m_ret3, f3, Call.oddFrame])
          (fun r hodd _ _ _ _ _ _ _ _ _ => by
            have : 2 * (r / 2) + 1 = r := by omega
            rw [← this]; simp [m_ret3, f3, Call.oddFrame])
      have hl_sub3_bound : l_sub3 ≤ (2 * (cLCP * 3 ^ eLCP)) * S ^ E_tot := by
        have hNS : N + 1 ≤ 3 * S := by dsimp [N, S]; omega
        have hpow : (N + 1) ^ eLCP ≤ 3 ^ eLCP * S ^ E_tot := by
          calc
            (N + 1) ^ eLCP ≤ (3 * S) ^ eLCP := Nat.pow_le_pow_left hNS eLCP
            _ = 3 ^ eLCP * S ^ eLCP := Nat.mul_pow 3 S eLCP
            _ ≤ 3 ^ eLCP * S ^ E_tot := mul_pow_le_qpStepExp hS1 heLCP_tot
        have hk3 : k_lcp ≤ (cLCP * 3 ^ eLCP) * S ^ E_tot := by
          calc
            k_lcp ≤ cLCP * (N + 1) ^ eLCP := hk_lcp
            _ ≤ cLCP * (3 ^ eLCP * S ^ E_tot) := Nat.mul_le_mul_left cLCP hpow
            _ = (cLCP * 3 ^ eLCP) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
        calc
          l_sub3 ≤ 2 * k_lcp := hl_sub3
          _ ≤ 2 * ((cLCP * 3 ^ eLCP) * S ^ E_tot) := Nat.mul_le_mul_left 2 hk3
          _ = (2 * (cLCP * 3 ^ eLCP)) * S ^ E_tot := (Nat.mul_assoc _ _ _).symm
      rcases hout_lcp with ⟨hout3_0, hsol3⟩ | ⟨_, hcert3⟩
      · -- Stage 3 LCP solution (`tag = 0`): unpack primal-KKT pair `(x, μ)` and halt with tag `1`
        have himg_end3 :
            Call.image f3 (retAVI pcOpt3 pcDead3) (Layout.addr pLCP Call.width pcCall3) s_end3 =
              m_ret3.atPC pcOpt3 := by
          simp [Call.image, Call.position, s_end3, hout3_0, retAVI, m_ret3]
        rw [himg_end3] at hexec_sub3
        obtain ⟨t_epi3, k_epi3, hk_epi3, e_epi3, hdiff_x, hcopy_mu⟩ :=
          unpackAVIKKTAndExport_correct hcall_out hsub_out m_ret3 hfr_ret3
        have hexec_epi3 := e_epi3.compile_correct hcode_epiOpt3
        let st_final : State K := ⟨pcHalt1, t_epi3.data, t_epi3.index, some 1⟩
        have hexec_halt1 : Execution prog (fun st => st.memory.AllData P_out)
            (t_epi3.atPC pcHalt1) 1 st_final :=
          Execution.halt_at hhalt1_at e_epi3.safe_end e_epi3.safe_end
        have hexec_all :=
          ((((((hexec_pre1.append hexec_sub1).append hexec_mid12).append hexec_sub2).append
            hexec_mid23).append hexec_sub3).append hexec_epi3).append hexec_halt1
        obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
        refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
        · have hk_epi3' : k_epi3 ≤ 60 * S ^ E_tot :=
            (hk_epi3 : k_epi3 ≤ 60 * S ^ 1).trans (mul_pow_le_qpStepExp hS1 he1)
          unfold polyBound qpStepCoef
          change ((k_init + k_asm1) + l_sub1 + (k_save + (k_rst1 + k_asm2)) + l_sub2 +
              (k_rst2 + k_asm3) + l_sub3 + k_epi3 + 1) ≤
            (2 * cLP + 2 * (cLP * 4 ^ eLP) + 2 * (cLCP * 3 ^ eLCP) +
              2 * resetBoundCoef pLP cLP eLP + 3100) * S ^ E_tot
          have hsum_le :
              (k_init + k_asm1) + l_sub1 + (k_save + (k_rst1 + k_asm2)) + l_sub2 +
                (k_rst2 + k_asm3) + l_sub3 + k_epi3 + 1 ≤
              (2 * cLP) * S ^ E_tot + (2 * (cLP * 4 ^ eLP)) * S ^ E_tot +
                (2 * (cLCP * 3 ^ eLCP)) * S ^ E_tot +
                (2 * resetBoundCoef pLP cLP eLP) * S ^ E_tot + 3100 * S ^ E_tot := by
            have h2rst :
                resetBoundCoef pLP cLP eLP * S ^ E_tot +
                  resetBoundCoef pLP cLP eLP * S ^ E_tot =
                  (2 * resetBoundCoef pLP cLP eLP) * S ^ E_tot := by ring
            linarith only [hk_pre1_bound, hl_sub1_bound, hk_mid12_bound, hl_sub2_bound,
              hk_mid23_bound, hl_sub3_bound, hk_epi3', hSE_pos, h2rst]
          refine hsum_le.trans ?_
          linarith
        · rw [hend_tot]
          refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          have hkkt := avi_kkt_of_blockMonotoneLCP hsol3
          have hx_eq : readVector st_final 0 d =
              unpackPos (readVector s_end3 0 N) - unpackNeg (readVector s_end3 0 N) := by
            funext i
            change t_epi3.data (0 + i.val) = _
            rw [Nat.zero_add, hdiff_x i.val i.isLt]
            simp [m_ret3, State.memory, readVector, unpackPos, unpackNeg]
          have hmu_eq : readVector st_final d m = unpackMul (readVector s_end3 0 N) := by
            funext k
            change t_epi3.data (d + k.val) = _
            rw [hcopy_mu k.val k.isLt]
            simp [m_ret3, State.memory, readVector, unpackMul]
          rw [hx_eq, hmu_eq]
          exact hkkt
      · -- Impossible branch: `MonotoneLCPCertificate` excluded by feasibility + no recession ray
        exact False.elim
          ((aviBlockLCP_no_certificate_of_feasible_no_recessionRay hSymm hPSD hx0_feas hno_ray).1
            ⟨readVector s_end3 0 N, hcert3⟩)
  · -- Stage 1 certificate (`tag = 1`): export Farkas certificate `y` and halt with tag `0`
    have himg_end1 :
        Call.image f1 (retAVI pcFeas1 pcCert1) (Layout.addr pLP Call.width pcCall1) s_end1 =
          m_ret1.atPC pcCert1 := by
      simp [Call.image, Call.position, s_end1, hout1_1, retAVI, m_ret1]
    rw [himg_end1] at hexec_sub1
    have hm_ret1_out : m_ret1.AllData P_out := fun j => hcall_out _ (hm_ret1_call j)
    obtain ⟨t_epi1, k_epi1, hk_epi1, e_epi1, hexp_y⟩ :=
      exportEvenVector_correct (countReg := 11) (outOddReg := 41)
        (by decide) (by decide) m_ret1
        (by rw [hfr_ret1.idxOutOdd]; omega)
        (by rw [hfr_ret1.idxM, hfr_ret1.idxOutOdd]; omega) hm_ret1_out
    rw [hfr_ret1.idxM] at hk_epi1 hexp_y
    have hexec_epi1 := e_epi1.compile_correct hcode_epiCert1
    let st_final : State K := ⟨pcHalt0, t_epi1.data, t_epi1.index, some 0⟩
    have hexec_halt0 : Execution prog (fun st => st.memory.AllData P_out)
        (t_epi1.atPC pcHalt0) 1 st_final :=
      Execution.halt_at hhalt0_at e_epi1.safe_end e_epi1.safe_end
    have hexec_all := ((hexec_pre1.append hexec_sub1).append hexec_epi1).append hexec_halt0
    obtain ⟨trace_tot, htr_tot, hend_tot, hsafe_tot⟩ := hexec_all.to_trace
    refine ⟨_, trace_tot, htr_tot, ?_, hsafe_tot, ?_⟩
    · have hk_epi1' : k_epi1 ≤ 18 * S ^ E_tot := by
        have h1 : k_epi1 ≤ 18 * S ^ 1 := by rw [pow_one]; dsimp [S]; omega
        exact h1.trans (mul_pow_le_qpStepExp hS1 he1)
      unfold polyBound qpStepCoef
      change (k_init + k_asm1) + l_sub1 + k_epi1 + 1 ≤
        (2 * cLP + 2 * (cLP * 4 ^ eLP) + 2 * (cLCP * 3 ^ eLCP) +
          2 * resetBoundCoef pLP cLP eLP + 3100) * S ^ E_tot
      have hsum_le :
          (k_init + k_asm1) + l_sub1 + k_epi1 + 1 ≤
            (2 * cLP) * S ^ E_tot + 3100 * S ^ E_tot := by
        linarith only [hk_pre1_bound, hl_sub1_bound, hk_epi1', hSE_pos]
      refine hsum_le.trans ?_
      have hnonneg :
          0 ≤ (2 * (cLP * 4 ^ eLP) + 2 * (cLCP * 3 ^ eLCP) +
            2 * resetBoundCoef pLP cLP eLP) * S ^ E_tot :=
        Nat.zero_le _
      linarith
    · rw [hend_tot]
      refine Or.inl ⟨rfl, ?_⟩
      have hy_eq : readVector st_final 0 m = readVector s_end1 0 m := by
        funext k
        change t_epi1.data (0 + k.val) = _
        rw [Nat.zero_add, hexp_y k.val k.isLt]
        simp [m_ret1, State.memory, readVector]
      rwa [hy_eq]

/-- Uniform ordered-field specification for a concrete LP Feasibility `Program` `p` with step-bound
parameters `(c, e)`. -/
def OrderedFieldLPFeasibilitySolver (p : Program) (c e : Nat) : Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K),
        ∃ (k : Nat) (t : Fin (k + 1) → State K),
          Trace p (start [m, d] (lpInput A b)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          NormalizedLPFeasibilityOutput A b (t (Fin.last k))

/-- Uniform ordered-field specification for a concrete Convex QP `Program` `p` with step-bound
parameters `(c, e)`. -/
def OrderedFieldConvexQPSolver (p : Program) (c e : Nat) : Prop :=
  ∀ (K : Type) [Field K] [LinearOrder K] [IsStrictOrderedRing K],
    ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) K) (b : Fin m → K)
        (G : Matrix (Fin d) (Fin d) K) (cVec : Fin d → K),
        G.IsSymm → IsMonotoneMatrix G →
        ∃ (k : Nat) (t : Fin (k + 1) → State K),
          Trace p (start [m, d] (qpInput A b G cVec)) k t ∧
          k ≤ polyBound c e (m + d) ∧
          ConvexQPOutput A b G cVec (t (Fin.last k))

/-- **Uniform Ordered-Field RAM Compiler: LP Feasibility + Monotone LCP ⇒ General Convex QP
(`Corollary 6.2(2)`)**:
Any strongly polynomial uniform ordered-field RAM solvers for linear feasibility (`Theorem 1.1`)
and Monotone LCP (`Theorem 6.1`) compile into a single strongly polynomial uniform ordered-field
RAM program solving General Convex Quadratic Programming over every ordered field `K`. -/
theorem compileConvexQP_orderedField
    (pLP : Program) (cLP eLP : Nat)
    (pLCP : Program) (cLCP eLCP : Nat)
    (hpLP : OrderedFieldLPFeasibilitySolver pLP cLP eLP)
    (hpLCP : OrderedFieldMonotoneLCPSolver pLCP cLCP eLCP) :
    OrderedFieldConvexQPSolver (compileConvexQP pLP cLP eLP pLCP)
      (qpStepCoef pLP cLP eLP cLCP eLCP) (qpStepExp eLP eLCP) := by
  intro K _ _ _ m d hm hd A b G cVec hSymm hPSD
  obtain ⟨k₁, tr₁, htr₁, hk₁, hout₁⟩ := hpLP K m d hm hd A b
  obtain ⟨k₂, tr₂, htr₂, hk₂, hout₂⟩ :=
    hpLP K (((m + d) + d) + 1) d (by omega) hd (qpRecessionMatrix A G cVec) (qpRecessionRHS K m d)
  obtain ⟨k₃, tr₃, htr₃, hk₃, hout₃⟩ :=
    hpLCP K (d + (d + m)) (by omega) (aviBlockMatrix A G) (aviBlockVec cVec b)
      (aviBlockMatrix_isMonotone A hPSD)
  obtain ⟨k_tot, trace_tot, htr_tot, hk_tot, _, hout_tot⟩ :=
    compileConvexQP_trace (P_call := fun _ => True) (P_out := fun _ => True)
      pLP cLP eLP pLCP cLCP eLCP A b G cVec hSymm hPSD
      trivial trivial (fun _ _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ _ _ => trivial)
      ⟨k₁, tr₁, htr₁, hk₁, fun _ _ => trivial, normalizedLPFeasibilityOutput_to_plain A b hout₁⟩
      ⟨k₂, tr₂, htr₂, hk₂, fun _ _ => trivial,
        normalizedLPFeasibilityOutput_to_plain _ _ hout₂⟩
      ⟨k₃, tr₃, htr₃, hk₃, fun _ _ => trivial, hout₃⟩
  exact ⟨k_tot, trace_tot, htr_tot, hk_tot, hout_tot⟩

theorem stronglyPolynomialOrderedFieldConvexQP_of_lp_and_monotoneLCP
    (hLP : StronglyPolynomialOrderedFieldLPFeasibility)
    (hLCP : StronglyPolynomialOrderedFieldMonotoneLCP) :
    StronglyPolynomialOrderedFieldConvexQP := by
  obtain ⟨pLP, cLP, eLP, hpLP⟩ := hLP
  obtain ⟨pLCP, cLCP, eLCP, hpLCP⟩ := hLCP
  exact ⟨compileConvexQP pLP cLP eLP pLCP,
    qpStepCoef pLP cLP eLP cLCP eLCP, qpStepExp eLP eLCP,
    compileConvexQP_orderedField pLP cLP eLP pLCP cLCP eLCP hpLP hpLCP⟩

/-- **Uniform Real RAM Compiler: Real LP Feasibility + Real Monotone LCP ⇒ Real Convex QP
(`Corollary 6.2(2)` over `ℝ`)**. -/
theorem stronglyPolynomialRealConvexQP_of_lp_and_monotoneLCP
    (hLP : StronglyPolynomialRealLPFeasibility)
    (hLCP : StronglyPolynomialRealMonotoneLCP) :
    StronglyPolynomialRealConvexQP := by
  obtain ⟨pLP, cLP, eLP, hpLP⟩ := hLP
  obtain ⟨pLCP, cLCP, eLCP, hpLCP⟩ := hLCP
  refine ⟨compileConvexQP pLP cLP eLP pLCP,
    qpStepCoef pLP cLP eLP cLCP eLCP, qpStepExp eLP eLCP, ?_⟩
  intro m d hm hd A b G cVec hSymm hPSD
  obtain ⟨k₁, tr₁, htr₁, hk₁, hout₁⟩ := hpLP m d hm hd A b
  obtain ⟨k₂, tr₂, htr₂, hk₂, hout₂⟩ :=
    hpLP (((m + d) + d) + 1) d (by omega) hd (qpRecessionMatrix A G cVec) (qpRecessionRHS ℝ m d)
  obtain ⟨k₃, tr₃, htr₃, hk₃, hout₃⟩ :=
    hpLCP (d + (d + m)) (by omega) (aviBlockMatrix A G) (aviBlockVec cVec b)
      (aviBlockMatrix_isMonotone A hPSD)
  obtain ⟨k_tot, trace_tot, htr_tot, hk_tot, _, hout_tot⟩ :=
    compileConvexQP_trace (P_call := fun _ => True) (P_out := fun _ => True)
      pLP cLP eLP pLCP cLCP eLCP A b G cVec hSymm hPSD
      trivial trivial (fun _ _ => trivial) (fun _ => trivial)
      (fun _ _ => trivial) (fun _ _ _ _ => trivial)
      ⟨k₁, tr₁, htr₁, hk₁, fun _ _ => trivial, normalizedLPFeasibilityOutput_to_plain A b hout₁⟩
      ⟨k₂, tr₂, htr₂, hk₂, fun _ _ => trivial,
        normalizedLPFeasibilityOutput_to_plain _ _ hout₂⟩
      ⟨k₃, tr₃, htr₃, hk₃, fun _ _ => trivial, hout₃⟩
  exact ⟨k_tot, trace_tot, htr_tot, hk_tot, hout_tot⟩

/-- **Uniform Rational RAM Compiler with Polynomial Intermediate Bit-Size Bounds:
Rational LP Feasibility + Rational Monotone LCP ⇒ Rational Convex QP (`Corollary 6.2(2)` over `ℚ`)**. -/
theorem compileConvexQP_rational
    (pLP : Program) (cLP eLP bCLP bELP : Nat)
    (pLCP : Program) (cLCP eLCP bCLCP bELCP : Nat)
    (hpLP : ∀ (m d : Nat), 0 < m → 0 < d →
      ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ),
        ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
          Trace pLP (start [m, d] (lpInput A b)) k t ∧
          k ≤ polyBound cLP eLP (m + d) ∧
          (∀ i, scalarBound (polyBound bCLP bELP (totalBits (lpInput A b))) (t i)) ∧
          LPFeasibilityOutput A b (t (Fin.last k)))
    (hpLCP : ∀ (N : Nat), 0 < N → ∀ (M : Matrix (Fin N) (Fin N) ℚ) (q : Fin N → ℚ),
      IsMonotoneMatrix M →
      ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
        Trace pLCP (start [N] (lcpInput M q)) k t ∧
        k ≤ polyBound cLCP eLCP N ∧
        (∀ i, scalarBound (polyBound bCLCP bELCP (totalBits (lcpInput M q))) (t i)) ∧
        MonotoneLCPOutput M q (t (Fin.last k))) :
    ∃ (outBC outBE : Nat),
      ∀ (m d : Nat), 0 < m → 0 < d →
        ∀ (A : Matrix (Fin m) (Fin d) ℚ) (b : Fin m → ℚ)
          (G : Matrix (Fin d) (Fin d) ℚ) (cVec : Fin d → ℚ),
          G.IsSymm → IsMonotoneMatrix G →
          ∃ (k : Nat) (t : Fin (k + 1) → State ℚ),
            Trace (compileConvexQP pLP cLP eLP pLCP) (start [m, d] (qpInput A b G cVec)) k t ∧
            k ≤ polyBound (qpStepCoef pLP cLP eLP cLCP eLCP) (qpStepExp eLP eLCP) (m + d) ∧
            (∀ i, scalarBound (polyBound outBC outBE (totalBits (qpInput A b G cVec))) (t i)) ∧
            ConvexQPOutput A b G cVec (t (Fin.last k)) := by
  let callBC := bCLP + bCLP * 9 ^ bELP + bCLCP * 25 ^ bELCP + 4
  let callBE := max (max bELP (bELP * 3)) (max (bELCP * 3) 1)
  let outBC := 7 * (callBC + 1)
  let outBE := callBE
  refine ⟨outBC, outBE, ?_⟩
  intro m d hm hd A b G cVec hSymm hPSD
  let T := totalBits (qpInput A b G cVec)
  let B_call := polyBound callBC callBE T
  let B_out := polyBound outBC outBE T
  have hpow_le (p : Nat) (hp : p ≤ callBE) : (T + 1) ^ p ≤ (T + 1) ^ callBE :=
    Nat.pow_le_pow_right (by omega : 1 ≤ T + 1) hp
  have he_lp1 : bELP ≤ callBE := le_trans (le_max_left _ _) (le_max_left _ _)
  have he_lp2 : bELP * 3 ≤ callBE := le_trans (le_max_right _ _) (le_max_left _ _)
  have he_lcp : bELCP * 3 ≤ callBE := le_trans (le_max_left _ _) (le_max_right _ _)
  have he_1 : 1 ≤ callBE := le_trans (le_max_right _ _) (le_max_right _ _)
  obtain ⟨k₁, tr₁, htr₁, hk₁, hbits₁, hout₁⟩ := hpLP m d hm hd A b
  obtain ⟨k₂, tr₂, htr₂, hk₂, hbits₂, hout₂⟩ :=
    hpLP (((m + d) + d) + 1) d (by omega) hd (qpRecessionMatrix A G cVec) (qpRecessionRHS ℚ m d)
  obtain ⟨k₃, tr₃, htr₃, hk₃, hbits₃, hout₃⟩ :=
    hpLCP (d + (d + m)) (by omega) (aviBlockMatrix A G) (aviBlockVec cVec b)
      (aviBlockMatrix_isMonotone A hPSD)
  have hT3_le : T + 3 ≤ B_call := by
    have h1 : T + 3 ≤ 4 * (T + 1) ^ 1 := by rw [pow_one]; omega
    have h2 : 4 * (T + 1) ^ 1 ≤ 4 * (T + 1) ^ callBE := Nat.mul_le_mul_left 4 (hpow_le 1 he_1)
    have h3 : 4 * (T + 1) ^ callBE ≤ callBC * (T + 1) ^ callBE :=
      Nat.mul_le_mul_right _ (by dsimp [callBC]; omega)
    exact h1.trans (h2.trans h3)
  have hB1_le : polyBound bCLP bELP (totalBits (lpInput A b)) ≤ B_call := by
    have h1 : polyBound bCLP bELP (totalBits (lpInput A b)) ≤ polyBound bCLP bELP T :=
      polyBound_mono (totalBits_initialLP_le A b G cVec)
    have h2 : bCLP * (T + 1) ^ bELP ≤ bCLP * (T + 1) ^ callBE :=
      Nat.mul_le_mul_left bCLP (hpow_le bELP he_lp1)
    have h3 : bCLP * (T + 1) ^ callBE ≤ callBC * (T + 1) ^ callBE :=
      Nat.mul_le_mul_right _ (by dsimp [callBC]; omega)
    exact h1.trans (h2.trans h3)
  have hB2_le :
      polyBound bCLP bELP
        (totalBits (lpInput (qpRecessionMatrix A G cVec) (qpRecessionRHS ℚ m d))) ≤ B_call := by
    have h1 := (polyBound_mono (c := bCLP) (e := bELP)
      (totalBits_qpRecession_le hm hd A b G cVec)).trans
      (polyBound_comp_le bCLP bELP 8 3 T)
    have h2 : (bCLP * 9 ^ bELP) * (T + 1) ^ (bELP * 3) ≤
        (bCLP * 9 ^ bELP) * (T + 1) ^ callBE :=
      Nat.mul_le_mul_left _ (hpow_le (bELP * 3) he_lp2)
    have h3 : (bCLP * 9 ^ bELP) * (T + 1) ^ callBE ≤ callBC * (T + 1) ^ callBE :=
      Nat.mul_le_mul_right _ (by dsimp [callBC]; omega)
    exact h1.trans (h2.trans h3)
  have hB3_le :
      polyBound bCLCP bELCP
        (totalBits (lcpInput (aviBlockMatrix A G) (aviBlockVec cVec b))) ≤ B_call := by
    have h1 := (polyBound_mono (c := bCLCP) (e := bELCP)
      (totalBits_aviBlockLCP_le hm hd A b G cVec)).trans
      (polyBound_comp_le bCLCP bELCP 24 3 T)
    have h2 : (bCLCP * 25 ^ bELCP) * (T + 1) ^ (bELCP * 3) ≤
        (bCLCP * 25 ^ bELCP) * (T + 1) ^ callBE :=
      Nat.mul_le_mul_left _ (hpow_le (bELCP * 3) he_lcp)
    have h3 : (bCLCP * 25 ^ bELCP) * (T + 1) ^ callBE ≤ callBC * (T + 1) ^ callBE :=
      Nat.mul_le_mul_right _ (by dsimp [callBC]; omega)
    exact h1.trans (h2.trans h3)
  have hBcall_out : 4 * B_call + 3 ≤ B_out := by
    have h7 : 4 * B_call + 3 ≤ polyBound 7 1 B_call := by simp only [polyBound, pow_one]; omega
    have hc := polyBound_comp_le 7 1 callBC callBE T
    simp only [pow_one, Nat.one_mul] at hc
    exact h7.trans hc
  exact compileConvexQP_trace
    (P_call := fun q => ratBits q ≤ B_call)
    (P_out := fun q => ratBits q ≤ B_out)
    pLP cLP eLP pLCP cLCP eLCP A b G cVec hSymm hPSD
    (by rw [ratBits_zero]; omega)
    (by rw [ratBits_neg_one]; omega)
    (fun x hx => by simpa [ratBits_neg] using hx)
    (start_allData_ratBits (by omega : 3 ≤ B_call) ((Nat.le_add_right T 3).trans hT3_le))
    (fun _ hx => hx.trans (by omega : B_call ≤ B_out))
    (fun x y hx hy => (ratBits_sub_le x y).trans (by omega))
    ⟨k₁, tr₁, htr₁, hk₁, fun i j => (hbits₁ i j).trans hB1_le, hout₁⟩
    ⟨k₂, tr₂, htr₂, hk₂, fun i j => (hbits₂ i j).trans hB2_le, hout₂⟩
    ⟨k₃, tr₃, htr₃, hk₃, fun i j => (hbits₃ i j).trans hB3_le, hout₃⟩

theorem stronglyPolynomialRationalConvexQP_of_lp_and_monotoneLCP
    (hLP : StronglyPolynomialRationalLPFeasibility)
    (hLCP : StronglyPolynomialRationalMonotoneLCP) :
    StronglyPolynomialRationalConvexQP := by
  obtain ⟨pLP, cLP, eLP, bCLP, bELP, hpLP⟩ := hLP
  obtain ⟨pLCP, cLCP, eLCP, bCLCP, bELCP, hpLCP⟩ := hLCP
  obtain ⟨outBC, outBE, hout⟩ :=
    compileConvexQP_rational pLP cLP eLP bCLP bELP pLCP cLCP eLCP bCLCP bELCP hpLP hpLCP
  exact ⟨compileConvexQP pLP cLP eLP pLCP,
    qpStepCoef pLP cLP eLP cLCP eLCP, qpStepExp eLP eLCP, outBC, outBE, hout⟩

end ConvexQPCompiler

end TruthMines.StronglyPolynomialConvexOptimization
