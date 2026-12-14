import TruthMines.BitLevelMatrixMultiplication.ShortWordRAMTimeSpace

/-!
# Multi-Gate Elimination Over Arbitrary Fields and Unrestricted-Workspace Short-Word-RAM Lower Bounds

This module advances Wave 5 across both core frontiers of `BitLevelMatrixMultiplication`:

1. **Characteristic-Free Multi-Gate Elimination for Arbitrary-Depth, Heterogeneous Unbounded-Fan-In
   Functional Circuits (`unboundedFuncCircuit_linear_subst_lower`,
   `unboundedFuncCircuit_triMatMul_ge_substitution`,
   `unboundedFuncCircuit_matMul_ge_two_mul_sq_sub`)**:
   Over **every** field `K` (including `𝔽₂` and every finite field `𝔽_q`, where Frobenius aliasing
   `x ^ q = x` invalidates Strassen homogenization, and with **no** depth or fan-in restriction —
   extending the fan-in-2 `𝔽₂` `2 n² - n` substitution baseline in Obuchi, 2026,
   DOI `10.5281/zenodo.24809595`, Lemma 2.1, to arbitrary fields `Field K`, all three rectangular
   orientations `⟨P, Q, R⟩`, and heterogeneous unbounded-fan-in `UnboundedFuncCircuit` / depth-3
   `Σ Π^{[d]} Σ` circuits): whereas fan-in-2 elimination can force a wire of `L₁ · L₂` to any
   constant `c` and stay affine (`c · L₂`), fan-in `d ≥ 3` would leave a degree-`(d - 1)` product
   `c · ∏ L_w` for `c ≠ 0`; `UnboundedFuncCircuit.eliminateAt_exists` instead zeroes an active wire
   (`0 * ∏ = 0`) of the topologically minimal `V`-dependent product gate so the entire `d`-ary gate
   collapses with zero auxiliary gates. Combining outer-row/column elimination, post-annihilation
   inner-slice specialization (`triMatMul_peel_inner_R`), and characteristic-free discrete 2-jet
   extraction proves `max ((P + R - 1) * Q) (max ((P + Q - 1) * R) ((Q + R - 1) * P)) ≤ C.size`
   (`2 * n ^ 2 - n ≤ C.size` for `n × n`) across `UnboundedFuncCircuit`, depth-3 `Σ Π^{[d]} Σ`,
   `SixVsSeven.Circuit`, general `𝔽_q` functional circuits, and shift-free 2-adic Word-RAM programs
   (`noShiftWordRAM_nonlinear_gates_ge_two_mul_sq_sub`).

2. **Sharp `(3 / 4) ^ M` Fan-In-2 Affine Agreement & Single-Inequality Ceiling
   (`sixVsSeven_exists_affine_agreement_three_fourths`, `fanInTwo_singleGate_agreement_barrier`)**:
   Proves `3 ^ M * |agree| ≤ 4 ^ M * |affineAgree|` for fan-in-2 XOR–AND circuits alongside the
   arithmetic certificate `3 ^ 5 * 2 ^ 2 < 4 ^ 5` (`(3 / 4) / log₂(4 / 3) ≈ 1.807 < 15 / 8 = 1.875 < 2`),
   showing that for `n ≥ 12` the displayed single-affine-map agreement inequality alone is already
   satisfied at `M < 2 * n ^ 2 - n` (whereas combining gate-elimination/projection moves with
   subspace agreement can cross `2 n²` for fan-in-2 over `𝔽₂`, cf. Obuchi, 2026).

3. **Unrestricted-`Θ(n²)`-Workspace (Infinite `Int → BitVec W` Memory + Rewritable Outputs)
   Word-RAM Lower Bounds (`unrestrictedWorkspace_shiftFree_trace_tradeoff`,
   `obliviousControl_minimalInstr_mul_and_steps_lower`,
   `obliviousControl_fullStd_bitComplexity_lower`,
   `obliviousControl_fullStd_multiBit_wordOps_lower`,
   `obliviousControlAddr_fullStd_multiBit_wordOps_lower`)**:
   Removes all workspace-size and write-once-output restrictions (`IntMatMulProblem.SolvedBy` and
   `IntMatMulProblem.SolvedByStd` on full `Int → BitVec W` memory, above the universal output-writing
   baseline `n ^ 2 + 1 ≤ t` of `intMatMul_solvedByStd_steps_ge_sq`):
   - For any shift-and-division-free `StdInstr` (or minimal `Instr`) program at any word length
     `W ≥ 1`, dynamic 2-adic trace extraction proves the adaptive trace–multiplication trade-off
     `3 ^ M_nl * 2 ^ (n ^ 2 - n ^ 2 / 4) ≤ |Traces| * 4 ^ M_nl * 2 ^ (2 * n)`, and for
     control-and-address-oblivious programs proves `2 * n ^ 2 - n ≤ traceNonlinearCount tr` and
     `3 * n ^ 2 - n + 1 ≤ t + P₀.length` on `Instr` (certified non-vacuous by
     `uniformCubicMatMulProg_controlTrace_oblivious`).
   - For `udiv`-free `StdInstr` programs with input-independent control, memory addresses, and shift
     amounts (`execFullStdTrace`), Boyar–Peralta 1-AND-per-bit ripple-carry compilation (cf.
     Boyar–Peralta, *Theoret. Comput. Sci.* 411(26–28):2572–2580, 2010) proves
     `2 * n ^ 2 - n ≤ 2 * W * T_addSubBit + 2 * W ^ 2 * T_mul` at every `W ≥ 1` (witnessed by
     `quadraticPackedMatMulProg_fullStdTrace_oblivious`).
   - For the **complete** `StdInstr` ISA (**including `udiv`, `mul`, `shl`, `shr`**) whenever
     `2 * (n + 1) ≤ 2 ^ W`, multi-bit `𝔽₂`-linear independence of all `n ^ 2 * (⌊log₂ n⌋ + 1)`
     output bit functions modulo affine input combinations proves
     `n ^ 2 * (Nat.log2 n + 1) ≤ W * tr.countP FullStdTraceEvent.isNonlinearWordOp` under fixed
     control/addresses/shift-amounts (`{one, const, bitXor, shl, shr, load, store, bltz}` free;
     `.mul` and `.udiv` charged only `W`, forcing `Ω(n²)` nonlinear word operations at
     `W = Θ(log n)` and `Ω(n^{2 - γ})` at `W = Θ(n^γ log n)`), and
     `n ^ 2 * (Nat.log2 n + 1) ≤ W * tr.countP ControlAddrStdEvent.isNonXorWord` under **pure
     control-and-address obliviousness** (`execControlAddrStdTrace`, allowing shift amounts in
     `shl`/`shr` to depend arbitrarily on input values).

4. **Uniform Fixed-Program Workspace Tightness (`uniformCubicMatMulProg_solvesStdWorkspace`,
   `uniformCubicMatMulProg_solvesStdWorkspace_at_shortWordSchedule`,
   `uniformQuadraticMatMulProg_solvesStdWorkspace`)**:
   Upgrades the single fixed `37`-instruction `uniformCubicMatMulProg.map Instr.toStd` (`15`
   workspace registers `uniformCubicWorkSet` along `shortWordSchedule γ n`) and the single fixed
   `131`-instruction `uniformQuadraticMatMulProg κ` (`4 n + 100` workspace words
   `uniformQuadWorkSet n` in `100 n² + 100` steps at `W ≥ (4 κ + 12) n (⌊log₂ n⌋ + 1)`) to
   `IntMatMulSolvedByStdWorkspace`.
-/

set_option autoImplicit false

namespace TruthMines.BitLevelMatrixMultiplication

open scoped BigOperators Classical
open TruthMines.Core.ComputationalModels.WordRAM

/-! ## Section 1: Characteristic-Free Multi-Gate Elimination for `UnboundedFuncCircuit` -/

namespace AffineForm

/-- Substitute pure affine forms `σ : I → PureAffine K I'` for the inputs of an `AffineForm`
without introducing any gates. -/
def substInputs {K I I' : Type} [CommRing K] [Fintype I] {g : ℕ}
    (A : AffineForm K I g) (σ : I → PureAffine K I') : AffineForm K I' g where
  const := A.const + ∑ i : I, A.lin i * (σ i).const
  lin i' := ∑ i : I, A.lin i * (σ i).lin i'
  gat := A.gat

lemma evalBelow_substInputs {K I I' : Type} [CommRing K] [Fintype I] [Fintype I'] {g : ℕ}
    (A : AffineForm K I g) (σ : I → PureAffine K I') (x' : I' → K) (bound : ℕ)
    (v : (j : Fin g) → j.val < bound → K) :
    (A.substInputs σ).evalBelow x' bound v =
      A.evalBelow (fun i => (σ i).eval x') bound v := by
  unfold substInputs evalBelow PureAffine.eval
  have hlin :
      (∑ i' : I', (∑ i : I, A.lin i * (σ i).lin i') * x' i') =
        ∑ i : I, A.lin i * (∑ i' : I', (σ i).lin i' * x' i') := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  rw [hlin]
  have hcomb :
      (∑ i : I, A.lin i * (σ i).const) +
          (∑ i : I, A.lin i * (∑ i' : I', (σ i).lin i' * x' i')) =
        ∑ i : I, A.lin i * ((σ i).const + ∑ i' : I', (σ i).lin i' * x' i') := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [add_assoc A.const, hcomb]

end AffineForm

private lemma pureAffine_eval_singleVec {K I : Type} [CommRing K] [Fintype I] [DecidableEq I]
    (i₀ : I) (x : I → K) :
    ({ const := (0 : K), lin := singleVec i₀ } : PureAffine K I).eval x = x i₀ := by
  unfold PureAffine.eval singleVec
  rw [zero_add, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi; simp [hi]
  · intro habs; exact (habs (Finset.mem_univ i₀)).elim

namespace UnboundedFuncCircuit

/-- Zero-overhead affine input substitution `σ : I → PureAffine K I'` on an `UnboundedFuncCircuit`. -/
def substInputs {K I I' O : Type} [CommRing K] [Fintype I]
    (C : UnboundedFuncCircuit K I O) (σ : I → PureAffine K I') :
    UnboundedFuncCircuit K I' O where
  size := C.size
  fanIn := C.fanIn
  wire r w := (C.wire r w).substInputs σ
  out o := (C.out o).substInputs σ

@[simp]
lemma size_substInputs {K I I' O : Type} [CommRing K] [Fintype I]
    (C : UnboundedFuncCircuit K I O) (σ : I → PureAffine K I') :
    (C.substInputs σ).size = C.size := rfl

lemma gateVal_substInputs {K I I' O : Type} [CommRing K] [Fintype I] [Fintype I']
    (C : UnboundedFuncCircuit K I O) (σ : I → PureAffine K I') (x' : I' → K) (r : Fin C.size) :
    (C.substInputs σ).gateVal x' r = C.gateVal (fun i => (σ i).eval x') r := by
  have hgen : ∀ (n : ℕ) (r : Fin C.size), r.val = n →
      (C.substInputs σ).gateVal x' r = C.gateVal (fun i => (σ i).eval x') r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r hr
      let r' : Fin (C.substInputs σ).size := r
      change (C.substInputs σ).gateVal x' r' = C.gateVal (fun i => (σ i).eval x') r
      rw [gateVal.eq_def, gateVal.eq_def]
      refine Finset.prod_congr rfl fun w _ => ?_
      change ((C.wire r w).substInputs σ).evalBelow x' r.val
          (fun j _ => (C.substInputs σ).gateVal x' j) = _
      rw [AffineForm.evalBelow_substInputs]
      unfold AffineForm.evalBelow
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < r.val
      · simp only [hj, ↓reduceDIte]
        rw [ih j.val (hr ▸ hj) j rfl]
      · simp only [hj, ↓reduceDIte]
  exact hgen r.val r rfl

lemma outVal_substInputs {K I I' O : Type} [CommRing K] [Fintype I] [Fintype I']
    (C : UnboundedFuncCircuit K I O) (σ : I → PureAffine K I') (x' : I' → K) :
    (C.substInputs σ).outVal x' = C.outVal (fun i => (σ i).eval x') := by
  ext o
  unfold outVal
  change ((C.out o).substInputs σ).evalBelow x' C.size
      (fun j _ => (C.substInputs σ).gateVal x' j) = _
  rw [AffineForm.evalBelow_substInputs]
  unfold AffineForm.evalBelow
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < C.size
  · simp only [hj, ↓reduceDIte, gateVal_substInputs]
  · simp only [hj, ↓reduceDIte]

/-- Zero-overhead output reindexing `π : O' → O` on an `UnboundedFuncCircuit`. -/
def mapOutputs {K I O O' : Type} (C : UnboundedFuncCircuit K I O) (π : O' → O) :
    UnboundedFuncCircuit K I O' where
  size := C.size
  fanIn := C.fanIn
  wire := C.wire
  out o' := C.out (π o')

@[simp]
lemma size_mapOutputs {K I O O' : Type} (C : UnboundedFuncCircuit K I O) (π : O' → O) :
    (C.mapOutputs π).size = C.size := rfl

lemma outVal_mapOutputs {K I O O' : Type} [CommRing K] [Fintype I]
    (C : UnboundedFuncCircuit K I O) (π : O' → O) (x : I → K) (o' : O') :
    (C.mapOutputs π).outVal x o' = C.outVal x (π o') := by
  have hg : ∀ r : Fin C.size, (C.mapOutputs π).gateVal x r = C.gateVal x r := by
    intro r
    have hgen : ∀ (n : ℕ) (r : Fin C.size), r.val = n →
        (C.mapOutputs π).gateVal x r = C.gateVal x r := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro r hr
        let r' : Fin (C.mapOutputs π).size := r
        change (C.mapOutputs π).gateVal x r' = C.gateVal x r
        rw [gateVal.eq_def, gateVal.eq_def]
        refine Finset.prod_congr rfl fun w _ => ?_
        unfold AffineForm.evalBelow
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        change (if h : j.val < r.val then (C.wire r w).gat j * (C.mapOutputs π).gateVal x j else 0) = _
        by_cases hj : j.val < r.val
        · simp only [hj, ↓reduceDIte]; rw [ih j.val (hr ▸ hj) j rfl]
        · simp only [hj, ↓reduceDIte]
    exact hgen r.val r rfl
  unfold outVal
  change (C.out (π o')).evalBelow x C.size (fun j _ => (C.mapOutputs π).gateVal x j) =
    (C.out (π o')).evalBelow x C.size (fun j _ => C.gateVal x j)
  unfold AffineForm.evalBelow
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j.val < C.size
  · simp only [hj, ↓reduceDIte]; rw [hg j]
  · simp only [hj, ↓reduceDIte]

end UnboundedFuncCircuit


private lemma sum_sum_elim {K V U : Type} [AddCommMonoid K] [Fintype V] [Fintype U]
    (f : Sum V U → K) :
    (∑ x : Sum V U, f x) = (∑ a : V, f (.inl a)) + (∑ b : U, f (.inr b)) :=
  Fintype.sum_sum_type f

private lemma sum_V_split_at {K V : Type} [AddCommMonoid K] [Fintype V] [DecidableEq V]
    (a₀ : V) (f : V → K) :
    (∑ a : V, f a) = f a₀ + ∑ a' : {a : V // a ≠ a₀}, f a'.1 := by
  rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ a₀)]
  congr 1
  symm
  refine Finset.sum_bij
    (fun (a' : {a : V // a ≠ a₀}) _ => a'.1)
    (fun a' _ => Finset.mem_erase.mpr ⟨a'.2, Finset.mem_univ _⟩)
    (fun a₁ _ a₂ _ h => Subtype.ext h)
    (fun a ha => ⟨⟨a, (Finset.mem_erase.mp ha).1⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ => rfl)

private lemma gateVal_indep_of_no_V_below {K V U O : Type} [CommRing K]
    [Fintype V] [Fintype U] (C : UnboundedFuncCircuit K (Sum V U) O) (b : ℕ)
    (hno : ∀ (r : Fin C.size), r.val < b →
      ∀ (w : Fin (C.fanIn r)) (a : V), (C.wire r w).lin (.inl a) = 0)
    (v₁ v₂ : V → K) (u : U → K) :
    ∀ (r : Fin C.size), r.val < b →
      C.gateVal (Sum.elim v₁ u) r = C.gateVal (Sum.elim v₂ u) r := by
  have hgen : ∀ (n : ℕ) (r : Fin C.size), r.val = n → r.val < b →
      C.gateVal (Sum.elim v₁ u) r = C.gateVal (Sum.elim v₂ u) r := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro r hr hrb
      rw [UnboundedFuncCircuit.gateVal.eq_def, UnboundedFuncCircuit.gateVal.eq_def]
      refine Finset.prod_congr rfl fun w _ => ?_
      unfold AffineForm.evalBelow
      congr 1
      · congr 1
        rw [sum_sum_elim, sum_sum_elim]
        simp only [Sum.elim_inl, Sum.elim_inr]
        have hzero1 : (∑ a : V, (C.wire r w).lin (.inl a) * v₁ a) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [hno r hrb w a]
        have hzero2 : (∑ a : V, (C.wire r w).lin (.inl a) * v₂ a) = 0 :=
          Finset.sum_eq_zero fun a _ => by simp [hno r hrb w a]
        rw [hzero1, hzero2]
      · refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j.val < r.val
        · simp only [hj, ↓reduceDIte]
          rw [ih j.val (hr ▸ hj) j rfl (lt_trans hj hrb)]
        · simp only [hj, ↓reduceDIte]
  exact fun r hrb => hgen r.val r rfl hrb

/-- **Single-Step Unbounded-Fan-In Gate Annihilation Over Any Field `K`**:
If `r₀` is the topologically minimal gate of `C : UnboundedFuncCircuit K (Sum V U) O` having a
wire `w₀` with nonzero `V`-coefficient at `a₀ : V`, solving wire `w₀ = 0` for `a₀` expresses `a₀`
as `∑ a' ≠ a₀, λ a' * v' a' + κ u` (using only gates `< r₀`, which depend solely on `U`) and
annihilates the entire unbounded-fan-in product gate `r₀`, yielding a circuit `C'` of size
`C.size - 1`. -/
theorem UnboundedFuncCircuit.eliminateAt_exists {K V U O : Type} [Field K]
    [Fintype V] [DecidableEq V] [Fintype U]
    (C : UnboundedFuncCircuit K (Sum V U) O)
    (r₀ : Fin C.size) (w₀ : Fin (C.fanIn r₀)) (a₀ : V)
    (hmin : ∀ (r : Fin C.size), r.val < r₀.val →
      ∀ (w : Fin (C.fanIn r)) (a : V), (C.wire r w).lin (.inl a) = 0)
    (hα : (C.wire r₀ w₀).lin (.inl a₀) ≠ 0) :
    ∃ (C' : UnboundedFuncCircuit K (Sum {a : V // a ≠ a₀} U) O)
      (lam : {a : V // a ≠ a₀} → K) (kap : (U → K) → K),
      C'.size + 1 = C.size ∧
      ∀ (v' : {a : V // a ≠ a₀} → K) (u : U → K),
        C'.outVal (Sum.elim v' u) =
          C.outVal (Sum.elim
            (fun a => if h : a = a₀ then (∑ a', lam a' * v' a') + kap u else v' ⟨a, h⟩) u) := by
  let V' := {a : V // a ≠ a₀}
  let M : ℕ := C.size - 1
  have hM : M + 1 = C.size := Nat.sub_add_cancel (Nat.zero_lt_of_lt r₀.isLt)
  have hr₀_le : r₀.val ≤ M := by omega
  let α : K := (C.wire r₀ w₀).lin (.inl a₀)
  let W₀ := C.wire r₀ w₀
  let lam : V' → K := fun a' => - (α⁻¹ * W₀.lin (.inl a'.1))
  let Φ : AffineForm K (Sum V' U) M :=
    { const := - (α⁻¹ * W₀.const)
      lin := Sum.elim lam (fun b => - (α⁻¹ * W₀.lin (.inr b)))
      gat := fun j =>
        if hj : j.val < r₀.val then - (α⁻¹ * W₀.gat ⟨j.val, lt_trans hj r₀.isLt⟩) else 0 }
  let kap : (U → K) → K := fun u =>
    Φ.const + (∑ b : U, Φ.lin (.inr b) * u b) +
      ∑ j : Fin M, if hj : j.val < r₀.val then
        Φ.gat j * C.gateVal (Sum.elim 0 u) ⟨j.val, lt_trans hj r₀.isLt⟩
      else 0
  let elimAff (A : AffineForm K (Sum V U) C.size) : AffineForm K (Sum V' U) M :=
    let c := A.lin (.inl a₀)
    { const := A.const + c * Φ.const
      lin := Sum.elim
        (fun a' => A.lin (.inl a'.1) + c * Φ.lin (.inl a'))
        (fun b => A.lin (.inr b) + c * Φ.lin (.inr b))
      gat := fun j =>
        (if hj : j.val < r₀.val then A.gat ⟨j.val, lt_trans hj r₀.isLt⟩
         else A.gat ⟨j.val + 1, by omega⟩) + c * Φ.gat j }
  let fanIn' : Fin M → ℕ := fun j =>
    if hj : j.val < r₀.val then C.fanIn ⟨j.val, lt_trans hj r₀.isLt⟩
    else C.fanIn ⟨j.val + 1, by omega⟩
  let C' : UnboundedFuncCircuit K (Sum V' U) O :=
    { size := M
      fanIn := fanIn'
      wire := fun j w =>
        if hj : j.val < r₀.val then
          elimAff (C.wire ⟨j.val, lt_trans hj r₀.isLt⟩ ⟨w.val, by
            have hw := w.isLt; dsimp only [fanIn'] at hw; simp only [hj, ↓reduceDIte] at hw; exact hw⟩)
        else
          elimAff (C.wire ⟨j.val + 1, by omega⟩ ⟨w.val, by
            have hw := w.isLt; dsimp only [fanIn'] at hw; simp only [hj, ↓reduceDIte] at hw; exact hw⟩)
      out := fun o => elimAff (C.out o) }
  refine ⟨C', lam, kap, hM, fun v' u => ?_⟩
  let v_ext : V → K := fun a =>
    if h : a = a₀ then (∑ a' : V', lam a' * v' a') + kap u else v' ⟨a, h⟩
  have hv_ext_a₀ : v_ext a₀ = (∑ a' : V', lam a' * v' a') + kap u := by simp [v_ext]
  have hv_ext_ne : ∀ a' : V', v_ext a'.1 = v' a' := fun a' => by simp [v_ext, a'.2]
  have hearly : ∀ (j : Fin C.size), j.val < r₀.val →
      C.gateVal (Sum.elim v_ext u) j = C.gateVal (Sum.elim 0 u) j :=
    gateVal_indep_of_no_V_below C r₀.val hmin v_ext 0 u
  -- Show gate `r₀` evaluates to `0` on `Sum.elim v_ext u` because wire `w₀` vanishes!
  have hw₀_zero :
      W₀.evalBelow (Sum.elim v_ext u) r₀.val (fun j _ => C.gateVal (Sum.elim v_ext u) j) = 0 := by
    unfold AffineForm.evalBelow
    rw [sum_sum_elim, sum_V_split_at a₀]
    simp only [Sum.elim_inl, Sum.elim_inr, hv_ext_ne]
    have hg_eq :
        (∑ j : Fin C.size, if h : j.val < r₀.val then W₀.gat j * C.gateVal (Sum.elim v_ext u) j else 0) =
          ∑ j : Fin M, if hj : j.val < r₀.val then
            W₀.gat ⟨j.val, lt_trans hj r₀.isLt⟩ * C.gateVal (Sum.elim 0 u) ⟨j.val, lt_trans hj r₀.isLt⟩
          else 0 := by
      have hsub1 :
          (∑ j : Fin C.size, if h : j.val < r₀.val then W₀.gat j * C.gateVal (Sum.elim v_ext u) j else 0) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin C.size => j.val < r₀.val),
              W₀.gat j * C.gateVal (Sum.elim 0 u) j := by
        simp only [dite_eq_ite]
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [hearly j (Finset.mem_filter.mp hj).2]
      have hsub2 :
          (∑ j : Fin M, if hj : j.val < r₀.val then
              W₀.gat ⟨j.val, lt_trans hj r₀.isLt⟩ * C.gateVal (Sum.elim 0 u) ⟨j.val, lt_trans hj r₀.isLt⟩
            else 0) =
            ∑ j ∈ (Finset.univ.filter (fun j : Fin M => j.val < r₀.val)).attach,
              W₀.gat ⟨j.1.val, lt_trans (Finset.mem_filter.mp j.2).2 r₀.isLt⟩ *
                C.gateVal (Sum.elim 0 u) ⟨j.1.val, lt_trans (Finset.mem_filter.mp j.2).2 r₀.isLt⟩ := by
        rw [← Finset.sum_attach Finset.univ]
        have h3 :
            (∑ j ∈ (Finset.univ : Finset (Fin M)).attach,
                if hj : j.1.val < r₀.val then
                  W₀.gat ⟨j.1.val, lt_trans hj r₀.isLt⟩ *
                    C.gateVal (Sum.elim 0 u) ⟨j.1.val, lt_trans hj r₀.isLt⟩
                else 0) =
              ∑ j ∈ (Finset.univ.filter (fun j : Fin M => j.val < r₀.val)).attach,
                W₀.gat ⟨j.1.val, lt_trans (Finset.mem_filter.mp j.2).2 r₀.isLt⟩ *
                  C.gateVal (Sum.elim 0 u) ⟨j.1.val, lt_trans (Finset.mem_filter.mp j.2).2 r₀.isLt⟩ := by
          refine Finset.sum_bij_ne_zero
            (fun j _ hne => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              by_contra hnot; simp [hnot] at hne⟩⟩)
            (fun _ _ _ => Finset.mem_attach _ _)
            (fun j₁ _ _ j₂ _ _ h => Subtype.ext (congrArg (fun x => x.1) h))
            (fun j' _ hne => ⟨⟨j'.1, Finset.mem_univ _⟩, Finset.mem_attach _ _,
              by simpa [(Finset.mem_filter.mp j'.2).2] using hne, Subtype.ext rfl⟩)
            (fun j _ hne => by
              have hlt : j.1.val < r₀.val := by by_contra hnot; simp [hnot] at hne
              simp [hlt])
        exact h3
      rw [hsub1, hsub2]
      refine Finset.sum_bij
        (fun (j : Fin C.size) hj =>
          ⟨⟨j.val, lt_of_lt_of_le (Finset.mem_filter.mp hj).2 hr₀_le⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩)
        (fun _ _ => Finset.mem_attach _ _)
        (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun x => x.1.val) h))
        (fun j' _ => ⟨⟨j'.1.val, lt_trans (Finset.mem_filter.mp j'.2).2 r₀.isLt⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp j'.2).2⟩,
          by ext; rfl⟩)
        (fun _ _ => rfl)
    rw [hg_eq, hv_ext_a₀]
    dsimp only [kap, Φ, lam]
    simp only [Sum.elim_inr]
    have hmul_α : ∀ x : K, W₀.lin (.inl a₀) * (- (α⁻¹ * x)) = - x := fun x => by
      change α * (- (α⁻¹ * x)) = - x
      rw [← mul_neg, ← mul_assoc, mul_inv_cancel₀ hα, one_mul]
    simp_rw [mul_add, Finset.mul_sum]
    have h1 : W₀.lin (.inl a₀) * (- (α⁻¹ * W₀.const)) = - W₀.const := hmul_α _
    have h2 : (∑ x : V', W₀.lin (.inl a₀) * (- (α⁻¹ * W₀.lin (.inl x.1)) * v' x)) =
        - ∑ x : V', W₀.lin (.inl x.1) * v' x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by
        rw [← mul_assoc, hmul_α, neg_mul]
    have h3 : (∑ x : U, W₀.lin (.inl a₀) * (- (α⁻¹ * W₀.lin (.inr x)) * u x)) =
        - ∑ x : U, W₀.lin (.inr x) * u x := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => by
        rw [← mul_assoc, hmul_α, neg_mul]
    have h4 :
        (∑ x : Fin M, W₀.lin (.inl a₀) * (if hj : x.val < r₀.val then
          (if hj2 : x.val < r₀.val then - (α⁻¹ * W₀.gat ⟨x.val, lt_trans hj2 r₀.isLt⟩) else 0) *
            C.gateVal (Sum.elim 0 u) ⟨x.val, lt_trans hj r₀.isLt⟩ else 0)) =
        - ∑ x : Fin M, if hj : x.val < r₀.val then
            W₀.gat ⟨x.val, lt_trans hj r₀.isLt⟩ *
              C.gateVal (Sum.elim 0 u) ⟨x.val, lt_trans hj r₀.isLt⟩ else 0 := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hj : x.val < r₀.val
      · simp only [hj, ↓reduceDIte]
        rw [← mul_assoc, hmul_α, neg_mul]
      · simp only [hj, ↓reduceDIte, mul_zero, neg_zero]
    rw [h1, h2, h3, h4]
    ring
  have hr₀_zero : C.gateVal (Sum.elim v_ext u) r₀ = 0 := by
    rw [UnboundedFuncCircuit.gateVal.eq_def]
    exact Finset.prod_eq_zero (Finset.mem_univ w₀) hw₀_zero
  -- Helper evaluating `elimAff A` at late bounds `r₀.val ≤ b ≤ M`.
  have helim_late : ∀ (A : AffineForm K (Sum V U) C.size) (b : ℕ) (hb1 : r₀.val ≤ b) (hb2 : b ≤ M)
      (g' : Fin M → K)
      (hg_early : ∀ (k : Fin M), k.val < r₀.val →
        g' k = C.gateVal (Sum.elim v_ext u) ⟨k.val, lt_trans k.isLt (by omega)⟩)
      (hg_late : ∀ (k : Fin M), r₀.val ≤ k.val → k.val < b →
        g' k = C.gateVal (Sum.elim v_ext u) ⟨k.val + 1, by omega⟩),
      (elimAff A).evalBelow (Sum.elim v' u) b (fun j _ => g' j) =
        A.evalBelow (Sum.elim v_ext u) (b + 1) (fun j _ => C.gateVal (Sum.elim v_ext u) j) := by
    intro A b hb1 hb2 g' hg_early hg_late
    unfold AffineForm.evalBelow
    dsimp only [elimAff]
    rw [sum_sum_elim, sum_sum_elim, sum_V_split_at a₀]
    simp only [Sum.elim_inl, Sum.elim_inr, hv_ext_ne]
    -- Split the `Fin M` gate sum into `(base gate sum) + c * (Φ gate sum)`.
    have hgat_split :
        (∑ j : Fin M, if h : j.val < b then
            ((if hj : j.val < r₀.val then A.gat ⟨j.val, lt_trans hj r₀.isLt⟩
              else A.gat ⟨j.val + 1, by omega⟩) + A.lin (.inl a₀) * Φ.gat j) * g' j
          else 0) =
        (∑ j : Fin M, if h : j.val < b then
            (if hj : j.val < r₀.val then A.gat ⟨j.val, lt_trans hj r₀.isLt⟩
             else A.gat ⟨j.val + 1, by omega⟩) * g' j
          else 0) +
        A.lin (.inl a₀) * (∑ j : Fin M, if hj : j.val < r₀.val then
          Φ.gat j * C.gateVal (Sum.elim 0 u) ⟨j.val, lt_trans hj r₀.isLt⟩ else 0) := by
      have h1 :
          (∑ j : Fin M, if h : j.val < b then
              ((if hj : j.val < r₀.val then A.gat ⟨j.val, lt_trans hj r₀.isLt⟩
                else A.gat ⟨j.val + 1, by omega⟩) + A.lin (.inl a₀) * Φ.gat j) * g' j
            else 0) =
          (∑ j : Fin M, if h : j.val < b then
              (if hj : j.val < r₀.val then A.gat ⟨j.val, lt_trans hj r₀.isLt⟩
               else A.gat ⟨j.val + 1, by omega⟩) * g' j
            else 0) +
          (∑ j : Fin M, if h : j.val < b then (A.lin (.inl a₀) * Φ.gat j) * g' j else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases h : j.val < b
        · simp only [h, ↓reduceDIte, add_mul]
        · simp only [h, ↓reduceDIte, add_zero]
      rw [h1]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.val < r₀.val
      · have hjb : j.val < b := lt_of_lt_of_le hj hb1
        simp only [hjb, hj, ↓reduceDIte]
        rw [hg_early j hj, hearly ⟨j.val, lt_trans hj r₀.isLt⟩ hj, mul_assoc]
      · simp only [hj, ↓reduceDIte, mul_zero]
        by_cases hjb : j.val < b
        · simp only [hjb, ↓reduceDIte]
          have hΦ0 : Φ.gat j = 0 := by dsimp [Φ]; simp [hj]
          simp [hΦ0]
        · simp only [hjb, ↓reduceDIte]
    -- Match the base gate sum on `Fin M` (`< b`) with the gate sum on `Fin C.size` (`< b + 1`),
    -- using `C.gateVal (Sum.elim v_ext u) r₀ = 0`!
    have hbase_eq :
        (∑ j : Fin M, if h : j.val < b then
            (if hj : j.val < r₀.val then A.gat ⟨j.val, lt_trans hj r₀.isLt⟩
             else A.gat ⟨j.val + 1, by omega⟩) * g' j
          else 0) =
        ∑ j : Fin C.size, if h : j.val < b + 1 then
          A.gat j * C.gateVal (Sum.elim v_ext u) j else 0 := by
      -- Erase `r₀` from `Finset.univ : Finset (Fin C.size)` since `r₀` contributes `0`.
      rw [← Finset.add_sum_erase Finset.univ
        (fun j : Fin C.size => if h : j.val < b + 1 then A.gat j * C.gateVal (Sum.elim v_ext u) j else 0)
        (Finset.mem_univ r₀)]
      have hr₀_term :
          (if h : r₀.val < b + 1 then A.gat r₀ * C.gateVal (Sum.elim v_ext u) r₀ else 0) = 0 := by
        have hlt : r₀.val < b + 1 := by omega
        simp [hlt, hr₀_zero]
      rw [hr₀_term, zero_add]
      refine Finset.sum_bij
        (fun (j : Fin M) _ =>
          if hj : j.val < r₀.val then (⟨j.val, lt_trans hj r₀.isLt⟩ : Fin C.size)
          else ⟨j.val + 1, by omega⟩)
        (fun j _ => by
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          by_cases hj : j.val < r₀.val
          · simp only [hj, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega
          · simp only [hj, ↓reduceDIte]; intro heq; have := congrArg Fin.val heq; dsimp at this; omega)
        (fun j₁ _ j₂ _ heq => by
          by_cases h1 : j₁.val < r₀.val <;> by_cases h2 : j₂.val < r₀.val <;>
            simp only [h1, h2, ↓reduceDIte] at heq <;>
            (have hv := congrArg Fin.val heq; dsimp at hv; apply Fin.ext; omega))
        (fun k hk => by
          have hne : k.val ≠ r₀.val := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          by_cases hlt : k.val < r₀.val
          · refine ⟨⟨k.val, lt_of_lt_of_le hlt hr₀_le⟩, Finset.mem_univ _, ?_⟩
            simp [hlt]
          · have hgt : r₀.val < k.val := by omega
            refine ⟨⟨k.val - 1, by omega⟩, Finset.mem_univ _, ?_⟩
            have hnot : ¬ (k.val - 1 < r₀.val) := by omega
            simp only [hnot, ↓reduceDIte]
            apply Fin.ext; dsimp; omega)
        (fun j _ => by
          by_cases hj : j.val < r₀.val
          · have hjb : j.val < b := lt_of_lt_of_le hj hb1
            have hjb1 : j.val < b + 1 := by omega
            simp only [hj, hjb, ↓reduceDIte, hjb1]
            rw [hg_early j hj]
          · simp only [hj, ↓reduceDIte]
            by_cases hjb : j.val < b
            · have hjb1 : j.val + 1 < b + 1 := Nat.succ_lt_succ hjb
              simp only [hjb, hjb1, ↓reduceDIte]
              rw [hg_late j (by omega) hjb]
            · have hjb1 : ¬ (j.val + 1 < b + 1) := by omega
              simp only [hjb, hjb1, ↓reduceDIte])
    rw [hgat_split, hbase_eq, hv_ext_a₀]
    dsimp only [kap]
    have hlinV' :
        (∑ a' : V', (A.lin (.inl a'.1) + A.lin (.inl a₀) * Φ.lin (.inl a')) * v' a') =
          (∑ a' : V', A.lin (.inl a'.1) * v' a') +
            A.lin (.inl a₀) * (∑ a' : V', lam a' * v' a') := by
      dsimp only [Φ]
      simp only [Sum.elim_inl]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    have hlinU :
        (∑ b_u : U, (A.lin (.inr b_u) + A.lin (.inl a₀) * Φ.lin (.inr b_u)) * u b_u) =
          (∑ b_u : U, A.lin (.inr b_u) * u b_u) +
            A.lin (.inl a₀) * (∑ b_u : U, Φ.lin (.inr b_u) * u b_u) := by
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]
    rw [hlinV', hlinU]
    ring
  -- Now prove `C'.gateVal` matches `C.gateVal` across all `j : Fin M`.
  have hgate_all : ∀ (j : Fin M),
      C'.gateVal (Sum.elim v' u) j =
        if hj : j.val < r₀.val then C.gateVal (Sum.elim v_ext u) ⟨j.val, lt_trans hj r₀.isLt⟩
        else C.gateVal (Sum.elim v_ext u) ⟨j.val + 1, by omega⟩ := by
    have hgen : ∀ (n : ℕ) (j : Fin M), j.val = n →
        C'.gateVal (Sum.elim v' u) j =
          if hj : j.val < r₀.val then C.gateVal (Sum.elim v_ext u) ⟨j.val, lt_trans hj r₀.isLt⟩
          else C.gateVal (Sum.elim v_ext u) ⟨j.val + 1, by omega⟩ := by
      intro n
      induction n using Nat.strong_induction_on with
      | h n ih =>
        intro j hjn
        by_cases hj : j.val < r₀.val
        · simp only [hj, ↓reduceDIte]
          rw [UnboundedFuncCircuit.gateVal.eq_def C', UnboundedFuncCircuit.gateVal.eq_def C]
          have hfin_eq : C'.fanIn j = C.fanIn ⟨j.val, lt_trans hj r₀.isLt⟩ := by
            dsimp [C', fanIn']; simp [hj]
          have hw_lt : ∀ w : Fin (C'.fanIn j), w.val < C.fanIn ⟨j.val, lt_trans hj r₀.isLt⟩ :=
            fun w => by rw [← hfin_eq]; exact w.isLt
          have hw'_lt : ∀ w' : Fin (C.fanIn ⟨j.val, lt_trans hj r₀.isLt⟩), w'.val < C'.fanIn j :=
            fun w' => by rw [hfin_eq]; exact w'.isLt
          refine Finset.prod_bij
            (fun (w : Fin (C'.fanIn j)) _ => (⟨w.val, hw_lt w⟩ : Fin (C.fanIn ⟨j.val, lt_trans hj r₀.isLt⟩)))
            (fun _ _ => Finset.mem_univ _)
            (fun w₁ _ w₂ _ h => Fin.ext (congrArg (fun x => x.val) h))
            (fun w' _ => ⟨⟨w'.val, hw'_lt w'⟩, Finset.mem_univ _, by ext; rfl⟩)
            (fun w _ => ?_)
          let Aw := C.wire ⟨j.val, lt_trans hj r₀.isLt⟩ ⟨w.val, hw_lt w⟩
          have hcw : C'.wire j w = elimAff Aw := by
            dsimp only [C']; simp only [hj, ↓reduceDIte]; rfl
          rw [hcw]
          have hAw_a₀ : Aw.lin (.inl a₀) = 0 :=
            hmin ⟨j.val, lt_trans hj r₀.isLt⟩ hj ⟨w.val, hw_lt w⟩ a₀
          unfold AffineForm.evalBelow
          dsimp only [elimAff]
          rw [hAw_a₀]
          simp only [zero_mul, add_zero]
          rw [sum_sum_elim, sum_sum_elim]
          simp only [Sum.elim_inl, Sum.elim_inr]
          have hVz1 : (∑ a' : V', Aw.lin (.inl a'.1) * v' a') = 0 :=
            Finset.sum_eq_zero fun a' _ => by
              simp [Aw, hmin ⟨j.val, lt_trans hj r₀.isLt⟩ hj _ a'.1]
          have hVz2 : (∑ a : V, Aw.lin (.inl a) * v_ext a) = 0 :=
            Finset.sum_eq_zero fun a _ => by
              simp [Aw, hmin ⟨j.val, lt_trans hj r₀.isLt⟩ hj _ a]
          rw [hVz1, hVz2]
          congr 1
          have hsub1 :
              (∑ k : Fin M, if h : k.val < j.val then
                  (if hk : k.val < r₀.val then Aw.gat ⟨k.val, lt_trans hk r₀.isLt⟩
                   else Aw.gat ⟨k.val + 1, by omega⟩) * C'.gateVal (Sum.elim v' u) k
                else 0) =
              ∑ k ∈ (Finset.univ.filter (fun k : Fin M => k.val < j.val)).attach,
                Aw.gat ⟨k.1.val, lt_trans (lt_trans (Finset.mem_filter.mp k.2).2 hj) r₀.isLt⟩ *
                  C.gateVal (Sum.elim v_ext u)
                    ⟨k.1.val, lt_trans (lt_trans (Finset.mem_filter.mp k.2).2 hj) r₀.isLt⟩ := by
            rw [← Finset.sum_attach Finset.univ]
            refine Finset.sum_bij_ne_zero
              (fun k _ hne => ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                by_contra hnot; simp [hnot] at hne⟩⟩)
              (fun _ _ _ => Finset.mem_attach _ _)
              (fun k₁ _ _ k₂ _ _ h => Subtype.ext (congrArg (fun x => x.1) h))
              (fun k' _ hne => ⟨⟨k'.1, Finset.mem_univ _⟩, Finset.mem_attach _ _, ?_, Subtype.ext rfl⟩)
              (fun k _ hne => ?_)
            · have hkj : k'.1.val < j.val := (Finset.mem_filter.mp k'.2).2
              have hkr : k'.1.val < r₀.val := lt_trans hkj hj
              have hih := ih k'.1.val (hjn ▸ hkj) k'.1 rfl
              simp only [hkr, ↓reduceDIte] at hih
              simpa [hkj, hkr, hih] using hne
            · have hkj : k.1.val < j.val := by by_contra hnot; simp [hnot] at hne
              have hkr : k.1.val < r₀.val := lt_trans hkj hj
              have hih := ih k.1.val (hjn ▸ hkj) k.1 rfl
              simp only [hkr, ↓reduceDIte] at hih
              simp [hkj, hkr, hih]
          have hsub2 :
              (∑ k : Fin C.size, if h : k.val < j.val then
                  Aw.gat k * C.gateVal (Sum.elim v_ext u) k else 0) =
              ∑ k ∈ Finset.univ.filter (fun k : Fin C.size => k.val < j.val),
                Aw.gat k * C.gateVal (Sum.elim v_ext u) k := by
            simp only [dite_eq_ite, ← Finset.sum_filter]
          rw [hsub1, hsub2]
          refine Finset.sum_bij
            (fun k _ => (⟨k.1.val, lt_trans (lt_trans (Finset.mem_filter.mp k.2).2 hj) r₀.isLt⟩ : Fin C.size))
            (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp k.2).2⟩)
            (fun k₁ _ k₂ _ h => Subtype.ext (Fin.ext (congrArg (fun x => x.val) h)))
            (fun k' hk' => ⟨⟨⟨k'.val, lt_of_lt_of_le (lt_trans (Finset.mem_filter.mp hk').2 hj) hr₀_le⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk').2⟩⟩,
              Finset.mem_attach _ _, Fin.ext rfl⟩)
            (fun _ _ => rfl)
        · simp only [hj, ↓reduceDIte]
          rw [UnboundedFuncCircuit.gateVal.eq_def C', UnboundedFuncCircuit.gateVal.eq_def C]
          have hfin_eq : C'.fanIn j = C.fanIn ⟨j.val + 1, by omega⟩ := by
            dsimp [C', fanIn']; simp [hj]
          have hw_lt : ∀ w : Fin (C'.fanIn j), w.val < C.fanIn ⟨j.val + 1, by omega⟩ :=
            fun w => by rw [← hfin_eq]; exact w.isLt
          have hw'_lt : ∀ w' : Fin (C.fanIn ⟨j.val + 1, by omega⟩), w'.val < C'.fanIn j :=
            fun w' => by rw [hfin_eq]; exact w'.isLt
          refine Finset.prod_bij
            (fun (w : Fin (C'.fanIn j)) _ => (⟨w.val, hw_lt w⟩ : Fin (C.fanIn ⟨j.val + 1, by omega⟩)))
            (fun _ _ => Finset.mem_univ _)
            (fun w₁ _ w₂ _ h => Fin.ext (congrArg (fun x => x.val) h))
            (fun w' _ => ⟨⟨w'.val, hw'_lt w'⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun w _ => ?_)
          have hcw : C'.wire j w =
              elimAff (C.wire ⟨j.val + 1, by omega⟩ ⟨w.val, hw_lt w⟩) := by
            dsimp only [C']; simp only [hj, ↓reduceDIte]
          rw [hcw]
          exact helim_late _ j.val (by omega) (Nat.le_of_lt j.isLt)
            (fun k => C'.gateVal (Sum.elim v' u) k)
            (fun k hkr => by
              have hkj : k.val < j.val := lt_of_lt_of_le hkr (by omega)
              have hih := ih k.val (hjn ▸ hkj) k rfl
              simp only [hkr, ↓reduceDIte] at hih
              exact hih)
            (fun k hkr hkj => by
              have hnot : ¬ (k.val < r₀.val) := by omega
              have hih := ih k.val (hjn ▸ hkj) k rfl
              simp only [hnot, ↓reduceDIte] at hih
              exact hih)
    exact fun j => hgen j.val j rfl
  -- Finally, evaluate outputs `o : O` via `helim_late` at `b = M` (`b + 1 = C.size`)!
  ext o
  unfold UnboundedFuncCircuit.outVal
  change (elimAff (C.out o)).evalBelow (Sum.elim v' u) M
      (fun k _ => C'.gateVal (Sum.elim v' u) k) =
    (C.out o).evalBelow (Sum.elim v_ext u) C.size
      (fun k _ => C.gateVal (Sum.elim v_ext u) k)
  rw [AffineForm.evalBelow_bound_eq (C.out o) (Sum.elim v_ext u) hM.symm]
  exact helim_late (C.out o) M hr₀_le le_rfl
    (fun k => C'.gateVal (Sum.elim v' u) k)
    (fun k hkr => by
      have h := hgate_all k
      simp only [hkr, ↓reduceDIte] at h
      exact h)
    (fun k hkr _ => by
      have hnot : ¬ (k.val < r₀.val) := by omega
      have h := hgate_all k
      simp only [hnot, ↓reduceDIte] at h
      exact h)

/-- **Multi-Gate Linear-Substitution Elimination Over Every Field `K`**:
Let `C : UnboundedFuncCircuit K (Sum V U) O` compute `(v, u) ↦ (∑ a : V, v a * ℓ o a u) + ψ o u`
over any field `K` (finite or infinite, arbitrary characteristic, arbitrary depth, heterogeneous
unbounded fan-in). If `{ℓ · a}_{a ∈ V}` is `K`-linearly independent modulo constant output vectors
`O → K`, then eliminating `|V|` gates yields a circuit `C' : UnboundedFuncCircuit K U O` and
witness substitution `f : V → (U → K)` such that `C'.size + Fintype.card V ≤ C.size` and
`C'.outVal u o = (∑ a : V, f a u * ℓ o a u) + ψ o u` for all `u` and `o`. -/
theorem unboundedFuncCircuit_linear_subst_lower {K : Type} [Field K] :
    ∀ {V U O : Type} [Fintype V] [DecidableEq V] [Fintype U]
      (C : UnboundedFuncCircuit K (Sum V U) O)
      (ℓ : O → V → (U → K) → K) (ψ : O → (U → K) → K),
      (∀ (v : V → K) (u : U → K) (o : O),
        C.outVal (Sum.elim v u) o = (∑ a : V, v a * ℓ o a u) + ψ o u) →
      (∀ c : V → K, (∃ k₀ : O → K, ∀ (u : U → K) (o : O),
        (∑ a : V, c a * ℓ o a u) = k₀ o) → c = 0) →
      ∃ (C' : UnboundedFuncCircuit K U O) (f : V → (U → K) → K),
        C'.size + Fintype.card V ≤ C.size ∧
        ∀ (u : U → K) (o : O), C'.outVal u o = (∑ a : V, f a u * ℓ o a u) + ψ o u := by
  suffices hcard : ∀ (m : ℕ) {V U O : Type} [Fintype V] [DecidableEq V] [Fintype U],
      Fintype.card V = m →
      ∀ (C : UnboundedFuncCircuit K (Sum V U) O)
        (ℓ : O → V → (U → K) → K) (ψ : O → (U → K) → K),
        (∀ (v : V → K) (u : U → K) (o : O),
          C.outVal (Sum.elim v u) o = (∑ a : V, v a * ℓ o a u) + ψ o u) →
        (∀ c : V → K, (∃ k₀ : O → K, ∀ (u : U → K) (o : O),
          (∑ a : V, c a * ℓ o a u) = k₀ o) → c = 0) →
        ∃ (C' : UnboundedFuncCircuit K U O) (f : V → (U → K) → K),
          C'.size + m ≤ C.size ∧
          ∀ (u : U → K) (o : O), C'.outVal u o = (∑ a : V, f a u * ℓ o a u) + ψ o u by
    intro V U O _ _ _ C ℓ ψ hC hind
    exact hcard (Fintype.card V) rfl C ℓ ψ hC hind
  intro m
  induction m with
  | zero =>
    intro V U O _ _ _ hV0 C ℓ ψ hC _
    have hempty : IsEmpty V := Fintype.card_eq_zero_iff.mp hV0
    let σ : Sum V U → PureAffine K U := fun x =>
      match x with
      | .inl a => hempty.elim a
      | .inr b => { const := 0, lin := singleVec b }
    refine ⟨C.substInputs σ, fun a => hempty.elim a, by simp, fun u o => ?_⟩
    have hout := congrFun (C.outVal_substInputs σ u) o
    rw [hout]
    have heval : (fun x : Sum V U => (σ x).eval u) = Sum.elim (fun a => hempty.elim a) u := by
      ext x
      cases x with
      | inl a => exact hempty.elim a
      | inr b => simp [σ, PureAffine.eval, singleVec]
    rw [heval, hC]
    simp
  | succ m ih =>
    intro V U O _ _ _ hVm C ℓ ψ hC hind
    have hV_nonempty : Nonempty V := Fintype.card_pos_iff.mp (by omega)
    -- Step 1: Some gate wire must depend on `V`.
    have hex_gate : ∃ (r : Fin C.size) (w : Fin (C.fanIn r)) (a : V),
        (C.wire r w).lin (.inl a) ≠ 0 := by
      by_contra hnone
      push Not at hnone
      obtain ⟨a₁⟩ := hV_nonempty
      have hg_indep : ∀ (v : V → K) (u : U → K) (r : Fin C.size),
          C.gateVal (Sum.elim v u) r = C.gateVal (Sum.elim 0 u) r := fun v u r =>
        gateVal_indep_of_no_V_below C C.size (fun r' _ => hnone r') v 0 u r r.isLt
      have hconst : ∀ (u : U → K) (o : O),
          (∑ a : V, (singleVec a₁ : V → K) a * ℓ o a u) = (C.out o).lin (.inl a₁) := by
        intro u o
        have h1 := hC (singleVec a₁) u o
        have h0 := hC 0 u o
        have hout1 : C.outVal (Sum.elim (singleVec a₁) u) o - C.outVal (Sum.elim 0 u) o =
            (C.out o).lin (.inl a₁) := by
          unfold UnboundedFuncCircuit.outVal AffineForm.evalBelow
          have hgat_eq :
              (∑ j : Fin C.size, if h : j.val < C.size then
                  (C.out o).gat j * C.gateVal (Sum.elim (singleVec a₁) u) j else 0) =
              (∑ j : Fin C.size, if h : j.val < C.size then
                  (C.out o).gat j * C.gateVal (Sum.elim 0 u) j else 0) := by
            refine Finset.sum_congr rfl fun j _ => by simp [hg_indep (singleVec a₁) u j]
          rw [hgat_eq, sum_sum_elim, sum_sum_elim]
          simp [singleVec]
        have hrhs : ((∑ a : V, (singleVec a₁ : V → K) a * ℓ o a u) + ψ o u) -
            ((∑ a : V, (0 : V → K) a * ℓ o a u) + ψ o u) =
            ∑ a : V, (singleVec a₁ : V → K) a * ℓ o a u := by
          simp
        rw [← hrhs, ← h1, ← h0, hout1]
      have hc0 := hind (singleVec a₁) ⟨fun o => (C.out o).lin (.inl a₁), hconst⟩
      have h10 : (1 : K) = 0 := by
        have := congrFun hc0 a₁
        simpa only [singleVec, ↓reduceIte, Pi.zero_apply] using this
      exact one_ne_zero h10
    -- Step 2: Pick the topologically minimal gate `r₀` reading `V`.
    let P_idx (idx : ℕ) : Prop :=
      ∃ (h : idx < C.size) (w : Fin (C.fanIn ⟨idx, h⟩)) (a : V),
        (C.wire ⟨idx, h⟩ w).lin (.inl a) ≠ 0
    have hex_idx : ∃ idx, P_idx idx := by
      rcases hex_gate with ⟨r, w, a, hne⟩
      exact ⟨r.val, r.isLt, w, a, hne⟩
    let idx₀ := Nat.find hex_idx
    rcases Nat.find_spec hex_idx with ⟨hidx₀, w₀, a₀, hα⟩
    let r₀ : Fin C.size := ⟨idx₀, hidx₀⟩
    have hmin : ∀ (r : Fin C.size), r.val < r₀.val →
        ∀ (w : Fin (C.fanIn r)) (a : V), (C.wire r w).lin (.inl a) = 0 := by
      intro r hr w a
      by_contra hne
      exact Nat.find_min hex_idx hr ⟨r.isLt, w, a, hne⟩
    -- Step 3: Eliminate gate `r₀` and induct on `V' = {a : V // a ≠ a₀}`.
    obtain ⟨C₁, lam, kap, hsize₁, hout₁⟩ := C.eliminateAt_exists r₀ w₀ a₀ hmin hα
    let V' := {a : V // a ≠ a₀}
    have hcardV' : Fintype.card V' = m := by
      have h1 : Fintype.card V' + 1 = Fintype.card V := by
        have hbij : Fintype.card V' = (Finset.univ.erase a₀).card := by
          rw [← Fintype.card_coe]
          refine Fintype.card_congr
            { toFun := fun x => ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
              invFun := fun y => ⟨y.1, (Finset.mem_erase.mp y.2).1⟩
              left_inv := fun _ => Subtype.ext rfl
              right_inv := fun _ => Subtype.ext rfl }
        rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ a₀), Finset.card_univ]
        omega
      omega
    let ℓ' : O → V' → (U → K) → K := fun o a' u => ℓ o a'.1 u + lam a' * ℓ o a₀ u
    let ψ' : O → (U → K) → K := fun o u => ψ o u + kap u * ℓ o a₀ u
    have hC₁_eval : ∀ (v' : V' → K) (u : U → K) (o : O),
        C₁.outVal (Sum.elim v' u) o = (∑ a' : V', v' a' * ℓ' o a' u) + ψ' o u := by
      intro v' u o
      have h1 := congrFun (hout₁ v' u) o
      rw [h1, hC, sum_V_split_at a₀]
      have ha₀_eq :
          (if h : a₀ = a₀ then (∑ x : V', lam x * v' x) + kap u else v' ⟨a₀, h⟩) =
            (∑ x : V', lam x * v' x) + kap u := by
        split_ifs with h
        · rfl
        · exact (h rfl).elim
      rw [ha₀_eq]
      have hsum_ne :
          (∑ a' : {a : V // a ≠ a₀},
              (if h : a'.1 = a₀ then (∑ x : {a : V // a ≠ a₀}, lam x * v' x) + kap u
               else v' ⟨a'.1, h⟩) * ℓ o a'.1 u) =
            ∑ a' : V', v' a' * ℓ o a'.1 u := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        congr 1
        split_ifs with h
        · exact (a'.2 h).elim
        · rfl
      rw [hsum_ne]
      dsimp only [ℓ', ψ']
      simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, mul_assoc]
      have hcomm : ∀ a' : V', v' a' * (lam a' * ℓ o a₀ u) = lam a' * (v' a' * ℓ o a₀ u) :=
        fun _ => by ring
      simp_rw [hcomm]
      ring
    have hind' : ∀ c' : V' → K, (∃ k₀ : O → K, ∀ (u : U → K) (o : O),
        (∑ a' : V', c' a' * ℓ' o a' u) = k₀ o) → c' = 0 := by
      intro c' ⟨k₀, hk₀⟩
      let c : V → K := fun a =>
        if h : a = a₀ then ∑ a' : V', c' a' * lam a' else c' ⟨a, h⟩
      have hc_sum : ∀ (u : U → K) (o : O), (∑ a : V, c a * ℓ o a u) = k₀ o := by
        intro u o
        rw [sum_V_split_at a₀]
        have hca₀ : c a₀ = ∑ a' : V', c' a' * lam a' := by simp [c]
        have hcne : ∀ a' : V', c a'.1 = c' a' := by
          intro a'
          dsimp only [c]
          split_ifs with h
          · exact (a'.2 h).elim
          · rfl
        rw [hca₀]
        simp_rw [hcne]
        rw [← hk₀ u o]
        dsimp only [ℓ']
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc]
        ring
      have hc0 := hind c ⟨k₀, hc_sum⟩
      ext a'
      have := congrFun hc0 a'.1
      dsimp only [c] at this
      split_ifs at this with h
      · exact (a'.2 h).elim
      · exact this
    obtain ⟨C', f', hsize', hout'⟩ := ih hcardV' C₁ ℓ' ψ' hC₁_eval hind'
    let f : V → (U → K) → K := fun a u =>
      if h : a = a₀ then (∑ a' : V', lam a' * f' a' u) + kap u else f' ⟨a, h⟩ u
    refine ⟨C', f, by omega, fun u o => ?_⟩
    rw [hout' u o, sum_V_split_at a₀]
    have hfa₀ : f a₀ u = (∑ a' : V', lam a' * f' a' u) + kap u := by simp [f]
    have hfne : ∀ a' : V', f a'.1 u = f' a' u := by
      intro a'
      dsimp only [f]
      split_ifs with h
      · exact (a'.2 h).elim
      · rfl
    rw [hfa₀]
    simp_rw [hfne]
    dsimp only [ℓ', ψ']
    simp_rw [mul_add, Finset.sum_add_distrib, add_mul, Finset.sum_mul, mul_assoc]
    have hcomm : ∀ a' : V', f' a' u * (lam a' * ℓ o a₀ u) = lam a' * (f' a' u * ℓ o a₀ u) :=
      fun _ => by ring
    simp_rw [hcomm]
    ring

/-- Rectangular matrix-multiplication map `(X, Y) ↦ X Y` on `MatMulVar P Q R → K`. -/
def triMatMulMap (K : Type) [CommRing K] (P Q R : ℕ)
    (z : MatMulVar P Q R → K) (ik : Fin P × Fin R) : K :=
  ∑ q : Fin Q, z (.inl (ik.1, q)) * z (.inr (q, ik.2))

/-- Rectangular discrete 2-jet lower bound `P * R ≤ C.size` over every field `K` (`0 < Q`). -/
theorem unboundedFuncCircuit_triMatMul_ge_mul (K : Type) [Field K] {P Q R : ℕ} (hQ : 0 < Q)
    (C : UnboundedFuncCircuit K (MatMulVar P Q R) (Fin P × Fin R))
    (hC : ∀ z : MatMulVar P Q R → K, C.outVal z = triMatMulMap K P Q R z) :
    P * R ≤ C.size := by
  let q₀ : Fin Q := ⟨0, hQ⟩
  let x11 (pq : Fin P × Fin R) : MatMulVar P Q R → K :=
    Sum.elim (singleVec (pq.1, q₀)) (singleVec (q₀, pq.2))
  let x10 (pq : Fin P × Fin R) : MatMulVar P Q R → K :=
    Sum.elim (singleVec (pq.1, q₀)) 0
  let x01 (pq : Fin P × Fin R) : MatMulVar P Q R → K :=
    Sum.elim 0 (singleVec (q₀, pq.2))
  let x00 : MatMulVar P Q R → K := 0
  let jet (pq : Fin P × Fin R) (f : (MatMulVar P Q R → K) → K) : K :=
    f (x11 pq) - f (x10 pq) - f (x01 pq) + f x00
  have hcoord_cancel : ∀ (pq : Fin P × Fin R) (v : MatMulVar P Q R),
      x11 pq v - x10 pq v - x01 pq v + x00 v = 0 := by
    intro pq v
    cases v <;> simp [x11, x10, x01, x00]
  have hjet_out : ∀ (ik pq : Fin P × Fin R),
      (∑ r : Fin C.size, (C.out ik).gat r * jet pq (fun z => C.gateVal z r)) =
        if ik = pq then 1 else 0 := by
    intro ik pq
    have hlhs : jet pq (fun z => C.outVal z ik) =
        ∑ r : Fin C.size, (C.out ik).gat r * jet pq (fun z => C.gateVal z r) := by
      dsimp only [jet, UnboundedFuncCircuit.outVal, AffineForm.evalBelow]
      have hlin :
          (∑ v : MatMulVar P Q R, (C.out ik).lin v * x11 pq v) -
          (∑ v : MatMulVar P Q R, (C.out ik).lin v * x10 pq v) -
          (∑ v : MatMulVar P Q R, (C.out ik).lin v * x01 pq v) +
          (∑ v : MatMulVar P Q R, (C.out ik).lin v * x00 v) = 0 := by
        have h1 :
            (∑ v : MatMulVar P Q R, (C.out ik).lin v * x11 pq v) -
            (∑ v : MatMulVar P Q R, (C.out ik).lin v * x10 pq v) -
            (∑ v : MatMulVar P Q R, (C.out ik).lin v * x01 pq v) +
            (∑ v : MatMulVar P Q R, (C.out ik).lin v * x00 v) =
            ∑ v : MatMulVar P Q R,
              (C.out ik).lin v * (x11 pq v - x10 pq v - x01 pq v + x00 v) := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
        rw [h1]
        exact Finset.sum_eq_zero fun v _ => by simp [hcoord_cancel pq v]
      have hgat : ∀ z : MatMulVar P Q R → K,
          (∑ j : Fin C.size, if h : j.val < C.size then (C.out ik).gat j * C.gateVal z j else 0) =
            ∑ j : Fin C.size, (C.out ik).gat j * C.gateVal z j := fun z =>
        Finset.sum_congr rfl fun j _ => by simp [j.isLt]
      rw [hgat, hgat, hgat, hgat]
      have h2 :
          (∑ j : Fin C.size, (C.out ik).gat j * C.gateVal (x11 pq) j) -
          (∑ j : Fin C.size, (C.out ik).gat j * C.gateVal (x10 pq) j) -
          (∑ j : Fin C.size, (C.out ik).gat j * C.gateVal (x01 pq) j) +
          (∑ j : Fin C.size, (C.out ik).gat j * C.gateVal x00 j) =
          ∑ j : Fin C.size, (C.out ik).gat j *
            (C.gateVal (x11 pq) j - C.gateVal (x10 pq) j -
              C.gateVal (x01 pq) j + C.gateVal x00 j) := by
        simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
      calc
        ((C.out ik).const + (∑ v, (C.out ik).lin v * x11 pq v) +
            ∑ j, (C.out ik).gat j * C.gateVal (x11 pq) j) -
          ((C.out ik).const + (∑ v, (C.out ik).lin v * x10 pq v) +
            ∑ j, (C.out ik).gat j * C.gateVal (x10 pq) j) -
          ((C.out ik).const + (∑ v, (C.out ik).lin v * x01 pq v) +
            ∑ j, (C.out ik).gat j * C.gateVal (x01 pq) j) +
          ((C.out ik).const + (∑ v, (C.out ik).lin v * x00 v) +
            ∑ j, (C.out ik).gat j * C.gateVal x00 j)
          = ((∑ v, (C.out ik).lin v * x11 pq v) - (∑ v, (C.out ik).lin v * x10 pq v) -
              (∑ v, (C.out ik).lin v * x01 pq v) + (∑ v, (C.out ik).lin v * x00 v)) +
            ((∑ j, (C.out ik).gat j * C.gateVal (x11 pq) j) -
              (∑ j, (C.out ik).gat j * C.gateVal (x10 pq) j) -
              (∑ j, (C.out ik).gat j * C.gateVal (x01 pq) j) +
              (∑ j, (C.out ik).gat j * C.gateVal x00 j)) := by ring
        _ = ∑ j, (C.out ik).gat j *
              (C.gateVal (x11 pq) j - C.gateVal (x10 pq) j -
                C.gateVal (x01 pq) j + C.gateVal x00 j) := by
              rw [hlin, zero_add, h2]
    have hrhs : jet pq (fun z => C.outVal z ik) = if ik = pq then 1 else 0 := by
      dsimp only [jet]
      rw [congrFun (hC _) ik, congrFun (hC _) ik, congrFun (hC _) ik, congrFun (hC _) ik]
      have h01 : triMatMulMap K P Q R (x01 pq) ik = 0 := by
        unfold triMatMulMap; exact Finset.sum_eq_zero fun _ _ => by simp [x01]
      have h10 : triMatMulMap K P Q R (x10 pq) ik = 0 := by
        unfold triMatMulMap; exact Finset.sum_eq_zero fun _ _ => by simp [x10]
      have h00 : triMatMulMap K P Q R x00 ik = 0 := by
        unfold triMatMulMap; exact Finset.sum_eq_zero fun _ _ => by simp [x00]
      rw [h10, h01, h00, sub_zero, sub_zero, add_zero]
      unfold triMatMulMap
      rw [Finset.sum_eq_single q₀]
      · dsimp [x11]
        by_cases heq : ik = pq
        · subst heq; simp [singleVec]
        · simp only [heq, ↓reduceIte]
          by_cases h1 : ik.1 = pq.1
          · have h2 : ik.2 ≠ pq.2 := fun h => heq (Prod.ext h1 h)
            simp [singleVec, h2]
          · simp [singleVec, h1]
      · intro u _ hu
        have hne : (ik.1, u) ≠ (pq.1, q₀) := fun h => hu (Prod.mk.inj h).2
        simp [x11, singleVec, hne]
      · intro habs; exact (habs (Finset.mem_univ q₀)).elim
    exact hlhs.symm.trans hrhs
  let Φ : (Fin P × Fin R → K) →ₗ[K] (Fin C.size → K) :=
    { toFun := fun w r => ∑ ik : Fin P × Fin R, w ik * (C.out ik).gat r
      map_add' := fun u v => by funext r; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c u => by funext r; simp [Finset.mul_sum, mul_assoc] }
  have hΦ_inj : Function.Injective Φ := by
    intro u v huv
    funext pq
    have hinv : ∀ w : Fin P × Fin R → K,
        (∑ r : Fin C.size, Φ w r * jet pq (fun z => C.gateVal z r)) = w pq := by
      intro w
      dsimp [Φ]
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hjet_out]
      rw [Finset.sum_eq_single pq]
      · simp
      · intro ik _ hik; simp [hik]
      · intro habs; exact (habs (Finset.mem_univ pq)).elim
    rw [← hinv u, ← hinv v, huv]
  have hle := LinearMap.finrank_le_finrank_of_injective hΦ_inj
  rw [Module.finrank_pi (R := K), Module.finrank_pi (R := K), Fintype.card_prod,
    Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at hle
  exact hle

/-- Zero-overhead transpose of a rectangular matrix-multiplication circuit from `⟨P, Q, R⟩` to
`⟨R, Q, P⟩` via `(X, Y) ↦ (Yᵀ, Xᵀ)` and `(k, i) ↦ (i, k)`. -/
private lemma exists_transpose_triMatMul_circuit (K : Type) [CommRing K] {P Q R : ℕ}
    (C : UnboundedFuncCircuit K (MatMulVar P Q R) (Fin P × Fin R))
    (hC : ∀ z : MatMulVar P Q R → K, C.outVal z = triMatMulMap K P Q R z) :
    ∃ C_T : UnboundedFuncCircuit K (MatMulVar R Q P) (Fin R × Fin P),
      C_T.size = C.size ∧
      ∀ z : MatMulVar R Q P → K, C_T.outVal z = triMatMulMap K R Q P z := by
  let σ : MatMulVar P Q R → PureAffine K (MatMulVar R Q P) := fun v =>
    match v with
    | .inl (i, q) => { const := 0, lin := singleVec (.inr (q, i)) }
    | .inr (q, k) => { const := 0, lin := singleVec (.inl (k, q)) }
  let C_T := (C.substInputs σ).mapOutputs (fun ki : Fin R × Fin P => (ki.2, ki.1))
  refine ⟨C_T, rfl, fun z => ?_⟩
  ext ⟨k, i⟩
  dsimp only [C_T]
  rw [UnboundedFuncCircuit.outVal_mapOutputs, congrFun (C.outVal_substInputs σ z) (i, k),
    congrFun (hC _) (i, k)]
  unfold triMatMulMap
  dsimp only
  refine Finset.sum_congr rfl fun q _ => ?_
  have h1 : (σ (.inl (i, q))).eval z = z (.inr (q, i)) := by
    simp [σ, PureAffine.eval, singleVec]
  have h2 : (σ (.inr (q, k))).eval z = z (.inl (k, q)) := by
    simp [σ, PureAffine.eval, singleVec]
  rw [h1, h2, mul_comm]

/-- Outer-row peeling: any functional circuit for `⟨P + 1, Q, R⟩` (`0 < R`) reduces to a functional
circuit for `⟨P, Q, R⟩` after eliminating `Q` gates. -/
private lemma triMatMul_peel_outer_row (K : Type) [Field K] {P Q R : ℕ} (hR : 0 < R)
    (C : UnboundedFuncCircuit K (MatMulVar (P + 1) Q R) (Fin (P + 1) × Fin R))
    (hC : ∀ z : MatMulVar (P + 1) Q R → K, C.outVal z = triMatMulMap K (P + 1) Q R z) :
    ∃ C' : UnboundedFuncCircuit K (MatMulVar P Q R) (Fin P × Fin R),
      C'.size + Q ≤ C.size ∧
      ∀ z : MatMulVar P Q R → K, C'.outVal z = triMatMulMap K P Q R z := by
  let σ : MatMulVar (P + 1) Q R → PureAffine K (Sum (Fin Q) (MatMulVar P Q R)) := fun v =>
    match v with
    | .inl (i, q) =>
      if hi : i.val < P then { const := 0, lin := singleVec (.inr (.inl (⟨i.val, hi⟩, q))) }
      else { const := 0, lin := singleVec (.inl q) }
    | .inr (q, k) => { const := 0, lin := singleVec (.inr (.inr (q, k))) }
  let C₀ := C.substInputs σ
  let ℓ : (Fin (P + 1) × Fin R) → Fin Q → (MatMulVar P Q R → K) → K := fun ik q u =>
    if ik.1 = Fin.last P then u (.inr (q, ik.2)) else 0
  let ψ : (Fin (P + 1) × Fin R) → (MatMulVar P Q R → K) → K := fun ik u =>
    if hi : ik.1.val < P then
      ∑ q : Fin Q, u (.inl (⟨ik.1.val, hi⟩, q)) * u (.inr (q, ik.2))
    else 0
  have hC₀_eval : ∀ (v : Fin Q → K) (u : MatMulVar P Q R → K) (ik : Fin (P + 1) × Fin R),
      C₀.outVal (Sum.elim v u) ik = (∑ q : Fin Q, v q * ℓ ik q u) + ψ ik u := by
    intro v u ⟨i, k⟩
    dsimp only [C₀]
    rw [congrFun (C.outVal_substInputs σ (Sum.elim v u)) (i, k), congrFun (hC _) (i, k)]
    unfold triMatMulMap
    by_cases hi : i.val < P
    · have hne : i ≠ Fin.last P := fun h => by rw [h, Fin.val_last] at hi; omega
      dsimp only [ℓ, ψ]
      simp only [hne, hi, ↓reduceIte, ↓reduceDIte, mul_zero, Finset.sum_const_zero, zero_add]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : (σ (.inl (i, q))).eval (Sum.elim v u) = u (.inl (⟨i.val, hi⟩, q)) := by
        dsimp only [σ]; simp [hi, PureAffine.eval, singleVec]
      have h2 : (σ (.inr (q, k))).eval (Sum.elim v u) = u (.inr (q, k)) := by
        dsimp only [σ]; simp [PureAffine.eval, singleVec]
      rw [h1, h2]
    · have heq : i = Fin.last P := Fin.ext (by simp; omega)
      subst heq
      dsimp only [ℓ, ψ]
      have hnot : ¬ ((Fin.last P).val < P) := by simp
      simp only [↓reduceIte, hnot, ↓reduceDIte, add_zero]
      refine Finset.sum_congr rfl fun q _ => ?_
      have h1 : (σ (.inl (Fin.last P, q))).eval (Sum.elim v u) = v q := by
        dsimp only [σ]; simp [PureAffine.eval, singleVec]
      have h2 : (σ (.inr (q, k))).eval (Sum.elim v u) = u (.inr (q, k)) := by
        dsimp only [σ]; simp [PureAffine.eval, singleVec]
      rw [h1, h2]
  have hind : ∀ c : Fin Q → K,
      (∃ k₀ : Fin (P + 1) × Fin R → K, ∀ (u : MatMulVar P Q R → K) (ik : Fin (P + 1) × Fin R),
        (∑ q : Fin Q, c q * ℓ ik q u) = k₀ ik) → c = 0 := by
    intro c ⟨k₀, hk₀⟩
    ext q₀
    let r₀ : Fin R := ⟨0, hR⟩
    let u₁ : MatMulVar P Q R → K := Sum.elim 0 (singleVec (q₀, r₀))
    let u₀ : MatMulVar P Q R → K := 0
    have h1 := hk₀ u₁ (Fin.last P, r₀)
    have h0 := hk₀ u₀ (Fin.last P, r₀)
    have hd : (∑ q : Fin Q, c q * ℓ (Fin.last P, r₀) q u₁) -
        (∑ q : Fin Q, c q * ℓ (Fin.last P, r₀) q u₀) = 0 := by rw [h1, h0, sub_self]
    have hl1 : (∑ q : Fin Q, c q * ℓ (Fin.last P, r₀) q u₁) = c q₀ := by
      dsimp only [ℓ, u₁]
      simp only [↓reduceIte, Sum.elim_inr]
      rw [Finset.sum_eq_single q₀]
      · simp [singleVec]
      · intro q _ hq; simp [singleVec, hq]
      · intro habs; exact (habs (Finset.mem_univ q₀)).elim
    have hl0 : (∑ q : Fin Q, c q * ℓ (Fin.last P, r₀) q u₀) = 0 := by
      dsimp only [ℓ, u₀]; simp
    rw [hl1, hl0, sub_zero] at hd
    exact hd
  obtain ⟨C₁, f, hsize₁, hout₁⟩ :=
    unboundedFuncCircuit_linear_subst_lower C₀ ℓ ψ hC₀_eval hind
  rw [Fintype.card_fin] at hsize₁
  let C' := C₁.mapOutputs (fun ik : Fin P × Fin R => (ik.1.castSucc, ik.2))
  refine ⟨C', hsize₁, fun z => ?_⟩
  ext ⟨i, k⟩
  dsimp only [C']
  rw [UnboundedFuncCircuit.outVal_mapOutputs, hout₁]
  have hne : i.castSucc ≠ Fin.last P := Fin.castSucc_lt_last i |>.ne
  have hlt : (i.castSucc).val < P := i.isLt
  dsimp only [ℓ, ψ]
  simp only [hne, hlt, ↓reduceIte, ↓reduceDIte, mul_zero, Finset.sum_const_zero, zero_add]
  rfl

/-- Inner-slice peeling: any functional circuit for `⟨P, Q + 1, R⟩` (`0 < P`, `0 < R`) reduces to
a functional circuit for `⟨P, Q, R⟩` after eliminating `R` gates and zeroing `X_{0, Q}`. -/
private lemma triMatMul_peel_inner_R (K : Type) [Field K] {P Q R : ℕ} (hP : 0 < P)
    (C : UnboundedFuncCircuit K (MatMulVar P (Q + 1) R) (Fin P × Fin R))
    (hC : ∀ z : MatMulVar P (Q + 1) R → K, C.outVal z = triMatMulMap K P (Q + 1) R z) :
    ∃ C' : UnboundedFuncCircuit K (MatMulVar P Q R) (Fin P × Fin R),
      C'.size + R ≤ C.size ∧
      ∀ z : MatMulVar P Q R → K, C'.outVal z = triMatMulMap K P Q R z := by
  let p₀ : Fin P := ⟨0, hP⟩
  -- Restrict `X_{i, Fin.last Q} := 0` for `i ≠ p₀`, keeping `x₀ := X_{p₀, Fin.last Q}` in `U = Sum Unit (MatMulVar P Q R)`
  -- and `v_k := Y_{Fin.last Q, k}` in `V = Fin R`.
  let U := Sum Unit (MatMulVar P Q R)
  let σ : MatMulVar P (Q + 1) R → PureAffine K (Sum (Fin R) U) := fun w =>
    match w with
    | .inl (i, q) =>
      if hq : q.val < Q then
        { const := 0, lin := singleVec (.inr (.inr (.inl (i, ⟨q.val, hq⟩)))) }
      else if i = p₀ then
        { const := 0, lin := singleVec (.inr (.inl ())) }
      else
        { const := 0, lin := 0 }
    | .inr (q, k) =>
      if hq : q.val < Q then
        { const := 0, lin := singleVec (.inr (.inr (.inr (⟨q.val, hq⟩, k)))) }
      else
        { const := 0, lin := singleVec (.inl k) }
  let C₀ := C.substInputs σ
  let ℓ : (Fin P × Fin R) → Fin R → (U → K) → K := fun ik k u =>
    if ik.1 = p₀ ∧ ik.2 = k then u (.inl ()) else 0
  let ψ : (Fin P × Fin R) → (U → K) → K := fun ik u =>
    triMatMulMap K P Q R (fun z => u (.inr z)) ik
  have hC₀_eval : ∀ (v : Fin R → K) (u : U → K) (ik : Fin P × Fin R),
      C₀.outVal (Sum.elim v u) ik = (∑ k : Fin R, v k * ℓ ik k u) + ψ ik u := by
    intro v u ⟨i, k⟩
    dsimp only [C₀]
    rw [congrFun (C.outVal_substInputs σ (Sum.elim v u)) (i, k), congrFun (hC _) (i, k)]
    unfold triMatMulMap
    dsimp only
    rw [Fin.sum_univ_castSucc]
    have hinit :
        (∑ q : Fin Q,
            (σ (.inl (i, q.castSucc))).eval (Sum.elim v u) *
              (σ (.inr (q.castSucc, k))).eval (Sum.elim v u)) =
          ψ (i, k) u := by
      dsimp only [ψ, triMatMulMap]
      refine Finset.sum_congr rfl fun q _ => ?_
      have hq : (q.castSucc).val < Q := q.isLt
      have h1 : (σ (.inl (i, q.castSucc))).eval (Sum.elim v u) = u (.inr (.inl (i, q))) := by
        dsimp only [σ]
        simp only [hq, ↓reduceDIte]
        exact pureAffine_eval_singleVec (.inr (.inr (.inl (i, q)))) (Sum.elim v u)
      have h2 : (σ (.inr (q.castSucc, k))).eval (Sum.elim v u) = u (.inr (.inr (q, k))) := by
        dsimp only [σ]
        simp only [hq, ↓reduceDIte]
        exact pureAffine_eval_singleVec (.inr (.inr (.inr (q, k)))) (Sum.elim v u)
      rw [h1, h2]
    have hlastY : (σ (.inr (Fin.last Q, k))).eval (Sum.elim v u) = v k := by
      have hnot : ¬ ((Fin.last Q).val < Q) := by simp
      dsimp only [σ]
      simp only [hnot, ↓reduceDIte]
      exact pureAffine_eval_singleVec (.inl k) (Sum.elim v u)
    rw [hinit, hlastY]
    by_cases hi : i = p₀
    · subst hi
      have hlastX : (σ (.inl (p₀, Fin.last Q))).eval (Sum.elim v u) = u (.inl ()) := by
        have hnot : ¬ ((Fin.last Q).val < Q) := by simp
        dsimp only [σ]
        simp only [hnot, ↓reduceDIte, ↓reduceIte]
        exact pureAffine_eval_singleVec (.inr (.inl ())) (Sum.elim v u)
      rw [hlastX]
      have hsumR : (∑ k' : Fin R, v k' * ℓ (p₀, k) k' u) = u (.inl ()) * v k := by
        rw [Finset.sum_eq_single k]
        · dsimp only [ℓ]; simp [mul_comm]
        · intro k' _ hk'; dsimp only [ℓ]; simp [hk'.symm]
        · intro habs; exact (habs (Finset.mem_univ k)).elim
      rw [hsumR, add_comm]
    · have hlastX : (σ (.inl (i, Fin.last Q))).eval (Sum.elim v u) = 0 := by
        dsimp only [σ]; simp [hi, PureAffine.eval]
      rw [hlastX, zero_mul, add_zero]
      have hsumR : (∑ k' : Fin R, v k' * ℓ (i, k) k' u) = 0 :=
        Finset.sum_eq_zero fun k' _ => by dsimp only [ℓ]; simp [hi]
      rw [hsumR, zero_add]
  have hind : ∀ c : Fin R → K,
      (∃ k₀ : Fin P × Fin R → K, ∀ (u : U → K) (ik : Fin P × Fin R),
        (∑ k : Fin R, c k * ℓ ik k u) = k₀ ik) → c = 0 := by
    intro c ⟨k₀, hk₀⟩
    ext k'
    let u₁ : U → K := Sum.elim (fun _ => 1) 0
    let u₀ : U → K := 0
    have h1 := hk₀ u₁ (p₀, k')
    have h0 := hk₀ u₀ (p₀, k')
    have hd : (∑ k : Fin R, c k * ℓ (p₀, k') k u₁) -
        (∑ k : Fin R, c k * ℓ (p₀, k') k u₀) = 0 := by rw [h1, h0, sub_self]
    have hl1 : (∑ k : Fin R, c k * ℓ (p₀, k') k u₁) = c k' := by
      rw [Finset.sum_eq_single k']
      · dsimp only [ℓ, u₁]; simp
      · intro k _ hk; dsimp only [ℓ]; simp [hk.symm]
      · intro habs; exact (habs (Finset.mem_univ k')).elim
    have hl0 : (∑ k : Fin R, c k * ℓ (p₀, k') k u₀) = 0 :=
      Finset.sum_eq_zero fun k _ => by dsimp only [ℓ, u₀]; simp
    rw [hl1, hl0, sub_zero] at hd
    exact hd
  obtain ⟨C₁, f, hsize₁, hout₁⟩ :=
    unboundedFuncCircuit_linear_subst_lower C₀ ℓ ψ hC₀_eval hind
  rw [Fintype.card_fin] at hsize₁
  -- Now set `u (.inl ()) := 0` in `C₁`!
  let σ₂ : U → PureAffine K (MatMulVar P Q R) := fun u_var =>
    match u_var with
    | .inl _ => { const := 0, lin := 0 }
    | .inr z => { const := 0, lin := singleVec z }
  let C' := C₁.substInputs σ₂
  refine ⟨C', hsize₁, fun z => ?_⟩
  ext ik
  dsimp only [C']
  rw [congrFun (C₁.outVal_substInputs σ₂ z) ik, hout₁]
  have hzero_x₀ : (σ₂ (.inl ())).eval z = 0 := by simp [σ₂, PureAffine.eval]
  have hsum0 :
      (∑ k : Fin R, f k (fun u_var => (σ₂ u_var).eval z) *
        ℓ ik k (fun u_var => (σ₂ u_var).eval z)) = 0 :=
    Finset.sum_eq_zero fun k _ => by dsimp only [ℓ]; rw [hzero_x₀]; simp
  rw [hsum0, zero_add]
  dsimp only [ψ]
  have hid : (fun w : MatMulVar P Q R => (σ₂ (.inr w)).eval z) = z := by
    ext w; simp [σ₂, PureAffine.eval, singleVec]
  rw [hid]


/-- Base `⟨1, Q, 1⟩` inner-product lower bound `Q ≤ C.size` over every field `K`. -/
private lemma unboundedFuncCircuit_innerProd_ge (K : Type) [Field K] (Q : ℕ)
    (C : UnboundedFuncCircuit K (MatMulVar 1 Q 1) (Fin 1 × Fin 1))
    (hC : ∀ z : MatMulVar 1 Q 1 → K, C.outVal z = triMatMulMap K 1 Q 1 z) :
    Q ≤ C.size := by
  let σ : MatMulVar 1 Q 1 → PureAffine K (Sum (Fin Q) (Fin Q)) := fun w =>
    match w with
    | .inl (_, q) => { const := 0, lin := singleVec (.inl q) }
    | .inr (q, _) => { const := 0, lin := singleVec (.inr q) }
  let C₀ := C.substInputs σ
  let ℓ : (Fin 1 × Fin 1) → Fin Q → (Fin Q → K) → K := fun _ q u => u q
  let ψ : (Fin 1 × Fin 1) → (Fin Q → K) → K := fun _ _ => 0
  have hC₀ : ∀ (v u : Fin Q → K) (ik : Fin 1 × Fin 1),
      C₀.outVal (Sum.elim v u) ik = (∑ q : Fin Q, v q * ℓ ik q u) + ψ ik u := by
    intro v u ⟨i, k⟩
    have hi : i = 0 := Subsingleton.elim _ _
    have hk : k = 0 := Subsingleton.elim _ _
    subst hi hk
    dsimp only [C₀, ℓ, ψ]
    rw [congrFun (C.outVal_substInputs σ (Sum.elim v u)) (0, 0), congrFun (hC _) (0, 0), add_zero]
    unfold triMatMulMap
    dsimp only
    refine Finset.sum_congr rfl fun q _ => ?_
    have h1 : (σ (.inl (0, q))).eval (Sum.elim v u) = v q := by
      dsimp only [σ]; simp [PureAffine.eval, singleVec]
    have h2 : (σ (.inr (q, 0))).eval (Sum.elim v u) = u q := by
      dsimp only [σ]; simp [PureAffine.eval, singleVec]
    rw [h1, h2]
  have hind : ∀ c : Fin Q → K,
      (∃ k₀ : Fin 1 × Fin 1 → K, ∀ (u : Fin Q → K) (ik : Fin 1 × Fin 1),
        (∑ q : Fin Q, c q * ℓ ik q u) = k₀ ik) → c = 0 := by
    intro c ⟨k₀, hk₀⟩
    ext q₀
    have h1 := hk₀ (singleVec q₀) (0, 0)
    have h0 := hk₀ 0 (0, 0)
    have hd : (∑ q : Fin Q, c q * ℓ (0, 0) q (singleVec q₀)) -
        (∑ q : Fin Q, c q * ℓ (0, 0) q 0) = 0 := by rw [h1, h0, sub_self]
    have hl1 : (∑ q : Fin Q, c q * ℓ (0, 0) q (singleVec q₀)) = c q₀ := by
      rw [Finset.sum_eq_single q₀]
      · dsimp only [ℓ]; simp [singleVec]
      · intro q _ hq; dsimp only [ℓ]; simp [singleVec, hq]
      · intro habs; exact (habs (Finset.mem_univ q₀)).elim
    have hl0 : (∑ q : Fin Q, c q * ℓ (0, 0) q 0) = 0 := by dsimp only [ℓ]; simp
    rw [hl1, hl0, sub_zero] at hd
    exact hd
  obtain ⟨C', _, hsize', _⟩ := unboundedFuncCircuit_linear_subst_lower C₀ ℓ ψ hC₀ hind
  rw [Fintype.card_fin] at hsize'
  have hC₀_size : C₀.size = C.size := rfl
  omega

/-- **Characteristic-Free Multi-Gate Elimination Lower Bound for Rectangular Matrix Multiplication**:
Over **every** field `K` (finite or infinite, arbitrary characteristic, **no** `2 ^ d ≤ |K|` depth
bound, arbitrary circuit depth, and heterogeneous unbounded multiplication fan-in), every
functional multiplication circuit `C : UnboundedFuncCircuit K (MatMulVar P Q R) (Fin P × Fin R)`
(`P, Q, R > 0`) computing `(X, Y) ↦ X Y` satisfies
`max ((P + R - 1) * Q) (max ((P + Q - 1) * R) ((Q + R - 1) * P)) ≤ C.size`. -/
theorem unboundedFuncCircuit_triMatMul_ge_substitution (K : Type) [Field K] {P Q R : ℕ}
    (hP : 0 < P) (hQ : 0 < Q) (hR : 0 < R)
    (C : UnboundedFuncCircuit K (MatMulVar P Q R) (Fin P × Fin R))
    (hC : ∀ z : MatMulVar P Q R → K, C.outVal z = triMatMulMap K P Q R z) :
    max ((P + R - 1) * Q) (max ((P + Q - 1) * R) ((Q + R - 1) * P)) ≤ C.size := by
  -- Bound 1: `(P + R - 1) * Q ≤ C.size`.
  have h1_col : ∀ (r : ℕ),
      ∀ (C₁ : UnboundedFuncCircuit K (MatMulVar 1 Q (r + 1)) (Fin 1 × Fin (r + 1))),
        (∀ z, C₁.outVal z = triMatMulMap K 1 Q (r + 1) z) → (r + 1) * Q ≤ C₁.size := by
    intro r
    induction r with
    | zero =>
      intro C₁ hC₁
      simpa using unboundedFuncCircuit_innerProd_ge K Q C₁ hC₁
    | succ r ih =>
      intro C₁ hC₁
      obtain ⟨C₁_T, hsizeT, hCT⟩ := exists_transpose_triMatMul_circuit K C₁ hC₁
      obtain ⟨C₂_T, hsize₂, hC₂T⟩ := triMatMul_peel_outer_row K (by omega : 0 < 1) C₁_T hCT
      obtain ⟨C₂, hsize₂', hC₂⟩ := exists_transpose_triMatMul_circuit K C₂_T hC₂T
      have hih := ih C₂ hC₂
      have hcalc : (r + 1 + 1) * Q = (r + 1) * Q + Q := by ring
      omega
  have h1_row : ∀ (p : ℕ),
      ∀ (C₁ : UnboundedFuncCircuit K (MatMulVar (p + 1) Q R) (Fin (p + 1) × Fin R)),
        (∀ z, C₁.outVal z = triMatMulMap K (p + 1) Q R z) → (p + 1 + R - 1) * Q ≤ C₁.size := by
    intro p
    induction p with
    | zero =>
      intro C₁ hC₁
      obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : R ≠ 0)
      simpa using h1_col r C₁ hC₁
    | succ p ih =>
      intro C₁ hC₁
      obtain ⟨C₂, hsize₂, hC₂⟩ := triMatMul_peel_outer_row K hR C₁ hC₁
      have hih := ih C₂ hC₂
      have hcalc : (p + 1 + 1 + R - 1) * Q = (p + 1 + R - 1) * Q + Q := by
        have : p + 1 + 1 + R - 1 = (p + 1 + R - 1) + 1 := by omega
        rw [this, Nat.add_mul, one_mul]
      omega
  have hBound1 : (P + R - 1) * Q ≤ C.size := by
    obtain ⟨p, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : P ≠ 0)
    exact h1_row p C hC
  -- Bound 2: `(P + Q - 1) * R ≤ C.size` for ANY `P, Q, R > 0`.
  have h2_gen : ∀ {P' R' : ℕ}, 0 < P' → 0 < R' → ∀ (q : ℕ)
      (C₁ : UnboundedFuncCircuit K (MatMulVar P' (q + 1) R') (Fin P' × Fin R')),
      (∀ z, C₁.outVal z = triMatMulMap K P' (q + 1) R' z) →
      (P' + (q + 1) - 1) * R' ≤ C₁.size := by
    intro P' R' hP' _ q
    induction q with
    | zero =>
      intro C₁ hC₁
      simpa using unboundedFuncCircuit_triMatMul_ge_mul K (by omega : 0 < 1) C₁ hC₁
    | succ q ih =>
      intro C₁ hC₁
      obtain ⟨C₂, hsize₂, hC₂⟩ := triMatMul_peel_inner_R K hP' C₁ hC₁
      have hih := ih C₂ hC₂
      have hcalc : (P' + (q + 1 + 1) - 1) * R' = (P' + (q + 1) - 1) * R' + R' := by
        have : P' + (q + 1 + 1) - 1 = (P' + (q + 1) - 1) + 1 := by omega
        rw [this, Nat.add_mul, one_mul]
      omega
  have hBound2 : (P + Q - 1) * R ≤ C.size := by
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Q ≠ 0)
    exact h2_gen hP hR q C hC
  -- Bound 3: `(Q + R - 1) * P ≤ C.size` by transpose symmetry + `h2_gen`!
  have hBound3 : (Q + R - 1) * P ≤ C.size := by
    obtain ⟨C_T, hsizeT, hCT⟩ := exists_transpose_triMatMul_circuit K C hC
    obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Q ≠ 0)
    have h := h2_gen hR hP q C_T hCT
    rw [hsizeT, Nat.add_comm R (q + 1)] at h
    exact h
  exact max_le hBound1 (max_le hBound2 hBound3)

/-- **Characteristic-Free `2 n² - n` Functional Multiplication Gate Lower Bound**:
Over **every** field `K` (`[Field K]`, finite or infinite, arbitrary depth, heterogeneous unbounded
fan-in), every `C : UnboundedFuncCircuit K (MatMulVar n n n) (Fin n × Fin n)` computing `matMulMap K n`
has at least `2 * n ^ 2 - n` product gates. -/
theorem unboundedFuncCircuit_matMul_ge_two_mul_sq_sub (K : Type) [Field K] {n : ℕ}
    (C : UnboundedFuncCircuit K (MatMulVar n n n) (Fin n × Fin n))
    (hC : ∀ z : MatMulVar n n n → K, C.outVal z = matMulMap K n z) :
    2 * n ^ 2 - n ≤ C.size := by
  by_cases hn : n = 0
  · subst hn; simp
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hsub := unboundedFuncCircuit_triMatMul_ge_substitution K hn_pos hn_pos hn_pos C hC
    have h1 : (n + n - 1) * n ≤ C.size := (le_max_left _ _).trans hsub
    have heq : (n + n - 1) * n = 2 * n ^ 2 - n := by
      rw [Nat.sub_mul, one_mul]
      congr 1; ring
    omega

/-- **Unbounded-Fan-In, Arbitrary-Depth `𝔽₂` XOR–AND `2 n² - n` Lower Bound**:
Breaks the `(2 / 3)^M` single-gate affine-agreement ceiling (`≈ 1.282 n²`) for all `n ≥ 2`. -/
theorem unboundedXorAnd_fullCube_ge_two_mul_sq_sub {n : ℕ}
    (C : UnboundedFuncCircuit (ZMod 2) (MatMulVar n n n) (Fin n × Fin n))
    (hC : ∀ z : MatMulVar n n n → ZMod 2, C.outVal z = matMulMap (ZMod 2) n z) :
    2 * n ^ 2 - n ≤ C.size :=
  unboundedFuncCircuit_matMul_ge_two_mul_sq_sub (ZMod 2) C hC

/-- **Unbounded-Fan-In Depth-3 `Σ Π^{[d]} Σ` `2 n² - n` Full-Cube Lower Bound Over Every Field `K`**:
Holds for **every** field `K` and **every** middle fan-in `d : ℕ`, strictly exceeding the `≤ 1`-hot
ceiling `n²` (`exists_xorAndXor_oneHot_n_sq`) for every `n ≥ 2`. -/
theorem sigmaPiSigma_fullCube_ge_two_mul_sq_sub (K : Type) [Field K] {n d : ℕ}
    (C : SigmaPiSigmaCircuit K d (Fin n × Fin n) (Fin n × Fin n) (Fin n × Fin n))
    (hC : ∀ (X Y : Fin n × Fin n → K) (ij : Fin n × Fin n),
      C.eval X Y ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2)) :
    (2 * n ^ 2 - n ≤ C.numGates) ∧ (2 ≤ n → n ^ 2 < C.numGates) := by
  have hU : ∀ z : MatMulVar n n n → K, C.toUnboundedFunc.outVal z = matMulMap K n z := by
    intro z
    ext ij
    have hsplit : z = Sum.elim (fun pq => z (.inl pq)) (fun qr => z (.inr qr)) := by
      ext v; cases v <;> rfl
    rw [hsplit, C.toUnboundedFunc_outVal, hC]
    rfl
  have hge : 2 * n ^ 2 - n ≤ C.numGates :=
    unboundedFuncCircuit_matMul_ge_two_mul_sq_sub K C.toUnboundedFunc hU
  refine ⟨hge, fun hn2 => ?_⟩
  have hn_lt : n < n ^ 2 := by nlinarith
  omega

/-- **Unrestricted Fan-In-2 `SixVsSeven.Circuit` `2 n² - n` Lower Bound**:
Breaks the `(3 / 4)^M` fan-in-2 single-gate affine-agreement ceiling (`≈ 1.807 n²`) and strictly
exceeds the depth-3 `≤ 1`-hot ceiling `n² + 2 n` (`exists_depthThree_oneHot_sixVsSevenCircuit`)
already for all `n ≥ 4`. -/
theorem sixVsSeven_fullCube_ge_two_mul_sq_sub {n : ℕ}
    (C : SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n))
    (hC : ∀ (X Y : Fin n × Fin n → ZMod 2) (ij : Fin n × Fin n),
      C.outVal (Sum.elim X Y) ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2)) :
    (2 * n ^ 2 - n ≤ C.size) ∧ (4 ≤ n → n ^ 2 + 2 * n < C.size) := by
  have hU : ∀ z : MatMulVar n n n → ZMod 2,
      (SixVsSeven.Circuit.toUnboundedFunc C).outVal z = matMulMap (ZMod 2) n z := by
    intro z
    rw [SixVsSeven.Circuit.toUnboundedFunc_outVal]
    ext ij
    have hsplit : z = Sum.elim (fun pq => z (.inl pq)) (fun qr => z (.inr qr)) := by
      ext v; cases v <;> rfl
    rw [hsplit, hC]
    rfl
  have hge : 2 * n ^ 2 - n ≤ C.size :=
    unboundedFuncCircuit_matMul_ge_two_mul_sq_sub (ZMod 2)
      (SixVsSeven.Circuit.toUnboundedFunc C) hU
  refine ⟨hge, fun hn4 => ?_⟩
  have hstrict : n ^ 2 + 2 * n < 2 * n ^ 2 - n := by
    have : 3 * n < n ^ 2 := by nlinarith
    omega
  omega

/-! ## Section 2: Sharp `(3 / 4) ^ M` Fan-In-2 Single-Gate Affine Agreement & `1.8 n²` Ceiling -/

private lemma card_filter_univ_congr {α : Type} (f₁ f₂ : Fintype α)
    (p : α → Prop) (d₁ d₂ : DecidablePred p) :
    (@Finset.filter α p d₁ (@Finset.univ α f₁)).card =
      (@Finset.filter α p d₂ (@Finset.univ α f₂)).card := by
  cases Subsingleton.elim f₁ f₂
  have hd : d₁ = d₂ := funext fun x => Subsingleton.elim (d₁ x) (d₂ x)
  subst hd
  rfl

/-- **Sharp `(3 / 4) ^ M` Affine Agreement Theorem for Fan-In-2 `SixVsSeven.Circuit`**:
For every fan-in-2 XOR–AND circuit `C : SixVsSeven.Circuit I O` and every target map `F_target`,
there exists a pure `𝔽₂`-affine map `A : O → PureAffine (ZMod 2) I` such that
`3 ^ C.size * #{x | C.outVal x = F_target x} ≤ 4 ^ C.size * #{x | PureAffine.evalVec A x = F_target x}`. -/
theorem sixVsSeven_exists_affine_agreement_three_fourths {I O : Type} [Fintype I]
    [DecidableEq (O → ZMod 2)]
    (C : SixVsSeven.Circuit I O) (F_target : (I → ZMod 2) → (O → ZMod 2)) :
    ∃ A : O → PureAffine (ZMod 2) I,
      3 ^ C.size *
          ((Finset.univ : Finset (I → ZMod 2)).filter fun x => C.outVal x = F_target x).card ≤
        4 ^ C.size *
          ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
            PureAffine.evalVec A x = F_target x).card := by
  obtain ⟨A, hA⟩ :=
    functionalMulCircuit_exists_affine_agreement_fq
      (SixVsSeven.Circuit.toUnboundedFunc C) (fun _ => rfl) F_target
  have hcard2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hsz : (SixVsSeven.Circuit.toUnboundedFunc C).size = C.size := rfl
  have hfilt :
      ((Finset.univ : Finset (I → ZMod 2)).filter fun x =>
        (SixVsSeven.Circuit.toUnboundedFunc C).outVal x = F_target x) =
      ((Finset.univ : Finset (I → ZMod 2)).filter fun x => C.outVal x = F_target x) := by
    ext x
    simp [SixVsSeven.Circuit.toUnboundedFunc_outVal]
  rw [hcard2, hsz, hfilt] at hA
  exact ⟨A, by simpa using hA⟩

/-- **`(3 / 4) ^ M` Single-Gate Affine-Agreement Inequality for `SixVsSeven.Circuit` Matrix Multiplication**:
Every fan-in-2 XOR–AND circuit `C` computing `n × n` `𝔽₂`-matrix multiplication satisfies
`3 ^ C.size * 2 ^ (n ^ 2 - n ^ 2 / 4) ≤ 4 ^ C.size * 2 ^ (2 * n)`. -/
theorem sixVsSeven_three_fourths_agreement_matMul_bound {n : ℕ}
    (C : SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n))
    (hC : ∀ z : MatMulVar n n n → ZMod 2, C.outVal z = matMulMap (ZMod 2) n z) :
    3 ^ C.size * 2 ^ (n ^ 2 - n ^ 2 / 4) ≤ 4 ^ C.size * 2 ^ (2 * n) := by
  obtain ⟨A, hA⟩ :=
    sixVsSeven_exists_affine_agreement_three_fourths C (matMulMap (ZMod 2) n)
  have hfull :
      ((Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
        C.outVal z = matMulMap (ZMod 2) n z).card = 2 ^ (2 * n ^ 2) := by
    have heq :
        ((Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
          C.outVal z = matMulMap (ZMod 2) n z) = Finset.univ := by
      ext z; simp [hC z]
    rw [heq, Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_sum,
      Fintype.card_prod, Fintype.card_fin]
    congr 1; ring
  have hA' :
      3 ^ C.size * 2 ^ (2 * n ^ 2) ≤
        4 ^ C.size *
          ((Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
            PureAffine.evalVec A z = matMulMap (ZMod 2) n z).card := by
    rw [← hfull]
    refine le_trans ?_ (le_trans hA ?_)
    · apply Nat.mul_le_mul_left; rw [card_filter_univ_congr _ _ _ _ _]
    · apply Nat.mul_le_mul_left; rw [card_filter_univ_congr _ _ _ _ _]
  have haff := f2_matMul_affine_agreement_le n A
  have hcomb :
      3 ^ C.size * 2 ^ (2 * n ^ 2) ≤
        4 ^ C.size * (2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)) :=
    hA'.trans (Nat.mul_le_mul_left (4 ^ C.size) haff)
  have hsplit : 2 * n ^ 2 = (n ^ 2 - n ^ 2 / 4) + (n ^ 2 + n ^ 2 / 4) := by
    have : n ^ 2 / 4 ≤ n ^ 2 := Nat.div_le_self _ _
    omega
  rw [hsplit, pow_add] at hcomb
  have hpos : 0 < 2 ^ (n ^ 2 + n ^ 2 / 4) := Nat.pos_of_ne_zero (by positivity)
  have hcancel :
      (3 ^ C.size * 2 ^ (n ^ 2 - n ^ 2 / 4)) * 2 ^ (n ^ 2 + n ^ 2 / 4) ≤
        (4 ^ C.size * 2 ^ (2 * n)) * 2 ^ (n ^ 2 + n ^ 2 / 4) := by
    linarith
  exact Nat.le_of_mul_le_mul_right hcancel hpos

/-- **Ceiling of the Displayed `(3 / 4) ^ M` Single-Affine-Map Agreement Inequality Alone**:
1. `3 ^ 5 * 2 ^ 2 < 4 ^ 5` (`972 < 1024`, certifying that `(3 / 4) / log₂(4 / 3) ≈ 1.807 < 15 / 8 = 1.875 < 2`).
2. For every `n ≥ 12`, there exists `M < 2 * n ^ 2 - n` (`M ≈ (15 / 8) n²`) that **already satisfies**
   the displayed single-affine-map agreement inequality
   `3 ^ M * 2 ^ (n ^ 2 - n ^ 2 / 4) ≤ 4 ^ M * 2 ^ (2 * n)` on its own (showing that `2 * n ^ 2 - n`
   cannot be deduced solely from `sixVsSeven_three_fourths_agreement_matMul_bound`, whereas combining
   agreement density with gate-elimination and subspace-projection moves can exceed `2 n²` for
   fan-in-2 over `𝔽₂`). -/
theorem fanInTwo_singleGate_agreement_barrier :
    3 ^ 5 * 2 ^ 2 < 4 ^ 5 ∧
    ∀ {n : ℕ}, 12 ≤ n →
      ∃ M : ℕ, M < 2 * n ^ 2 - n ∧
        3 ^ M * 2 ^ (n ^ 2 - n ^ 2 / 4) ≤ 4 ^ M * 2 ^ (2 * n) := by
  refine ⟨by norm_num, fun {n} hn => ?_⟩
  let k : ℕ := (n ^ 2 - n ^ 2 / 4 + 1) / 2
  let M : ℕ := 5 * k
  refine ⟨M, ?_, ?_⟩
  · have hk_le : 2 * k ≤ n ^ 2 - n ^ 2 / 4 + 1 := Nat.mul_div_le _ 2
    have hdiv4 : n ^ 2 ≤ 4 * (n ^ 2 / 4) + 3 := by omega
    have hM_lt : 5 * k < 2 * n ^ 2 - n := by
      have : 8 * n + 35 < n ^ 2 := by nlinarith
      omega
    exact hM_lt
  · have hle_2k : n ^ 2 - n ^ 2 / 4 ≤ 2 * k := by
      dsimp [k]; omega
    have hstep : 3 ^ 5 * 2 ^ 2 ≤ 4 ^ 5 := by norm_num
    have hpow : 3 ^ (5 * k) * 2 ^ (2 * k) ≤ 4 ^ (5 * k) := by
      calc
        3 ^ (5 * k) * 2 ^ (2 * k)
          = (3 ^ 5 * 2 ^ 2) ^ k := by rw [Nat.mul_pow, ← pow_mul, ← pow_mul]
        _ ≤ (4 ^ 5) ^ k := Nat.pow_le_pow_left hstep k
        _ = 4 ^ (5 * k) := by rw [← pow_mul]
    calc
      3 ^ M * 2 ^ (n ^ 2 - n ^ 2 / 4)
        ≤ 3 ^ (5 * k) * 2 ^ (2 * k) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hle_2k)
      _ ≤ 4 ^ (5 * k) := hpow
      _ = 4 ^ M * 1 := (Nat.mul_one _).symm
      _ ≤ 4 ^ M * 2 ^ (2 * n) := Nat.mul_le_mul_left _ Nat.one_le_two_pow

/-! ## Section 3A: Unrestricted-Workspace Dynamic 2-Adic Trace Extraction (`StdInstr` & `Instr`) -/

/-- Shift-and-division-free subset of `StdInstr` (`{one, const, add, sub, mul, bitAnd, bitOr,
bitXor, load, store, bltz, accept, reject}`), permitting arbitrary indirect memory addressing
`load`/`store`, arbitrary conditional branching `bltz`, unrestricted `Int → BitVec W` workspace,
and arbitrary overwriting/re-reading of input and output cells. -/
def _root_.TruthMines.Core.ComputationalModels.WordRAM.StdInstr.isShiftDivFree :
    StdInstr → Bool
  | .udiv _ _ _ | .shl _ _ _ | .shr _ _ _ => false
  | _ => true

@[simp]
lemma isShiftDivFree_toStd (ins : Instr) : ins.toStd.isShiftDivFree = true := by
  cases ins <;> rfl

/-- Dynamic control-and-address trace event recorded at one execution step of `execStd`,
resolving indirect `.load`/`.store` addresses and `.bltz` branch targets while revealing no raw
data words. -/
inductive TraceEvent : Type
  | one (dst : Int)
  | constBit (dst : Int) (b : Bool)
  | xorLike (dst j k : Int)
  | andLike (dst j k : Int)
  | orLike (dst j k : Int)
  | move (dst src : Int)
  | branch (nextPc : ℕ)
  deriving DecidableEq, Repr

/-- Whether a dynamic trace event executes a 2-adically nonlinear gate (`{mul, bitAnd, bitOr}`). -/
def TraceEvent.isNonlinear : TraceEvent → Bool
  | .andLike _ _ _ | .orLike _ _ _ => true
  | _ => false

/-- Optional destination memory cell modified by a dynamic trace event. -/
def TraceEvent.dest? : TraceEvent → Option Int
  | .one dst | .constBit dst _ | .xorLike dst _ _
  | .andLike dst _ _ | .orLike dst _ _ | .move dst _ => some dst
  | .branch _ => none

/-- Number of dynamic nonlinear (`{mul, bitAnd, bitOr}`) steps executed along a trace `tr`. -/
def traceNonlinearCount (tr : List TraceEvent) : ℕ :=
  tr.countP TraceEvent.isNonlinear

/-- Extract the dynamic control-and-address trace of `execStd P t pc m` on unrestricted
`Int → BitVec W` memory. -/
def execControlTrace {W : ℕ} (P : List StdInstr) :
    (t pc : ℕ) → (m : Int → BitVec W) → Option (List TraceEvent)
  | 0, _, _ => none
  | t + 1, pc, m =>
    let step (ev : TraceEvent) (i : Int) (v : BitVec W) :=
      (execControlTrace P t (pc + 1) (fun x => if x = i then v else m x)).map (ev :: ·)
    match P.getD pc .reject with
    | .one i => step (.one i) i 1
    | .const i c => step (.constBit i (c.testBit 0)) i (BitVec.ofNat W c)
    | .add i j k => step (.xorLike i j k) i (m j + m k)
    | .sub i j k => step (.xorLike i j k) i (m j - m k)
    | .mul i j k => step (.andLike i j k) i (m j * m k)
    | .udiv i j k =>
        step (.constBit i false) i (BitVec.ofNat W ((m j).toNat / (m k).toNat))
    | .bitAnd i j k => step (.andLike i j k) i (m j &&& m k)
    | .bitOr i j k => step (.orLike i j k) i (m j ||| m k)
    | .bitXor i j k => step (.xorLike i j k) i (m j ^^^ m k)
    | .shl i j k => step (.constBit i false) i (m j <<< (m k).toNat)
    | .shr i j k => step (.constBit i false) i (m j >>> (m k).toNat)
    | .load i j => step (.move i (m j).toInt) i (m (m j).toInt)
    | .store i j => step (.move (m i).toInt j) (m i).toInt (m j)
    | .bltz i l =>
        let nextPc := if (m i).toInt < 0 then l else pc + 1
        (execControlTrace P t nextPc m).map (.branch nextPc :: ·)
    | .accept => some []
    | .reject => some []

theorem execControlTrace_of_execStd {W : ℕ} (P : List StdInstr) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) {verdict : Bool} {m_f : Int → BitVec W},
      execStd P t pc m = some (verdict, m_f) →
      ∃ tr : List TraceEvent,
        execControlTrace P t pc m = some tr ∧ tr.length + 1 ≤ t
  | 0, _, _, _, _, h => by simp [execStd] at h
  | t + 1, pc, m, verdict, m_f, h => by
    simp only [execStd, execControlTrace] at h ⊢
    cases hpc : P.getD pc .reject <;> simp only [hpc] at h ⊢
    case accept => exact ⟨[], rfl, by simp⟩
    case reject => exact ⟨[], rfl, by simp⟩
    all_goals
      rcases execControlTrace_of_execStd P t _ _ h with ⟨tr, htr, hlen⟩
      simp only [htr, Option.map_some]
      exact ⟨_, rfl, by simp; omega⟩

private def sAffConst {I : Type} (g : ℕ) (c : ZMod 2) : SixVsSeven.Affine I g where
  const := c
  lin _ := 0
  gat _ := 0

private def sAffAdd {I : Type} {g : ℕ} (A B : SixVsSeven.Affine I g) : SixVsSeven.Affine I g where
  const := A.const + B.const
  lin i := A.lin i + B.lin i
  gat j := A.gat j + B.gat j

private def sAffWeaken {I : Type} {g : ℕ} (A : SixVsSeven.Affine I g) :
    SixVsSeven.Affine I (g + 1) where
  const := A.const
  lin := A.lin
  gat := Fin.lastCases 0 A.gat

private def sAffLastGate {I : Type} (g : ℕ) : SixVsSeven.Affine I (g + 1) where
  const := 0
  lin _ := 0
  gat j := if j = Fin.last g then 1 else 0

private lemma evalBelow_sAffConst {I : Type} [Fintype I] {g : ℕ} (c : ZMod 2)
    (x : I → ZMod 2) (b : ℕ) (v : (j : Fin g) → j.val < b → ZMod 2) :
    (sAffConst g c).evalBelow x b v = c := by
  simp [sAffConst, SixVsSeven.Affine.evalBelow]

private lemma evalBelow_sAffAdd {I : Type} [Fintype I] {g : ℕ}
    (A B : SixVsSeven.Affine I g) (x : I → ZMod 2) (b : ℕ)
    (v : (j : Fin g) → j.val < b → ZMod 2) :
    (sAffAdd A B).evalBelow x b v = A.evalBelow x b v + B.evalBelow x b v := by
  unfold sAffAdd SixVsSeven.Affine.evalBelow
  have hg :
      (∑ j : Fin g, if h : j.val < b then (A.gat j + B.gat j) * v j h else 0) =
        (∑ j : Fin g, if h : j.val < b then A.gat j * v j h else 0) +
          (∑ j : Fin g, if h : j.val < b then B.gat j * v j h else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j.val < b <;> simp [hj, add_mul]
  rw [hg]
  simp_rw [add_mul, Finset.sum_add_distrib]
  ring

private lemma evalBelow_sAffWeaken {I : Type} [Fintype I] {g : ℕ}
    (A : SixVsSeven.Affine I g) (x : I → ZMod 2) (b : ℕ) (hb : b ≤ g)
    (v : (j : Fin (g + 1)) → j.val < b → ZMod 2) :
    (sAffWeaken A).evalBelow x b v =
      A.evalBelow x b (fun j hj => v j.castSucc hj) := by
  unfold sAffWeaken SixVsSeven.Affine.evalBelow
  congr 1
  rw [Fin.sum_univ_castSucc]
  have hlast : ¬ ((Fin.last g).val < b) := by simp; omega
  simp only [hlast, ↓reduceDIte, add_zero, Fin.lastCases_castSucc]
  rfl

private structure SymTraceState (I : Type) where
  size : ℕ
  left : Fin size → SixVsSeven.Affine I size
  right : Fin size → SixVsSeven.Affine I size
  cell : Int → SixVsSeven.Affine I size

private abbrev SymTraceState.unitCircuit {I : Type} (S : SymTraceState I) :
    SixVsSeven.Circuit I Unit where
  size := S.size
  left := S.left
  right := S.right
  out _ := sAffConst S.size 0

private abbrev SymTraceState.snocGate {I : Type} (S : SymTraceState I)
    (L R : SixVsSeven.Affine I S.size)
    (dst : Int) (dstExpr : SixVsSeven.Affine I (S.size + 1)) : SymTraceState I where
  size := S.size + 1
  left := Fin.lastCases (sAffWeaken L) (fun j => sAffWeaken (S.left j))
  right := Fin.lastCases (sAffWeaken R) (fun j => sAffWeaken (S.right j))
  cell a := if a = dst then dstExpr else sAffWeaken (S.cell a)

private lemma symTraceState_snocGate_gateVal {I : Type} [Fintype I] (S : SymTraceState I)
    (L R : SixVsSeven.Affine I S.size) (dst : Int) (dstExpr : SixVsSeven.Affine I (S.size + 1))
    (x : I → ZMod 2) :
    (∀ r : Fin S.size,
      (S.snocGate L R dst dstExpr).unitCircuit.gateVal x r.castSucc =
        S.unitCircuit.gateVal x r) ∧
    (S.snocGate L R dst dstExpr).unitCircuit.gateVal x (Fin.last S.size) =
      L.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) *
        R.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) := by
  let S' := S.snocGate L R dst dstExpr
  have hprev : ∀ n : ℕ, ∀ r : Fin S.size, r.val < n →
      S'.unitCircuit.gateVal x r.castSucc = S.unitCircuit.gateVal x r := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr
      conv_lhs => rw [SixVsSeven.Circuit.gateVal]
      conv_rhs => rw [SixVsSeven.Circuit.gateVal]
      have hL : S'.unitCircuit.left r.castSucc = sAffWeaken (S.left r) := by
        dsimp [S', SymTraceState.snocGate, SymTraceState.unitCircuit]
        exact Fin.lastCases_castSucc r
      have hR : S'.unitCircuit.right r.castSucc = sAffWeaken (S.right r) := by
        dsimp [S', SymTraceState.snocGate, SymTraceState.unitCircuit]
        exact Fin.lastCases_castSucc r
      rw [hL, hR, Fin.val_castSucc, evalBelow_sAffWeaken _ _ _ (le_of_lt r.isLt),
        evalBelow_sAffWeaken _ _ _ (le_of_lt r.isLt)]
      have heq_v :
          (fun (j : Fin S.size) (hj : j.val < r.val) => S'.unitCircuit.gateVal x j.castSucc) =
          (fun (j : Fin S.size) (hj : j.val < r.val) => S.unitCircuit.gateVal x j) := by
        funext j hj
        exact ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hr))
      rw [heq_v]
  have hall_prev : ∀ r : Fin S.size,
      S'.unitCircuit.gateVal x r.castSucc = S.unitCircuit.gateVal x r :=
    fun r => hprev S.size r r.isLt
  refine ⟨hall_prev, ?_⟩
  conv_lhs => rw [SixVsSeven.Circuit.gateVal]
  have hL : S'.unitCircuit.left (Fin.last S.size) = sAffWeaken L := by
    dsimp [S', SymTraceState.snocGate, SymTraceState.unitCircuit]
    exact Fin.lastCases_last
  have hR : S'.unitCircuit.right (Fin.last S.size) = sAffWeaken R := by
    dsimp [S', SymTraceState.snocGate, SymTraceState.unitCircuit]
    exact Fin.lastCases_last
  rw [hL, hR, Fin.val_last, evalBelow_sAffWeaken _ _ _ le_rfl, evalBelow_sAffWeaken _ _ _ le_rfl]
  have heq_v :
      (fun (j : Fin S.size) (_hj : j.val < S.size) => S'.unitCircuit.gateVal x j.castSucc) =
      (fun (j : Fin S.size) (_hj : j.val < S.size) => S.unitCircuit.gateVal x j) := by
    funext j _; exact hall_prev j
  rw [heq_v]

private def SymTraceState.stepEvent {I : Type} (S : SymTraceState I) :
    TraceEvent → SymTraceState I
  | .one dst =>
    { S with cell := fun a => if a = dst then sAffConst S.size 1 else S.cell a }
  | .constBit dst b =>
    { S with cell := fun a => if a = dst then sAffConst S.size (if b then 1 else 0) else S.cell a }
  | .xorLike dst j k =>
    { S with cell := fun a => if a = dst then sAffAdd (S.cell j) (S.cell k) else S.cell a }
  | .andLike dst j k =>
    S.snocGate (S.cell j) (S.cell k) dst (sAffLastGate S.size)
  | .orLike dst j k =>
    S.snocGate
      (sAffAdd (sAffConst S.size 1) (S.cell j))
      (sAffAdd (sAffConst S.size 1) (S.cell k))
      dst
      (sAffAdd (sAffConst (S.size + 1) 1) (sAffLastGate S.size))
  | .move dst src =>
    { S with cell := fun a => if a = dst then S.cell src else S.cell a }
  | .branch _ => S

private def SymTraceState.foldTrace {I : Type} :
    List TraceEvent → SymTraceState I → SymTraceState I
  | [], S => S
  | ev :: rest, S => SymTraceState.foldTrace rest (S.stepEvent ev)

private lemma foldTrace_size {I : Type} (tr : List TraceEvent) (S : SymTraceState I) :
    (SymTraceState.foldTrace tr S).size = S.size + traceNonlinearCount tr := by
  induction tr generalizing S with
  | nil => simp [SymTraceState.foldTrace, traceNonlinearCount]
  | cons ev rest ih =>
    simp only [SymTraceState.foldTrace]
    rw [ih]
    unfold traceNonlinearCount
    rw [List.countP_cons]
    have hstep : (S.stepEvent ev).size = S.size + (if ev.isNonlinear then 1 else 0) := by
      cases ev <;> rfl
    rw [hstep]
    omega
private lemma foldTrace_sound {I : Type} [Fintype I] {W : ℕ} (hW : 1 ≤ W)
    (P : List StdInstr) (hfree : ∀ ins ∈ P, ins.isShiftDivFree = true) :
    ∀ (t pc : ℕ) (m m_f : Int → BitVec W) (verdict : Bool) (tr : List TraceEvent)
      (S : SymTraceState I) (x : I → ZMod 2),
      execStd P t pc m = some (verdict, m_f) →
      execControlTrace P t pc m = some tr →
      (∀ a : Int,
        (S.cell a).evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) = lsbZMod2 (m a)) →
      ∀ a : Int,
        ((SymTraceState.foldTrace tr S).cell a).evalBelow x
          (SymTraceState.foldTrace tr S).size
          (fun j _ => (SymTraceState.foldTrace tr S).unitCircuit.gateVal x j) =
          lsbZMod2 (m_f a) := by
  have evalLast : ∀ (S : SymTraceState I) (x : I → ZMod 2)
      (L R : SixVsSeven.Affine I S.size) (dst : Int)
      (dstExpr : SixVsSeven.Affine I (S.size + 1)),
      let S' := S.snocGate L R dst dstExpr
      (sAffLastGate (I := I) S.size).evalBelow x S'.size
        (fun j _ => S'.unitCircuit.gateVal x j) =
      L.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) *
        R.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) := by
    intro S x L R dst dstExpr S'
    obtain ⟨_, hlast⟩ := symTraceState_snocGate_gateVal S L R dst dstExpr x
    unfold sAffLastGate SixVsSeven.Affine.evalBelow
    simp only [zero_add, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_eq_single (Fin.last S.size)]
    · have hlt : (Fin.last S.size).val < S.size + 1 := Nat.lt_succ_self _
      change (if h : (Fin.last S.size).val < S.size + 1 then
          (if Fin.last S.size = Fin.last S.size then (1 : ZMod 2) else 0) *
            S'.unitCircuit.gateVal x (Fin.last S.size)
        else 0) = _
      simp only [hlt, ↓reduceDIte, ↓reduceIte, one_mul]
      exact hlast
    · intro j _ hj
      by_cases hlt : j.val < S'.size <;> simp [hlt, hj]
    · intro habs; exact (habs (Finset.mem_univ _)).elim
  have evalWeakenOld : ∀ (S : SymTraceState I) (x : I → ZMod 2)
      (L R : SixVsSeven.Affine I S.size) (dst : Int)
      (dstExpr : SixVsSeven.Affine I (S.size + 1)) (A : SixVsSeven.Affine I S.size),
      let S' := S.snocGate L R dst dstExpr
      (sAffWeaken A).evalBelow x S'.size (fun j _ => S'.unitCircuit.gateVal x j) =
        A.evalBelow x S.size (fun j _ => S.unitCircuit.gateVal x j) := by
    intro S x L R dst dstExpr A S'
    obtain ⟨hprev, _⟩ := symTraceState_snocGate_gateVal S L R dst dstExpr x
    unfold sAffWeaken SixVsSeven.Affine.evalBelow
    congr 1
    change (∑ j : Fin (S.size + 1), if h : j.val < S.size + 1 then
        Fin.lastCases 0 A.gat j * S'.unitCircuit.gateVal x j else 0) = _
    rw [Fin.sum_univ_castSucc]
    have hlast_lt : (Fin.last S.size).val < S.size + 1 := Nat.lt_succ_self _
    simp only [hlast_lt, ↓reduceDIte, Fin.lastCases_last, zero_mul, add_zero,
      Fin.lastCases_castSucc]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj1 : j.castSucc.val < S.size + 1 := Nat.lt_succ_of_lt j.isLt
    have hj0 : j.val < S.size := j.isLt
    simp only [hj1, hj0, ↓reduceDIte]
    rw [hprev j]
  have hget_free : ∀ pc : ℕ, (P.getD pc .reject).isShiftDivFree = true := fun pc => by
    simp only [List.getD_eq_getElem?_getD]
    cases h : P[pc]? with
    | none => rfl
    | some ins => exact hfree ins (List.mem_of_getElem? h)
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ _ hex; simp [execStd] at hex
  | succ t ih =>
    intro pc m m_f verdict tr S x hex htr hmatch
    have hpc_free := hget_free pc
    simp only [execStd, execControlTrace] at hex htr
    cases hpc : P.getD pc .reject
    case udiv => rw [hpc] at hpc_free; cases hpc_free
    case shl => rw [hpc] at hpc_free; cases hpc_free
    case shr => rw [hpc] at hpc_free; cases hpc_free
    case accept =>
      rw [hpc] at hex htr
      simp only [Option.some.injEq, Prod.mk.injEq] at hex htr
      rcases hex with ⟨_, rfl⟩
      subst htr
      exact hmatch
    case reject =>
      rw [hpc] at hex htr
      simp only [Option.some.injEq, Prod.mk.injEq] at hex htr
      rcases hex with ⟨_, rfl⟩
      subst htr
      exact hmatch
    case bltz i l =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      exact ih _ m m_f verdict tr' S x hex htr' hmatch
    case one dst =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.one dst)) x hex htr' (fun a => ?_)
      dsimp [SymTraceState.stepEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte, evalBelow_sAffConst]
        exact (lsbZMod2_one hW).symm
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case const dst c =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.constBit dst (c.testBit 0))) x
        hex htr' (fun a => ?_)
      dsimp [SymTraceState.stepEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte, evalBelow_sAffConst, lsbZMod2_ofNat hW]
        rw [Nat.testBit_zero, ← ZMod.natCast_mod c 2]
        rcases Nat.mod_two_eq_zero_or_one c with h0 | h1
        · simp [h0]
        · simp [h1]
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case add dst j k =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.xorLike dst j k)) x hex htr' (fun a => ?_)
      dsimp [SymTraceState.stepEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte, evalBelow_sAffAdd, hmatch j, hmatch k, lsbZMod2_add hW]
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case sub dst j k =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.xorLike dst j k)) x hex htr' (fun a => ?_)
      dsimp [SymTraceState.stepEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte, evalBelow_sAffAdd, hmatch j, hmatch k, lsbZMod2_sub hW]
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case bitXor dst j k =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.xorLike dst j k)) x hex htr' (fun a => ?_)
      dsimp [SymTraceState.stepEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte, evalBelow_sAffAdd, hmatch j, hmatch k, lsbZMod2_xor]
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case mul dst j k =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.andLike dst j k)) x hex htr' (fun a => ?_)
      dsimp only [SymTraceState.stepEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte]
        rw [evalLast S x (S.cell j) (S.cell k) dst (sAffLastGate S.size),
          hmatch j, hmatch k, lsbZMod2_mul hW]
      · simp only [ha, ↓reduceIte]
        rw [evalWeakenOld S x (S.cell j) (S.cell k) dst (sAffLastGate S.size) (S.cell a), hmatch a]
    case bitAnd dst j k =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.andLike dst j k)) x hex htr' (fun a => ?_)
      dsimp only [SymTraceState.stepEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte]
        rw [evalLast S x (S.cell j) (S.cell k) dst (sAffLastGate S.size),
          hmatch j, hmatch k, lsbZMod2_and]
      · simp only [ha, ↓reduceIte]
        rw [evalWeakenOld S x (S.cell j) (S.cell k) dst (sAffLastGate S.size) (S.cell a), hmatch a]
    case bitOr dst j k =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.orLike dst j k)) x hex htr' (fun a => ?_)
      dsimp only [SymTraceState.stepEvent]
      let L := sAffAdd (sAffConst S.size 1) (S.cell j)
      let R := sAffAdd (sAffConst S.size 1) (S.cell k)
      let E := sAffAdd (sAffConst (S.size + 1) 1) (sAffLastGate (I := I) S.size)
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte, evalBelow_sAffAdd, evalBelow_sAffConst]
        rw [evalLast S x L R dst E]
        dsimp [L, R]
        rw [evalBelow_sAffAdd, evalBelow_sAffAdd, evalBelow_sAffConst,
          hmatch j, hmatch k, lsbZMod2_or]
      · simp only [ha, ↓reduceIte]
        rw [evalWeakenOld S x L R dst E (S.cell a), hmatch a]
    case load dst j =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.move dst (m j).toInt)) x
        hex htr' (fun a => ?_)
      dsimp [SymTraceState.stepEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte, hmatch (m j).toInt]
      · simp only [ha, ↓reduceIte, hmatch a]
    case store i j =>
      rw [hpc] at hex htr
      dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepEvent (.move (m i).toInt j)) x
        hex htr' (fun a => ?_)
      dsimp [SymTraceState.stepEvent]
      by_cases ha : a = (m i).toInt
      · simp only [ha, ↓reduceIte, hmatch j]
      · simp only [ha, ↓reduceIte, hmatch a]

private def initSymTraceState (n : ℕ) : SymTraceState (MatMulVar n n n) where
  size := 0
  left r := r.elim0
  right r := r.elim0
  cell a :=
    if a < 0 then sAffConst 0 0
    else if a = 0 then sAffConst 0 (n : ZMod 2)
    else if hA : a.toNat - 1 < n * n then
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hp
        · simp at hA
        · exact hp
      let u := a.toNat - 1
      let ik : Fin n × Fin n := (⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hA⟩,
        ⟨u % n, Nat.mod_lt u hn⟩)
      { const := 0
        lin := fun v => if v = .inl ik then 1 else 0
        gat := fun r => r.elim0 }
    else if hB : a.toNat - (1 + n * n) < n * n ∧ 1 + n * n ≤ a.toNat then
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hp
        · simp at hB
        · exact hpos_of_lt hB.1
      let u := a.toNat - (1 + n * n)
      let kj : Fin n × Fin n := (⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hB.1⟩,
        ⟨u % n, Nat.mod_lt u hn⟩)
      { const := 0
        lin := fun v => if v = .inr kj then 1 else 0
        gat := fun r => r.elim0 }
    else sAffConst 0 0
where
  hpos_of_lt {x n : ℕ} (h : x < n * n) : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | hp
    · simp at h
    · exact hp

/-- Compile any dynamic control-and-address trace `tr : List TraceEvent` into a fan-in-2 XOR–AND
circuit `SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n)` of size `traceNonlinearCount tr`
reading output LSBs at `1 + 2 n² .. 3 n²`. -/
def compileTraceCircuit (n : ℕ) (tr : List TraceEvent) :
    SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n) :=
  let S_f := SymTraceState.foldTrace tr (initSymTraceState n)
  { size := S_f.size
    left := S_f.left
    right := S_f.right
    out := fun ij => S_f.cell ((1 + 2 * n * n + (ij.1.1 * n + ij.2.1) : ℕ) : Int) }

@[simp]
lemma size_compileTraceCircuit (n : ℕ) (tr : List TraceEvent) :
    (compileTraceCircuit n tr).size = traceNonlinearCount tr := by
  dsimp [compileTraceCircuit]
  rw [foldTrace_size]
  simp [initSymTraceState]

private lemma length_rowByRow_w5 (n : ℕ) (M : Fin n → Fin n → Int) :
    (rowByRow M).length = n * n := by
  unfold rowByRow rowByRowRect
  have hgen : ∀ (m : ℕ) (F : Fin m → Fin n → Int),
      ((List.ofFn fun u : Fin m => List.ofFn fun v : Fin n => F u v).flatten).length = m * n := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro F
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, List.length_ofFn,
        ih (fun a b => F a.succ b), Nat.succ_mul, add_comm]
  exact hgen n M

private lemma getElem?_rowByRow_w5 {n : ℕ} (M : Fin n → Fin n → Int) (i k : Fin n) :
    (rowByRow M)[i.1 * n + k.1]? = some (M i k) := by
  unfold rowByRow rowByRowRect
  have hgen : ∀ {m : ℕ} (F : Fin m → Fin n → Int) (u : Fin m) (v : Fin n),
      ((List.ofFn fun a : Fin m => List.ofFn fun b : Fin n => F a b).flatten)[u.1 * n + v.1]? =
        some (F u v) := by
    intro m
    induction m with
    | zero => intro _ u _; exact u.elim0
    | succ m ih =>
      intro F u v
      rw [List.ofFn_succ, List.flatten_cons]
      refine Fin.cases ?_ ?_ u
      · simp only [Fin.val_zero, zero_mul, zero_add]
        rw [List.getElem?_append_left (by simp [v.2])]
        simp [v.2]
      · intro u'
        have hge : (List.ofFn fun b : Fin n => F 0 b).length ≤ u'.1 * n + n + v.1 := by
          simp; omega
        have hidx : (u'.succ).1 * n + v.1 = u'.1 * n + n + v.1 := by
          simp [Fin.val_succ, Nat.succ_mul]
        rw [hidx, List.getElem?_append_right hge]
        have hsub : u'.1 * n + n + v.1 - (List.ofFn fun b : Fin n => F 0 b).length =
            u'.1 * n + v.1 := by simp; omega
        rw [hsub]
        exact ih (fun a b => F a.succ b) u' v
  exact hgen M i k

/-- Encode `z : MatMulVar n n n → ZMod 2` as a pair of `{0, 1}`-valued integer matrices. -/
def zmod2VarToIntMats {n : ℕ} (z : MatMulVar n n n → ZMod 2) :
    (Fin n → Fin n → Int) × (Fin n → Fin n → Int) :=
  (fun i k => if z (.inl (i, k)) = 0 then 0 else 1,
   fun k j => if z (.inr (k, j)) = 0 then 0 else 1)

lemma zmod2VarToIntMats_zero_or_one {n : ℕ} (z : MatMulVar n n n → ZMod 2) :
    (∀ i k, (zmod2VarToIntMats z).1 i k = 0 ∨ (zmod2VarToIntMats z).1 i k = 1) ∧
    (∀ k j, (zmod2VarToIntMats z).2 k j = 0 ∨ (zmod2VarToIntMats z).2 k j = 1) := by
  refine ⟨fun i k => ?_, fun k j => ?_⟩ <;> (dsimp [zmod2VarToIntMats]; split_ifs <;> simp)

private lemma initSymTraceState_matches_loadWords {n W : ℕ} (hW : 1 ≤ W)
    (z : MatMulVar n n n → ZMod 2) (a : Int) :
    let S₀ := initSymTraceState n
    let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))
    (S₀.cell a).evalBelow z S₀.size (fun r _ => S₀.unitCircuit.gateVal z r) =
      lsbZMod2 (m₀ a) := by
  intro S₀ m₀
  let A_int := (zmod2VarToIntMats z).1
  let B_int := (zmod2VarToIntMats z).2
  by_cases ha_neg : a < 0
  · dsimp [S₀, initSymTraceState, m₀, loadWords]
    simp only [ha_neg, ↓reduceIte, evalBelow_sAffConst]
    change (0 : ZMod 2) = lsbZMod2 (BitVec.ofNat W 0)
    rw [lsbZMod2_ofNat hW]; simp
  · by_cases ha0 : a = 0
    · subst ha0
      have hm0 : m₀ 0 = BitVec.ofNat W n := by
        simp [m₀, loadWords, List.getD_eq_getElem?_getD]
      dsimp only [S₀, initSymTraceState]
      simp only [show ¬ ((0 : Int) < 0) by omega, ↓reduceIte, evalBelow_sAffConst]
      rw [hm0, lsbZMod2_ofNat hW]
    · have ha_pos : 1 ≤ a.toNat := by omega
      by_cases hA_rng : a.toNat - 1 < n * n
      · have hn : 0 < n := by
          rcases Nat.eq_zero_or_pos n with rfl | hp
          · simp at hA_rng
          · exact hp
        let u := a.toNat - 1
        let p : Fin n := ⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hA_rng⟩
        let q : Fin n := ⟨u % n, Nat.mod_lt u hn⟩
        have hu_eq : p.1 * n + q.1 = u := by
          have := Nat.div_add_mod u n
          dsimp [p, q]; nlinarith
        dsimp only [S₀, initSymTraceState]
        simp only [eq_false ha_neg, eq_false ha0, eq_true hA_rng, ↓reduceIte, ↓reduceDIte]
        unfold SixVsSeven.Affine.evalBelow
        simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
        rw [Finset.sum_eq_single (.inl (p, q))]
        · have hpq : (p, q) = (⟨(a.toNat - 1) / n, (Nat.div_lt_iff_lt_mul hn).mpr hA_rng⟩,
              ⟨(a.toNat - 1) % n, Nat.mod_lt (a.toNat - 1) hn⟩) := rfl
          simp only [← hpq, ↓reduceIte, one_mul]
          dsimp [m₀, loadWords, IntMatMulProblem]
          simp only [ha_neg, ↓reduceIte, List.getD_eq_getElem?_getD]
          have ha_idx : a.toNat = u + 1 := by omega
          rw [ha_idx, List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [length_rowByRow_w5]; exact hA_rng),
            ← hu_eq, getElem?_rowByRow_w5 A_int p q]
          dsimp [Option.getD, A_int, zmod2VarToIntMats]
          exact (lsbZMod2_ofInt_bit hW (z (.inl (p, q)))).symm
        · intro v _ hv
          have hpq : (p, q) = (⟨(a.toNat - 1) / n, (Nat.div_lt_iff_lt_mul hn).mpr hA_rng⟩,
              ⟨(a.toNat - 1) % n, Nat.mod_lt (a.toNat - 1) hn⟩) := rfl
          simp [← hpq, hv]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
      · by_cases hB_rng : a.toNat - (1 + n * n) < n * n ∧ 1 + n * n ≤ a.toNat
        · have hn : 0 < n := by
            rcases Nat.eq_zero_or_pos n with rfl | hp
            · simp at hB_rng
            · exact hp
          let u := a.toNat - (1 + n * n)
          let p : Fin n := ⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hB_rng.1⟩
          let q : Fin n := ⟨u % n, Nat.mod_lt u hn⟩
          have hu_eq : p.1 * n + q.1 = u := by
            have := Nat.div_add_mod u n
            dsimp [p, q]; nlinarith
          dsimp only [S₀, initSymTraceState]
          simp only [eq_false ha_neg, eq_false ha0, eq_false hA_rng, eq_true hB_rng,
            ↓reduceIte, ↓reduceDIte]
          unfold SixVsSeven.Affine.evalBelow
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
          rw [Finset.sum_eq_single (.inr (p, q))]
          · have hpq : (p, q) =
                (⟨(a.toNat - (1 + n * n)) / n, (Nat.div_lt_iff_lt_mul hn).mpr hB_rng.1⟩,
                 ⟨(a.toNat - (1 + n * n)) % n, Nat.mod_lt (a.toNat - (1 + n * n)) hn⟩) := rfl
            simp only [← hpq, ↓reduceIte, one_mul]
            dsimp [m₀, loadWords, IntMatMulProblem]
            simp only [ha_neg, ↓reduceIte, List.getD_eq_getElem?_getD]
            have ha_idx : a.toNat = (n * n + u) + 1 := by omega
            rw [ha_idx, List.getElem?_cons_succ]
            have hge : (rowByRow A_int).length ≤ n * n + u := by
              rw [length_rowByRow_w5]; omega
            rw [List.getElem?_append_right hge]
            have hsub : n * n + u - (rowByRow A_int).length = p.1 * n + q.1 := by
              rw [length_rowByRow_w5, hu_eq]; omega
            rw [hsub, getElem?_rowByRow_w5 B_int p q]
            dsimp [Option.getD, B_int, zmod2VarToIntMats]
            exact (lsbZMod2_ofInt_bit hW (z (.inr (p, q)))).symm
          · intro v _ hv
            have hpq : (p, q) =
                (⟨(a.toNat - (1 + n * n)) / n, (Nat.div_lt_iff_lt_mul hn).mpr hB_rng.1⟩,
                 ⟨(a.toNat - (1 + n * n)) % n, Nat.mod_lt (a.toNat - (1 + n * n)) hn⟩) := rfl
            simp [← hpq, hv]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
        · have h2nn : 2 * n * n = n * n + n * n := by ring
          have ha_out : 1 + 2 * n * n ≤ a.toNat := by omega
          dsimp only [S₀, initSymTraceState]
          simp only [eq_false ha_neg, eq_false ha0, eq_false hA_rng, eq_false hB_rng,
            ↓reduceIte, ↓reduceDIte, evalBelow_sAffConst]
          dsimp [m₀, loadWords, IntMatMulProblem]
          simp only [ha_neg, ↓reduceIte, List.getD_eq_getElem?_getD]
          have hlen_tot :
              ((n : Int) :: (rowByRow A_int ++ rowByRow B_int)).length = 1 + 2 * n * n := by
            simp [length_rowByRow_w5]; ring
          rw [List.getElem?_eq_none (by rw [hlen_tot]; exact ha_out)]
          dsimp [Option.getD]
          change (0 : ZMod 2) = lsbZMod2 (BitVec.ofNat W 0)
          rw [lsbZMod2_ofNat hW]; simp

/-- **Dynamic 2-Adic Trace Compilation Soundness (Unrestricted `Int → BitVec W` Memory)**:
For any shift-and-division-free `P : List StdInstr`, word length `W ≥ 1`, and `{0, 1}` input `z`,
if `P` solves `IntMatMulProblem` on `zmod2VarToIntMats z` along trace `tr`, then
`(compileTraceCircuit n tr).outVal z = matMulMap (ZMod 2) n z`. -/
theorem compileTraceCircuit_outVal_of_solvedByStd {n W t : ℕ} (hW : 1 ≤ W)
    (P : List StdInstr) (hfree : ∀ ins ∈ P, ins.isShiftDivFree = true)
    (z : MatMulVar n n n → ZMod 2) (tr : List TraceEvent)
    (hsol : IntMatMulProblem.SolvedByStd (n := n) (zmod2VarToIntMats z) P W t)
    (htr : execControlTrace P t 0
      (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) = some tr) :
    (compileTraceCircuit n tr).outVal z = matMulMap (ZMod 2) n z := by
  rcases hsol with ⟨verdict, m_f, hex, _, hout⟩
  let S_f := SymTraceState.foldTrace tr (initSymTraceState n)
  let C := compileTraceCircuit n tr
  have hgate_eq : ∀ r : Fin S_f.size, C.gateVal z r = S_f.unitCircuit.gateVal z r := by
    have hgen : ∀ m : ℕ, ∀ r : Fin S_f.size, r.val < m →
        C.gateVal z r = S_f.unitCircuit.gateVal z r := by
      intro m
      induction m with
      | zero => intro r hr; omega
      | succ m ih =>
        intro r hr
        let r' : Fin C.size := r
        change C.gateVal z r' = S_f.unitCircuit.gateVal z r
        rw [SixVsSeven.Circuit.gateVal.eq_def, SixVsSeven.Circuit.gateVal.eq_def]
        have hv :
            (fun (j : Fin S_f.size) (hj : j.val < r.val) => C.gateVal z j) =
            (fun (j : Fin S_f.size) (hj : j.val < r.val) => S_f.unitCircuit.gateVal z j) := by
          funext j hj
          exact ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hr))
        change ((S_f.left r).evalBelow z r.val (fun j _ => C.gateVal z j)) *
            ((S_f.right r).evalBelow z r.val (fun j _ => C.gateVal z j)) =
          ((S_f.left r).evalBelow z r.val (fun j _ => S_f.unitCircuit.gateVal z j)) *
            ((S_f.right r).evalBelow z r.val (fun j _ => S_f.unitCircuit.gateVal z j))
        rw [hv]
    exact fun r => hgen S_f.size r r.isLt
  have hfin := foldTrace_sound hW P hfree t 0 _ m_f verdict tr (initSymTraceState n) z
    hex htr (initSymTraceState_matches_loadWords hW z)
  ext ⟨i, j⟩
  have hout_eq :
      C.outVal z (i, j) = lsbZMod2 (m_f ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)) := by
    unfold SixVsSeven.Circuit.outVal
    have hv :
        (fun (r : Fin S_f.size) (_ : r.val < S_f.size) => C.gateVal z r) =
        (fun (r : Fin S_f.size) (_ : r.val < S_f.size) => S_f.unitCircuit.gateVal z r) := by
      funext r _; exact hgate_eq r
    change (S_f.cell ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)).evalBelow z
        S_f.size (fun r _ => C.gateVal z r) = _
    rw [hv]
    exact hfin _
  rw [hout_eq, ← lsbZMod2_eq_toInt_cast hW]
  have hlen_in : (IntMatMulProblem.input (zmod2VarToIntMats z)).length = 2 * n * n := by
    dsimp [IntMatMulProblem, zmod2VarToIntMats]
    rw [List.length_append, length_rowByRow_w5, length_rowByRow_w5]
    ring
  have hout_ij := hout i j
  rw [hlen_in] at hout_ij
  dsimp only at hout_ij ⊢
  rw [hout_ij]
  push_cast
  unfold matMulMap
  refine Finset.sum_congr rfl fun k _ => ?_
  have hbit_id : ∀ b : ZMod 2, (if b = 0 then (0 : ZMod 2) else 1) = b := by
    intro b
    fin_cases b <;> rfl
  rw [hbit_id (z (.inl (i, k))), hbit_id (z (.inr (k, j)))]

/-- **Unrestricted-`Θ(n²)`-Workspace Adaptive Trace–Multiplication Trade-Off (`StdInstr`)**:
On completely unrestricted `Int → BitVec W` memory (allowing `Θ(n²)` or larger workspace,
rewritable inputs and outputs, indirect `load`/`store`, and adaptive `bltz` branching) at **every**
word length `W ≥ 1`, if a shift-and-division-free `P : List StdInstr` solves `{0, 1}` `n × n`
`IntMatMulProblem` in `t` steps such that every `{0, 1}` input follows a trace `tr ∈ Traces` with
`traceNonlinearCount tr ≤ M_nl`, then
`3 ^ M_nl * 2 ^ (n ^ 2 - n ^ 2 / 4) ≤ Traces.card * 4 ^ M_nl * 2 ^ (2 * n)`. -/
theorem unrestrictedWorkspace_shiftFree_trace_tradeoff {n W t M_nl : ℕ} (hW : 1 ≤ W)
    (P : List StdInstr) (hfree : ∀ ins ∈ P, ins.isShiftDivFree = true)
    (Traces : Finset (List TraceEvent))
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t)
    (hcover : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      ∃ tr ∈ Traces,
        execControlTrace P t 0 (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) =
          some tr ∧
        traceNonlinearCount tr ≤ M_nl) :
    3 ^ M_nl * 2 ^ (n ^ 2 - n ^ 2 / 4) ≤ Traces.card * 4 ^ M_nl * 2 ^ (2 * n) := by
  let fib (tr : List TraceEvent) : Finset (MatMulVar n n n → ZMod 2) :=
    Finset.univ.filter fun z =>
      execControlTrace P t 0
        (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) = some tr
  have huniv_sub : (Finset.univ : Finset (MatMulVar n n n → ZMod 2)) ⊆ Traces.biUnion fib := by
    intro z _
    rcases zmod2VarToIntMats_zero_or_one z with ⟨hA, hB⟩
    obtain ⟨tr, htr_mem, htr_eq, _⟩ := hcover _ _ hA hB
    exact Finset.mem_biUnion.mpr ⟨tr, htr_mem, Finset.mem_filter.mpr ⟨Finset.mem_univ z, htr_eq⟩⟩
  have hcard_univ : Fintype.card (MatMulVar n n n → ZMod 2) = 2 ^ (2 * n ^ 2) := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    congr 1; ring
  have hsum_ge : 2 ^ (2 * n ^ 2) ≤ ∑ tr ∈ Traces, (fib tr).card := by
    calc
      2 ^ (2 * n ^ 2) = (Finset.univ : Finset (MatMulVar n n n → ZMod 2)).card := by
        rw [Finset.card_univ, hcard_univ]
      _ ≤ (Traces.biUnion fib).card := Finset.card_le_card huniv_sub
      _ ≤ ∑ tr ∈ Traces, (fib tr).card := Finset.card_biUnion_le
  have hfib_bound : ∀ tr ∈ Traces,
      3 ^ M_nl * (fib tr).card ≤ 4 ^ M_nl * (2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)) := by
    intro tr _
    by_cases hne : (fib tr).Nonempty
    · rcases hne with ⟨z₀, hz₀⟩
      have htr₀ : execControlTrace P t 0
          (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z₀))) = some tr :=
        (Finset.mem_filter.mp hz₀).2
      rcases zmod2VarToIntMats_zero_or_one z₀ with ⟨hA₀, hB₀⟩
      obtain ⟨tr', _, htr'_eq, hnl_le⟩ := hcover _ _ hA₀ hB₀
      have htr_eq' : tr' = tr := Option.some.inj (htr'_eq.symm.trans htr₀)
      subst htr_eq'
      let C := compileTraceCircuit n tr'
      have hsz : C.size = traceNonlinearCount tr' := size_compileTraceCircuit n tr'
      have hsub_agree :
          fib tr' ⊆ Finset.univ.filter fun z => C.outVal z = matMulMap (ZMod 2) n z := by
        intro z hz
        have htr_z := (Finset.mem_filter.mp hz).2
        rcases zmod2VarToIntMats_zero_or_one z with ⟨hAz, hBz⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z,
          compileTraceCircuit_outVal_of_solvedByStd hW P hfree z tr'
            (hsol _ _ hAz hBz) htr_z⟩
      obtain ⟨A_aff, hA_aff⟩ :=
        sixVsSeven_exists_affine_agreement_three_fourths C (matMulMap (ZMod 2) n)
      have hA_aff' :
          3 ^ C.size *
              ((Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
                C.outVal z = matMulMap (ZMod 2) n z).card ≤
            4 ^ C.size *
              ((Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
                PureAffine.evalVec A_aff z = matMulMap (ZMod 2) n z).card := by
        refine le_trans ?_ (le_trans hA_aff ?_)
        · apply Nat.mul_le_mul_left; rw [card_filter_univ_congr _ _ _ _ _]
        · apply Nat.mul_le_mul_left; rw [card_filter_univ_congr _ _ _ _ _]
      have haff_le := f2_matMul_affine_agreement_le n A_aff
      have h1 : 3 ^ C.size * (fib tr').card ≤
          4 ^ C.size * (2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)) := by
        calc
          3 ^ C.size * (fib tr').card
            ≤ 3 ^ C.size *
                ((Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
                  C.outVal z = matMulMap (ZMod 2) n z).card :=
              Nat.mul_le_mul_left _ (Finset.card_le_card hsub_agree)
          _ ≤ 4 ^ C.size *
                ((Finset.univ : Finset (MatMulVar n n n → ZMod 2)).filter fun z =>
                  PureAffine.evalVec A_aff z = matMulMap (ZMod 2) n z).card := hA_aff'
          _ ≤ 4 ^ C.size * (2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)) :=
              Nat.mul_le_mul_left _ haff_le
      rw [hsz] at h1
      have hrem : 3 ^ (M_nl - traceNonlinearCount tr') ≤
          4 ^ (M_nl - traceNonlinearCount tr') :=
        Nat.pow_le_pow_left (by omega) _
      have hsplitM : (M_nl - traceNonlinearCount tr') + traceNonlinearCount tr' = M_nl :=
        Nat.sub_add_cancel hnl_le
      calc
        3 ^ M_nl * (fib tr').card
          = 3 ^ (M_nl - traceNonlinearCount tr') *
              (3 ^ traceNonlinearCount tr' * (fib tr').card) := by
                conv_lhs => rw [← hsplitM]
                rw [pow_add, mul_assoc]
        _ ≤ 4 ^ (M_nl - traceNonlinearCount tr') *
              (4 ^ traceNonlinearCount tr' * (2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4))) :=
            Nat.mul_le_mul hrem h1
        _ = 4 ^ M_nl * (2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)) := by
            rw [← mul_assoc, ← pow_add, hsplitM]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  have htot :
      3 ^ M_nl * 2 ^ (2 * n ^ 2) ≤
        (Traces.card * 4 ^ M_nl * 2 ^ (2 * n)) * 2 ^ (n ^ 2 + n ^ 2 / 4) := by
    calc
      3 ^ M_nl * 2 ^ (2 * n ^ 2)
        ≤ 3 ^ M_nl * ∑ tr ∈ Traces, (fib tr).card := Nat.mul_le_mul_left _ hsum_ge
      _ = ∑ tr ∈ Traces, 3 ^ M_nl * (fib tr).card := Finset.mul_sum _ _ _
      _ ≤ ∑ _tr ∈ Traces, 4 ^ M_nl * (2 ^ (2 * n) * 2 ^ (n ^ 2 + n ^ 2 / 4)) :=
          Finset.sum_le_sum hfib_bound
      _ = (Traces.card * 4 ^ M_nl * 2 ^ (2 * n)) * 2 ^ (n ^ 2 + n ^ 2 / 4) := by
          rw [Finset.sum_const, smul_eq_mul]; ring
  have hsplit : 2 * n ^ 2 = (n ^ 2 - n ^ 2 / 4) + (n ^ 2 + n ^ 2 / 4) := by
    have : n ^ 2 / 4 ≤ n ^ 2 := Nat.div_le_self _ _
    omega
  rw [hsplit, pow_add, ← mul_assoc] at htot
  exact Nat.le_of_mul_le_mul_right htot (Nat.pos_of_ne_zero (by positivity))

/-- **Unrestricted-Workspace Adaptive Trace–Multiplication Trade-Off for Minimal `Instr` Word RAM**:
Direct specialization of `unrestrictedWorkspace_shiftFree_trace_tradeoff` to `IntMatMulProblem.SolvedBy`
on the minimal arithmetic `{1, +, -, *, load, store, bltz, accept, reject}` Word RAM. -/
theorem unrestrictedWorkspace_minimalInstr_trace_tradeoff {n W t M_nl : ℕ} (hW : 1 ≤ W)
    (P₀ : List Instr) (Traces : Finset (List TraceEvent))
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedBy (n := n) (A, B) P₀ W t)
    (hcover : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      ∃ tr ∈ Traces,
        execControlTrace (P₀.map Instr.toStd) t 0
          (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) = some tr ∧
        traceNonlinearCount tr ≤ M_nl) :
    3 ^ M_nl * 2 ^ (n ^ 2 - n ^ 2 / 4) ≤ Traces.card * 4 ^ M_nl * 2 ^ (2 * n) :=
  unrestrictedWorkspace_shiftFree_trace_tradeoff hW (P₀.map Instr.toStd)
    (fun _ hmem => by
      rcases List.mem_map.mp hmem with ⟨ins, _, rfl⟩
      exact isShiftDivFree_toStd ins)
    Traces (fun A B hA hB => (hsol A B hA hB).toStd) hcover

/-- **Unrestricted-Workspace `2 n² - n` Dynamic Nonlinear Lower Bound Under Oblivious Control/Addressing**:
On completely unrestricted `Int → BitVec W` workspace (with arbitrary `Θ(n²)` scratch memory and
rewritable outputs) at **any** word length `W ≥ 1`, if a shift-and-division-free `P : List StdInstr`
solves `{0, 1}` `n × n` `IntMatMulProblem` in `t` steps along a single control/address trace `tr`
across `{0, 1}` inputs, then `2 * n ^ 2 - n ≤ traceNonlinearCount tr` and `2 * n ^ 2 - n + 1 ≤ t`. -/
theorem obliviousControl_shiftFree_nonlinear_ge_two_mul_sq_sub {n W t : ℕ} (hW : 1 ≤ W)
    (P : List StdInstr) (hfree : ∀ ins ∈ P, ins.isShiftDivFree = true)
    (tr : List TraceEvent)
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t ∧
        execControlTrace P t 0 (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) =
          some tr) :
    2 * n ^ 2 - n ≤ traceNonlinearCount tr ∧ 2 * n ^ 2 - n + 1 ≤ t := by
  let C := compileTraceCircuit n tr
  have hC : ∀ (X Y : Fin n × Fin n → ZMod 2) (ij : Fin n × Fin n),
      C.outVal (Sum.elim X Y) ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2) := by
    intro X Y ij
    let z : MatMulVar n n n → ZMod 2 := Sum.elim X Y
    rcases zmod2VarToIntMats_zero_or_one z with ⟨hA, hB⟩
    rcases hsol _ _ hA hB with ⟨hs, htr⟩
    have hout := compileTraceCircuit_outVal_of_solvedByStd hW P hfree z tr hs htr
    exact congrFun hout ij
  have hge := (sixVsSeven_fullCube_ge_two_mul_sq_sub C hC).1
  rw [size_compileTraceCircuit] at hge
  -- Obtain `tr.length + 1 ≤ t` from the all-zeros `{0, 1}` input.
  rcases hsol (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl) with
    ⟨⟨verdict, m_f, hex, _, _⟩, htr0⟩
  obtain ⟨tr', htr', hlen⟩ := execControlTrace_of_execStd P t 0 _ hex
  have heq : tr' = tr := Option.some.inj (htr'.symm.trans htr0)
  subst heq
  have hnl_le_len : traceNonlinearCount tr' ≤ tr'.length :=
    List.countP_le_length
  exact ⟨hge, by omega⟩

/-- **Upgraded `2 n² - n` Shift-Free 2-Adic Direct Word-RAM Lower Bound (Arbitrary `W ≥ 1`)**:
Improves Wave 3's `noShiftWordRAM_nonlinear_gates_lower` (`(51 / 40) n² - (17 / 5) n`, `> n²` at
`n ≥ 13`) to `2 * n ^ 2 - n ≤ B_prog.countP StdInstr.isNonlinearTwoAdic` (`> n²` for all `n ≥ 2`)
at every word length `W ≥ 1`. -/
theorem noShiftWordRAM_nonlinear_gates_ge_two_mul_sq_sub {n W t : ℕ} (hW : 1 ≤ W)
    (B_prog : List StdInstr) (hdir : ∀ ins ∈ B_prog, ins.isTwoAdicDirect = true)
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) (B_prog ++ [StdInstr.accept]) W t) :
    2 * n ^ 2 - n ≤ B_prog.countP StdInstr.isNonlinearTwoAdic ∧
      (2 ≤ n → n ^ 2 < B_prog.countP StdInstr.isNonlinearTwoAdic) := by
  let directEv : StdInstr → TraceEvent
    | .one i => .one i
    | .const i c => .constBit i (c.testBit 0)
    | .add i j k | .sub i j k | .bitXor i j k => .xorLike i j k
    | .mul i j k | .bitAnd i j k => .andLike i j k
    | .bitOr i j k => .orLike i j k
    | _ => .branch 0
  have hfree : ∀ ins ∈ B_prog ++ [StdInstr.accept], ins.isShiftDivFree = true := by
    intro ins hins
    rcases List.mem_append.mp hins with hB | hacc
    · have hd := hdir ins hB
      cases ins <;> simp [StdInstr.isTwoAdicDirect] at hd <;> rfl
    · simp only [List.mem_singleton] at hacc
      subst hacc; rfl
  have htrace_eq : ∀ (P₀ B : List StdInstr),
      (∀ ins ∈ B, ins.isTwoAdicDirect = true) →
      ∀ (s : ℕ) (m : Int → BitVec W) {v : Bool} {m_f : Int → BitVec W},
        execStd (P₀ ++ B ++ [StdInstr.accept]) s P₀.length m = some (v, m_f) →
        execControlTrace (P₀ ++ B ++ [StdInstr.accept]) s P₀.length m =
          some (B.map directEv) := by
    intro P₀ B
    induction B generalizing P₀ with
    | nil =>
      intro _ s m v m_f hex
      cases s with
      | zero => simp [execStd] at hex
      | succ s =>
        have hget : (P₀ ++ [] ++ [StdInstr.accept]).getD P₀.length .reject = .accept := by
          simp [List.getD_eq_getElem?_getD]
        rw [execControlTrace, hget]
        rfl
    | cons ins rest ih =>
      intro hB s m v m_f hex
      have hins : ins.isTwoAdicDirect = true := hB ins List.mem_cons_self
      have hrest : ∀ y ∈ rest, y.isTwoAdicDirect = true :=
        fun y hy => hB y (List.mem_cons_of_mem _ hy)
      cases s with
      | zero => simp [execStd] at hex
      | succ s =>
        have hget : (P₀ ++ (ins :: rest) ++ [StdInstr.accept]).getD P₀.length .reject = ins := by
          rw [List.append_assoc]
          simp [List.getD_eq_getElem?_getD]
        have hstep : ∀ m₁ : Int → BitVec W,
            execStd (P₀ ++ (ins :: rest) ++ [StdInstr.accept]) s (P₀.length + 1) m₁ =
              some (v, m_f) →
            execControlTrace (P₀ ++ (ins :: rest) ++ [StdInstr.accept]) s (P₀.length + 1) m₁ =
              some (rest.map directEv) := fun m₁ hex₁ => by
          have hex₁' :
              execStd ((P₀ ++ [ins]) ++ rest ++ [StdInstr.accept]) s (P₀ ++ [ins]).length m₁ =
                some (v, m_f) := by
            simpa [List.append_assoc] using hex₁
          simpa [List.append_assoc] using ih (P₀ ++ [ins]) hrest s m₁ hex₁'
        cases ins with
        | one i | const i _ | add i _ _ | sub i _ _ | mul i _ _
        | bitAnd i _ _ | bitOr i _ _ | bitXor i _ _ =>
          rw [execStd, hget] at hex
          rw [execControlTrace, hget]
          dsimp only [directEv]
          rw [hstep _ hex]
          rfl
        | udiv _ _ _ | shl _ _ _ | shr _ _ _ | load _ _ | store _ _
        | bltz _ _ | accept | reject =>
          cases hins
  have hcount_gen : ∀ L : List StdInstr,
      traceNonlinearCount (L.map directEv) = L.countP StdInstr.isNonlinearTwoAdic := by
    intro L
    unfold traceNonlinearCount
    induction L with
    | nil => rfl
    | cons ins rest ih =>
      rw [List.map_cons, List.countP_cons, List.countP_cons, ih]
      have hhead : (directEv ins).isNonlinear = ins.isNonlinearTwoAdic := by
        cases ins <;> rfl
      rw [hhead]
  have hcount := hcount_gen B_prog
  have hob := (obliviousControl_shiftFree_nonlinear_ge_two_mul_sq_sub hW
    (B_prog ++ [StdInstr.accept]) hfree (B_prog.map directEv)
    (fun A B hA hB => by
      have hs := hsol A B hA hB
      refine ⟨hs, ?_⟩
      rcases hs with ⟨v, m_f, hex, _, _⟩
      simpa using htrace_eq [] B_prog hdir t _ hex)).1
  rw [hcount] at hob
  refine ⟨hob, fun hn2 => ?_⟩
  have : n < n ^ 2 := by nlinarith
  omega

private def instrStaticDest? : Instr → Option Int
  | .one dst | .add dst _ _ | .sub dst _ _ | .mul dst _ _ | .load dst _ => some dst
  | .store _ _ | .bltz _ _ | .accept | .reject => none

private lemma execControlTrace_modified_mem_dest {W : ℕ} (P : List StdInstr) :
    ∀ (t pc : ℕ) (m m_f : Int → BitVec W) (verdict : Bool) (tr : List TraceEvent) (a : Int),
      execStd P t pc m = some (verdict, m_f) →
      execControlTrace P t pc m = some tr →
      m_f a ≠ m a →
      a ∈ tr.filterMap TraceEvent.dest?
  | 0, _, _, _, _, _, _, hex, _, _ => by simp [execStd] at hex
  | t + 1, pc, m, m_f, verdict, tr, a, hex, htr, hne => by
    simp only [execStd, execControlTrace] at hex htr
    have hstep_case : ∀ (ev : TraceEvent) (dst : Int) (v : BitVec W) (tr' : List TraceEvent),
        ev.dest? = some dst →
        execStd P t (pc + 1) (fun x => if x = dst then v else m x) = some (verdict, m_f) →
        execControlTrace P t (pc + 1) (fun x => if x = dst then v else m x) = some tr' →
        a ∈ (ev :: tr').filterMap TraceEvent.dest? := by
      intro ev dst v tr' hdest hex' htr'
      by_cases ha : a = dst
      · subst ha
        simp [List.filterMap, hdest]
      · have hm_eq : (fun x => if x = dst then v else m x) a = m a := by simp [ha]
        have hne' : m_f a ≠ (fun x => if x = dst then v else m x) a := by rwa [hm_eq]
        have hrec := execControlTrace_modified_mem_dest P t (pc + 1) _ m_f verdict tr' a
          hex' htr' hne'
        simp only [List.filterMap_cons, hdest]
        exact List.mem_cons_of_mem _ hrec
    cases hpc : P.getD pc .reject
    case accept =>
      rw [hpc] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨_, rfl⟩; exact (hne rfl).elim
    case reject =>
      rw [hpc] at hex; simp only [Option.some.injEq, Prod.mk.injEq] at hex
      rcases hex with ⟨_, rfl⟩; exact (hne rfl).elim
    case bltz i l =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      have hrec := execControlTrace_modified_mem_dest P t _ m m_f verdict tr' a hex htr' hne
      simpa [List.filterMap_cons, TraceEvent.dest?] using hrec
    all_goals
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      exact hstep_case _ _ _ tr' rfl hex htr'

private lemma map_toStd_nonlinear_dest_mem_static (P₀ : List Instr) {W : ℕ} :
    ∀ (t pc : ℕ) (m : Int → BitVec W) (tr : List TraceEvent),
      execControlTrace (P₀.map Instr.toStd) t pc m = some tr →
      ∀ ev ∈ tr, ev.isNonlinear = true →
        ∃ a ∈ P₀.filterMap instrStaticDest?, ev.dest? = some a
  | 0, _, _, _, htr => by simp [execControlTrace] at htr
  | t + 1, pc, m, tr, htr => by
    intro ev hev hnl
    have hget : (P₀.map Instr.toStd).getD pc .reject = (P₀.getD pc .reject).toStd := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
      cases P₀[pc]? <;> rfl
    simp only [execControlTrace, hget] at htr
    cases hpc : P₀.getD pc .reject
    case accept =>
      rw [hpc] at htr; simp [Instr.toStd] at htr; subst htr; simp at hev
    case reject =>
      rw [hpc] at htr; simp [Instr.toStd] at htr; subst htr; simp at hev
    case mul dst j k =>
      have hmem_P₀ : Instr.mul dst j k ∈ P₀ := by
        simp only [List.getD_eq_getElem?_getD] at hpc
        cases h : P₀[pc]? with
        | none => rw [h] at hpc; cases hpc
        | some ins => rw [h] at hpc; dsimp at hpc; subst hpc; exact List.mem_of_getElem? h
      rw [hpc] at htr; dsimp only [Instr.toStd] at htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      rcases List.mem_cons.mp hev with rfl | hrest
      · refine ⟨dst, List.mem_filterMap.mpr ⟨.mul dst j k, hmem_P₀, rfl⟩, rfl⟩
      · exact map_toStd_nonlinear_dest_mem_static P₀ t (pc + 1) _ tr' htr' ev hrest hnl
    case bltz i l =>
      rw [hpc] at htr; dsimp only [Instr.toStd] at htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      rcases List.mem_cons.mp hev with rfl | hrest
      · simp [TraceEvent.isNonlinear] at hnl
      · exact map_toStd_nonlinear_dest_mem_static P₀ t _ m tr' htr' ev hrest hnl
    all_goals
      rw [hpc] at htr; dsimp only [Instr.toStd] at htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      rcases List.mem_cons.mp hev with rfl | hrest
      · simp [TraceEvent.isNonlinear] at hnl
      · exact map_toStd_nonlinear_dest_mem_static P₀ t (pc + 1) _ tr' htr' ev hrest hnl

/-- **Unrestricted-Workspace `2 n² - n` Multiplication & `3 n² - n + 1 ≤ t + |P₀|` Step Lower Bound
for Control/Address-Oblivious Minimal Arithmetic Word-RAM Programs (`Instr`)**:
For every minimal arithmetic Word-RAM program `P₀ : List Instr` (`{1, +, -, *, load, store, bltz,
accept, reject}`) solving `{0, 1}` `n × n` `IntMatMulProblem` in `t` steps at word length `W ≥ 1`
along a single control/address trace `tr` on `{0, 1}` inputs (with **unrestricted** `Int → BitVec W`
workspace and rewritable outputs):
1. `2 * n ^ 2 - n ≤ traceNonlinearCount tr` (at least `2 n² - n` dynamic `.mul` executions), and
2. `3 * n ^ 2 - n + 1 ≤ t + P₀.length` (at least `3 n² - O(n)` steps for any fixed uniform `P₀`). -/
theorem obliviousControl_minimalInstr_mul_and_steps_lower {n W t : ℕ} (hW : 1 ≤ W)
    (P₀ : List Instr) (tr : List TraceEvent)
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedBy (n := n) (A, B) P₀ W t ∧
        execControlTrace (P₀.map Instr.toStd) t 0
          (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) = some tr) :
    2 * n ^ 2 - n ≤ traceNonlinearCount tr ∧
      3 * n ^ 2 - n + 1 ≤ t + P₀.length := by
  have hfree : ∀ ins ∈ P₀.map Instr.toStd, ins.isShiftDivFree = true := by
    intro _ hmem
    rcases List.mem_map.mp hmem with ⟨ins, _, rfl⟩
    exact isShiftDivFree_toStd ins
  have hnl := (obliviousControl_shiftFree_nonlinear_ge_two_mul_sq_sub hW
    (P₀.map Instr.toStd) hfree tr
    (fun A B hA hB => ⟨(hsol A B hA hB).1.toStd, (hsol A B hA hB).2⟩)).1
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨hnl, ?_⟩
    rcases hsol (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => Or.inl rfl) (fun _ _ => Or.inl rfl) with
      ⟨⟨_, _, hex, _, _⟩, _⟩
    rcases t with _ | t'
    · simp [exec] at hex
    · simp; omega
  · refine ⟨hnl, ?_⟩
    -- Test on `(I_n, J_n)`, whose product `I_n * J_n = J_n` equals `1` at all `n²` output cells!
    let A_id : Fin n → Fin n → Int := fun i k => if i = k then 1 else 0
    let B_ones : Fin n → Fin n → Int := fun _ _ => 1
    have hA01 : ∀ i k, A_id i k = 0 ∨ A_id i k = 1 := fun i k => by
      dsimp [A_id]; split_ifs <;> simp
    have hB01 : ∀ k j, B_ones k j = 0 ∨ B_ones k j = 1 := fun _ _ => Or.inr rfl
    rcases hsol A_id B_ones hA01 hB01 with ⟨hsol_id, htr_id⟩
    rcases hsol_id.toStd with ⟨verdict, m_f, hex_id, _, hout_id⟩
    obtain ⟨tr', htr', hlen_t⟩ := execControlTrace_of_execStd (P₀.map Instr.toStd) t 0 _ hex_id
    have htr_eq : tr' = tr := Option.some.inj (htr'.symm.trans htr_id)
    subst htr_eq
    let OutSet : Finset Int :=
      Finset.univ.image fun ij : Fin n × Fin n =>
        ((1 + 2 * n * n + (ij.1.1 * n + ij.2.1) : ℕ) : Int)
    have hOut_card : OutSet.card = n ^ 2 := by
      rw [Finset.card_image_of_injective]
      · rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, sq]
      · intro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
        have h0 : 1 + 2 * n * n + (i₁.1 * n + j₁.1) = 1 + 2 * n * n + (i₂.1 * n + j₂.1) :=
          Int.ofNat.inj h
        have hnat : i₁.1 * n + j₁.1 = i₂.1 * n + j₂.1 := Nat.add_left_cancel h0
        have hj : j₁.1 = j₂.1 := by
          have := congrArg (· % n) hnat
          simpa [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j₁.2,
            Nat.mod_eq_of_lt j₂.2] using this
        have hi : i₁.1 = i₂.1 := by nlinarith
        exact Prod.ext (Fin.ext hi) (Fin.ext hj)
    let StaticSet : Finset Int := (P₀.filterMap instrStaticDest?).toFinset
    have hStatic_card : StaticSet.card ≤ P₀.length :=
      (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
    let NonNlDests : Finset Int :=
      ((tr'.filter fun ev => !ev.isNonlinear).filterMap TraceEvent.dest?).toFinset
    have hsub : OutSet \ StaticSet ⊆ NonNlDests := by
      intro a ha
      rcases Finset.mem_sdiff.mp ha with ⟨haOut, haNotStat⟩
      rcases Finset.mem_image.mp haOut with ⟨⟨i, j⟩, _, rfl⟩
      let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A_id, B_ones))
      have hm₀_zero : m₀ ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int) = 0 := by
        unfold m₀ loadWords IntMatMulProblem
        have hnn : ¬ (((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int) < 0) := by omega
        simp only [hnn, ↓reduceIte, Int.toNat_natCast, List.getD_eq_getElem?_getD]
        have hlen : ((n : Int) :: (rowByRow A_id ++ rowByRow B_ones)).length = 1 + 2 * n * n := by
          simp [length_rowByRow_w5]; ring
        rw [List.getElem?_eq_none (by rw [hlen]; omega)]
        rfl
      have hm_f_one : (m_f ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)).toInt = 1 := by
        have hlen_in : (IntMatMulProblem.input (A_id, B_ones)).length = 2 * n * n := by
          dsimp [IntMatMulProblem]
          rw [List.length_append, length_rowByRow_w5, length_rowByRow_w5]; ring
        have hij := hout_id i j
        rw [hlen_in] at hij
        dsimp only at hij
        rw [hij, Finset.sum_eq_single i]
        · simp [A_id, B_ones]
        · intro k _ hk; simp [A_id, hk.symm]
        · intro habs; exact (habs (Finset.mem_univ i)).elim
      have hne_m : m_f ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int) ≠
          m₀ ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int) := by
        intro heq
        rw [heq, hm₀_zero] at hm_f_one
        have hz0 : (0 : BitVec W).toInt = 0 := BitVec.toInt_zero
        rw [hz0] at hm_f_one
        omega
      have hmem_dest := execControlTrace_modified_mem_dest (P₀.map Instr.toStd) t 0 m₀ m_f
        verdict tr' _ hex_id htr' hne_m
      rcases List.mem_filterMap.mp hmem_dest with ⟨ev, hev_tr, hev_dest⟩
      have hnot_nl : ev.isNonlinear = false := by
        by_contra hnl_true
        have htrue : ev.isNonlinear = true := by
          cases h : ev.isNonlinear <;> simp_all
        obtain ⟨a_s, ha_s, hdest_s⟩ :=
          map_toStd_nonlinear_dest_mem_static P₀ t 0 m₀ tr' htr' ev hev_tr htrue
        have heq_a : ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int) = a_s :=
          Option.some.inj (hev_dest.symm.trans hdest_s)
        exact haNotStat (List.mem_toFinset.mpr (heq_a ▸ ha_s))
      exact List.mem_toFinset.mpr (List.mem_filterMap.mpr
        ⟨ev, List.mem_filter.mpr ⟨hev_tr, by simp [hnot_nl]⟩, hev_dest⟩)
    have hnon_nl_ge :
        n ^ 2 - P₀.length ≤ (tr'.filter fun ev => !ev.isNonlinear).length := by
      have h1 : n ^ 2 - P₀.length ≤ (OutSet \ StaticSet).card := by
        have hsdiff := Finset.le_card_sdiff StaticSet OutSet
        rw [hOut_card] at hsdiff
        omega
      have h2 : (OutSet \ StaticSet).card ≤ NonNlDests.card := Finset.card_le_card hsub
      have h3 : NonNlDests.card ≤ (tr'.filter fun ev => !ev.isNonlinear).length :=
        (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)
      omega
    have hsplit_len :
        tr'.length = traceNonlinearCount tr' + (tr'.filter fun ev => !ev.isNonlinear).length := by
      unfold traceNonlinearCount
      rw [← List.countP_eq_length_filter]
      exact tr'.length_eq_countP_add_countP TraceEvent.isNonlinear
    omega

/-! ## Section 3B: Unrestricted-Workspace Full `udiv`-Free `StdInstr` Bit-Vector Compilation
(`shl`, `shr`, `mul`, Bitwise Ops, `load`, `store`, `bltz`) -/

/-- `udiv`-free subset of the standard transdichotomous `StdInstr` Word RAM (`{one, const, add, sub,
mul, bitAnd, bitOr, bitXor, shl, shr, load, store, bltz, accept, reject}`), permitting arbitrary
variable bit-shifts `shl`/`shr`, full `W`-bit multiplication `mul`, bitwise ops, indirect
`load`/`store`, conditional branching `bltz`, unrestricted `Int → BitVec W` workspace, and
rewritable outputs. -/
def _root_.TruthMines.Core.ComputationalModels.WordRAM.StdInstr.isUdivFree :
    StdInstr → Bool
  | .udiv _ _ _ => false
  | _ => true

/-- Dynamic execution-trace event for full `udiv`-free `StdInstr` programs, recording resolved
branch targets, resolved indirect `.load`/`.store` addresses, and resolved shift amounts `(m k).toNat`
for `.shl`/`.shr` while keeping all `W`-bit data words symbolic. -/
inductive FullStdTraceEvent : Type
  | one (dst : Int)
  | constVal (dst : Int) (c : ℕ)
  | add (dst j k : Int)
  | sub (dst j k : Int)
  | mul (dst j k : Int)
  | udiv (dst j k : Int)
  | bitAnd (dst j k : Int)
  | bitOr (dst j k : Int)
  | bitXor (dst j k : Int)
  | shlConst (dst j : Int) (s : ℕ)
  | shrConst (dst j : Int) (s : ℕ)
  | move (dst src : Int)
  | branch (nextPc : ℕ)
  deriving DecidableEq, Repr

/-- Whether a `FullStdTraceEvent` is an addition/subtraction/AND/OR operation (`≤ 2 W` AND gates;
note `one`, `constVal`, `bitXor`, `shlConst`, `shrConst`, `move`, and `branch` cost `0` AND gates). -/
def FullStdTraceEvent.isAddSubBit : FullStdTraceEvent → Bool
  | .add _ _ _ | .sub _ _ _ | .bitAnd _ _ _ | .bitOr _ _ _ => true
  | _ => false

/-- Whether a `FullStdTraceEvent` is a `W`-bit word multiplication `.mul` (`≤ 2 W²` AND gates). -/
def FullStdTraceEvent.isMul : FullStdTraceEvent → Bool
  | .mul _ _ _ => true
  | _ => false

/-- Whether a `FullStdTraceEvent` is any `𝔽₂`-nonlinear / carry-producing `W`-bit word operation
(`{add, sub, mul, udiv, bitAnd, bitOr}`; `{one, constVal, bitXor, shlConst, shrConst, move, branch}`
are `𝔽₂`-affine bit permutations/XORs with `isNonlinearWordOp = false`). -/
def FullStdTraceEvent.isNonlinearWordOp : FullStdTraceEvent → Bool
  | .add _ _ _ | .sub _ _ _ | .mul _ _ _ | .udiv _ _ _
  | .bitAnd _ _ _ | .bitOr _ _ _ => true
  | _ => false

/-- Exact AND-gate budget of a single `FullStdTraceEvent` at word length `W`. -/
def FullStdTraceEvent.gateCost (W : ℕ) : FullStdTraceEvent → ℕ
  | .add _ _ _ | .bitAnd _ _ _ | .bitOr _ _ _ => W
  | .sub _ _ _ => 2 * W
  | .mul _ _ _ => 2 * W ^ 2
  | _ => 0

/-- Total compiled AND-gate count along a `FullStdTraceEvent` trace at word length `W`. -/
def fullStdTraceGateCost (W : ℕ) (tr : List FullStdTraceEvent) : ℕ :=
  (tr.map (FullStdTraceEvent.gateCost W)).sum

lemma fullStdTraceGateCost_le (W : ℕ) (tr : List FullStdTraceEvent) :
    fullStdTraceGateCost W tr ≤
      2 * W * tr.countP FullStdTraceEvent.isAddSubBit +
        2 * W ^ 2 * tr.countP FullStdTraceEvent.isMul := by
  induction tr with
  | nil => simp [fullStdTraceGateCost]
  | cons ev rest ih =>
    simp only [fullStdTraceGateCost, List.map_cons, List.sum_cons, List.countP_cons] at ih ⊢
    cases ev <;> simp [FullStdTraceEvent.gateCost, FullStdTraceEvent.isAddSubBit,
      FullStdTraceEvent.isMul] <;> nlinarith

/-- Extract the dynamic control, memory-address, and shift-offset trace of `execStd P t pc m`. -/
def execFullStdTrace {W : ℕ} (P : List StdInstr) :
    (t pc : ℕ) → (m : Int → BitVec W) → Option (List FullStdTraceEvent)
  | 0, _, _ => none
  | t + 1, pc, m =>
    let step (ev : FullStdTraceEvent) (i : Int) (v : BitVec W) :=
      (execFullStdTrace P t (pc + 1) (fun x => if x = i then v else m x)).map (ev :: ·)
    match P.getD pc .reject with
    | .one i => step (.one i) i 1
    | .const i c => step (.constVal i c) i (BitVec.ofNat W c)
    | .add i j k => step (.add i j k) i (m j + m k)
    | .sub i j k => step (.sub i j k) i (m j - m k)
    | .mul i j k => step (.mul i j k) i (m j * m k)
    | .udiv i j k =>
        step (.udiv i j k) i (BitVec.ofNat W ((m j).toNat / (m k).toNat))
    | .bitAnd i j k => step (.bitAnd i j k) i (m j &&& m k)
    | .bitOr i j k => step (.bitOr i j k) i (m j ||| m k)
    | .bitXor i j k => step (.bitXor i j k) i (m j ^^^ m k)
    | .shl i j k => step (.shlConst i j (m k).toNat) i (m j <<< (m k).toNat)
    | .shr i j k => step (.shrConst i j (m k).toNat) i (m j >>> (m k).toNat)
    | .load i j => step (.move i (m j).toInt) i (m (m j).toInt)
    | .store i j => step (.move (m i).toInt j) (m i).toInt (m j)
    | .bltz i l =>
        let nextPc := if (m i).toInt < 0 then l else pc + 1
        (execFullStdTrace P t nextPc m).map (.branch nextPc :: ·)
    | .accept => some []
    | .reject => some []

theorem execFullStdTrace_of_execStd {W : ℕ} (P : List StdInstr) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) {verdict : Bool} {m_f : Int → BitVec W},
      execStd P t pc m = some (verdict, m_f) →
      ∃ tr : List FullStdTraceEvent,
        execFullStdTrace P t pc m = some tr ∧ tr.length + 1 ≤ t
  | 0, _, _, _, _, h => by simp [execStd] at h
  | t + 1, pc, m, verdict, m_f, h => by
    simp only [execStd, execFullStdTrace] at h ⊢
    cases hpc : P.getD pc .reject <;> simp only [hpc] at h ⊢
    case accept => exact ⟨[], rfl, by simp⟩
    case reject => exact ⟨[], rfl, by simp⟩
    all_goals
      rcases execFullStdTrace_of_execStd P t _ _ h with ⟨tr, htr, hlen⟩
      simp only [htr, Option.map_some]
      exact ⟨_, rfl, by simp; omega⟩

private def boolToZMod2 (b : Bool) : ZMod 2 := if b then 1 else 0

private lemma boolToZMod2_not (b : Bool) : boolToZMod2 (!b) = 1 + boolToZMod2 b := by
  cases b <;> decide

private lemma boolToZMod2_xor (a b : Bool) :
    boolToZMod2 (a ^^ b) = boolToZMod2 a + boolToZMod2 b := by
  cases a <;> cases b <;> decide

private lemma boolToZMod2_and (a b : Bool) :
    boolToZMod2 (a && b) = boolToZMod2 a * boolToZMod2 b := by
  cases a <;> cases b <;> decide

private lemma boolToZMod2_or (a b : Bool) :
    boolToZMod2 (a || b) = 1 + (1 + boolToZMod2 a) * (1 + boolToZMod2 b) := by
  cases a <;> cases b <;> decide

private lemma boolToZMod2_atLeastTwo (a b c : Bool) :
    boolToZMod2 (a.atLeastTwo b c) =
      boolToZMod2 c + (boolToZMod2 a + boolToZMod2 c) * (boolToZMod2 b + boolToZMod2 c) := by
  cases a <;> cases b <;> cases c <;> decide

private lemma bitvec_getLsbD_of_ge {W k : ℕ} (x : BitVec W) (hk : W ≤ k) :
    x.getLsbD k = false := by
  change x.toNat.testBit k = false
  exact Nat.testBit_eq_false_of_lt
    (lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by omega) hk))

private lemma boolToZMod2_getLsbD_zero {W : ℕ} (w : BitVec W) :
    boolToZMod2 (w.getLsbD 0) = lsbZMod2 w := by
  unfold boolToZMod2 lsbZMod2
  change (if w.toNat.testBit 0 then (1 : ZMod 2) else 0) = (w.toNat : ZMod 2)
  rw [Nat.testBit_zero, ← ZMod.natCast_mod w.toNat 2]
  rcases Nat.mod_two_eq_zero_or_one w.toNat with h0 | h1
  · simp [h0]
  · simp [h1]

private lemma nat_eq_sum_testBit_w5 (W m : ℕ) (hm : m < 2 ^ W) :
    m = ∑ r ∈ Finset.range W, (if m.testBit r then 2 ^ r else 0) := by
  induction W generalizing m with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hm
    subst hm; simp
  | succ W ih =>
    have hdiv : m / 2 < 2 ^ W := by rw [pow_succ] at hm; omega
    have h1 := ih (m / 2) hdiv
    rw [Finset.sum_range_succ']
    have h0 : (if m.testBit 0 then 2 ^ 0 else 0) = m % 2 := by
      rw [Nat.testBit_zero]
      rcases Nat.mod_two_eq_zero_or_one m with h | h <;> simp [h]
    have hrest :
        (∑ k ∈ Finset.range W, if m.testBit (k + 1) then 2 ^ (k + 1) else 0) =
          2 * ∑ k ∈ Finset.range W, if (m / 2).testBit k then 2 ^ k else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.testBit_succ]
      split_ifs
      · rw [pow_succ]; ring
      · simp
    rw [h0, hrest, ← h1]
    omega

private lemma bitvec_mul_eq_sum_range_shiftLeft {W : ℕ} (x y : BitVec W) :
    x * y = ∑ r ∈ Finset.range W, (if y.getLsbD r then x <<< r else 0) := by
  apply BitVec.eq_of_toNat_eq
  have hy : y.toNat = ∑ r ∈ Finset.range W, (if y.getLsbD r then 2 ^ r else 0) :=
    nat_eq_sum_testBit_w5 W y.toNat y.isLt
  have hcast : ∀ (s : Finset ℕ) (f : ℕ → BitVec W),
      (∑ r ∈ s, f r).toNat = (∑ r ∈ s, (f r).toNat) % 2 ^ W := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, BitVec.toNat_add, ih, Finset.sum_insert ha, Nat.add_mod_mod]
  rw [BitVec.toNat_mul, hy, Finset.mul_sum, hcast]
  have hrhs :
      (∑ r ∈ Finset.range W, (if y.getLsbD r then x <<< r else 0).toNat) =
        ∑ r ∈ Finset.range W, (x.toNat * if y.getLsbD r then 2 ^ r else 0) % 2 ^ W := by
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hb : y.getLsbD r
    · simp only [hb, ↓reduceIte, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    · simp [hb]
  rw [hrhs, Finset.sum_nat_mod]

private def sAffWeakenTo {I : Type} {g : ℕ} (g' : ℕ) (A : SixVsSeven.Affine I g) :
    SixVsSeven.Affine I g' where
  const := A.const
  lin := A.lin
  gat j := if hj : j.val < g then A.gat ⟨j.val, hj⟩ else 0

private structure SymWordCircuit (I : Type) where
  size : ℕ
  left : Fin size → SixVsSeven.Affine I size
  right : Fin size → SixVsSeven.Affine I size

private abbrev SymWordCircuit.toUnit {I : Type} (C : SymWordCircuit I) :
    SixVsSeven.Circuit I Unit where
  size := C.size
  left := C.left
  right := C.right
  out _ := sAffConst C.size 0

private def SymWordCircuit.eval {I : Type} [Fintype I] (C : SymWordCircuit I)
    (z : I → ZMod 2) (A : SixVsSeven.Affine I C.size) : ZMod 2 :=
  A.evalBelow z C.size (fun j _ => C.toUnit.gateVal z j)

private def SymWordCircuit.Extends {I : Type} [Fintype I]
    (C C' : SymWordCircuit I) : Prop :=
  C.size ≤ C'.size ∧
    ∀ (z : I → ZMod 2) (j : Fin C.size) (hj : j.val < C'.size),
      C'.toUnit.gateVal z ⟨j.val, hj⟩ = C.toUnit.gateVal z j

private lemma SymWordCircuit.extends_refl {I : Type} [Fintype I] (C : SymWordCircuit I) :
    C.Extends C :=
  ⟨le_rfl, fun _ _ _ => rfl⟩

private lemma SymWordCircuit.extends_trans {I : Type} [Fintype I]
    {C₁ C₂ C₃ : SymWordCircuit I} (h12 : C₁.Extends C₂) (h23 : C₂.Extends C₃) :
    C₁.Extends C₃ :=
  ⟨h12.1.trans h23.1, fun z j hj =>
    (h23.2 z ⟨j.val, lt_of_lt_of_le j.isLt h12.1⟩ hj).trans
      (h12.2 z j (lt_of_lt_of_le j.isLt h12.1))⟩

private lemma SymWordCircuit.eval_weakenTo_of_extends {I : Type} [Fintype I]
    {C C' : SymWordCircuit I} (hext : C.Extends C') (z : I → ZMod 2)
    (A : SixVsSeven.Affine I C.size) :
    C'.eval z (sAffWeakenTo C'.size A) = C.eval z A := by
  unfold SymWordCircuit.eval sAffWeakenTo SixVsSeven.Affine.evalBelow
  congr 1
  have hsub1 :
      (∑ j : Fin C'.size, if h : j.val < C'.size then
          (if hj : j.val < C.size then A.gat ⟨j.val, hj⟩ else 0) * C'.toUnit.gateVal z j
        else 0) =
      ∑ j ∈ (Finset.univ.filter (fun j : Fin C'.size => j.val < C.size)).attach,
        A.gat ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩ *
          C.toUnit.gateVal z ⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩ := by
    rw [← Finset.sum_attach Finset.univ]
    refine Finset.sum_bij_ne_zero
      (fun j _ hne => ⟨j.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        by_contra hnot; simp [j.1.isLt, hnot] at hne⟩⟩)
      (fun _ _ _ => Finset.mem_attach _ _)
      (fun j₁ _ _ j₂ _ _ h => Subtype.ext (congrArg (fun x => x.1) h))
      (fun j' _ hne => ⟨⟨j'.1, Finset.mem_univ _⟩, Finset.mem_attach _ _, ?_, Subtype.ext rfl⟩)
      (fun j _ hne => ?_)
    · have hjc : j'.1.val < C.size := (Finset.mem_filter.mp j'.2).2
      have heq_g := hext.2 z ⟨j'.1.val, hjc⟩ j'.1.isLt
      simpa [j'.1.isLt, hjc, heq_g] using hne
    · have hjc : j.1.val < C.size := by by_contra hnot; simp [j.1.isLt, hnot] at hne
      have heq_g := hext.2 z ⟨j.1.val, hjc⟩ j.1.isLt
      simp [j.1.isLt, hjc, heq_g]
  have hsub2 :
      (∑ j : Fin C.size, if h : j.val < C.size then A.gat j * C.toUnit.gateVal z j else 0) =
        ∑ j : Fin C.size, A.gat j * C.toUnit.gateVal z j :=
    Finset.sum_congr rfl fun j _ => by simp [j.isLt]
  rw [hsub1, hsub2]
  refine Finset.sum_bij
    (fun j _ => (⟨j.1.val, (Finset.mem_filter.mp j.2).2⟩ : Fin C.size))
    (fun _ _ => Finset.mem_univ _)
    (fun j₁ _ j₂ _ h => Subtype.ext (Fin.ext (congrArg (fun x => x.val) h)))
    (fun j' _ => ⟨⟨⟨j'.val, lt_of_lt_of_le j'.isLt hext.1⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j'.isLt⟩⟩,
      Finset.mem_attach _ _, Fin.ext rfl⟩)
    (fun _ _ => rfl)

private def SymWordCircuit.snoc {I : Type} (C : SymWordCircuit I)
    (L R : SixVsSeven.Affine I C.size) : SymWordCircuit I where
  size := C.size + 1
  left := Fin.lastCases (sAffWeaken L) (fun j => sAffWeaken (C.left j))
  right := Fin.lastCases (sAffWeaken R) (fun j => sAffWeaken (C.right j))

private lemma SymWordCircuit.snoc_props {I : Type} [Fintype I] (C : SymWordCircuit I)
    (L R : SixVsSeven.Affine I C.size) :
    (C.snoc L R).size = C.size + 1 ∧
    C.Extends (C.snoc L R) ∧
    ∀ z : I → ZMod 2,
      (C.snoc L R).eval z (sAffLastGate C.size) = C.eval z L * C.eval z R := by
  let S : SymTraceState I :=
    { size := C.size, left := C.left, right := C.right, cell := fun _ => sAffConst C.size 0 }
  have hunit_eq : ∀ z : I → ZMod 2, ∀ r : Fin (C.size + 1),
      (C.snoc L R).toUnit.gateVal z r = (S.snocGate L R 0 (sAffConst (C.size + 1) 0)).unitCircuit.gateVal z r :=
    fun _ _ => rfl
  refine ⟨rfl, ⟨Nat.le_succ C.size, fun z j _ => ?_⟩, fun z => ?_⟩
  · obtain ⟨hprev, _⟩ := symTraceState_snocGate_gateVal S L R 0 (sAffConst (C.size + 1) 0) z
    exact hprev j
  · obtain ⟨_, hlast⟩ := symTraceState_snocGate_gateVal S L R 0 (sAffConst (C.size + 1) 0) z
    unfold SymWordCircuit.eval sAffLastGate SixVsSeven.Affine.evalBelow
    dsimp only [SymWordCircuit.snoc]
    simp only [zero_add, zero_mul, Finset.sum_const_zero]
    rw [Finset.sum_eq_single (Fin.last C.size)]
    · have hlt : (Fin.last C.size).val < C.size + 1 := Nat.lt_succ_self _
      simp only [hlt, ↓reduceDIte, ↓reduceIte, one_mul]
      exact hlast
    · intro j _ hj
      by_cases hlt : j.val < C.size + 1 <;> simp [hlt, hj]
    · intro habs; exact (habs (Finset.mem_univ _)).elim

private lemma SymWordCircuit.eval_const {I : Type} [Fintype I] (C : SymWordCircuit I)
    (z : I → ZMod 2) (c : ZMod 2) :
    C.eval z (sAffConst C.size c) = c :=
  evalBelow_sAffConst c z C.size _

private lemma SymWordCircuit.eval_add {I : Type} [Fintype I] (C : SymWordCircuit I)
    (z : I → ZMod 2) (A B : SixVsSeven.Affine I C.size) :
    C.eval z (sAffAdd A B) = C.eval z A + C.eval z B :=
  evalBelow_sAffAdd A B z C.size _

private abbrev WordBundle (W : ℕ) (I : Type) :=
  Σ C : SymWordCircuit I, (Fin W → SixVsSeven.Affine I C.size)

private def SymWordCircuit.MatchesWord {W : ℕ} {I : Type} [Fintype I]
    (C : SymWordCircuit I) (z : I → ZMod 2)
    (X : Fin W → SixVsSeven.Affine I C.size) (bv : BitVec W) : Prop :=
  ∀ i : Fin W, C.eval z (X i) = boolToZMod2 (bv.getLsbD i.val)

private def constWord {W : ℕ} {I : Type} (g : ℕ) (bv : BitVec W) :
    Fin W → SixVsSeven.Affine I g :=
  fun i => sAffConst g (boolToZMod2 (bv.getLsbD i.val))

private lemma matchesWord_constWord {W : ℕ} {I : Type} [Fintype I]
    (C : SymWordCircuit I) (z : I → ZMod 2) (bv : BitVec W) :
    C.MatchesWord z (constWord C.size bv) bv :=
  fun _ => C.eval_const z _

private def notWord {W : ℕ} {I : Type} {g : ℕ}
    (X : Fin W → SixVsSeven.Affine I g) : Fin W → SixVsSeven.Affine I g :=
  fun i => sAffAdd (sAffConst g 1) (X i)

private lemma matchesWord_notWord {W : ℕ} {I : Type} [Fintype I]
    (C : SymWordCircuit I) (z : I → ZMod 2)
    (X : Fin W → SixVsSeven.Affine I C.size) (bv : BitVec W)
    (hX : C.MatchesWord z X bv) :
    C.MatchesWord z (notWord X) (~~~bv) := by
  intro i
  dsimp [notWord]
  rw [C.eval_add, C.eval_const, hX i, BitVec.getLsbD_not]
  simp [i.isLt, boolToZMod2_not]

private def xorWord {W : ℕ} {I : Type} {g : ℕ}
    (X Y : Fin W → SixVsSeven.Affine I g) : Fin W → SixVsSeven.Affine I g :=
  fun i => sAffAdd (X i) (Y i)

private lemma matchesWord_xorWord {W : ℕ} {I : Type} [Fintype I]
    (C : SymWordCircuit I) (z : I → ZMod 2)
    (X Y : Fin W → SixVsSeven.Affine I C.size) (bvX bvY : BitVec W)
    (hX : C.MatchesWord z X bvX) (hY : C.MatchesWord z Y bvY) :
    C.MatchesWord z (xorWord X Y) (bvX ^^^ bvY) := by
  intro i
  dsimp [xorWord]
  rw [C.eval_add, hX i, hY i, BitVec.getLsbD_xor, boolToZMod2_xor]

private def shlConstWord {W : ℕ} {I : Type} {g : ℕ}
    (X : Fin W → SixVsSeven.Affine I g) (s : ℕ) : Fin W → SixVsSeven.Affine I g :=
  fun i => if i.val < s then sAffConst g 0 else X ⟨i.val - s, by omega⟩

private lemma matchesWord_shlConstWord {W : ℕ} {I : Type} [Fintype I]
    (C : SymWordCircuit I) (z : I → ZMod 2)
    (X : Fin W → SixVsSeven.Affine I C.size) (bvX : BitVec W) (s : ℕ)
    (hX : C.MatchesWord z X bvX) :
    C.MatchesWord z (shlConstWord X s) (bvX <<< s) := by
  intro i
  dsimp [shlConstWord]
  rw [BitVec.getLsbD_shiftLeft]
  by_cases hlt : i.val < s
  · simp [i.isLt, hlt, C.eval_const, boolToZMod2]
  · simp [i.isLt, hlt, hX ⟨i.val - s, by omega⟩]

private def shrConstWord {W : ℕ} {I : Type} {g : ℕ}
    (X : Fin W → SixVsSeven.Affine I g) (s : ℕ) : Fin W → SixVsSeven.Affine I g :=
  fun i => if h : s + i.val < W then X ⟨s + i.val, h⟩ else sAffConst g 0

private lemma matchesWord_shrConstWord {W : ℕ} {I : Type} [Fintype I]
    (C : SymWordCircuit I) (z : I → ZMod 2)
    (X : Fin W → SixVsSeven.Affine I C.size) (bvX : BitVec W) (s : ℕ)
    (hX : C.MatchesWord z X bvX) :
    C.MatchesWord z (shrConstWord X s) (bvX >>> s) := by
  intro i
  dsimp [shrConstWord]
  rw [BitVec.getLsbD_ushiftRight]
  by_cases hlt : s + i.val < W
  · simp [hlt, hX ⟨s + i.val, hlt⟩]
  · simp only [hlt, ↓reduceDIte, C.eval_const]
    rw [bitvec_getLsbD_of_ge bvX (by omega)]
    rfl

private def andWordAux {W : ℕ} {I : Type} (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) :
    (k : ℕ) → k ≤ W → WordBundle W I
  | 0, _ => ⟨C, fun _ => sAffConst C.size 0⟩
  | k + 1, hk =>
    let prev := andWordAux C X Y k (Nat.le_of_succ_le hk)
    let C_k := prev.1
    let out_k := prev.2
    let xk := sAffWeakenTo C_k.size (X ⟨k, hk⟩)
    let yk := sAffWeakenTo C_k.size (Y ⟨k, hk⟩)
    let C' := C_k.snoc xk yk
    ⟨C', fun i => if i.val = k then sAffLastGate C_k.size else sAffWeakenTo C'.size (out_k i)⟩

private def andWord {W : ℕ} {I : Type} (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) : WordBundle W I :=
  andWordAux C X Y W le_rfl

private lemma andWord_props {W : ℕ} {I : Type} [Fintype I] (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) :
    (andWord C X Y).1.size = C.size + W ∧
    C.Extends (andWord C X Y).1 ∧
    ∀ (z : I → ZMod 2) (bvX bvY : BitVec W),
      C.MatchesWord z X bvX → C.MatchesWord z Y bvY →
      (andWord C X Y).1.MatchesWord z (andWord C X Y).2 (bvX &&& bvY) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ W),
      let res := andWordAux C X Y k hk
      res.1.size = C.size + k ∧
      C.Extends res.1 ∧
      ∀ (z : I → ZMod 2) (bvX bvY : BitVec W),
        C.MatchesWord z X bvX → C.MatchesWord z Y bvY →
        ∀ (i : Fin W), i.val < k →
          res.1.eval z (res.2 i) = boolToZMod2 ((bvX &&& bvY).getLsbD i.val) by
    rcases haux W le_rfl with ⟨hsz, hext, hbits⟩
    exact ⟨hsz, hext, fun z bvX bvY hX hY i => hbits z bvX bvY hX hY i i.isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨by simp [andWordAux], C.extends_refl, fun _ _ _ _ _ _ hi => (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨hsz_k, hext_k, hbits_k⟩
    set prev := andWordAux C X Y k (Nat.le_of_succ_le hk)
    let xk := sAffWeakenTo prev.1.size (X ⟨k, hk⟩)
    let yk := sAffWeakenTo prev.1.size (Y ⟨k, hk⟩)
    rcases prev.1.snoc_props xk yk with ⟨hsz_s, hext_s, hlast_s⟩
    refine ⟨by change (prev.1.snoc xk yk).size = _; omega,
      SymWordCircuit.extends_trans hext_k hext_s, fun z bvX bvY hX hY i hi => ?_⟩
    change (prev.1.snoc xk yk).eval z
      (if i.val = k then sAffLastGate prev.1.size else sAffWeakenTo _ (prev.2 i)) = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
    · have hne : i.val ≠ k := by omega
      simp only [hne, ↓reduceIte, SymWordCircuit.eval_weakenTo_of_extends hext_s]
      exact hbits_k z bvX bvY hX hY i hlt
    · simp only [heq, ↓reduceIte, hlast_s]
      dsimp [xk, yk]
      rw [SymWordCircuit.eval_weakenTo_of_extends hext_k,
        SymWordCircuit.eval_weakenTo_of_extends hext_k,
        hX ⟨k, hk⟩, hY ⟨k, hk⟩, BitVec.getLsbD_and]
      dsimp only
      rw [boolToZMod2_and]

private def orWord {W : ℕ} {I : Type} (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) : WordBundle W I :=
  let res := andWord C (notWord X) (notWord Y)
  ⟨res.1, notWord res.2⟩

private lemma orWord_props {W : ℕ} {I : Type} [Fintype I] (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) :
    (orWord C X Y).1.size = C.size + W ∧
    C.Extends (orWord C X Y).1 ∧
    ∀ (z : I → ZMod 2) (bvX bvY : BitVec W),
      C.MatchesWord z X bvX → C.MatchesWord z Y bvY →
      (orWord C X Y).1.MatchesWord z (orWord C X Y).2 (bvX ||| bvY) := by
  rcases andWord_props C (notWord X) (notWord Y) with ⟨hsz, hext, hand⟩
  refine ⟨hsz, hext, fun z bvX bvY hX hY i => ?_⟩
  have h1 := matchesWord_notWord (andWord C (notWord X) (notWord Y)).1 z
    (andWord C (notWord X) (notWord Y)).2 ((~~~bvX) &&& (~~~bvY))
    (hand z (~~~bvX) (~~~bvY)
      (matchesWord_notWord C z X bvX hX)
      (matchesWord_notWord C z Y bvY hY)) i
  change (andWord C (notWord X) (notWord Y)).1.eval z (notWord _ i) = _
  rw [h1, BitVec.getLsbD_not, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_not,
    BitVec.getLsbD_or]
  simp only [i.isLt, decide_true, Bool.true_and]
  cases bvX.getLsbD i.val <;> cases bvY.getLsbD i.val <;> rfl

private abbrev AddCarryBundle (W : ℕ) (I : Type) :=
  Σ C : SymWordCircuit I, (Fin W → SixVsSeven.Affine I C.size) × SixVsSeven.Affine I C.size

private def addWordAux {W : ℕ} {I : Type} (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) :
    (k : ℕ) → k ≤ W → AddCarryBundle W I
  | 0, _ => ⟨C, (fun _ => sAffConst C.size 0, sAffConst C.size 0)⟩
  | k + 1, hk =>
    let prev := addWordAux C X Y k (Nat.le_of_succ_le hk)
    let C_k := prev.1
    let sum_k := prev.2.1
    let carry_k := prev.2.2
    let xk := sAffWeakenTo C_k.size (X ⟨k, hk⟩)
    let yk := sAffWeakenTo C_k.size (Y ⟨k, hk⟩)
    let sk := sAffAdd xk (sAffAdd yk carry_k)
    let C' := C_k.snoc (sAffAdd xk carry_k) (sAffAdd yk carry_k)
    let carry' := sAffAdd (sAffWeakenTo C'.size carry_k) (sAffLastGate C_k.size)
    let sum' : Fin W → SixVsSeven.Affine I C'.size := fun i =>
      if i.val = k then sAffWeakenTo C'.size sk else sAffWeakenTo C'.size (sum_k i)
    ⟨C', (sum', carry')⟩

private def addWord {W : ℕ} {I : Type} (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) : WordBundle W I :=
  let res := addWordAux C X Y W le_rfl
  ⟨res.1, res.2.1⟩

private lemma addWord_props {W : ℕ} {I : Type} [Fintype I] (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) :
    (addWord C X Y).1.size = C.size + W ∧
    C.Extends (addWord C X Y).1 ∧
    ∀ (z : I → ZMod 2) (bvX bvY : BitVec W),
      C.MatchesWord z X bvX → C.MatchesWord z Y bvY →
      (addWord C X Y).1.MatchesWord z (addWord C X Y).2 (bvX + bvY) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ W),
      let res := addWordAux C X Y k hk
      res.1.size = C.size + k ∧
      C.Extends res.1 ∧
      ∀ (z : I → ZMod 2) (bvX bvY : BitVec W),
        C.MatchesWord z X bvX → C.MatchesWord z Y bvY →
        res.1.eval z res.2.2 = boolToZMod2 (BitVec.carry k bvX bvY false) ∧
        ∀ (i : Fin W), i.val < k →
          res.1.eval z (res.2.1 i) = boolToZMod2 ((bvX + bvY).getLsbD i.val) by
    rcases haux W le_rfl with ⟨hsz, hext, hrest⟩
    exact ⟨hsz, hext, fun z bvX bvY hX hY i => (hrest z bvX bvY hX hY).2 i i.isLt⟩
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [addWordAux], C.extends_refl, fun z bvX bvY _ _ => ?_⟩
    refine ⟨?_, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    change C.eval z (sAffConst C.size 0) = boolToZMod2 (BitVec.carry 0 bvX bvY false)
    rw [C.eval_const, BitVec.carry_zero]
    rfl
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨hsz_k, hext_k, hrest_k⟩
    set prev := addWordAux C X Y k (Nat.le_of_succ_le hk)
    let xk := sAffWeakenTo prev.1.size (X ⟨k, hk⟩)
    let yk := sAffWeakenTo prev.1.size (Y ⟨k, hk⟩)
    let sk := sAffAdd xk (sAffAdd yk prev.2.2)
    let L_c := sAffAdd xk prev.2.2
    let R_c := sAffAdd yk prev.2.2
    let C' := prev.1.snoc L_c R_c
    rcases prev.1.snoc_props L_c R_c with ⟨hsz_s, hext_s, hlast_s⟩
    refine ⟨by change (prev.1.snoc L_c R_c).size = C.size + (k + 1); rw [hsz_s, hsz_k]; omega,
      SymWordCircuit.extends_trans hext_k hext_s, fun z bvX bvY hX hY => ?_⟩
    rcases hrest_k z bvX bvY hX hY with ⟨hcarry_k, hsum_k⟩
    have hxk : prev.1.eval z xk = boolToZMod2 (bvX.getLsbD k) := by
      dsimp [xk]; rw [SymWordCircuit.eval_weakenTo_of_extends hext_k, hX ⟨k, hk⟩]
    have hyk : prev.1.eval z yk = boolToZMod2 (bvY.getLsbD k) := by
      dsimp [yk]; rw [SymWordCircuit.eval_weakenTo_of_extends hext_k, hY ⟨k, hk⟩]
    refine ⟨?_, fun i hi => ?_⟩
    · let lastG : SixVsSeven.Affine I C'.size := sAffLastGate prev.1.size
      change C'.eval z (sAffAdd (sAffWeakenTo C'.size prev.2.2) lastG) = _
      rw [C'.eval_add, SymWordCircuit.eval_weakenTo_of_extends hext_s]
      change prev.1.eval z prev.2.2 + C'.eval z (sAffLastGate prev.1.size) = _
      rw [hlast_s]
      dsimp only [L_c, R_c]
      rw [prev.1.eval_add, prev.1.eval_add, hxk, hyk, hcarry_k, BitVec.carry_succ,
        boolToZMod2_atLeastTwo]
    · change C'.eval z
        (if i.val = k then sAffWeakenTo C'.size sk else sAffWeakenTo C'.size (prev.2.1 i)) = _
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · have hne : i.val ≠ k := by omega
        simp only [hne, ↓reduceIte]
        rw [SymWordCircuit.eval_weakenTo_of_extends hext_s]
        exact hsum_k i hlt
      · simp only [heq, ↓reduceIte]
        rw [SymWordCircuit.eval_weakenTo_of_extends hext_s]
        dsimp only [sk]
        rw [prev.1.eval_add, prev.1.eval_add, hxk, hyk, hcarry_k,
          BitVec.getLsbD_add hk bvX bvY, boolToZMod2_xor, boolToZMod2_xor]

private def subWord {W : ℕ} {I : Type} (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) : WordBundle W I :=
  let negStep := addWord C (notWord Y) (constWord C.size (1 : BitVec W))
  addWord negStep.1 (fun i => sAffWeakenTo negStep.1.size (X i)) negStep.2

private lemma subWord_props {W : ℕ} {I : Type} [Fintype I] (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) :
    (subWord C X Y).1.size = C.size + 2 * W ∧
    C.Extends (subWord C X Y).1 ∧
    ∀ (z : I → ZMod 2) (bvX bvY : BitVec W),
      C.MatchesWord z X bvX → C.MatchesWord z Y bvY →
      (subWord C X Y).1.MatchesWord z (subWord C X Y).2 (bvX - bvY) := by
  let negStep := addWord C (notWord Y) (constWord C.size (1 : BitVec W))
  rcases addWord_props C (notWord Y) (constWord C.size (1 : BitVec W)) with
    ⟨hsz₁, hext₁, hadd₁⟩
  rcases addWord_props negStep.1 (fun i => sAffWeakenTo negStep.1.size (X i)) negStep.2 with
    ⟨hsz₂, hext₂, hadd₂⟩
  refine ⟨by dsimp [subWord, negStep] at *; omega,
    SymWordCircuit.extends_trans hext₁ hext₂, fun z bvX bvY hX hY => ?_⟩
  have hneg : negStep.1.MatchesWord z negStep.2 (~~~bvY + (1 : BitVec W)) :=
    hadd₁ z (~~~bvY) (1 : BitVec W)
      (matchesWord_notWord C z Y bvY hY)
      (matchesWord_constWord C z (1 : BitVec W))
  have hXw : negStep.1.MatchesWord z (fun i => sAffWeakenTo negStep.1.size (X i)) bvX :=
    fun i => (SymWordCircuit.eval_weakenTo_of_extends hext₁ z (X i)).trans (hX i)
  have hsum := hadd₂ z bvX (~~~bvY + (1 : BitVec W)) hXw hneg
  rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add]
  exact hsum

private def mulWordAux {W : ℕ} {I : Type} (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) :
    (k : ℕ) → k ≤ W → WordBundle W I
  | 0, _ => ⟨C, constWord C.size (0 : BitVec W)⟩
  | k + 1, hk =>
    let prev := mulWordAux C X Y k (Nat.le_of_succ_le hk)
    let C_k := prev.1
    let acc_k := prev.2
    let X_k : Fin W → SixVsSeven.Affine I C_k.size :=
      fun i => sAffWeakenTo C_k.size (X i)
    let yk : SixVsSeven.Affine I C_k.size := sAffWeakenTo C_k.size (Y ⟨k, hk⟩)
    let ppStep := andWord C_k (fun _ => yk) (shlConstWord X_k k)
    let C_p := ppStep.1
    let pp := ppStep.2
    addWord C_p (fun i => sAffWeakenTo C_p.size (acc_k i)) pp

private def mulWord {W : ℕ} {I : Type} (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) : WordBundle W I :=
  mulWordAux C X Y W le_rfl

private lemma mulWord_props {W : ℕ} {I : Type} [Fintype I] (C : SymWordCircuit I)
    (X Y : Fin W → SixVsSeven.Affine I C.size) :
    (mulWord C X Y).1.size = C.size + 2 * W ^ 2 ∧
    C.Extends (mulWord C X Y).1 ∧
    ∀ (z : I → ZMod 2) (bvX bvY : BitVec W),
      C.MatchesWord z X bvX → C.MatchesWord z Y bvY →
      (mulWord C X Y).1.MatchesWord z (mulWord C X Y).2 (bvX * bvY) := by
  suffices haux : ∀ (k : ℕ) (hk : k ≤ W),
      let res := mulWordAux C X Y k hk
      res.1.size = C.size + 2 * k * W ∧
      C.Extends res.1 ∧
      ∀ (z : I → ZMod 2) (bvX bvY : BitVec W),
        C.MatchesWord z X bvX → C.MatchesWord z Y bvY →
        res.1.MatchesWord z res.2
          (∑ r ∈ Finset.range k, (if bvY.getLsbD r then bvX <<< r else 0)) by
    rcases haux W le_rfl with ⟨hsz, hext, hacc⟩
    refine ⟨by dsimp only [mulWord]; rw [hsz]; ring, hext, fun z bvX bvY hX hY => ?_⟩
    rw [bitvec_mul_eq_sum_range_shiftLeft bvX bvY]
    exact hacc z bvX bvY hX hY
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨by simp [mulWordAux], C.extends_refl, fun z _ _ _ _ => ?_⟩
    simpa [mulWordAux] using matchesWord_constWord C z (0 : BitVec W)
  | succ k ih =>
    intro hk
    rcases ih (Nat.le_of_succ_le hk) with ⟨hsz_k, hext_k, hacc_k⟩
    set prev := mulWordAux C X Y k (Nat.le_of_succ_le hk)
    let C_k := prev.1
    let acc_k := prev.2
    let X_k : Fin W → SixVsSeven.Affine I C_k.size :=
      fun i => sAffWeakenTo C_k.size (X i)
    let yk : SixVsSeven.Affine I C_k.size := sAffWeakenTo C_k.size (Y ⟨k, hk⟩)
    let ppStep := andWord C_k (fun _ => yk) (shlConstWord X_k k)
    rcases andWord_props C_k (fun _ => yk) (shlConstWord X_k k) with
      ⟨hsz_p, hext_p, hand_p⟩
    rcases addWord_props ppStep.1 (fun i => sAffWeakenTo ppStep.1.size (acc_k i)) ppStep.2 with
      ⟨hsz_a, hext_a, hadd_a⟩
    refine ⟨by
        change (addWord ppStep.1 _ ppStep.2).1.size = _
        rw [hsz_a, hsz_p]; dsimp only [C_k]; rw [hsz_k]; ring,
      SymWordCircuit.extends_trans (SymWordCircuit.extends_trans hext_k hext_p) hext_a,
      fun z bvX bvY hX hY => ?_⟩
    have hX_k : C_k.MatchesWord z X_k bvX :=
      fun i => (SymWordCircuit.eval_weakenTo_of_extends hext_k z (X i)).trans (hX i)
    let maskBv : BitVec W := if bvY.getLsbD k then ~~~(0 : BitVec W) else 0
    have hmask : C_k.MatchesWord z (fun _ => yk) maskBv := by
      intro i
      dsimp [yk, maskBv]
      rw [SymWordCircuit.eval_weakenTo_of_extends hext_k, hY ⟨k, hk⟩]
      by_cases hb : bvY.getLsbD k
      · simp [hb, i.isLt, boolToZMod2]
      · simp [hb, boolToZMod2]
    have hpp_bv : maskBv &&& (bvX <<< k) = (if bvY.getLsbD k then bvX <<< k else 0) := by
      apply BitVec.eq_of_getLsbD_eq
      intro i hi
      dsimp [maskBv]
      by_cases hb : bvY.getLsbD k
      · simp [hb, hi]
      · simp [hb]
    have hpp_match : ppStep.1.MatchesWord z ppStep.2
        (if bvY.getLsbD k then bvX <<< k else 0) := by
      rw [← hpp_bv]
      exact hand_p z maskBv (bvX <<< k) hmask
        (matchesWord_shlConstWord C_k z X_k bvX k hX_k)
    have hacc_w : ppStep.1.MatchesWord z (fun i => sAffWeakenTo ppStep.1.size (acc_k i))
        (∑ r ∈ Finset.range k, (if bvY.getLsbD r then bvX <<< r else 0)) :=
      fun i => (SymWordCircuit.eval_weakenTo_of_extends hext_p z (acc_k i)).trans
        (hacc_k z bvX bvY hX hY i)
    rw [Finset.sum_range_succ]
    exact hadd_a z _ _ hacc_w hpp_match
private structure SymBitVecMemState (W : ℕ) (I : Type) where
  circ : SymWordCircuit I
  cell : Int → Fin W → SixVsSeven.Affine I circ.size

private def SymBitVecMemState.updateWithBundle {W : ℕ} {I : Type}
    (S : SymBitVecMemState W I) (dst : Int) (B : WordBundle W I) :
    SymBitVecMemState W I where
  circ := B.1
  cell a := if a = dst then B.2 else fun i => sAffWeakenTo B.1.size (S.cell a i)

private def SymBitVecMemState.stepFullEvent {W : ℕ} {I : Type}
    (S : SymBitVecMemState W I) : FullStdTraceEvent → SymBitVecMemState W I
  | .one dst =>
    { circ := S.circ
      cell := fun a => if a = dst then constWord S.circ.size (1 : BitVec W) else S.cell a }
  | .constVal dst c =>
    { circ := S.circ
      cell := fun a => if a = dst then constWord S.circ.size (BitVec.ofNat W c) else S.cell a }
  | .add dst j k => S.updateWithBundle dst (addWord S.circ (S.cell j) (S.cell k))
  | .sub dst j k => S.updateWithBundle dst (subWord S.circ (S.cell j) (S.cell k))
  | .mul dst j k => S.updateWithBundle dst (mulWord S.circ (S.cell j) (S.cell k))
  | .bitAnd dst j k => S.updateWithBundle dst (andWord S.circ (S.cell j) (S.cell k))
  | .bitOr dst j k => S.updateWithBundle dst (orWord S.circ (S.cell j) (S.cell k))
  | .bitXor dst j k =>
    { circ := S.circ
      cell := fun a => if a = dst then xorWord (S.cell j) (S.cell k) else S.cell a }
  | .shlConst dst j s =>
    { circ := S.circ
      cell := fun a => if a = dst then shlConstWord (S.cell j) s else S.cell a }
  | .shrConst dst j s =>
    { circ := S.circ
      cell := fun a => if a = dst then shrConstWord (S.cell j) s else S.cell a }
  | .move dst src =>
    { circ := S.circ
      cell := fun a => if a = dst then S.cell src else S.cell a }
  | .udiv _ _ _ => S
  | .branch _ => S

private def SymBitVecMemState.foldFullTrace {W : ℕ} {I : Type} :
    List FullStdTraceEvent → SymBitVecMemState W I → SymBitVecMemState W I
  | [], S => S
  | ev :: rest, S => SymBitVecMemState.foldFullTrace rest (S.stepFullEvent ev)

private lemma stepFullEvent_size {W : ℕ} {I : Type} [Fintype I]
    (S : SymBitVecMemState W I) (ev : FullStdTraceEvent) :
    (S.stepFullEvent ev).circ.size = S.circ.size + ev.gateCost W := by
  cases ev with
  | add _ j k =>
    exact (addWord_props S.circ (S.cell j) (S.cell k)).1
  | sub _ j k =>
    exact (subWord_props S.circ (S.cell j) (S.cell k)).1
  | mul _ j k =>
    exact (mulWord_props S.circ (S.cell j) (S.cell k)).1
  | bitAnd _ j k =>
    exact (andWord_props S.circ (S.cell j) (S.cell k)).1
  | bitOr _ j k =>
    exact (orWord_props S.circ (S.cell j) (S.cell k)).1
  | _ => simp [SymBitVecMemState.stepFullEvent, FullStdTraceEvent.gateCost]

private lemma foldFullTrace_size {W : ℕ} {I : Type} [Fintype I]
    (tr : List FullStdTraceEvent) (S : SymBitVecMemState W I) :
    (SymBitVecMemState.foldFullTrace tr S).circ.size =
      S.circ.size + fullStdTraceGateCost W tr := by
  induction tr generalizing S with
  | nil => simp [SymBitVecMemState.foldFullTrace, fullStdTraceGateCost]
  | cons ev rest ih =>
    simp only [SymBitVecMemState.foldFullTrace]
    rw [ih, stepFullEvent_size]
    simp only [fullStdTraceGateCost, List.map_cons, List.sum_cons]
    omega

private lemma foldFullTrace_sound {W : ℕ} {I : Type} [Fintype I]
    (P : List StdInstr) (hfree : ∀ ins ∈ P, ins.isUdivFree = true) :
    ∀ (t pc : ℕ) (m m_f : Int → BitVec W) (verdict : Bool) (tr : List FullStdTraceEvent)
      (S : SymBitVecMemState W I) (z : I → ZMod 2),
      execStd P t pc m = some (verdict, m_f) →
      execFullStdTrace P t pc m = some tr →
      (∀ a : Int, S.circ.MatchesWord z (S.cell a) (m a)) →
      ∀ a : Int,
        (SymBitVecMemState.foldFullTrace tr S).circ.MatchesWord z
          ((SymBitVecMemState.foldFullTrace tr S).cell a) (m_f a) := by
  have hupd_bundle : ∀ (S : SymBitVecMemState W I) (z : I → ZMod 2)
      (m : Int → BitVec W) (dst : Int) (B : WordBundle W I) (bv : BitVec W),
      S.circ.Extends B.1 →
      B.1.MatchesWord z B.2 bv →
      (∀ a : Int, S.circ.MatchesWord z (S.cell a) (m a)) →
      ∀ a : Int,
        (S.updateWithBundle dst B).circ.MatchesWord z
          ((S.updateWithBundle dst B).cell a) (if a = dst then bv else m a) := by
    intro S z m dst B bv hext hB hmatch a
    dsimp [SymBitVecMemState.updateWithBundle]
    by_cases ha : a = dst
    · simp only [ha, ↓reduceIte]; exact hB
    · simp only [ha, ↓reduceIte]
      intro i
      exact (SymWordCircuit.eval_weakenTo_of_extends hext z (S.cell a i)).trans (hmatch a i)
  have hget_free : ∀ pc : ℕ, (P.getD pc .reject).isUdivFree = true := fun pc => by
    simp only [List.getD_eq_getElem?_getD]
    cases h : P[pc]? with
    | none => rfl
    | some ins => exact hfree ins (List.mem_of_getElem? h)
  intro t
  induction t with
  | zero => intro _ _ _ _ _ _ _ hex; simp [execStd] at hex
  | succ t ih =>
    intro pc m m_f verdict tr S z hex htr hmatch
    have hpc_free := hget_free pc
    simp only [execStd, execFullStdTrace] at hex htr
    cases hpc : P.getD pc .reject
    case udiv => rw [hpc] at hpc_free; cases hpc_free
    case accept =>
      rw [hpc] at hex htr; simp only [Option.some.injEq, Prod.mk.injEq] at hex htr
      rcases hex with ⟨_, rfl⟩; subst htr; exact hmatch
    case reject =>
      rw [hpc] at hex htr; simp only [Option.some.injEq, Prod.mk.injEq] at hex htr
      rcases hex with ⟨_, rfl⟩; subst htr; exact hmatch
    case bltz i l =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      exact ih _ m m_f verdict tr' S z hex htr' hmatch
    case one dst =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.one dst)) z hex htr' (fun a => ?_)
      dsimp [SymBitVecMemState.stepFullEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte]; exact matchesWord_constWord S.circ z (1 : BitVec W)
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case const dst c =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.constVal dst c)) z hex htr' (fun a => ?_)
      dsimp [SymBitVecMemState.stepFullEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte]; exact matchesWord_constWord S.circ z (BitVec.ofNat W c)
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case add dst j k =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      rcases addWord_props S.circ (S.cell j) (S.cell k) with ⟨_, hext, hsound⟩
      exact ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.add dst j k)) z hex htr'
        (hupd_bundle S z m dst _ (m j + m k) hext (hsound z (m j) (m k) (hmatch j) (hmatch k)) hmatch)
    case sub dst j k =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      rcases subWord_props S.circ (S.cell j) (S.cell k) with ⟨_, hext, hsound⟩
      exact ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.sub dst j k)) z hex htr'
        (hupd_bundle S z m dst _ (m j - m k) hext (hsound z (m j) (m k) (hmatch j) (hmatch k)) hmatch)
    case mul dst j k =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      rcases mulWord_props S.circ (S.cell j) (S.cell k) with ⟨_, hext, hsound⟩
      exact ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.mul dst j k)) z hex htr'
        (hupd_bundle S z m dst _ (m j * m k) hext (hsound z (m j) (m k) (hmatch j) (hmatch k)) hmatch)
    case bitAnd dst j k =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      rcases andWord_props S.circ (S.cell j) (S.cell k) with ⟨_, hext, hsound⟩
      exact ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.bitAnd dst j k)) z hex htr'
        (hupd_bundle S z m dst _ (m j &&& m k) hext (hsound z (m j) (m k) (hmatch j) (hmatch k)) hmatch)
    case bitOr dst j k =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      rcases orWord_props S.circ (S.cell j) (S.cell k) with ⟨_, hext, hsound⟩
      exact ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.bitOr dst j k)) z hex htr'
        (hupd_bundle S z m dst _ (m j ||| m k) hext (hsound z (m j) (m k) (hmatch j) (hmatch k)) hmatch)
    case bitXor dst j k =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.bitXor dst j k)) z hex htr' (fun a => ?_)
      dsimp [SymBitVecMemState.stepFullEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte]
        exact matchesWord_xorWord S.circ z (S.cell j) (S.cell k) (m j) (m k) (hmatch j) (hmatch k)
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case shl dst j k =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.shlConst dst j (m k).toNat)) z
        hex htr' (fun a => ?_)
      dsimp [SymBitVecMemState.stepFullEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte]
        exact matchesWord_shlConstWord S.circ z (S.cell j) (m j) (m k).toNat (hmatch j)
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case shr dst j k =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.shrConst dst j (m k).toNat)) z
        hex htr' (fun a => ?_)
      dsimp [SymBitVecMemState.stepFullEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte]
        exact matchesWord_shrConstWord S.circ z (S.cell j) (m j) (m k).toNat (hmatch j)
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case load dst j =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.move dst (m j).toInt)) z
        hex htr' (fun a => ?_)
      dsimp [SymBitVecMemState.stepFullEvent]
      by_cases ha : a = dst
      · simp only [ha, ↓reduceIte]; exact hmatch (m j).toInt
      · simp only [ha, ↓reduceIte]; exact hmatch a
    case store i j =>
      rw [hpc] at hex htr; dsimp only at hex htr
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      refine ih (pc + 1) _ m_f verdict tr' (S.stepFullEvent (.move (m i).toInt j)) z
        hex htr' (fun a => ?_)
      dsimp [SymBitVecMemState.stepFullEvent]
      by_cases ha : a = (m i).toInt
      · simp only [ha, ↓reduceIte]; exact hmatch j
      · simp only [ha, ↓reduceIte]; exact hmatch a

private def initSymBitVecMemState (W n : ℕ) : SymBitVecMemState W (MatMulVar n n n) where
  circ := { size := 0, left := fun r => r.elim0, right := fun r => r.elim0 }
  cell a :=
    if a < 0 then constWord 0 (0 : BitVec W)
    else if a = 0 then constWord 0 (BitVec.ofInt W (n : Int))
    else if hA : a.toNat - 1 < n * n then
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hp
        · simp at hA
        · exact hp
      let u := a.toNat - 1
      let ik : Fin n × Fin n := (⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hA⟩,
        ⟨u % n, Nat.mod_lt u hn⟩)
      fun b =>
        if b.val = 0 then
          { const := 0, lin := fun v => if v = .inl ik then 1 else 0, gat := fun r => r.elim0 }
        else sAffConst 0 0
    else if hB : a.toNat - (1 + n * n) < n * n ∧ 1 + n * n ≤ a.toNat then
      have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hp
        · simp at hB
        · exact hp
      let u := a.toNat - (1 + n * n)
      let kj : Fin n × Fin n := (⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hB.1⟩,
        ⟨u % n, Nat.mod_lt u hn⟩)
      fun b =>
        if b.val = 0 then
          { const := 0, lin := fun v => if v = .inr kj then 1 else 0, gat := fun r => r.elim0 }
        else sAffConst 0 0
    else constWord 0 (0 : BitVec W)

private lemma ofInt_bit_getLsbD {W : ℕ} (hW : 1 ≤ W) (v : ZMod 2) (b : Fin W) :
    boolToZMod2 ((BitVec.ofInt W (if v = 0 then 0 else 1)).getLsbD b.val) =
      if b.val = 0 then v else 0 := by
  by_cases hb0 : b.val = 0
  · rw [hb0, boolToZMod2_getLsbD_zero, lsbZMod2_ofInt_bit hW]
    simp
  · simp only [hb0, ↓reduceIte]
    rcases Nat.exists_eq_succ_of_ne_zero hb0 with ⟨k, hk⟩
    fin_cases v
    · change boolToZMod2 ((BitVec.ofNat W 0).toNat.testBit b.val) = 0
      simp [boolToZMod2]
    · change boolToZMod2 ((1 % 2 ^ W).testBit b.val) = 0
      have h1lt : 1 < 2 ^ W := by
        calc 1 < 2 ^ 1 := by decide
          _ ≤ 2 ^ W := Nat.pow_le_pow_right (by omega) hW
      rw [Nat.mod_eq_of_lt h1lt, hk, Nat.testBit_succ]
      simp [boolToZMod2]

private lemma initSymBitVecMemState_matches {W n : ℕ} (hW : 1 ≤ W)
    (z : MatMulVar n n n → ZMod 2) (a : Int) :
    let S₀ := initSymBitVecMemState W n
    let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))
    S₀.circ.MatchesWord z (S₀.cell a) (m₀ a) := by
  intro S₀ m₀
  let A_int := (zmod2VarToIntMats z).1
  let B_int := (zmod2VarToIntMats z).2
  by_cases ha_neg : a < 0
  · dsimp only [S₀, initSymBitVecMemState, m₀, loadWords]
    simp only [ha_neg, ↓reduceIte]
    exact matchesWord_constWord S₀.circ z (0 : BitVec W)
  · by_cases ha0 : a = 0
    · subst ha0
      have hm0 : m₀ 0 = BitVec.ofInt W (n : Int) := by
        simp [m₀, loadWords, List.getD_eq_getElem?_getD]
      rw [hm0]
      dsimp only [S₀, initSymBitVecMemState]
      simp only [show ¬ ((0 : Int) < 0) by omega, ↓reduceIte]
      exact matchesWord_constWord S₀.circ z (BitVec.ofInt W (n : Int))
    · have ha_pos : 1 ≤ a.toNat := by omega
      by_cases hA_rng : a.toNat - 1 < n * n
      · have hn : 0 < n := by
          rcases Nat.eq_zero_or_pos n with rfl | hp
          · simp at hA_rng
          · exact hp
        let u := a.toNat - 1
        let p : Fin n := ⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hA_rng⟩
        let q : Fin n := ⟨u % n, Nat.mod_lt u hn⟩
        have hu_eq : p.1 * n + q.1 = u := by
          have := Nat.div_add_mod u n
          dsimp [p, q]; nlinarith
        have hma : m₀ a = BitVec.ofInt W (if z (.inl (p, q)) = 0 then 0 else 1) := by
          dsimp [m₀, loadWords, IntMatMulProblem]
          simp only [ha_neg, ↓reduceIte, List.getD_eq_getElem?_getD]
          have ha_idx : a.toNat = u + 1 := by omega
          rw [ha_idx, List.getElem?_cons_succ,
            List.getElem?_append_left (by rw [length_rowByRow_w5]; exact hA_rng),
            ← hu_eq, getElem?_rowByRow_w5 A_int p q]
          rfl
        rw [hma]
        intro b
        dsimp only [S₀, initSymBitVecMemState]
        simp only [eq_false ha_neg, eq_false ha0, eq_true hA_rng, ↓reduceIte, ↓reduceDIte]
        rw [ofInt_bit_getLsbD hW (z (.inl (p, q))) b]
        by_cases hb0 : b.val = 0
        · simp only [hb0, ↓reduceIte]
          unfold SymWordCircuit.eval SixVsSeven.Affine.evalBelow
          dsimp only [S₀, initSymBitVecMemState]
          simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
          rw [Finset.sum_eq_single (.inl (p, q))]
          · have hpq : (p, q) = (⟨(a.toNat - 1) / n, (Nat.div_lt_iff_lt_mul hn).mpr hA_rng⟩,
                ⟨(a.toNat - 1) % n, Nat.mod_lt (a.toNat - 1) hn⟩) := rfl
            simp [← hpq]
          · intro v _ hv
            have hpq : (p, q) = (⟨(a.toNat - 1) / n, (Nat.div_lt_iff_lt_mul hn).mpr hA_rng⟩,
                ⟨(a.toNat - 1) % n, Nat.mod_lt (a.toNat - 1) hn⟩) := rfl
            simp [← hpq, hv]
          · intro habs; exact (habs (Finset.mem_univ _)).elim
        · simp only [hb0, ↓reduceIte]
          exact S₀.circ.eval_const z 0
      · by_cases hB_rng : a.toNat - (1 + n * n) < n * n ∧ 1 + n * n ≤ a.toNat
        · have hn : 0 < n := by
            rcases Nat.eq_zero_or_pos n with rfl | hp
            · simp at hB_rng
            · exact hp
          let u := a.toNat - (1 + n * n)
          let p : Fin n := ⟨u / n, (Nat.div_lt_iff_lt_mul hn).mpr hB_rng.1⟩
          let q : Fin n := ⟨u % n, Nat.mod_lt u hn⟩
          have hu_eq : p.1 * n + q.1 = u := by
            have := Nat.div_add_mod u n
            dsimp [p, q]; nlinarith
          have hma : m₀ a = BitVec.ofInt W (if z (.inr (p, q)) = 0 then 0 else 1) := by
            dsimp [m₀, loadWords, IntMatMulProblem]
            simp only [ha_neg, ↓reduceIte, List.getD_eq_getElem?_getD]
            have ha_idx : a.toNat = (n * n + u) + 1 := by omega
            rw [ha_idx, List.getElem?_cons_succ]
            have hge : (rowByRow A_int).length ≤ n * n + u := by
              rw [length_rowByRow_w5]; omega
            rw [List.getElem?_append_right hge]
            have hsub : n * n + u - (rowByRow A_int).length = p.1 * n + q.1 := by
              rw [length_rowByRow_w5, hu_eq]; omega
            rw [hsub, getElem?_rowByRow_w5 B_int p q]
            rfl
          rw [hma]
          intro b
          dsimp only [S₀, initSymBitVecMemState]
          simp only [eq_false ha_neg, eq_false ha0, eq_false hA_rng, eq_true hB_rng,
            ↓reduceIte, ↓reduceDIte]
          rw [ofInt_bit_getLsbD hW (z (.inr (p, q))) b]
          by_cases hb0 : b.val = 0
          · simp only [hb0, ↓reduceIte]
            unfold SymWordCircuit.eval SixVsSeven.Affine.evalBelow
            dsimp only [S₀, initSymBitVecMemState]
            simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, zero_add]
            rw [Finset.sum_eq_single (.inr (p, q))]
            · have hpq : (p, q) =
                  (⟨(a.toNat - (1 + n * n)) / n, (Nat.div_lt_iff_lt_mul hn).mpr hB_rng.1⟩,
                   ⟨(a.toNat - (1 + n * n)) % n, Nat.mod_lt (a.toNat - (1 + n * n)) hn⟩) := rfl
              simp [← hpq]
            · intro v _ hv
              have hpq : (p, q) =
                  (⟨(a.toNat - (1 + n * n)) / n, (Nat.div_lt_iff_lt_mul hn).mpr hB_rng.1⟩,
                   ⟨(a.toNat - (1 + n * n)) % n, Nat.mod_lt (a.toNat - (1 + n * n)) hn⟩) := rfl
              simp [← hpq, hv]
            · intro habs; exact (habs (Finset.mem_univ _)).elim
          · simp only [hb0, ↓reduceIte]
            exact S₀.circ.eval_const z 0
        · have h2nn : 2 * n * n = n * n + n * n := by ring
          have ha_out : 1 + 2 * n * n ≤ a.toNat := by omega
          have hma0 : m₀ a = 0 := by
            dsimp [m₀, loadWords, IntMatMulProblem]
            simp only [ha_neg, ↓reduceIte, List.getD_eq_getElem?_getD]
            have hlen_tot :
                ((n : Int) :: (rowByRow A_int ++ rowByRow B_int)).length = 1 + 2 * n * n := by
              simp [length_rowByRow_w5]; ring
            rw [List.getElem?_eq_none (by rw [hlen_tot]; exact ha_out)]
            rfl
          rw [hma0]
          dsimp only [S₀, initSymBitVecMemState]
          simp only [eq_false ha_neg, eq_false ha0, eq_false hA_rng, eq_false hB_rng,
            ↓reduceIte, ↓reduceDIte]
          exact matchesWord_constWord S₀.circ z (0 : BitVec W)

/-- Compile any `FullStdTraceEvent` trace (`W ≥ 1`) into a fan-in-2 XOR–AND `SixVsSeven.Circuit`
of size `fullStdTraceGateCost W tr`. -/
def compileFullStdTraceCircuit (W : ℕ) (hW : 1 ≤ W) (n : ℕ)
    (tr : List FullStdTraceEvent) :
    SixVsSeven.Circuit (MatMulVar n n n) (Fin n × Fin n) :=
  let S_f := SymBitVecMemState.foldFullTrace tr (initSymBitVecMemState W n)
  { size := S_f.circ.size
    left := S_f.circ.left
    right := S_f.circ.right
    out := fun ij => S_f.cell ((1 + 2 * n * n + (ij.1.1 * n + ij.2.1) : ℕ) : Int) ⟨0, hW⟩ }

@[simp]
lemma size_compileFullStdTraceCircuit (W : ℕ) (hW : 1 ≤ W) (n : ℕ)
    (tr : List FullStdTraceEvent) :
    (compileFullStdTraceCircuit W hW n tr).size = fullStdTraceGateCost W tr := by
  dsimp [compileFullStdTraceCircuit]
  rw [foldFullTrace_size]
  simp [initSymBitVecMemState]

/-- **Unrestricted-`Θ(n²)`-Workspace Operation-Weighted Bit-Gate Lower Bound for `udiv`-Free
`StdInstr` (`shl`, `shr`, `mul`, Bitwise Ops, `load`, `store`, `bltz`)**:
On completely unrestricted `Int → BitVec W` memory (allowing arbitrary `Θ(n²)` workspace and
rewritable outputs) at **every** word length `W ≥ 1`, if a `udiv`-free `P : List StdInstr` solves
`{0, 1}` `n × n` `IntMatMulProblem` in `t` steps along an input-independent control, memory-address,
and shift-offset trace `tr : List FullStdTraceEvent`, then alongside the universal output-writing
step lower bound `n ^ 2 + 1 ≤ t`:
1. `2 * n ^ 2 - n ≤ fullStdTraceGateCost W tr`, and
2. `2 * n ^ 2 - n ≤ 2 * W * tr.countP FullStdTraceEvent.isAddSubBit + 2 * W ^ 2 * tr.countP FullStdTraceEvent.isMul`
   (charging `0` to `{one, const, bitXor, shl, shr, load, store, bltz}`, so e.g. at
   `W = O(n^{1/3} log n)` any fixed-shift/control/address solver with `O(1)` multiplications must
   still execute `T_addSubBit = Ω(n^{5/3} / log n)` carry/AND/OR operations). -/
theorem obliviousControl_fullStd_bitComplexity_lower {n W t : ℕ} (hW : 1 ≤ W)
    (P : List StdInstr) (hfree : ∀ ins ∈ P, ins.isUdivFree = true)
    (tr : List FullStdTraceEvent)
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t ∧
        execFullStdTrace P t 0 (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) =
          some tr) :
    n ^ 2 + 1 ≤ t ∧
    2 * n ^ 2 - n ≤ fullStdTraceGateCost W tr ∧
    2 * n ^ 2 - n ≤
      2 * W * tr.countP FullStdTraceEvent.isAddSubBit +
        2 * W ^ 2 * tr.countP FullStdTraceEvent.isMul := by
  let C := compileFullStdTraceCircuit W hW n tr
  let S_f := SymBitVecMemState.foldFullTrace tr (initSymBitVecMemState W n)
  have hgate_eq : ∀ (z : MatMulVar n n n → ZMod 2) (r : Fin S_f.circ.size),
      C.gateVal z r = S_f.circ.toUnit.gateVal z r := by
    intro z
    have hgen : ∀ m : ℕ, ∀ r : Fin S_f.circ.size, r.val < m →
        C.gateVal z r = S_f.circ.toUnit.gateVal z r := by
      intro m
      induction m with
      | zero => intro r hr; omega
      | succ m ih =>
        intro r hr
        let r' : Fin C.size := r
        change C.gateVal z r' = S_f.circ.toUnit.gateVal z r
        rw [SixVsSeven.Circuit.gateVal.eq_def, SixVsSeven.Circuit.gateVal.eq_def]
        have hv :
            (fun (j : Fin S_f.circ.size) (hj : j.val < r.val) => C.gateVal z j) =
            (fun (j : Fin S_f.circ.size) (hj : j.val < r.val) => S_f.circ.toUnit.gateVal z j) := by
          funext j hj
          exact ih j (lt_of_lt_of_le hj (Nat.le_of_lt_succ hr))
        change ((S_f.circ.left r).evalBelow z r.val (fun j _ => C.gateVal z j)) *
            ((S_f.circ.right r).evalBelow z r.val (fun j _ => C.gateVal z j)) =
          ((S_f.circ.left r).evalBelow z r.val (fun j _ => S_f.circ.toUnit.gateVal z j)) *
            ((S_f.circ.right r).evalBelow z r.val (fun j _ => S_f.circ.toUnit.gateVal z j))
        rw [hv]
    exact fun r => hgen S_f.circ.size r r.isLt
  have hC : ∀ (X Y : Fin n × Fin n → ZMod 2) (ij : Fin n × Fin n),
      C.outVal (Sum.elim X Y) ij = ∑ k : Fin n, X (ij.1, k) * Y (k, ij.2) := by
    intro X Y ⟨i, j⟩
    let z : MatMulVar n n n → ZMod 2 := Sum.elim X Y
    rcases zmod2VarToIntMats_zero_or_one z with ⟨hA, hB⟩
    rcases hsol _ _ hA hB with ⟨⟨verdict, m_f, hex, _, hout⟩, htr⟩
    have hfin := foldFullTrace_sound P hfree t 0 _ m_f verdict tr
      (initSymBitVecMemState W n) z hex htr (initSymBitVecMemState_matches hW z)
    have hout_eq :
        C.outVal z (i, j) = lsbZMod2 (m_f ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)) := by
      unfold SixVsSeven.Circuit.outVal
      have hv :
          (fun (r : Fin S_f.circ.size) (_ : r.val < S_f.circ.size) => C.gateVal z r) =
          (fun (r : Fin S_f.circ.size) (_ : r.val < S_f.circ.size) =>
            S_f.circ.toUnit.gateVal z r) := by
        funext r _; exact hgate_eq z r
      change (S_f.cell ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int) ⟨0, hW⟩).evalBelow z
          S_f.circ.size (fun r _ => C.gateVal z r) = _
      rw [hv]
      have hb0 := hfin ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int) ⟨0, hW⟩
      simpa [SymWordCircuit.eval, boolToZMod2_getLsbD_zero] using hb0
    change C.outVal z (i, j) = _
    rw [hout_eq, ← lsbZMod2_eq_toInt_cast hW]
    have hlen_in : (IntMatMulProblem.input (zmod2VarToIntMats z)).length = 2 * n * n := by
      dsimp [IntMatMulProblem, zmod2VarToIntMats]
      rw [List.length_append, length_rowByRow_w5, length_rowByRow_w5]; ring
    have hout_ij := hout i j
    rw [hlen_in] at hout_ij
    dsimp only at hout_ij ⊢
    rw [hout_ij]
    dsimp [zmod2VarToIntMats]
    push_cast
    refine Finset.sum_congr rfl fun k _ => ?_
    have hbit_id : ∀ b : ZMod 2, (if b = 0 then (0 : ZMod 2) else 1) = b := by
      intro b; fin_cases b <;> rfl
    rw [hbit_id (z (.inl (i, k))), hbit_id (z (.inr (k, j)))]
    rfl
  have hge := (sixVsSeven_fullCube_ge_two_mul_sq_sub C hC).1
  rw [size_compileFullStdTraceCircuit] at hge
  have hle_cost := fullStdTraceGateCost_le W tr
  have ht_ge : n ^ 2 + 1 ≤ t :=
    intMatMul_solvedByStd_steps_ge_sq P (fun A B hA hB => (hsol A B hA hB).1)
  exact ⟨ht_ge, hge, hge.trans hle_cost⟩

/-- **Non-Vacuity Witness for `obliviousControl_fullStd_bitComplexity_lower`
(`quadraticPackedMatMulProg`)**:
For every `n ≥ 1`, slot width `S : ℕ`, and word length `W : ℕ`, `quadraticPackedMatMulProg n hn S`
is `udiv`-free (`isUdivFree = true`) and produces a single input-independent `FullStdTraceEvent`
trace across **all** initial memories `m₀ : Int → BitVec W`! -/
theorem quadraticPackedMatMulProg_fullStdTrace_oblivious {n S W : ℕ} (hn : 0 < n) :
    (∀ ins ∈ quadraticPackedMatMulProg n hn S, ins.isUdivFree = true) ∧
    ∃ tr : List FullStdTraceEvent,
      ∀ m₀ : Int → BitVec W,
        execFullStdTrace (quadraticPackedMatMulProg n hn S)
          (9 * n ^ 2 + 4 * n + 4) 0 m₀ = some tr := by
  let shiftAmt : ℕ := ((n - 1) * S) % 2 ^ W
  let mapSL : StdInstr → FullStdTraceEvent
    | .const i c => .constVal i c
    | .add i j k => .add i j k
    | .mul i j k => .mul i j k
    | .shr i j _ => .shrConst i j shiftAmt
    | .bitAnd i j k => .bitAnd i j k
    | _ => .branch 0
  let Allowed (ins : StdInstr) : Prop :=
    (∃ i c, ins = .const i c ∧ i ≠ -3) ∨
    (∃ i j k, ins = .add i j k ∧ i ≠ -3) ∨
    (∃ i j k, ins = .mul i j k ∧ i ≠ -3) ∨
    (∃ i j, ins = .shr i j (-3) ∧ i ≠ -3) ∨
    (∃ i j k, ins = .bitAnd i j k ∧ i ≠ -3)
  have hRadixAllowed : ∀ {m : ℕ} (dst : Int) (addrs : Fin m → Int),
      dst ≤ -10 → ∀ ins ∈ emitRadixPack dst addrs, Allowed ins := by
    intro m dst addrs hdst
    induction m with
    | zero =>
      intro ins hins
      simp only [emitRadixPack, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl
      · exact Or.inl ⟨dst, 0, rfl, by omega⟩
      · exact Or.inl ⟨-5, 1, rfl, by decide⟩
    | succ m ih =>
      intro ins hins
      rcases List.mem_append.mp hins with h1 | h2
      · exact ih (fun t : Fin m => addrs t.castSucc) ins h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨-4, _, -5, rfl, by decide⟩))
        · exact Or.inr (Or.inl ⟨dst, dst, -4, rfl, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨-5, -5, -1, rfl, by decide⟩))
  have hRowsAllowed : ∀ (m : ℕ) (hm : m ≤ n),
      ∀ ins ∈ emitPackAllRows n m hm, Allowed ins := by
    intro m hm
    induction m with
    | zero => intro _ h; simp [emitPackAllRows] at h
    | succ m ih =>
      intro ins hins
      rcases List.mem_append.mp hins with h1 | h2
      · exact ih (Nat.le_of_succ_le hm) ins h1
      · exact hRadixAllowed (- (10 + (m : Int))) _ (by omega) ins h2
  have hColsAllowed : ∀ (m : ℕ) (hm : m ≤ n),
      ∀ ins ∈ emitPackAllCols n hn m hm, Allowed ins := by
    intro m hm
    induction m with
    | zero => intro _ h; simp [emitPackAllCols] at h
    | succ m ih =>
      intro ins hins
      rcases List.mem_append.mp hins with h1 | h2
      · exact ih (Nat.le_of_succ_le hm) ins h1
      · exact hRadixAllowed (- (10 + (n : Int) + (m : Int))) _ (by omega) ins h2
  have hExtsAllowed : ∀ (t : ℕ) (ht : t ≤ n * n),
      ∀ ins ∈ emitExtractEntries n hn t ht, Allowed ins := by
    intro t ht
    induction t with
    | zero => intro _ h; simp [emitExtractEntries] at h
    | succ t ih =>
      intro ins hins
      rcases List.mem_append.mp hins with h1 | h2
      · exact ih (Nat.le_of_succ_le ht) ins h1
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨-4, _, _, rfl, by decide⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨-4, -4, rfl, by decide⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨((1 + 2 * n * n + ((t / n) * n + t % n) : ℕ) : Int),
            -4, -2, rfl, by omega⟩)))
  let bodyRest :=
    emitPackAllRows n n le_rfl ++
    emitPackAllCols n hn n le_rfl ++
    emitExtractEntries n hn (n * n) le_rfl
  have hBodyAllowed : ∀ ins ∈ bodyRest, Allowed ins := by
    intro ins hins
    rcases List.mem_append.mp hins with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hRowsAllowed n le_rfl ins h1
      · exact hColsAllowed n le_rfl ins h2
    · exact hExtsAllowed (n * n) le_rfl ins h3
  have hfree : ∀ ins ∈ quadraticPackedMatMulProg n hn S, ins.isUdivFree = true := by
    intro ins hins
    have hdecomp : quadraticPackedMatMulProg n hn S =
        [.const (-1) (2 ^ S), .const (-2) (2 ^ S - 1), .const (-3) ((n - 1) * S)] ++
          bodyRest ++ [.accept] := by
      change ([StdInstr.const (-1) (2 ^ S), StdInstr.const (-2) (2 ^ S - 1),
          StdInstr.const (-3) ((n - 1) * S)] ++
        emitPackAllRows n n le_rfl ++ emitPackAllCols n hn n le_rfl ++
        emitExtractEntries n hn (n * n) le_rfl ++ [.accept]) = _
      simp [bodyRest, List.append_assoc]
    rw [hdecomp] at hins
    rcases List.mem_append.mp hins with h12 | hacc
    · rcases List.mem_append.mp h12 with hinit | hbody
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hinit
        rcases hinit with rfl | rfl | rfl <;> rfl
      · rcases hBodyAllowed ins hbody with
          ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ |
          ⟨_, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ <;> rfl
    · simp only [List.mem_singleton] at hacc; subst hacc; rfl
  refine ⟨hfree, ?_⟩
  have hrun_rest : ∀ (P₀ B : List StdInstr),
      (∀ ins ∈ B, Allowed ins) →
      ∀ (m : Int → BitVec W), (m (-3)).toNat = shiftAmt →
      execFullStdTrace (P₀ ++ B ++ [StdInstr.accept]) (B.length + 1) P₀.length m =
        some (B.map mapSL) := by
    intro P₀ B
    induction B generalizing P₀ with
    | nil =>
      intro _ m _
      have hget : (P₀ ++ [] ++ [StdInstr.accept]).getD P₀.length .reject = .accept := by
        simp [List.getD_eq_getElem?_getD]
      rw [List.length_nil, Nat.zero_add, execFullStdTrace, hget]
      rfl
    | cons ins rest ih =>
      intro hB m hm3
      have hins : Allowed ins := hB ins List.mem_cons_self
      have hrest : ∀ y ∈ rest, Allowed y := fun y hy => hB y (List.mem_cons_of_mem _ hy)
      have hget : (P₀ ++ (ins :: rest) ++ [StdInstr.accept]).getD P₀.length .reject = ins := by
        rw [List.append_assoc]; simp [List.getD_eq_getElem?_getD]
      have hstep : ∀ (dst : Int) (v : BitVec W), dst ≠ -3 →
          execFullStdTrace (P₀ ++ (ins :: rest) ++ [StdInstr.accept]) (rest.length + 1)
            (P₀.length + 1) (fun x => if x = dst then v else m x) =
            some (rest.map mapSL) := fun dst v hne => by
        have hm3' : ((fun x => if x = dst then v else m x) (-3)).toNat = shiftAmt := by
          simp [hne.symm, hm3]
        simpa [List.append_assoc] using ih (P₀ ++ [ins]) hrest _ hm3'
      have hlen : (ins :: rest).length + 1 = (rest.length + 1) + 1 := by simp
      rcases hins with
        ⟨dst, c, rfl, hne⟩ | ⟨dst, j, k, rfl, hne⟩ | ⟨dst, j, k, rfl, hne⟩ |
        ⟨dst, j, rfl, hne⟩ | ⟨dst, j, k, rfl, hne⟩
      · rw [hlen, execFullStdTrace, hget]; dsimp only [mapSL]; rw [hstep dst _ hne]; rfl
      · rw [hlen, execFullStdTrace, hget]; dsimp only [mapSL]; rw [hstep dst _ hne]; rfl
      · rw [hlen, execFullStdTrace, hget]; dsimp only [mapSL]; rw [hstep dst _ hne]; rfl
      · rw [hlen, execFullStdTrace, hget]; dsimp only [mapSL]; rw [hm3, hstep dst _ hne]; rfl
      · rw [hlen, execFullStdTrace, hget]; dsimp only [mapSL]; rw [hstep dst _ hne]; rfl
  let tr_full : List FullStdTraceEvent :=
    [.constVal (-1) (2 ^ S), .constVal (-2) (2 ^ S - 1), .constVal (-3) ((n - 1) * S)] ++
      bodyRest.map mapSL
  refine ⟨tr_full, fun m₀ => ?_⟩
  have hP_eq : quadraticPackedMatMulProg n hn S =
      [StdInstr.const (-1) (2 ^ S), StdInstr.const (-2) (2 ^ S - 1),
       StdInstr.const (-3) ((n - 1) * S)] ++ bodyRest ++ [StdInstr.accept] := by
    change ([StdInstr.const (-1) (2 ^ S), StdInstr.const (-2) (2 ^ S - 1),
        StdInstr.const (-3) ((n - 1) * S)] ++
      emitPackAllRows n n le_rfl ++ emitPackAllCols n hn n le_rfl ++
      emitExtractEntries n hn (n * n) le_rfl ++ [.accept]) = _
    simp [bodyRest, List.append_assoc]
  have hlen_eq : 9 * n ^ 2 + 4 * n + 4 = (bodyRest.length + 1) + 1 + 1 + 1 := by
    have h := length_quadraticPackedMatMulProg n hn S
    rw [hP_eq] at h
    simp only [List.length_append, List.length_cons, List.length_nil] at h
    omega
  rw [hP_eq, hlen_eq]
  let P_all := [StdInstr.const (-1) (2 ^ S), StdInstr.const (-2) (2 ^ S - 1),
    StdInstr.const (-3) ((n - 1) * S)] ++ bodyRest ++ [StdInstr.accept]
  have hg0 : P_all.getD 0 .reject = .const (-1) (2 ^ S) := rfl
  have hg1 : P_all.getD 1 .reject = .const (-2) (2 ^ S - 1) := rfl
  have hg2 : P_all.getD 2 .reject = .const (-3) ((n - 1) * S) := rfl
  change execFullStdTrace P_all ((bodyRest.length + 1) + 1 + 1 + 1) 0 m₀ = some tr_full
  rw [execFullStdTrace, hg0]
  dsimp only
  rw [execFullStdTrace, hg1]
  dsimp only
  rw [execFullStdTrace, hg2]
  dsimp only
  have hrest_call :
      execFullStdTrace P_all (bodyRest.length + 1) 3
        (fun x => if x = -3 then BitVec.ofNat W ((n - 1) * S)
          else if x = -2 then BitVec.ofNat W (2 ^ S - 1)
          else if x = -1 then BitVec.ofNat W (2 ^ S)
          else m₀ x) = some (bodyRest.map mapSL) :=
    hrun_rest
      [StdInstr.const (-1) (2 ^ S), StdInstr.const (-2) (2 ^ S - 1),
       StdInstr.const (-3) ((n - 1) * S)]
      bodyRest hBodyAllowed _ (by simp [shiftAmt])
  rw [hrest_call]
  rfl

/-! ### Multi-Bit `𝔽₂`-Dimension Word-Operation Lower Bounds (`udiv` + Variable-Shift Coverage) -/

private def InAffineGenSpan {I : Type} [Fintype I]
    (G : List ((I → ZMod 2) → ZMod 2))
    (f : (I → ZMod 2) → ZMod 2) : Prop :=
  ∃ (c0 : ZMod 2) (cin : I → ZMod 2) (cg : Fin G.length → ZMod 2),
    ∀ z : I → ZMod 2,
      f z = c0 + (∑ v : I, cin v * z v) + (∑ r : Fin G.length, cg r * G.get r z)

private lemma inAffineGenSpan_const {I : Type} [Fintype I]
    (G : List ((I → ZMod 2) → ZMod 2)) (b : ZMod 2) :
    InAffineGenSpan G (fun _ => b) :=
  ⟨b, 0, 0, fun _ => by simp⟩

private lemma inAffineGenSpan_add {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)} {f g : (I → ZMod 2) → ZMod 2}
    (hf : InAffineGenSpan G f) (hg : InAffineGenSpan G g) :
    InAffineGenSpan G (fun z => f z + g z) := by
  rcases hf with ⟨c0, cin, cg, hf⟩
  rcases hg with ⟨d0, din, dg, hg⟩
  refine ⟨c0 + d0, fun v => cin v + din v, fun r => cg r + dg r, fun z => ?_⟩
  dsimp only
  rw [hf z, hg z]
  simp only [add_mul, Finset.sum_add_distrib]
  ring

private lemma inAffineGenSpan_cons {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)} {f : (I → ZMod 2) → ZMod 2}
    (g : (I → ZMod 2) → ZMod 2) (hf : InAffineGenSpan G f) :
    InAffineGenSpan (g :: G) f := by
  rcases hf with ⟨c0, cin, cg, hf⟩
  let cg' : Fin (G.length + 1) → ZMod 2 := Fin.cases 0 cg
  refine ⟨c0, cin, cg', fun z => ?_⟩
  have hsum : (∑ r : Fin (G.length + 1), cg' r * (g :: G).get r z) =
      ∑ r : Fin G.length, cg r * G.get r z := by
    rw [Fin.sum_univ_succ]; simp [cg']
  rw [hf z, ← hsum]; rfl

private lemma inAffineGenSpan_head {I : Type} [Fintype I]
    (g : (I → ZMod 2) → ZMod 2) (G : List ((I → ZMod 2) → ZMod 2)) :
    InAffineGenSpan (g :: G) g := by
  let cg' : Fin (G.length + 1) → ZMod 2 := Fin.cases 1 (fun _ => 0)
  refine ⟨0, fun _ => 0, cg', fun z => ?_⟩
  have hsum : (∑ r : Fin (G.length + 1), cg' r * (g :: G).get r z) = g z := by
    rw [Fin.sum_univ_succ]; simp [cg']; rfl
  simp only [zero_mul, Finset.sum_const_zero, zero_add]
  exact hsum.symm

private def prependBitsAux {W : ℕ} {I : Type}
    (v_word : (I → ZMod 2) → BitVec W) :
    ℕ → List ((I → ZMod 2) → ZMod 2) → List ((I → ZMod 2) → ZMod 2)
  | 0, G => G
  | k + 1, G =>
    (fun z => boolToZMod2 ((v_word z).getLsbD k)) :: prependBitsAux v_word k G

private lemma length_prependBitsAux {W : ℕ} {I : Type}
    (v_word : (I → ZMod 2) → BitVec W) (k : ℕ)
    (G : List ((I → ZMod 2) → ZMod 2)) :
    (prependBitsAux v_word k G).length = G.length + k := by
  induction k with
  | zero => simp [prependBitsAux]
  | succ k ih => simp [prependBitsAux, ih]; omega

private lemma inAffineGenSpan_prependBitsAux_weaken {W : ℕ} {I : Type} [Fintype I]
    (v_word : (I → ZMod 2) → BitVec W) (k : ℕ)
    {G : List ((I → ZMod 2) → ZMod 2)} {f : (I → ZMod 2) → ZMod 2}
    (hf : InAffineGenSpan G f) :
    InAffineGenSpan (prependBitsAux v_word k G) f := by
  induction k with
  | zero => exact hf
  | succ k ih => exact inAffineGenSpan_cons _ ih

private lemma inAffineGenSpan_prependBitsAux_bit {W : ℕ} {I : Type} [Fintype I]
    (v_word : (I → ZMod 2) → BitVec W) (k : ℕ)
    (G : List ((I → ZMod 2) → ZMod 2)) {b : ℕ} (hb : b < k) :
    InAffineGenSpan (prependBitsAux v_word k G)
      (fun z => boolToZMod2 ((v_word z).getLsbD b)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact inAffineGenSpan_cons _ (ih hlt)
    · exact inAffineGenSpan_head _ _

private def MemInAffineGenSpan {W : ℕ} {I : Type} [Fintype I]
    (G : List ((I → ZMod 2) → ZMod 2))
    (M_fam : (I → ZMod 2) → (Int → BitVec W)) : Prop :=
  ∀ (a : Int) (b : ℕ),
    InAffineGenSpan G (fun z => boolToZMod2 ((M_fam z a).getLsbD b))

private lemma memInAffineGenSpan_init {W n : ℕ} (hW : 1 ≤ W) :
    MemInAffineGenSpan ([] : List ((MatMulVar n n n → ZMod 2) → ZMod 2))
      (fun z => loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) := by
  intro a b
  by_cases hbw : b < W
  · let A := (initSymBitVecMemState W n).cell a ⟨b, hbw⟩
    have hsize : (initSymBitVecMemState W n).circ.size = 0 := rfl
    refine ⟨A.const, A.lin, fun r => r.elim0, fun z => ?_⟩
    have hm := (initSymBitVecMemState_matches hW z a ⟨b, hbw⟩).symm
    unfold SymWordCircuit.eval SixVsSeven.Affine.evalBelow at hm
    simpa [A, hsize] using hm
  · have hfalse : ∀ z : MatMulVar n n n → ZMod 2,
        (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z)) a).getLsbD b =
          false := fun z => bitvec_getLsbD_of_ge _ (by omega)
    simpa [hfalse, boolToZMod2] using
      inAffineGenSpan_const ([] : List ((MatMulVar n n n → ZMod 2) → ZMod 2)) 0

private lemma memInAffineGenSpan_wordUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemInAffineGenSpan G M_fam)
    (dst : Int) (v_word : (I → ZMod 2) → BitVec W) :
    MemInAffineGenSpan (prependBitsAux v_word W G)
      (fun z x => if x = dst then v_word z else M_fam z x) := by
  intro a b
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte]
    by_cases hb : b < W
    · exact inAffineGenSpan_prependBitsAux_bit v_word W G hb
    · have hfalse : ∀ z, (v_word z).getLsbD b = false := fun z =>
        bitvec_getLsbD_of_ge (v_word z) (by omega)
      simpa [hfalse, boolToZMod2] using
        inAffineGenSpan_const (prependBitsAux v_word W G) 0
  · simp only [ha, ↓reduceIte]
    exact inAffineGenSpan_prependBitsAux_weaken v_word W (hM a b)

private lemma memInAffineGenSpan_constUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemInAffineGenSpan G M_fam)
    (dst : Int) (bv : BitVec W) :
    MemInAffineGenSpan G (fun z x => if x = dst then bv else M_fam z x) := by
  intro a b
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte]; exact inAffineGenSpan_const G _
  · simp only [ha, ↓reduceIte]; exact hM a b

private lemma memInAffineGenSpan_xorUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemInAffineGenSpan G M_fam)
    (dst j k : Int) :
    MemInAffineGenSpan G
      (fun z x => if x = dst then M_fam z j ^^^ M_fam z k else M_fam z x) := by
  intro a b
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte, BitVec.getLsbD_xor, boolToZMod2_xor]
    exact inAffineGenSpan_add (hM j b) (hM k b)
  · simp only [ha, ↓reduceIte]; exact hM a b

private lemma memInAffineGenSpan_shlConstUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemInAffineGenSpan G M_fam)
    (dst j : Int) (s : ℕ) :
    MemInAffineGenSpan G
      (fun z x => if x = dst then M_fam z j <<< s else M_fam z x) := by
  intro a b
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte, BitVec.getLsbD_shiftLeft]
    by_cases hbw : b < W
    · by_cases hbs : b < s
      · simp [hbw, hbs, boolToZMod2]; exact inAffineGenSpan_const G 0
      · simp [hbw, hbs]; exact hM j (b - s)
    · simp [hbw, boolToZMod2]; exact inAffineGenSpan_const G 0
  · simp only [ha, ↓reduceIte]; exact hM a b

private lemma memInAffineGenSpan_shrConstUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemInAffineGenSpan G M_fam)
    (dst j : Int) (s : ℕ) :
    MemInAffineGenSpan G
      (fun z x => if x = dst then M_fam z j >>> s else M_fam z x) := by
  intro a b
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte, BitVec.getLsbD_ushiftRight]
    by_cases hlt : s + b < W
    · simp [hM j (s + b)]
    · have hfalse : ∀ z, (M_fam z j).getLsbD (s + b) = false := fun z =>
        bitvec_getLsbD_of_ge (M_fam z j) (by omega)
      simp [hfalse, boolToZMod2]; exact inAffineGenSpan_const G 0
  · simp only [ha, ↓reduceIte]; exact hM a b

private lemma memInAffineGenSpan_moveUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemInAffineGenSpan G M_fam)
    (dst src : Int) :
    MemInAffineGenSpan G
      (fun z x => if x = dst then M_fam z src else M_fam z x) := by
  intro a b
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte]; exact hM src b
  · simp only [ha, ↓reduceIte]; exact hM a b

private lemma memInAffineGenSpan_of_fullStdTrace {W : ℕ} {I : Type} [Fintype I]
    (P : List StdInstr) :
    ∀ (t pc : ℕ) (tr : List FullStdTraceEvent)
      (M_fam M_fin : (I → ZMod 2) → (Int → BitVec W))
      (V_fin : (I → ZMod 2) → Bool)
      (G : List ((I → ZMod 2) → ZMod 2)),
      MemInAffineGenSpan G M_fam →
      (∀ z : I → ZMod 2,
        execStd P t pc (M_fam z) = some (V_fin z, M_fin z) ∧
        execFullStdTrace P t pc (M_fam z) = some tr) →
      ∃ G' : List ((I → ZMod 2) → ZMod 2),
        G'.length ≤ G.length + W * tr.countP FullStdTraceEvent.isNonlinearWordOp ∧
        MemInAffineGenSpan G' M_fin := by
  intro t
  induction t with
  | zero =>
    intro _ _ _ _ _ _ _ h
    have h0 := (h (fun _ => 0)).1
    simp [execStd] at h0
  | succ t ih =>
    intro pc tr M_fam M_fin V_fin G hM h
    have hz0 := (h (fun _ => 0)).2
    cases hpc : P.getD pc .reject
    case accept =>
      simp only [execFullStdTrace, hpc] at hz0
      injection hz0 with htr_eq; subst htr_eq
      have hm_eq : M_fin = M_fam := by
        funext z
        have hex := (h z).1
        simp only [execStd, hpc] at hex
        exact (Prod.mk.inj (Option.some.inj hex)).2.symm
      subst hm_eq
      exact ⟨G, by simp, hM⟩
    case reject =>
      simp only [execFullStdTrace, hpc] at hz0
      injection hz0 with htr_eq; subst htr_eq
      have hm_eq : M_fin = M_fam := by
        funext z
        have hex := (h z).1
        simp only [execStd, hpc] at hex
        exact (Prod.mk.inj (Option.some.inj hex)).2.symm
      subst hm_eq
      exact ⟨G, by simp, hM⟩
    case one dst =>
      simp only [execFullStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then 1 else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_constUpdate hM dst 1)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execFullStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [FullStdTraceEvent.isNonlinearWordOp] using hlen, hM'⟩
    case const dst c =>
      simp only [execFullStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then BitVec.ofNat W c else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_constUpdate hM dst (BitVec.ofNat W c))
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execFullStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [FullStdTraceEvent.isNonlinearWordOp] using hlen, hM'⟩
    case bitXor dst j k =>
      simp only [execFullStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z j ^^^ M_fam z k else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_xorUpdate hM dst j k)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execFullStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [FullStdTraceEvent.isNonlinearWordOp] using hlen, hM'⟩
    case shl dst j k =>
      simp only [execFullStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let s₀ : ℕ := (M_fam (fun _ => 0) k).toNat
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z j <<< s₀ else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_shlConstUpdate hM dst j s₀)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execFullStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have hs_eq : (M_fam z k).toNat = s₀ := by
            injection hhd with _ _ hs
          rw [hs_eq] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [FullStdTraceEvent.isNonlinearWordOp] using hlen, hM'⟩
    case shr dst j k =>
      simp only [execFullStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let s₀ : ℕ := (M_fam (fun _ => 0) k).toNat
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z j >>> s₀ else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_shrConstUpdate hM dst j s₀)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execFullStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have hs_eq : (M_fam z k).toNat = s₀ := by
            injection hhd with _ _ hs
          rw [hs_eq] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [FullStdTraceEvent.isNonlinearWordOp] using hlen, hM'⟩
    case load dst j =>
      simp only [execFullStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let src₀ : Int := (M_fam (fun _ => 0) j).toInt
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z src₀ else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_moveUpdate hM dst src₀)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execFullStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have haddr : (M_fam z j).toInt = src₀ := by
            injection hhd with _ hs
          rw [haddr] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [FullStdTraceEvent.isNonlinearWordOp] using hlen, hM'⟩
    case store i j =>
      simp only [execFullStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let dst₀ : Int := (M_fam (fun _ => 0) i).toInt
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst₀ then M_fam z j else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_moveUpdate hM dst₀ j)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execFullStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have haddr : (M_fam z i).toInt = dst₀ := by
            injection hhd with hd _
          rw [haddr] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [FullStdTraceEvent.isNonlinearWordOp] using hlen, hM'⟩
    case bltz i l =>
      simp only [execFullStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let nextPc₀ : ℕ := if (M_fam (fun _ => 0) i).toInt < 0 then l else pc + 1
      obtain ⟨G', hlen, hM'⟩ := ih nextPc₀ tr' M_fam M_fin V_fin G hM
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execFullStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have hpc_eq : (if (M_fam z i).toInt < 0 then l else pc + 1) = nextPc₀ := by
            injection hhd
          rw [hpc_eq] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [FullStdTraceEvent.isNonlinearWordOp] using hlen, hM'⟩
    all_goals
      simp only [execFullStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr' _ M_fin V_fin
        (prependBitsAux _ W G)
        (memInAffineGenSpan_wordUpdate hM _ _)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execFullStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      rw [length_prependBitsAux] at hlen
      exact ⟨G', by simp only [List.countP_cons, FullStdTraceEvent.isNonlinearWordOp,
        ↓reduceIte, Nat.mul_add, mul_one]; omega, hM'⟩

private def matMulBitFunc (n : ℕ) (ij : Fin n × Fin n) (b : ℕ)
    (z : MatMulVar n n n → ZMod 2) : ZMod 2 :=
  boolToZMod2
    ((∑ k : Fin n,
      (if z (.inl (ij.1, k)) = 0 then 0 else 1) *
        (if z (.inr (k, ij.2)) = 0 then 0 else 1)).testBit b)

private def multiBitTestAssign {n : ℕ} (i₀ j₀ : Fin n) (b₀ : ℕ)
    (u : Fin (2 ^ b₀) → Bool) (v : Bool) : MatMulVar n n n → ZMod 2
  | .inl (i, k) =>
      if i = i₀ then
        if hk : k.val < 2 ^ b₀ then boolToZMod2 (u ⟨k.val, hk⟩) else 0
      else 0
  | .inr (k, j) =>
      if j = j₀ ∧ k.val < 2 ^ b₀ then boolToZMod2 v else 0

private def multiBitFunctional {n : ℕ} (i₀ j₀ : Fin n) (b₀ : ℕ)
    (f : (MatMulVar n n n → ZMod 2) → ZMod 2) : ZMod 2 :=
  ∑ u : (Fin (2 ^ b₀) → Bool),
    (f (multiBitTestAssign i₀ j₀ b₀ u false) +
     f (multiBitTestAssign i₀ j₀ b₀ u true))

private lemma zmod2_add_self_w5 (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma multiBitFunctional_const {n : ℕ} (i₀ j₀ : Fin n) (b₀ : ℕ) (c : ZMod 2) :
    multiBitFunctional i₀ j₀ b₀ (fun _ => c) = 0 := by
  unfold multiBitFunctional
  simp [zmod2_add_self_w5]

private lemma multiBitFunctional_var {n : ℕ} (i₀ j₀ : Fin n) (b₀ : ℕ)
    (w : MatMulVar n n n) :
    multiBitFunctional i₀ j₀ b₀ (fun z => z w) = 0 := by
  unfold multiBitFunctional
  cases w with
  | inl ik =>
    have hsame : ∀ u : Fin (2 ^ b₀) → Bool,
        multiBitTestAssign i₀ j₀ b₀ u false (.inl ik) =
          multiBitTestAssign i₀ j₀ b₀ u true (.inl ik) := fun _ => rfl
    simp [hsame, zmod2_add_self_w5]
  | inr kj =>
    have hfalse : ∀ u : Fin (2 ^ b₀) → Bool,
        multiBitTestAssign i₀ j₀ b₀ u false (.inr kj) = 0 := by
      intro u; simp [multiBitTestAssign, boolToZMod2]
    let val1 : ZMod 2 := if kj.2 = j₀ ∧ kj.1.val < 2 ^ b₀ then 1 else 0
    have htrue : ∀ u : Fin (2 ^ b₀) → Bool,
        multiBitTestAssign i₀ j₀ b₀ u true (.inr kj) = val1 := by
      intro u; simp [multiBitTestAssign, boolToZMod2, val1]
    simp only [hfalse, htrue, zero_add, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
    have hpos : 1 ≤ 2 ^ b₀ := Nat.one_le_pow b₀ 2 (by omega)
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : 2 ^ b₀ ≠ 0) with ⟨m, hm⟩
    rw [hm, pow_succ', Nat.cast_mul]
    have h2 : ((2 : ℕ) : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_mul]

private lemma multiBitFunctional_linear_comb {n : ℕ} (i₀ j₀ : Fin n) (b₀ : ℕ)
    {G : List ((MatMulVar n n n → ZMod 2) → ZMod 2)}
    (c0 : ZMod 2) (cin : MatMulVar n n n → ZMod 2) (cg : Fin G.length → ZMod 2) :
    multiBitFunctional i₀ j₀ b₀
      (fun z => c0 + (∑ v : MatMulVar n n n, cin v * z v) +
        (∑ r : Fin G.length, cg r * G.get r z)) =
      ∑ r : Fin G.length, cg r * multiBitFunctional i₀ j₀ b₀ (G.get r) := by
  have hadd : ∀ f g : (MatMulVar n n n → ZMod 2) → ZMod 2,
      multiBitFunctional i₀ j₀ b₀ (fun z => f z + g z) =
        multiBitFunctional i₀ j₀ b₀ f + multiBitFunctional i₀ j₀ b₀ g := by
    intro f g
    unfold multiBitFunctional
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ => by ring
  have hsum_univ : ∀ {α : Type} [Fintype α] (c : α → ZMod 2)
      (F : α → (MatMulVar n n n → ZMod 2) → ZMod 2),
      multiBitFunctional i₀ j₀ b₀ (fun z => ∑ a : α, c a * F a z) =
        ∑ a : α, c a * multiBitFunctional i₀ j₀ b₀ (F a) := by
    intro α _ c F
    unfold multiBitFunctional
    have h1 : ∀ u : Fin (2 ^ b₀) → Bool,
        (∑ a : α, c a * F a (multiBitTestAssign i₀ j₀ b₀ u false)) +
          (∑ a : α, c a * F a (multiBitTestAssign i₀ j₀ b₀ u true)) =
        ∑ a : α, c a * (F a (multiBitTestAssign i₀ j₀ b₀ u false) +
          F a (multiBitTestAssign i₀ j₀ b₀ u true)) := fun u => by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => by ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
  rw [hadd, hadd, multiBitFunctional_const, zero_add, hsum_univ, hsum_univ]
  have hvin : (∑ a : MatMulVar n n n, cin a * multiBitFunctional i₀ j₀ b₀ (fun z => z a)) = 0 := by
    simp [multiBitFunctional_var]
  rw [hvin, zero_add]

private lemma multiBitFunctional_matMulBit {n : ℕ} (i₀ j₀ : Fin n) {b₀ : ℕ}
    (h2b : 2 ^ b₀ ≤ n) (ij : Fin n × Fin n) (b : ℕ) :
    (ij ≠ (i₀, j₀) → multiBitFunctional i₀ j₀ b₀ (matMulBitFunc n ij b) = 0) ∧
    (b₀ < b → multiBitFunctional i₀ j₀ b₀ (matMulBitFunc n (i₀, j₀) b) = 0) ∧
    multiBitFunctional i₀ j₀ b₀ (matMulBitFunc n (i₀, j₀) b₀) = 1 := by
  have hfalse_zero : ∀ (ij' : Fin n × Fin n) (b' : ℕ) (u : Fin (2 ^ b₀) → Bool),
      matMulBitFunc n ij' b' (multiBitTestAssign i₀ j₀ b₀ u false) = 0 := by
    intro ij' b' u
    unfold matMulBitFunc multiBitTestAssign
    have hsum0 :
        (∑ k : Fin n,
          (if (if ij'.1 = i₀ then
                if hk : k.val < 2 ^ b₀ then boolToZMod2 (u ⟨k.val, hk⟩) else 0
              else 0) = 0 then 0 else 1) *
          (if (if ij'.2 = j₀ ∧ k.val < 2 ^ b₀ then boolToZMod2 false else 0) = 0
            then 0 else 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [boolToZMod2]
    rw [hsum0]
    simp [boolToZMod2]
  have hinner_diag : ∀ u : Fin (2 ^ b₀) → Bool,
      (∑ k : Fin n,
        (if (multiBitTestAssign i₀ j₀ b₀ u true (.inl (i₀, k))) = 0 then 0 else 1) *
        (if (multiBitTestAssign i₀ j₀ b₀ u true (.inr (k, j₀))) = 0 then 0 else 1)) =
      (Finset.univ.filter (fun r : Fin (2 ^ b₀) => u r = true)).card := by
    intro u
    have hterm : ∀ k : Fin n,
        (if (multiBitTestAssign i₀ j₀ b₀ u true (.inl (i₀, k))) = 0 then 0 else 1) *
          (if (multiBitTestAssign i₀ j₀ b₀ u true (.inr (k, j₀))) = 0 then 0 else 1) =
        if hk : k.val < 2 ^ b₀ then (if u ⟨k.val, hk⟩ = true then 1 else 0) else 0 := by
      intro k
      unfold multiBitTestAssign
      by_cases hk : k.val < 2 ^ b₀
      · simp only [↓reduceIte, ↓reduceDIte, hk, true_and]
        cases hbit : u ⟨k.val, hk⟩ <;> rfl
      · simp [hk]
    simp_rw [hterm]
    rw [Finset.card_filter]
    symm
    refine Finset.sum_bij_ne_zero
      (fun (r : Fin (2 ^ b₀)) _ _ => (⟨r.val, lt_of_lt_of_le r.isLt h2b⟩ : Fin n))
      (fun _ _ _ => Finset.mem_univ _)
      (fun r₁ _ _ r₂ _ _ h => Fin.ext (congrArg (fun x : Fin n => x.val) h))
      (fun k _ hne => ?_)
      (fun r _ _ => by simp [r.isLt])
    by_cases hk : k.val < 2 ^ b₀
    · refine ⟨⟨k.val, hk⟩, Finset.mem_univ _, ?_, Fin.ext rfl⟩
      simpa [hk] using hne
    · simp [hk] at hne
  refine ⟨fun hne => ?_, fun hgt => ?_, ?_⟩
  · unfold multiBitFunctional
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hfalse_zero, zero_add]
    unfold matMulBitFunc
    have hsum0 :
        (∑ k : Fin n,
          (if multiBitTestAssign i₀ j₀ b₀ u true (.inl (ij.1, k)) = 0 then 0 else 1) *
          (if multiBitTestAssign i₀ j₀ b₀ u true (.inr (k, ij.2)) = 0 then 0 else 1)) = 0 := by
      refine Finset.sum_eq_zero fun k _ => ?_
      rcases ij with ⟨i, j⟩
      by_cases hi : i = i₀
      · subst hi
        have hj : j ≠ j₀ := fun h => hne (Prod.ext rfl h)
        simp [multiBitTestAssign, hj]
      · simp [multiBitTestAssign, hi]
    rw [hsum0]
    simp [boolToZMod2]
  · unfold multiBitFunctional
    refine Finset.sum_eq_zero fun u _ => ?_
    rw [hfalse_zero, zero_add]
    unfold matMulBitFunc
    rw [hinner_diag u]
    have hcard_le :
        (Finset.univ.filter (fun r : Fin (2 ^ b₀) => u r = true)).card ≤ 2 ^ b₀ := by
      calc
        (Finset.univ.filter (fun r : Fin (2 ^ b₀) => u r = true)).card
          ≤ (Finset.univ : Finset (Fin (2 ^ b₀))).card :=
            Finset.card_le_card (Finset.filter_subset _ _)
        _ = 2 ^ b₀ := by simp
    have hlt_pow : 2 ^ b₀ < 2 ^ b := Nat.pow_lt_pow_right (by omega) hgt
    rw [Nat.testBit_lt_two_pow (lt_of_le_of_lt hcard_le hlt_pow)]
    rfl
  · unfold multiBitFunctional
    let u_all : Fin (2 ^ b₀) → Bool := fun _ => true
    rw [Finset.sum_eq_single u_all]
    · rw [hfalse_zero, zero_add]
      unfold matMulBitFunc
      rw [hinner_diag u_all]
      have hall :
          (Finset.univ.filter (fun r : Fin (2 ^ b₀) => u_all r = true)).card = 2 ^ b₀ := by
        simp [u_all]
      rw [hall, Nat.testBit_two_pow_self]
      rfl
    · intro u _ hu_ne
      rw [hfalse_zero, zero_add]
      unfold matMulBitFunc
      rw [hinner_diag u]
      have hex_false : ∃ r : Fin (2 ^ b₀), u r = false := by
        by_contra hall_true
        apply hu_ne
        funext r
        cases hr : u r
        · exact (hall_true ⟨r, hr⟩).elim
        · rfl
      rcases hex_false with ⟨r₀, hr₀⟩
      have hssub :
          Finset.univ.filter (fun r : Fin (2 ^ b₀) => u r = true) ⊂ Finset.univ := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have hmem : r₀ ∈ Finset.univ.filter (fun r : Fin (2 ^ b₀) => u r = true) := by
          rw [heq]; exact Finset.mem_univ r₀
        have := (Finset.mem_filter.mp hmem).2
        rw [hr₀] at this
        cases this
      have hlt :
          (Finset.univ.filter (fun r : Fin (2 ^ b₀) => u r = true)).card < 2 ^ b₀ := by
        simpa using Finset.card_lt_card hssub
      rw [Nat.testBit_lt_two_pow hlt]
      rfl
    · intro habs; exact (habs (Finset.mem_univ _)).elim

private lemma multiBit_gen_length_ge {n : ℕ} (hn : 0 < n)
    (G : List ((MatMulVar n n n → ZMod 2) → ZMod 2))
    (hspan : ∀ (ij : Fin n × Fin n) (b : Fin (Nat.log2 n + 1)),
      InAffineGenSpan G (matMulBitFunc n ij b.val)) :
    n ^ 2 * (Nat.log2 n + 1) ≤ G.length := by
  let L := Nat.log2 n + 1
  let Idx := (Fin n × Fin n) × Fin L
  have h2_log : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  choose c0 cin cg heq using fun (idx : Idx) => hspan idx.1 idx.2
  let φ : (Idx → ZMod 2) → (Fin G.length → ZMod 2) :=
    fun w r => ∑ idx : Idx, w idx * cg idx r
  have hφ_inj : Function.Injective φ := by
    intro w₁ w₂ hφ
    let d : Idx → ZMod 2 := fun idx => w₁ idx - w₂ idx
    have hd_cg : ∀ r : Fin G.length, ∑ idx : Idx, d idx * cg idx r = 0 := by
      intro r
      have hr := congrFun hφ r
      dsimp [φ] at hr
      calc
        ∑ idx : Idx, d idx * cg idx r
          = (∑ idx : Idx, w₁ idx * cg idx r) - (∑ idx : Idx, w₂ idx * cg idx r) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun idx _ => by ring
        _ = 0 := sub_eq_zero.mpr hr
    have hrel : ∀ (i₀ j₀ : Fin n) (b₀ : Fin L),
        ∑ idx : Idx, d idx *
          multiBitFunctional i₀ j₀ b₀.val (matMulBitFunc n idx.1 idx.2.val) = 0 := by
      intro i₀ j₀ b₀
      have h1 : ∀ idx : Idx,
          multiBitFunctional i₀ j₀ b₀.val (matMulBitFunc n idx.1 idx.2.val) =
            ∑ r : Fin G.length, cg idx r * multiBitFunctional i₀ j₀ b₀.val (G.get r) := by
        intro idx
        have hfn : matMulBitFunc n idx.1 idx.2.val =
            fun z => c0 idx + (∑ v, cin idx v * z v) + (∑ r, cg idx r * G.get r z) :=
          funext (heq idx)
        rw [hfn]
        exact multiBitFunctional_linear_comb i₀ j₀ b₀.val (c0 idx) (cin idx) (cg idx)
      calc
        ∑ idx : Idx, d idx *
            multiBitFunctional i₀ j₀ b₀.val (matMulBitFunc n idx.1 idx.2.val)
          = ∑ idx : Idx, d idx *
              (∑ r : Fin G.length, cg idx r * multiBitFunctional i₀ j₀ b₀.val (G.get r)) := by
            refine Finset.sum_congr rfl fun idx _ => by rw [h1 idx]
        _ = ∑ r : Fin G.length,
              (∑ idx : Idx, d idx * cg idx r) * multiBitFunctional i₀ j₀ b₀.val (G.get r) := by
            simp_rw [Finset.mul_sum, ← mul_assoc]
            rw [Finset.sum_comm]
            simp_rw [← Finset.sum_mul]
        _ = 0 := by simp [hd_cg]
    have hd_zero_all : ∀ (b_val : ℕ) (hb : b_val < L) (i₀ j₀ : Fin n),
        d ((i₀, j₀), ⟨b_val, hb⟩) = 0 := by
      intro b_val
      induction b_val using Nat.strong_induction_on with
      | h b_val ih =>
        intro hb i₀ j₀
        have hb_le : b_val ≤ Nat.log2 n := by dsimp [L] at hb; omega
        have h2b : 2 ^ b_val ≤ n :=
          (Nat.pow_le_pow_right (by omega) hb_le).trans h2_log
        have hzero := hrel i₀ j₀ ⟨b_val, hb⟩
        rw [Finset.sum_eq_single ((i₀, j₀), ⟨b_val, hb⟩)] at hzero
        · rw [(multiBitFunctional_matMulBit i₀ j₀ h2b (i₀, j₀) b_val).2.2, mul_one] at hzero
          exact hzero
        · intro idx _ hne
          rcases idx with ⟨ij, b⟩
          by_cases hij : ij = (i₀, j₀)
          · subst hij
            have hb_ne : b.val ≠ b_val := fun h => hne (Prod.ext rfl (Fin.ext h))
            rcases lt_or_gt_of_ne hb_ne with hlt | hgt
            · have hd0 := ih b.val hlt b.isLt i₀ j₀
              have hfin : (⟨b.val, b.isLt⟩ : Fin L) = b := Fin.ext rfl
              rw [hfin] at hd0
              rw [hd0, zero_mul]
            · rw [(multiBitFunctional_matMulBit i₀ j₀ h2b (i₀, j₀) b.val).2.1 hgt, mul_zero]
          · rw [(multiBitFunctional_matMulBit i₀ j₀ h2b ij b.val).1 hij, mul_zero]
        · intro habs; exact (habs (Finset.mem_univ _)).elim
    funext ⟨⟨i₀, j₀⟩, b⟩
    exact sub_eq_zero.mp (hd_zero_all b.val b.isLt i₀ j₀)
  have hcard := Fintype.card_le_of_injective φ hφ_inj
  dsimp [Idx] at hcard
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin] at hcard
  have hpow : 2 ^ (n ^ 2 * L) ≤ 2 ^ G.length := by
    have heq_exp : n * n * L = n ^ 2 * L := by ring
    simpa [heq_exp] using hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow

private lemma matMulBitFunc_in_final_span {n W t : ℕ} (hn : 0 < n) (hNW : 2 * (n + 1) ≤ 2 ^ W)
    (P : List StdInstr)
    (M_fin : (MatMulVar n n n → ZMod 2) → (Int → BitVec W))
    (V_fin : (MatMulVar n n n → ZMod 2) → Bool)
    (G' : List ((MatMulVar n n n → ZMod 2) → ZMod 2))
    (hM' : MemInAffineGenSpan G' M_fin)
    (hex_fin : ∀ z : MatMulVar n n n → ZMod 2,
      execStd P t 0 (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) =
        some (V_fin z, M_fin z))
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t) :
    n ^ 2 * (Nat.log2 n + 1) ≤ G'.length := by
  have h2_log : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hL_le_W : Nat.log2 n + 1 ≤ W := by
    have hpow : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ W := by
      calc
        2 ^ (Nat.log2 n + 1) = 2 * 2 ^ Nat.log2 n := by rw [pow_succ']
        _ ≤ 2 * (n + 1) := by omega
        _ ≤ 2 ^ W := hNW
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
  apply multiBit_gen_length_ge hn G'
  intro ⟨i, j⟩ b
  let outAddr : Int := ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)
  have hfn_eq :
      (fun z : MatMulVar n n n → ZMod 2 => boolToZMod2 ((M_fin z outAddr).getLsbD b.val)) =
        matMulBitFunc n (i, j) b.val := by
    funext z
    rcases zmod2VarToIntMats_zero_or_one z with ⟨hAz, hBz⟩
    rcases hsol _ _ hAz hBz with ⟨verdict, m_f, hex_z, _, hout_z⟩
    have hmf_eq : M_fin z = m_f :=
      (Prod.mk.inj (Option.some.inj ((hex_fin z).symm.trans hex_z))).2
    rw [hmf_eq]
    have hlen_in : (IntMatMulProblem.input (zmod2VarToIntMats z)).length = 2 * n * n := by
      dsimp [IntMatMulProblem, zmod2VarToIntMats]
      rw [List.length_append, length_rowByRow_w5, length_rowByRow_w5]; ring
    have hout_ij := hout_z i j
    rw [hlen_in] at hout_ij
    dsimp only at hout_ij
    let s_nat : ℕ :=
      ∑ k : Fin n,
        (if z (.inl (i, k)) = 0 then 0 else 1) *
          (if z (.inr (k, j)) = 0 then 0 else 1)
    have hs_cast : ((s_nat : ℕ) : Int) =
        ∑ k : Fin n, (zmod2VarToIntMats z).1 i k * (zmod2VarToIntMats z).2 k j := by
      dsimp [s_nat, zmod2VarToIntMats]
      push_cast
      refine Finset.sum_congr rfl fun k _ => ?_
      split_ifs <;> rfl
    have hs_le_n : s_nat ≤ n := by
      calc
        s_nat ≤ ∑ _k : Fin n, 1 := by
          refine Finset.sum_le_sum fun k _ => ?_
          split_ifs <;> omega
        _ = n := by simp
    have hbv_toInt : (BitVec.ofNat W s_nat).toInt = ((s_nat : ℕ) : Int) := by
      rw [← BitVec.ofInt_natCast W s_nat]
      apply toInt_ofInt_of_two_mul_le
      rw [Int.natAbs_natCast]
      exact (by omega : 2 * (s_nat + 1) ≤ 2 * (n + 1)).trans hNW
    have hcell_eq : m_f outAddr = BitVec.ofNat W s_nat :=
      BitVec.eq_of_toInt_eq (by rw [hout_ij, ← hs_cast, hbv_toInt])
    rw [hcell_eq, BitVec.getLsbD_ofNat]
    have hbw : b.val < W := lt_of_lt_of_le b.isLt hL_le_W
    simp [hbw, matMulBitFunc, s_nat]
  rw [← hfn_eq]
  exact hM' outAddr b.val

/-- **Unrestricted-`Θ(n²)`-Workspace Multi-Bit `𝔽₂`-Dimension Word-Operation Lower Bound for the
Complete `StdInstr` ISA (Including `udiv`, `mul`, `shl`, `shr`, `load`, `store`, `bltz`)**:
On completely unrestricted `Int → BitVec W` memory (arbitrary workspace and rewritable outputs) at
every word length `W` with `2 * (n + 1) ≤ 2 ^ W`, if **any** `P : List StdInstr` (including `.udiv`
and `.mul`) solves `{0, 1}` `n × n` `IntMatMulProblem` in `t` steps along an input-independent
control, memory-address, and shift-offset trace `tr : List FullStdTraceEvent`, then:
1. `n ^ 2 + 1 ≤ t` (universal output-writing step lower bound), and
2. `n ^ 2 * (Nat.log2 n + 1) ≤ W * tr.countP FullStdTraceEvent.isNonlinearWordOp`
   (where `{one, const, bitXor, shl, shr, load, store, bltz}` have cost `0` and each
   `{add, sub, mul, udiv, bitAnd, bitOr}` instruction contributes at most `W` output bits — forcing
   `Ω(n²)` nonlinear word operations at `W = Θ(log n)` and `Ω(n^{2 - γ})` at `W = Θ(n^γ log n)`). -/
theorem obliviousControl_fullStd_multiBit_wordOps_lower {n W t : ℕ}
    (hNW : 2 * (n + 1) ≤ 2 ^ W)
    (P : List StdInstr) (tr : List FullStdTraceEvent)
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t ∧
        execFullStdTrace P t 0 (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) =
          some tr) :
    n ^ 2 + 1 ≤ t ∧
    n ^ 2 * (Nat.log2 n + 1) ≤ W * tr.countP FullStdTraceEvent.isNonlinearWordOp := by
  have ht_ge : n ^ 2 + 1 ≤ t :=
    intMatMul_solvedByStd_steps_ge_sq P (fun A B hA hB => (hsol A B hA hB).1)
  refine ⟨ht_ge, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hW1 : 1 ≤ W := by
      rcases W with _ | W'
      · omega
      · omega
    have hex_all : ∀ z : MatMulVar n n n → ZMod 2,
        ∃ (v : Bool) (m_f : Int → BitVec W),
          execStd P t 0
              (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) =
            some (v, m_f) ∧
          execFullStdTrace P t 0
              (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) =
            some tr := by
      intro z
      rcases zmod2VarToIntMats_zero_or_one z with ⟨hA, hB⟩
      rcases hsol _ _ hA hB with ⟨⟨v, m_f, hex, _, _⟩, htr⟩
      exact ⟨v, m_f, hex, htr⟩
    choose V_fin M_fin hVM using hex_all
    obtain ⟨G', hlen, hM'⟩ :=
      memInAffineGenSpan_of_fullStdTrace P t 0 tr
        (fun z => loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z)))
        M_fin V_fin [] (memInAffineGenSpan_init hW1) hVM
    have hge := matMulBitFunc_in_final_span hn hNW P M_fin V_fin G' hM'
      (fun z => (hVM z).1) (fun A B hA hB => (hsol A B hA hB).1)
    simpa using hge.trans hlen

/-- Pure control-and-address trace event for the complete `StdInstr` Word RAM **without** recording
shift offsets, so shift amounts `(m k).toNat` in `.shl` and `.shr` may depend arbitrarily on input
values while only control flow (`bltz`) and effective memory addresses (`load`/`store`) are fixed. -/
inductive ControlAddrStdEvent : Type
  | one (dst : Int)
  | constVal (dst : Int) (c : ℕ)
  | addSub (dst j k : Int)
  | bitXor (dst j k : Int)
  | move (dst src : Int)
  | branch (nextPc : ℕ)
  | nonXorWord (dst : Int)
  deriving DecidableEq, Repr

/-- `true` on `{add, sub, mul, udiv, bitAnd, bitOr, shl, shr}`, `false` on `{one, const, bitXor,
load, store, bltz}`. -/
def ControlAddrStdEvent.isNonXorWord : ControlAddrStdEvent → Bool
  | .addSub _ _ _ | .nonXorWord _ => true
  | _ => false

/-- `true` strictly on `{mul, udiv, bitAnd, bitOr, shl, shr}`, `false` on `{one, const, add, sub,
bitXor, load, store, bltz}` (every `false` instruction preserves `𝔽₂`-affineness of the least
significant bit at every word length `W ≥ 1`). -/
def ControlAddrStdEvent.isNonAffineLsb : ControlAddrStdEvent → Bool
  | .nonXorWord _ => true
  | _ => false

/-- Extract the pure control-and-address trace of `execStd P t pc m` (allowing arbitrary
input-dependent shift amounts in `.shl`/`.shr`). -/
def execControlAddrStdTrace {W : ℕ} (P : List StdInstr) :
    (t pc : ℕ) → (m : Int → BitVec W) → Option (List ControlAddrStdEvent)
  | 0, _, _ => none
  | t + 1, pc, m =>
    let step (ev : ControlAddrStdEvent) (i : Int) (v : BitVec W) :=
      (execControlAddrStdTrace P t (pc + 1) (fun x => if x = i then v else m x)).map (ev :: ·)
    match P.getD pc .reject with
    | .one i => step (.one i) i 1
    | .const i c => step (.constVal i c) i (BitVec.ofNat W c)
    | .add i j k => step (.addSub i j k) i (m j + m k)
    | .sub i j k => step (.addSub i j k) i (m j - m k)
    | .mul i j k => step (.nonXorWord i) i (m j * m k)
    | .udiv i j k =>
        step (.nonXorWord i) i (BitVec.ofNat W ((m j).toNat / (m k).toNat))
    | .bitAnd i j k => step (.nonXorWord i) i (m j &&& m k)
    | .bitOr i j k => step (.nonXorWord i) i (m j ||| m k)
    | .bitXor i j k => step (.bitXor i j k) i (m j ^^^ m k)
    | .shl i j k => step (.nonXorWord i) i (m j <<< (m k).toNat)
    | .shr i j k => step (.nonXorWord i) i (m j >>> (m k).toNat)
    | .load i j => step (.move i (m j).toInt) i (m (m j).toInt)
    | .store i j => step (.move (m i).toInt j) (m i).toInt (m j)
    | .bltz i l =>
        let nextPc := if (m i).toInt < 0 then l else pc + 1
        (execControlAddrStdTrace P t nextPc m).map (.branch nextPc :: ·)
    | .accept => some []
    | .reject => some []

private lemma memInAffineGenSpan_of_controlAddrStdTrace {W : ℕ} {I : Type} [Fintype I]
    (P : List StdInstr) :
    ∀ (t pc : ℕ) (tr : List ControlAddrStdEvent)
      (M_fam M_fin : (I → ZMod 2) → (Int → BitVec W))
      (V_fin : (I → ZMod 2) → Bool)
      (G : List ((I → ZMod 2) → ZMod 2)),
      MemInAffineGenSpan G M_fam →
      (∀ z : I → ZMod 2,
        execStd P t pc (M_fam z) = some (V_fin z, M_fin z) ∧
        execControlAddrStdTrace P t pc (M_fam z) = some tr) →
      ∃ G' : List ((I → ZMod 2) → ZMod 2),
        G'.length ≤ G.length + W * tr.countP ControlAddrStdEvent.isNonXorWord ∧
        MemInAffineGenSpan G' M_fin := by
  intro t
  induction t with
  | zero =>
    intro _ _ _ _ _ _ _ h
    have h0 := (h (fun _ => 0)).1
    simp [execStd] at h0
  | succ t ih =>
    intro pc tr M_fam M_fin V_fin G hM h
    have hz0 := (h (fun _ => 0)).2
    cases hpc : P.getD pc .reject
    case accept =>
      simp only [execControlAddrStdTrace, hpc] at hz0
      injection hz0 with htr_eq; subst htr_eq
      have hm_eq : M_fin = M_fam := by
        funext z
        have hex := (h z).1
        simp only [execStd, hpc] at hex
        exact (Prod.mk.inj (Option.some.inj hex)).2.symm
      subst hm_eq
      exact ⟨G, by simp, hM⟩
    case reject =>
      simp only [execControlAddrStdTrace, hpc] at hz0
      injection hz0 with htr_eq; subst htr_eq
      have hm_eq : M_fin = M_fam := by
        funext z
        have hex := (h z).1
        simp only [execStd, hpc] at hex
        exact (Prod.mk.inj (Option.some.inj hex)).2.symm
      subst hm_eq
      exact ⟨G, by simp, hM⟩
    case one dst =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then 1 else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_constUpdate hM dst 1)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonXorWord] using hlen, hM'⟩
    case const dst c =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then BitVec.ofNat W c else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_constUpdate hM dst (BitVec.ofNat W c))
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonXorWord] using hlen, hM'⟩
    case bitXor dst j k =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z j ^^^ M_fam z k else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_xorUpdate hM dst j k)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonXorWord] using hlen, hM'⟩
    case load dst j =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let src₀ : Int := (M_fam (fun _ => 0) j).toInt
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z src₀ else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_moveUpdate hM dst src₀)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have haddr : (M_fam z j).toInt = src₀ := by
            injection hhd with _ hs
          rw [haddr] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonXorWord] using hlen, hM'⟩
    case store i j =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let dst₀ : Int := (M_fam (fun _ => 0) i).toInt
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst₀ then M_fam z j else M_fam z x) M_fin V_fin G
        (memInAffineGenSpan_moveUpdate hM dst₀ j)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have haddr : (M_fam z i).toInt = dst₀ := by
            injection hhd with hd _
          rw [haddr] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonXorWord] using hlen, hM'⟩
    case bltz i l =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let nextPc₀ : ℕ := if (M_fam (fun _ => 0) i).toInt < 0 then l else pc + 1
      obtain ⟨G', hlen, hM'⟩ := ih nextPc₀ tr' M_fam M_fin V_fin G hM
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have hpc_eq : (if (M_fam z i).toInt < 0 then l else pc + 1) = nextPc₀ := by
            injection hhd
          rw [hpc_eq] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonXorWord] using hlen, hM'⟩
    all_goals
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr' _ M_fin V_fin
        (prependBitsAux _ W G)
        (memInAffineGenSpan_wordUpdate hM _ _)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      rw [length_prependBitsAux] at hlen
      exact ⟨G', by simp only [List.countP_cons, ControlAddrStdEvent.isNonXorWord,
        ↓reduceIte, Nat.mul_add, mul_one]; omega, hM'⟩

/-- **Pure Control-and-Address-Oblivious Multi-Bit `𝔽₂`-Dimension Lower Bound (Allowing Arbitrary
Input-Dependent Shift Amounts and `udiv` on Unrestricted `Int → BitVec W` Memory)**:
Whenever `2 * (n + 1) ≤ 2 ^ W`, if `P : List StdInstr` solves `{0, 1}` `n × n` `IntMatMulProblem`
in `t` steps along an input-independent control-and-address trace `tr : List ControlAddrStdEvent`
(even when `.shl`/`.shr` shift amounts depend arbitrarily on input values!), then:
1. `n ^ 2 + 1 ≤ t`, and
2. `n ^ 2 * (Nat.log2 n + 1) ≤ W * tr.countP ControlAddrStdEvent.isNonXorWord`
   (charging `0` to `{one, const, bitXor, load, store, bltz}` and `W` to
   `{add, sub, mul, udiv, bitAnd, bitOr, shl, shr}`). -/
theorem obliviousControlAddr_fullStd_multiBit_wordOps_lower {n W t : ℕ}
    (hNW : 2 * (n + 1) ≤ 2 ^ W)
    (P : List StdInstr) (tr : List ControlAddrStdEvent)
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t ∧
        execControlAddrStdTrace P t 0
          (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) = some tr) :
    n ^ 2 + 1 ≤ t ∧
    n ^ 2 * (Nat.log2 n + 1) ≤ W * tr.countP ControlAddrStdEvent.isNonXorWord := by
  have ht_ge : n ^ 2 + 1 ≤ t :=
    intMatMul_solvedByStd_steps_ge_sq P (fun A B hA hB => (hsol A B hA hB).1)
  refine ⟨ht_ge, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hW1 : 1 ≤ W := by
      rcases W with _ | W'
      · omega
      · omega
    have hex_all : ∀ z : MatMulVar n n n → ZMod 2,
        ∃ (v : Bool) (m_f : Int → BitVec W),
          execStd P t 0
              (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) =
            some (v, m_f) ∧
          execControlAddrStdTrace P t 0
              (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) =
            some tr := by
      intro z
      rcases zmod2VarToIntMats_zero_or_one z with ⟨hA, hB⟩
      rcases hsol _ _ hA hB with ⟨⟨v, m_f, hex, _, _⟩, htr⟩
      exact ⟨v, m_f, hex, htr⟩
    choose V_fin M_fin hVM using hex_all
    obtain ⟨G', hlen, hM'⟩ :=
      memInAffineGenSpan_of_controlAddrStdTrace P t 0 tr
        (fun z => loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z)))
        M_fin V_fin [] (memInAffineGenSpan_init hW1) hVM
    have hge := matMulBitFunc_in_final_span hn hNW P M_fin V_fin G' hM'
      (fun z => (hVM z).1) (fun A B hA hB => (hsol A B hA hB).1)
    simpa using hge.trans hlen

/-- Project a `FullStdTraceEvent` to its pure control-and-address `ControlAddrStdEvent`. -/
def FullStdTraceEvent.toControlAddr : FullStdTraceEvent → ControlAddrStdEvent
  | .one dst => .one dst
  | .constVal dst c => .constVal dst c
  | .add dst j k | .sub dst j k => .addSub dst j k
  | .bitXor dst j k => .bitXor dst j k
  | .move dst src => .move dst src
  | .branch nextPc => .branch nextPc
  | .mul dst _ _ | .udiv dst _ _
  | .bitAnd dst _ _ | .bitOr dst _ _ | .shlConst dst _ _ | .shrConst dst _ _ => .nonXorWord dst

theorem execControlAddrStdTrace_of_execFullStdTrace {W : ℕ} (P : List StdInstr) :
    ∀ (t pc : ℕ) (m : Int → BitVec W) {tr : List FullStdTraceEvent},
      execFullStdTrace P t pc m = some tr →
      execControlAddrStdTrace P t pc m = some (tr.map FullStdTraceEvent.toControlAddr)
  | 0, _, _, _, h => by simp [execFullStdTrace] at h
  | t + 1, pc, m, tr, h => by
    simp only [execFullStdTrace, execControlAddrStdTrace] at h ⊢
    cases hpc : P.getD pc .reject <;> simp only [hpc, Option.map_eq_some_iff] at h ⊢
    case accept => injection h with heq; subst heq; rfl
    case reject => injection h with heq; subst heq; rfl
    all_goals
      rcases h with ⟨tr', htr', rfl⟩
      exact ⟨tr'.map FullStdTraceEvent.toControlAddr,
        execControlAddrStdTrace_of_execFullStdTrace P t _ _ htr', rfl⟩

private def MemLsbInAffineGenSpan {W : ℕ} {I : Type} [Fintype I]
    (G : List ((I → ZMod 2) → ZMod 2))
    (M_fam : (I → ZMod 2) → (Int → BitVec W)) : Prop :=
  ∀ a : Int, InAffineGenSpan G (fun z => lsbZMod2 (M_fam z a))

private lemma memLsbInAffineGenSpan_init {W n : ℕ} (hW : 1 ≤ W) :
    MemLsbInAffineGenSpan ([] : List ((MatMulVar n n n → ZMod 2) → ZMod 2))
      (fun z => loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) := by
  intro a
  have h0 := memInAffineGenSpan_init (n := n) hW a 0
  simpa only [boolToZMod2_getLsbD_zero] using h0

private lemma memLsbInAffineGenSpan_constUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemLsbInAffineGenSpan G M_fam) (dst : Int) (bv : BitVec W) :
    MemLsbInAffineGenSpan G (fun z x => if x = dst then bv else M_fam z x) := by
  intro a
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte]; exact inAffineGenSpan_const G _
  · simp only [ha, ↓reduceIte]; exact hM a

private lemma memLsbInAffineGenSpan_addUpdate {W : ℕ} {I : Type} [Fintype I] (hW : 1 ≤ W)
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemLsbInAffineGenSpan G M_fam) (dst j k : Int) :
    MemLsbInAffineGenSpan G
      (fun z x => if x = dst then M_fam z j + M_fam z k else M_fam z x) := by
  intro a
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte, lsbZMod2_add hW]
    exact inAffineGenSpan_add (hM j) (hM k)
  · simp only [ha, ↓reduceIte]; exact hM a

private lemma memLsbInAffineGenSpan_subUpdate {W : ℕ} {I : Type} [Fintype I] (hW : 1 ≤ W)
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemLsbInAffineGenSpan G M_fam) (dst j k : Int) :
    MemLsbInAffineGenSpan G
      (fun z x => if x = dst then M_fam z j - M_fam z k else M_fam z x) := by
  intro a
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte, lsbZMod2_sub hW]
    exact inAffineGenSpan_add (hM j) (hM k)
  · simp only [ha, ↓reduceIte]; exact hM a

private lemma memLsbInAffineGenSpan_xorUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemLsbInAffineGenSpan G M_fam) (dst j k : Int) :
    MemLsbInAffineGenSpan G
      (fun z x => if x = dst then M_fam z j ^^^ M_fam z k else M_fam z x) := by
  intro a
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte, lsbZMod2_xor]
    exact inAffineGenSpan_add (hM j) (hM k)
  · simp only [ha, ↓reduceIte]; exact hM a

private lemma memLsbInAffineGenSpan_moveUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemLsbInAffineGenSpan G M_fam) (dst src : Int) :
    MemLsbInAffineGenSpan G
      (fun z x => if x = dst then M_fam z src else M_fam z x) := by
  intro a
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte]; exact hM src
  · simp only [ha, ↓reduceIte]; exact hM a

private lemma memLsbInAffineGenSpan_singleGenUpdate {W : ℕ} {I : Type} [Fintype I]
    {G : List ((I → ZMod 2) → ZMod 2)}
    {M_fam : (I → ZMod 2) → (Int → BitVec W)}
    (hM : MemLsbInAffineGenSpan G M_fam)
    (dst : Int) (v_word : (I → ZMod 2) → BitVec W) :
    MemLsbInAffineGenSpan ((fun z => lsbZMod2 (v_word z)) :: G)
      (fun z x => if x = dst then v_word z else M_fam z x) := by
  intro a
  by_cases ha : a = dst
  · simp only [ha, ↓reduceIte]; exact inAffineGenSpan_head _ G
  · simp only [ha, ↓reduceIte]; exact inAffineGenSpan_cons _ (hM a)

private lemma memLsbInAffineGenSpan_of_controlAddrStdTrace {W : ℕ} {I : Type} [Fintype I]
    (hW : 1 ≤ W) (P : List StdInstr) :
    ∀ (t pc : ℕ) (tr : List ControlAddrStdEvent)
      (M_fam M_fin : (I → ZMod 2) → (Int → BitVec W))
      (V_fin : (I → ZMod 2) → Bool)
      (G : List ((I → ZMod 2) → ZMod 2)),
      MemLsbInAffineGenSpan G M_fam →
      (∀ z : I → ZMod 2,
        execStd P t pc (M_fam z) = some (V_fin z, M_fin z) ∧
        execControlAddrStdTrace P t pc (M_fam z) = some tr) →
      ∃ G' : List ((I → ZMod 2) → ZMod 2),
        G'.length ≤ G.length + tr.countP ControlAddrStdEvent.isNonAffineLsb ∧
        MemLsbInAffineGenSpan G' M_fin := by
  intro t
  induction t with
  | zero =>
    intro _ _ _ _ _ _ _ h
    have h0 := (h (fun _ => 0)).1
    simp [execStd] at h0
  | succ t ih =>
    intro pc tr M_fam M_fin V_fin G hM h
    have hz0 := (h (fun _ => 0)).2
    cases hpc : P.getD pc .reject
    case accept =>
      simp only [execControlAddrStdTrace, hpc] at hz0
      injection hz0 with htr_eq; subst htr_eq
      have hm_eq : M_fin = M_fam := by
        funext z
        have hex := (h z).1
        simp only [execStd, hpc] at hex
        exact (Prod.mk.inj (Option.some.inj hex)).2.symm
      subst hm_eq
      exact ⟨G, by simp, hM⟩
    case reject =>
      simp only [execControlAddrStdTrace, hpc] at hz0
      injection hz0 with htr_eq; subst htr_eq
      have hm_eq : M_fin = M_fam := by
        funext z
        have hex := (h z).1
        simp only [execStd, hpc] at hex
        exact (Prod.mk.inj (Option.some.inj hex)).2.symm
      subst hm_eq
      exact ⟨G, by simp, hM⟩
    case one dst =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then 1 else M_fam z x) M_fin V_fin G
        (memLsbInAffineGenSpan_constUpdate hM dst 1)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonAffineLsb] using hlen, hM'⟩
    case const dst c =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then BitVec.ofNat W c else M_fam z x) M_fin V_fin G
        (memLsbInAffineGenSpan_constUpdate hM dst (BitVec.ofNat W c))
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonAffineLsb] using hlen, hM'⟩
    case add dst j k =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z j + M_fam z k else M_fam z x) M_fin V_fin G
        (memLsbInAffineGenSpan_addUpdate hW hM dst j k)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonAffineLsb] using hlen, hM'⟩
    case sub dst j k =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z j - M_fam z k else M_fam z x) M_fin V_fin G
        (memLsbInAffineGenSpan_subUpdate hW hM dst j k)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonAffineLsb] using hlen, hM'⟩
    case bitXor dst j k =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z j ^^^ M_fam z k else M_fam z x) M_fin V_fin G
        (memLsbInAffineGenSpan_xorUpdate hM dst j k)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonAffineLsb] using hlen, hM'⟩
    case load dst j =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let src₀ : Int := (M_fam (fun _ => 0) j).toInt
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst then M_fam z src₀ else M_fam z x) M_fin V_fin G
        (memLsbInAffineGenSpan_moveUpdate hM dst src₀)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have haddr : (M_fam z j).toInt = src₀ := by
            injection hhd with _ hs
          rw [haddr] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonAffineLsb] using hlen, hM'⟩
    case store i j =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let dst₀ : Int := (M_fam (fun _ => 0) i).toInt
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr'
        (fun z x => if x = dst₀ then M_fam z j else M_fam z x) M_fin V_fin G
        (memLsbInAffineGenSpan_moveUpdate hM dst₀ j)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have haddr : (M_fam z i).toInt = dst₀ := by
            injection hhd with hd _
          rw [haddr] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonAffineLsb] using hlen, hM'⟩
    case bltz i l =>
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      let nextPc₀ : ℕ := if (M_fam (fun _ => 0) i).toInt < 0 then l else pc + 1
      obtain ⟨G', hlen, hM'⟩ := ih nextPc₀ tr' M_fam M_fin V_fin G hM
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with hhd htl; subst htl
          have hpc_eq : (if (M_fam z i).toInt < 0 then l else pc + 1) = nextPc₀ := by
            injection hhd
          rw [hpc_eq] at hex htr₂
          exact ⟨hex, htr₂⟩)
      exact ⟨G', by simpa [ControlAddrStdEvent.isNonAffineLsb] using hlen, hM'⟩
    all_goals
      simp only [execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hz0
      rcases hz0 with ⟨tr', _, rfl⟩
      obtain ⟨G', hlen, hM'⟩ := ih (pc + 1) tr' _ M_fin V_fin
        ((fun z => lsbZMod2 _) :: G)
        (memLsbInAffineGenSpan_singleGenUpdate hM _ _)
        (fun z => by
          rcases h z with ⟨hex, htr⟩
          simp only [execStd, execControlAddrStdTrace, hpc, Option.map_eq_some_iff] at hex htr
          rcases htr with ⟨tr₂, htr₂, heq⟩
          injection heq with _ htl; subst htl
          exact ⟨hex, htr₂⟩)
      simp only [List.length_cons, List.countP_cons, ControlAddrStdEvent.isNonAffineLsb,
        ↓reduceIte] at hlen ⊢
      exact ⟨G', by omega, hM'⟩

/-- **Word-Length-Independent `n²` Dynamic-Shift & Non-2-Adic-Affine Word-Operation Lower Bound
(With `add` and `sub` Completely Free at Every Word Length `W ≥ 1`)**:
At **every** word length `W ≥ 1` (with no upper or overflow restriction on `W`), if **any**
`P : List StdInstr` (including `udiv`, `mul`, and arbitrary input-dependent `.shl`/`.shr` shift
amounts) solves `{0, 1}` `n × n` `IntMatMulProblem` on unrestricted `Int → BitVec W` memory in `t`
steps along an input-independent control-and-address trace `tr : List ControlAddrStdEvent`, then:
1. `n ^ 2 + 1 ≤ t`, and
2. `n ^ 2 ≤ tr.countP ControlAddrStdEvent.isNonAffineLsb`
   (where `{one, const, add, sub, bitXor, load, store, bltz}` are all charged **`0`** and each
   `{mul, udiv, bitAnd, bitOr, shl, shr}` instruction is charged **`1`**, independent of `W`). -/
theorem obliviousControlAddr_fullStd_lsb_wordOps_lower {n W t : ℕ}
    (hW : 1 ≤ W)
    (P : List StdInstr) (tr : List ControlAddrStdEvent)
    (hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t ∧
        execControlAddrStdTrace P t 0
          (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) = some tr) :
    n ^ 2 + 1 ≤ t ∧
    n ^ 2 ≤ tr.countP ControlAddrStdEvent.isNonAffineLsb := by
  have ht_ge : n ^ 2 + 1 ≤ t :=
    intMatMul_solvedByStd_steps_ge_sq P (fun A B hA hB => (hsol A B hA hB).1)
  refine ⟨ht_ge, ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hex_all : ∀ z : MatMulVar n n n → ZMod 2,
        ∃ (v : Bool) (m_f : Int → BitVec W),
          execStd P t 0
              (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) =
            some (v, m_f) ∧
          execControlAddrStdTrace P t 0
              (loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z))) =
            some tr := by
      intro z
      rcases zmod2VarToIntMats_zero_or_one z with ⟨hA, hB⟩
      rcases hsol _ _ hA hB with ⟨⟨v, m_f, hex, _, _⟩, htr⟩
      exact ⟨v, m_f, hex, htr⟩
    choose V_fin M_fin hVM using hex_all
    obtain ⟨G', hlen, hM'⟩ :=
      memLsbInAffineGenSpan_of_controlAddrStdTrace hW P t 0 tr
        (fun z => loadWords W ((n : Int) :: IntMatMulProblem.input (zmod2VarToIntMats z)))
        M_fin V_fin [] (memLsbInAffineGenSpan_init hW) hVM
    have hout_span : ∀ ij : Fin n × Fin n,
        InAffineGenSpan G' (fun z => ∑ k : Fin n, z (.inl (ij.1, k)) * z (.inr (k, ij.2))) := by
      intro ⟨i, j⟩
      let outAddr : Int := ((1 + 2 * n * n + (i.1 * n + j.1) : ℕ) : Int)
      have hfn_eq :
          (fun z : MatMulVar n n n → ZMod 2 => lsbZMod2 (M_fin z outAddr)) =
            (fun z => ∑ k : Fin n, z (.inl (i, k)) * z (.inr (k, j))) := by
        funext z
        rcases zmod2VarToIntMats_zero_or_one z with ⟨hAz, hBz⟩
        rcases hsol _ _ hAz hBz with ⟨⟨verdict, m_f, hex_z, _, hout_z⟩, _⟩
        have hmf_eq : M_fin z = m_f :=
          (Prod.mk.inj (Option.some.inj (((hVM z).1).symm.trans hex_z))).2
        rw [hmf_eq, ← lsbZMod2_eq_toInt_cast hW]
        have hlen_in : (IntMatMulProblem.input (zmod2VarToIntMats z)).length = 2 * n * n := by
          dsimp [IntMatMulProblem, zmod2VarToIntMats]
          rw [List.length_append, length_rowByRow_w5, length_rowByRow_w5]; ring
        have hout_ij := hout_z i j
        rw [hlen_in] at hout_ij
        dsimp only at hout_ij
        rw [hout_ij]
        dsimp [zmod2VarToIntMats]
        push_cast
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 : (if z (.inl (i, k)) = 0 then (0 : ZMod 2) else 1) = z (.inl (i, k)) := by
          rcases z (.inl (i, k)) with ⟨_ | _ | v, hv⟩
          · rfl
          · rfl
          · cases Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))
        have h2 : (if z (.inr (k, j)) = 0 then (0 : ZMod 2) else 1) = z (.inr (k, j)) := by
          rcases z (.inr (k, j)) with ⟨_ | _ | v, hv⟩
          · rfl
          · rfl
          · cases Nat.not_lt_zero _ (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ hv))
        rw [h1, h2]
      rw [← hfn_eq]
      exact hM' outAddr
    choose c0 cin cg hcg using hout_span
    let k0 : Fin n := ⟨0, hn⟩
    let jet (f : (MatMulVar n n n → ZMod 2) → ZMod 2) (i j : Fin n) : ZMod 2 :=
      f (fun v => if v = .inl (i, k0) ∨ v = .inr (k0, j) then 1 else 0) +
      f (fun v => if v = .inl (i, k0) then 1 else 0) +
      f (fun v => if v = .inr (k0, j) then 1 else 0) +
      f (fun _ => 0)
    have hjet_aff : ∀ (a0 : ZMod 2) (ain : MatMulVar n n n → ZMod 2) (i j : Fin n),
        jet (fun z => a0 + ∑ v : MatMulVar n n n, ain v * z v) i j = 0 := by
      intro a0 ain i j
      dsimp only [jet]
      have hlin :
          (∑ v : MatMulVar n n n,
              ain v * (if v = .inl (i, k0) ∨ v = .inr (k0, j) then (1 : ZMod 2) else 0)) +
          (∑ v : MatMulVar n n n,
              ain v * (if v = .inl (i, k0) then (1 : ZMod 2) else 0)) +
          (∑ v : MatMulVar n n n,
              ain v * (if v = .inr (k0, j) then (1 : ZMod 2) else 0)) +
          (∑ v : MatMulVar n n n, ain v * (0 : ZMod 2)) = 0 := by
        simp_rw [add_assoc, ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun v _ => ?_
        by_cases h1 : v = .inl (i, k0) <;> by_cases h2 : v = .inr (k0, j)
        · cases h1.symm.trans h2
        · subst h1
          simp only [true_or, ↓reduceIte, mul_one, mul_zero, add_zero, reduceCtorEq]
          exact CharTwo.add_self_eq_zero _
        · subst h2
          simp only [or_true, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add, reduceCtorEq]
          exact CharTwo.add_self_eq_zero _
        · simp [h1, h2]
      have ha0 : a0 + a0 + a0 + a0 = 0 := by
        have h2 : a0 + a0 = 0 := CharTwo.add_self_eq_zero a0
        calc a0 + a0 + a0 + a0 = (a0 + a0) + (a0 + a0) := by ring
          _ = 0 := by rw [h2, add_zero]
      have hsplit :
          ((a0 + ∑ v, ain v * (if v = .inl (i, k0) ∨ v = .inr (k0, j) then 1 else 0)) +
           (a0 + ∑ v, ain v * (if v = .inl (i, k0) then 1 else 0)) +
           (a0 + ∑ v, ain v * (if v = .inr (k0, j) then 1 else 0)) +
           (a0 + ∑ v, ain v * 0)) =
          (a0 + a0 + a0 + a0) +
            ((∑ v, ain v * (if v = .inl (i, k0) ∨ v = .inr (k0, j) then 1 else 0)) +
             (∑ v, ain v * (if v = .inl (i, k0) then 1 else 0)) +
             (∑ v, ain v * (if v = .inr (k0, j) then 1 else 0)) +
             (∑ v, ain v * 0)) := by ring
      rw [hsplit, ha0, hlin, add_zero]
    have hjet_target : ∀ (ij : Fin n × Fin n) (i j : Fin n),
        jet (fun z => ∑ k : Fin n, z (.inl (ij.1, k)) * z (.inr (k, ij.2))) i j =
          if ij = (i, j) then 1 else 0 := by
      intro ⟨i₁, j₁⟩ i j
      dsimp only [jet]
      have hterm : ∀ k : Fin n,
          ((if (Sum.inl (i₁, k) : MatMulVar n n n) = .inl (i, k0) ∨
              (Sum.inl (i₁, k) : MatMulVar n n n) = .inr (k0, j) then (1 : ZMod 2) else 0) *
            (if (Sum.inr (k, j₁) : MatMulVar n n n) = .inl (i, k0) ∨
              (Sum.inr (k, j₁) : MatMulVar n n n) = .inr (k0, j) then 1 else 0)) =
          if i₁ = i ∧ j₁ = j ∧ k = k0 then 1 else 0 := by
        intro k
        by_cases hi : i₁ = i <;> by_cases hj : j₁ = j <;> by_cases hk : k = k0 <;>
          simp [hi, hj, hk]
      have h0a : (∑ k : Fin n,
          (if (Sum.inl (i₁, k) : MatMulVar n n n) = .inl (i, k0) then (1 : ZMod 2) else 0) *
            (if (Sum.inr (k, j₁) : MatMulVar n n n) = .inl (i, k0) then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      have h0b : (∑ k : Fin n,
          (if (Sum.inl (i₁, k) : MatMulVar n n n) = .inr (k0, j) then (1 : ZMod 2) else 0) *
            (if (Sum.inr (k, j₁) : MatMulVar n n n) = .inr (k0, j) then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp
      have h0c : (∑ _k : Fin n, (0 : ZMod 2) * 0) = 0 := by simp
      rw [h0a, h0b, h0c, add_zero, add_zero, add_zero]
      simp_rw [hterm]
      by_cases hij : (i₁, j₁) = (i, j)
      · injection hij with hi hj; subst hi hj
        rw [Finset.sum_eq_single k0]
        · simp
        · intro k _ hk; simp [hk]
        · intro habs; exact (habs (Finset.mem_univ k0)).elim
      · simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hnot : ¬ (i₁ = i ∧ j₁ = j ∧ k = k0) := fun ⟨hi, hj, _⟩ => hij (Prod.ext hi hj)
        simp [hnot]
    let φ : (Fin n × Fin n → ZMod 2) → (Fin G'.length → ZMod 2) :=
      fun α r => ∑ ij : Fin n × Fin n, α ij * cg ij r
    have hφ_inj : Function.Injective φ := by
      intro α₁ α₂ hφ
      funext ⟨i₀, j₀⟩
      let d : Fin n × Fin n → ZMod 2 := fun ij => α₁ ij - α₂ ij
      have hd_cg : ∀ r : Fin G'.length, (∑ ij : Fin n × Fin n, d ij * cg ij r) = 0 := by
        intro r
        have hr := congrFun hφ r
        dsimp [φ] at hr
        simp_rw [d, sub_mul, Finset.sum_sub_distrib, hr, sub_self]
      have hval : ∀ z : MatMulVar n n n → ZMod 2,
          (∑ ij : Fin n × Fin n, d ij * (∑ k : Fin n, z (.inl (ij.1, k)) * z (.inr (k, ij.2)))) =
            (∑ ij : Fin n × Fin n, d ij * c0 ij) +
              ∑ v : MatMulVar n n n, (∑ ij : Fin n × Fin n, d ij * cin ij v) * z v := by
        intro z
        have h1 :
            (∑ ij : Fin n × Fin n, d ij * (∑ k : Fin n, z (.inl (ij.1, k)) * z (.inr (k, ij.2)))) =
              ∑ ij : Fin n × Fin n,
                (d ij * c0 ij + d ij * (∑ v, cin ij v * z v) +
                  d ij * (∑ r : Fin G'.length, cg ij r * G'.get r z)) := by
          refine Finset.sum_congr rfl fun ij _ => ?_
          have hcg_ij :
              (∑ k : Fin n, z (.inl (ij.1, k)) * z (.inr (k, ij.2))) =
                c0 ij + (∑ v, cin ij v * z v) + ∑ r : Fin G'.length, cg ij r * G'.get r z :=
            hcg ij z
          rw [hcg_ij]; ring
        rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib]
        have hg0 : (∑ ij : Fin n × Fin n, d ij * (∑ r : Fin G'.length, cg ij r * G'.get r z)) = 0 := by
          simp_rw [Finset.mul_sum, ← mul_assoc]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun r _ => ?_
          rw [← Finset.sum_mul, hd_cg r, zero_mul]
        rw [hg0, add_zero]
        congr 1
        simp_rw [Finset.mul_sum, ← mul_assoc]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.sum_mul]
      have hj1 :
          jet (fun z => ∑ ij : Fin n × Fin n,
            d ij * (∑ k : Fin n, z (.inl (ij.1, k)) * z (.inr (k, ij.2)))) i₀ j₀ = d (i₀, j₀) := by
        dsimp only [jet]
        simp_rw [add_assoc, ← Finset.sum_add_distrib, ← mul_add, ← add_assoc]
        have hEach : ∀ ij : Fin n × Fin n,
            d ij * jet (fun z => ∑ k : Fin n, z (.inl (ij.1, k)) * z (.inr (k, ij.2))) i₀ j₀ =
              if ij = (i₀, j₀) then d (i₀, j₀) else 0 := by
          intro ij
          rw [hjet_target ij i₀ j₀]
          split_ifs with h <;> simp [h]
        have hsum_eq :
            (∑ x : Fin n × Fin n,
              d x *
                ((∑ k, (if (Sum.inl (x.1, k) : MatMulVar n n n) = .inl (i₀, k0) ∨
                    (Sum.inl (x.1, k) : MatMulVar n n n) = .inr (k0, j₀) then 1 else 0) *
                  (if (Sum.inr (k, x.2) : MatMulVar n n n) = .inl (i₀, k0) ∨
                    (Sum.inr (k, x.2) : MatMulVar n n n) = .inr (k0, j₀) then 1 else 0)) +
                 (∑ k, (if (Sum.inl (x.1, k) : MatMulVar n n n) = .inl (i₀, k0) then 1 else 0) *
                  (if (Sum.inr (k, x.2) : MatMulVar n n n) = .inl (i₀, k0) then 1 else 0)) +
                 (∑ k, (if (Sum.inl (x.1, k) : MatMulVar n n n) = .inr (k0, j₀) then 1 else 0) *
                  (if (Sum.inr (k, x.2) : MatMulVar n n n) = .inr (k0, j₀) then 1 else 0)) +
                 (∑ _k : Fin n, (0 : ZMod 2) * 0))) =
            ∑ x : Fin n × Fin n, if x = (i₀, j₀) then d (i₀, j₀) else 0 :=
          Finset.sum_congr rfl fun x _ => hEach x
        rw [hsum_eq]; simp
      have hj2 :
          jet (fun z => ∑ ij : Fin n × Fin n,
            d ij * (∑ k : Fin n, z (.inl (ij.1, k)) * z (.inr (k, ij.2)))) i₀ j₀ = 0 := by
        rw [funext hval]
        exact hjet_aff _ _ i₀ j₀
      exact sub_eq_zero.mp (hj1.symm.trans hj2)
    have hcard := Fintype.card_le_of_injective φ hφ_inj
    simp only [Fintype.card_fun, ZMod.card, Fintype.card_prod, Fintype.card_fin] at hcard
    have hpow : 2 ^ (n ^ 2) ≤ 2 ^ G'.length := by
      have heq_exp : n * n = n ^ 2 := by ring
      simpa [heq_exp] using hcard
    have hge : n ^ 2 ≤ G'.length :=
      (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    simpa using hge.trans hlen

/-! ## Section 4: Uniform Fixed-Program Workspace Tightness & Control-Trace Non-Vacuity
(`uniformCubicMatMulProg` & `uniformQuadraticMatMulProg`) -/

/-- Step-budget monotonicity for `execStdWorkspaceFull`. -/
theorem execStdWorkspaceFull_mono (Work : Finset Int) (n : ℕ) {W : ℕ} (P : List StdInstr) :
    ∀ {t t' : ℕ} (_hle : t ≤ t') (pc : ℕ) (m : Int → BitVec W) (written : Finset Int)
      {res : Bool × (Int → BitVec W) × Finset Int},
      execStdWorkspaceFull Work n P t pc m written = some res →
      execStdWorkspaceFull Work n P t' pc m written = some res
  | 0, _, _, _, _, _, _, h => by simp [execStdWorkspaceFull] at h
  | _ + 1, 0, hle, _, _, _, _, _ => by omega
  | t + 1, t' + 1, hle, pc, m, written, res, h => by
    have hle' : t ≤ t' := Nat.le_of_succ_le_succ hle
    revert h
    rw [execStdWorkspaceFull, execStdWorkspaceFull]
    cases P.getD pc .reject
    case accept => intro h; exact h
    case reject => intro h; exact h
    all_goals
      intro h
      dsimp only at h ⊢
      cases hs : stepStdWorkspace Work n P pc m written with
      | none => simp [hs] at h
      | some st =>
        rcases st with ⟨pc', m', written'⟩
        simp only [hs] at h ⊢
        exact execStdWorkspaceFull_mono Work n P hle' pc' m' written' h

/-- Step-budget monotonicity for `execControlTrace` on halting `execStd` runs. -/
theorem execControlTrace_mono_of_execStd {W : ℕ} (P : List StdInstr) :
    ∀ {t t' : ℕ} (_hle : t ≤ t') (pc : ℕ) (m : Int → BitVec W)
      {verdict : Bool} {m_f : Int → BitVec W} {tr : List TraceEvent},
      execStd P t pc m = some (verdict, m_f) →
      execControlTrace P t pc m = some tr →
      execControlTrace P t' pc m = some tr
  | 0, _, _, _, _, _, _, _, hex, _ => by simp [execStd] at hex
  | _ + 1, 0, hle, _, _, _, _, _, _, _ => by omega
  | t + 1, t' + 1, hle, pc, m, verdict, m_f, tr, hex, htr => by
    have hle' : t ≤ t' := Nat.le_of_succ_le_succ hle
    simp only [execStd, execControlTrace] at hex htr ⊢
    cases hpc : P.getD pc .reject <;> simp only [hpc] at hex htr ⊢
    case accept => exact htr
    case reject => exact htr
    all_goals
      rcases Option.map_eq_some_iff.mp htr with ⟨tr', htr', rfl⟩
      rw [execControlTrace_mono_of_execStd P hle' _ _ hex htr']
      rfl

/-- Upgrade any `IntMatMulProblem.SolvedByStd` witness directly to `IntMatMulSolvedByStdWorkspace`
once `execStdWorkspaceFull` succeeds (`isSome`). -/
theorem upgrade_solvedByStd_via_workspace_some {Work : Finset Int} {n W t : ℕ}
    {A B : Fin n → Fin n → Int} {P : List StdInstr}
    (hDisj : ∀ a ∈ Work, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false)
    (hSol : IntMatMulProblem.SolvedByStd (n := n) (A, B) P W t)
    (hWs : ∃ (v : Bool) (m_w : Int → BitVec W) (written_f : Finset Int),
      execStdWorkspaceFull Work n P t 0
        (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) ∅ =
        some (v, m_w, written_f)) :
    IntMatMulSolvedByStdWorkspace Work A B P W t := by
  rcases hWs with ⟨v, m_w, written_f, hex_w⟩
  have hex_std := execStdWorkspaceFull_imp_execStd Work n P t 0 _ ∅ hex_w
  rcases hSol with ⟨v', m', hex_std', hv', hout'⟩
  have heq := Option.some.inj (hex_std.symm.trans hex_std')
  rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
  have hv_true : v = true := hv'.mpr trivial
  subst hv_true
  exact ⟨hDisj, m_w, written_f, hex_w, hout'⟩

private lemma isMatMulOutAddr_false_of_le_two_n_sq {n : ℕ} {a : Int}
    (ha : a ≤ ((2 * (n * n) : ℕ) : Int)) :
    isMatMulOutAddr n a = false := by
  unfold isMatMulOutAddr
  simp; omega

private lemma isMatMulOutAddr_false_of_neg {n : ℕ} {a : Int} (ha : a < 0) :
    isMatMulOutAddr n a = false :=
  isMatMulOutAddr_false_of_le_two_n_sq (by omega)

/-- Pure register-only straight-line instruction writing inside `Work` and reading only `< 0`
registers (no `.load`, `.store`, `.bltz`, `.accept`, `.reject`). -/
private def isStaticWorkRegInstr (Work : Finset Int) : StdInstr → Prop
  | .one i | .const i _ => i ∈ Work
  | .add i j k | .sub i j k | .mul i j k | .udiv i j k
  | .bitAnd i j k | .bitOr i j k | .bitXor i j k
  | .shl i j k | .shr i j k => i ∈ Work ∧ j < 0 ∧ k < 0
  | .load _ _ | .store _ _ | .bltz _ _ | .accept | .reject => False

private lemma execStdWorkspaceFull_staticWork_block {W n : ℕ} (Work : Finset Int)
    (P₀ B P₂ : List StdInstr) (hB : ∀ ins ∈ B, isStaticWorkRegInstr Work ins) :
    ∀ (t : ℕ) (m : Int → BitVec W) (written : Finset Int),
      ∃ m' : Int → BitVec W,
        runStraightLine B m = some m' ∧
        execStdWorkspaceFull Work n (P₀ ++ B ++ P₂) (B.length + t) P₀.length m written =
          execStdWorkspaceFull Work n (P₀ ++ B ++ P₂) t (P₀.length + B.length) m' written := by
  induction B generalizing P₀ with
  | nil =>
    intro t m written
    exact ⟨m, rfl, by simp⟩
  | cons ins rest ih =>
    intro t m written
    have hins : isStaticWorkRegInstr Work ins := hB ins List.mem_cons_self
    have hrest : ∀ y ∈ rest, isStaticWorkRegInstr Work y :=
      fun y hy => hB y (List.mem_cons_of_mem _ hy)
    have hlen : (ins :: rest).length + t = (rest.length + t) + 1 := by simp; omega
    have hstep_one : ∃ m₁ : Int → BitVec W,
        stepStraightLine ins m = some m₁ ∧
        execStdWorkspaceFull Work n (P₀ ++ (ins :: rest) ++ P₂)
          ((rest.length + t) + 1) P₀.length m written =
        execStdWorkspaceFull Work n (P₀ ++ (ins :: rest) ++ P₂)
          (rest.length + t) (P₀.length + 1) m₁ written := by
      cases ins with
      | one i =>
        dsimp [isStaticWorkRegInstr] at hins
        refine ⟨_, rfl, ?_⟩
        simp [execStdWorkspaceFull, stepStdWorkspace, writeStdWorkspace, hins]
      | const i c =>
        dsimp [isStaticWorkRegInstr] at hins
        refine ⟨_, rfl, ?_⟩
        simp [execStdWorkspaceFull, stepStdWorkspace, writeStdWorkspace, hins]
      | add i j k | sub i j k | mul i j k | udiv i j k
      | bitAnd i j k | bitOr i j k | bitXor i j k
      | shl i j k | shr i j k =>
        rcases hins with ⟨hiW, hj, hk⟩
        refine ⟨_, rfl, ?_⟩
        simp [execStdWorkspaceFull, stepStdWorkspace, writeStdWorkspace, hiW,
          isMatMulOutAddr_false_of_neg hj, isMatMulOutAddr_false_of_neg hk]
      | load _ _ | store _ _ | bltz _ _ | accept | reject =>
        cases hins
    rcases hstep_one with ⟨m₁, hst₁, hex₁⟩
    obtain ⟨m', hrun_rest, hex_rest⟩ := ih (P₀ ++ [ins]) hrest t m₁ written
    refine ⟨m', ?_, ?_⟩
    · simp only [runStraightLine, hst₁]; exact hrun_rest
    · rw [hlen, hex₁]
      simpa [List.append_assoc, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using hex_rest

private def doesNotWriteReg (r : Int) : StdInstr → Bool
  | .one i | .const i _ | .add i _ _ | .sub i _ _ | .mul i _ _ | .udiv i _ _
  | .bitAnd i _ _ | .bitOr i _ _ | .bitXor i _ _ | .shl i _ _ | .shr i _ _
  | .load i _ => decide (r ≠ i)
  | .store _ _ => false
  | .bltz _ _ | .accept | .reject => true

private lemma runStraightLine_preserves_of_all {W : ℕ} (r : Int) :
    ∀ (B : List StdInstr) (m m' : Int → BitVec W),
      B.all (doesNotWriteReg r) = true →
      runStraightLine B m = some m' →
      m' r = m r
  | [], m, m', _, hrun => by
    simp only [runStraightLine, Option.some.injEq] at hrun
    subst hrun; rfl
  | ins :: rest, m, m', hall, hrun => by
    simp only [List.all_cons, Bool.and_eq_true] at hall
    rcases hall with ⟨hins, hrest⟩
    simp only [runStraightLine] at hrun
    cases hst : stepStraightLine ins m with
    | none => simp [hst] at hrun
    | some m₁ =>
      simp only [hst] at hrun
      have hm₁ : m₁ r = m r := by
        cases ins <;>
          simp only [doesNotWriteReg, decide_eq_true_eq, Bool.false_eq_true] at hins <;>
          simp [stepStraightLine] at hst
        all_goals
          subst hst
          simp [hins]
      exact (runStraightLine_preserves_of_all r rest m₁ m' hrest hrun).trans hm₁

/-- Compositional `countedLoopStd` execution lemma for `execStdWorkspaceFull` (with negative loop
registers `rIdx, rOne, rBound, rCond ∈ Work`). -/
private lemma execStdWorkspaceFull_counted_loop {W n : ℕ} (Work : Finset Int)
    (P₀ body P₂ : List StdInstr)
    (rIdx rOne rBound rCond : Int)
    (_h_ne1 : rCond ≠ rIdx) (_h_ne2 : rCond ≠ rOne) (_h_ne3 : rCond ≠ rBound)
    (_h_ne4 : rIdx ≠ rOne) (h_ne5 : rIdx ≠ rBound)
    (hrIdxW : rIdx ∈ Work) (hrCondW : rCond ∈ Work)
    (hrIdxNeg : rIdx < 0) (hrOneNeg : rOne < 0) (hrBoundNeg : rBound < 0) (hrCondNeg : rCond < 0)
    {N t_body : ℕ} (hN_pos : 0 < N) (hNW : 2 * (N + 1) ≤ 2 ^ W)
    (Inv : ℕ → (Int → BitVec W) → Finset Int → Prop)
    (hBody : ∀ (idx : ℕ) (m : Int → BitVec W) (written : Finset Int),
      idx < N → Inv idx m written →
      ∃ (m_b : Int → BitVec W) (written_b : Finset Int),
        (∀ t_rem : ℕ,
          execStdWorkspaceFull Work n
            (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
            (t_body + t_rem) (P₀.length + 1) m written =
          execStdWorkspaceFull Work n
            (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
            t_rem (P₀.length + 1 + body.length) m_b written_b) ∧
        m_b rIdx = BitVec.ofInt W (idx : Int) ∧
        m_b rOne = BitVec.ofInt W 1 ∧
        m_b rBound = BitVec.ofInt W (N : Int) ∧
        Inv (idx + 1)
          (fun x =>
            if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
            else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
            else m_b x)
          written_b)
    (m_init : Int → BitVec W) (written₀ : Finset Int)
    (hInit_inv : Inv 0 (fun x => if x = rIdx then BitVec.ofInt W 0 else m_init x) written₀) :
    ∃ (m_end : Int → BitVec W) (written_end : Finset Int),
      Inv N m_end written_end ∧
      ∀ t_after : ℕ,
        execStdWorkspaceFull Work n
          (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
          ((1 + N * (t_body + 3)) + t_after) P₀.length m_init written₀ =
        execStdWorkspaceFull Work n
          (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
          t_after (P₀.length + (body.length + 4)) m_end written_end := by
  let L := countedLoopStd rIdx rOne rBound rCond P₀.length body
  let P := P₀ ++ L ++ P₂
  have hget0 : P.getD P₀.length .reject = .sub rIdx rOne rOne := by
    dsimp [P, L, countedLoopStd]; simp [List.append_assoc, List.getD_eq_getElem?_getD]
  have hget_add : P.getD (P₀.length + 1 + body.length) .reject = .add rIdx rIdx rOne := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body) ++
        ([StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound,
          StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen : (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body).length =
        P₀.length + 1 + body.length := by simp; omega
    rw [hsplit, ← hlen]; simp [List.getD_eq_getElem?_getD]
  have hget_sub : P.getD (P₀.length + 1 + body.length + 1) .reject = .sub rCond rIdx rBound := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
          [StdInstr.add rIdx rIdx rOne]) ++
        ([StdInstr.sub rCond rIdx rBound, StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen : (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
        [StdInstr.add rIdx rIdx rOne]).length = P₀.length + 1 + body.length + 1 := by simp; omega
    rw [hsplit, ← hlen]; simp [List.getD_eq_getElem?_getD]
  have hget_bltz : P.getD (P₀.length + 1 + body.length + 2) .reject =
      .bltz rCond (P₀.length + 1) := by
    have hsplit : P =
        (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
          [StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound]) ++
        ([StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen :
        (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
          [StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound]).length =
        P₀.length + 1 + body.length + 2 := by simp; omega
    rw [hsplit, ← hlen]; simp [List.getD_eq_getElem?_getD]
  have hok_idx : isMatMulOutAddr n rIdx = false := isMatMulOutAddr_false_of_neg hrIdxNeg
  have hok_one : isMatMulOutAddr n rOne = false := isMatMulOutAddr_false_of_neg hrOneNeg
  have hok_bnd : isMatMulOutAddr n rBound = false := isMatMulOutAddr_false_of_neg hrBoundNeg
  have hok_cnd : isMatMulOutAddr n rCond = false := isMatMulOutAddr_false_of_neg hrCondNeg
  have hiter : ∀ (rem : ℕ), 1 ≤ rem → rem ≤ N →
      ∀ (m : Int → BitVec W) (written : Finset Int), Inv (N - rem) m written →
      ∃ (m_end : Int → BitVec W) (written_end : Finset Int),
        Inv N m_end written_end ∧
        ∀ t_after : ℕ,
          execStdWorkspaceFull Work n P (rem * (t_body + 3) + t_after) (P₀.length + 1) m written =
            execStdWorkspaceFull Work n P t_after (P₀.length + (body.length + 4))
              m_end written_end := by
    intro rem
    induction rem with
    | zero => intro h1; omega
    | succ rem' ih =>
      intro _ hrem_le m written hinv
      set idx := N - (rem' + 1)
      have hidx_lt : idx < N := by omega
      obtain ⟨m_b, written_b, hrun_b, hb_idx, hb_one, hb_bnd, hinv_next⟩ :=
        hBody idx m written hidx_lt hinv
      let m₁ : Int → BitVec W := fun x => if x = rIdx then m_b rIdx + m_b rOne else m_b x
      let m₂ : Int → BitVec W := fun x => if x = rCond then m₁ rIdx - m₁ rBound else m₁ x
      have hm₂_eq : m₂ = (fun x =>
          if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
          else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
          else m_b x) := by
        funext x; dsimp [m₂, m₁]
        by_cases hc : x = rCond
        · subst hc
          simp only [↓reduceIte, h_ne5.symm]
          rw [hb_idx, hb_one, hb_bnd, ← BitVec.ofInt_add, ← bitvec_ofInt_sub]
        · simp only [hc, ↓reduceIte]
          by_cases hi : x = rIdx
          · subst hi; simp only [↓reduceIte, hb_idx, hb_one, ← BitVec.ofInt_add]
          · simp [hi]
      have hinv₂ : Inv (idx + 1) m₂ written_b := hm₂_eq ▸ hinv_next
      have hcond_toInt : (m₂ rCond).toInt = ((idx + 1 : ℕ) : Int) - (N : Int) := by
        rw [hm₂_eq]; simp only [↓reduceIte]
        apply toInt_ofInt_of_two_mul_le
        have : (((idx + 1 : ℕ) : Int) - (N : Int)).natAbs ≤ N := by omega
        omega
      have hstep_footer : ∀ t_rest : ℕ,
          execStdWorkspaceFull Work n P ((t_body + 3) + t_rest) (P₀.length + 1) m written =
            execStdWorkspaceFull Work n P t_rest
              (if ((idx + 1 : ℕ) : Int) - (N : Int) < 0 then P₀.length + 1
               else P₀.length + (body.length + 4)) m₂ written_b := by
        intro t_rest
        have ht_eq : (t_body + 3) + t_rest = t_body + (t_rest + 1 + 1 + 1) := by omega
        rw [ht_eq]
        change execStdWorkspaceFull Work n
          (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂) _ _ _ _ = _
        rw [hrun_b (t_rest + 1 + 1 + 1)]
        change execStdWorkspaceFull Work n P (t_rest + 1 + 1 + 1)
          (P₀.length + 1 + body.length) m_b written_b = _
        simp only [execStdWorkspaceFull, stepStdWorkspace, hget_add, hok_idx, hok_one,
          Bool.not_false, Bool.and_self, ↓reduceIte, writeStdWorkspace, hrIdxW]
        change execStdWorkspaceFull Work n P (t_rest + 1 + 1)
          (P₀.length + 1 + body.length + 1) m₁ written_b = _
        simp only [execStdWorkspaceFull, stepStdWorkspace, hget_sub, hok_idx, hok_bnd,
          Bool.not_false, Bool.and_self, ↓reduceIte, writeStdWorkspace, hrCondW]
        change execStdWorkspaceFull Work n P (t_rest + 1)
          (P₀.length + 1 + body.length + 2) m₂ written_b = _
        simp only [execStdWorkspaceFull, stepStdWorkspace, hget_bltz, hok_cnd, Bool.not_false,
          ↓reduceIte, hcond_toInt]
        have hpc_end : P₀.length + 1 + body.length + 2 + 1 = P₀.length + (body.length + 4) := by
          omega
        rw [hpc_end]
      rcases Nat.eq_zero_or_pos rem' with rfl | hrem'_pos
      · have hidx_end : idx + 1 = N := by dsimp [idx]; omega
        refine ⟨m₂, written_b, hidx_end ▸ hinv₂, fun t_after => ?_⟩
        rw [Nat.one_mul, hstep_footer t_after, hidx_end, sub_self]; simp
      · have hidx_mid : idx + 1 = N - rem' := by dsimp [idx]; omega
        have hneg : ((idx + 1 : ℕ) : Int) - (N : Int) < 0 := by omega
        obtain ⟨m_end, written_end, hinv_end, hih⟩ :=
          ih hrem'_pos (Nat.le_of_succ_le hrem_le) m₂ written_b (hidx_mid ▸ hinv₂)
        refine ⟨m_end, written_end, hinv_end, fun t_after => ?_⟩
        have ht_split : (rem' + 1) * (t_body + 3) + t_after =
            (t_body + 3) + (rem' * (t_body + 3) + t_after) := by ring
        rw [ht_split, hstep_footer]
        simp only [eq_true hneg, ↓reduceIte]
        exact hih t_after
  let m₀' : Int → BitVec W := fun x => if x = rIdx then m_init rOne - m_init rOne else m_init x
  have hm₀'_eq : m₀' = (fun x => if x = rIdx then BitVec.ofInt W 0 else m_init x) := by
    funext x; dsimp [m₀']; rw [BitVec.sub_self]
  obtain ⟨m_end, written_end, hinv_end, hall⟩ :=
    hiter N hN_pos le_rfl m₀' written₀ (by rw [Nat.sub_self, hm₀'_eq]; exact hInit_inv)
  refine ⟨m_end, written_end, hinv_end, fun t_after => ?_⟩
  have ht_first : (1 + N * (t_body + 3)) + t_after = (N * (t_body + 3) + t_after) + 1 := by
    omega
  change execStdWorkspaceFull Work n P ((1 + N * (t_body + 3)) + t_after)
    P₀.length m_init written₀ = _
  rw [ht_first]
  simp only [execStdWorkspaceFull, stepStdWorkspace, hget0, hok_one, Bool.not_false, Bool.and_self,
    ↓reduceIte, writeStdWorkspace, hrIdxW]
  exact hall t_after

/-- Fixed `15`-register workspace `{-15, …, -1}` used by the uniform `37`-instruction minimal-ISA
matrix multiplier `uniformCubicMatMulProg`. -/
def uniformCubicWorkSet : Finset Int :=
  Finset.Icc (-15 : Int) (-1)

@[simp]
lemma card_uniformCubicWorkSet : uniformCubicWorkSet.card = 15 := by
  decide

private def outWrittenUpTo (n t : ℕ) : Finset Int :=
  (Finset.range t).map
    ⟨fun idx : ℕ => (((1 + 2 * (n * n) + idx : ℕ) : Int)),
     fun a b h => by
       have h0 : 1 + 2 * (n * n) + a = 1 + 2 * (n * n) + b := Int.ofNat.inj h
       omega⟩

private lemma outWrittenUpTo_zero (n : ℕ) : outWrittenUpTo n 0 = ∅ := rfl

private lemma outWrittenUpTo_succ (n t : ℕ) :
    insert (((1 + 2 * (n * n) + t : ℕ) : Int)) (outWrittenUpTo n t) =
      outWrittenUpTo n (t + 1) := by
  dsimp [outWrittenUpTo]
  rw [Finset.range_add_one, Finset.map_insert]
  rfl

private lemma not_mem_outWrittenUpTo (n t : ℕ) :
    (((1 + 2 * (n * n) + t : ℕ) : Int)) ∉ outWrittenUpTo n t := by
  intro hm
  rcases Finset.mem_map.mp hm with ⟨idx, hidx, hEq⟩
  have hlt := Finset.mem_range.mp hidx
  have h0 : 1 + 2 * (n * n) + idx = 1 + 2 * (n * n) + t := Int.ofNat.inj hEq
  omega

/-! ### Joint Workspace + Control-Trace Helpers and Uniform Fixed-Program Tightness -/

private lemma ws_tr_step_one {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i : Int}
    (hget : P.getD pc .reject = .one i) (hiW : i ∈ Work) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1) (fun x => if x = i then 1 else m x) w ∧
    execControlTrace P (t + 1) pc m =
      (execControlTrace P t (pc + 1) (fun x => if x = i then 1 else m x)).map (.one i :: ·) := by
  refine ⟨?_, ?_⟩
  · simp only [execStdWorkspaceFull, stepStdWorkspace, hget, writeStdWorkspace, hiW, ↓reduceIte]
  · rw [execControlTrace, hget]

private lemma ws_tr_step_add {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i j k : Int}
    (hget : P.getD pc .reject = .add i j k) (hiW : i ∈ Work) (hj : j < 0) (hk : k < 0) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1) (fun x => if x = i then m j + m k else m x) w ∧
    execControlTrace P (t + 1) pc m =
      (execControlTrace P t (pc + 1) (fun x => if x = i then m j + m k else m x)).map
        (.xorLike i j k :: ·) := by
  refine ⟨?_, ?_⟩
  · simp only [execStdWorkspaceFull, stepStdWorkspace, hget, isMatMulOutAddr_false_of_neg hj,
      isMatMulOutAddr_false_of_neg hk, Bool.not_false, Bool.and_self, ↓reduceIte,
      writeStdWorkspace, hiW]
  · rw [execControlTrace, hget]

private lemma ws_tr_step_sub {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i j k : Int}
    (hget : P.getD pc .reject = .sub i j k) (hiW : i ∈ Work) (hj : j < 0) (hk : k < 0) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1) (fun x => if x = i then m j - m k else m x) w ∧
    execControlTrace P (t + 1) pc m =
      (execControlTrace P t (pc + 1) (fun x => if x = i then m j - m k else m x)).map
        (.xorLike i j k :: ·) := by
  refine ⟨?_, ?_⟩
  · simp only [execStdWorkspaceFull, stepStdWorkspace, hget, isMatMulOutAddr_false_of_neg hj,
      isMatMulOutAddr_false_of_neg hk, Bool.not_false, Bool.and_self, ↓reduceIte,
      writeStdWorkspace, hiW]
  · rw [execControlTrace, hget]

private lemma ws_tr_step_mul {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i j k : Int}
    (hget : P.getD pc .reject = .mul i j k) (hiW : i ∈ Work) (hj : j < 0) (hk : k < 0) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1) (fun x => if x = i then m j * m k else m x) w ∧
    execControlTrace P (t + 1) pc m =
      (execControlTrace P t (pc + 1) (fun x => if x = i then m j * m k else m x)).map
        (.andLike i j k :: ·) := by
  refine ⟨?_, ?_⟩
  · simp only [execStdWorkspaceFull, stepStdWorkspace, hget, isMatMulOutAddr_false_of_neg hj,
      isMatMulOutAddr_false_of_neg hk, Bool.not_false, Bool.and_self, ↓reduceIte,
      writeStdWorkspace, hiW]
  · rw [execControlTrace, hget]

private lemma ws_tr_step_load {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i j a : Int}
    (hget : P.getD pc .reject = .load i j) (hiW : i ∈ Work) (hj : j < 0)
    (ha_eq : (m j).toInt = a) (ha_le : a ≤ ((2 * (n * n) : ℕ) : Int)) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1) (fun x => if x = i then m a else m x) w ∧
    execControlTrace P (t + 1) pc m =
      (execControlTrace P t (pc + 1) (fun x => if x = i then m a else m x)).map
        (.move i a :: ·) := by
  refine ⟨?_, ?_⟩
  · simp only [execStdWorkspaceFull, stepStdWorkspace, hget, isMatMulOutAddr_false_of_neg hj,
      ha_eq, isMatMulOutAddr_false_of_le_two_n_sq ha_le, Bool.not_false, Bool.and_self, ↓reduceIte,
      writeStdWorkspace, hiW]
  · rw [execControlTrace, hget]; dsimp only; rw [ha_eq]

private lemma ws_tr_step_store_out {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc idx : ℕ} {m : Int → BitVec W} {i j : Int}
    (hW_neg : ∀ x ∈ Work, x < 0)
    (hget : P.getD pc .reject = .store i j) (hi : i < 0) (hj : j < 0)
    (hidx_lt : idx < n * n)
    (ha_eq : (m i).toInt = (((1 + 2 * (n * n) + idx : ℕ) : Int))) :
    let dst := (((1 + 2 * (n * n) + idx : ℕ) : Int))
    execStdWorkspaceFull Work n P (t + 1) pc m (outWrittenUpTo n idx) =
      execStdWorkspaceFull Work n P t (pc + 1)
        (fun x => if x = dst then m j else m x) (outWrittenUpTo n (idx + 1)) ∧
    execControlTrace P (t + 1) pc m =
      (execControlTrace P t (pc + 1)
        (fun x => if x = dst then m j else m x)).map (.move dst j :: ·) := by
  let dst := (((1 + 2 * (n * n) + idx : ℕ) : Int))
  have hnotW : dst ∉ Work := fun hm => by have := hW_neg dst hm; dsimp [dst] at this; omega
  have hout : isMatMulOutAddr n dst = true := by
    unfold isMatMulOutAddr; dsimp [dst]; simp; omega
  have hfresh : decide (dst ∉ outWrittenUpTo n idx) = true :=
    decide_eq_true (not_mem_outWrittenUpTo n idx)
  refine ⟨?_, ?_⟩
  · simp only [execStdWorkspaceFull, stepStdWorkspace, hget, isMatMulOutAddr_false_of_neg hi,
      isMatMulOutAddr_false_of_neg hj, Bool.not_false, Bool.and_self, ↓reduceIte,
      writeStdWorkspace, ha_eq, dst, hnotW, hout, hfresh, outWrittenUpTo_succ]
  · rw [execControlTrace, hget]; dsimp only; rw [ha_eq]

private lemma ws_tr_step_bltz {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc l : ℕ} {m : Int → BitVec W} {w : Finset Int} {i : Int}
    (hget : P.getD pc .reject = .bltz i l) (hi : i < 0) :
    let nextPc := if (m i).toInt < 0 then l else pc + 1
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t nextPc m w ∧
    execControlTrace P (t + 1) pc m =
      (execControlTrace P t nextPc m).map (.branch nextPc :: ·) := by
  refine ⟨?_, ?_⟩
  · simp only [execStdWorkspaceFull, stepStdWorkspace, hget, isMatMulOutAddr_false_of_neg hi,
      Bool.not_false, ↓reduceIte]
  · rw [execControlTrace, hget]

private lemma ws_step_const {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc c : ℕ} {m : Int → BitVec W} {w : Finset Int} {i : Int}
    (hget : P.getD pc .reject = .const i c) (hiW : i ∈ Work) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1)
        (fun x => if x = i then BitVec.ofNat W c else m x) w := by
  simp only [execStdWorkspaceFull, stepStdWorkspace, hget, writeStdWorkspace, hiW, ↓reduceIte]

private lemma ws_step_add {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i j k : Int}
    (hget : P.getD pc .reject = .add i j k) (hiW : i ∈ Work) (hj : j < 0) (hk : k < 0) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1) (fun x => if x = i then m j + m k else m x) w :=
  (ws_tr_step_add hget hiW hj hk).1

private lemma ws_step_sub {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i j k : Int}
    (hget : P.getD pc .reject = .sub i j k) (hiW : i ∈ Work) (hj : j < 0) (hk : k < 0) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1) (fun x => if x = i then m j - m k else m x) w :=
  (ws_tr_step_sub hget hiW hj hk).1

private lemma ws_step_mul {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i j k : Int}
    (hget : P.getD pc .reject = .mul i j k) (hiW : i ∈ Work) (hj : j < 0) (hk : k < 0) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1) (fun x => if x = i then m j * m k else m x) w :=
  (ws_tr_step_mul hget hiW hj hk).1

private lemma ws_step_load {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i j : Int}
    (hget : P.getD pc .reject = .load i j) (hiW : i ∈ Work) (hj : j < 0)
    (ha_le : (m j).toInt ≤ ((2 * (n * n) : ℕ) : Int)) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1)
        (fun x => if x = i then m (m j).toInt else m x) w :=
  (ws_tr_step_load hget hiW hj rfl ha_le).1

private lemma ws_step_store_work {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc : ℕ} {m : Int → BitVec W} {w : Finset Int} {i j : Int}
    (hget : P.getD pc .reject = .store i j) (hi : i < 0) (hj : j < 0)
    (haW : (m i).toInt ∈ Work) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (pc + 1)
        (fun x => if x = (m i).toInt then m j else m x) w := by
  simp only [execStdWorkspaceFull, stepStdWorkspace, hget, isMatMulOutAddr_false_of_neg hi,
    isMatMulOutAddr_false_of_neg hj, Bool.not_false, Bool.and_self, ↓reduceIte,
    writeStdWorkspace, haW]

private lemma ws_step_bltz {W n : ℕ} {Work : Finset Int} {P : List StdInstr}
    {t pc l : ℕ} {m : Int → BitVec W} {w : Finset Int} {i : Int}
    (hget : P.getD pc .reject = .bltz i l) (hi : i < 0) :
    execStdWorkspaceFull Work n P (t + 1) pc m w =
      execStdWorkspaceFull Work n P t (if (m i).toInt < 0 then l else pc + 1) m w :=
  (ws_tr_step_bltz hget hi).1

private def countedLoopIterTrace (rIdx rOne rBound rCond : Int) (startPc bodyLen N : ℕ)
    (trBody : ℕ → List TraceEvent) (idx : ℕ) : List TraceEvent :=
  trBody idx ++
    [.xorLike rIdx rIdx rOne, .xorLike rCond rIdx rBound,
     .branch (if ((idx + 1 : ℕ) : Int) - (N : Int) < 0 then startPc + 1
              else startPc + (bodyLen + 4))]

private def countedLoopTailTrace (rIdx rOne rBound rCond : Int) (startPc bodyLen N : ℕ)
    (trBody : ℕ → List TraceEvent) : ℕ → List TraceEvent
  | 0 => []
  | rem + 1 =>
    countedLoopIterTrace rIdx rOne rBound rCond startPc bodyLen N trBody (N - (rem + 1)) ++
      countedLoopTailTrace rIdx rOne rBound rCond startPc bodyLen N trBody rem

private def countedLoopTrace (rIdx rOne rBound rCond : Int) (startPc bodyLen N : ℕ)
    (trBody : ℕ → List TraceEvent) : List TraceEvent :=
  .xorLike rIdx rOne rOne ::
    countedLoopTailTrace rIdx rOne rBound rCond startPc bodyLen N trBody N

private lemma execStdWorkspaceAndTrace_counted_loop {W n : ℕ} (Work : Finset Int)
    (P₀ body P₂ : List StdInstr)
    (rIdx rOne rBound rCond : Int)
    (_h_ne1 : rCond ≠ rIdx) (_h_ne2 : rCond ≠ rOne) (_h_ne3 : rCond ≠ rBound)
    (_h_ne4 : rIdx ≠ rOne) (h_ne5 : rIdx ≠ rBound)
    (hrIdxW : rIdx ∈ Work) (hrCondW : rCond ∈ Work)
    (hrIdxNeg : rIdx < 0) (hrOneNeg : rOne < 0) (hrBoundNeg : rBound < 0) (hrCondNeg : rCond < 0)
    {N t_body : ℕ} (hN_pos : 0 < N) (hNW : 2 * (N + 1) ≤ 2 ^ W)
    (Inv : ℕ → (Int → BitVec W) → Finset Int → Prop)
    (trBody : ℕ → List TraceEvent)
    (hBody : ∀ (idx : ℕ) (m : Int → BitVec W) (written : Finset Int),
      idx < N → Inv idx m written →
      ∃ (m_b : Int → BitVec W) (written_b : Finset Int),
        (∀ t_rem : ℕ,
          execStdWorkspaceFull Work n
            (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
            (t_body + t_rem) (P₀.length + 1) m written =
          execStdWorkspaceFull Work n
            (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
            t_rem (P₀.length + 1 + body.length) m_b written_b ∧
          execControlTrace
            (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
            (t_body + t_rem) (P₀.length + 1) m =
          (execControlTrace
            (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
            t_rem (P₀.length + 1 + body.length) m_b).map (trBody idx ++ ·)) ∧
        m_b rIdx = BitVec.ofInt W (idx : Int) ∧
        m_b rOne = BitVec.ofInt W 1 ∧
        m_b rBound = BitVec.ofInt W (N : Int) ∧
        Inv (idx + 1)
          (fun x =>
            if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
            else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
            else m_b x)
          written_b)
    (m_init : Int → BitVec W) (written₀ : Finset Int)
    (hInit_inv : Inv 0 (fun x => if x = rIdx then BitVec.ofInt W 0 else m_init x) written₀) :
    ∃ (m_end : Int → BitVec W) (written_end : Finset Int),
      Inv N m_end written_end ∧
      ∀ t_after : ℕ,
        execStdWorkspaceFull Work n
          (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
          ((1 + N * (t_body + 3)) + t_after) P₀.length m_init written₀ =
        execStdWorkspaceFull Work n
          (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
          t_after (P₀.length + (body.length + 4)) m_end written_end ∧
        execControlTrace
          (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
          ((1 + N * (t_body + 3)) + t_after) P₀.length m_init =
        (execControlTrace
          (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂)
          t_after (P₀.length + (body.length + 4)) m_end).map
            (countedLoopTrace rIdx rOne rBound rCond P₀.length body.length N trBody ++ ·) := by
  let L := countedLoopStd rIdx rOne rBound rCond P₀.length body
  let P := P₀ ++ L ++ P₂
  have hget0 : P.getD P₀.length .reject = .sub rIdx rOne rOne := by
    dsimp [P, L, countedLoopStd]; simp [List.append_assoc, List.getD_eq_getElem?_getD]
  have hget_add : P.getD (P₀.length + 1 + body.length) .reject = .add rIdx rIdx rOne := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body) ++
        ([StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound,
          StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen : (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body).length =
        P₀.length + 1 + body.length := by simp; omega
    rw [hsplit, ← hlen]; simp [List.getD_eq_getElem?_getD]
  have hget_sub : P.getD (P₀.length + 1 + body.length + 1) .reject = .sub rCond rIdx rBound := by
    have hsplit : P = (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
          [StdInstr.add rIdx rIdx rOne]) ++
        ([StdInstr.sub rCond rIdx rBound, StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen : (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
        [StdInstr.add rIdx rIdx rOne]).length = P₀.length + 1 + body.length + 1 := by simp; omega
    rw [hsplit, ← hlen]; simp [List.getD_eq_getElem?_getD]
  have hget_bltz : P.getD (P₀.length + 1 + body.length + 2) .reject =
      .bltz rCond (P₀.length + 1) := by
    have hsplit : P =
        (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
          [StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound]) ++
        ([StdInstr.bltz rCond (P₀.length + 1)] ++ P₂) := by
      dsimp [P, L, countedLoopStd]; simp [List.append_assoc]
    have hlen :
        (P₀ ++ [StdInstr.sub rIdx rOne rOne] ++ body ++
          [StdInstr.add rIdx rIdx rOne, StdInstr.sub rCond rIdx rBound]).length =
        P₀.length + 1 + body.length + 2 := by simp; omega
    rw [hsplit, ← hlen]; simp [List.getD_eq_getElem?_getD]
  have hiter : ∀ (rem : ℕ), 1 ≤ rem → rem ≤ N →
      ∀ (m : Int → BitVec W) (written : Finset Int), Inv (N - rem) m written →
      ∃ (m_end : Int → BitVec W) (written_end : Finset Int),
        Inv N m_end written_end ∧
        ∀ t_after : ℕ,
          execStdWorkspaceFull Work n P (rem * (t_body + 3) + t_after) (P₀.length + 1) m written =
            execStdWorkspaceFull Work n P t_after (P₀.length + (body.length + 4))
              m_end written_end ∧
          execControlTrace P (rem * (t_body + 3) + t_after) (P₀.length + 1) m =
            (execControlTrace P t_after (P₀.length + (body.length + 4)) m_end).map
              (countedLoopTailTrace rIdx rOne rBound rCond P₀.length body.length N trBody rem ++
                ·) := by
    intro rem
    induction rem with
    | zero => intro h1; omega
    | succ rem' ih =>
      intro _ hrem_le m written hinv
      set idx := N - (rem' + 1)
      have hidx_lt : idx < N := by omega
      obtain ⟨m_b, written_b, hrun_b, hb_idx, hb_one, hb_bnd, hinv_next⟩ :=
        hBody idx m written hidx_lt hinv
      let m₁ : Int → BitVec W := fun x => if x = rIdx then m_b rIdx + m_b rOne else m_b x
      let m₂ : Int → BitVec W := fun x => if x = rCond then m₁ rIdx - m₁ rBound else m₁ x
      have hm₂_eq : m₂ = (fun x =>
          if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
          else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
          else m_b x) := by
        funext x; dsimp [m₂, m₁]
        by_cases hc : x = rCond
        · subst hc; simp only [↓reduceIte, h_ne5.symm]
          rw [hb_idx, hb_one, hb_bnd, ← BitVec.ofInt_add, ← bitvec_ofInt_sub]
        · simp only [hc, ↓reduceIte]
          by_cases hi : x = rIdx
          · subst hi; simp only [↓reduceIte, hb_idx, hb_one, ← BitVec.ofInt_add]
          · simp [hi]
      have hinv₂ : Inv (idx + 1) m₂ written_b := hm₂_eq ▸ hinv_next
      have hcond_toInt : (m₂ rCond).toInt = ((idx + 1 : ℕ) : Int) - (N : Int) := by
        rw [hm₂_eq]; simp only [↓reduceIte]
        apply toInt_ofInt_of_two_mul_le
        have : (((idx + 1 : ℕ) : Int) - (N : Int)).natAbs ≤ N := by omega
        omega
      have hstep_footer : ∀ t_rest : ℕ,
          execStdWorkspaceFull Work n P ((t_body + 3) + t_rest) (P₀.length + 1) m written =
            execStdWorkspaceFull Work n P t_rest
              (if ((idx + 1 : ℕ) : Int) - (N : Int) < 0 then P₀.length + 1
               else P₀.length + (body.length + 4)) m₂ written_b ∧
          execControlTrace P ((t_body + 3) + t_rest) (P₀.length + 1) m =
            (execControlTrace P t_rest
              (if ((idx + 1 : ℕ) : Int) - (N : Int) < 0 then P₀.length + 1
               else P₀.length + (body.length + 4)) m₂).map
              (countedLoopIterTrace rIdx rOne rBound rCond P₀.length body.length N trBody idx ++
                ·) := by
        intro t_rest
        have ht_eq : (t_body + 3) + t_rest = t_body + (t_rest + 1 + 1 + 1) := by omega
        rcases hrun_b (t_rest + 1 + 1 + 1) with ⟨hws_b, htr_b⟩
        have hpc_end : P₀.length + 1 + body.length + 2 + 1 = P₀.length + (body.length + 4) := by
          omega
        rcases ws_tr_step_add (Work := Work) (n := n) (t := t_rest + 1 + 1) (m := m_b)
          (w := written_b) hget_add hrIdxW hrIdxNeg hrOneNeg with ⟨hw_a, ht_a⟩
        rcases ws_tr_step_sub (Work := Work) (n := n) (t := t_rest + 1) (m := m₁)
          (w := written_b) hget_sub hrCondW hrIdxNeg hrBoundNeg with ⟨hw_s, ht_s⟩
        rcases ws_tr_step_bltz (Work := Work) (n := n) (t := t_rest) (m := m₂)
          (w := written_b) hget_bltz hrCondNeg with ⟨hw_j, ht_j⟩
        rw [hcond_toInt, hpc_end] at hw_j ht_j
        constructor
        · rw [ht_eq]
          change execStdWorkspaceFull Work n
            (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂) _ _ _ _ = _
          rw [hws_b]
          exact (hw_a.trans hw_s).trans hw_j
        · rw [ht_eq]
          change execControlTrace
            (P₀ ++ countedLoopStd rIdx rOne rBound rCond P₀.length body ++ P₂) _ _ _ = _
          rw [htr_b]
          change (execControlTrace P (t_rest + 1 + 1 + 1)
            (P₀.length + 1 + body.length) m_b).map (trBody idx ++ ·) = _
          rw [ht_a, ht_s, ht_j]
          cases execControlTrace P t_rest
            (if ((idx + 1 : ℕ) : Int) - (N : Int) < 0 then P₀.length + 1
             else P₀.length + (body.length + 4)) m₂ <;>
            simp [countedLoopIterTrace, List.append_assoc]
      rcases Nat.eq_zero_or_pos rem' with rfl | hrem'_pos
      · have hidx_end : idx + 1 = N := by dsimp [idx]; omega
        have hnot_neg : ¬ (((idx + 1 : ℕ) : Int) - (N : Int) < 0) := by omega
        refine ⟨m₂, written_b, hidx_end ▸ hinv₂, fun t_after => ?_⟩
        rcases hstep_footer t_after with ⟨hw1, ht1⟩
        simp only [eq_false hnot_neg, ↓reduceIte] at hw1 ht1
        rw [Nat.one_mul, hw1, ht1]
        exact ⟨rfl, by
          dsimp only [countedLoopTailTrace, countedLoopIterTrace]
          rw [show N - (0 + 1) = idx from rfl]
          simp only [eq_false hnot_neg, ↓reduceIte, List.append_nil]⟩
      · have hidx_mid : idx + 1 = N - rem' := by dsimp [idx]; omega
        have hneg : ((idx + 1 : ℕ) : Int) - (N : Int) < 0 := by omega
        obtain ⟨m_end, written_end, hinv_end, hih⟩ :=
          ih hrem'_pos (Nat.le_of_succ_le hrem_le) m₂ written_b (hidx_mid ▸ hinv₂)
        refine ⟨m_end, written_end, hinv_end, fun t_after => ?_⟩
        have ht_split : (rem' + 1) * (t_body + 3) + t_after =
            (t_body + 3) + (rem' * (t_body + 3) + t_after) := by ring
        rcases hstep_footer (rem' * (t_body + 3) + t_after) with ⟨hw1, ht1⟩
        rcases hih t_after with ⟨hw2, ht2⟩
        simp only [eq_true hneg, ↓reduceIte] at hw1 ht1
        rw [ht_split, hw1, hw2, ht1, ht2]
        refine ⟨rfl, ?_⟩
        cases execControlTrace P t_after (P₀.length + (body.length + 4)) m_end <;>
          simp [countedLoopTailTrace, countedLoopIterTrace, idx, List.append_assoc]
  let m₀' : Int → BitVec W := fun x => if x = rIdx then m_init rOne - m_init rOne else m_init x
  have hm₀'_eq : m₀' = (fun x => if x = rIdx then BitVec.ofInt W 0 else m_init x) := by
    funext x; dsimp [m₀']; rw [BitVec.sub_self]
  obtain ⟨m_end, written_end, hinv_end, hall⟩ :=
    hiter N hN_pos le_rfl m₀' written₀ (by rw [Nat.sub_self, hm₀'_eq]; exact hInit_inv)
  refine ⟨m_end, written_end, hinv_end, fun t_after => ?_⟩
  have ht_first : (1 + N * (t_body + 3)) + t_after = (N * (t_body + 3) + t_after) + 1 := by
    omega
  rcases hall t_after with ⟨hw_all, ht_all⟩
  rcases ws_tr_step_sub (Work := Work) (n := n) (t := N * (t_body + 3) + t_after)
    (m := m_init) (w := written₀) hget0 hrIdxW hrOneNeg hrOneNeg with ⟨hw0, ht0⟩
  constructor
  · change execStdWorkspaceFull Work n P ((1 + N * (t_body + 3)) + t_after)
      P₀.length m_init written₀ = _
    rw [ht_first]; exact hw0.trans hw_all
  · change execControlTrace P ((1 + N * (t_body + 3)) + t_after) P₀.length m_init = _
    rw [ht_first, ht0]
    change (execControlTrace P (N * (t_body + 3) + t_after) (P₀.length + 1) m₀').map _ = _
    rw [ht_all]
    cases execControlTrace P t_after (P₀.length + (body.length + 4)) m_end <;>
      simp [countedLoopTrace]

/-! ### `uniformCubicMatMulProg`: Fixed `15`-Register Workspace & Oblivious Control Trace -/

private def uCubicInitStd : List StdInstr :=
  [.one (-2), .sub (-1) (-2) (-2), .load (-3) (-1), .sub (-7) (-1) (-3),
   .bltz (-7) 6, .accept, .mul (-4) (-3) (-3), .add (-5) (-2) (-4), .add (-6) (-5) (-4)]

private def uCubicInnerStd : List StdInstr :=
  [.mul (-12) (-8) (-3), .add (-12) (-12) (-10), .add (-12) (-2) (-12), .load (-13) (-12),
   .mul (-12) (-10) (-3), .add (-12) (-12) (-9), .add (-12) (-5) (-12), .load (-14) (-12),
   .mul (-15) (-13) (-14), .add (-11) (-11) (-15)]

private def uCubicStoreStd : List StdInstr :=
  [.mul (-12) (-8) (-3), .add (-12) (-12) (-9), .add (-12) (-6) (-12), .store (-12) (-11)]

private def uCubicMidStd : List StdInstr :=
  [.sub (-11) (-2) (-2)] ++ countedLoopStd (-10) (-2) (-3) (-7) 12 uCubicInnerStd ++ uCubicStoreStd

private theorem uniformCubic_workspace_and_trace_core {n W : ℕ}
    (hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W) :
    ∃ tr : List TraceEvent,
      ∀ (A B : Fin n → Fin n → Int),
        let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))
        (∃ m_w written_f,
          execStdWorkspaceFull uniformCubicWorkSet n (uniformCubicMatMulProg.map Instr.toStd)
            (uniformCubicTime n) 0 m₀ ∅ = some (true, m_w, written_f)) ∧
        execControlTrace (uniformCubicMatMulProg.map Instr.toStd)
          (uniformCubicTime n) 0 m₀ = some tr := by
  let P_std : List StdInstr :=
    uCubicInitStd ++
      countedLoopStd (-8) (-2) (-3) (-7) 9
        (countedLoopStd (-9) (-2) (-3) (-7) 10 uCubicMidStd) ++
      [StdInstr.accept]
  have hP_eq : uniformCubicMatMulProg.map Instr.toStd = P_std := rfl
  simp only [hP_eq]
  have hW_mem : ∀ r : Int, -15 ≤ r → r ≤ -1 → r ∈ uniformCubicWorkSet :=
    fun _ h1 h2 => Finset.mem_Icc.mpr ⟨h1, h2⟩
  have hW_neg : ∀ x ∈ uniformCubicWorkSet, x < 0 := fun x hx => by
    have := (Finset.mem_Icc.mp hx).2; omega
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · let tr0 : List TraceEvent :=
      [.one (-2), .xorLike (-1) (-2) (-2), .move (-3) 0, .xorLike (-7) (-1) (-3), .branch 5]
    refine ⟨tr0, fun A B => ?_⟩
    let m₀ := loadWords W ((0 : Int) :: IntMatMulProblem.input (A, B))
    have hm₀_0 : m₀ 0 = BitVec.ofInt W 0 := by simp [m₀, loadWords]
    let s1 : Int → BitVec W := fun x => if x = -2 then 1 else m₀ x
    let s2 : Int → BitVec W := fun x => if x = -1 then s1 (-2) - s1 (-2) else s1 x
    let s3 : Int → BitVec W := fun x => if x = -3 then s2 0 else s2 x
    let s4 : Int → BitVec W := fun x => if x = -7 then s3 (-1) - s3 (-3) else s3 x
    have hs2_z : (s2 (-1)).toInt = 0 := by
      dsimp [s2]; rw [BitVec.sub_self]; exact BitVec.toInt_zero
    have hs4_c : (s4 (-7)).toInt = 0 := by
      change (s3 (-1) - s3 (-3)).toInt = 0
      have h31 : s3 (-1) = 0 := by change s1 (-2) - s1 (-2) = 0; exact BitVec.sub_self _
      have h33 : s3 (-3) = BitVec.ofInt W 0 := hm₀_0
      rw [h31, h33]; simp
    rcases ws_tr_step_one (Work := uniformCubicWorkSet) (n := 0) (P := P_std) (t := 5) (pc := 0)
      (m := m₀) (w := ∅) rfl (hW_mem (-2) (by omega) (by omega)) with ⟨hw0, ht0⟩
    rcases ws_tr_step_sub (Work := uniformCubicWorkSet) (n := 0) (P := P_std) (t := 4) (pc := 1)
      (m := s1) (w := ∅) rfl (hW_mem (-1) (by omega) (by omega)) (by omega) (by omega) with
      ⟨hw1, ht1⟩
    rcases ws_tr_step_load (Work := uniformCubicWorkSet) (n := 0) (P := P_std) (t := 3) (pc := 2)
      (m := s2) (w := ∅) rfl (hW_mem (-3) (by omega) (by omega)) (by omega) hs2_z (by simp) with
      ⟨hw2, ht2⟩
    rcases ws_tr_step_sub (Work := uniformCubicWorkSet) (n := 0) (P := P_std) (t := 2) (pc := 3)
      (m := s3) (w := ∅) rfl (hW_mem (-7) (by omega) (by omega)) (by omega) (by omega) with
      ⟨hw3, ht3⟩
    rcases ws_tr_step_bltz (Work := uniformCubicWorkSet) (n := 0) (P := P_std) (t := 1) (pc := 4)
      (l := 6) (m := s4) (w := ∅) rfl (by omega) with ⟨hw4, ht4⟩
    rw [hs4_c] at hw4 ht4
    simp only [show ¬ ((0 : Int) < 0) by omega, ↓reduceIte] at hw4 ht4
    have hg5 : P_std.getD 5 .reject = .accept := rfl
    have hws6 : execStdWorkspaceFull uniformCubicWorkSet 0 P_std 6 0 m₀ ∅ =
        some (true, s4, ∅) := by
      rw [hw0]; change execStdWorkspaceFull _ _ _ 5 1 s1 ∅ = _
      rw [hw1]; change execStdWorkspaceFull _ _ _ 4 2 s2 ∅ = _
      rw [hw2]; change execStdWorkspaceFull _ _ _ 3 3 s3 ∅ = _
      rw [hw3]; change execStdWorkspaceFull _ _ _ 2 4 s4 ∅ = _
      rw [hw4, execStdWorkspaceFull, hg5]
    have htr6 : execControlTrace P_std 6 0 m₀ = some tr0 := by
      rw [ht0]; change (execControlTrace P_std 5 1 s1).map _ = _
      rw [ht1]; change ((execControlTrace P_std 4 2 s2).map _).map _ = _
      rw [ht2]; change (((execControlTrace P_std 3 3 s3).map _).map _).map _ = _
      rw [ht3]; change ((((execControlTrace P_std 2 4 s4).map _).map _).map _).map _ = _
      rw [ht4, execControlTrace, hg5]; rfl
    have hex6 := execStdWorkspaceFull_imp_execStd uniformCubicWorkSet 0 P_std 6 0 m₀ ∅ hws6
    exact ⟨⟨s4, ∅, execStdWorkspaceFull_mono uniformCubicWorkSet 0 P_std
        (by unfold uniformCubicTime; omega) 0 m₀ ∅ hws6⟩,
      execControlTrace_mono_of_execStd P_std (by unfold uniformCubicTime; omega) 0 m₀ hex6 htr6⟩
  · have hNW : 2 * (n + 1) ≤ 2 ^ W := by
      have : n + 1 ≤ 3 * n ^ 2 + 2 := by nlinarith
      omega
    have hneg_n_toInt : (BitVec.ofInt W (-(n : Int))).toInt = -(n : Int) := by
      apply toInt_ofInt_of_two_mul_le
      rw [Int.natAbs_neg, Int.natAbs_natCast]
      have : n ≤ 3 * n ^ 2 + 2 := by nlinarith
      omega
    let BaseCtrl (m : Int → BitVec W) : Prop :=
      m (-1) = BitVec.ofInt W 0 ∧
      m (-2) = BitVec.ofInt W 1 ∧
      m (-3) = BitVec.ofInt W (n : Int) ∧
      m (-4) = BitVec.ofInt W ((n * n : ℕ) : Int) ∧
      m (-5) = BitVec.ofInt W ((1 + n * n : ℕ) : Int) ∧
      m (-6) = BitVec.ofInt W ((1 + 2 * (n * n) : ℕ) : Int)
    have hBase_upd : ∀ {m : Int → BitVec W} {r : Int} {v : BitVec W},
        r ≤ -7 → BaseCtrl m → BaseCtrl (fun x => if x = r then v else m x) := by
      intro m r v hr ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by simp [show (-1 : Int) ≠ r by omega, h1],
        by simp [show (-2 : Int) ≠ r by omega, h2],
        by simp [show (-3 : Int) ≠ r by omega, h3],
        by simp [show (-4 : Int) ≠ r by omega, h4],
        by simp [show (-5 : Int) ≠ r by omega, h5],
        by simp [show (-6 : Int) ≠ r by omega, h6]⟩
    have hBase_upd2 : ∀ {m : Int → BitVec W} {r1 r2 : Int} {v1 v2 : BitVec W},
        r1 ≤ -7 → r2 ≤ -7 → BaseCtrl m →
        BaseCtrl (fun x => if x = r1 then v1 else if x = r2 then v2 else m x) := by
      intro m r1 r2 v1 v2 hr1 hr2 ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by simp [show (-1 : Int) ≠ r1 by omega, show (-1 : Int) ≠ r2 by omega, h1],
        by simp [show (-2 : Int) ≠ r1 by omega, show (-2 : Int) ≠ r2 by omega, h2],
        by simp [show (-3 : Int) ≠ r1 by omega, show (-3 : Int) ≠ r2 by omega, h3],
        by simp [show (-4 : Int) ≠ r1 by omega, show (-4 : Int) ≠ r2 by omega, h4],
        by simp [show (-5 : Int) ≠ r1 by omega, show (-5 : Int) ≠ r2 by omega, h5],
        by simp [show (-6 : Int) ≠ r1 by omega, show (-6 : Int) ≠ r2 by omega, h6]⟩
    have hBase_upd_pos : ∀ {m : Int → BitVec W} {dst : Int} {v : BitVec W},
        0 ≤ dst → BaseCtrl m → BaseCtrl (fun x => if x = dst then v else m x) := by
      intro m dst v hdst ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨by simp [show (-1 : Int) ≠ dst by omega, h1],
        by simp [show (-2 : Int) ≠ dst by omega, h2],
        by simp [show (-3 : Int) ≠ dst by omega, h3],
        by simp [show (-4 : Int) ≠ dst by omega, h4],
        by simp [show (-5 : Int) ≠ dst by omega, h5],
        by simp [show (-6 : Int) ≠ dst by omega, h6]⟩
    let innerEv (i j k : ℕ) : List TraceEvent :=
      [.andLike (-12) (-8) (-3), .xorLike (-12) (-12) (-10), .xorLike (-12) (-2) (-12),
       .move (-13) (((1 + (i * n + k) : ℕ) : Int)),
       .andLike (-12) (-10) (-3), .xorLike (-12) (-12) (-9), .xorLike (-12) (-5) (-12),
       .move (-14) (((1 + n * n + (k * n + j) : ℕ) : Int)),
       .andLike (-15) (-13) (-14), .xorLike (-11) (-11) (-15)]
    let trK (i j : ℕ) : List TraceEvent :=
      countedLoopTrace (-10) (-2) (-3) (-7) 12 10 n (innerEv i j)
    let storeEv (i j : ℕ) : List TraceEvent :=
      [.andLike (-12) (-8) (-3), .xorLike (-12) (-12) (-9), .xorLike (-12) (-6) (-12),
       .move (((1 + 2 * (n * n) + (i * n + j) : ℕ) : Int)) (-11)]
    let midEv (i j : ℕ) : List TraceEvent :=
      (.xorLike (-11) (-2) (-2) :: trK i j) ++ storeEv i j
    let trJ (i : ℕ) : List TraceEvent :=
      countedLoopTrace (-9) (-2) (-3) (-7) 10 19 n (midEv i)
    let trI : List TraceEvent :=
      countedLoopTrace (-8) (-2) (-3) (-7) 9 23 n trJ
    let initEv : List TraceEvent :=
      [.one (-2), .xorLike (-1) (-2) (-2), .move (-3) 0, .xorLike (-7) (-1) (-3),
       .branch 6, .andLike (-4) (-3) (-3), .xorLike (-5) (-2) (-4), .xorLike (-6) (-5) (-4)]
    let P₀_K := uCubicInitStd ++
      [StdInstr.sub (-8) (-2) (-2), StdInstr.sub (-9) (-2) (-2), StdInstr.sub (-11) (-2) (-2)]
    let P₂_K := uCubicStoreStd ++
      [StdInstr.add (-9) (-9) (-2), StdInstr.sub (-7) (-9) (-3), StdInstr.bltz (-7) 11,
       StdInstr.add (-8) (-8) (-2), StdInstr.sub (-7) (-8) (-3), StdInstr.bltz (-7) 10,
       StdInstr.accept]
    have hP_K : P_std =
        P₀_K ++ countedLoopStd (-10) (-2) (-3) (-7) P₀_K.length uCubicInnerStd ++ P₂_K := rfl
    have hRun_K : ∀ (i j : ℕ), i < n → j < n →
        ∀ (m_in : Int → BitVec W) (w₀ : Finset Int),
          BaseCtrl m_in →
          m_in (-8) = BitVec.ofInt W (i : Int) →
          m_in (-9) = BitVec.ofInt W (j : Int) →
          ∃ m_out : Int → BitVec W,
            BaseCtrl m_out ∧
            m_out (-8) = BitVec.ofInt W (i : Int) ∧
            m_out (-9) = BitVec.ofInt W (j : Int) ∧
            ∀ t_rem : ℕ,
              execStdWorkspaceFull uniformCubicWorkSet n P_std
                ((1 + n * 13) + t_rem) 12 m_in w₀ =
              execStdWorkspaceFull uniformCubicWorkSet n P_std t_rem 26 m_out w₀ ∧
              execControlTrace P_std ((1 + n * 13) + t_rem) 12 m_in =
              (execControlTrace P_std t_rem 26 m_out).map (trK i j ++ ·) := by
      intro i j hi hj m_in w₀ hB₀ hI₀ hJ₀
      let InvK (k : ℕ) (m : Int → BitVec W) (w : Finset Int) : Prop :=
        BaseCtrl m ∧
        m (-8) = BitVec.ofInt W (i : Int) ∧
        m (-9) = BitVec.ofInt W (j : Int) ∧
        m (-10) = BitVec.ofInt W (k : Int) ∧
        w = w₀
      obtain ⟨m_out, w_out, ⟨hBout, hIout, hJout, _, hw_eq⟩, hloop⟩ :=
        execStdWorkspaceAndTrace_counted_loop uniformCubicWorkSet P₀_K uCubicInnerStd P₂_K
          (-10) (-2) (-3) (-7)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (hW_mem (-10) (by omega) (by omega)) (hW_mem (-7) (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega)
          hn_pos hNW InvK (innerEv i j)
          (fun k m w hk ⟨hBm, hIm, hJm, hKm, hwm⟩ => by
            subst w
            let s1 : Int → BitVec W := fun x => if x = -12 then m (-8) * m (-3) else m x
            let s2 : Int → BitVec W := fun x => if x = -12 then s1 (-12) + s1 (-10) else s1 x
            let s3 : Int → BitVec W := fun x => if x = -12 then s2 (-2) + s2 (-12) else s2 x
            let aA : Int := ((1 + (i * n + k) : ℕ) : Int)
            let s4 : Int → BitVec W := fun x => if x = -13 then s3 aA else s3 x
            let s5 : Int → BitVec W := fun x => if x = -12 then s4 (-10) * s4 (-3) else s4 x
            let s6 : Int → BitVec W := fun x => if x = -12 then s5 (-12) + s5 (-9) else s5 x
            let s7 : Int → BitVec W := fun x => if x = -12 then s6 (-5) + s6 (-12) else s6 x
            let aB : Int := ((1 + n * n + (k * n + j) : ℕ) : Int)
            let s8 : Int → BitVec W := fun x => if x = -14 then s7 aB else s7 x
            let s9 : Int → BitVec W := fun x => if x = -15 then s8 (-13) * s8 (-14) else s8 x
            let s10 : Int → BitVec W := fun x => if x = -11 then s9 (-11) + s9 (-15) else s9 x
            have hs3_addr : (s3 (-12)).toInt = aA := by
              have hval : s3 (-12) = BitVec.ofInt W aA := by
                change m (-2) + (m (-8) * m (-3) + m (-10)) = BitVec.ofInt W aA
                rw [hBm.2.1, hIm, hBm.2.2.1, hKm, ← BitVec.ofInt_mul, ← BitVec.ofInt_add,
                  ← BitVec.ofInt_add]
                congr 1
              rw [hval]
              apply toInt_ofInt_of_two_mul_le
              have : 1 + (i * n + k) ≤ n * n := by nlinarith
              rw [Int.natAbs_natCast]; nlinarith
            have haA_le : aA ≤ ((2 * (n * n) : ℕ) : Int) := by
              dsimp [aA]; exact Int.ofNat_le.mpr (by nlinarith)
            have hs7_addr : (s7 (-12)).toInt = aB := by
              have hval : s7 (-12) = BitVec.ofInt W aB := by
                change m (-5) + (m (-10) * m (-3) + m (-9)) = BitVec.ofInt W aB
                rw [hBm.2.2.2.2.1, hKm, hBm.2.2.1, hJm, ← BitVec.ofInt_mul, ← BitVec.ofInt_add,
                  ← BitVec.ofInt_add]
                congr 1
              rw [hval]
              apply toInt_ofInt_of_two_mul_le
              have : 1 + n * n + (k * n + j) ≤ 2 * (n * n) := by nlinarith
              rw [Int.natAbs_natCast]; nlinarith
            have haB_le : aB ≤ ((2 * (n * n) : ℕ) : Int) := by
              dsimp [aB]; exact Int.ofNat_le.mpr (by nlinarith)
            have hBs10 : BaseCtrl s10 :=
              hBase_upd (by omega) (hBase_upd (by omega) (hBase_upd (by omega)
                (hBase_upd (by omega) (hBase_upd (by omega) (hBase_upd (by omega)
                  (hBase_upd (by omega) (hBase_upd (by omega) (hBase_upd (by omega)
                    (hBase_upd (by omega) hBm)))))))))
            have hs10_8 : s10 (-8) = BitVec.ofInt W (i : Int) := by
              dsimp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; simp [hIm]
            have hs10_9 : s10 (-9) = BitVec.ofInt W (j : Int) := by
              dsimp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; simp [hJm]
            have hs10_10 : s10 (-10) = BitVec.ofInt W (k : Int) := by
              dsimp [s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; simp [hKm]
            refine ⟨s10, w₀, fun t_rem => ?_, hs10_10, hBs10.2.1, hBs10.2.2.1, ?_⟩
            · have ht10 : 10 + t_rem = t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
              rcases ws_tr_step_mul (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (pc := 13) (m := m) (w := w₀)
                rfl (hW_mem (-12) (by omega) (by omega)) (by omega) (by omega) with ⟨hw0, ht0⟩
              rcases ws_tr_step_add (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) (pc := 14) (m := s1) (w := w₀)
                rfl (hW_mem (-12) (by omega) (by omega)) (by omega) (by omega) with ⟨hw1, ht1⟩
              rcases ws_tr_step_add (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1) (pc := 15) (m := s2) (w := w₀)
                rfl (hW_mem (-12) (by omega) (by omega)) (by omega) (by omega) with ⟨hw2, ht2⟩
              rcases ws_tr_step_load (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1 + 1 + 1 + 1 + 1) (pc := 16) (m := s3) (w := w₀)
                rfl (hW_mem (-13) (by omega) (by omega)) (by omega) hs3_addr haA_le with ⟨hw3, ht3⟩
              rcases ws_tr_step_mul (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1 + 1 + 1 + 1) (pc := 17) (m := s4) (w := w₀)
                rfl (hW_mem (-12) (by omega) (by omega)) (by omega) (by omega) with ⟨hw4, ht4⟩
              rcases ws_tr_step_add (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1 + 1 + 1) (pc := 18) (m := s5) (w := w₀)
                rfl (hW_mem (-12) (by omega) (by omega)) (by omega) (by omega) with ⟨hw5, ht5⟩
              rcases ws_tr_step_add (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1 + 1) (pc := 19) (m := s6) (w := w₀)
                rfl (hW_mem (-12) (by omega) (by omega)) (by omega) (by omega) with ⟨hw6, ht6⟩
              rcases ws_tr_step_load (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1) (pc := 20) (m := s7) (w := w₀)
                rfl (hW_mem (-14) (by omega) (by omega)) (by omega) hs7_addr haB_le with ⟨hw7, ht7⟩
              rcases ws_tr_step_mul (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1) (pc := 21) (m := s8) (w := w₀)
                rfl (hW_mem (-15) (by omega) (by omega)) (by omega) (by omega) with ⟨hw8, ht8⟩
              rcases ws_tr_step_add (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem) (pc := 22) (m := s9) (w := w₀)
                rfl (hW_mem (-11) (by omega) (by omega)) (by omega) (by omega) with ⟨hw9, ht9⟩
              change execStdWorkspaceFull uniformCubicWorkSet n P_std (10 + t_rem) 13 m w₀ =
                execStdWorkspaceFull uniformCubicWorkSet n P_std t_rem 23 s10 w₀ ∧
                execControlTrace P_std (10 + t_rem) 13 m =
                (execControlTrace P_std t_rem 23 s10).map (innerEv i j k ++ ·)
              rw [ht10]
              constructor
              · exact hw0.trans (hw1.trans (hw2.trans (hw3.trans (hw4.trans
                  (hw5.trans (hw6.trans (hw7.trans (hw8.trans hw9))))))))
              · rw [ht0]; change (execControlTrace P_std _ 14 s1).map _ = _
                rw [ht1]; change ((execControlTrace P_std _ 15 s2).map _).map _ = _
                rw [ht2]; change (((execControlTrace P_std _ 16 s3).map _).map _).map _ = _
                rw [ht3]; change ((((execControlTrace P_std _ 17 s4).map _).map _).map _).map _ = _
                rw [ht4]; change (((((execControlTrace P_std _ 18 s5).map _).map _).map _).map _).map _ = _
                rw [ht5]; change ((((((execControlTrace P_std _ 19 s6).map _).map _).map _).map _).map _).map _ = _
                rw [ht6]; change (((((((execControlTrace P_std _ 20 s7).map _).map _).map _).map _).map _).map _).map _ = _
                rw [ht7]; change ((((((((execControlTrace P_std _ 21 s8).map _).map _).map _).map _).map _).map _).map _).map _ = _
                rw [ht8]; change (((((((((execControlTrace P_std _ 22 s9).map _).map _).map _).map _).map _).map _).map _).map _).map _ = _
                rw [ht9]
                cases execControlTrace P_std t_rem 23 s10 <;> rfl
            · refine ⟨hBase_upd2 (by omega) (by omega) hBs10, ?_, ?_, ?_, rfl⟩
              · simp [hs10_8]
              · simp [hs10_9]
              · simp)
          m_in w₀
          ⟨hBase_upd (by omega) hB₀, by simp [hI₀], by simp [hJ₀], by simp, rfl⟩
      subst hw_eq
      exact ⟨m_out, hBout, hIout, hJout, fun t_rem => hloop t_rem⟩
    let P₀_J := uCubicInitStd ++ [StdInstr.sub (-8) (-2) (-2)]
    let P₂_J :=
      [StdInstr.add (-8) (-8) (-2), StdInstr.sub (-7) (-8) (-3), StdInstr.bltz (-7) 10,
       StdInstr.accept]
    have hP_J : P_std =
        P₀_J ++ countedLoopStd (-9) (-2) (-3) (-7) P₀_J.length uCubicMidStd ++ P₂_J := rfl
    have hRun_J : ∀ (i : ℕ), i < n →
        ∀ (m_in : Int → BitVec W),
          BaseCtrl m_in →
          m_in (-8) = BitVec.ofInt W (i : Int) →
          ∃ m_out : Int → BitVec W,
            BaseCtrl m_out ∧
            m_out (-8) = BitVec.ofInt W (i : Int) ∧
            ∀ t_rem : ℕ,
              execStdWorkspaceFull uniformCubicWorkSet n P_std
                ((1 + n * (6 + 13 * n + 3)) + t_rem) 10 m_in (outWrittenUpTo n (i * n)) =
              execStdWorkspaceFull uniformCubicWorkSet n P_std
                t_rem 33 m_out (outWrittenUpTo n ((i + 1) * n)) ∧
              execControlTrace P_std ((1 + n * (6 + 13 * n + 3)) + t_rem) 10 m_in =
              (execControlTrace P_std t_rem 33 m_out).map (trJ i ++ ·) := by
      intro i hi m_in hB₀ hI₀
      let InvJ (j : ℕ) (m : Int → BitVec W) (w : Finset Int) : Prop :=
        BaseCtrl m ∧
        m (-8) = BitVec.ofInt W (i : Int) ∧
        m (-9) = BitVec.ofInt W (j : Int) ∧
        w = outWrittenUpTo n (i * n + j)
      obtain ⟨m_out, w_out, ⟨hBout, hIout, _, hw_eq⟩, hloop⟩ :=
        execStdWorkspaceAndTrace_counted_loop uniformCubicWorkSet P₀_J uCubicMidStd P₂_J
          (-9) (-2) (-3) (-7)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (hW_mem (-9) (by omega) (by omega)) (hW_mem (-7) (by omega) (by omega))
          (by omega) (by omega) (by omega) (by omega)
          hn_pos hNW InvJ (midEv i)
          (fun j m w hj ⟨hBm, hIm, hJm, hwm⟩ => by
            subst hwm
            let m_z : Int → BitVec W := fun x => if x = -11 then m (-2) - m (-2) else m x
            have hBz : BaseCtrl m_z := hBase_upd (by omega) hBm
            have hIz : m_z (-8) = BitVec.ofInt W (i : Int) := by dsimp [m_z]; simp [hIm]
            have hJz : m_z (-9) = BitVec.ofInt W (j : Int) := by dsimp [m_z]; simp [hJm]
            obtain ⟨m_k, hBk, hIk, hJk, hrun_k⟩ :=
              hRun_K i j hi hj m_z (outWrittenUpTo n (i * n + j)) hBz hIz hJz
            let c1 : Int → BitVec W := fun x => if x = -12 then m_k (-8) * m_k (-3) else m_k x
            let c2 : Int → BitVec W := fun x => if x = -12 then c1 (-12) + c1 (-9) else c1 x
            let c3 : Int → BitVec W := fun x => if x = -12 then c2 (-6) + c2 (-12) else c2 x
            let dst : Int := ((1 + 2 * (n * n) + (i * n + j) : ℕ) : Int)
            let c4 : Int → BitVec W := fun x => if x = dst then c3 (-11) else c3 x
            have hij_lt : i * n + j < n * n := by nlinarith
            have hc3_addr : (c3 (-12)).toInt = dst := by
              have hval : c3 (-12) = BitVec.ofInt W dst := by
                change m_k (-6) + (m_k (-8) * m_k (-3) + m_k (-9)) = BitVec.ofInt W dst
                rw [hBk.2.2.2.2.2, hIk, hBk.2.2.1, hJk, ← BitVec.ofInt_mul, ← BitVec.ofInt_add,
                  ← BitVec.ofInt_add]
                congr 1
              rw [hval]
              apply toInt_ofInt_of_two_mul_le
              rw [Int.natAbs_natCast]; nlinarith
            have hBc4 : BaseCtrl c4 :=
              hBase_upd_pos (by dsimp [dst]; omega)
                (hBase_upd (by omega) (hBase_upd (by omega) (hBase_upd (by omega) hBk)))
            have hc4_8 : c4 (-8) = BitVec.ofInt W (i : Int) := by
              have hne : ¬ ((-8 : Int) = dst) := by dsimp [dst]; omega
              change (if (-8 : Int) = dst then c3 (-11) else c3 (-8)) = _
              simp only [eq_false hne, ↓reduceIte]
              exact hIk
            have hc4_9 : c4 (-9) = BitVec.ofInt W (j : Int) := by
              have hne : ¬ ((-9 : Int) = dst) := by dsimp [dst]; omega
              change (if (-9 : Int) = dst then c3 (-11) else c3 (-9)) = _
              simp only [eq_false hne, ↓reduceIte]
              exact hJk
            refine ⟨c4, outWrittenUpTo n (i * n + (j + 1)), fun t_rem => ?_,
              hc4_9, hBc4.2.1, hBc4.2.2.1, ?_⟩
            · have ht_mid : (6 + 13 * n) + t_rem =
                  ((1 + n * 13) + (t_rem + 1 + 1 + 1 + 1)) + 1 := by omega
              rcases ws_tr_step_sub (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := (1 + n * 13) + (t_rem + 1 + 1 + 1 + 1)) (pc := 11)
                (m := m) (w := outWrittenUpTo n (i * n + j))
                rfl (hW_mem (-11) (by omega) (by omega)) (by omega) (by omega) with ⟨hw_z, ht_z⟩
              rcases hrun_k (t_rem + 1 + 1 + 1 + 1) with ⟨hw_k, ht_k⟩
              rcases ws_tr_step_mul (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1 + 1) (pc := 26) (m := m_k)
                (w := outWrittenUpTo n (i * n + j))
                rfl (hW_mem (-12) (by omega) (by omega)) (by omega) (by omega) with ⟨hw_s1, ht_s1⟩
              rcases ws_tr_step_add (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1 + 1) (pc := 27) (m := c1)
                (w := outWrittenUpTo n (i * n + j))
                rfl (hW_mem (-12) (by omega) (by omega)) (by omega) (by omega) with ⟨hw_s2, ht_s2⟩
              rcases ws_tr_step_add (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem + 1) (pc := 28) (m := c2)
                (w := outWrittenUpTo n (i * n + j))
                rfl (hW_mem (-12) (by omega) (by omega)) (by omega) (by omega) with ⟨hw_s3, ht_s3⟩
              rcases ws_tr_step_store_out (Work := uniformCubicWorkSet) (n := n) (P := P_std)
                (t := t_rem) (pc := 29) (idx := i * n + j) (m := c3) hW_neg
                rfl (by omega) (by omega) hij_lt hc3_addr with ⟨hw_s4, ht_s4⟩
              change execStdWorkspaceFull uniformCubicWorkSet n P_std
                  ((6 + 13 * n) + t_rem) 11 m (outWrittenUpTo n (i * n + j)) =
                execStdWorkspaceFull uniformCubicWorkSet n P_std
                  t_rem 30 c4 (outWrittenUpTo n (i * n + (j + 1))) ∧
                execControlTrace P_std ((6 + 13 * n) + t_rem) 11 m =
                (execControlTrace P_std t_rem 30 c4).map (midEv i j ++ ·)
              rw [ht_mid]
              have hidx_assoc : i * n + j + 1 = i * n + (j + 1) := by omega
              rw [hidx_assoc] at hw_s4
              constructor
              · exact hw_z.trans (hw_k.trans (hw_s1.trans (hw_s2.trans (hw_s3.trans hw_s4))))
              · rw [ht_z]; change (execControlTrace P_std _ 12 m_z).map _ = _
                rw [ht_k, ht_s1]; change (((execControlTrace P_std _ 27 c1).map _).map _).map _ = _
                rw [ht_s2]; change ((((execControlTrace P_std _ 28 c2).map _).map _).map _).map _ = _
                rw [ht_s3]; change (((((execControlTrace P_std _ 29 c3).map _).map _).map _).map _).map _ = _
                rw [ht_s4]
                cases execControlTrace P_std t_rem 30 c4 <;>
                  simp [midEv, storeEv, List.append_assoc]
            · refine ⟨hBase_upd2 (by omega) (by omega) hBc4, ?_, ?_, rfl⟩
              · simp [hc4_8]
              · simp)
          m_in (outWrittenUpTo n (i * n))
          ⟨hBase_upd (by omega) hB₀, by simp [hI₀], by simp, by simp⟩
      have hmul_succ : i * n + n = (i + 1) * n := by ring
      rw [hmul_succ] at hw_eq
      subst hw_eq
      exact ⟨m_out, hBout, hIout, fun t_rem => hloop t_rem⟩
    let outerBody := countedLoopStd (-9) (-2) (-3) (-7) 10 uCubicMidStd
    have hP_I : P_std =
        uCubicInitStd ++ countedLoopStd (-8) (-2) (-3) (-7) uCubicInitStd.length outerBody ++
          [StdInstr.accept] := rfl
    refine ⟨initEv ++ trI, fun A B => ?_⟩
    let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))
    have hm₀_0 : m₀ 0 = BitVec.ofInt W (n : Int) := by simp [m₀, loadWords]
    let u1 : Int → BitVec W := fun x => if x = -2 then 1 else m₀ x
    let u2 : Int → BitVec W := fun x => if x = -1 then u1 (-2) - u1 (-2) else u1 x
    let u3 : Int → BitVec W := fun x => if x = -3 then u2 0 else u2 x
    let u4 : Int → BitVec W := fun x => if x = -7 then u3 (-1) - u3 (-3) else u3 x
    let u7 : Int → BitVec W := fun x => if x = -4 then u4 (-3) * u4 (-3) else u4 x
    let u8 : Int → BitVec W := fun x => if x = -5 then u7 (-2) + u7 (-4) else u7 x
    let u9 : Int → BitVec W := fun x => if x = -6 then u8 (-5) + u8 (-4) else u8 x
    have hu2_z : (u2 (-1)).toInt = 0 := by
      dsimp [u2]; rw [BitVec.sub_self]; exact BitVec.toInt_zero
    have hu3_N : u3 (-3) = BitVec.ofInt W (n : Int) := by
      dsimp [u3, u2, u1]; simp [hm₀_0]
    have hu2_0 : u2 (-1) = BitVec.ofInt W 0 := by
      change u1 (-2) - u1 (-2) = _; rw [BitVec.sub_self]; rfl
    have hu4_c : (u4 (-7)).toInt = -(n : Int) := by
      have h1 : u3 (-1) = BitVec.ofInt W 0 := hu2_0
      dsimp [u4]; rw [h1, hu3_N, ← bitvec_ofInt_sub, zero_sub, hneg_n_toInt]
    have hBu9 : BaseCtrl u9 := by
      have hu7_4 : u7 (-4) = BitVec.ofInt W ((n * n : ℕ) : Int) := by
        change u4 (-3) * u4 (-3) = _
        have h3 : u4 (-3) = BitVec.ofInt W (n : Int) := hu3_N
        rw [h3, ← BitVec.ofInt_mul]; congr 1
      have hu8_5 : u8 (-5) = BitVec.ofInt W ((1 + n * n : ℕ) : Int) := by
        change u7 (-2) + u7 (-4) = _
        have h2 : u7 (-2) = BitVec.ofInt W 1 := rfl
        rw [h2, hu7_4, ← BitVec.ofInt_add]; congr 1
      have hu9_6 : u9 (-6) = BitVec.ofInt W ((1 + 2 * (n * n) : ℕ) : Int) := by
        change u8 (-5) + u8 (-4) = _
        have h4 : u8 (-4) = BitVec.ofInt W ((n * n : ℕ) : Int) := hu7_4
        rw [hu8_5, h4, ← BitVec.ofInt_add]; congr 1; push_cast; ring
      exact ⟨hu2_0, rfl, hu3_N, hu7_4, hu8_5, hu9_6⟩
    let InvI (i : ℕ) (m : Int → BitVec W) (w : Finset Int) : Prop :=
      BaseCtrl m ∧
      m (-8) = BitVec.ofInt W (i : Int) ∧
      w = outWrittenUpTo n (i * n)
    let t_J := 1 + n * (6 + 13 * n + 3)
    obtain ⟨m_end, w_end, _, hloopI⟩ :=
      execStdWorkspaceAndTrace_counted_loop uniformCubicWorkSet uCubicInitStd outerBody
        [StdInstr.accept] (-8) (-2) (-3) (-7)
        (by decide) (by decide) (by decide) (by decide) (by decide)
        (hW_mem (-8) (by omega) (by omega)) (hW_mem (-7) (by omega) (by omega))
        (by omega) (by omega) (by omega) (by omega)
        hn_pos hNW InvI trJ
        (fun i m w hi ⟨hBm, hIm, hwm⟩ => by
          subst hwm
          obtain ⟨m_j, hBj, hIj, hrun_j⟩ := hRun_J i hi m hBm hIm
          refine ⟨m_j, outWrittenUpTo n ((i + 1) * n), hrun_j, hIj, hBj.2.1, hBj.2.2.1, ?_⟩
          refine ⟨hBase_upd2 (by omega) (by omega) hBj, ?_, rfl⟩
          simp)
        u9 ∅
        ⟨hBase_upd (by omega) hBu9, by simp, by simp [outWrittenUpTo_zero]⟩
    rcases hloopI 1 with ⟨hw_I, ht_I⟩
    have hg36 : P_std.getD 36 .reject = .accept := rfl
    have hacc_w : execStdWorkspaceFull uniformCubicWorkSet n P_std 1 36 m_end w_end =
        some (true, m_end, w_end) := by
      rw [execStdWorkspaceFull, hg36]
    have hacc_t : execControlTrace P_std 1 36 m_end = some [] := by
      rw [execControlTrace, hg36]
    change execStdWorkspaceFull uniformCubicWorkSet n P_std
        ((1 + n * (t_J + 3)) + 1) 9 u9 ∅ =
      execStdWorkspaceFull uniformCubicWorkSet n P_std 1 36 m_end w_end at hw_I
    change execControlTrace P_std ((1 + n * (t_J + 3)) + 1) 9 u9 =
      (execControlTrace P_std 1 36 m_end).map (trI ++ ·) at ht_I
    rw [hacc_w] at hw_I
    rw [hacc_t, Option.map_some, List.append_nil] at ht_I
    let t_rest0 := (1 + n * (t_J + 3)) + 1
    rcases ws_tr_step_one (Work := uniformCubicWorkSet) (n := n) (P := P_std)
      (t := t_rest0 + 7) (pc := 0) (m := m₀) (w := ∅)
      rfl (hW_mem (-2) (by omega) (by omega)) with ⟨hi0, hti0⟩
    rcases ws_tr_step_sub (Work := uniformCubicWorkSet) (n := n) (P := P_std)
      (t := t_rest0 + 6) (pc := 1) (m := u1) (w := ∅)
      rfl (hW_mem (-1) (by omega) (by omega)) (by omega) (by omega) with ⟨hi1, hti1⟩
    rcases ws_tr_step_load (Work := uniformCubicWorkSet) (n := n) (P := P_std)
      (t := t_rest0 + 5) (pc := 2) (m := u2) (w := ∅)
      rfl (hW_mem (-3) (by omega) (by omega)) (by omega) hu2_z (by omega) with ⟨hi2, hti2⟩
    rcases ws_tr_step_sub (Work := uniformCubicWorkSet) (n := n) (P := P_std)
      (t := t_rest0 + 4) (pc := 3) (m := u3) (w := ∅)
      rfl (hW_mem (-7) (by omega) (by omega)) (by omega) (by omega) with ⟨hi3, hti3⟩
    rcases ws_tr_step_bltz (Work := uniformCubicWorkSet) (n := n) (P := P_std)
      (t := t_rest0 + 3) (pc := 4) (l := 6) (m := u4) (w := ∅)
      rfl (by omega) with ⟨hi4, hti4⟩
    rw [hu4_c] at hi4 hti4
    simp only [eq_true (by omega : -(n : Int) < 0), ↓reduceIte] at hi4 hti4
    rcases ws_tr_step_mul (Work := uniformCubicWorkSet) (n := n) (P := P_std)
      (t := t_rest0 + 2) (pc := 6) (m := u4) (w := ∅)
      rfl (hW_mem (-4) (by omega) (by omega)) (by omega) (by omega) with ⟨hi6, hti6⟩
    rcases ws_tr_step_add (Work := uniformCubicWorkSet) (n := n) (P := P_std)
      (t := t_rest0 + 1) (pc := 7) (m := u7) (w := ∅)
      rfl (hW_mem (-5) (by omega) (by omega)) (by omega) (by omega) with ⟨hi7, hti7⟩
    rcases ws_tr_step_add (Work := uniformCubicWorkSet) (n := n) (P := P_std)
      (t := t_rest0) (pc := 8) (m := u8) (w := ∅)
      rfl (hW_mem (-6) (by omega) (by omega)) (by omega) (by omega) with ⟨hi8, hti8⟩
    have ht_exact : t_rest0 + 8 = uniformCubicTime n := by
      dsimp [t_rest0, t_J, uniformCubicTime]; ring
    have hws_tot : execStdWorkspaceFull uniformCubicWorkSet n P_std
        (uniformCubicTime n) 0 m₀ ∅ = some (true, m_end, w_end) := by
      rw [← ht_exact]
      exact hi0.trans (hi1.trans (hi2.trans (hi3.trans
        (hi4.trans (hi6.trans (hi7.trans (hi8.trans hw_I)))))))
    have htr_tot : execControlTrace P_std (uniformCubicTime n) 0 m₀ =
        some (initEv ++ trI) := by
      rw [← ht_exact]
      rw [hti0]; change (execControlTrace P_std _ 1 u1).map _ = _
      rw [hti1]; change ((execControlTrace P_std _ 2 u2).map _).map _ = _
      rw [hti2]; change (((execControlTrace P_std _ 3 u3).map _).map _).map _ = _
      rw [hti3]; change ((((execControlTrace P_std _ 4 u4).map _).map _).map _).map _ = _
      rw [hti4]
      rw [hti6]; change ((((((execControlTrace P_std _ 7 u7).map _).map _).map _).map _).map _).map _ = _
      rw [hti7]; change (((((((execControlTrace P_std _ 8 u8).map _).map _).map _).map _).map _).map _).map _ = _
      rw [hti8, ht_I]; rfl
    exact ⟨⟨m_end, w_end, hws_tot⟩, htr_tot⟩

private lemma uniformCubicWorkSet_disjoint (n : ℕ) :
    ∀ a ∈ uniformCubicWorkSet, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false := by
  intro a ha
  have hneg : a < 0 := by have := (Finset.mem_Icc.mp ha).2; omega
  refine ⟨?_, isMatMulOutAddr_false_of_neg hneg⟩
  unfold isMatMulInAddr; simp; omega

/-- **Fixed-Program `O(1)`-Workspace Tightness for `uniformCubicMatMulProg`**:
The single fixed `37`-instruction minimal-ISA program `uniformCubicMatMulProg.map Instr.toStd`
(independent of `n` and `W`) solves signed `IntMatMulProblem` under strict read-only-input,
write-once-output workspace semantics `IntMatMulSolvedByStdWorkspace` using only the fixed
`15`-register workspace `uniformCubicWorkSet = {-15, …, -1}` (`card = 15`). -/
theorem uniformCubicMatMulProg_solvesStdWorkspace {n M W : ℕ}
    (hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W)
    (hValW : 2 * (n * M ^ 2 + 1) ≤ 2 ^ W)
    (A B : Fin n → Fin n → Int)
    (hA : ∀ i k, (A i k).natAbs ≤ M)
    (hB : ∀ k j, (B k j).natAbs ≤ M) :
    IntMatMulSolvedByStdWorkspace uniformCubicWorkSet A B
      (uniformCubicMatMulProg.map Instr.toStd) W (uniformCubicTime n) := by
  obtain ⟨_, hcore⟩ := uniformCubic_workspace_and_trace_core (n := n) (W := W) hAddrW
  rcases (hcore A B).1 with ⟨m_w, written_f, hws⟩
  exact upgrade_solvedByStd_via_workspace_some (uniformCubicWorkSet_disjoint n)
    (uniformCubicMatMulProg_solves_signed hAddrW hValW A B hA hB).toStd
    ⟨true, m_w, written_f, hws⟩

private lemma addrW_of_six_log {n W : ℕ} (hW : 6 * (Nat.log2 n + 1) ≤ W) :
    2 * (3 * n ^ 2 + 2) ≤ 2 ^ W := by
  let L := Nat.log2 n + 1
  have hL_pos : 1 ≤ L := Nat.succ_pos _
  have hn_lt : n < 2 ^ L := Nat.lt_log2_self
  have hpow6 : (2 ^ L) ^ 6 ≤ 2 ^ W := by
    rw [← pow_mul, mul_comm L 6]
    exact Nat.pow_le_pow_right (by omega) hW
  have h2L : 2 ≤ 2 ^ L := calc
    2 = 2 ^ 1 := rfl
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by omega) hL_pos
  refine le_trans ?_ hpow6
  have hc1 : 8 ≤ (2 ^ L) ^ 3 := Nat.pow_le_pow_left h2L 3
  have hc2 : n ^ 2 + 1 ≤ (2 ^ L) ^ 2 := by nlinarith
  nlinarith

/-- **Uniform `O(1)`-Workspace Tightness at Logarithmic Word Length `W ≥ 6 * (Nat.log2 n + 1)`**:
For all `n : ℕ` and all signed `[-n, n]`-bounded `n × n` integer matrices `A, B`, the single fixed
`37`-instruction program `uniformCubicMatMulProg.map Instr.toStd` satisfies
`IntMatMulSolvedByStdWorkspace uniformCubicWorkSet` (`card = 15`) in `uniformCubicTime n` (`O(n³)`)
steps whenever `W ≥ 6 * (Nat.log2 n + 1)`. -/
theorem uniformCubicMatMulProg_solvesStdWorkspace_at_six_log {n W : ℕ}
    (hW : 6 * (Nat.log2 n + 1) ≤ W)
    (A B : Fin n → Fin n → Int)
    (hA : ∀ i k, (A i k).natAbs ≤ n)
    (hB : ∀ k j, (B k j).natAbs ≤ n) :
    IntMatMulSolvedByStdWorkspace uniformCubicWorkSet A B
      (uniformCubicMatMulProg.map Instr.toStd) W (uniformCubicTime n) := by
  obtain ⟨_, hcore⟩ :=
    uniformCubic_workspace_and_trace_core (n := n) (W := W) (addrW_of_six_log hW)
  rcases (hcore A B).1 with ⟨m_w, written_f, hws⟩
  exact upgrade_solvedByStd_via_workspace_some (uniformCubicWorkSet_disjoint n)
    (uniformCubicMatMulProg_solves_at_six_log hW A B hA hB).toStd
    ⟨true, m_w, written_f, hws⟩

/-- **Uniform `O(1)`-Workspace Tightness Along `shortWordSchedule γ n` (Including `γ = 0`)**:
For every schedule exponent `γ : ℝ` and every dimension `n : ℕ`, the single fixed `37`-instruction
program `uniformCubicMatMulProg.map Instr.toStd` satisfies
`IntMatMulSolvedByStdWorkspace uniformCubicWorkSet` (`card = 15`) at word length
`shortWordSchedule γ n` in `uniformCubicTime n = 10 + 4 n + 9 n² + 13 n³` steps. -/
theorem uniformCubicMatMulProg_solvesStdWorkspace_at_shortWordSchedule (γ : ℝ) {n : ℕ}
    (A B : Fin n → Fin n → Int)
    (hA : ∀ i k, (A i k).natAbs ≤ n)
    (hB : ∀ k j, (B k j).natAbs ≤ n) :
    IntMatMulSolvedByStdWorkspace uniformCubicWorkSet A B
      (uniformCubicMatMulProg.map Instr.toStd) (shortWordSchedule γ n) (uniformCubicTime n) :=
  uniformCubicMatMulProg_solvesStdWorkspace_at_six_log
    (by unfold shortWordSchedule; exact Nat.le_max_left _ _) A B hA hB

/-- **Certified Non-Vacuity of `obliviousControl_minimalInstr_mul_and_steps_lower` on the Fixed
Uniform Solver `uniformCubicMatMulProg`**:
For every `n : ℕ` and `W ≥ 6 * (Nat.log2 n + 1)`, the single fixed `37`-instruction uniform solver
`uniformCubicMatMulProg` executes a single input-independent control-and-address trace `tr` across
all `{0, 1}`-valued `n × n` matrix pairs `(A, B)`, satisfying the unrestricted-workspace lower bounds
`2 * n ^ 2 - n ≤ traceNonlinearCount tr` and
`3 * n ^ 2 - n + 1 ≤ uniformCubicTime n + uniformCubicMatMulProg.length`. -/
theorem uniformCubicMatMulProg_controlTrace_oblivious {n W : ℕ}
    (hW : 6 * (Nat.log2 n + 1) ≤ W) :
    ∃ tr : List TraceEvent,
      (∀ A B : Fin n → Fin n → Int,
        (∀ i k, A i k = 0 ∨ A i k = 1) →
        (∀ k j, B k j = 0 ∨ B k j = 1) →
        IntMatMulProblem.SolvedBy (n := n) (A, B) uniformCubicMatMulProg W (uniformCubicTime n) ∧
          execControlTrace (uniformCubicMatMulProg.map Instr.toStd) (uniformCubicTime n) 0
            (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) = some tr) ∧
      2 * n ^ 2 - n ≤ traceNonlinearCount tr ∧
      3 * n ^ 2 - n + 1 ≤ uniformCubicTime n + uniformCubicMatMulProg.length := by
  obtain ⟨tr, hcore⟩ :=
    uniformCubic_workspace_and_trace_core (n := n) (W := W) (addrW_of_six_log hW)
  have hsol : ∀ A B : Fin n → Fin n → Int,
      (∀ i k, A i k = 0 ∨ A i k = 1) →
      (∀ k j, B k j = 0 ∨ B k j = 1) →
      IntMatMulProblem.SolvedBy (n := n) (A, B) uniformCubicMatMulProg W (uniformCubicTime n) ∧
        execControlTrace (uniformCubicMatMulProg.map Instr.toStd) (uniformCubicTime n) 0
          (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) = some tr := by
    intro A B hA hB
    have hA_le : ∀ i k, (A i k).natAbs ≤ n := fun i k => by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact i.elim0)
      rcases hA i k with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simpa using hn1
    have hB_le : ∀ k j, (B k j).natAbs ≤ n := fun k j => by
      have hn1 : 1 ≤ n := Nat.pos_of_ne_zero (fun h0 => by subst h0; exact k.elim0)
      rcases hB k j with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simpa using hn1
    exact ⟨uniformCubicMatMulProg_solves_at_six_log hW A B hA_le hB_le, (hcore A B).2⟩
  have hW1 : 1 ≤ W := by
    have : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
    omega
  exact ⟨tr, hsol,
    obliviousControl_minimalInstr_mul_and_steps_lower hW1 uniformCubicMatMulProg tr hsol⟩

/-! ### `uniformQuadraticMatMulProg κ`: Fixed-Program `O(n)`-Workspace Tightness (`4 n + 100` Words) -/

private lemma ws_run_static_at {W : ℕ} (Work : Finset Int) (n : ℕ)
    (P P₀ B P₂ : List StdInstr) (pc₀ pc₁ lenB : ℕ)
    (hP : P = P₀ ++ B ++ P₂) (hpc₀ : P₀.length = pc₀) (hlenB : B.length = lenB)
    (hpc₁ : pc₀ + lenB = pc₁)
    (hB : ∀ ins ∈ B, isStaticWorkRegInstr Work ins)
    (m : Int → BitVec W) :
    ∃ m' : Int → BitVec W,
      runStraightLine B m = some m' ∧
      ∀ (t : ℕ) (w : Finset Int),
        execStdWorkspaceFull Work n P (lenB + t) pc₀ m w =
          execStdWorkspaceFull Work n P t pc₁ m' w := by
  subst hP; subst hpc₀; subst hlenB; subst hpc₁
  obtain ⟨m', hrun, _⟩ := execStdWorkspaceFull_staticWork_block (n := n) Work P₀ B P₂ hB 0 m ∅
  refine ⟨m', hrun, fun t w => ?_⟩
  obtain ⟨m'', hrun'', hex⟩ := execStdWorkspaceFull_staticWork_block (n := n) Work P₀ B P₂ hB t m w
  have heq : m'' = m' := Option.some.inj (hrun''.symm.trans hrun)
  subst heq
  exact hex

private lemma ws_run_counted_at {W n : ℕ} (Work : Finset Int)
    (P P₀ body P₂ : List StdInstr) (pc₀ pc_b pc₁ : ℕ)
    (rIdx rOne rBound rCond : Int)
    (hP : P = P₀ ++ countedLoopStd rIdx rOne rBound rCond pc₀ body ++ P₂)
    (hpc₀ : P₀.length = pc₀) (hpc_b : pc₀ + 1 + body.length = pc_b)
    (hpc₁ : pc₀ + (body.length + 4) = pc₁)
    (h_ne1 : rCond ≠ rIdx) (h_ne2 : rCond ≠ rOne) (h_ne3 : rCond ≠ rBound)
    (h_ne4 : rIdx ≠ rOne) (h_ne5 : rIdx ≠ rBound)
    (hrIdxW : rIdx ∈ Work) (hrCondW : rCond ∈ Work)
    (hrIdxNeg : rIdx < 0) (hrOneNeg : rOne < 0) (hrBoundNeg : rBound < 0) (hrCondNeg : rCond < 0)
    {N t_body : ℕ} (hN_pos : 0 < N) (hNW : 2 * (N + 1) ≤ 2 ^ W)
    (Inv : ℕ → (Int → BitVec W) → Finset Int → Prop)
    (hBody : ∀ (idx : ℕ) (m : Int → BitVec W) (written : Finset Int),
      idx < N → Inv idx m written →
      ∃ (m_b : Int → BitVec W) (written_b : Finset Int),
        (∀ t_rem : ℕ,
          execStdWorkspaceFull Work n P (t_body + t_rem) (pc₀ + 1) m written =
            execStdWorkspaceFull Work n P t_rem pc_b m_b written_b) ∧
        m_b rIdx = BitVec.ofInt W (idx : Int) ∧
        m_b rOne = BitVec.ofInt W 1 ∧
        m_b rBound = BitVec.ofInt W (N : Int) ∧
        Inv (idx + 1)
          (fun x =>
            if x = rCond then BitVec.ofInt W (((idx + 1 : ℕ) : Int) - (N : Int))
            else if x = rIdx then BitVec.ofInt W ((idx + 1 : ℕ) : Int)
            else m_b x)
          written_b)
    (m_init : Int → BitVec W) (written₀ : Finset Int)
    (hInit_inv : Inv 0 (fun x => if x = rIdx then BitVec.ofInt W 0 else m_init x) written₀) :
    ∃ (m_end : Int → BitVec W) (written_end : Finset Int),
      Inv N m_end written_end ∧
      ∀ t_after : ℕ,
        execStdWorkspaceFull Work n P ((1 + N * (t_body + 3)) + t_after) pc₀ m_init written₀ =
          execStdWorkspaceFull Work n P t_after pc₁ m_end written_end := by
  subst hpc₀; subst hpc_b; subst hpc₁; subst hP
  exact execStdWorkspaceFull_counted_loop Work P₀ body P₂ rIdx rOne rBound rCond
    h_ne1 h_ne2 h_ne3 h_ne4 h_ne5 hrIdxW hrCondW hrIdxNeg hrOneNeg hrBoundNeg hrCondNeg
    hN_pos hNW Inv hBody m_init written₀ hInit_inv

/-- `O(n)`-word scratch workspace `[-(100 + 4 n), -1]` (`4 n + 100` words) used by the single fixed
`131`-instruction uniform linear-word quadratic-time solver `uniformQuadraticMatMulProg κ`. -/
def uniformQuadWorkSet (n : ℕ) : Finset Int :=
  Finset.Icc (-((100 + 4 * n : ℕ) : Int)) (-1)

@[simp]
lemma card_uniformQuadWorkSet (n : ℕ) :
    (uniformQuadWorkSet n).card = 4 * n + 100 := by
  dsimp [uniformQuadWorkSet]
  rw [Int.card_Icc]
  omega

private lemma uniformQuadWorkSet_disjoint (n : ℕ) :
    ∀ a ∈ uniformQuadWorkSet n, isMatMulInAddr n a = false ∧ isMatMulOutAddr n a = false := by
  intro a ha
  have hneg : a < 0 := by have := (Finset.mem_Icc.mp ha).2; omega
  refine ⟨?_, isMatMulOutAddr_false_of_neg hneg⟩
  unfold isMatMulInAddr; simp; omega

private def uqLogPrefix : List StdInstr :=
  [.const (-1) 0, .const (-2) 1, .load (-3) (-1), .sub (-7) (-1) (-3), .bltz (-7) 6, .accept,
   .mul (-4) (-3) (-3), .add (-5) (-2) (-4), .add (-6) (-5) (-4), .add (-10) (-3) (-2),
   .const (-8) 1, .const (-9) 2, .sub (-7) (-9) (-10), .bltz (-7) 16,
   .sub (-7) (-1) (-2), .bltz (-7) 19, .add (-8) (-8) (-2), .add (-9) (-9) (-9), .bltz (-7) 12]

private def uqParamSetup (κ : ℕ) : List StdInstr :=
  [.const (-25) κ, .mul (-25) (-25) (-8), .shl (-11) (-2) (-25), .const (-25) (2 * κ + 1),
   .mul (-12) (-25) (-8), .const (-25) 3, .add (-12) (-12) (-25), .shl (-13) (-2) (-12),
   .sub (-14) (-13) (-2), .sub (-25) (-3) (-2), .mul (-15) (-25) (-12),
   .mul (-25) (-11) (-11), .mul (-16) (-3) (-25)]

private def uqRowTailArith : List StdInstr :=
  [.add (-24) (-24) (-11), .add (-21) (-21) (-24), .mul (-25) (-24) (-22),
   .add (-20) (-20) (-25), .mul (-22) (-22) (-13)]

private def uqRowInner : List StdInstr :=
  [.mul (-23) (-17) (-3), .add (-23) (-23) (-19), .add (-23) (-2) (-23), .load (-24) (-23)] ++
    uqRowTailArith

private def uqRowStore : List StdInstr :=
  [.const (-25) 100, .add (-25) (-25) (-17), .sub (-23) (-1) (-25), .store (-23) (-20),
   .add (-25) (-25) (-3), .sub (-23) (-1) (-25), .store (-23) (-21)]

private def uqColInner : List StdInstr :=
  [.sub (-25) (-3) (-2), .sub (-25) (-25) (-19), .mul (-23) (-25) (-3),
   .add (-23) (-23) (-18), .add (-23) (-5) (-23), .load (-24) (-23)] ++ uqRowTailArith

private def uqColStore : List StdInstr :=
  [.const (-25) 100, .add (-25) (-25) (-3), .add (-25) (-25) (-3), .add (-25) (-25) (-18),
   .sub (-23) (-1) (-25), .store (-23) (-20),
   .add (-25) (-25) (-3), .sub (-23) (-1) (-25), .store (-23) (-21)]

private def uqExtractMidArith1 : List StdInstr :=
  [.mul (-24) (-20) (-22), .shr (-24) (-24) (-15), .bitAnd (-24) (-24) (-14),
   .mul (-25) (-11) (-21), .sub (-24) (-24) (-25)]

private def uqExtractMidArith2 : List StdInstr :=
  [.mul (-25) (-11) (-21), .sub (-24) (-24) (-25), .add (-24) (-24) (-16)]

private def uqExtractBody : List StdInstr :=
  [.const (-25) 100, .add (-25) (-25) (-17), .sub (-23) (-1) (-25), .load (-20) (-23),
   .add (-25) (-25) (-3), .sub (-23) (-1) (-25), .load (-21) (-23),
   .const (-25) 100, .add (-25) (-25) (-3), .add (-25) (-25) (-3), .add (-25) (-25) (-18),
   .sub (-23) (-1) (-25), .load (-22) (-23)] ++
  uqExtractMidArith1 ++
  [.const (-25) 100, .add (-25) (-25) (-3), .add (-25) (-25) (-3), .add (-25) (-25) (-3),
   .add (-25) (-25) (-18), .sub (-23) (-1) (-25), .load (-21) (-23)] ++
  uqExtractMidArith2 ++
  [.mul (-23) (-17) (-3), .add (-23) (-23) (-18), .add (-23) (-6) (-23), .store (-23) (-24)]

private def uqLoop1 : List StdInstr :=
  countedLoopStd (-17) (-2) (-3) (-7) 32
    ([.const (-20) 0, .const (-21) 0, .const (-22) 1] ++
      countedLoopStd (-19) (-2) (-3) (-7) 36 uqRowInner ++ uqRowStore)

private def uqLoop2 : List StdInstr :=
  countedLoopStd (-18) (-2) (-3) (-7) 59
    ([.const (-20) 0, .const (-21) 0, .const (-22) 1] ++
      countedLoopStd (-19) (-2) (-3) (-7) 63 uqColInner ++ uqColStore)

private def uqLoop3 : List StdInstr :=
  countedLoopStd (-17) (-2) (-3) (-7) 90
    (countedLoopStd (-18) (-2) (-3) (-7) 91 uqExtractBody)

private def uqProg (κ : ℕ) : List StdInstr :=
  uqLogPrefix ++ uqParamSetup κ ++ uqLoop1 ++ uqLoop2 ++ uqLoop3 ++ [.accept]

private lemma uniformQuadraticMatMulProg_eq_uq (κ : ℕ) :
    uniformQuadraticMatMulProg κ = uqProg κ := rfl

private def QCtrl {W : ℕ} (n : ℕ) (m : Int → BitVec W) : Prop :=
  m (-1) = BitVec.ofInt W 0 ∧
  m (-2) = BitVec.ofInt W 1 ∧
  m (-3) = BitVec.ofInt W (n : Int) ∧
  m (-4) = BitVec.ofInt W ((n * n : ℕ) : Int) ∧
  m (-5) = BitVec.ofInt W ((1 + n * n : ℕ) : Int) ∧
  m (-6) = BitVec.ofInt W ((1 + 2 * (n * n) : ℕ) : Int)

private lemma qCtrl_upd {W n : ℕ} {m : Int → BitVec W} {r : Int} {v : BitVec W}
    (hr : r ≤ -7) (h : QCtrl n m) :
    QCtrl n (fun x => if x = r then v else m x) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨by simp [show (-1 : Int) ≠ r by omega, h1],
    by simp [show (-2 : Int) ≠ r by omega, h2],
    by simp [show (-3 : Int) ≠ r by omega, h3],
    by simp [show (-4 : Int) ≠ r by omega, h4],
    by simp [show (-5 : Int) ≠ r by omega, h5],
    by simp [show (-6 : Int) ≠ r by omega, h6]⟩

private lemma qCtrl_upd2 {W n : ℕ} {m : Int → BitVec W} {r1 r2 : Int} {v1 v2 : BitVec W}
    (hr1 : r1 ≤ -7) (hr2 : r2 ≤ -7) (h : QCtrl n m) :
    QCtrl n (fun x => if x = r1 then v1 else if x = r2 then v2 else m x) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨by simp [show (-1 : Int) ≠ r1 by omega, show (-1 : Int) ≠ r2 by omega, h1],
    by simp [show (-2 : Int) ≠ r1 by omega, show (-2 : Int) ≠ r2 by omega, h2],
    by simp [show (-3 : Int) ≠ r1 by omega, show (-3 : Int) ≠ r2 by omega, h3],
    by simp [show (-4 : Int) ≠ r1 by omega, show (-4 : Int) ≠ r2 by omega, h4],
    by simp [show (-5 : Int) ≠ r1 by omega, show (-5 : Int) ≠ r2 by omega, h5],
    by simp [show (-6 : Int) ≠ r1 by omega, show (-6 : Int) ≠ r2 by omega, h6]⟩

private lemma qCtrl_upd_scratch {W n : ℕ} {m : Int → BitVec W} {dst : Int} {v : BitVec W}
    (hdst : dst ≤ -7 ∨ 0 ≤ dst) (h : QCtrl n m) :
    QCtrl n (fun x => if x = dst then v else m x) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6⟩
  exact ⟨by simp [show (-1 : Int) ≠ dst by omega, h1],
    by simp [show (-2 : Int) ≠ dst by omega, h2],
    by simp [show (-3 : Int) ≠ dst by omega, h3],
    by simp [show (-4 : Int) ≠ dst by omega, h4],
    by simp [show (-5 : Int) ≠ dst by omega, h5],
    by simp [show (-6 : Int) ≠ dst by omega, h6]⟩

private lemma qCtrl_run {W n : ℕ} {B : List StdInstr} {m m' : Int → BitVec W}
    (a1 : B.all (doesNotWriteReg (-1)) = true)
    (a2 : B.all (doesNotWriteReg (-2)) = true)
    (a3 : B.all (doesNotWriteReg (-3)) = true)
    (a4 : B.all (doesNotWriteReg (-4)) = true)
    (a5 : B.all (doesNotWriteReg (-5)) = true)
    (a6 : B.all (doesNotWriteReg (-6)) = true)
    (hrun : runStraightLine B m = some m') (h : QCtrl n m) :
    QCtrl n m' := by
  rcases h with ⟨c1, c2, c3, c4, c5, c6⟩
  exact ⟨(runStraightLine_preserves_of_all (-1) B m m' a1 hrun).trans c1,
    (runStraightLine_preserves_of_all (-2) B m m' a2 hrun).trans c2,
    (runStraightLine_preserves_of_all (-3) B m m' a3 hrun).trans c3,
    (runStraightLine_preserves_of_all (-4) B m m' a4 hrun).trans c4,
    (runStraightLine_preserves_of_all (-5) B m m' a5 hrun).trans c5,
    (runStraightLine_preserves_of_all (-6) B m m' a6 hrun).trans c6⟩

private lemma uq_reg_mem {n : ℕ} (r : Int) (h1 : -25 ≤ r) (h2 : r ≤ -1) :
    r ∈ uniformQuadWorkSet n :=
  Finset.mem_Icc.mpr ⟨by omega, h2⟩

private lemma uq_static_rowArith (n : ℕ) :
    ∀ ins ∈ uqRowTailArith, isStaticWorkRegInstr (uniformQuadWorkSet n) ins := by
  intro ins hins
  simp only [uqRowTailArith, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨uq_reg_mem _ (by omega) (by omega), by omega, by omega⟩

private lemma uq_static_ext1 (n : ℕ) :
    ∀ ins ∈ uqExtractMidArith1, isStaticWorkRegInstr (uniformQuadWorkSet n) ins := by
  intro ins hins
  simp only [uqExtractMidArith1, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨uq_reg_mem _ (by omega) (by omega), by omega, by omega⟩

private lemma uq_static_ext2 (n : ℕ) :
    ∀ ins ∈ uqExtractMidArith2, isStaticWorkRegInstr (uniformQuadWorkSet n) ins := by
  intro ins hins
  simp only [uqExtractMidArith2, List.mem_cons, List.not_mem_nil, or_false] at hins
  rcases hins with rfl | rfl | rfl <;>
    exact ⟨uq_reg_mem _ (by omega) (by omega), by omega, by omega⟩

private lemma uq_phase0_log {κ n W : ℕ} (hn_pos : 0 < n)
    (h4L_W : 2 * (4 * 2 ^ (Nat.log2 n + 1) + 2) ≤ 2 ^ W)
    (hNW : 2 * (n + 1) ≤ 2 ^ W)
    (m₀ : Int → BitVec W) (hm₀_0 : m₀ 0 = BitVec.ofInt W (n : Int)) :
    ∃ m₁₉ : Int → BitVec W,
      QCtrl n m₁₉ ∧
      ∀ t_rem : ℕ,
        execStdWorkspaceFull (uniformQuadWorkSet n) n (uqProg κ)
          ((15 + 5 * Nat.log2 n) + t_rem) 0 m₀ ∅ =
        execStdWorkspaceFull (uniformQuadWorkSet n) n (uqProg κ) t_rem 19 m₁₉ ∅ := by
  let Work := uniformQuadWorkSet n
  let P := uqProg κ
  let L := Nat.log2 n + 1
  have hn_lt_2L : n < 2 ^ L := Nat.lt_log2_self
  have h2_log_le : 2 ^ Nat.log2 n ≤ n := Nat.log2_self_le (by omega)
  have hz_toInt : (BitVec.ofInt W 0).toInt = 0 :=
    toInt_ofInt_of_two_mul_le (by simp; omega)
  have hneg1_toInt : (BitVec.ofInt W (-1)).toInt = -1 :=
    toInt_ofInt_of_two_mul_le (by simp; omega)
  have hneg_n_toInt : (BitVec.ofInt W (-(n : Int))).toInt = -(n : Int) := by
    apply toInt_ofInt_of_two_mul_le
    rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
  let s1 : Int → BitVec W := fun x => if x = -1 then BitVec.ofNat W 0 else m₀ x
  let s2 : Int → BitVec W := fun x => if x = -2 then BitVec.ofNat W 1 else s1 x
  let s3 : Int → BitVec W := fun x => if x = -3 then s2 (s2 (-1)).toInt else s2 x
  let s4 : Int → BitVec W := fun x => if x = -7 then s3 (-1) - s3 (-3) else s3 x
  let s7 : Int → BitVec W := fun x => if x = -4 then s4 (-3) * s4 (-3) else s4 x
  let s8 : Int → BitVec W := fun x => if x = -5 then s7 (-2) + s7 (-4) else s7 x
  let s9 : Int → BitVec W := fun x => if x = -6 then s8 (-5) + s8 (-4) else s8 x
  let s10 : Int → BitVec W := fun x => if x = -10 then s9 (-3) + s9 (-2) else s9 x
  let s11 : Int → BitVec W := fun x => if x = -8 then BitVec.ofNat W 1 else s10 x
  let s12 : Int → BitVec W := fun x => if x = -9 then BitVec.ofNat W 2 else s11 x
  have hs2_z : s2 (-1) = BitVec.ofInt W 0 := rfl
  have hs2_z_int : (s2 (-1)).toInt = 0 := by rw [hs2_z, hz_toInt]
  have hs3_N : s3 (-3) = BitVec.ofInt W (n : Int) := by
    dsimp [s3]; rw [hs2_z_int]; exact hm₀_0
  have hs4_c : (s4 (-7)).toInt = -(n : Int) := by
    have h1 : s3 (-1) = BitVec.ofInt W 0 := rfl
    dsimp [s4]; rw [h1, hs3_N, ← bitvec_ofInt_sub, zero_sub, hneg_n_toInt]
  have hstep11 : ∀ t_rem : ℕ,
      execStdWorkspaceFull Work n P (11 + t_rem) 0 m₀ ∅ =
        execStdWorkspaceFull Work n P t_rem 12 s12 ∅ := by
    intro t_rem
    have ht : 11 + t_rem = t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
    rw [ht]
    rw [ws_step_const (P := P) rfl (uq_reg_mem (-1) (by omega) (by omega))]
    change execStdWorkspaceFull Work n P _ 1 s1 ∅ = _
    rw [ws_step_const (P := P) rfl (uq_reg_mem (-2) (by omega) (by omega))]
    change execStdWorkspaceFull Work n P _ 2 s2 ∅ = _
    rw [ws_step_load (P := P) rfl (uq_reg_mem (-3) (by omega) (by omega)) (by omega)
      (by rw [hs2_z_int]; omega)]
    change execStdWorkspaceFull Work n P _ 3 s3 ∅ = _
    rw [ws_step_sub (P := P) rfl (uq_reg_mem (-7) (by omega) (by omega)) (by omega) (by omega)]
    change execStdWorkspaceFull Work n P _ 4 s4 ∅ = _
    rw [ws_step_bltz (P := P) (l := 6) rfl (by omega), hs4_c]
    simp only [eq_true (by omega : -(n : Int) < 0), ↓reduceIte]
    rw [ws_step_mul (P := P) rfl (uq_reg_mem (-4) (by omega) (by omega)) (by omega) (by omega)]
    change execStdWorkspaceFull Work n P _ 7 s7 ∅ = _
    rw [ws_step_add (P := P) rfl (uq_reg_mem (-5) (by omega) (by omega)) (by omega) (by omega)]
    change execStdWorkspaceFull Work n P _ 8 s8 ∅ = _
    rw [ws_step_add (P := P) rfl (uq_reg_mem (-6) (by omega) (by omega)) (by omega) (by omega)]
    change execStdWorkspaceFull Work n P _ 9 s9 ∅ = _
    rw [ws_step_add (P := P) rfl (uq_reg_mem (-10) (by omega) (by omega)) (by omega) (by omega)]
    change execStdWorkspaceFull Work n P _ 10 s10 ∅ = _
    rw [ws_step_const (P := P) rfl (uq_reg_mem (-8) (by omega) (by omega))]
    change execStdWorkspaceFull Work n P _ 11 s11 ∅ = _
    rw [ws_step_const (P := P) rfl (uq_reg_mem (-9) (by omega) (by omega))]
  have hs7_4 : s7 (-4) = BitVec.ofInt W ((n * n : ℕ) : Int) := by
    change s4 (-3) * s4 (-3) = _
    have h4_3 : s4 (-3) = BitVec.ofInt W (n : Int) := hs3_N
    rw [h4_3, ← BitVec.ofInt_mul]; congr 1
  have hs8_5 : s8 (-5) = BitVec.ofInt W ((1 + n * n : ℕ) : Int) := by
    change s7 (-2) + s7 (-4) = _
    have h7_2 : s7 (-2) = BitVec.ofInt W 1 := rfl
    rw [h7_2, hs7_4, ← BitVec.ofInt_add]; congr 1
  have hs9_6 : s9 (-6) = BitVec.ofInt W ((1 + 2 * (n * n) : ℕ) : Int) := by
    change s8 (-5) + s8 (-4) = _
    have h8_4 : s8 (-4) = BitVec.ofInt W ((n * n : ℕ) : Int) := hs7_4
    rw [hs8_5, h8_4, ← BitVec.ofInt_add]; congr 1; push_cast; ring
  have hQs12 : QCtrl n s12 :=
    qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega)
      ⟨rfl, rfl, hs3_N, hs7_4, hs8_5, hs9_6⟩))
  have hs12_10 : s12 (-10) = BitVec.ofInt W ((n + 1 : ℕ) : Int) := by
    change s9 (-3) + s9 (-2) = _
    have hN : s9 (-3) = BitVec.ofInt W (n : Int) := hs3_N
    have h1 : s9 (-2) = BitVec.ofInt W 1 := rfl
    rw [hN, h1, ← BitVec.ofInt_add]; congr 1
  let LogInv (curL : ℕ) (m : Int → BitVec W) : Prop :=
    QCtrl n m ∧
    m (-10) = BitVec.ofInt W ((n + 1 : ℕ) : Int) ∧
    m (-8) = BitVec.ofInt W (curL : Int) ∧
    m (-9) = BitVec.ofInt W ((2 ^ curL : ℕ) : Int)
  have hlog_iter : ∀ (rem : ℕ), rem ≤ Nat.log2 n →
      ∀ m : Int → BitVec W, LogInv (L - rem) m →
      ∃ m₁₉ : Int → BitVec W,
        QCtrl n m₁₉ ∧
        ∀ t_rem : ℕ,
          execStdWorkspaceFull Work n P ((5 * rem + 4) + t_rem) 12 m ∅ =
            execStdWorkspaceFull Work n P t_rem 19 m₁₉ ∅ := by
    intro rem
    induction rem with
    | zero =>
      intro _ m ⟨hQm, hN1, _, hP⟩
      rw [Nat.sub_zero] at hP
      let mc1 : Int → BitVec W := fun x => if x = -7 then m (-9) - m (-10) else m x
      let mc2 : Int → BitVec W := fun x => if x = -7 then mc1 (-1) - mc1 (-2) else mc1 x
      have hc1 : (mc1 (-7)).toInt = ((2 ^ L : ℕ) : Int) - ((n + 1 : ℕ) : Int) := by
        change (m (-9) - m (-10)).toInt = _
        rw [hP, hN1, ← bitvec_ofInt_sub]
        apply toInt_ofInt_of_two_mul_le
        have : (((2 ^ L : ℕ) : Int) - ((n + 1 : ℕ) : Int)).natAbs ≤ 2 ^ L := by omega
        dsimp only [L] at *; omega
      have hc2 : (mc2 (-7)).toInt = -1 := by
        change (mc1 (-1) - mc1 (-2)).toInt = -1
        have h1 : mc1 (-1) = BitVec.ofInt W 0 := hQm.1
        have h2 : mc1 (-2) = BitVec.ofInt W 1 := hQm.2.1
        rw [h1, h2, ← bitvec_ofInt_sub, zero_sub, hneg1_toInt]
      refine ⟨mc2, qCtrl_upd (by omega) (qCtrl_upd (by omega) hQm), fun t_rem => ?_⟩
      have ht : (5 * 0 + 4) + t_rem = t_rem + 1 + 1 + 1 + 1 := by omega
      rw [ht]
      rw [ws_step_sub (P := P) rfl (uq_reg_mem (-7) (by omega) (by omega)) (by omega) (by omega)]
      change execStdWorkspaceFull Work n P (t_rem + 1 + 1 + 1) 13 mc1 ∅ = _
      rw [ws_step_bltz (P := P) (l := 16) rfl (by omega), hc1]
      simp only [eq_false (by omega : ¬ (((2 ^ L : ℕ) : Int) - ((n + 1 : ℕ) : Int) < 0)),
        ↓reduceIte]
      rw [ws_step_sub (P := P) rfl (uq_reg_mem (-7) (by omega) (by omega)) (by omega) (by omega)]
      change execStdWorkspaceFull Work n P (t_rem + 1) 15 mc2 ∅ = _
      rw [ws_step_bltz (P := P) (l := 19) rfl (by omega), hc2]
      simp only [eq_true (by omega : (-1 : Int) < 0), ↓reduceIte]
    | succ rem' ih =>
      intro hrem_le m ⟨hQm, hN1, hL_cur, hP_cur⟩
      set curL := L - (rem' + 1)
      have hcur_le : curL ≤ Nat.log2 n := by dsimp [curL, L]; omega
      have h2cur_le_n : 2 ^ curL ≤ n :=
        (Nat.pow_le_pow_right (by omega) hcur_le).trans h2_log_le
      let mc1 : Int → BitVec W := fun x => if x = -7 then m (-9) - m (-10) else m x
      let mc2 : Int → BitVec W := fun x => if x = -8 then mc1 (-8) + mc1 (-2) else mc1 x
      let mc3 : Int → BitVec W := fun x => if x = -9 then mc2 (-9) + mc2 (-9) else mc2 x
      have hc1_neg : (mc1 (-7)).toInt < 0 := by
        have hto : (mc1 (-7)).toInt = ((2 ^ curL : ℕ) : Int) - ((n + 1 : ℕ) : Int) := by
          change (m (-9) - m (-10)).toInt = _
          rw [hP_cur, hN1, ← bitvec_ofInt_sub]
          apply toInt_ofInt_of_two_mul_le
          have hpos : 1 ≤ 2 ^ curL := Nat.one_le_pow curL 2 (by omega)
          have hsub_eq :
              ((2 ^ curL : ℕ) : Int) - ((n + 1 : ℕ) : Int) =
                - ((n + 1 - 2 ^ curL : ℕ) : Int) := by
            rw [Nat.cast_sub (by omega : 2 ^ curL ≤ n + 1)]
            ring
          rw [hsub_eq, Int.natAbs_neg, Int.natAbs_natCast]
          exact (by omega : 2 * (n + 1 - 2 ^ curL + 1) ≤ 2 * (n + 1)).trans hNW
        rw [hto]; omega
      have hmc3_neg : (mc3 (-7)).toInt < 0 := hc1_neg
      have hnext_eq : curL + 1 = L - rem' := by dsimp [curL, L]; omega
      have hinv3 : LogInv (L - rem') mc3 := by
        rw [← hnext_eq]
        refine ⟨qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega) hQm)),
          hN1, ?_, ?_⟩
        · change mc1 (-8) + mc1 (-2) = _
          have h8 : mc1 (-8) = BitVec.ofInt W (curL : Int) := hL_cur
          have h2 : mc1 (-2) = BitVec.ofInt W 1 := hQm.2.1
          rw [h8, h2, ← BitVec.ofInt_add]; congr 1
        · change mc2 (-9) + mc2 (-9) = _
          have h9 : mc2 (-9) = BitVec.ofInt W ((2 ^ curL : ℕ) : Int) := hP_cur
          rw [h9, ← BitVec.ofInt_add]; congr 1; rw [pow_succ]; push_cast; ring
      obtain ⟨m₁₉, hQ19, hih⟩ := ih (Nat.le_of_succ_le hrem_le) mc3 hinv3
      refine ⟨m₁₉, hQ19, fun t_rem => ?_⟩
      have ht : (5 * (rem' + 1) + 4) + t_rem =
          ((5 * rem' + 4) + t_rem) + 1 + 1 + 1 + 1 + 1 := by omega
      rw [ht]
      rw [ws_step_sub (P := P) rfl (uq_reg_mem (-7) (by omega) (by omega)) (by omega) (by omega)]
      change execStdWorkspaceFull Work n P _ 13 mc1 ∅ = _
      rw [ws_step_bltz (P := P) (l := 16) rfl (by omega)]
      simp only [eq_true hc1_neg, ↓reduceIte]
      rw [ws_step_add (P := P) rfl (uq_reg_mem (-8) (by omega) (by omega)) (by omega) (by omega)]
      change execStdWorkspaceFull Work n P _ 17 mc2 ∅ = _
      rw [ws_step_add (P := P) rfl (uq_reg_mem (-9) (by omega) (by omega)) (by omega) (by omega)]
      change execStdWorkspaceFull Work n P _ 18 mc3 ∅ = _
      rw [ws_step_bltz (P := P) (l := 12) rfl (by omega)]
      simp only [eq_true hmc3_neg, ↓reduceIte]
      exact hih t_rem
  have hinit_log : LogInv (L - Nat.log2 n) s12 := by
    have hsub1 : L - Nat.log2 n = 1 := by dsimp [L]; omega
    rw [hsub1]
    exact ⟨hQs12, hs12_10, rfl, rfl⟩
  obtain ⟨m₁₉, hQ19, h19⟩ := hlog_iter (Nat.log2 n) le_rfl s12 hinit_log
  refine ⟨m₁₉, hQ19, fun t_rem => ?_⟩
  have ht_log : (15 + 5 * Nat.log2 n) + t_rem = 11 + ((5 * Nat.log2 n + 4) + t_rem) := by omega
  rw [ht_log, hstep11, h19]

private lemma uq_phase2_loop1 {κ n W : ℕ} (hn_pos : 0 < n)
    (hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W)
    (hScratchW : 2 * (100 + 4 * n + 2) ≤ 2 ^ W)
    (hNW : 2 * (n + 1) ≤ 2 ^ W)
    (m₃₂ : Int → BitVec W) (hQ32 : QCtrl n m₃₂) :
    ∃ m₅₉ : Int → BitVec W,
      QCtrl n m₅₉ ∧
      ∀ t_rem : ℕ,
        execStdWorkspaceFull (uniformQuadWorkSet n) n (uqProg κ)
          ((1 + n * ((11 + 12 * n) + 3)) + t_rem) 32 m₃₂ ∅ =
        execStdWorkspaceFull (uniformQuadWorkSet n) n (uqProg κ) t_rem 59 m₅₉ ∅ := by
  let Work := uniformQuadWorkSet n
  let P := uqProg κ
  have hW_mem : ∀ r : Int, -((100 + 4 * n : ℕ) : Int) ≤ r → r ≤ -1 → r ∈ Work :=
    fun _ h1 h2 => Finset.mem_Icc.mpr ⟨h1, h2⟩
  let P₀_1 := uqLogPrefix ++ uqParamSetup κ
  let body1 := [.const (-20) 0, .const (-21) 0, .const (-22) 1] ++
    countedLoopStd (-19) (-2) (-3) (-7) 36 uqRowInner ++ uqRowStore
  let P₂_1 := uqLoop2 ++ uqLoop3 ++ [.accept]
  let Inv1 (i : ℕ) (m : Int → BitVec W) (w : Finset Int) : Prop :=
    QCtrl n m ∧ m (-17) = BitVec.ofInt W (i : Int) ∧ w = ∅
  obtain ⟨m₅₉, w₅₉, ⟨hQ59, _, hw59⟩, hL1⟩ :=
    ws_run_counted_at Work P P₀_1 body1 P₂_1 32 56 59 (-17) (-2) (-3) (-7)
      rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (uq_reg_mem (-17) (by omega) (by omega)) (uq_reg_mem (-7) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)
      hn_pos hNW Inv1
      (fun i m w hi ⟨hQm, hIm, hwm⟩ => by
        subst hwm
        let c1 : Int → BitVec W := fun x => if x = -20 then BitVec.ofNat W 0 else m x
        let c2 : Int → BitVec W := fun x => if x = -21 then BitVec.ofNat W 0 else c1 x
        let c3 : Int → BitVec W := fun x => if x = -22 then BitVec.ofNat W 1 else c2 x
        have hQc3 : QCtrl n c3 := qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega) hQm))
        have hIc3 : c3 (-17) = BitVec.ofInt W (i : Int) := hIm
        let P₀_1k := P₀_1 ++
          [StdInstr.sub (-17) (-2) (-2), .const (-20) 0, .const (-21) 0, .const (-22) 1]
        let P₂_1k := uqRowStore ++
          [StdInstr.add (-17) (-17) (-2), StdInstr.sub (-7) (-17) (-3), StdInstr.bltz (-7) 33] ++
          P₂_1
        let Inv1k (k : ℕ) (mk : Int → BitVec W) (wk : Finset Int) : Prop :=
          QCtrl n mk ∧ mk (-17) = BitVec.ofInt W (i : Int) ∧
          mk (-19) = BitVec.ofInt W (k : Int) ∧ wk = ∅
        obtain ⟨m_kend, w_kend, ⟨hQk, hIk, _, hwk⟩, hLk⟩ :=
          ws_run_counted_at Work P P₀_1k uqRowInner P₂_1k 36 46 49 (-19) (-2) (-3) (-7)
            rfl rfl rfl rfl
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (uq_reg_mem (-19) (by omega) (by omega)) (uq_reg_mem (-7) (by omega) (by omega))
            (by omega) (by omega) (by omega) (by omega)
            hn_pos hNW Inv1k
            (fun k mk wk hk ⟨hQmk, hImk, hKmk, hwmk⟩ => by
              subst hwmk
              let r1 : Int → BitVec W := fun x => if x = -23 then mk (-17) * mk (-3) else mk x
              let r2 : Int → BitVec W := fun x => if x = -23 then r1 (-23) + r1 (-19) else r1 x
              let r3 : Int → BitVec W := fun x => if x = -23 then r2 (-2) + r2 (-23) else r2 x
              let r4 : Int → BitVec W := fun x => if x = -24 then r3 (r3 (-23)).toInt else r3 x
              have hr3_le : (r3 (-23)).toInt ≤ ((2 * (n * n) : ℕ) : Int) := by
                have hval : r3 (-23) = BitVec.ofInt W (((1 + (i * n + k) : ℕ) : Int)) := by
                  change r2 (-2) + (mk (-17) * mk (-3) + r1 (-19)) = _
                  have h2_2 : r2 (-2) = BitVec.ofInt W 1 := hQmk.2.1
                  have h1_19 : r1 (-19) = BitVec.ofInt W (k : Int) := hKmk
                  rw [h2_2, hImk, hQmk.2.2.1, h1_19, ← BitVec.ofInt_mul, ← BitVec.ofInt_add,
                    ← BitVec.ofInt_add]
                  congr 1
                rw [hval, toInt_ofInt_of_two_mul_le (by
                  have : 1 + (i * n + k) ≤ n * n := by nlinarith
                  rw [Int.natAbs_natCast]; nlinarith)]
                exact Int.ofNat_le.mpr (by nlinarith)
              have hQr4 : QCtrl n r4 :=
                qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega)
                  (qCtrl_upd (by omega) hQmk)))
              have hIr4 : r4 (-17) = BitVec.ofInt W (i : Int) := hImk
              have hKr4 : r4 (-19) = BitVec.ofInt W (k : Int) := hKmk
              let pre_ra := P₀_1k ++ [StdInstr.sub (-19) (-2) (-2),
                .mul (-23) (-17) (-3), .add (-23) (-23) (-19),
                .add (-23) (-2) (-23), .load (-24) (-23)]
              let post_ra := [StdInstr.add (-19) (-19) (-2), StdInstr.sub (-7) (-19) (-3),
                StdInstr.bltz (-7) 37] ++ P₂_1k
              obtain ⟨r9, hrun_ra, hex_ra⟩ :=
                ws_run_static_at Work n P pre_ra uqRowTailArith post_ra 41 46 5
                  rfl rfl rfl rfl (uq_static_rowArith n) r4
              have hQr9 : QCtrl n r9 := qCtrl_run rfl rfl rfl rfl rfl rfl hrun_ra hQr4
              have hIr9 : r9 (-17) = BitVec.ofInt W (i : Int) :=
                (runStraightLine_preserves_of_all (-17) uqRowTailArith r4 r9 rfl hrun_ra).trans hIr4
              have hKr9 : r9 (-19) = BitVec.ofInt W (k : Int) :=
                (runStraightLine_preserves_of_all (-19) uqRowTailArith r4 r9 rfl hrun_ra).trans hKr4
              refine ⟨r9, ∅, fun t_rem => ?_, hKr9, hQr9.2.1, hQr9.2.2.1, ?_⟩
              · have ht9 : 9 + t_rem = (5 + t_rem) + 1 + 1 + 1 + 1 := by omega
                rw [ht9]
                rw [ws_step_mul (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                  (by omega) (by omega)]
                change execStdWorkspaceFull Work n P _ 38 r1 ∅ = _
                rw [ws_step_add (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                  (by omega) (by omega)]
                change execStdWorkspaceFull Work n P _ 39 r2 ∅ = _
                rw [ws_step_add (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                  (by omega) (by omega)]
                change execStdWorkspaceFull Work n P _ 40 r3 ∅ = _
                rw [ws_step_load (P := P) rfl (uq_reg_mem (-24) (by omega) (by omega))
                  (by omega) hr3_le]
                exact hex_ra t_rem ∅
              · exact ⟨qCtrl_upd2 (by omega) (by omega) hQr9, hIr9, by simp, rfl⟩)
            c3 ∅
            ⟨qCtrl_upd (by omega) hQc3, hIc3, rfl, rfl⟩
        subst hwk
        let st1 : Int → BitVec W := fun x => if x = -25 then BitVec.ofNat W 100 else m_kend x
        let st2 : Int → BitVec W := fun x => if x = -25 then st1 (-25) + st1 (-17) else st1 x
        let st3 : Int → BitVec W := fun x => if x = -23 then st2 (-1) - st2 (-25) else st2 x
        let st4 : Int → BitVec W :=
          fun x => if x = (st3 (-23)).toInt then st3 (-20) else st3 x
        let st5 : Int → BitVec W := fun x => if x = -25 then st4 (-25) + st4 (-3) else st4 x
        let st6 : Int → BitVec W := fun x => if x = -23 then st5 (-1) - st5 (-25) else st5 x
        let st7 : Int → BitVec W :=
          fun x => if x = (st6 (-23)).toInt then st6 (-21) else st6 x
        have hst2_25 : st2 (-25) = BitVec.ofInt W (((100 + i : ℕ) : Int)) := by
          change BitVec.ofInt W 100 + m_kend (-17) = _
          rw [hIk, ← BitVec.ofInt_add]; congr 1
        have hst3_to : (st3 (-23)).toInt = -(((100 + i : ℕ) : Int)) := by
          change (st2 (-1) - st2 (-25)).toInt = _
          have h1 : st2 (-1) = BitVec.ofInt W 0 := hQk.1
          rw [h1, hst2_25, ← bitvec_ofInt_sub, zero_sub]
          apply toInt_ofInt_of_two_mul_le
          rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
        have hst3_W : (st3 (-23)).toInt ∈ Work := by
          rw [hst3_to]; exact hW_mem _ (by omega) (by omega)
        have hst6_to : (st6 (-23)).toInt = -(((100 + i + n : ℕ) : Int)) := by
          have h4_25 : st4 (-25) = BitVec.ofInt W (((100 + i : ℕ) : Int)) := by
            dsimp [st4]
            simp only [hst3_to, show (-25 : Int) ≠ -(((100 + i : ℕ) : Int)) by omega, ↓reduceIte]
            exact hst2_25
          have h4_3 : st4 (-3) = BitVec.ofInt W (n : Int) := by
            dsimp [st4]
            simp only [hst3_to, show (-3 : Int) ≠ -(((100 + i : ℕ) : Int)) by omega, ↓reduceIte]
            exact hQk.2.2.1
          have h5_25 : st5 (-25) = BitVec.ofInt W (((100 + i + n : ℕ) : Int)) := by
            change st4 (-25) + st4 (-3) = _
            rw [h4_25, h4_3, ← BitVec.ofInt_add]; congr 1
          have h5_1 : st5 (-1) = BitVec.ofInt W 0 := by
            change st4 (-1) = _
            dsimp [st4]
            simp only [hst3_to, show (-1 : Int) ≠ -(((100 + i : ℕ) : Int)) by omega, ↓reduceIte]
            exact hQk.1
          change (st5 (-1) - st5 (-25)).toInt = _
          rw [h5_1, h5_25, ← bitvec_ofInt_sub, zero_sub]
          apply toInt_ofInt_of_two_mul_le
          rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
        have hst6_W : (st6 (-23)).toInt ∈ Work := by
          rw [hst6_to]; exact hW_mem _ (by omega) (by omega)
        have hQst7 : QCtrl n st7 :=
          qCtrl_upd_scratch (Or.inl (by rw [hst6_to]; omega))
            (qCtrl_upd (by omega) (qCtrl_upd (by omega)
              (qCtrl_upd_scratch (Or.inl (by rw [hst3_to]; omega))
                (qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega) hQk))))))
        have hIst7 : st7 (-17) = BitVec.ofInt W (i : Int) := by
          dsimp [st7]
          simp only [hst6_to, show (-17 : Int) ≠ -(((100 + i + n : ℕ) : Int)) by omega, ↓reduceIte]
          change st4 (-17) = _
          dsimp [st4]
          simp only [hst3_to, show (-17 : Int) ≠ -(((100 + i : ℕ) : Int)) by omega, ↓reduceIte]
          exact hIk
        refine ⟨st7, ∅, fun t_rem => ?_, hIst7, hQst7.2.1, hQst7.2.2.1,
          ⟨qCtrl_upd2 (by omega) (by omega) hQst7, by simp, rfl⟩⟩
        have ht1 : (11 + 12 * n) + t_rem =
            ((1 + n * (9 + 3)) + (t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1)) + 1 + 1 + 1 := by omega
        rw [ht1]
        rw [ws_step_const (P := P) rfl (uq_reg_mem (-20) (by omega) (by omega))]
        change execStdWorkspaceFull Work n P _ 34 c1 ∅ = _
        rw [ws_step_const (P := P) rfl (uq_reg_mem (-21) (by omega) (by omega))]
        change execStdWorkspaceFull Work n P _ 35 c2 ∅ = _
        rw [ws_step_const (P := P) rfl (uq_reg_mem (-22) (by omega) (by omega))]
        change execStdWorkspaceFull Work n P ((1 + n * (9 + 3)) + _) 36 c3 ∅ = _
        rw [hLk (t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1)]
        rw [ws_step_const (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))]
        change execStdWorkspaceFull Work n P _ 50 st1 ∅ = _
        rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 51 st2 ∅ = _
        rw [ws_step_sub (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 52 st3 ∅ = _
        rw [ws_step_store_work (P := P) rfl (by omega) (by omega) hst3_W]
        change execStdWorkspaceFull Work n P _ 53 st4 ∅ = _
        rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 54 st5 ∅ = _
        rw [ws_step_sub (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 55 st6 ∅ = _
        rw [ws_step_store_work (P := P) rfl (by omega) (by omega) hst6_W])
      m₃₂ ∅
      ⟨qCtrl_upd (by omega) hQ32, rfl, rfl⟩
  subst hw59
  exact ⟨m₅₉, hQ59, hL1⟩

private lemma uq_phase3_loop2 {κ n W : ℕ} (hn_pos : 0 < n)
    (hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W)
    (hScratchW : 2 * (100 + 4 * n + 2) ≤ 2 ^ W)
    (hNW : 2 * (n + 1) ≤ 2 ^ W)
    (m₅₉ : Int → BitVec W) (hQ59 : QCtrl n m₅₉) :
    ∃ m₉₀ : Int → BitVec W,
      QCtrl n m₉₀ ∧
      ∀ t_rem : ℕ,
        execStdWorkspaceFull (uniformQuadWorkSet n) n (uqProg κ)
          ((1 + n * ((13 + 14 * n) + 3)) + t_rem) 59 m₅₉ ∅ =
        execStdWorkspaceFull (uniformQuadWorkSet n) n (uqProg κ) t_rem 90 m₉₀ ∅ := by
  let Work := uniformQuadWorkSet n
  let P := uqProg κ
  have hW_mem : ∀ r : Int, -((100 + 4 * n : ℕ) : Int) ≤ r → r ≤ -1 → r ∈ Work :=
    fun _ h1 h2 => Finset.mem_Icc.mpr ⟨h1, h2⟩
  let P₀_2 := uqLogPrefix ++ uqParamSetup κ ++ uqLoop1
  let body2 := [.const (-20) 0, .const (-21) 0, .const (-22) 1] ++
    countedLoopStd (-19) (-2) (-3) (-7) 63 uqColInner ++ uqColStore
  let P₂_2 := uqLoop3 ++ [.accept]
  let Inv2 (j : ℕ) (m : Int → BitVec W) (w : Finset Int) : Prop :=
    QCtrl n m ∧ m (-18) = BitVec.ofInt W (j : Int) ∧ w = ∅
  obtain ⟨m₉₀, w₉₀, ⟨hQ90, _, hw90⟩, hL2⟩ :=
    ws_run_counted_at Work P P₀_2 body2 P₂_2 59 87 90 (-18) (-2) (-3) (-7)
      rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (uq_reg_mem (-18) (by omega) (by omega)) (uq_reg_mem (-7) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)
      hn_pos hNW Inv2
      (fun j m w hj ⟨hQm, hJm, hwm⟩ => by
        subst hwm
        let c1 : Int → BitVec W := fun x => if x = -20 then BitVec.ofNat W 0 else m x
        let c2 : Int → BitVec W := fun x => if x = -21 then BitVec.ofNat W 0 else c1 x
        let c3 : Int → BitVec W := fun x => if x = -22 then BitVec.ofNat W 1 else c2 x
        have hQc3 : QCtrl n c3 := qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega) hQm))
        have hJc3 : c3 (-18) = BitVec.ofInt W (j : Int) := hJm
        let P₀_2k := P₀_2 ++
          [StdInstr.sub (-18) (-2) (-2), .const (-20) 0, .const (-21) 0, .const (-22) 1]
        let P₂_2k := uqColStore ++
          [StdInstr.add (-18) (-18) (-2), StdInstr.sub (-7) (-18) (-3), StdInstr.bltz (-7) 60] ++
          P₂_2
        let Inv2k (k : ℕ) (mk : Int → BitVec W) (wk : Finset Int) : Prop :=
          QCtrl n mk ∧ mk (-18) = BitVec.ofInt W (j : Int) ∧
          mk (-19) = BitVec.ofInt W (k : Int) ∧ wk = ∅
        obtain ⟨m_kend, w_kend, ⟨hQk, hJk, _, hwk⟩, hLk⟩ :=
          ws_run_counted_at Work P P₀_2k uqColInner P₂_2k 63 75 78 (-19) (-2) (-3) (-7)
            rfl rfl rfl rfl
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (uq_reg_mem (-19) (by omega) (by omega)) (uq_reg_mem (-7) (by omega) (by omega))
            (by omega) (by omega) (by omega) (by omega)
            hn_pos hNW Inv2k
            (fun k mk wk hk ⟨hQmk, hJmk, hKmk, hwmk⟩ => by
              subst hwmk
              let r1 : Int → BitVec W := fun x => if x = -25 then mk (-3) - mk (-2) else mk x
              let r2 : Int → BitVec W := fun x => if x = -25 then r1 (-25) - r1 (-19) else r1 x
              let r3 : Int → BitVec W := fun x => if x = -23 then r2 (-25) * r2 (-3) else r2 x
              let r4 : Int → BitVec W := fun x => if x = -23 then r3 (-23) + r3 (-18) else r3 x
              let r5 : Int → BitVec W := fun x => if x = -23 then r4 (-5) + r4 (-23) else r4 x
              let r6 : Int → BitVec W := fun x => if x = -24 then r5 (r5 (-23)).toInt else r5 x
              have hr5_le : (r5 (-23)).toInt ≤ ((2 * (n * n) : ℕ) : Int) := by
                have hsub_nk : ((n : Int) - 1 - (k : Int)) = (((n - 1 - k : ℕ) : Int)) := by omega
                have hval : r5 (-23) =
                    BitVec.ofInt W (((1 + n * n + ((n - 1 - k) * n + j) : ℕ) : Int)) := by
                  change mk (-5) + (((mk (-3) - mk (-2)) - mk (-19)) * mk (-3) + mk (-18)) = _
                  rw [hQmk.2.2.2.2.1, hQmk.2.2.1, hQmk.2.1, hKmk, hJmk, ← bitvec_ofInt_sub,
                    ← bitvec_ofInt_sub, hsub_nk, ← BitVec.ofInt_mul, ← BitVec.ofInt_add,
                    ← BitVec.ofInt_add]
                  congr 1
                rw [hval, toInt_ofInt_of_two_mul_le (by
                  have : n - 1 - k < n := by omega
                  have : 1 + n * n + ((n - 1 - k) * n + j) ≤ 2 * (n * n) := by nlinarith
                  rw [Int.natAbs_natCast]; nlinarith)]
                have : n - 1 - k < n := by omega
                exact Int.ofNat_le.mpr (by nlinarith)
              have hQr6 : QCtrl n r6 :=
                qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega)
                  (qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega) hQmk)))))
              have hJr6 : r6 (-18) = BitVec.ofInt W (j : Int) := hJmk
              have hKr6 : r6 (-19) = BitVec.ofInt W (k : Int) := hKmk
              let pre_ca := P₀_2k ++ [StdInstr.sub (-19) (-2) (-2),
                .sub (-25) (-3) (-2), .sub (-25) (-25) (-19), .mul (-23) (-25) (-3),
                .add (-23) (-23) (-18), .add (-23) (-5) (-23), .load (-24) (-23)]
              let post_ca := [StdInstr.add (-19) (-19) (-2), StdInstr.sub (-7) (-19) (-3),
                StdInstr.bltz (-7) 64] ++ P₂_2k
              obtain ⟨r11, hrun_ca, hex_ca⟩ :=
                ws_run_static_at Work n P pre_ca uqRowTailArith post_ca 70 75 5
                  rfl rfl rfl rfl (uq_static_rowArith n) r6
              have hQr11 : QCtrl n r11 := qCtrl_run rfl rfl rfl rfl rfl rfl hrun_ca hQr6
              have hJr11 : r11 (-18) = BitVec.ofInt W (j : Int) :=
                (runStraightLine_preserves_of_all (-18) uqRowTailArith r6 r11 rfl hrun_ca).trans hJr6
              have hKr11 : r11 (-19) = BitVec.ofInt W (k : Int) :=
                (runStraightLine_preserves_of_all (-19) uqRowTailArith r6 r11 rfl hrun_ca).trans hKr6
              refine ⟨r11, ∅, fun t_rem => ?_, hKr11, hQr11.2.1, hQr11.2.2.1,
                ⟨qCtrl_upd2 (by omega) (by omega) hQr11, hJr11, by simp, rfl⟩⟩
              have ht11 : 11 + t_rem = (5 + t_rem) + 1 + 1 + 1 + 1 + 1 + 1 := by omega
              rw [ht11]
              rw [ws_step_sub (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 65 r1 ∅ = _
              rw [ws_step_sub (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 66 r2 ∅ = _
              rw [ws_step_mul (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 67 r3 ∅ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 68 r4 ∅ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 69 r5 ∅ = _
              rw [ws_step_load (P := P) rfl (uq_reg_mem (-24) (by omega) (by omega))
                (by omega) hr5_le]
              exact hex_ca t_rem ∅)
            c3 ∅
            ⟨qCtrl_upd (by omega) hQc3, hJc3, rfl, rfl⟩
        subst hwk
        let st1 : Int → BitVec W := fun x => if x = -25 then BitVec.ofNat W 100 else m_kend x
        let st2 : Int → BitVec W := fun x => if x = -25 then st1 (-25) + st1 (-3) else st1 x
        let st3 : Int → BitVec W := fun x => if x = -25 then st2 (-25) + st2 (-3) else st2 x
        let st4 : Int → BitVec W := fun x => if x = -25 then st3 (-25) + st3 (-18) else st3 x
        let st5 : Int → BitVec W := fun x => if x = -23 then st4 (-1) - st4 (-25) else st4 x
        let st6 : Int → BitVec W :=
          fun x => if x = (st5 (-23)).toInt then st5 (-20) else st5 x
        let st7 : Int → BitVec W := fun x => if x = -25 then st6 (-25) + st6 (-3) else st6 x
        let st8 : Int → BitVec W := fun x => if x = -23 then st7 (-1) - st7 (-25) else st7 x
        let st9 : Int → BitVec W :=
          fun x => if x = (st8 (-23)).toInt then st8 (-21) else st8 x
        have hst4_25 : st4 (-25) = BitVec.ofInt W (((100 + 2 * n + j : ℕ) : Int)) := by
          change ((BitVec.ofInt W 100 + m_kend (-3)) + m_kend (-3)) + m_kend (-18) = _
          rw [hQk.2.2.1, hJk, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
          congr 1; push_cast; ring
        have hst5_to : (st5 (-23)).toInt = -(((100 + 2 * n + j : ℕ) : Int)) := by
          change (st4 (-1) - st4 (-25)).toInt = _
          have h1 : st4 (-1) = BitVec.ofInt W 0 := hQk.1
          rw [h1, hst4_25, ← bitvec_ofInt_sub, zero_sub]
          apply toInt_ofInt_of_two_mul_le
          rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
        have hst5_W : (st5 (-23)).toInt ∈ Work := by
          rw [hst5_to]; exact hW_mem _ (by omega) (by omega)
        have hst8_to : (st8 (-23)).toInt = -(((100 + 3 * n + j : ℕ) : Int)) := by
          have h6_25 : st6 (-25) = BitVec.ofInt W (((100 + 2 * n + j : ℕ) : Int)) := by
            dsimp [st6]
            simp only [hst5_to, show (-25 : Int) ≠ -(((100 + 2 * n + j : ℕ) : Int)) by omega,
              ↓reduceIte]
            exact hst4_25
          have h6_3 : st6 (-3) = BitVec.ofInt W (n : Int) := by
            dsimp [st6]
            simp only [hst5_to, show (-3 : Int) ≠ -(((100 + 2 * n + j : ℕ) : Int)) by omega,
              ↓reduceIte]
            exact hQk.2.2.1
          have h7_25 : st7 (-25) = BitVec.ofInt W (((100 + 3 * n + j : ℕ) : Int)) := by
            change st6 (-25) + st6 (-3) = _
            rw [h6_25, h6_3, ← BitVec.ofInt_add]; congr 1; push_cast; ring
          have h7_1 : st7 (-1) = BitVec.ofInt W 0 := by
            change st6 (-1) = _
            dsimp [st6]
            simp only [hst5_to, show (-1 : Int) ≠ -(((100 + 2 * n + j : ℕ) : Int)) by omega,
              ↓reduceIte]
            exact hQk.1
          change (st7 (-1) - st7 (-25)).toInt = _
          rw [h7_1, h7_25, ← bitvec_ofInt_sub, zero_sub]
          apply toInt_ofInt_of_two_mul_le
          rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
        have hst8_W : (st8 (-23)).toInt ∈ Work := by
          rw [hst8_to]; exact hW_mem _ (by omega) (by omega)
        have hQst9 : QCtrl n st9 :=
          qCtrl_upd_scratch (Or.inl (by rw [hst8_to]; omega))
            (qCtrl_upd (by omega) (qCtrl_upd (by omega)
              (qCtrl_upd_scratch (Or.inl (by rw [hst5_to]; omega))
                (qCtrl_upd (by omega) (qCtrl_upd (by omega)
                  (qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega) hQk))))))))
        have hJst9 : st9 (-18) = BitVec.ofInt W (j : Int) := by
          dsimp [st9]
          simp only [hst8_to, show (-18 : Int) ≠ -(((100 + 3 * n + j : ℕ) : Int)) by omega,
            ↓reduceIte]
          change st6 (-18) = _
          dsimp [st6]
          simp only [hst5_to, show (-18 : Int) ≠ -(((100 + 2 * n + j : ℕ) : Int)) by omega,
            ↓reduceIte]
          exact hJk
        refine ⟨st9, ∅, fun t_rem => ?_, hJst9, hQst9.2.1, hQst9.2.2.1,
          ⟨qCtrl_upd2 (by omega) (by omega) hQst9, by simp, rfl⟩⟩
        have ht2 : (13 + 14 * n) + t_rem =
            ((1 + n * (11 + 3)) + (t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) +
              1 + 1 + 1 := by omega
        rw [ht2]
        rw [ws_step_const (P := P) rfl (uq_reg_mem (-20) (by omega) (by omega))]
        change execStdWorkspaceFull Work n P _ 61 c1 ∅ = _
        rw [ws_step_const (P := P) rfl (uq_reg_mem (-21) (by omega) (by omega))]
        change execStdWorkspaceFull Work n P _ 62 c2 ∅ = _
        rw [ws_step_const (P := P) rfl (uq_reg_mem (-22) (by omega) (by omega))]
        change execStdWorkspaceFull Work n P ((1 + n * (11 + 3)) + _) 63 c3 ∅ = _
        rw [hLk (t_rem + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)]
        rw [ws_step_const (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))]
        change execStdWorkspaceFull Work n P _ 79 st1 ∅ = _
        rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 80 st2 ∅ = _
        rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 81 st3 ∅ = _
        rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 82 st4 ∅ = _
        rw [ws_step_sub (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 83 st5 ∅ = _
        rw [ws_step_store_work (P := P) rfl (by omega) (by omega) hst5_W]
        change execStdWorkspaceFull Work n P _ 84 st6 ∅ = _
        rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 85 st7 ∅ = _
        rw [ws_step_sub (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
          (by omega) (by omega)]
        change execStdWorkspaceFull Work n P _ 86 st8 ∅ = _
        rw [ws_step_store_work (P := P) rfl (by omega) (by omega) hst8_W])
      m₅₉ ∅
      ⟨qCtrl_upd (by omega) hQ59, rfl, rfl⟩
  subst hw90
  exact ⟨m₉₀, hQ90, hL2⟩

private lemma uq_phase4_loop3 {κ n W : ℕ} (hn_pos : 0 < n)
    (hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W)
    (hScratchW : 2 * (100 + 4 * n + 2) ≤ 2 ^ W)
    (hNW : 2 * (n + 1) ≤ 2 ^ W)
    (m₉₀ : Int → BitVec W) (hQ90 : QCtrl n m₉₀) :
    ∃ (m₁₃₀ : Int → BitVec W) (w₁₃₀ : Finset Int),
      execStdWorkspaceFull (uniformQuadWorkSet n) n (uqProg κ)
        ((1 + n * ((1 + 35 * n) + 3)) + 1) 90 m₉₀ ∅ =
      some (true, m₁₃₀, w₁₃₀) := by
  let Work := uniformQuadWorkSet n
  let P := uqProg κ
  have hW_neg : ∀ x ∈ Work, x < 0 := fun x hx => by
    have := (Finset.mem_Icc.mp hx).2; omega
  let P₀_3 := uqLogPrefix ++ uqParamSetup κ ++ uqLoop1 ++ uqLoop2
  let body3 := countedLoopStd (-18) (-2) (-3) (-7) 91 uqExtractBody
  let Inv3 (i : ℕ) (m : Int → BitVec W) (w : Finset Int) : Prop :=
    QCtrl n m ∧ m (-17) = BitVec.ofInt W (i : Int) ∧ w = outWrittenUpTo n (i * n)
  obtain ⟨m₁₃₀, w₁₃₀, _, hL3⟩ :=
    ws_run_counted_at Work P P₀_3 body3 [.accept] 90 127 130 (-17) (-2) (-3) (-7)
      rfl rfl rfl rfl
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (uq_reg_mem (-17) (by omega) (by omega)) (uq_reg_mem (-7) (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega)
      hn_pos hNW Inv3
      (fun i m w hi ⟨hQm, hIm, hwm⟩ => by
        subst hwm
        let P₀_3j := P₀_3 ++ [StdInstr.sub (-17) (-2) (-2)]
        let P₂_3j :=
          [StdInstr.add (-17) (-17) (-2), StdInstr.sub (-7) (-17) (-3), StdInstr.bltz (-7) 91,
           StdInstr.accept]
        let Inv3j (j : ℕ) (mj : Int → BitVec W) (wj : Finset Int) : Prop :=
          QCtrl n mj ∧ mj (-17) = BitVec.ofInt W (i : Int) ∧
          mj (-18) = BitVec.ofInt W (j : Int) ∧ wj = outWrittenUpTo n (i * n + j)
        obtain ⟨m_jend, w_jend, ⟨hQj, hIj, _, hwj⟩, hLj⟩ :=
          ws_run_counted_at Work P P₀_3j uqExtractBody P₂_3j 91 124 127 (-18) (-2) (-3) (-7)
            rfl rfl rfl rfl
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (uq_reg_mem (-18) (by omega) (by omega)) (uq_reg_mem (-7) (by omega) (by omega))
            (by omega) (by omega) (by omega) (by omega)
            hn_pos hNW Inv3j
            (fun j mj wj hj ⟨hQmj, hImj, hJmj, hwmj⟩ => by
              subst hwmj
              let e1 : Int → BitVec W := fun x => if x = -25 then BitVec.ofNat W 100 else mj x
              let e2 : Int → BitVec W := fun x => if x = -25 then e1 (-25) + e1 (-17) else e1 x
              let e3 : Int → BitVec W := fun x => if x = -23 then e2 (-1) - e2 (-25) else e2 x
              let e4 : Int → BitVec W := fun x => if x = -20 then e3 (e3 (-23)).toInt else e3 x
              let e5 : Int → BitVec W := fun x => if x = -25 then e4 (-25) + e4 (-3) else e4 x
              let e6 : Int → BitVec W := fun x => if x = -23 then e5 (-1) - e5 (-25) else e5 x
              let e7 : Int → BitVec W := fun x => if x = -21 then e6 (e6 (-23)).toInt else e6 x
              let e8 : Int → BitVec W := fun x => if x = -25 then BitVec.ofNat W 100 else e7 x
              let e9 : Int → BitVec W := fun x => if x = -25 then e8 (-25) + e8 (-3) else e8 x
              let e10 : Int → BitVec W := fun x => if x = -25 then e9 (-25) + e9 (-3) else e9 x
              let e11 : Int → BitVec W := fun x => if x = -25 then e10 (-25) + e10 (-18) else e10 x
              let e12 : Int → BitVec W := fun x => if x = -23 then e11 (-1) - e11 (-25) else e11 x
              let e13 : Int → BitVec W :=
                fun x => if x = -22 then e12 (e12 (-23)).toInt else e12 x
              have he2_25 : e2 (-25) = BitVec.ofInt W (((100 + i : ℕ) : Int)) := by
                change BitVec.ofInt W 100 + mj (-17) = _
                rw [hImj, ← BitVec.ofInt_add]; congr 1
              have he3_le : (e3 (-23)).toInt ≤ ((2 * (n * n) : ℕ) : Int) := by
                have h1 : e2 (-1) = BitVec.ofInt W 0 := hQmj.1
                have hto : (e3 (-23)).toInt = -(((100 + i : ℕ) : Int)) := by
                  change (e2 (-1) - e2 (-25)).toInt = _
                  rw [h1, he2_25, ← bitvec_ofInt_sub, zero_sub]
                  apply toInt_ofInt_of_two_mul_le
                  rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
                rw [hto]; omega
              have he6_le : (e6 (-23)).toInt ≤ ((2 * (n * n) : ℕ) : Int) := by
                have h5_25 : e5 (-25) = BitVec.ofInt W (((100 + i + n : ℕ) : Int)) := by
                  change e2 (-25) + mj (-3) = _
                  rw [he2_25, hQmj.2.2.1, ← BitVec.ofInt_add]; congr 1
                have h5_1 : e5 (-1) = BitVec.ofInt W 0 := hQmj.1
                have hto : (e6 (-23)).toInt = -(((100 + i + n : ℕ) : Int)) := by
                  change (e5 (-1) - e5 (-25)).toInt = _
                  rw [h5_1, h5_25, ← bitvec_ofInt_sub, zero_sub]
                  apply toInt_ofInt_of_two_mul_le
                  rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
                rw [hto]; omega
              have he12_le : (e12 (-23)).toInt ≤ ((2 * (n * n) : ℕ) : Int) := by
                have h11_25 : e11 (-25) = BitVec.ofInt W (((100 + 2 * n + j : ℕ) : Int)) := by
                  change ((BitVec.ofInt W 100 + mj (-3)) + mj (-3)) + mj (-18) = _
                  rw [hQmj.2.2.1, hJmj, ← BitVec.ofInt_add, ← BitVec.ofInt_add, ← BitVec.ofInt_add]
                  congr 1; push_cast; ring
                have h11_1 : e11 (-1) = BitVec.ofInt W 0 := hQmj.1
                have hto : (e12 (-23)).toInt = -(((100 + 2 * n + j : ℕ) : Int)) := by
                  change (e11 (-1) - e11 (-25)).toInt = _
                  rw [h11_1, h11_25, ← bitvec_ofInt_sub, zero_sub]
                  apply toInt_ofInt_of_two_mul_le
                  rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
                rw [hto]; omega
              have hQe13 : QCtrl n e13 :=
                qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega)
                  (qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega)
                    (qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega)
                      (qCtrl_upd (by omega) (qCtrl_upd (by omega)
                        (qCtrl_upd (by omega) (qCtrl_upd (by omega) hQmj))))))))))))
              have hIe13 : e13 (-17) = BitVec.ofInt W (i : Int) := hImj
              have hJe13 : e13 (-18) = BitVec.ofInt W (j : Int) := hJmj
              let pre_e1 := P₀_3j ++ [StdInstr.sub (-18) (-2) (-2),
                .const (-25) 100, .add (-25) (-25) (-17), .sub (-23) (-1) (-25), .load (-20) (-23),
                .add (-25) (-25) (-3), .sub (-23) (-1) (-25), .load (-21) (-23),
                .const (-25) 100, .add (-25) (-25) (-3), .add (-25) (-25) (-3),
                .add (-25) (-25) (-18), .sub (-23) (-1) (-25), .load (-22) (-23)]
              let tail_e1 :=
                [.const (-25) 100, .add (-25) (-25) (-3), .add (-25) (-25) (-3),
                 .add (-25) (-25) (-3), .add (-25) (-25) (-18), .sub (-23) (-1) (-25),
                 .load (-21) (-23)] ++
                uqExtractMidArith2 ++
                [.mul (-23) (-17) (-3), .add (-23) (-23) (-18), .add (-23) (-6) (-23),
                 .store (-23) (-24)] ++
                [StdInstr.add (-18) (-18) (-2), StdInstr.sub (-7) (-18) (-3),
                 StdInstr.bltz (-7) 92] ++ P₂_3j
              obtain ⟨e18, hrun_e1, hex_e1⟩ :=
                ws_run_static_at Work n P pre_e1 uqExtractMidArith1 tail_e1 105 110 5
                  rfl rfl rfl rfl (uq_static_ext1 n) e13
              have hQe18 : QCtrl n e18 := qCtrl_run rfl rfl rfl rfl rfl rfl hrun_e1 hQe13
              have hIe18 : e18 (-17) = BitVec.ofInt W (i : Int) :=
                (runStraightLine_preserves_of_all (-17) uqExtractMidArith1 e13 e18 rfl
                  hrun_e1).trans hIe13
              have hJe18 : e18 (-18) = BitVec.ofInt W (j : Int) :=
                (runStraightLine_preserves_of_all (-18) uqExtractMidArith1 e13 e18 rfl
                  hrun_e1).trans hJe13
              let e19 : Int → BitVec W := fun x => if x = -25 then BitVec.ofNat W 100 else e18 x
              let e20 : Int → BitVec W := fun x => if x = -25 then e19 (-25) + e19 (-3) else e19 x
              let e21 : Int → BitVec W := fun x => if x = -25 then e20 (-25) + e20 (-3) else e20 x
              let e22 : Int → BitVec W := fun x => if x = -25 then e21 (-25) + e21 (-3) else e21 x
              let e23 : Int → BitVec W := fun x => if x = -25 then e22 (-25) + e22 (-18) else e22 x
              let e24 : Int → BitVec W := fun x => if x = -23 then e23 (-1) - e23 (-25) else e23 x
              let e25 : Int → BitVec W :=
                fun x => if x = -21 then e24 (e24 (-23)).toInt else e24 x
              have he24_le : (e24 (-23)).toInt ≤ ((2 * (n * n) : ℕ) : Int) := by
                have h23_25 : e23 (-25) = BitVec.ofInt W (((100 + 3 * n + j : ℕ) : Int)) := by
                  change (((BitVec.ofInt W 100 + e18 (-3)) + e18 (-3)) + e18 (-3)) + e18 (-18) = _
                  rw [hQe18.2.2.1, hJe18, ← BitVec.ofInt_add, ← BitVec.ofInt_add,
                    ← BitVec.ofInt_add, ← BitVec.ofInt_add]
                  congr 1; push_cast; ring
                have h23_1 : e23 (-1) = BitVec.ofInt W 0 := hQe18.1
                have hto : (e24 (-23)).toInt = -(((100 + 3 * n + j : ℕ) : Int)) := by
                  change (e23 (-1) - e23 (-25)).toInt = _
                  rw [h23_1, h23_25, ← bitvec_ofInt_sub, zero_sub]
                  apply toInt_ofInt_of_two_mul_le
                  rw [Int.natAbs_neg, Int.natAbs_natCast]; omega
                rw [hto]; omega
              have hQe25 : QCtrl n e25 :=
                qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega)
                  (qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega)
                    (qCtrl_upd (by omega) hQe18))))))
              have hIe25 : e25 (-17) = BitVec.ofInt W (i : Int) := hIe18
              have hJe25 : e25 (-18) = BitVec.ofInt W (j : Int) := hJe18
              let pre_e2 := pre_e1 ++ uqExtractMidArith1 ++
                [.const (-25) 100, .add (-25) (-25) (-3), .add (-25) (-25) (-3),
                 .add (-25) (-25) (-3), .add (-25) (-25) (-18), .sub (-23) (-1) (-25),
                 .load (-21) (-23)]
              let tail_e2 :=
                [.mul (-23) (-17) (-3), .add (-23) (-23) (-18), .add (-23) (-6) (-23),
                 .store (-23) (-24)] ++
                [StdInstr.add (-18) (-18) (-2), StdInstr.sub (-7) (-18) (-3),
                 StdInstr.bltz (-7) 92] ++ P₂_3j
              obtain ⟨e28, hrun_e2, hex_e2⟩ :=
                ws_run_static_at Work n P pre_e2 uqExtractMidArith2 tail_e2 117 120 3
                  rfl rfl rfl rfl (uq_static_ext2 n) e25
              have hQe28 : QCtrl n e28 := qCtrl_run rfl rfl rfl rfl rfl rfl hrun_e2 hQe25
              have hIe28 : e28 (-17) = BitVec.ofInt W (i : Int) :=
                (runStraightLine_preserves_of_all (-17) uqExtractMidArith2 e25 e28 rfl
                  hrun_e2).trans hIe25
              have hJe28 : e28 (-18) = BitVec.ofInt W (j : Int) :=
                (runStraightLine_preserves_of_all (-18) uqExtractMidArith2 e25 e28 rfl
                  hrun_e2).trans hJe25
              let e29 : Int → BitVec W := fun x => if x = -23 then e28 (-17) * e28 (-3) else e28 x
              let e30 : Int → BitVec W := fun x => if x = -23 then e29 (-23) + e29 (-18) else e29 x
              let e31 : Int → BitVec W := fun x => if x = -23 then e30 (-6) + e30 (-23) else e30 x
              let dst : Int := ((1 + 2 * (n * n) + (i * n + j) : ℕ) : Int)
              let e32 : Int → BitVec W := fun x => if x = dst then e31 (-24) else e31 x
              have hij_lt : i * n + j < n * n := by nlinarith
              have he31_addr : (e31 (-23)).toInt = dst := by
                have hval : e31 (-23) = BitVec.ofInt W dst := by
                  change e28 (-6) + (e28 (-17) * e28 (-3) + e28 (-18)) = BitVec.ofInt W dst
                  rw [hQe28.2.2.2.2.2, hIe28, hQe28.2.2.1, hJe28, ← BitVec.ofInt_mul,
                    ← BitVec.ofInt_add, ← BitVec.ofInt_add]
                  congr 1
                rw [hval]
                apply toInt_ofInt_of_two_mul_le
                rw [show dst = ((1 + 2 * (n * n) + (i * n + j) : ℕ) : Int) from rfl, Int.natAbs_natCast]; nlinarith
              have hQe32 : QCtrl n e32 :=
                qCtrl_upd_scratch (Or.inr (by dsimp [dst]; omega))
                  (qCtrl_upd (by omega) (qCtrl_upd (by omega) (qCtrl_upd (by omega) hQe28)))
              have hIe32 : e32 (-17) = BitVec.ofInt W (i : Int) := by
                have hne : ¬ ((-17 : Int) = dst) := by dsimp [dst]; omega
                change (if (-17 : Int) = dst then e31 (-24) else e31 (-17)) = _
                simp only [eq_false hne, ↓reduceIte]
                exact hIe28
              have hJe32 : e32 (-18) = BitVec.ofInt W (j : Int) := by
                have hne : ¬ ((-18 : Int) = dst) := by dsimp [dst]; omega
                change (if (-18 : Int) = dst then e31 (-24) else e31 (-18)) = _
                simp only [eq_false hne, ↓reduceIte]
                exact hJe28
              refine ⟨e32, outWrittenUpTo n (i * n + (j + 1)), fun t_rem => ?_,
                hJe32, hQe32.2.1, hQe32.2.2.1,
                ⟨qCtrl_upd2 (by omega) (by omega) hQe32, hIe32, by simp, rfl⟩⟩
              have ht32 : 32 + t_rem =
                  (5 + ((3 + (t_rem + 1 + 1 + 1 + 1)) + 1 + 1 + 1 + 1 + 1 + 1 + 1)) +
                    1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1 := by omega
              rw [ht32]
              rw [ws_step_const (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))]
              change execStdWorkspaceFull Work n P _ 93 e1 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 94 e2 _ = _
              rw [ws_step_sub (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 95 e3 _ = _
              rw [ws_step_load (P := P) rfl (uq_reg_mem (-20) (by omega) (by omega))
                (by omega) he3_le]
              change execStdWorkspaceFull Work n P _ 96 e4 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 97 e5 _ = _
              rw [ws_step_sub (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 98 e6 _ = _
              rw [ws_step_load (P := P) rfl (uq_reg_mem (-21) (by omega) (by omega))
                (by omega) he6_le]
              change execStdWorkspaceFull Work n P _ 99 e7 _ = _
              rw [ws_step_const (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))]
              change execStdWorkspaceFull Work n P _ 100 e8 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 101 e9 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 102 e10 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 103 e11 _ = _
              rw [ws_step_sub (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 104 e12 _ = _
              rw [ws_step_load (P := P) rfl (uq_reg_mem (-22) (by omega) (by omega))
                (by omega) he12_le]
              change execStdWorkspaceFull Work n P (5 + _) 105 e13 _ = _
              rw [hex_e1 ((3 + (t_rem + 1 + 1 + 1 + 1)) + 1 + 1 + 1 + 1 + 1 + 1 + 1)
                (outWrittenUpTo n (i * n + j))]
              rw [ws_step_const (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))]
              change execStdWorkspaceFull Work n P _ 111 e19 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 112 e20 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 113 e21 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 114 e22 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-25) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 115 e23 _ = _
              rw [ws_step_sub (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 116 e24 _ = _
              rw [ws_step_load (P := P) rfl (uq_reg_mem (-21) (by omega) (by omega))
                (by omega) he24_le]
              change execStdWorkspaceFull Work n P (3 + _) 117 e25 _ = _
              rw [hex_e2 (t_rem + 1 + 1 + 1 + 1) (outWrittenUpTo n (i * n + j))]
              rw [ws_step_mul (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 121 e29 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 122 e30 _ = _
              rw [ws_step_add (P := P) rfl (uq_reg_mem (-23) (by omega) (by omega))
                (by omega) (by omega)]
              change execStdWorkspaceFull Work n P _ 123 e31 _ = _
              rcases ws_tr_step_store_out (Work := Work) (n := n) (P := P)
                (t := t_rem) (pc := 123) (idx := i * n + j) (m := e31) hW_neg
                rfl (by omega) (by omega) hij_lt he31_addr with ⟨hw_st, _⟩
              have hidx_assoc : i * n + j + 1 = i * n + (j + 1) := by omega
              rw [hidx_assoc] at hw_st
              exact hw_st)
            m (outWrittenUpTo n (i * n))
            ⟨qCtrl_upd (by omega) hQm, hIm, rfl, by simp⟩
        have hmul_succ : i * n + n = (i + 1) * n := by ring
        rw [hmul_succ] at hwj
        subst hwj
        exact ⟨m_jend, outWrittenUpTo n ((i + 1) * n), hLj, hIj, hQj.2.1, hQj.2.2.1,
          ⟨qCtrl_upd2 (by omega) (by omega) hQj, by simp, rfl⟩⟩)
      m₉₀ ∅
      ⟨qCtrl_upd (by omega) hQ90, rfl, by simp [outWrittenUpTo_zero]⟩
  refine ⟨m₁₃₀, w₁₃₀, ?_⟩
  have hmul35 : 35 * n = n * (32 + 3) := by ring
  change execStdWorkspaceFull Work n P ((1 + n * ((1 + 35 * n) + 3)) + 1) 90 m₉₀ ∅ = _
  rw [hmul35, hL3 1]
  have hg130 : P.getD 130 .reject = .accept := rfl
  rw [execStdWorkspaceFull, hg130]

private theorem uniformQuadratic_execStdWorkspaceFull_some {κ n W : ℕ}
    (hW : (4 * κ + 12) * n * (Nat.log2 n + 1) ≤ W)
    (A B : Fin n → Fin n → Int) :
    ∃ (v : Bool) (m_w : Int → BitVec W) (written_f : Finset Int),
      execStdWorkspaceFull (uniformQuadWorkSet n) n (uniformQuadraticMatMulProg κ)
        (uniformQuadraticTime n) 0
        (loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))) ∅ =
      some (v, m_w, written_f) := by
  let Work := uniformQuadWorkSet n
  let P := uqProg κ
  rw [uniformQuadraticMatMulProg_eq_uq κ]
  let m₀ := loadWords W ((n : Int) :: IntMatMulProblem.input (A, B))
  have hm₀_0 : m₀ 0 = BitVec.ofInt W (n : Int) := by simp [m₀, loadWords]
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · let s1 : Int → BitVec W := fun x => if x = -1 then BitVec.ofNat W 0 else m₀ x
    let s2 : Int → BitVec W := fun x => if x = -2 then BitVec.ofNat W 1 else s1 x
    let s3 : Int → BitVec W := fun x => if x = -3 then s2 (s2 (-1)).toInt else s2 x
    let s4 : Int → BitVec W := fun x => if x = -7 then s3 (-1) - s3 (-3) else s3 x
    have hs2_z : (s2 (-1)).toInt = 0 := BitVec.toInt_zero
    have hs4_not_neg : ¬ ((s4 (-7)).toInt < 0) := by
      have hs3_1 : s3 (-1) = 0#W := rfl
      have hs3_3 : s3 (-3) = 0#W := by
        dsimp [s3]; rw [hs2_z]; exact hm₀_0
      change ¬ (((s3 (-1) - s3 (-3)).toInt) < 0)
      rw [hs3_1, hs3_3, BitVec.sub_self, BitVec.toInt_zero]; omega
    have hg5 : P.getD 5 .reject = .accept := rfl
    have hws6 : execStdWorkspaceFull Work 0 P 6 0 m₀ ∅ = some (true, s4, ∅) := by
      rw [ws_step_const (P := P) rfl (uq_reg_mem (-1) (by omega) (by omega))]
      change execStdWorkspaceFull Work 0 P 5 1 s1 ∅ = _
      rw [ws_step_const (P := P) rfl (uq_reg_mem (-2) (by omega) (by omega))]
      change execStdWorkspaceFull Work 0 P 4 2 s2 ∅ = _
      rw [ws_step_load (P := P) rfl (uq_reg_mem (-3) (by omega) (by omega)) (by omega)
        (by rw [hs2_z]; simp)]
      change execStdWorkspaceFull Work 0 P 3 3 s3 ∅ = _
      rw [ws_step_sub (P := P) rfl (uq_reg_mem (-7) (by omega) (by omega)) (by omega) (by omega)]
      change execStdWorkspaceFull Work 0 P 2 4 s4 ∅ = _
      rw [ws_step_bltz (P := P) (l := 6) rfl (by omega)]
      simp only [eq_false hs4_not_neg, ↓reduceIte]
      rw [execStdWorkspaceFull, hg5]
    exact ⟨true, s4, ∅, execStdWorkspaceFull_mono Work 0 P
      (by unfold uniformQuadraticTime; omega) 0 m₀ ∅ hws6⟩
  · have hL_pos : 1 ≤ Nat.log2 n + 1 := Nat.succ_pos _
    have hn_lt_2L : n < 2 ^ (Nat.log2 n + 1) := Nat.lt_log2_self
    have h12L_W : 12 * (Nat.log2 n + 1) ≤ W := by
      have : 12 * 1 * (Nat.log2 n + 1) ≤ (4 * κ + 12) * n * (Nat.log2 n + 1) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) hn_pos)
      omega
    have h1024_pow : 1024 * (2 ^ (Nat.log2 n + 1)) ^ 2 ≤ 2 ^ W := by
      have h2L : 2 ≤ 2 ^ (Nat.log2 n + 1) := calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right (by omega) hL_pos
      have h10 : 1024 ≤ (2 ^ (Nat.log2 n + 1)) ^ 10 := by
        calc 1024 = 2 ^ 10 := by decide
          _ ≤ (2 ^ (Nat.log2 n + 1)) ^ 10 := Nat.pow_le_pow_left h2L 10
      have h12 : (2 ^ (Nat.log2 n + 1)) ^ 12 ≤ 2 ^ W := by
        rw [← pow_mul, mul_comm (Nat.log2 n + 1) 12]
        exact Nat.pow_le_pow_right (by omega) h12L_W
      calc 1024 * (2 ^ (Nat.log2 n + 1)) ^ 2
          ≤ (2 ^ (Nat.log2 n + 1)) ^ 10 * (2 ^ (Nat.log2 n + 1)) ^ 2 :=
            Nat.mul_le_mul_right _ h10
        _ = (2 ^ (Nat.log2 n + 1)) ^ 12 := by ring
        _ ≤ 2 ^ W := h12
    have h4L_W : 2 * (4 * 2 ^ (Nat.log2 n + 1) + 2) ≤ 2 ^ W := by
      have : 2 ≤ 2 ^ (Nat.log2 n + 1) := calc
        2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ (Nat.log2 n + 1) := Nat.pow_le_pow_right (by omega) hL_pos
      nlinarith
    have hAddrW : 2 * (3 * n ^ 2 + 2) ≤ 2 ^ W := by nlinarith
    have hScratchW : 2 * (100 + 4 * n + 2) ≤ 2 ^ W := by nlinarith
    have hNW : 2 * (n + 1) ≤ 2 ^ W := by nlinarith
    obtain ⟨m₁₉, hQ19, hstep_log⟩ := uq_phase0_log (κ := κ) hn_pos h4L_W hNW m₀ hm₀_0
    have hStatic_setup : ∀ ins ∈ uqParamSetup κ, isStaticWorkRegInstr Work ins := by
      intro ins hins
      simp only [uqParamSetup, List.mem_cons, List.not_mem_nil, or_false] at hins
      rcases hins with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        dsimp [isStaticWorkRegInstr]
        try exact uq_reg_mem _ (by omega) (by omega)
        try exact ⟨uq_reg_mem _ (by omega) (by omega), by omega, by omega⟩
    obtain ⟨m₃₂, hrun32, hstep_setup⟩ :=
      ws_run_static_at Work n P uqLogPrefix (uqParamSetup κ)
        (uqLoop1 ++ uqLoop2 ++ uqLoop3 ++ [.accept]) 19 32 13 rfl rfl rfl rfl hStatic_setup m₁₉
    have hQ32 : QCtrl n m₃₂ := qCtrl_run rfl rfl rfl rfl rfl rfl hrun32 hQ19
    obtain ⟨m₅₉, hQ59, hstep_loop1⟩ :=
      uq_phase2_loop1 (κ := κ) hn_pos hAddrW hScratchW hNW m₃₂ hQ32
    obtain ⟨m₉₀, hQ90, hstep_loop2⟩ :=
      uq_phase3_loop2 (κ := κ) hn_pos hAddrW hScratchW hNW m₅₉ hQ59
    obtain ⟨m₁₃₀, w₁₃₀, hstep_loop3⟩ :=
      uq_phase4_loop3 (κ := κ) hn_pos hAddrW hScratchW hNW m₉₀ hQ90
    let t_exact :=
      (15 + 5 * Nat.log2 n) +
        (13 + ((1 + n * ((11 + 12 * n) + 3)) +
          ((1 + n * ((13 + 14 * n) + 3)) + ((1 + n * ((1 + 35 * n) + 3)) + 1))))
    have hws_exact : execStdWorkspaceFull Work n P t_exact 0 m₀ ∅ =
        some (true, m₁₃₀, w₁₃₀) := by
      dsimp [t_exact]
      rw [hstep_log, hstep_setup _ ∅, hstep_loop1, hstep_loop2, hstep_loop3]
    have ht_le : t_exact ≤ uniformQuadraticTime n := by
      have hlog_le : Nat.log2 n ≤ n := Nat.log2_le_self n
      dsimp [t_exact, uniformQuadraticTime]
      nlinarith
    exact ⟨true, m₁₃₀, w₁₃₀, execStdWorkspaceFull_mono Work n P ht_le 0 m₀ ∅ hws_exact⟩

/-- **Fixed-Program `O(n)`-Workspace Tightness for `uniformQuadraticMatMulProg κ`**:
For every polynomial input bound `κ : ℕ`, every dimension `n : ℕ`, every linear word length
`W ≥ (4 * κ + 12) * n * (Nat.log2 n + 1)`, and all signed `[-n^κ, n^κ]`-bounded `n × n` integer
matrices `A, B`, the single fixed `131`-instruction uniform program `uniformQuadraticMatMulProg κ`
(independent of `n` and `W`) satisfies `IntMatMulSolvedByStdWorkspace (uniformQuadWorkSet n)` using
only `(uniformQuadWorkSet n).card = 4 * n + 100` (`O(n)`) workspace words in
`uniformQuadraticTime n = 100 * n ^ 2 + 100` (`O(n²)`) steps. -/
theorem uniformQuadraticMatMulProg_solvesStdWorkspace {κ n W : ℕ}
    (hW : (4 * κ + 12) * n * (Nat.log2 n + 1) ≤ W)
    (A B : Fin n → Fin n → Int)
    (hA : ∀ i k, (A i k).natAbs ≤ n ^ κ)
    (hB : ∀ k j, (B k j).natAbs ≤ n ^ κ) :
    IntMatMulSolvedByStdWorkspace (uniformQuadWorkSet n) A B
      (uniformQuadraticMatMulProg κ) W (uniformQuadraticTime n) :=
  upgrade_solvedByStd_via_workspace_some (uniformQuadWorkSet_disjoint n)
    (uniformQuadraticMatMulProg_solves_signed hW A B hA hB)
    (uniformQuadratic_execStdWorkspaceFull_some hW A B)

end TruthMines.BitLevelMatrixMultiplication
