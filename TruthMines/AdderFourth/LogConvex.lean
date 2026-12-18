module

public import TruthMines.AdderFourth.MatrixReduction
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Log-convexity and symmetry reduction for factored PSD kernels

Completes the general multi-dimensional reduction from `MatrixReduction.lean`:
for any factored reflection-invariant PSD kernel `κ : Kernel h m r` satisfying
the 1D operator bound `κ.Bounded a C` and exact attainment on the fair binomial
`bin (1/2)`, Gu's Conjecture 5.4 holds for `h + 1` i.i.d. copies on `{0, 1}^n`.
-/

@[expose] public section

noncomputable section

namespace TruthMines.AdderFourth

open Finset Function Real
open scoped Classical

open Core.InformationTheory Core.InformationTheory.BinaryAdder Core.Analysis.ReverseMinkowski ManyAdder

/-- Coordinatewise increment of an `Output h n` by a binary word `x : Word n`. -/
def addWord {h n : ℕ} (a : Output h n) (x : Word n) : Output (h + 1) n :=
  fun j ↦ step (a j) (x j)

/-- One-step additive convolution of a count distribution with a binary word law. -/
def conv {h n : ℕ} (f : Output h n → ℝ) (g : Word n → ℝ) (s : Output (h + 1) n) : ℝ :=
  ∑ a : Output h n, ∑ x : Word n, if addWord a x = s then f a * g x else 0

/-- Interpolated tuple of `h` laws: the first `k` are `p` and the rest are uniform. -/
def mix (h n k : ℕ) (p : Law (Word n)) : Laws h n :=
  fun i ↦ if i.val < k then p else Law.uniform (Word n)

/-- Output mass of the interpolated family `mix h n k p`. -/
def mixMass (h n k : ℕ) (p : Law (Word n)) : Output h n → ℝ :=
  mass (weights (mix h n k p))

private def splitLastInputs (h n : ℕ) : Inputs h n × Word n ≃ Inputs (h + 1) n where
  toFun z := Fin.snoc z.1 z.2
  invFun u := (Fin.init u, u (Fin.last h))
  left_inv z := Prod.ext (by simp) (by simp)
  right_inv u := Fin.snoc_init_self u

private def splitFirstInputs (h n : ℕ) : Inputs h n × Word n ≃ Inputs (h + 1) n where
  toFun z := Fin.cons z.2 z.1
  invFun u := (Fin.tail u, u 0)
  left_inv z := Prod.ext (by simp) (by simp)
  right_inv u := Fin.cons_self_tail u

private theorem output_snoc {h n : ℕ} (u : Inputs h n) (x : Word n) :
    output (Fin.snoc u x) = addWord (output u) x := by
  funext j
  apply Fin.ext
  change (output (Fin.snoc u x) j).val = (output u j).val + (x j).toNat
  rw [output_val, output_val, Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

private theorem output_cons_input {h n : ℕ} (u : Inputs h n) (x : Word n) :
    output (Fin.cons x u) = addWord (output u) x := by
  funext j
  apply Fin.ext
  change (output (Fin.cons x u) j).val = (output u j).val + (x j).toNat
  rw [output_val, output_val, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

/-- Splitting off the last input expresses `mass q` as a one-step convolution. -/
theorem mass_eq_conv_last {h n : ℕ} (q : Weights (h + 1) n) :
    mass q = conv (mass (Fin.init q)) (q (Fin.last h)) := by
  funext s
  unfold mass conv
  rw [← Equiv.sum_comp (splitLastInputs h n), Fintype.sum_prod_type]
  simp only [splitLastInputs, Equiv.coe_fn_mk, output_snoc]
  have hrhs :
      (∑ a : Output h n, ∑ x : Word n,
        if addWord a x = s then
          (∑ u : Inputs h n, if output u = a then ∏ i : Fin h, Fin.init q i (u i) else 0) *
            q (Fin.last h) x
        else 0) =
      ∑ u : Inputs h n, ∑ x : Word n,
        if addWord (output u) x = s then
          (∏ i : Fin h, q i.castSucc (u i)) * q (Fin.last h) x
        else 0 := by
    rw [sum_comm]
    calc (∑ x : Word n, ∑ a : Output h n,
            if addWord a x = s then
              (∑ u : Inputs h n, if output u = a then ∏ i : Fin h, Fin.init q i (u i) else 0) *
                q (Fin.last h) x
            else 0)
        = ∑ x : Word n, ∑ u : Inputs h n, ∑ a : Output h n,
            if output u = a then
              (if addWord a x = s then (∏ i : Fin h, q i.castSucc (u i)) * q (Fin.last h) x else 0)
            else 0 := by
          refine sum_congr rfl fun x _ ↦ ?_
          trans (∑ a : Output h n, ∑ u : Inputs h n,
            if output u = a then
              (if addWord a x = s then (∏ i : Fin h, q i.castSucc (u i)) * q (Fin.last h) x else 0)
            else 0)
          · refine sum_congr rfl fun a _ ↦ ?_
            by_cases h1 : addWord a x = s
            · simp only [h1, ite_true, sum_mul, ite_mul, zero_mul]; rfl
            · simp only [h1, ite_false, ite_self, sum_const_zero]
          · exact sum_comm
      _ = ∑ u : Inputs h n, ∑ x : Word n,
            if addWord (output u) x = s then
              (∏ i : Fin h, q i.castSucc (u i)) * q (Fin.last h) x else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun u _ ↦ sum_congr rfl fun x _ ↦ ?_
          simp only [sum_ite_eq, mem_univ, ite_true]
  rw [hrhs]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun x _ ↦ ?_
  by_cases h1 : addWord (output u) x = s
  · simp only [h1, ite_true, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  · simp only [h1, ite_false]

/-- Splitting off the first input expresses `mass q` as a one-step convolution. -/
theorem mass_eq_conv_first {h n : ℕ} (q : Weights (h + 1) n) :
    mass q = conv (mass (Fin.tail q)) (q 0) := by
  funext s
  unfold mass conv
  rw [← Equiv.sum_comp (splitFirstInputs h n), Fintype.sum_prod_type]
  simp only [splitFirstInputs, Equiv.coe_fn_mk, output_cons_input]
  have hrhs :
      (∑ a : Output h n, ∑ x : Word n,
        if addWord a x = s then
          (∑ u : Inputs h n, if output u = a then ∏ i : Fin h, Fin.tail q i (u i) else 0) * q 0 x
        else 0) =
      ∑ u : Inputs h n, ∑ x : Word n,
        if addWord (output u) x = s then
          (∏ i : Fin h, q i.succ (u i)) * q 0 x
        else 0 := by
    rw [sum_comm]
    calc (∑ x : Word n, ∑ a : Output h n,
            if addWord a x = s then
              (∑ u : Inputs h n, if output u = a then ∏ i : Fin h, Fin.tail q i (u i) else 0) *
                q 0 x
            else 0)
        = ∑ x : Word n, ∑ u : Inputs h n, ∑ a : Output h n,
            if output u = a then
              (if addWord a x = s then (∏ i : Fin h, q i.succ (u i)) * q 0 x else 0)
            else 0 := by
          refine sum_congr rfl fun x _ ↦ ?_
          trans (∑ a : Output h n, ∑ u : Inputs h n,
            if output u = a then
              (if addWord a x = s then (∏ i : Fin h, q i.succ (u i)) * q 0 x else 0)
            else 0)
          · refine sum_congr rfl fun a _ ↦ ?_
            by_cases h1 : addWord a x = s
            · simp only [h1, ite_true, sum_mul, ite_mul, zero_mul]; rfl
            · simp only [h1, ite_false, ite_self, sum_const_zero]
          · exact sum_comm
      _ = ∑ u : Inputs h n, ∑ x : Word n,
            if addWord (output u) x = s then
              (∏ i : Fin h, q i.succ (u i)) * q 0 x else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun u _ ↦ sum_congr rfl fun x _ ↦ ?_
          simp only [sum_ite_eq, mem_univ, ite_true]
  rw [hrhs]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun x _ ↦ ?_
  by_cases h1 : addWord (output u) x = s
  · simp only [h1, ite_true, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ, mul_comm]
  · simp only [h1, ite_false]

theorem mixMass_eq_conv_uniform {h n k : ℕ} (hk : k ≤ h) (p : Law (Word n)) :
    mixMass (h + 1) n k p = conv (mixMass h n k p) (Law.uniform (Word n)).w := by
  unfold mixMass
  rw [mass_eq_conv_last]
  have h1 : Fin.init (weights (mix (h + 1) n k p)) = weights (mix h n k p) := by
    funext i x
    simp [Fin.init, weights, mix]
  have h2 : weights (mix (h + 1) n k p) (Fin.last h) = (Law.uniform (Word n)).w := by
    funext x
    simp [weights, mix, show ¬ h < k by omega]
  rw [h1, h2]

theorem mixMass_eq_conv_law {h n k : ℕ} (hk : 1 ≤ k) (p : Law (Word n)) :
    mixMass (h + 1) n k p = conv (mixMass h n (k - 1) p) p.w := by
  unfold mixMass
  rw [mass_eq_conv_first]
  have h1 : Fin.tail (weights (mix (h + 1) n k p)) = weights (mix h n (k - 1) p) := by
    funext i x
    have hlt : i.val + 1 < k ↔ i.val < k - 1 := by omega
    simp [Fin.tail, weights, mix, hlt]
  have h2 : weights (mix (h + 1) n k p) 0 = p.w := by
    funext x
    simp [weights, mix, show 0 < k by omega]
  rw [h1, h2]

theorem mixMass_zero (h n : ℕ) (p : Law (Word n)) :
    mixMass h n 0 p = mass (weights (fair h n)) := by
  unfold mixMass
  have h1 : weights (mix h n 0 p) = weights (fair h n) := by
    funext i x
    simp [weights, mix, fair]
  rw [h1]

theorem mixMass_full (h n : ℕ) (p : Law (Word n)) :
    mixMass h n h p = mass (weights (fun _ : Fin h ↦ p)) := by
  unfold mixMass
  have h1 : weights (mix h n h p) = weights (fun _ : Fin h ↦ p) := by
    funext i x
    simp [weights, mix, i.isLt]
  rw [h1]

/-- Flip a count in `Count h` if `b` is `true`. -/
def flipCount {h : ℕ} (b : Bool) (k : Count h) : Count h :=
  if b then k.rev else k

/-- Coordinatewise flip of an `Output h n` by a bit-mask `σ : Word n`. -/
def flipOut {h n : ℕ} (σ : Word n) (s : Output h n) : Output h n :=
  fun j ↦ flipCount (σ j) (s j)

theorem flipCount_involutive {h : ℕ} (b : Bool) : Involutive (flipCount (h := h) b) := by
  intro k
  cases b <;> simp [flipCount]

theorem flipOut_involutive {h n : ℕ} (σ : Word n) : Involutive (flipOut (h := h) σ) := by
  intro s
  funext j
  exact flipCount_involutive (σ j) (s j)

theorem flipCount_step {h : ℕ} (b : Bool) (i : Count h) (y : Bool) :
    flipCount b (step i y) = step (flipCount b i) (xor b y) := by
  cases b <;> cases y <;> apply Fin.ext <;>
    (simp [flipCount, step, Bool.toNat]; try omega)

theorem flipOut_addWord {h n : ℕ} (σ : Word n) (a : Output h n) (x : Word n) :
    flipOut σ (addWord a x) = addWord (flipOut σ a) (fun j ↦ xor (σ j) (x j)) := by
  funext j
  exact flipCount_step (σ j) (a j) (x j)

theorem fair_flip {h n : ℕ} (σ : Word n) (s : Output h n) :
    mass (weights (fair h n)) (flipOut σ s) = mass (weights (fair h n)) s := by
  induction n with
  | zero =>
    congr 1
    exact Subsingleton.elim _ _
  | succ n ih =>
    have hcons : flipOut σ s = Fin.cons (flipCount (σ 0) (s 0)) (flipOut (Fin.tail σ) (Fin.tail s)) := by
      funext j
      cases j using Fin.cases <;> rfl
    rw [hcons, fair_cons, ih (Fin.tail σ) (Fin.tail s)]
    conv_rhs => rw [← Fin.cons_self_tail s, fair_cons]
    congr 1
    cases h0 : σ 0
    · rfl
    · simp only [flipCount, ite_true, rev_bin]
      norm_num

/-- Averaging `mixMass (h + 1) n 1 p` over all bit-flip masks `σ` recovers the fair law. -/
theorem avg_flip_mixMass_one {h n : ℕ} (p : Law (Word n)) (s : Output (h + 1) n) :
    ((Fintype.card (Word n) : ℝ)⁻¹ * ∑ σ : Word n, mixMass (h + 1) n 1 p (flipOut σ s)) =
      mixMass (h + 1) n 0 p s := by
  rw [mixMass_eq_conv_law (by omega : 1 ≤ 1), mixMass_eq_conv_uniform (Nat.zero_le h)]
  simp only [Nat.sub_self, mixMass_zero]
  unfold conv
  have hterm (σ : Word n) :
      (∑ a : Output h n, ∑ x : Word n,
        if addWord a x = flipOut σ s then mass (weights (fair h n)) a * p.w x else 0) =
      ∑ a : Output h n, ∑ x : Word n,
        if addWord a x = s then
          mass (weights (fair h n)) a * p.w (fun j ↦ xor (σ j) (x j))
        else 0 := by
    let ea : Output h n ≃ Output h n := (flipOut_involutive σ).toPerm
    let ex : Word n ≃ Word n :=
      (show Involutive (fun x : Word n ↦ fun j ↦ xor (σ j) (x j)) from by
        intro x; funext j; dsimp only; cases σ j <;> cases x j <;> rfl).toPerm
    rw [← Equiv.sum_comp ea]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [← Equiv.sum_comp ex]
    refine sum_congr rfl fun x _ ↦ ?_
    have heq : addWord (ea a) (ex x) = flipOut σ s ↔ addWord a x = s := by
      change addWord (flipOut σ a) (fun j ↦ xor (σ j) (x j)) = flipOut σ s ↔ addWord a x = s
      rw [← flipOut_addWord]
      exact (flipOut_involutive σ).injective.eq_iff
    have hfair : mass (weights (fair h n)) (ea a) = mass (weights (fair h n)) a := fair_flip σ a
    simp only [heq, hfair]
    rfl
  simp_rw [hterm]
  rw [sum_comm]
  trans ((Fintype.card (Word n) : ℝ)⁻¹ *
    ∑ a : Output h n, ∑ x : Word n,
      if addWord a x = s then
        mass (weights (fair h n)) a * ∑ σ : Word n, p.w (fun j ↦ xor (σ j) (x j))
      else 0)
  · congr 1
    refine sum_congr rfl fun a _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : addWord a x = s
    · simp only [h1, ite_true, ← mul_sum]
    · simp only [h1, ite_false, sum_const_zero]
  · rw [mul_sum]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases h1 : addWord a x = s
    · simp only [h1, ite_true]
      let eσ : Word n ≃ Word n :=
        (show Involutive (fun σ : Word n ↦ fun j ↦ xor (σ j) (x j)) from by
          intro σ; funext j; dsimp only; cases σ j <;> cases x j <;> rfl).toPerm
      have hsum : ∑ σ : Word n, p.w (fun j ↦ xor (σ j) (x j)) = 1 := by
        simpa [eσ] using (Equiv.sum_comp eσ p.w).trans p.total
      rw [hsum, mul_one]
      have hu : (Law.uniform (Word n)).w x = (Fintype.card (Word n) : ℝ)⁻¹ := by
        simp [Law.uniform]
      rw [hu, mul_comm]
    · simp only [h1, ite_false, mul_zero]

namespace Kernel

variable {h m r n : ℕ} (κ : Kernel h m r)

/-- Bilinear form `⟨f, K^{⊗ n} g⟩` associated with the kernel `κ`. -/
def quad (f g : Output (h + 1) n → ℝ) : ℝ :=
  ∑ s : Output (h + 1) n, ∑ s' : Output (h + 1) n,
    f s * g s' * ∏ j : Fin n, κ.K (s j) (s' j)

theorem energy_eq_quad_self (f : Output (h + 1) n → ℝ) : κ.energy f = κ.quad f f :=
  κ.energy_eq_quad f

/-- Tensor contraction of `(f, g)` against the shifted factor `U^{⊗ n}`. -/
def crossVec (f : Output h n → ℝ) (g : Word n → ℝ) (τ : Fin n → Fin r) : ℝ :=
  ∑ a : Output h n, ∑ y : Word n, f a * g y * ∏ j : Fin n, κ.U (τ j) (a j, y j)

private theorem sum_conv {h n : ℕ} (f : Output h n → ℝ) (g : Word n → ℝ)
    (H : Output (h + 1) n → ℝ) :
    (∑ s : Output (h + 1) n, conv f g s * H s) =
      ∑ a : Output h n, ∑ x : Word n, f a * g x * H (addWord a x) := by
  unfold conv
  simp_rw [sum_mul, ite_mul, zero_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [sum_comm]
  refine sum_congr rfl fun x _ ↦ ?_
  simp only [sum_ite_eq, mem_univ, ite_true]

/-- Key cross-factorization identity from `κ.cross`:
`⟨conv f₁ g₁, K^{⊗ n} (conv f₂ g₂)⟩ = ∑_τ crossVec f₁ g₂ τ * crossVec f₂ g₁ τ`. -/
theorem quad_conv (f₁ f₂ : Output h n → ℝ) (g₁ g₂ : Word n → ℝ) :
    κ.quad (conv f₁ g₁) (conv f₂ g₂) =
      ∑ τ : Fin n → Fin r, κ.crossVec f₁ g₂ τ * κ.crossVec f₂ g₁ τ := by
  have hlhs :
      κ.quad (conv f₁ g₁) (conv f₂ g₂) =
        ∑ a : Output h n, ∑ x : Word n, ∑ b : Output h n, ∑ y : Word n,
          f₁ a * g₁ x * (f₂ b * g₂ y) * ∏ j : Fin n, κ.K (step (a j) (x j)) (step (b j) (y j)) := by
    unfold quad
    have h1 :
        (∑ s : Output (h + 1) n, ∑ s' : Output (h + 1) n,
          conv f₁ g₁ s * conv f₂ g₂ s' * ∏ j : Fin n, κ.K (s j) (s' j)) =
        ∑ s : Output (h + 1) n, conv f₁ g₁ s *
          ∑ s' : Output (h + 1) n, conv f₂ g₂ s' * ∏ j : Fin n, κ.K (s j) (s' j) := by
      refine sum_congr rfl fun s _ ↦ ?_
      rw [mul_sum]
      refine sum_congr rfl fun s' _ ↦ by ring
    rw [h1, sum_conv]
    refine sum_congr rfl fun a _ ↦ sum_congr rfl fun x _ ↦ ?_
    rw [sum_conv, mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ ↦ ?_
    change f₁ a * g₁ x * (f₂ b * g₂ y * ∏ j : Fin n, κ.K (step (a j) (x j)) (step (b j) (y j))) = _
    ring
  rw [hlhs]
  have hprod (a b : Output h n) (x y : Word n) :
      (∏ j : Fin n, κ.K (step (a j) (x j)) (step (b j) (y j))) =
        ∑ τ : Fin n → Fin r,
          (∏ j : Fin n, κ.U (τ j) (a j, y j)) * (∏ j : Fin n, κ.U (τ j) (b j, x j)) := by
    have h1 : ∀ j : Fin n,
        κ.K (step (a j) (x j)) (step (b j) (y j)) =
          ∑ t : Fin r, κ.U t (a j, y j) * κ.U t (b j, x j) := by
      intro j
      unfold K
      simpa [mul_comm] using κ.cross (a j) (y j) (b j) (x j)
    simp_rw [h1, Fintype.prod_sum, prod_mul_distrib]
  simp_rw [hprod, mul_sum]
  let T (τ : Fin n → Fin r) (a : Output h n) (x : Word n) (b : Output h n) (y : Word n) : ℝ :=
    f₁ a * g₁ x * (f₂ b * g₂ y) *
      ((∏ j : Fin n, κ.U (τ j) (a j, y j)) * ∏ j : Fin n, κ.U (τ j) (b j, x j))
  change (∑ a, ∑ x, ∑ b, ∑ y, ∑ τ, T τ a x b y) = _
  have hmove : (∑ a, ∑ x, ∑ b, ∑ y, ∑ τ, T τ a x b y) =
      ∑ τ, ∑ a, ∑ y, ∑ b, ∑ x, T τ a x b y := by
    have s1 : (∑ a, ∑ x, ∑ b, ∑ y, ∑ τ, T τ a x b y) =
        ∑ a, ∑ x, ∑ b, ∑ τ, ∑ y, T τ a x b y := by
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun x _ ↦ sum_congr rfl fun b _ ↦ sum_comm
    have s2 : (∑ a, ∑ x, ∑ b, ∑ τ, ∑ y, T τ a x b y) =
        ∑ a, ∑ x, ∑ τ, ∑ b, ∑ y, T τ a x b y := by
      refine sum_congr rfl fun a _ ↦ sum_congr rfl fun x _ ↦ sum_comm
    have s3 : (∑ a, ∑ x, ∑ τ, ∑ b, ∑ y, T τ a x b y) =
        ∑ a, ∑ τ, ∑ x, ∑ b, ∑ y, T τ a x b y := by
      refine sum_congr rfl fun a _ ↦ sum_comm
    have s4 : (∑ a, ∑ τ, ∑ x, ∑ b, ∑ y, T τ a x b y) =
        ∑ τ, ∑ a, ∑ x, ∑ b, ∑ y, T τ a x b y := sum_comm
    have s5 : (∑ τ, ∑ a, ∑ x, ∑ b, ∑ y, T τ a x b y) =
        ∑ τ, ∑ a, ∑ x, ∑ y, ∑ b, T τ a x b y := by
      refine sum_congr rfl fun τ _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun x _ ↦ sum_comm
    have s6 : (∑ τ, ∑ a, ∑ x, ∑ y, ∑ b, T τ a x b y) =
        ∑ τ, ∑ a, ∑ y, ∑ x, ∑ b, T τ a x b y := by
      refine sum_congr rfl fun τ _ ↦ sum_congr rfl fun a _ ↦ sum_comm
    have s7 : (∑ τ, ∑ a, ∑ y, ∑ x, ∑ b, T τ a x b y) =
        ∑ τ, ∑ a, ∑ y, ∑ b, ∑ x, T τ a x b y := by
      refine sum_congr rfl fun τ _ ↦ sum_congr rfl fun a _ ↦ sum_congr rfl fun y _ ↦ sum_comm
    exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
  rw [hmove]
  unfold crossVec
  refine sum_congr rfl fun τ _ ↦ ?_
  simp_rw [sum_mul, mul_sum]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun y _ ↦
    sum_congr rfl fun b _ ↦ sum_congr rfl fun x _ ↦ by
      dsimp only [T]
      ring

/-- Log-convexity of tensor energy along the interpolation `mixMass (h + 1) n k p`. -/
theorem energy_log_convex (p : Law (Word n)) {k : ℕ} (hk1 : 1 ≤ k) (hkh : k ≤ h) :
    κ.energy (mixMass (h + 1) n k p) ^ 2 ≤
      κ.energy (mixMass (h + 1) n (k - 1) p) * κ.energy (mixMass (h + 1) n (k + 1) p) := by
  let A := mixMass h n (k - 1) p
  let B := mixMass h n k p
  let u := (Law.uniform (Word n)).w
  have hprev : mixMass (h + 1) n (k - 1) p = conv A u :=
    mixMass_eq_conv_uniform (by omega) p
  have hmid1 : mixMass (h + 1) n k p = conv A p.w :=
    mixMass_eq_conv_law hk1 p
  have hmid2 : mixMass (h + 1) n k p = conv B u :=
    mixMass_eq_conv_uniform hkh p
  have hnext : mixMass (h + 1) n (k + 1) p = conv B p.w := by
    simpa [Nat.add_sub_cancel] using mixMass_eq_conv_law (by omega : 1 ≤ k + 1) p
  rw [κ.energy_eq_quad_self (mixMass (h + 1) n k p),
    κ.energy_eq_quad_self (mixMass (h + 1) n (k - 1) p),
    κ.energy_eq_quad_self (mixMass (h + 1) n (k + 1) p)]
  conv_lhs =>
    rw [hmid1]
    arg 1; arg 2
    rw [← hmid1, hmid2]
  rw [hprev, hnext, κ.quad_conv B A u p.w, κ.quad_conv A A u u, κ.quad_conv B B p.w p.w]
  have hcomm : (∑ τ : Fin n → Fin r, κ.crossVec B p.w τ * κ.crossVec A u τ) =
      ∑ τ : Fin n → Fin r, κ.crossVec A u τ * κ.crossVec B p.w τ :=
    sum_congr rfl fun τ _ ↦ mul_comm _ _
  rw [hcomm]
  simpa only [sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin n → Fin r))
      (κ.crossVec A u) (κ.crossVec B p.w)

/-- Reflection invariance of `κ.energy` under any coordinatewise bit-flip `flipOut σ`. -/
theorem energy_flipOut (σ : Word n) (f : Output (h + 1) n → ℝ) :
    κ.energy (fun s ↦ f (flipOut σ s)) = κ.energy f := by
  rw [κ.energy_eq_quad, κ.energy_eq_quad]
  let e : Output (h + 1) n ≃ Output (h + 1) n := (flipOut_involutive σ).toPerm
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun s' _ ↦ ?_
  have hK : ∀ j : Fin n, κ.K (e s j) (e s' j) = κ.K (s j) (s' j) := by
    intro j
    change κ.K (flipCount (σ j) (s j)) (flipCount (σ j) (s' j)) = κ.K (s j) (s' j)
    cases σ j
    · rfl
    · exact κ.refl (s j) (s' j)
  have he1 : flipOut σ (e s) = s := flipOut_involutive σ s
  have he2 : flipOut σ (e s') = s' := flipOut_involutive σ s'
  simp only [he1, he2, hK]

/-- First-step monotonicity: `E_n(F_0) ≤ E_n(F_1)` by reflection invariance and convexity. -/
theorem energy_first_step (p : Law (Word n)) :
    κ.energy (mixMass (h + 1) n 0 p) ≤ κ.energy (mixMass (h + 1) n 1 p) := by
  have havg : mixMass (h + 1) n 0 p =
      fun s ↦ (Fintype.card (Word n) : ℝ)⁻¹ * ∑ σ : Word n, mixMass (h + 1) n 1 p (flipOut σ s) := by
    funext s
    exact (avg_flip_mixMass_one p s).symm
  rw [havg]
  have hcard : (0 : ℝ) < (Fintype.card (Word n) : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := Word n)
  unfold energy
  calc (∑ c : Fin n → Fin m,
        (∑ s : Output (h + 1) n,
          ((Fintype.card (Word n) : ℝ)⁻¹ *
            ∑ σ : Word n, mixMass (h + 1) n 1 p (flipOut σ s)) *
            ∏ j : Fin n, κ.W (c j) (s j)) ^ 2)
      = ∑ c : Fin n → Fin m,
        ((Fintype.card (Word n) : ℝ)⁻¹ *
          ∑ σ : Word n, ∑ s : Output (h + 1) n,
            mixMass (h + 1) n 1 p (flipOut σ s) * ∏ j : Fin n, κ.W (c j) (s j)) ^ 2 := by
        refine sum_congr rfl fun c _ ↦ ?_
        congr 1
        simp_rw [mul_assoc, ← mul_sum]
        congr 1
        simp_rw [sum_mul]
        exact sum_comm
    _ ≤ ∑ c : Fin n → Fin m,
        (Fintype.card (Word n) : ℝ)⁻¹ *
          ∑ σ : Word n, (∑ s : Output (h + 1) n,
            mixMass (h + 1) n 1 p (flipOut σ s) * ∏ j : Fin n, κ.W (c j) (s j)) ^ 2 := by
        refine sum_le_sum fun c _ ↦ ?_
        rw [mul_pow]
        have hcs := Finset.sum_mul_sq_le_sq_mul_sq (univ : Finset (Word n))
          (fun _ ↦ (1 : ℝ))
          (fun σ ↦ ∑ s : Output (h + 1) n,
            mixMass (h + 1) n 1 p (flipOut σ s) * ∏ j : Fin n, κ.W (c j) (s j))
        simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at hcs
        have hcs' :
            ((Fintype.card (Word n) : ℝ)⁻¹) ^ 2 *
              (∑ σ : Word n, ∑ s : Output (h + 1) n,
                mixMass (h + 1) n 1 p (flipOut σ s) * ∏ j : Fin n, κ.W (c j) (s j)) ^ 2 ≤
            ((Fintype.card (Word n) : ℝ)⁻¹) ^ 2 *
              ((Fintype.card (Word n) : ℝ) *
                ∑ σ : Word n, (∑ s : Output (h + 1) n,
                  mixMass (h + 1) n 1 p (flipOut σ s) * ∏ j : Fin n, κ.W (c j) (s j)) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
        refine hcs'.trans_eq ?_
        field_simp [hcard.ne']
    _ = (Fintype.card (Word n) : ℝ)⁻¹ *
          ∑ σ : Word n, κ.energy (fun s ↦ mixMass (h + 1) n 1 p (flipOut σ s)) := by
        rw [← mul_sum, sum_comm]
        rfl
    _ = κ.energy (mixMass (h + 1) n 1 p) := by
        simp_rw [κ.energy_flipOut]
        rw [sum_const, card_univ, nsmul_eq_mul]
        field_simp [hcard.ne']

/-- Full chain `E_n(F_0) ≤ E_n(F_{h+1})` from `energy_first_step` and `energy_log_convex`. -/
theorem energy_fair_le_copies (p : Law (Word n)) :
    κ.energy (mixMass (h + 1) n 0 p) ≤ κ.energy (mixMass (h + 1) n (h + 1) p) := by
  let E (k : ℕ) : ℝ := κ.energy (mixMass (h + 1) n k p)
  rcases (κ.energy_nonneg (mixMass (h + 1) n 0 p)).eq_or_lt with hzero | hpos
  · exact hzero.symm.trans_le (κ.energy_nonneg _)
  · suffices hmono : ∀ k : ℕ, k ≤ h → 0 < E k ∧ E k ≤ E (k + 1) by
      have hchain : ∀ k : ℕ, k ≤ h + 1 → E 0 ≤ E k := by
        intro k hk
        induction k with
        | zero => exact le_rfl
        | succ k ih => exact (ih (by omega)).trans (hmono k (by omega)).2
      exact hchain (h + 1) le_rfl
    intro k hk
    induction k with
    | zero => exact ⟨hpos, κ.energy_first_step p⟩
    | succ k ih =>
      obtain ⟨hpk, hlek⟩ := ih (by omega)
      have hpk1 : 0 < E (k + 1) := hpk.trans_le hlek
      have hlc : E (k + 1) ^ 2 ≤ E k * E (k + 2) := by
        simpa [E] using κ.energy_log_convex p (by omega) hk
      have hmul : E k * E (k + 1) ≤ E k * E (k + 2) := by
        calc E k * E (k + 1) ≤ E (k + 1) * E (k + 1) :=
              mul_le_mul_of_nonneg_right hlek hpk1.le
          _ = E (k + 1) ^ 2 := (sq _).symm
          _ ≤ E k * E (k + 2) := hlc
      exact ⟨hpk1, le_of_mul_le_mul_left hmul hpk⟩

/-- Energy of the fair binomial law tensorizes to the `n`-th power of the 1D energy. -/
theorem energy_fair (h n : ℕ) (κ : Kernel h m r) :
    κ.energy (mass (weights (fair (h + 1) n))) =
      (∑ c : Fin m, (∑ i : Count (h + 1), κ.W c i * bin (1 / 2) i) ^ 2) ^ n := by
  have h1d :
      (∑ c : Fin m, (∑ i : Count (h + 1), κ.W c i * bin (1 / 2) i) ^ 2) =
        ∑ i : Count (h + 1), ∑ j : Count (h + 1), bin (1 / 2) i * bin (1 / 2) j * κ.K i j := by
    unfold K
    simp_rw [sq, sum_mul, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]
    refine sum_congr rfl fun j _ ↦ ?_
    refine sum_congr rfl fun c _ ↦ by ring
  rw [h1d, κ.energy_eq_quad]
  induction n with
  | zero =>
    have ht := mass_total (weights_valid (fair (h + 1) 0))
    rw [Fintype.sum_unique] at ht
    simp only [Fintype.sum_unique, pow_zero, Finset.univ_eq_empty, prod_empty, mul_one, ht]
  | succ n ih =>
    rw [BinaryAdder.sum_cons, pow_succ']
    simp_rw [BinaryAdder.sum_cons, fair_cons, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    calc (∑ i : Count (h + 1), ∑ s : Output (h + 1) n,
            ∑ j : Count (h + 1), ∑ s' : Output (h + 1) n,
              bin (1 / 2) i * mass (weights (fair (h + 1) n)) s *
                (bin (1 / 2) j * mass (weights (fair (h + 1) n)) s') *
                (κ.K i j * ∏ k : Fin n, κ.K (s k) (s' k)))
        = ∑ i : Count (h + 1), ∑ j : Count (h + 1),
            (bin (1 / 2) i * bin (1 / 2) j * κ.K i j) *
              ∑ s : Output (h + 1) n, ∑ s' : Output (h + 1) n,
                mass (weights (fair (h + 1) n)) s * mass (weights (fair (h + 1) n)) s' *
                  ∏ k : Fin n, κ.K (s k) (s' k) := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [sum_comm]
          refine sum_congr rfl fun j _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun s _ ↦ ?_
          rw [mul_sum]
          refine sum_congr rfl fun s' _ ↦ by ring
      _ = (∑ i : Count (h + 1), ∑ j : Count (h + 1), bin (1 / 2) i * bin (1 / 2) j * κ.K i j) *
            (∑ i : Count (h + 1), ∑ j : Count (h + 1), bin (1 / 2) i * bin (1 / 2) j * κ.K i j) ^ n := by
          simp_rw [ih, ← sum_mul]

/-- Exact 1D attainment condition for `κ` at order `a` with constant `C`. -/
def Attains (a C : ℝ) : Prop :=
  (∑ c : Fin m, (∑ i : Count (h + 1), κ.W c i * bin (1 / 2) i) ^ 2) =
    C ^ 2 * lp a (fun i : Count (h + 1) ↦ bin (1 / 2) i) ^ 2

/-- Main reduction: any bounded factored PSD kernel attaining its bound on `bin (1/2)`
proves Gu's Conjecture 5.4 for `h + 1` i.i.d. copies on `{0, 1}^n`. -/
theorem power_sum_lower_of_kernel {a C : ℝ} (ha : 1 < a) (hu : a ≤ 2) (hC : 0 < C)
    (hb : κ.Bounded a C) (hat : κ.Attains a C) (p : Law (Word n)) :
    binPowers (h + 1) a (1 / 2) ^ n ≤ ∑ s, mass (weights (fun _ : Fin (h + 1) ↦ p)) s ^ a := by
  have ha0 : 0 < a := by linarith
  have h1 := κ.energy_fair_le_copies p
  have h2 := κ.energy_upper ha hu hC.le hb (mixMass (h + 1) n (h + 1) p)
  have hchain := h1.trans h2
  rw [mixMass_zero, κ.energy_fair, hat, mul_pow, ← pow_mul, mul_comm 2 n, pow_mul] at hchain
  have hlp_nonneg : 0 ≤ lp a (fun s ↦ |mixMass (h + 1) n (h + 1) p s|) := by
    unfold lp
    exact rpow_nonneg (sum_nonneg fun s _ ↦ rpow_nonneg (abs_nonneg _) _) _
  have hbin_nonneg : 0 ≤ lp a (fun i : Count (h + 1) ↦ bin (1 / 2) i) := by
    unfold lp
    exact rpow_nonneg
      (sum_nonneg fun i _ ↦ rpow_nonneg (bin_nonneg i (by norm_num) (by norm_num)) _) _
  have hsq : C ^ n * lp a (fun i : Count (h + 1) ↦ bin (1 / 2) i) ^ n ≤
      C ^ n * lp a (fun s ↦ |mixMass (h + 1) n (h + 1) p s|) := by
    have hmul_eq : (C ^ n * lp a (fun i : Count (h + 1) ↦ bin (1 / 2) i) ^ n) ^ 2 =
        (C ^ n) ^ 2 * (lp a (fun i : Count (h + 1) ↦ bin (1 / 2) i) ^ 2) ^ n := by
      rw [mul_pow]
      congr 1
      rw [← pow_mul, mul_comm, pow_mul]
    exact le_of_sq_le_sq (by rw [hmul_eq]; exact hchain)
      (mul_nonneg (pow_nonneg hC.le n) hlp_nonneg)
  have hlp : lp a (fun i : Count (h + 1) ↦ bin (1 / 2) i) ^ n ≤
      lp a (fun s ↦ |mixMass (h + 1) n (h + 1) p s|) :=
    le_of_mul_le_mul_left hsq (pow_pos hC n)
  have hrpow := rpow_le_rpow (pow_nonneg hbin_nonneg n) hlp ha0.le
  rw [← rpow_natCast_mul hbin_nonneg, mul_comm, rpow_mul_natCast hbin_nonneg] at hrpow
  have hlhs : lp a (fun i : Count (h + 1) ↦ bin (1 / 2) i) ^ a = binPowers (h + 1) a (1 / 2) := by
    unfold lp binPowers
    exact rpow_inv_rpow
      (sum_nonneg fun i _ ↦ rpow_nonneg (bin_nonneg i (by norm_num) (by norm_num)) _) ha0.ne'
  have hrhs : lp a (fun s ↦ |mixMass (h + 1) n (h + 1) p s|) ^ a =
      ∑ s, mass (weights (fun _ : Fin (h + 1) ↦ p)) s ^ a := by
    unfold lp
    rw [rpow_inv_rpow (sum_nonneg fun s _ ↦ rpow_nonneg (abs_nonneg _) _) ha0.ne']
    refine sum_congr rfl fun s _ ↦ ?_
    rw [mixMass_full, abs_of_nonneg (mass_nonneg (weights_valid (fun _ : Fin (h + 1) ↦ p)) s)]
  simpa only [hlhs, hrhs] using hrpow

/-- Gu's Conjecture 5.4 for `h + 1` i.i.d. copies from any bounded attaining kernel. -/
theorem uniform_maximizes_of_kernel {a C : ℝ} (ha : 1 < a) (hu : a ≤ 2) (hC : 0 < C)
    (hb : κ.Bounded a C) (hat : κ.Attains a C) (p : Law (Word n)) :
    sumEntropy a (fun _ : Fin (h + 1) ↦ p) ≤ sumEntropy a (fair (h + 1) n) := by
  have h0 : a ≠ 0 := by linarith
  have hp := binPowers_pos (h + 1) a (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [sumEntropy, h0, ite_false, fair_power_sum]
  exact div_le_div_of_nonpos_of_le (sub_nonpos.mpr ha.le)
    (log_le_log (pow_pos hp _) (κ.power_sum_lower_of_kernel ha hu hC hb hat p))

end Kernel

end TruthMines.AdderFourth
