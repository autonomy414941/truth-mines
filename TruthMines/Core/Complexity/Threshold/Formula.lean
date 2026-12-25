module

public import TruthMines.Core.Complexity.Threshold.Circuit
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring

/-!
# Boolean formulas and their fan-in two circuits

`BForm n` is the type of Boolean formulas over the binary connectives `AND` and `OR`, negation and
the two constants.  `BForm.depth` counts every connective on a longest branch, negations included,
and a constant counts as one connective, since a constant is a gate of a circuit.

`Dag.plug d ρ e` places the gates of `e` after the gates of `d` and feeds wire `ρ i` of `d` into
input variable `i` of `e`.  It is used here to lay a formula out as a circuit, and it is the
substitution of a projection into a circuit family.

`BForm.toCircuit` turns a formula of depth `D` into a circuit of fan-in at most two, depth at most
`D` and fewer than `2 ^ (D + 1)` gates.
-/

@[expose] public section

set_option autoImplicit false

namespace TruthMines.Core.Complexity.Threshold

variable {n : ℕ}

/-- Boolean formulas over binary `AND`/`OR`, `NOT` and constants on `n` variables. -/
inductive BForm (n : ℕ) : Type
  | var (i : Fin n)
  | const (b : Bool)
  | not (f : BForm n)
  | and (f g : BForm n)
  | or (f g : BForm n)

namespace BForm

/-- Value of a formula on an input. -/
def eval : BForm n → (Fin n → Bool) → Bool
  | var i, x => x i
  | const b, _ => b
  | not f, x => !f.eval x
  | and f g, x => f.eval x && g.eval x
  | or f g, x => f.eval x || g.eval x

/-- Number of connectives on a longest branch, negations and constants included. -/
def depth : BForm n → ℕ
  | var _ => 0
  | const _ => 1
  | not f => f.depth + 1
  | and f g => max f.depth g.depth + 1
  | or f g => max f.depth g.depth + 1

end BForm

namespace Gate

variable {m s t : ℕ}

/-- Rename the wires of a gate. -/
def map (ρ : Wire m s → Wire n t) : Gate m s → Gate n t
  | .not w => .not (ρ w)
  | .thr a k ws => .thr a k fun j => ρ (ws j)

lemma eval_map (ρ : Wire m s → Wire n t) (g : Gate m s) (v : Wire n t → Bool) :
    (g.map ρ).eval v = g.eval (v ∘ ρ) := by
  cases g <;> rfl

lemma depth_map (ρ : Wire m s → Wire n t) (g : Gate m s) (v : Wire n t → ℕ) :
    (g.map ρ).depth v = g.depth (v ∘ ρ) := by
  cases g <;> rfl

lemma fanIn_map (ρ : Wire m s → Wire n t) (g : Gate m s) : (g.map ρ).fanIn = g.fanIn := by
  cases g <;> rfl

lemma depth_le_add (g : Gate n s) (v v₀ : Wire n s → ℕ) (δ : ℕ) (h : ∀ w, v w ≤ δ + v₀ w) :
    g.depth v ≤ δ + g.depth v₀ := by
  cases g with
  | not w => exact h w
  | thr a k ws =>
    simp only [depth]
    have : (Finset.univ.sup fun j => v (ws j)) ≤ δ + Finset.univ.sup fun j => v₀ (ws j) :=
      Finset.sup_le fun j _ =>
        (h (ws j)).trans (Nat.add_le_add_left
          (Finset.le_sup (f := fun j => v₀ (ws j)) (Finset.mem_univ j)) δ)
    omega

end Gate

namespace Dag

variable {m s : ℕ}

/-- Wires of gate `j` of the second DAG of `Dag.plug`, as wires of the combined DAG. -/
def plugWire (ρ : Fin m → Wire n s) (j : ℕ) : Wire m j → Wire n (s + j)
  | .inl i => Sum.map id (Fin.castAdd j) (ρ i)
  | .inr i => .inr (Fin.natAdd s i)

/-- The gates of `d` followed by the gates of `e`, where input variable `i` of `e` reads wire
`ρ i` of `d`. -/
def plug (d : Dag n s) (ρ : Fin m → Wire n s) : {t : ℕ} → Dag m t → Dag n (s + t)
  | 0, .nil => d
  | _ + 1, .snoc e g => .snoc (plug d ρ e) (g.map (plugWire ρ _))

lemma run_plug_castAdd {α : Type*} (inp : Fin n → α)
    (step : (s : ℕ) → Gate n s → (Wire n s → α) → α) (d : Dag n s) (ρ : Fin m → Wire n s)
    {t : ℕ} (e : Dag m t) (i : Fin s) :
    run inp step (d.plug ρ e) (Fin.castAdd t i) = run inp step d i := by
  induction e with
  | nil => rfl
  | snoc e g ih =>
    change run inp step (.snoc (d.plug ρ e) _) (Fin.castAdd _ i).castSucc = _
    rw [run_snoc_castSucc, ih]

lemma run_plug_natAdd {α : Type*} (inp : Fin n → α)
    (step : (s : ℕ) → Gate n s → (Wire n s → α) → α)
    (step' : (s : ℕ) → Gate m s → (Wire m s → α) → α)
    (hstep : ∀ (j : ℕ) (σ : Wire m j → Wire n (s + j)) (g : Gate m j) (v : Wire n (s + j) → α),
      step (s + j) (g.map σ) v = step' j g (v ∘ σ))
    (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t) (i : Fin t) :
    run inp step (d.plug ρ e) (Fin.natAdd s i) =
      run (fun i => Sum.elim inp (run inp step d) (ρ i)) step' e i := by
  induction e with
  | nil => exact i.elim0
  | snoc e g ih =>
    cases i using Fin.lastCases with
    | last =>
      change run inp step (.snoc (d.plug ρ e) _) (Fin.last _) = _
      rw [run_snoc_last, run_snoc_last, hstep]
      congr 1
      funext w
      cases w with
      | inl a =>
        simp only [Function.comp_apply, plugWire, Sum.elim_inl]
        cases ρ a with
        | inl b => rfl
        | inr b => simp [run_plug_castAdd]
      | inr b => simpa [plugWire] using ih b
    | cast i =>
      change run inp step (.snoc (d.plug ρ e) _) (Fin.natAdd s i).castSucc = _
      rw [run_snoc_castSucc, run_snoc_castSucc, ih]

lemma eval_plug_castAdd (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t)
    (x : Fin n → Bool) (i : Fin s) : (d.plug ρ e).eval x (Fin.castAdd t i) = d.eval x i :=
  run_plug_castAdd _ _ d ρ e i

lemma eval_plug_natAdd (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t)
    (x : Fin n → Bool) (i : Fin t) :
    (d.plug ρ e).eval x (Fin.natAdd s i) = e.eval (fun i => Sum.elim x (d.eval x) (ρ i)) i :=
  run_plug_natAdd _ _ _ (fun _ σ g v => g.eval_map σ v) d ρ e i

lemma depth_plug_castAdd (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t)
    (i : Fin s) : (d.plug ρ e).depth (Fin.castAdd t i) = d.depth i :=
  run_plug_castAdd _ _ d ρ e i

lemma run_depth_le_add {t : ℕ} (e : Dag m t) (inp : Fin m → ℕ) (δ : ℕ) (h : ∀ i, inp i ≤ δ)
    (i : Fin t) : run inp (fun _ g v => g.depth v) e i ≤ δ + e.depth i := by
  induction e with
  | nil => exact i.elim0
  | snoc e g ih =>
    cases i using Fin.lastCases with
    | last =>
      rw [depth, run_snoc_last, run_snoc_last]
      refine g.depth_le_add _ _ δ fun w => ?_
      cases w with
      | inl a => exact (h a).trans (Nat.le_add_right _ _)
      | inr b => exact ih b
    | cast i =>
      rw [depth, run_snoc_castSucc, run_snoc_castSucc]
      exact ih i

lemma depth_plug_natAdd_le (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t)
    (δ : ℕ) (h : ∀ i, Sum.elim (fun _ => 0) d.depth (ρ i) ≤ δ) (i : Fin t) :
    (d.plug ρ e).depth (Fin.natAdd s i) ≤ δ + e.depth i := by
  rw [depth, run_plug_natAdd _ _ _ (fun _ σ g v => g.depth_map σ v) d ρ e i]
  exact run_depth_le_add e _ δ h i

lemma elim_eval_plug_map (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t)
    (x : Fin n → Bool) (w : Wire n s) :
    Sum.elim x ((d.plug ρ e).eval x) (Sum.map id (Fin.castAdd t) w) =
      Sum.elim x (d.eval x) w := by
  cases w with
  | inl a => rfl
  | inr b => exact eval_plug_castAdd d ρ e x b

lemma elim_eval_plugWire (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t)
    (x : Fin n → Bool) (w : Wire m t) :
    Sum.elim x ((d.plug ρ e).eval x) (plugWire ρ t w) =
      Sum.elim (fun i => Sum.elim x (d.eval x) (ρ i))
        (e.eval fun i => Sum.elim x (d.eval x) (ρ i)) w := by
  cases w with
  | inl a => exact elim_eval_plug_map d ρ e x (ρ a)
  | inr b => exact eval_plug_natAdd d ρ e x b

lemma elim_depth_plug_map (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t)
    (w : Wire n s) :
    Sum.elim (fun _ => 0) (d.plug ρ e).depth (Sum.map id (Fin.castAdd t) w) =
      Sum.elim (fun _ => 0) d.depth w := by
  cases w with
  | inl a => rfl
  | inr b => exact depth_plug_castAdd d ρ e b

lemma elim_depth_plugWire_le (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t)
    (δ : ℕ) (h : ∀ i, Sum.elim (fun _ => 0) d.depth (ρ i) ≤ δ) (w : Wire m t) :
    Sum.elim (fun _ => 0) (d.plug ρ e).depth (plugWire ρ t w) ≤
      δ + Sum.elim (fun _ => 0) e.depth w := by
  cases w with
  | inl a =>
    exact ((elim_depth_plug_map d ρ e (ρ a)).le.trans (h a)).trans (Nat.le_add_right _ _)
  | inr b => exact depth_plug_natAdd_le d ρ e δ h b

lemma fanIn_plug (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t) :
    (d.plug ρ e).fanIn = max d.fanIn e.fanIn := by
  induction e with
  | nil => simp [plug, fanIn]
  | snoc e g ih => simp [plug, fanIn, ih, Gate.fanIn_map, max_assoc]

lemma wires_plug (d : Dag n s) (ρ : Fin m → Wire n s) {t : ℕ} (e : Dag m t) :
    (d.plug ρ e).wires = d.wires + e.wires := by
  induction e with
  | nil => simp [plug, wires]
  | snoc e g ih => simp [plug, wires, ih, Gate.fanIn_map, add_assoc]

end Dag

namespace Circuit

variable {s : ℕ}

/-- Append one gate and read the output from it. -/
def push (d : Dag n s) (g : Gate n s) : Circuit n :=
  ⟨s + 1, .snoc d g, .inr (Fin.last s)⟩

lemma eval_push (d : Dag n s) (g : Gate n s) (x : Fin n → Bool) :
    (push d g).eval x = g.eval (Sum.elim x (d.eval x)) :=
  Dag.run_snoc_last _ _ d g

lemma depth_push (d : Dag n s) (g : Gate n s) :
    (push d g).depth = g.depth (Sum.elim (fun _ => 0) d.depth) :=
  Dag.run_snoc_last _ _ d g

/-- The constant circuit. -/
def const (n : ℕ) (b : Bool) : Circuit n :=
  push .nil (.thr (if b then 0 else 1) 0 Fin.elim0)

/-- Negate the output. -/
def neg (C : Circuit n) : Circuit n :=
  push C.dag (.not C.out)

/-- Feed the outputs of two circuits into a threshold gate `Th_t` on two wires: `t = 2` is `AND`
and `t = 1` is `OR`. -/
def binary (t : ℕ) (C D : Circuit n) : Circuit n :=
  push (C.dag.plug .inl D.dag)
    (.thr t 2 ![Sum.map id (Fin.castAdd _) C.out, Dag.plugWire .inl _ D.out])

@[simp]
lemma eval_const (b : Bool) (x : Fin n → Bool) : (const n b).eval x = b := by
  rw [const, eval_push]
  cases b <;> simp [Gate.eval]

@[simp]
lemma eval_neg (C : Circuit n) (x : Fin n → Bool) : C.neg.eval x = !C.eval x := by
  rw [neg, eval_push]
  rfl

lemma binary_left (C D : Circuit n) (x : Fin n → Bool) :
    Sum.elim x ((C.dag.plug .inl D.dag).eval x) (Sum.map id (Fin.castAdd _) C.out) =
      C.eval x := by
  rw [eval]
  cases C.out with
  | inl a => rfl
  | inr b => simp [Dag.eval_plug_castAdd]

lemma binary_right (C D : Circuit n) (x : Fin n → Bool) :
    Sum.elim x ((C.dag.plug .inl D.dag).eval x) (Dag.plugWire .inl _ D.out) = D.eval x := by
  rw [eval]
  cases D.out with
  | inl a => rfl
  | inr b => simp [Dag.plugWire, Dag.eval_plug_natAdd]

lemma eval_binary (t : ℕ) (C D : Circuit n) (x : Fin n → Bool) :
    (binary t C D).eval x = decide (t ≤ (C.eval x).toNat + (D.eval x).toNat) := by
  have e0 (a b : Wire n (C.size + D.size)) : ![a, b] 0 = a := rfl
  have e1 (a b : Wire n (C.size + D.size)) : ![a, b] 1 = b := rfl
  rw [binary, eval_push, Gate.eval, Finset.card_filter, Fin.sum_univ_two, e0, e1, binary_left,
    binary_right]
  cases C.eval x <;> cases D.eval x <;> rfl

lemma depth_const (b : Bool) : (const n b).depth = 1 := by
  rw [const, depth_push]
  simp [Gate.depth]

lemma depth_neg (C : Circuit n) : C.neg.depth = C.depth := by
  rw [neg, depth_push]
  rfl

lemma depth_binary_le (t : ℕ) (C D : Circuit n) :
    (binary t C D).depth ≤ max C.depth D.depth + 1 := by
  rw [binary, depth_push, Gate.depth]
  refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
  fin_cases j
  · refine le_trans (le_of_eq ?_) (le_max_left _ _)
    change Sum.elim (fun _ => 0) (C.dag.plug .inl D.dag).depth
      (Sum.map id (Fin.castAdd _) C.out) = C.depth
    rw [depth]
    cases C.out with
    | inl a => rfl
    | inr b => simp [Dag.depth_plug_castAdd]
  · refine le_trans ?_ (le_max_right _ _)
    change Sum.elim (fun _ => 0) (C.dag.plug .inl D.dag).depth
      (Dag.plugWire .inl _ D.out) ≤ D.depth
    rw [depth]
    cases D.out with
    | inl a => simp [Dag.plugWire]
    | inr b =>
      simpa [Dag.plugWire] using
        Dag.depth_plug_natAdd_le C.dag .inl D.dag 0 (fun i => by simp) b

lemma fanIn_const (b : Bool) : (const n b).fanIn = 0 := by
  simp [const, push, fanIn, Dag.fanIn, Gate.fanIn]

lemma fanIn_neg_le (C : Circuit n) (hC : C.fanIn ≤ 2) : C.neg.fanIn ≤ 2 := by
  simp only [fanIn] at hC ⊢
  simp [neg, push, Dag.fanIn, Gate.fanIn, hC]

lemma fanIn_binary_le (t : ℕ) (C D : Circuit n) (hC : C.fanIn ≤ 2) (hD : D.fanIn ≤ 2) :
    (binary t C D).fanIn ≤ 2 := by
  simp only [fanIn] at hC hD ⊢
  simp [binary, push, Dag.fanIn, Dag.fanIn_plug, Gate.fanIn, hC, hD]

end Circuit

namespace BForm

/-- A formula as a circuit of fan-in at most two, without sharing. -/
def toCircuit : BForm n → Circuit n
  | var i => ⟨0, .nil, .inl i⟩
  | const b => Circuit.const n b
  | not f => f.toCircuit.neg
  | and f g => Circuit.binary 2 f.toCircuit g.toCircuit
  | or f g => Circuit.binary 1 f.toCircuit g.toCircuit

@[simp]
lemma eval_toCircuit (f : BForm n) (x : Fin n → Bool) : f.toCircuit.eval x = f.eval x := by
  induction f with
  | var i => rfl
  | const b => simp [toCircuit, eval]
  | not f ih => simp [toCircuit, eval, ih]
  | and f g ihf ihg =>
    simp only [toCircuit, eval, Circuit.eval_binary, ihf, ihg]
    cases f.eval x <;> cases g.eval x <;> rfl
  | or f g ihf ihg =>
    simp only [toCircuit, eval, Circuit.eval_binary, ihf, ihg]
    cases f.eval x <;> cases g.eval x <;> rfl

lemma depth_toCircuit_le (f : BForm n) : f.toCircuit.depth ≤ f.depth := by
  induction f with
  | var i => exact le_rfl
  | const b => rw [toCircuit, Circuit.depth_const, depth]
  | not f ih =>
    rw [toCircuit, Circuit.depth_neg, depth]
    omega
  | and f g ihf ihg =>
    refine (Circuit.depth_binary_le _ _ _).trans ?_
    rw [depth]
    omega
  | or f g ihf ihg =>
    refine (Circuit.depth_binary_le _ _ _).trans ?_
    rw [depth]
    omega

lemma fanIn_toCircuit_le (f : BForm n) : f.toCircuit.fanIn ≤ 2 := by
  induction f with
  | var i => simp [toCircuit, Circuit.fanIn, Dag.fanIn]
  | const b => simp [toCircuit, Circuit.fanIn_const]
  | not f ih => exact Circuit.fanIn_neg_le _ ih
  | and f g ihf ihg => exact Circuit.fanIn_binary_le _ _ _ ihf ihg
  | or f g ihf ihg => exact Circuit.fanIn_binary_le _ _ _ ihf ihg

lemma size_toCircuit_lt (f : BForm n) : f.toCircuit.size + 1 ≤ 2 ^ (f.depth + 1) := by
  induction f with
  | var i => simp [toCircuit, depth]
  | const b => simp [toCircuit, Circuit.const, Circuit.push, depth]
  | not f ih =>
    simp only [toCircuit, Circuit.neg, Circuit.push, depth]
    have : 2 ^ (f.depth + 1 + 1) = 2 * 2 ^ (f.depth + 1) := by ring
    omega
  | and f g ihf ihg =>
    simp only [toCircuit, Circuit.binary, Circuit.push, depth]
    have hf : 2 ^ (f.depth + 1) ≤ 2 ^ (max f.depth g.depth + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hg : 2 ^ (g.depth + 1) ≤ 2 ^ (max f.depth g.depth + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (max f.depth g.depth + 1 + 1) = 2 * 2 ^ (max f.depth g.depth + 1) := by ring
    omega
  | or f g ihf ihg =>
    simp only [toCircuit, Circuit.binary, Circuit.push, depth]
    have hf : 2 ^ (f.depth + 1) ≤ 2 ^ (max f.depth g.depth + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hg : 2 ^ (g.depth + 1) ≤ 2 ^ (max f.depth g.depth + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have : 2 ^ (max f.depth g.depth + 1 + 1) = 2 * 2 ^ (max f.depth g.depth + 1) := by ring
    omega

end BForm

end TruthMines.Core.Complexity.Threshold
