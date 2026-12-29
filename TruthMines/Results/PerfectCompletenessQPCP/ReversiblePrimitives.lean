module

public import TruthMines.Results.PerfectCompletenessQPCP.GateSemantics

/-!
# Reversible Classical Primitives, Controlled Phase Reflections, and Controlled-SWAP Multiplexers

Constructs the verifier-independent reversible circuit primitives in `TemplateCircuit q L w N`
used by `selectTemplate` and `verifyTemplate`, together with deterministic computational-basis
semantics for `{X, CNOT, Toffoli}` subcircuits:

1. **Deterministic `{X, CNOT, Toffoli}` Subcircuit Semantics (`IsClassicalCircuit`,
   `runClassicalCircuit`, `evalTemplateCircuit_of_isClassical`, `runClassicalCircuit_reverse`)**:
   Every circuit over `{pauliX, cnot, toffoli}` evaluates to the permutation matrix of
   `runClassicalCircuit C`, and `C.reverse` is its exact inverse.
2. **Controlled Phase Reflection (`czWireCircuit`, `evalTemplateCircuit_ctrlPhaseFlip`)**:
   Conjugating `H(res) · CNOT(ctrl, res) · H(res)` (`ctrl ≠ res`) by any classical circuit `C`
   (`IsClassicalCircuit C`) that never targets `ctrl` (`∀ g ∈ C, stepTargetWire g ≠ some ctrl`)
   yields the exact diagonal phase reflection multiplying `|y⟩` by `-1` iff
   `y ctrl && (runClassicalCircuit C y) res`.
3. **Pattern, Equality, One-Hot Popcount, and Controlled-SWAP Primitives
   (`prefixMatchCircuit`, `eqBitBlockCircuit`, `oneHotCountCircuit`, `cswapCircuit`)**:
   Exact polynomial-size reversible building blocks for query deduplication, `integerGroverSteps`
   threshold scheduling, initial/reject subspace reflections, and proof-wire routing.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Circuit Composition and Deterministic `{X, CNOT, Toffoli}` Semantics -/

@[simp]
theorem evalTemplateCircuit_nil {M q w L N : ℕ} (V : AdaptiveQPCPVerifier M q w L) :
    evalTemplateCircuit V ([] : TemplateCircuit q L w N) = 1 := rfl

theorem evalTemplateCircuit_singleton {M q w L N : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (g : TemplateStep q L w N) :
    evalTemplateCircuit V [g] = evalTemplateStep V g := by
  simp [evalTemplateCircuit]

theorem evalTemplateCircuit_append {M q w L N : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (C₁ C₂ : TemplateCircuit q L w N) :
    evalTemplateCircuit V (C₁ ++ C₂) = evalTemplateCircuit V C₂ * evalTemplateCircuit V C₁ := by
  unfold evalTemplateCircuit
  rw [List.foldl_append]
  suffices h : ∀ (C : TemplateCircuit q L w N) (A : Matrix (QubitBasis N) (QubitBasis N) ℂ),
      C.foldl (fun acc g => evalTemplateStep V g * acc) A =
        C.foldl (fun acc g => evalTemplateStep V g * acc) 1 * A from h C₂ _
  intro C
  induction C with
  | nil => intro A; simp
  | cons g rest ih =>
      intro A
      simp only [List.foldl_cons, Matrix.mul_one]
      rw [ih (evalTemplateStep V g * A), ih (evalTemplateStep V g), Matrix.mul_assoc]

/-- Identifies instructions in the classical reversible subset `{pauliX, cnot, toffoli}`. -/
def IsClassicalStep {q L w N : ℕ} : TemplateStep q L w N → Bool
  | .pauliX _ => true
  | .cnot _ _ _ => true
  | .toffoli _ _ _ _ _ _ => true
  | _ => false

/-- Asserts every instruction of `C` belongs to `{pauliX, cnot, toffoli}`. -/
def IsClassicalCircuit {q L w N : ℕ} (C : TemplateCircuit q L w N) : Prop :=
  ∀ g ∈ C, IsClassicalStep g = true

/-- Deterministic computational-basis action of a `{pauliX, cnot, toffoli}` step. -/
def runClassicalStep {q L w N : ℕ} (g : TemplateStep q L w N) (y : QubitBasis N) : QubitBasis N :=
  match g with
  | .pauliX a => updateWire y a (!y a)
  | .cnot ctrl targ _ => updateWire y targ (xor (y ctrl) (y targ))
  | .toffoli c₁ c₂ targ _ _ _ => updateWire y targ (xor (y c₁ && y c₂) (y targ))
  | _ => y

/-- Deterministic computational-basis action of a `{pauliX, cnot, toffoli}` circuit (head to tail). -/
def runClassicalCircuit {q L w N : ℕ} (C : TemplateCircuit q L w N) (y : QubitBasis N) :
    QubitBasis N :=
  C.foldl (fun s g => runClassicalStep g s) y

@[simp]
theorem runClassicalCircuit_nil {q L w N : ℕ} (y : QubitBasis N) :
    runClassicalCircuit ([] : TemplateCircuit q L w N) y = y := rfl

@[simp]
theorem runClassicalCircuit_cons {q L w N : ℕ} (g : TemplateStep q L w N)
    (C : TemplateCircuit q L w N) (y : QubitBasis N) :
    runClassicalCircuit (g :: C) y = runClassicalCircuit C (runClassicalStep g y) := rfl

@[simp]
theorem runClassicalCircuit_append {q L w N : ℕ}
    (C₁ C₂ : TemplateCircuit q L w N) (y : QubitBasis N) :
    runClassicalCircuit (C₁ ++ C₂) y = runClassicalCircuit C₂ (runClassicalCircuit C₁ y) :=
  List.foldl_append

theorem isClassicalCircuit_nil {q L w N : ℕ} :
    IsClassicalCircuit ([] : TemplateCircuit q L w N) := by
  intro _ h; exact False.elim (List.not_mem_nil h)

theorem isClassicalCircuit_append {q L w N : ℕ}
    {C₁ C₂ : TemplateCircuit q L w N}
    (h₁ : IsClassicalCircuit C₁) (h₂ : IsClassicalCircuit C₂) :
    IsClassicalCircuit (C₁ ++ C₂) := by
  intro g hg
  rcases List.mem_append.mp hg with h | h
  · exact h₁ g h
  · exact h₂ g h

theorem isClassicalCircuit_flatMap {α : Type*} {q L w N : ℕ}
    (l : List α) (f : α → TemplateCircuit q L w N)
    (hf : ∀ a ∈ l, IsClassicalCircuit (f a)) :
    IsClassicalCircuit (l.flatMap f) := by
  intro g hg
  rcases List.mem_flatMap.mp hg with ⟨a, ha, hga⟩
  exact hf a ha g hga

theorem isClassicalCircuit_reverse {q L w N : ℕ}
    {C : TemplateCircuit q L w N} (hC : IsClassicalCircuit C) :
    IsClassicalCircuit C.reverse := by
  intro g hg
  exact hC g (List.mem_reverse.mp hg)

theorem runClassicalStep_invol {q L w N : ℕ} (g : TemplateStep q L w N) (y : QubitBasis N) :
    runClassicalStep g (runClassicalStep g y) = y := by
  cases g with
  | pauliX a =>
      funext i
      by_cases h : i = a
      · subst h; simp [runClassicalStep, updateWire]
      · simp [runClassicalStep, updateWire, h]
  | cnot ctrl targ hne =>
      funext i
      by_cases h : i = targ
      · subst h
        simp only [runClassicalStep, updateWire, ↓reduceIte, hne]
        cases y ctrl <;> cases y i <;> rfl
      · simp [runClassicalStep, updateWire, h]
  | toffoli c₁ c₂ targ _ h₁t h₂t =>
      funext i
      by_cases h : i = targ
      · subst h
        simp only [runClassicalStep, updateWire, ↓reduceIte, h₁t, h₂t]
        cases y c₁ <;> cases y c₂ <;> cases y i <;> rfl
      · simp [runClassicalStep, updateWire, h]
  | _ => rfl

theorem runClassicalCircuit_reverse {q L w N : ℕ}
    (C : TemplateCircuit q L w N) (y : QubitBasis N) :
    runClassicalCircuit C.reverse (runClassicalCircuit C y) = y := by
  induction C generalizing y with
  | nil => rfl
  | cons g rest ih =>
      rw [List.reverse_cons, runClassicalCircuit_cons, runClassicalCircuit_append, ih]
      exact runClassicalStep_invol g y

theorem runClassicalCircuit_injective {q L w N : ℕ}
    (C : TemplateCircuit q L w N) :
    Function.Injective (runClassicalCircuit C) := by
  intro y₁ y₂ h
  have h' := congrArg (runClassicalCircuit C.reverse) h
  rwa [runClassicalCircuit_reverse, runClassicalCircuit_reverse] at h'

theorem evalTemplateStep_of_isClassical {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) {g : TemplateStep q L w N}
    (hg : IsClassicalStep g = true) (x y : QubitBasis N) :
    evalTemplateStep V g x y = if x = runClassicalStep g y then 1 else 0 := by
  cases g <;> simp [IsClassicalStep] at hg
  all_goals rfl

theorem evalTemplateCircuit_of_isClassical {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) {C : TemplateCircuit q L w N}
    (hC : IsClassicalCircuit C) :
    evalTemplateCircuit V C =
      Matrix.of fun x y : QubitBasis N => if x = runClassicalCircuit C y then 1 else 0 := by
  induction C with
  | nil =>
      ext x y
      simp only [evalTemplateCircuit_nil, Matrix.one_apply, Matrix.of_apply, runClassicalCircuit_nil]
      rfl
  | cons g rest ih =>
      have hg : IsClassicalStep g = true := hC g List.mem_cons_self
      have hrest : IsClassicalCircuit rest := fun g' hg' => hC g' (List.mem_cons_of_mem g hg')
      have hsplit : g :: rest = [g] ++ rest := rfl
      rw [hsplit, evalTemplateCircuit_append, evalTemplateCircuit_singleton, ih hrest]
      ext x y
      rw [Matrix.mul_apply]
      have hterm : ∀ z : QubitBasis N,
          (Matrix.of fun a b : QubitBasis N => if a = runClassicalCircuit rest b then (1 : ℂ) else 0) x z *
            evalTemplateStep V g z y =
          if z = runClassicalStep g y then
            (if x = runClassicalCircuit rest (runClassicalStep g y) then 1 else 0)
          else 0 := by
        intro z
        rw [evalTemplateStep_of_isClassical V hg z y]
        by_cases hz : z = runClassicalStep g y
        · subst hz; simp [Matrix.of_apply]
        · simp [Matrix.of_apply, hz]
      simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (runClassicalStep g y)]
      simp only [Finset.mem_univ, ↓reduceIte, Matrix.of_apply, List.singleton_append, runClassicalCircuit_cons]
      rfl

/-- Target wire modified by a `{pauliX, cnot, toffoli}` step (if any). -/
def stepTargetWire {q L w N : ℕ} : TemplateStep q L w N → Option (Fin N)
  | .pauliX a => some a
  | .cnot _ targ _ => some targ
  | .toffoli _ _ targ _ _ _ => some targ
  | _ => none

/-- True iff `g` neither reads nor writes wire `i`. -/
def stepDisjointWire {q L w N : ℕ} (g : TemplateStep q L w N) (i : Fin N) : Prop :=
  match g with
  | .pauliX a => i ≠ a
  | .cnot c t _ => i ≠ c ∧ i ≠ t
  | .toffoli c₁ c₂ t _ _ _ => i ≠ c₁ ∧ i ≠ c₂ ∧ i ≠ t
  | .hadamard a => i ≠ a
  | .pauliZ a => i ≠ a
  | .ctrlStage _ _ ctrl wires _ => i ≠ ctrl ∧ ∀ k, wires k ≠ i

theorem runClassicalCircuit_untouched {q L w N : ℕ}
    (C : TemplateCircuit q L w N) (i : Fin N)
    (hno : ∀ g ∈ C, stepTargetWire g ≠ some i) (y : QubitBasis N) :
    runClassicalCircuit C y i = y i := by
  induction C generalizing y with
  | nil => rfl
  | cons g rest ih =>
      rw [runClassicalCircuit_cons,
        ih (fun g' hg' => hno g' (List.mem_cons_of_mem _ hg'))]
      have hg := hno g List.mem_cons_self
      cases g with
      | pauliX a =>
          have hia : i ≠ a := fun h => hg (by simp [stepTargetWire, h])
          simp [runClassicalStep, updateWire, hia]
      | cnot ctrl targ _ =>
          have hit : i ≠ targ := fun h => hg (by simp [stepTargetWire, h])
          simp [runClassicalStep, updateWire, hit]
      | toffoli c₁ c₂ targ _ _ _ =>
          have hit : i ≠ targ := fun h => hg (by simp [stepTargetWire, h])
          simp [runClassicalStep, updateWire, hit]
      | _ => rfl

theorem runClassicalStep_updateWire_comm {q L w N : ℕ}
    (g : TemplateStep q L w N) (i : Fin N) (hg : stepDisjointWire g i)
    (y : QubitBasis N) (v : Bool) :
    runClassicalStep g (updateWire y i v) = updateWire (runClassicalStep g y) i v := by
  cases g with
  | pauliX a =>
      have hia : i ≠ a := hg
      funext k
      by_cases hki : k = i
      · subst hki; simp [runClassicalStep, updateWire, hia]
      · by_cases hka : k = a
        · subst hka; simp [runClassicalStep, updateWire, hki]
        · simp [runClassicalStep, updateWire, hki, hka]
  | cnot c t _ =>
      rcases hg with ⟨hic, hit⟩
      funext k
      by_cases hki : k = i
      · subst hki; simp [runClassicalStep, updateWire, hit]
      · by_cases hkt : k = t
        · subst hkt; simp [runClassicalStep, updateWire, hki, Ne.symm hic]
        · simp [runClassicalStep, updateWire, hki, hkt]
  | toffoli c₁ c₂ t _ _ _ =>
      rcases hg with ⟨hic₁, hic₂, hit⟩
      funext k
      by_cases hki : k = i
      · subst hki; simp [runClassicalStep, updateWire, hit]
      · by_cases hkt : k = t
        · subst hkt; simp [runClassicalStep, updateWire, hki, Ne.symm hic₁, Ne.symm hic₂]
        · simp [runClassicalStep, updateWire, hki, hkt]
  | _ => rfl

theorem runClassicalCircuit_updateWire_comm {q L w N : ℕ}
    (C : TemplateCircuit q L w N) (i : Fin N)
    (hdisj : ∀ g ∈ C, stepDisjointWire g i)
    (y : QubitBasis N) (v : Bool) :
    runClassicalCircuit C (updateWire y i v) = updateWire (runClassicalCircuit C y) i v := by
  induction C generalizing y with
  | nil => rfl
  | cons g rest ih =>
      rw [runClassicalCircuit_cons, runClassicalCircuit_cons,
        runClassicalStep_updateWire_comm g i (hdisj g List.mem_cons_self) y v]
      exact ih (fun g' hg' => hdisj g' (List.mem_cons_of_mem _ hg')) _

/-- Bennett compute-copy-uncompute theorem: if `C` is disjoint from `outWire`, then
`C ++ [.cnot resWire outWire hne] ++ C.reverse` XORs `(runClassicalCircuit C y) resWire` into
`outWire` and restores every other wire identically to `y`. -/
theorem runClassicalCircuit_compute_copy_uncompute {q L w N : ℕ}
    (C : TemplateCircuit q L w N) (resWire outWire : Fin N) (hne : resWire ≠ outWire)
    (hdisj : ∀ g ∈ C, stepDisjointWire g outWire) (y : QubitBasis N) :
    runClassicalCircuit (C ++ [.cnot resWire outWire hne] ++ C.reverse) y =
      updateWire y outWire (xor (runClassicalCircuit C y resWire) (y outWire)) := by
  have hno_targ : ∀ g ∈ C, stepTargetWire g ≠ some outWire := by
    intro g hg
    have hd := hdisj g hg
    cases g <;> simp [stepTargetWire, stepDisjointWire] at hd ⊢
    · exact fun h => hd h.symm
    · exact fun h => hd.2 h.symm
    · exact fun h => hd.2.2 h.symm
  have hdisj_rev : ∀ g ∈ C.reverse, stepDisjointWire g outWire := fun g hg =>
    hdisj g (List.mem_reverse.mp hg)
  rw [runClassicalCircuit_append, runClassicalCircuit_append]
  have hout_unch : runClassicalCircuit C y outWire = y outWire :=
    runClassicalCircuit_untouched C outWire hno_targ y
  change runClassicalCircuit C.reverse
      (updateWire (runClassicalCircuit C y) outWire
        (xor (runClassicalCircuit C y resWire) (runClassicalCircuit C y outWire))) = _
  rw [hout_unch, runClassicalCircuit_updateWire_comm C.reverse outWire hdisj_rev,
    runClassicalCircuit_reverse]

/-! ## 2. Exact Controlled-`Z` and Conjugated Controlled Phase Reflections -/

/-- Exact `2`-wire controlled-`Z` circuit `[H(targ), CNOT(ctrl, targ), H(targ)]`. -/
def czWireCircuit {q L w N : ℕ} (ctrl targ : Fin N) (hne : ctrl ≠ targ) :
    TemplateCircuit q L w N :=
  [.hadamard targ, .cnot ctrl targ hne, .hadamard targ]

theorem evalTemplateCircuit_czWireCircuit {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (ctrl targ : Fin N) (hne : ctrl ≠ targ) :
    evalTemplateCircuit V (czWireCircuit ctrl targ hne) =
      Matrix.diagonal (fun y : QubitBasis N => if y ctrl && y targ then (-1 : ℂ) else 1) := by
  have hsplit : (czWireCircuit ctrl targ hne : TemplateCircuit q L w N) =
      ([.hadamard targ] ++ [.cnot ctrl targ hne]) ++ [.hadamard targ] := rfl
  rw [hsplit, evalTemplateCircuit_append, evalTemplateCircuit_append,
    evalTemplateCircuit_singleton, evalTemplateCircuit_singleton]
  set H := evalTemplateStep V (.hadamard targ : TemplateStep q L w N)
  set CX := evalTemplateStep V (.cnot ctrl targ hne : TemplateStep q L w N)
  have hH_apply : ∀ u v : QubitBasis N,
      H u v =
        if ∀ i : Fin N, i ≠ targ → u i = v i then
          ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if u targ && v targ then -1 else 1)
        else 0 := fun _ _ => rfl
  have hCX_apply : ∀ u v : QubitBasis N,
      CX u v = if u = updateWire v targ (xor (v ctrl) (v targ)) then 1 else 0 := fun _ _ => rfl
  have hsq2 : (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
    push_cast; rfl
  -- First compute `(CX * H) u y`: since `CX` permutes `z ↦ σ z` (involution), `(CX * H) u y = H (σ u) y`.
  let σ : QubitBasis N → QubitBasis N := fun u => updateWire u targ (xor (u ctrl) (u targ))
  have hσ_invol : ∀ u : QubitBasis N, σ (σ u) = u := fun u =>
    runClassicalStep_invol (.cnot ctrl targ hne : TemplateStep q L w N) u
  have hCX_H : ∀ u y : QubitBasis N, (CX * H) u y = H (σ u) y := by
    intro u y
    rw [Matrix.mul_apply]
    have hterm : ∀ z : QubitBasis N,
        CX u z * H z y = if z = σ u then H (σ u) y else 0 := by
      intro z
      rw [hCX_apply]
      by_cases hz : z = σ u
      · subst hz; simp [σ, hσ_invol u]
      · have hne' : u ≠ σ z := fun h => hz (by rw [h, hσ_invol z])
        simp [σ, hz, hne']
    simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (σ u)]
    simp
  ext x y
  rw [Matrix.mul_apply]
  simp_rw [hCX_H]
  -- Support of `u ↦ H x u * H (σ u) y` is contained in `{updateWire x targ false, updateWire x targ true}`.
  have hsub :
      (∑ u : QubitBasis N, H x u * H (σ u) y) =
        H x (updateWire x targ false) * H (σ (updateWire x targ false)) y +
        H x (updateWire x targ true) * H (σ (updateWire x targ true)) y := by
    let pair : Finset (QubitBasis N) := {updateWire x targ false, updateWire x targ true}
    have hne_pair : updateWire x targ false ≠ updateWire x targ true := by
      intro h; have ha := congrFun h targ; simp [updateWire] at ha
    rw [← Finset.sum_subset (Finset.subset_univ pair)]
    · exact Finset.sum_pair hne_pair
    · intro u _ hunot
      have hdiff : ¬ (∀ i : Fin N, i ≠ targ → x i = u i) := by
        intro hall
        apply hunot
        cases hut : u targ
        · have hu_eq : u = updateWire x targ false := by
            funext i
            by_cases hit : i = targ
            · subst hit; simp [updateWire, hut]
            · simp [updateWire, hit, (hall i hit).symm]
          exact hu_eq ▸ Finset.mem_insert_self _ _
        · have hu_eq : u = updateWire x targ true := by
            funext i
            by_cases hit : i = targ
            · subst hit; simp [updateWire, hut]
            · simp [updateWire, hit, (hall i hit).symm]
          have hmem : updateWire x targ true ∈ pair := by simp [pair]
          exact hu_eq ▸ hmem
      have h0 : H x u = 0 := by
        rw [hH_apply, ite_eq_right_iff.mpr fun h => False.elim (hdiff h)]
      rw [h0, zero_mul]
  rw [hsub]
  have hσ_other : ∀ (u : QubitBasis N) (i : Fin N), i ≠ targ → σ u i = u i := fun u i hi => by
    simp [σ, updateWire, hi]
  by_cases hall_xy : ∀ i : Fin N, i ≠ targ → x i = y i
  · have hf_x : ∀ i : Fin N, i ≠ targ → x i = updateWire x targ false i := fun i hi => by
      simp [updateWire, hi]
    have ht_x : ∀ i : Fin N, i ≠ targ → x i = updateWire x targ true i := fun i hi => by
      simp [updateWire, hi]
    have hf_y : ∀ i : Fin N, i ≠ targ → σ (updateWire x targ false) i = y i := fun i hi => by
      rw [hσ_other _ i hi]; simp [updateWire, hi, hall_xy i hi]
    have ht_y : ∀ i : Fin N, i ≠ targ → σ (updateWire x targ true) i = y i := fun i hi => by
      rw [hσ_other _ i hi]; simp [updateWire, hi, hall_xy i hi]
    simp only [hH_apply]
    rw [ite_eq_left_iff.mpr fun h => False.elim (h hf_x),
        ite_eq_left_iff.mpr fun h => False.elim (h hf_y),
        ite_eq_left_iff.mpr fun h => False.elim (h ht_x),
        ite_eq_left_iff.mpr fun h => False.elim (h ht_y)]
    have huf : updateWire x targ false targ = false := by simp [updateWire]
    have hut : updateWire x targ true targ = true := by simp [updateWire]
    have hσf : σ (updateWire x targ false) targ = x ctrl := by
      simp [σ, updateWire, hne]
    have hσt : σ (updateWire x targ true) targ = !x ctrl := by
      simp [σ, updateWire, hne]
    rw [huf, hut, hσf, hσt]
    have hctrl_eq : x ctrl = y ctrl := hall_xy ctrl hne
    by_cases hxt_eq : x targ = y targ
    · have hxy : x = y := by
        funext i
        by_cases hit : i = targ
        · subst hit; exact hxt_eq
        · exact hall_xy i hit
      subst hxy
      rw [Matrix.diagonal_apply_eq]
      cases hxc : x ctrl <;> cases hxt : x targ <;>
        simp only [Bool.and_false, Bool.and_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg]
      · linear_combination 2 * hsq2
      · linear_combination 2 * hsq2
      · linear_combination 2 * hsq2
      · linear_combination -2 * hsq2
    · have hxy : x ≠ y := fun h => hxt_eq (congrFun h targ)
      rw [Matrix.diagonal_apply_ne _ hxy, hctrl_eq]
      cases hyc : y ctrl <;> cases hxt : x targ <;> cases hyt : y targ
      all_goals
        try (exact False.elim (hxt_eq (hxt.trans hyt.symm)))
      all_goals
        simp only [Bool.and_false, Bool.and_true,
          Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, mul_one, mul_neg]
        ring
  · have hxy : x ≠ y := fun h => hall_xy fun i _ => congrFun h i
    rw [Matrix.diagonal_apply_ne _ hxy]
    have hnf : ¬ (∀ i : Fin N, i ≠ targ → σ (updateWire x targ false) i = y i) := by
      intro hf; apply hall_xy; intro i hi
      have := hf i hi; simp only [hσ_other _ i hi, updateWire, hi, ↓reduceIte] at this; exact this
    have hnt : ¬ (∀ i : Fin N, i ≠ targ → σ (updateWire x targ true) i = y i) := by
      intro ht; apply hall_xy; intro i hi
      have := ht i hi; simp only [hσ_other _ i hi, updateWire, hi, ↓reduceIte] at this; exact this
    simp only [hH_apply]
    rw [ite_eq_right_iff.mpr fun h => False.elim (hnf h),
        ite_eq_right_iff.mpr fun h => False.elim (hnt h), mul_zero, mul_zero, add_zero]

/-- Conjugating `czWireCircuit ctrl res hne` by a classical circuit `C` (which does not write to
`ctrl`) implements the exact diagonal phase reflection multiplying `|y⟩` by `-1` iff
`y ctrl && (runClassicalCircuit C y) res`. -/
theorem evalTemplateCircuit_ctrlPhaseFlip {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (C : TemplateCircuit q L w N) (hC : IsClassicalCircuit C)
    (ctrl res : Fin N) (hne : ctrl ≠ res)
    (hctrl_untouched : ∀ g ∈ C, stepTargetWire g ≠ some ctrl) :
    evalTemplateCircuit V (C ++ czWireCircuit ctrl res hne ++ C.reverse) =
      Matrix.diagonal (fun y : QubitBasis N =>
        if y ctrl && (runClassicalCircuit C y) res then (-1 : ℂ) else 1) := by
  rw [evalTemplateCircuit_append, evalTemplateCircuit_append, ← Matrix.mul_assoc,
    evalTemplateCircuit_of_isClassical V hC,
    evalTemplateCircuit_of_isClassical V (isClassicalCircuit_reverse hC),
    evalTemplateCircuit_czWireCircuit V ctrl res hne]
  let A : Matrix (QubitBasis N) (QubitBasis N) ℂ :=
    (Matrix.of fun a b : QubitBasis N => if a = runClassicalCircuit C.reverse b then (1 : ℂ) else 0) *
      Matrix.diagonal (fun u : QubitBasis N => if u ctrl && u res then (-1 : ℂ) else 1)
  change (A * Matrix.of fun a b : QubitBasis N => if a = runClassicalCircuit C b then (1 : ℂ) else 0) = _
  ext x y
  rw [Matrix.mul_apply]
  have h1 : ∀ z : QubitBasis N,
      A x z * (Matrix.of fun a b : QubitBasis N => if a = runClassicalCircuit C b then (1 : ℂ) else 0) z y =
      if z = runClassicalCircuit C y then A x (runClassicalCircuit C y) else 0 := by
    intro z
    rw [Matrix.of_apply]
    by_cases hz : z = runClassicalCircuit C y
    · subst hz; simp
    · simp [hz]
  rw [Finset.sum_congr rfl fun z _ => h1 z,
    Finset.sum_ite_eq' Finset.univ (runClassicalCircuit C y)]
  simp only [Finset.mem_univ, ↓reduceIte]
  dsimp only [A]
  rw [Matrix.mul_diagonal, Matrix.of_apply,
    runClassicalCircuit_reverse C y,
    runClassicalCircuit_untouched C ctrl hctrl_untouched y]
  by_cases hxy : x = y
  · subst hxy; simp
  · simp [hxy]

/-! ## 3. Multi-Bit Pattern Match (`prefixMatchCircuit`) and Equality (`eqBitBlockCircuit`) -/

/-- Single step of `prefixMatchCircuit`: updates clean wire `accNext` to
`xor (accCur && (inp == patBit)) accNext` while restoring `inp` immediately. -/
def matchBitStep {q L w N : ℕ} (inp accCur accNext : Fin N) (patBit : Bool)
    (h_ca : accCur ≠ inp) (h_cn : accCur ≠ accNext) (h_in : inp ≠ accNext) :
    TemplateCircuit q L w N :=
  if patBit then
    [.toffoli accCur inp accNext h_ca h_cn h_in]
  else
    [.pauliX inp, .toffoli accCur inp accNext h_ca h_cn h_in, .pauliX inp]

theorem isClassicalCircuit_matchBitStep {q L w N : ℕ}
    (inp accCur accNext : Fin N) (patBit : Bool)
    (h_ca : accCur ≠ inp) (h_cn : accCur ≠ accNext) (h_in : inp ≠ accNext) :
    IsClassicalCircuit
      (matchBitStep inp accCur accNext patBit h_ca h_cn h_in : TemplateCircuit q L w N) := by
  unfold matchBitStep
  cases patBit
  · intro g hg; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil,
      or_false] at hg
    rcases hg with rfl | rfl | rfl <;> rfl
  · intro g hg; simp only [↓reduceIte, List.mem_singleton] at hg
    subst hg; rfl

theorem runClassicalCircuit_matchBitStep {q L w N : ℕ}
    (inp accCur accNext : Fin N) (patBit : Bool)
    (h_ca : accCur ≠ inp) (h_cn : accCur ≠ accNext) (h_in : inp ≠ accNext)
    (y : QubitBasis N) :
    runClassicalCircuit
      (matchBitStep inp accCur accNext patBit h_ca h_cn h_in : TemplateCircuit q L w N) y =
      updateWire y accNext (xor (y accCur && (y inp == patBit)) (y accNext)) := by
  unfold matchBitStep
  cases patBit
  · simp only [Bool.false_eq_true, ↓reduceIte, runClassicalCircuit, List.foldl]
    funext k
    by_cases hkn : k = accNext
    · subst hkn
      simp only [runClassicalStep, updateWire, ↓reduceIte, h_ca, h_in.symm]
      cases y inp <;> cases y accCur <;> cases y k <;> rfl
    · by_cases hki : k = inp
      · subst hki
        simp [runClassicalStep, updateWire, hkn]
      · simp [runClassicalStep, updateWire, hkn, hki]
  · simp only [↓reduceIte, runClassicalCircuit, List.foldl]
    funext k
    by_cases hkn : k = accNext
    · subst hkn
      simp [runClassicalStep, updateWire]
    · simp [runClassicalStep, updateWire, hkn]

/-- Prefix-AND pattern matcher testing `∀ i : Fin K, y (inp i) = pat i` into `acc ⟨K, _⟩` when
`acc 0 .. acc K` start at `false`. -/
def prefixMatchCircuit {q L w N K : ℕ}
    (inp : Fin K → Fin N) (pat : Fin K → Bool) (acc : Fin (K + 1) ↪ Fin N)
    (hdisj : ∀ (i : Fin K) (s : Fin (K + 1)), inp i ≠ acc s) :
    TemplateCircuit q L w N :=
  [.pauliX (acc 0)] ++
    ((List.finRange K).flatMap fun i =>
      let s0 : Fin (K + 1) := i.castSucc
      let s1 : Fin (K + 1) := i.succ
      matchBitStep (inp i) (acc s0) (acc s1) (pat i)
        (hdisj i s0).symm
        (fun h => Nat.ne_of_lt (Nat.lt_succ_self i.val) (Fin.mk.inj (acc.injective h)))
        (hdisj i s1))

theorem isClassicalCircuit_prefixMatchCircuit {q L w N K : ℕ}
    (inp : Fin K → Fin N) (pat : Fin K → Bool) (acc : Fin (K + 1) ↪ Fin N)
    (hdisj : ∀ (i : Fin K) (s : Fin (K + 1)), inp i ≠ acc s) :
    IsClassicalCircuit (prefixMatchCircuit inp pat acc hdisj : TemplateCircuit q L w N) := by
  refine isClassicalCircuit_append (by intro g hg; simp at hg; subst hg; rfl) ?_
  refine isClassicalCircuit_flatMap _ _ fun i _ => ?_
  exact isClassicalCircuit_matchBitStep _ _ _ _ _ _ _

theorem stepDisjointWire_prefixMatchCircuit {q L w N K : ℕ}
    (inp : Fin K → Fin N) (pat : Fin K → Bool) (acc : Fin (K + 1) ↪ Fin N)
    (hdisj : ∀ (i : Fin K) (s : Fin (K + 1)), inp i ≠ acc s)
    (z : Fin N) (hz_inp : ∀ i, z ≠ inp i) (hz_acc : ∀ s, z ≠ acc s) :
    ∀ g ∈ (prefixMatchCircuit inp pat acc hdisj : TemplateCircuit q L w N),
      stepDisjointWire g z := by
  intro g hg
  unfold prefixMatchCircuit at hg
  rcases List.mem_append.mp hg with h0 | hrest
  · simp at h0; subst h0; exact hz_acc 0
  · rcases List.mem_flatMap.mp hrest with ⟨i, _, hgi⟩
    unfold matchBitStep at hgi
    cases hpat : pat i
    · simp only [hpat, Bool.false_eq_true, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false] at hgi
      rcases hgi with rfl | rfl | rfl
      · exact hz_inp i
      · exact ⟨hz_acc _, hz_inp i, hz_acc _⟩
      · exact hz_inp i
    · simp only [hpat, ↓reduceIte, List.mem_singleton] at hgi
      subst hgi
      exact ⟨hz_acc _, hz_inp i, hz_acc _⟩

theorem runClassicalCircuit_prefixMatchCircuit {q L w N K : ℕ}
    (inp : Fin K → Fin N) (pat : Fin K → Bool) (acc : Fin (K + 1) ↪ Fin N)
    (hdisj : ∀ (i : Fin K) (s : Fin (K + 1)), inp i ≠ acc s)
    (y : QubitBasis N) (hacc_zero : ∀ s : Fin (K + 1), y (acc s) = false) :
    (∀ z : Fin N, (∀ s : Fin (K + 1), acc s ≠ z) →
      runClassicalCircuit (prefixMatchCircuit inp pat acc hdisj : TemplateCircuit q L w N) y z = y z) ∧
    (∀ s : Fin (K + 1),
      runClassicalCircuit (prefixMatchCircuit inp pat acc hdisj : TemplateCircuit q L w N) y (acc s) =
        decide (∀ i : Fin K, i.val < s.val → y (inp i) = pat i)) := by
  unfold prefixMatchCircuit
  rw [runClassicalCircuit_append]
  set y₀ := runClassicalCircuit ([.pauliX (acc 0)] : TemplateCircuit q L w N) y
  have hy₀_other : ∀ z : Fin N, z ≠ acc 0 → y₀ z = y z := fun z hz => by
    simp [y₀, runClassicalCircuit, runClassicalStep, updateWire, hz]
  have hy₀_acc0 : y₀ (acc 0) = true := by
    simp [y₀, runClassicalCircuit, runClassicalStep, updateWire, hacc_zero 0]
  -- Induction across the prefix `(List.finRange K).take m` for `m ≤ K`.
  let stepFn (i : Fin K) : TemplateCircuit q L w N :=
    matchBitStep (inp i) (acc i.castSucc) (acc i.succ) (pat i)
      (hdisj i i.castSucc).symm
      (fun h => Nat.ne_of_lt (Nat.lt_succ_self i.val) (Fin.mk.inj (acc.injective h)))
      (hdisj i i.succ)
  suffices hpref : ∀ (m : ℕ) (hm : m ≤ K),
      let ym := runClassicalCircuit (((List.finRange K).take m).flatMap stepFn) y₀
      (∀ z : Fin N, (∀ s : Fin (K + 1), acc s ≠ z) → ym z = y z) ∧
      (∀ s : Fin (K + 1),
        ym (acc s) =
          if s.val ≤ m then decide (∀ i : Fin K, i.val < s.val → y (inp i) = pat i)
          else false) by
    have hfull := hpref K (le_refl K)
    have htake : (List.finRange K).take K = List.finRange K := by
      rw [List.take_of_length_le (by simp)]
    rw [htake] at hfull
    refine ⟨hfull.1, fun s => ?_⟩
    rw [hfull.2 s]
    have hs : s.val ≤ K := Nat.lt_succ_iff.mp s.isLt
    simp [hs]
  intro m hm
  induction m with
  | zero =>
      simp only [List.take_zero, List.flatMap_nil, runClassicalCircuit_nil]
      refine ⟨fun z hz => hy₀_other z (hz 0).symm, fun s => ?_⟩
      by_cases hs0 : s.val ≤ 0
      · have hs_eq : s = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hs_eq
        simp [hy₀_acc0]
      · have hs_ne : acc s ≠ acc 0 := fun h => hs0 (by
          have h1 := congrArg Fin.val (acc.injective h)
          simp only [Fin.val_zero] at h1; omega)
        simp [hs0, hy₀_other (acc s) hs_ne, hacc_zero s]
  | succ k ih =>
      have hk_lt : k < K := Nat.lt_of_succ_le hm
      obtain ⟨ih_other, ih_acc⟩ := ih (Nat.le_of_lt hk_lt)
      have hlen : k < (List.finRange K).length := by simp [hk_lt]
      have hget : (List.finRange K)[k] = ⟨k, hk_lt⟩ := by simp
      have htake_succ : (List.finRange K).take (k + 1) =
          (List.finRange K).take k ++ [⟨k, hk_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlen, hget]
        rfl
      simp only [htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, runClassicalCircuit_append]
      set yk := runClassicalCircuit (((List.finRange K).take k).flatMap stepFn) y₀
      let ik : Fin K := ⟨k, hk_lt⟩
      have hstep := runClassicalCircuit_matchBitStep (q := q) (L := L) (w := w)
        (inp ik) (acc ik.castSucc) (acc ik.succ) (pat ik)
        (hdisj ik ik.castSucc).symm
        (fun h => Nat.ne_of_lt (Nat.lt_succ_self ik.val) (Fin.mk.inj (acc.injective h)))
        (hdisj ik ik.succ) yk
      change (∀ z : Fin N, (∀ s, acc s ≠ z) →
          runClassicalCircuit (stepFn ik) yk z = y z) ∧
        (∀ s : Fin (K + 1), runClassicalCircuit (stepFn ik) yk (acc s) = _)
      dsimp only [stepFn]
      rw [hstep]
      have hyk_inp : yk (inp ik) = y (inp ik) :=
        ih_other (inp ik) (fun s => (hdisj ik s).symm)
      have hyk_cur : yk (acc ik.castSucc) =
          decide (∀ i : Fin K, i.val < k → y (inp i) = pat i) := by
        rw [ih_acc ik.castSucc]
        have hv : ik.castSucc.val = k := rfl
        rw [ite_eq_left_iff.mpr fun h => False.elim (h (by omega)), hv]
      have hyk_nxt : yk (acc ik.succ) = false := by
        rw [ih_acc ik.succ]
        have hv : ik.succ.val = k + 1 := rfl
        exact ite_eq_right_iff.mpr fun h => False.elim ((by omega : ¬ (k + 1 ≤ k)) (hv ▸ h))
      refine ⟨fun z hz => ?_, fun s => ?_⟩
      · have hne : z ≠ acc ik.succ := (hz ik.succ).symm
        simp only [updateWire, hne, ↓reduceIte]; exact ih_other z hz
      · by_cases hsk : s = ik.succ
        · subst hsk
          have hv : ik.succ.val = k + 1 := rfl
          simp only [updateWire, ↓reduceIte, hyk_cur, hyk_inp, hyk_nxt, Bool.xor_false, hv, le_refl]
          by_cases h1 : ∀ i : Fin K, i.val < k → y (inp i) = pat i
          · rw [decide_eq_true h1, Bool.true_and]
            by_cases h2 : y (inp ik) = pat ik
            · have hall : ∀ i : Fin K, i.val < k + 1 → y (inp i) = pat i := by
                intro i hi
                by_cases hik : i.val < k
                · exact h1 i hik
                · have hieq : i = ik := Fin.ext (by change i.val = k; omega)
                  subst hieq; exact h2
              rw [beq_iff_eq.mpr h2, decide_eq_true hall]
            · have hnall : ¬ (∀ i : Fin K, i.val < k + 1 → y (inp i) = pat i) :=
                fun hall => h2 (hall ik (Nat.lt_succ_self k))
              rw [beq_eq_false_iff_ne.mpr h2, decide_eq_false hnall]
          · have hnall : ¬ (∀ i : Fin K, i.val < k + 1 → y (inp i) = pat i) :=
              fun hall => h1 (fun i hi => hall i (Nat.lt_succ_of_lt hi))
            rw [decide_eq_false h1, Bool.false_and, decide_eq_false hnall]
        · have hne_acc : acc s ≠ acc ik.succ := fun h => hsk (acc.injective h)
          simp only [updateWire, hne_acc, ↓reduceIte, ih_acc s]
          have hiff : (s.val ≤ k) ↔ (s.val ≤ k + 1) := by
            have hs_ne_k1 : s.val ≠ k + 1 := fun h => hsk (Fin.ext h)
            omega
          by_cases hle : s.val ≤ k
          · have hle' : s.val ≤ k + 1 := hiff.mp hle
            simp [hle, hle']
          · have hle' : ¬ (s.val ≤ k + 1) := fun h => hle (hiff.mpr h)
            simp [hle, hle']

/-- Reversible `K`-bit equality comparator XORing `decide (∀ i : Fin K, y (a i) = y (b i))` into
`outWire` using `2 * K + 1` clean scratch wires `scr : Fin (2 * K + 1) ↪ Fin N`. -/
def eqBitBlockCircuit {q L w N K : ℕ}
    (a b : Fin K → Fin N) (scr : Fin (2 * K + 1) ↪ Fin N) (outWire : Fin N)
    (ha_scr : ∀ i s, a i ≠ scr s) (hb_scr : ∀ i s, b i ≠ scr s)
    (_ha_out : ∀ i, a i ≠ outWire) (_hb_out : ∀ i, b i ≠ outWire)
    (hscr_out : ∀ s, scr s ≠ outWire) :
    TemplateCircuit q L w N :=
  let d (i : Fin K) : Fin N := scr ⟨i.val, by omega⟩
  let acc : Fin (K + 1) ↪ Fin N :=
    ⟨fun s => scr ⟨K + s.val, by omega⟩, fun s₁ s₂ h => by
      have h1 : K + s₁.val = K + s₂.val := congrArg Fin.val (scr.injective h)
      exact Fin.ext (by omega)⟩
  have hd_acc : ∀ (i : Fin K) (s : Fin (K + 1)), d i ≠ acc s := fun i s h => by
    have h1 : i.val = K + s.val := congrArg Fin.val (scr.injective h)
    omega
  let xnorPrep : TemplateCircuit q L w N :=
    (List.finRange K).flatMap fun i =>
      [.pauliX (d i),
       .cnot (a i) (d i) (ha_scr i ⟨i.val, by omega⟩),
       .cnot (b i) (d i) (hb_scr i ⟨i.val, by omega⟩)]
  let comp : TemplateCircuit q L w N :=
    xnorPrep ++ prefixMatchCircuit d (fun _ => true) acc hd_acc
  comp ++ [.cnot (acc (Fin.last K)) outWire (hscr_out ⟨K + K, by omega⟩)] ++ comp.reverse

theorem isClassicalCircuit_eqBitBlockCircuit {q L w N K : ℕ}
    (a b : Fin K → Fin N) (scr : Fin (2 * K + 1) ↪ Fin N) (outWire : Fin N)
    (ha_scr : ∀ i s, a i ≠ scr s) (hb_scr : ∀ i s, b i ≠ scr s)
    (ha_out : ∀ i, a i ≠ outWire) (hb_out : ∀ i, b i ≠ outWire)
    (hscr_out : ∀ s, scr s ≠ outWire) :
    IsClassicalCircuit
      (eqBitBlockCircuit a b scr outWire ha_scr hb_scr ha_out hb_out hscr_out :
        TemplateCircuit q L w N) := by
  let d (i : Fin K) : Fin N := scr ⟨i.val, by omega⟩
  let acc : Fin (K + 1) ↪ Fin N :=
    ⟨fun s => scr ⟨K + s.val, by omega⟩, fun s₁ s₂ h => by
      have h1 : K + s₁.val = K + s₂.val := congrArg Fin.val (scr.injective h)
      exact Fin.ext (by omega)⟩
  have hd_acc : ∀ (i : Fin K) (s : Fin (K + 1)), d i ≠ acc s := fun i s h => by
    have h1 : i.val = K + s.val := congrArg Fin.val (scr.injective h)
    omega
  have hxnor : IsClassicalCircuit
      ((List.finRange K).flatMap fun i : Fin K =>
        ([.pauliX (d i),
          .cnot (a i) (d i) (ha_scr i ⟨i.val, by omega⟩),
          .cnot (b i) (d i) (hb_scr i ⟨i.val, by omega⟩)] :
          TemplateCircuit q L w N)) :=
    isClassicalCircuit_flatMap _ _ fun i _ => by
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl | rfl <;> rfl
  have hpm : IsClassicalCircuit (prefixMatchCircuit d (fun _ => true) acc hd_acc :
      TemplateCircuit q L w N) :=
    isClassicalCircuit_prefixMatchCircuit d (fun _ => true) acc hd_acc
  have hcomp := isClassicalCircuit_append hxnor hpm
  exact isClassicalCircuit_append
    (isClassicalCircuit_append hcomp (by
      intro g hg; simp only [List.mem_singleton] at hg; subst hg; rfl))
    (isClassicalCircuit_reverse hcomp)

theorem runClassicalCircuit_eqBitBlockCircuit {q L w N K : ℕ}
    (a b : Fin K → Fin N) (scr : Fin (2 * K + 1) ↪ Fin N) (outWire : Fin N)
    (ha_scr : ∀ i s, a i ≠ scr s) (hb_scr : ∀ i s, b i ≠ scr s)
    (ha_out : ∀ i, a i ≠ outWire) (hb_out : ∀ i, b i ≠ outWire)
    (hscr_out : ∀ s, scr s ≠ outWire)
    (y : QubitBasis N) (hscr_zero : ∀ s : Fin (2 * K + 1), y (scr s) = false) :
    runClassicalCircuit
      (eqBitBlockCircuit a b scr outWire ha_scr hb_scr ha_out hb_out hscr_out :
        TemplateCircuit q L w N) y =
      updateWire y outWire (xor (decide (∀ i : Fin K, y (a i) = y (b i))) (y outWire)) := by
  let d (i : Fin K) : Fin N := scr ⟨i.val, by omega⟩
  let acc : Fin (K + 1) ↪ Fin N :=
    ⟨fun s => scr ⟨K + s.val, by omega⟩, fun s₁ s₂ h => by
      have h1 : K + s₁.val = K + s₂.val := congrArg Fin.val (scr.injective h)
      exact Fin.ext (by omega)⟩
  have hd_acc : ∀ (i : Fin K) (s : Fin (K + 1)), d i ≠ acc s := fun i s h => by
    have h1 : i.val = K + s.val := congrArg Fin.val (scr.injective h)
    omega
  let xnorStep (i : Fin K) : TemplateCircuit q L w N :=
    [.pauliX (d i),
     .cnot (a i) (d i) (ha_scr i ⟨i.val, by omega⟩),
     .cnot (b i) (d i) (hb_scr i ⟨i.val, by omega⟩)]
  let xnorPrep : TemplateCircuit q L w N := (List.finRange K).flatMap xnorStep
  let comp : TemplateCircuit q L w N :=
    xnorPrep ++ prefixMatchCircuit d (fun _ => true) acc hd_acc
  have hdisj_comp : ∀ g ∈ comp, stepDisjointWire g outWire := by
    intro g hg
    rcases List.mem_append.mp hg with hx | hp
    · rcases List.mem_flatMap.mp hx with ⟨i, _, hgi⟩
      simp only [xnorStep, List.mem_cons, List.not_mem_nil, or_false] at hgi
      rcases hgi with rfl | rfl | rfl
      · exact (hscr_out _).symm
      · exact ⟨(ha_out i).symm, (hscr_out _).symm⟩
      · exact ⟨(hb_out i).symm, (hscr_out _).symm⟩
    · exact stepDisjointWire_prefixMatchCircuit d (fun _ => true) acc hd_acc outWire
        (fun i => (hscr_out _).symm) (fun s => (hscr_out _).symm) g hp
  have hccu := runClassicalCircuit_compute_copy_uncompute comp
    (acc (Fin.last K)) outWire (hscr_out ⟨K + K, by omega⟩) hdisj_comp y
  change runClassicalCircuit (comp ++ [.cnot (acc (Fin.last K)) outWire _] ++ comp.reverse) y = _
  rw [hccu]
  have hxnor_spec :
      let y₁ := runClassicalCircuit xnorPrep y
      (∀ z : Fin N, (∀ i : Fin K, d i ≠ z) → y₁ z = y z) ∧
      (∀ i : Fin K, y₁ (d i) = (y (a i) == y (b i))) := by
    suffices hpref : ∀ (m : ℕ) (hm : m ≤ K),
        let ym := runClassicalCircuit (((List.finRange K).take m).flatMap xnorStep) y
        (∀ z : Fin N, (∀ i : Fin K, d i ≠ z) → ym z = y z) ∧
        (∀ i : Fin K, ym (d i) = if i.val < m then (y (a i) == y (b i)) else false) by
      have hfull := hpref K (le_refl K)
      have htake : (List.finRange K).take K = List.finRange K :=
        List.take_of_length_le (by simp)
      rw [htake] at hfull
      exact ⟨hfull.1, fun i => by rw [hfull.2 i]; simp [i.isLt]⟩
    intro m hm
    induction m with
    | zero =>
        dsimp only [List.take_zero, List.flatMap_nil, runClassicalCircuit_nil]
        exact ⟨fun _ _ => rfl, fun i => by simp [d, hscr_zero]⟩
    | succ k ih =>
        have hk_lt : k < K := Nat.lt_of_succ_le hm
        obtain ⟨ih_o, ih_d⟩ := ih (Nat.le_of_lt hk_lt)
        have hlen : k < (List.finRange K).length := by simp [hk_lt]
        have hget : (List.finRange K)[k] = ⟨k, hk_lt⟩ := by simp
        have htake_succ : (List.finRange K).take (k + 1) =
            (List.finRange K).take k ++ [⟨k, hk_lt⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlen, hget]; rfl
        simp only [htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, runClassicalCircuit_append]
        set yk := runClassicalCircuit (((List.finRange K).take k).flatMap xnorStep) y
        let ik : Fin K := ⟨k, hk_lt⟩
        have hyk_a : yk (a ik) = y (a ik) :=
          ih_o (a ik) (fun i => (ha_scr ik ⟨i.val, by omega⟩).symm)
        have hyk_b : yk (b ik) = y (b ik) :=
          ih_o (b ik) (fun i => (hb_scr ik ⟨i.val, by omega⟩).symm)
        have hyk_d : yk (d ik) = false := by
          rw [ih_d ik]; simp [ik]
        have hstep_y : runClassicalCircuit (xnorStep ik) yk =
            updateWire yk (d ik) (y (a ik) == y (b ik)) := by
          dsimp [xnorStep, runClassicalCircuit, runClassicalStep]
          funext z
          by_cases hzd : z = d ik
          · subst hzd
            have ha_ne : a ik ≠ d ik := ha_scr ik ⟨ik.val, by omega⟩
            have hb_ne : b ik ≠ d ik := hb_scr ik ⟨ik.val, by omega⟩
            simp only [updateWire, ↓reduceIte, hyk_a, hyk_b, hyk_d, ha_ne, hb_ne]
            cases y (a ik) <;> cases y (b ik) <;> rfl
          · simp [updateWire, hzd]
        rw [hstep_y]
        refine ⟨fun z hz => ?_, fun i => ?_⟩
        · simp only [updateWire, (hz ik).symm, ↓reduceIte]; exact ih_o z hz
        · by_cases hik : i = ik
          · subst hik
            have hlt : ik.val < k + 1 := Nat.lt_succ_self k
            simp [updateWire, hlt]
          · have hne : d i ≠ d ik := fun h => hik (Fin.ext (by
              have h0 : (⟨i.val, by omega⟩ : Fin (2 * K + 1)) = ⟨ik.val, by omega⟩ :=
                scr.injective h
              exact Fin.mk.inj h0))
            simp only [updateWire, hne, ↓reduceIte, ih_d i]
            have hiff : i.val < k ↔ i.val < k + 1 := by
              have hne_val : i.val ≠ k := fun h => hik (Fin.ext h)
              omega
            by_cases hlt : i.val < k
            · simp [hlt, hiff.mp hlt]
            · have hlt' : ¬ (i.val < k + 1) := fun h => hlt (hiff.mpr h)
              simp [hlt, hlt']
  have hacc_zero' : ∀ s : Fin (K + 1), (runClassicalCircuit xnorPrep y) (acc s) = false := by
    intro s
    rw [hxnor_spec.1 (acc s) (fun i => hd_acc i s)]
    exact hscr_zero ⟨K + s.val, by omega⟩
  have hpm := (runClassicalCircuit_prefixMatchCircuit (q := q) (L := L) (w := w) d (fun _ => true) acc hd_acc
    (runClassicalCircuit xnorPrep y) hacc_zero').2 (Fin.last K)
  have hcomp_res : runClassicalCircuit comp y (acc (Fin.last K)) =
      decide (∀ i : Fin K, y (a i) = y (b i)) := by
    dsimp [comp]
    rw [runClassicalCircuit_append, hpm]
    have hiff : (∀ i : Fin K, i.val < (Fin.last K).val →
        runClassicalCircuit xnorPrep y (d i) = true) ↔
        (∀ i : Fin K, y (a i) = y (b i)) := by
      constructor
      · intro h i
        have hi := h i i.isLt
        rw [hxnor_spec.2 i, beq_iff_eq] at hi
        exact hi
      · intro h i _
        rw [hxnor_spec.2 i, beq_iff_eq]
        exact h i
    exact decide_eq_decide.mpr hiff
  exact congrArg (fun b => updateWire y outWire (xor b (y outWire))) hcomp_res

/-! ## 4. One-Hot Popcount Dynamic Program (`oneHotCountCircuit`) and Controlled-SWAP -/

/-- Single cell transition of `oneHotCountCircuit` updating `dp (j + 1) m` from row `j` and `ind j`. -/
def oneHotCellStep {q L w N C : ℕ}
    (ind : Fin C → Fin N) (dp : (Fin (C + 1) × Fin (C + 1)) ↪ Fin N)
    (hdisj : ∀ (j : Fin C) (p : Fin (C + 1) × Fin (C + 1)), ind j ≠ dp p)
    (j : Fin C) (m : Fin (C + 1)) : TemplateCircuit q L w N :=
  let zeroBranch : TemplateCircuit q L w N :=
    [.pauliX (ind j),
     .toffoli (ind j) (dp (j.castSucc, m)) (dp (j.succ, m))
       (hdisj j (j.castSucc, m))
       (hdisj j (j.succ, m))
       (fun h => Nat.ne_of_lt (Nat.lt_succ_self j.val)
         (Fin.mk.inj (congrArg Prod.fst (dp.injective h)))),
     .pauliX (ind j)]
  let oneBranch : TemplateCircuit q L w N :=
    if hm : 0 < m.val then
      let mPrev : Fin (C + 1) := ⟨m.val - 1, by omega⟩
      [.toffoli (ind j) (dp (j.castSucc, mPrev)) (dp (j.succ, m))
        (hdisj j (j.castSucc, mPrev))
        (hdisj j (j.succ, m))
        (fun h => Nat.ne_of_lt (Nat.lt_succ_self j.val)
          (Fin.mk.inj (congrArg Prod.fst (dp.injective h))))]
    else []
  zeroBranch ++ oneBranch

/-- `O(C^2)`-gate reversible one-hot popcount DP: starting from `dp = false`, sets every cell
`dp (j, m)` (`0 ≤ j, m ≤ C`) to `decide (|{i < j : y (ind i) = true}| = m)` while leaving all
other wires (including `ind`) unchanged. -/
def oneHotCountCircuit {q L w N C : ℕ}
    (ind : Fin C → Fin N) (dp : (Fin (C + 1) × Fin (C + 1)) ↪ Fin N)
    (hdisj : ∀ (j : Fin C) (p : Fin (C + 1) × Fin (C + 1)), ind j ≠ dp p) :
    TemplateCircuit q L w N :=
  [.pauliX (dp (0, 0))] ++
    ((List.finRange C).flatMap fun j =>
      (List.finRange (C + 1)).flatMap fun m =>
        oneHotCellStep ind dp hdisj j m)

theorem isClassicalCircuit_oneHotCountCircuit {q L w N C : ℕ}
    (ind : Fin C → Fin N) (dp : (Fin (C + 1) × Fin (C + 1)) ↪ Fin N)
    (hdisj : ∀ (j : Fin C) (p : Fin (C + 1) × Fin (C + 1)), ind j ≠ dp p) :
    IsClassicalCircuit (oneHotCountCircuit ind dp hdisj : TemplateCircuit q L w N) := by
  refine isClassicalCircuit_append (by intro g hg; simp at hg; subst hg; rfl) ?_
  refine isClassicalCircuit_flatMap _ _ fun j _ => ?_
  refine isClassicalCircuit_flatMap _ _ fun m _ => ?_
  unfold oneHotCellStep
  refine isClassicalCircuit_append
    (by intro g hg; simp at hg; rcases hg with rfl | rfl | rfl <;> rfl) ?_
  by_cases hm : 0 < m.val
  · simp only [hm, ↓reduceDIte]
    intro g hg; simp at hg; subst hg; rfl
  · simp only [hm, ↓reduceDIte]
    exact isClassicalCircuit_nil

theorem stepDisjointWire_oneHotCountCircuit {q L w N C : ℕ}
    (ind : Fin C → Fin N) (dp : (Fin (C + 1) × Fin (C + 1)) ↪ Fin N)
    (hdisj : ∀ (j : Fin C) (p : Fin (C + 1) × Fin (C + 1)), ind j ≠ dp p)
    (z : Fin N) (hz_ind : ∀ j, z ≠ ind j) (hz_dp : ∀ p, z ≠ dp p) :
    ∀ g ∈ (oneHotCountCircuit ind dp hdisj : TemplateCircuit q L w N),
      stepDisjointWire g z := by
  intro g hg
  unfold oneHotCountCircuit at hg
  rcases List.mem_append.mp hg with h0 | hrest
  · simp at h0; subst h0; exact hz_dp (0, 0)
  · rcases List.mem_flatMap.mp hrest with ⟨j, _, hgj⟩
    rcases List.mem_flatMap.mp hgj with ⟨m, _, hgjm⟩
    unfold oneHotCellStep at hgjm
    rcases List.mem_append.mp hgjm with hz0 | hz1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz0
      rcases hz0 with rfl | rfl | rfl
      · exact hz_ind j
      · exact ⟨hz_ind j, hz_dp _, hz_dp _⟩
      · exact hz_ind j
    · by_cases hm : 0 < m.val
      · simp only [hm, ↓reduceDIte, List.mem_singleton] at hz1
        subst hz1
        exact ⟨hz_ind j, hz_dp _, hz_dp _⟩
      · simp only [hm, ↓reduceDIte, List.not_mem_nil] at hz1

theorem runClassicalCircuit_oneHotCellStep {q L w N C : ℕ}
    (ind : Fin C → Fin N) (dp : (Fin (C + 1) × Fin (C + 1)) ↪ Fin N)
    (hdisj : ∀ (j : Fin C) (p : Fin (C + 1) × Fin (C + 1)), ind j ≠ dp p)
    (j : Fin C) (m : Fin (C + 1)) (y : QubitBasis N) :
    runClassicalCircuit (oneHotCellStep ind dp hdisj j m : TemplateCircuit q L w N) y =
      updateWire y (dp (j.succ, m))
        (xor
          (xor ((!y (ind j)) && y (dp (j.castSucc, m)))
            (if hm : 0 < m.val then y (ind j) && y (dp (j.castSucc, ⟨m.val - 1, by omega⟩))
             else false))
          (y (dp (j.succ, m)))) := by
  unfold oneHotCellStep
  rw [runClassicalCircuit_append]
  set y₁ := runClassicalCircuit
    ([.pauliX (ind j),
      .toffoli (ind j) (dp (j.castSucc, m)) (dp (j.succ, m)) _ _ _,
      .pauliX (ind j)] : TemplateCircuit q L w N) y
  have hy₁ : y₁ = updateWire y (dp (j.succ, m))
      (xor ((!y (ind j)) && y (dp (j.castSucc, m))) (y (dp (j.succ, m)))) := by
    dsimp [y₁, runClassicalCircuit, runClassicalStep]
    funext z
    by_cases hzt : z = dp (j.succ, m)
    · subst hzt
      have hne1 : dp (j.succ, m) ≠ ind j := (hdisj j (j.succ, m)).symm
      have hne2 : dp (j.castSucc, m) ≠ ind j := (hdisj j (j.castSucc, m)).symm
      simp [updateWire, hne1, hne2]
    · by_cases hzi : z = ind j
      · subst hzi
        simp [updateWire, hzt]
      · simp [updateWire, hzt, hzi]
  rw [hy₁]
  by_cases hm : 0 < m.val
  · simp only [hm, ↓reduceDIte, runClassicalCircuit, List.foldl]
    funext z
    by_cases hzt : z = dp (j.succ, m)
    · subst hzt
      have hne_ind : ind j ≠ dp (j.succ, m) := hdisj j (j.succ, m)
      have hne_prev : dp (j.castSucc, ⟨m.val - 1, by omega⟩) ≠ dp (j.succ, m) :=
        fun h => Nat.ne_of_lt (Nat.lt_succ_self j.val)
          (Fin.mk.inj (congrArg Prod.fst (dp.injective h)))
      simp only [runClassicalStep, updateWire, ↓reduceIte, hne_ind, hne_prev]
      cases y (ind j) <;> cases y (dp (j.castSucc, m)) <;>
        cases y (dp (j.castSucc, ⟨m.val - 1, by omega⟩)) <;> cases y (dp (j.succ, m)) <;> rfl
    · simp [runClassicalStep, updateWire, hzt]
  · simp only [hm, ↓reduceDIte, runClassicalCircuit_nil, Bool.xor_false]

theorem runClassicalCircuit_oneHotCountCircuit {q L w N C : ℕ}
    (ind : Fin C → Fin N) (dp : (Fin (C + 1) × Fin (C + 1)) ↪ Fin N)
    (hdisj : ∀ (j : Fin C) (p : Fin (C + 1) × Fin (C + 1)), ind j ≠ dp p)
    (y : QubitBasis N) (hdp_zero : ∀ p : Fin (C + 1) × Fin (C + 1), y (dp p) = false) :
    (∀ z : Fin N, (∀ p, dp p ≠ z) →
      runClassicalCircuit (oneHotCountCircuit ind dp hdisj : TemplateCircuit q L w N) y z = y z) ∧
    (∀ (j m : Fin (C + 1)),
      runClassicalCircuit (oneHotCountCircuit ind dp hdisj : TemplateCircuit q L w N) y (dp (j, m)) =
        decide (((Finset.univ.filter fun i : Fin C => i.val < j.val ∧ y (ind i) = true).card) = m.val)) := by
  unfold oneHotCountCircuit
  rw [runClassicalCircuit_append]
  set y₀ := runClassicalCircuit ([.pauliX (dp (0, 0))] : TemplateCircuit q L w N) y
  let rowCircuit (j : Fin C) : TemplateCircuit q L w N :=
    (List.finRange (C + 1)).flatMap fun m => oneHotCellStep ind dp hdisj j m
  -- Helper for one row `j`: updates row `j.succ` from row `j.castSucc` while leaving all other wires fixed.
  have hrow : ∀ (j : Fin C) (st : QubitBasis N),
      (∀ m : Fin (C + 1), st (dp (j.succ, m)) = false) →
      (∀ z : Fin N, (∀ m : Fin (C + 1), dp (j.succ, m) ≠ z) →
        runClassicalCircuit (rowCircuit j) st z = st z) ∧
      (∀ m : Fin (C + 1),
        runClassicalCircuit (rowCircuit j) st (dp (j.succ, m)) =
          xor ((!st (ind j)) && st (dp (j.castSucc, m)))
            (if hm : 0 < m.val then st (ind j) && st (dp (j.castSucc, ⟨m.val - 1, by omega⟩))
             else false)) := by
    intro j st hrow_zero
    suffices hcol : ∀ (r : ℕ) (hr : r ≤ C + 1),
        let str := runClassicalCircuit
          (((List.finRange (C + 1)).take r).flatMap fun m => oneHotCellStep ind dp hdisj j m) st
        (∀ z : Fin N, (∀ m : Fin (C + 1), dp (j.succ, m) ≠ z) → str z = st z) ∧
        (∀ m : Fin (C + 1),
          str (dp (j.succ, m)) =
            if m.val < r then
              xor ((!st (ind j)) && st (dp (j.castSucc, m)))
                (if hm : 0 < m.val then st (ind j) && st (dp (j.castSucc, ⟨m.val - 1, by omega⟩))
                 else false)
            else false) by
      have hfull := hcol (C + 1) (le_refl _)
      have htake : (List.finRange (C + 1)).take (C + 1) = List.finRange (C + 1) :=
        List.take_of_length_le (by simp)
      rw [htake] at hfull
      exact ⟨hfull.1, fun m => by rw [hfull.2 m]; simp [m.isLt]⟩
    intro r hr
    induction r with
    | zero =>
        dsimp only [List.take_zero, List.flatMap_nil, runClassicalCircuit_nil]
        exact ⟨fun _ _ => rfl, fun m => by simp [hrow_zero m]⟩
    | succ k ih =>
        have hk_lt : k < C + 1 := Nat.lt_of_succ_le hr
        obtain ⟨ih_o, ih_m⟩ := ih (Nat.le_of_lt hk_lt)
        have hlen : k < (List.finRange (C + 1)).length := by simp [hk_lt]
        have hget : (List.finRange (C + 1))[k] = ⟨k, hk_lt⟩ := by simp
        have htake_succ : (List.finRange (C + 1)).take (k + 1) =
            (List.finRange (C + 1)).take k ++ [⟨k, hk_lt⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem hlen, hget]; rfl
        simp only [htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, runClassicalCircuit_append]
        set stk := runClassicalCircuit
          (((List.finRange (C + 1)).take k).flatMap fun m => oneHotCellStep ind dp hdisj j m) st
        let mk : Fin (C + 1) := ⟨k, hk_lt⟩
        rw [runClassicalCircuit_oneHotCellStep ind dp hdisj j mk stk]
        have hstk_ind : stk (ind j) = st (ind j) :=
          ih_o (ind j) (fun m => (hdisj j (j.succ, m)).symm)
        have hstk_cur : ∀ m' : Fin (C + 1), stk (dp (j.castSucc, m')) = st (dp (j.castSucc, m')) :=
          fun m' => ih_o (dp (j.castSucc, m')) fun m h =>
            Nat.ne_of_lt (Nat.lt_succ_self j.val)
              (Fin.mk.inj (congrArg Prod.fst (dp.injective h))).symm
        have hstk_nxt : stk (dp (j.succ, mk)) = false := by
          rw [ih_m mk]; simp [mk]
        refine ⟨fun z hz => ?_, fun m => ?_⟩
        · simp only [updateWire, (hz mk).symm, ↓reduceIte]; exact ih_o z hz
        · by_cases hmk : m = mk
          · subst hmk
            have hlt : mk.val < k + 1 := Nat.lt_succ_self k
            simp only [updateWire, ↓reduceIte, hstk_ind, hstk_cur, hstk_nxt, Bool.xor_false, hlt]
          · have hne : dp (j.succ, m) ≠ dp (j.succ, mk) := fun h =>
              hmk (congrArg Prod.snd (dp.injective h))
            simp only [updateWire, hne, ↓reduceIte, ih_m m]
            have hiff : m.val < k ↔ m.val < k + 1 := by
              have hne_val : m.val ≠ k := fun h => hmk (Fin.ext h)
              omega
            by_cases hlt : m.val < k
            · simp [hlt, hiff.mp hlt]
            · have hlt' : ¬ (m.val < k + 1) := fun h => hlt (hiff.mpr h)
              simp [hlt, hlt']
  -- Outer induction across rows `0 .. R_idx ≤ C`.
  suffices houter : ∀ (R_idx : ℕ) (hR : R_idx ≤ C),
      let yR := runClassicalCircuit (((List.finRange C).take R_idx).flatMap rowCircuit) y₀
      (∀ z : Fin N, (∀ p, dp p ≠ z) → yR z = y z) ∧
      (∀ (j m : Fin (C + 1)),
        yR (dp (j, m)) =
          if j.val ≤ R_idx then
            decide (((Finset.univ.filter fun i : Fin C => i.val < j.val ∧ y (ind i) = true).card) = m.val)
          else false) by
    have hfull := houter C (le_refl C)
    have htake : (List.finRange C).take C = List.finRange C :=
      List.take_of_length_le (by simp)
    rw [htake] at hfull
    refine ⟨hfull.1, fun j m => ?_⟩
    rw [hfull.2 j m]
    have hj : j.val ≤ C := Nat.lt_succ_iff.mp j.isLt
    simp [hj]
  intro R_idx hR
  induction R_idx with
  | zero =>
      simp only [List.take_zero, List.flatMap_nil, runClassicalCircuit_nil]
      refine ⟨fun z hz => by simp [y₀, runClassicalCircuit, runClassicalStep, updateWire, (hz (0, 0)).symm],
        fun j m => ?_⟩
      by_cases hj0 : j.val ≤ 0
      · have hj_eq : j = 0 := Fin.ext (by simp only [Fin.val_zero]; omega)
        subst hj_eq
        have hcard0 : (Finset.univ.filter fun i : Fin C =>
            i.val < (0 : Fin (C + 1)).val ∧ y (ind i) = true).card = 0 := by
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro i _; simp
        rw [hcard0]
        simp only [Fin.val_zero, le_refl, ↓reduceIte]
        by_cases hm0 : m = 0
        · subst hm0
          simp [y₀, runClassicalCircuit, runClassicalStep, updateWire, hdp_zero (0, 0)]
        · have hne : dp (0, m) ≠ dp (0, 0) := fun h => hm0 (congrArg Prod.snd (dp.injective h))
          have hm_ne : 0 ≠ m.val := fun h => hm0 (Fin.ext (by simp only [Fin.val_zero]; exact h.symm))
          simp [y₀, runClassicalCircuit, runClassicalStep, updateWire, hne, hdp_zero (0, m), hm_ne]
      · have hne : dp (j, m) ≠ dp (0, 0) := fun h => hj0 (by
          have h1 := congrArg (fun p => p.1.val) (dp.injective h)
          simp only [Fin.val_zero] at h1; omega)
        simp [hj0, y₀, runClassicalCircuit, runClassicalStep, updateWire, hne, hdp_zero (j, m)]
  | succ k ih =>
      have hk_lt : k < C := Nat.lt_of_succ_le hR
      obtain ⟨ih_o, ih_dp⟩ := ih (Nat.le_of_lt hk_lt)
      have hlen : k < (List.finRange C).length := by simp [hk_lt]
      have hget : (List.finRange C)[k] = ⟨k, hk_lt⟩ := by simp
      have htake_succ : (List.finRange C).take (k + 1) =
          (List.finRange C).take k ++ [⟨k, hk_lt⟩] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hlen, hget]; rfl
      simp only [htake_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, runClassicalCircuit_append]
      set yk := runClassicalCircuit (((List.finRange C).take k).flatMap rowCircuit) y₀
      let jk : Fin C := ⟨k, hk_lt⟩
      have hrow_zero : ∀ m : Fin (C + 1), yk (dp (jk.succ, m)) = false := by
        intro m; rw [ih_dp jk.succ m]
        have hnot : ¬ (jk.succ.val ≤ k) := by
          have hv : jk.succ.val = k + 1 := rfl
          omega
        exact ite_eq_right_iff.mpr fun h => False.elim (hnot h)
      obtain ⟨hr_o, hr_m⟩ := hrow jk yk hrow_zero
      refine ⟨fun z hz => (hr_o z (fun m => hz (jk.succ, m))).trans (ih_o z hz), fun j m => ?_⟩
      by_cases hjk : j = jk.succ
      · subst hjk
        rw [hr_m m]
        have hle : jk.succ.val ≤ k + 1 := le_refl (k + 1)
        simp only [hle, ↓reduceIte]
        have hyk_ind : yk (ind jk) = y (ind jk) :=
          ih_o (ind jk) (fun p => (hdisj jk p).symm)
        have hyk_cur : ∀ m' : Fin (C + 1), yk (dp (jk.castSucc, m')) =
            decide (((Finset.univ.filter fun i : Fin C => i.val < k ∧ y (ind i) = true).card) = m'.val) := by
          intro m'; rw [ih_dp jk.castSucc m']
          have hv : jk.castSucc.val = k := rfl
          rw [ite_eq_left_iff.mpr fun h => False.elim (h (by omega)), hv]
        rw [hyk_ind, hyk_cur m]
        -- Relate cardinality over `i < k + 1` to `i < k` plus `{jk | y (ind jk) = true}`.
        let S_k := Finset.univ.filter fun i : Fin C => i.val < k ∧ y (ind i) = true
        let S_k1 := Finset.univ.filter fun i : Fin C => i.val < k + 1 ∧ y (ind i) = true
        have hjk_not_mem : jk ∉ S_k := by simp [S_k, jk]
        cases hind : y (ind jk)
        · have hS_eq : S_k1 = S_k := by
            ext i; simp only [S_k1, S_k, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hi⟩
              refine ⟨?_, hi⟩
              by_contra hge
              have hieq : i = jk := Fin.ext (by dsimp [jk]; omega)
              rw [hieq, hind] at hi; exact Bool.noConfusion hi
            · rintro ⟨hlt, hi⟩; exact ⟨Nat.lt_succ_of_lt hlt, hi⟩
          change xor ((!false) && decide (S_k.card = m.val))
              (if hm : 0 < m.val then false && yk (dp (jk.castSucc, ⟨m.val - 1, by omega⟩)) else false) =
            decide (S_k1.card = m.val)
          rw [hS_eq]
          by_cases hm0 : 0 < m.val <;> simp [hm0]
        · have hS_eq : S_k1 = insert jk S_k := by
            ext i; simp only [S_k1, S_k, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨hlt, hi⟩
              by_cases hik : i.val < k
              · exact Or.inr ⟨hik, hi⟩
              · exact Or.inl (Fin.ext (by dsimp [jk]; omega))
            · rintro (rfl | ⟨hlt, hi⟩)
              · exact ⟨Nat.lt_succ_self k, hind⟩
              · exact ⟨Nat.lt_succ_of_lt hlt, hi⟩
          have hcard_k1 : S_k1.card = S_k.card + 1 := by
            rw [hS_eq, Finset.card_insert_of_notMem hjk_not_mem]
          change xor ((!true) && decide (S_k.card = m.val))
              (if hm : 0 < m.val then true && yk (dp (jk.castSucc, ⟨m.val - 1, by omega⟩)) else false) =
            decide (S_k1.card = m.val)
          rw [hcard_k1]
          by_cases hm0 : 0 < m.val
          · simp only [hm0, ↓reduceDIte, hyk_cur ⟨m.val - 1, by omega⟩, Bool.not_true,
              Bool.false_and, Bool.true_and, Bool.false_xor]
            have hiff : (S_k.card = m.val - 1) ↔ (S_k.card + 1 = m.val) := by omega
            exact decide_eq_decide.mpr hiff
          · have hm_eq0 : m.val = 0 := by omega
            simp [hm_eq0]
      · have hne_row : ∀ m' : Fin (C + 1), dp (jk.succ, m') ≠ dp (j, m) := fun m' h =>
          hjk (congrArg Prod.fst (dp.injective h)).symm
        rw [hr_o (dp (j, m)) hne_row, ih_dp j m]
        have hiff : j.val ≤ k ↔ j.val ≤ k + 1 := by
          have hj_ne : j.val ≠ k + 1 := fun h => hjk (Fin.ext h)
          omega
        by_cases hle : j.val ≤ k
        · simp [hle, hiff.mp hle]
        · have hle' : ¬ (j.val ≤ k + 1) := fun h => hle (hiff.mpr h)
          simp [hle, hle']

/-- Controlled-SWAP (Fredkin) gate `[CNOT(a, b), Toffoli(ctrl, b, a), CNOT(a, b)]`. -/
def cswapCircuit {q L w N : ℕ} (ctrl a b : Fin N)
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b) :
    TemplateCircuit q L w N :=
  [.cnot a b hab, .toffoli ctrl b a hcb hca hab.symm, .cnot a b hab]

theorem isClassicalCircuit_cswapCircuit {q L w N : ℕ} (ctrl a b : Fin N)
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b) :
    IsClassicalCircuit (cswapCircuit ctrl a b hca hcb hab : TemplateCircuit q L w N) := by
  intro g hg; unfold cswapCircuit at hg
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> rfl

theorem runClassicalCircuit_cswapCircuit {q L w N : ℕ} (ctrl a b : Fin N)
    (hca : ctrl ≠ a) (hcb : ctrl ≠ b) (hab : a ≠ b) (y : QubitBasis N) :
    runClassicalCircuit (cswapCircuit ctrl a b hca hcb hab : TemplateCircuit q L w N) y =
      if y ctrl then updateWire (updateWire y a (y b)) b (y a) else y := by
  unfold cswapCircuit
  dsimp [runClassicalCircuit, runClassicalStep]
  funext z
  cases hyc : y ctrl
  · by_cases hza : z = a
    · subst hza
      simp only [updateWire, ↓reduceIte, hyc, hab, hcb, Bool.false_eq_true]
      cases y z <;> cases y b <;> rfl
    · by_cases hzb : z = b
      · subst hzb
        simp only [updateWire, ↓reduceIte, hyc, hab, hab.symm, hcb, Bool.false_eq_true]
        cases y a <;> cases y z <;> rfl
      · simp [updateWire, hza, hzb]
  · by_cases hza : z = a
    · subst hza
      simp only [updateWire, ↓reduceIte, hyc, hab, hcb]
      cases y z <;> cases y b <;> rfl
    · by_cases hzb : z = b
      · subst hzb
        simp only [updateWire, ↓reduceIte, hyc, hab, hab.symm, hcb]
        cases y a <;> cases y z <;> rfl
      · simp [updateWire, hza, hzb]

end TruthMines.Results.PerfectCompletenessQPCP
end
