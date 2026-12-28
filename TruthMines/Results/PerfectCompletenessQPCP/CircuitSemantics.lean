module

public import TruthMines.Results.PerfectCompletenessQPCP.ClassicalSubcircuits

/-!
# Subsystem Wire-Embedding Functor and Local Stinespring / Bell-Pair Dummy Trial Semantics

Establishes the local unitary building-block semantics underlying `selectTemplate` and
`verifyTemplate` for any adaptive quantum PCP verifier `V : AdaptiveQPCPVerifier M q w L`:

1. **Subsystem Wire-Embedding Functor (`mapTemplateCircuit` / `evalTemplateCircuit_mapTemplateCircuit`)**:
   Lifting a `K`-wire `TemplateCircuit` along `emb : Fin K ↪ Fin N` evaluates identically to the
   local `K`-wire unitary tensor the `(N - K)`-wire identity on `ComplWires emb`.
2. **Local Stinespring Path-History & Bell-Pair Dummy Trial Semantics
   (`evalTemplateCircuit_localCtrlPathSimCircuit_true`, `evalTemplateCircuit_localDummyTrialCircuit`)**:
   Both the controlled path-simulation block and the Bell-pair dummy trial block factor through
   the verifier's prefix Kraus operators, reproducing `dummyPathProb V S` on valid distinct paths
   `S : Fin q ↪ Fin M` (with zero amplitude on invalid raw paths under `ValidDistinctQueries V`)
   without touching the proof register.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TruthMines.Results.PerfectCompletenessQPCP

open scoped BigOperators Matrix Kronecker ComplexOrder

/-! ## 1. Subsystem Wire-Embedding Functor (`mapTemplateCircuit`) -/

/-- Lift a single `TemplateStep` from `K` local wires to `N` global wires along `emb : Fin K ↪ Fin N`. -/
def mapTemplateStep {q L w K N : ℕ} (emb : Fin K ↪ Fin N)
    (g : TemplateStep q L w K) : TemplateStep q L w N :=
  match g with
  | .hadamard a => .hadamard (emb a)
  | .pauliX a => .pauliX (emb a)
  | .pauliZ a => .pauliZ (emb a)
  | .cnot c t hne => .cnot (emb c) (emb t) (fun h => hne (emb.injective h))
  | .toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
      .toffoli (emb c₁) (emb c₂) (emb t)
        (fun h => h₁₂ (emb.injective h))
        (fun h => h₁t (emb.injective h))
        (fun h => h₂t (emb.injective h))
  | .ctrlStage t inv ctrl wires hdisj =>
      .ctrlStage t inv (emb ctrl) (wires.trans emb)
        (fun i h => hdisj i (emb.injective h))

/-- Lift a `TemplateCircuit` from `K` local wires to `N` global wires along `emb : Fin K ↪ Fin N`. -/
def mapTemplateCircuit {q L w K N : ℕ} (emb : Fin K ↪ Fin N)
    (C : TemplateCircuit q L w K) : TemplateCircuit q L w N :=
  C.map (mapTemplateStep emb)

lemma invertTemplateStep_mapTemplateStep {q L w K N : ℕ} (emb : Fin K ↪ Fin N)
    (g : TemplateStep q L w K) :
    invertTemplateStep (mapTemplateStep emb g) = mapTemplateStep emb (invertTemplateStep g) := by
  cases g <;> rfl

lemma invertTemplateCircuit_mapTemplateCircuit {q L w K N : ℕ} (emb : Fin K ↪ Fin N)
    (C : TemplateCircuit q L w K) :
    invertTemplateCircuit (mapTemplateCircuit emb C) =
      mapTemplateCircuit emb (invertTemplateCircuit C) := by
  induction C with
  | nil => rfl
  | cons g rest ih =>
      simp only [mapTemplateCircuit, List.map_cons, List.map_nil, invertTemplateCircuit,
        List.reverse_cons, List.map_append, invertTemplateStep_mapTemplateStep] at ih ⊢
      rw [ih]

lemma updateWire_mergeWires {K N : ℕ} (emb : Fin K ↪ Fin N)
    (u : QubitBasis K) (v : ComplWires emb → Bool) (a : Fin K) (val : Bool) :
    updateWire (mergeWires emb u v) (emb a) val = mergeWires emb (updateWire u a val) v := by
  obtain ⟨⟨u', v'⟩, hsplit⟩ := (splitWiresEquiv emb).surjective
    (updateWire (mergeWires emb u v) (emb a) val)
  change mergeWires emb u' v' = updateWire (mergeWires emb u v) (emb a) val at hsplit
  rw [← hsplit, mergeWires_inj]
  refine ⟨?_, ?_⟩
  · ext b
    have hb := congrFun hsplit (emb b)
    rw [mergeWires_wires] at hb
    rw [hb]
    unfold updateWire
    by_cases hba : b = a
    · subst hba; simp
    · have hne : emb b ≠ emb a := fun h => hba (emb.injective h)
      simp [hba, hne]
  · ext j
    have hj := congrFun hsplit j.1
    rw [mergeWires_compl] at hj
    rw [hj]
    have hne : j.1 ≠ emb a := fun h => j.2 a h.symm
    simp [updateWire, hne]

theorem evalTemplateStep_mapTemplateStep {M q w L K N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (emb : Fin K ↪ Fin N)
    (g : TemplateStep q L w K) (u₁ u₂ : QubitBasis K) (v₁ v₂ : ComplWires emb → Bool) :
    evalTemplateStep V (mapTemplateStep emb g)
        (mergeWires emb u₁ v₁) (mergeWires emb u₂ v₂) =
      if v₁ = v₂ then evalTemplateStep V g u₁ u₂ else 0 := by
  cases g with
  | hadamard a =>
      simp only [mapTemplateStep, evalTemplateStep, Matrix.of_apply, mergeWires_wires]
      have hcond :
          (∀ i : Fin N, i ≠ emb a → mergeWires emb u₁ v₁ i = mergeWires emb u₂ v₂ i) ↔
            (v₁ = v₂ ∧ ∀ b : Fin K, b ≠ a → u₁ b = u₂ b) := by
        constructor
        · intro h
          refine ⟨?_, ?_⟩
          · ext j
            have hne : j.1 ≠ emb a := fun heq => j.2 a heq.symm
            simpa only [mergeWires_compl] using h j.1 hne
          · intro b hba
            have hne : emb b ≠ emb a := fun heq => hba (emb.injective heq)
            simpa only [mergeWires_wires] using h (emb b) hne
        · rintro ⟨rfl, hu⟩ i hne
          by_cases hex : ∃ b : Fin K, emb b = i
          · rcases hex with ⟨b, rfl⟩
            simp only [mergeWires_wires]
            exact hu b fun hba => hne (congrArg emb hba)
          · let j : ComplWires emb := ⟨i, fun b hb => hex ⟨b, hb⟩⟩
            exact (mergeWires_compl emb u₁ v₁ j).trans (mergeWires_compl emb u₂ v₁ j).symm
      simp only [hcond]
      by_cases hv : v₁ = v₂ <;> simp [hv]
  | pauliX a =>
      simp only [mapTemplateStep, evalTemplateStep, Matrix.of_apply, mergeWires_wires,
        updateWire_mergeWires, mergeWires_inj]
      by_cases hv : v₁ = v₂ <;> simp [hv]
  | pauliZ a =>
      simp only [mapTemplateStep, evalTemplateStep, Matrix.of_apply, mergeWires_wires,
        mergeWires_inj]
      by_cases hv : v₁ = v₂ <;> simp [hv]
  | cnot c t hne =>
      simp only [mapTemplateStep, evalTemplateStep, Matrix.of_apply, mergeWires_wires,
        updateWire_mergeWires, mergeWires_inj]
      by_cases hv : v₁ = v₂ <;> simp [hv]
  | toffoli c₁ c₂ t h₁₂ h₁t h₂t =>
      simp only [mapTemplateStep, evalTemplateStep, Matrix.of_apply, mergeWires_wires,
        updateWire_mergeWires, mergeWires_inj]
      by_cases hv : v₁ = v₂ <;> simp [hv]
  | ctrlStage t inv ctrl wires hdisj =>
      simp only [mapTemplateStep, evalTemplateStep, Matrix.of_apply, mergeWires_wires,
        Function.Embedding.trans_apply]
      by_cases hc : u₁ ctrl = u₂ ctrl
      · simp only [hc, ↓reduceIte]
        by_cases hctrl : u₂ ctrl
        · simp only [hctrl, ↓reduceIte]
          have hcond :
              (∀ j : Fin N, (∀ i, emb (wires i) ≠ j) →
                mergeWires emb u₁ v₁ j = mergeWires emb u₂ v₂ j) ↔
              (v₁ = v₂ ∧ ∀ b : Fin K, (∀ i, wires i ≠ b) → u₁ b = u₂ b) := by
            constructor
            · intro h
              refine ⟨?_, ?_⟩
              · ext j
                simpa only [mergeWires_compl] using h j.1 (fun i => j.2 (wires i))
              · intro b hb
                simpa only [mergeWires_wires] using
                  h (emb b) (fun i hi => hb i (emb.injective hi))
            · rintro ⟨rfl, hu⟩ j hj
              by_cases hex : ∃ b : Fin K, emb b = j
              · rcases hex with ⟨b, rfl⟩
                simp only [mergeWires_wires]
                exact hu b fun i hi => hj i (congrArg emb hi)
              · let jc : ComplWires emb := ⟨j, fun b hb => hex ⟨b, hb⟩⟩
                exact (mergeWires_compl emb u₁ v₁ jc).trans (mergeWires_compl emb u₂ v₁ jc).symm
          simp only [hcond]
          by_cases hv : v₁ = v₂ <;> simp [hv]
        · simp only [hctrl, Bool.false_eq_true, ↓reduceIte, mergeWires_inj]
          by_cases hv : v₁ = v₂ <;> simp [hv]
      · simp only [hc, ↓reduceIte]
        by_cases hv : v₁ = v₂ <;> simp [hv]

theorem evalTemplateCircuit_mapTemplateCircuit {M q w L K N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (emb : Fin K ↪ Fin N)
    (C : TemplateCircuit q L w K) (u₁ u₂ : QubitBasis K) (v₁ v₂ : ComplWires emb → Bool) :
    evalTemplateCircuit V (mapTemplateCircuit emb C)
        (mergeWires emb u₁ v₁) (mergeWires emb u₂ v₂) =
      if v₁ = v₂ then evalTemplateCircuit V C u₁ u₂ else 0 := by
  induction C generalizing u₁ u₂ v₁ v₂ with
  | nil =>
      simp only [mapTemplateCircuit, List.map_nil, evalTemplateCircuit_nil, Matrix.one_apply,
        mergeWires_inj]
      by_cases hv : v₁ = v₂ <;> simp [hv]
  | cons g rest ih =>
      have hsplitN : mapTemplateCircuit emb (g :: rest) =
          [mapTemplateStep emb g] ++ mapTemplateCircuit emb rest := rfl
      have hsplitK : g :: rest = [g] ++ rest := rfl
      rw [hsplitN, hsplitK, evalTemplateCircuit_append, evalTemplateCircuit_append,
        evalTemplateCircuit_singleton, evalTemplateCircuit_singleton]
      rw [Matrix.mul_apply, ← Equiv.sum_comp (splitWiresEquiv emb)]
      have hpoint : ∀ uv : QubitBasis K × (ComplWires emb → Bool),
          evalTemplateCircuit V (mapTemplateCircuit emb rest)
              (mergeWires emb u₁ v₁) (splitWiresEquiv emb uv) *
            evalTemplateStep V (mapTemplateStep emb g)
              (splitWiresEquiv emb uv) (mergeWires emb u₂ v₂) =
          (if v₁ = uv.2 then evalTemplateCircuit V rest u₁ uv.1 else 0) *
            (if uv.2 = v₂ then evalTemplateStep V g uv.1 u₂ else 0) := by
        rintro ⟨u_mid, v_mid⟩
        exact congrArg₂ (· * ·) (ih u₁ u_mid v₁ v_mid)
          (evalTemplateStep_mapTemplateStep V emb g u_mid u₂ v_mid v₂)
      simp_rw [hpoint]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      by_cases hv : v₁ = v₂
      · subst hv
        simp only [↓reduceIte]
        have hterm : ∀ v : ComplWires emb → Bool,
            (∑ u : QubitBasis K,
              (if v₁ = v then evalTemplateCircuit V rest u₁ u else 0) *
                (if v = v₁ then evalTemplateStep V g u u₂ else 0)) =
            if v = v₁ then
              ∑ u : QubitBasis K, evalTemplateCircuit V rest u₁ u * evalTemplateStep V g u u₂
            else 0 := by
          intro v
          by_cases hvv : v = v₁
          · subst hvv; simp
          · have hvv' : v₁ ≠ v := Ne.symm hvv
            simp [hvv, hvv']
        simp_rw [hterm, Finset.sum_ite_eq' Finset.univ v₁]
        simp [Matrix.mul_apply]
      · simp only [hv, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun u _ => ?_
        by_cases hv1 : v₁ = v
        · subst hv1; simp [hv]
        · simp [hv1]

/-! ## 2. Raw Local Prefix Operator (`rawLocalPrefixOp`) and Path-Probability Identities -/

/-- Encode an injective `q`-tuple `S : Fin q ↪ Fin M` as `q` `L`-qubit strings. -/
def encodePathBits {M q : ℕ} (L : ℕ) (S : Fin q ↪ Fin M) : Fin q → QubitBasis L :=
  fun s => natToBitVec L (S s).val

/-- Extend any injective `t`-tuple `prev : Fin t ↪ Fin M` (`t ≤ q ≤ M`) to an injective `q`-tuple
`full : Fin q ↪ Fin M` whose first `t` entries coincide with `prev`. -/
lemma exists_extend_wires {t q M : ℕ} (htq : t ≤ q) (hqM : q ≤ M) (prev : Fin t ↪ Fin M) :
    ∃ full : Fin q ↪ Fin M, prefixWires htq full = prev := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htq
  induction d with
  | zero =>
      exact ⟨prev, by ext a; rfl⟩
  | succ k ih =>
      have htkM : t + k < M := by omega
      obtain ⟨mid, hmid⟩ := ih (Nat.le_add_right t k) (le_of_lt htkM)
      have hcard_lt : (Finset.univ.image mid).card < (Finset.univ : Finset (Fin M)).card := by
        rw [Finset.card_image_of_injective _ mid.injective, Finset.card_fin, Finset.card_fin]
        exact htkM
      obtain ⟨last, _, hnot_mem⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
      have hfresh : ∀ s : Fin (t + k), mid s ≠ last := by
        intro s hs
        exact hnot_mem (Finset.mem_image.mpr ⟨s, Finset.mem_univ s, hs⟩)
      let ext := snocWires mid last hfresh
      refine ⟨ext, ?_⟩
      have hcomp : prefixWires (Nat.le_add_right t (k + 1)) ext =
          prefixWires (Nat.le_add_right t k) (prefixWires (Nat.le_succ (t + k)) ext) := by
        ext a; rfl
      rw [hcomp, prefixWires_snocWires, hmid]

/-- Local `q`-qubit adaptive prefix operator indexed by an arbitrary raw `t`-step path
`P : Fin t → QubitBasis L` (without requiring `< M` or distinctness). -/
def rawLocalPrefixOp {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L) :
    ∀ (t : ℕ) (_ : t ≤ q) (_ : Fin t → QubitBasis L),
      Matrix (AdaptiveWorkspace L w × QubitBasis q) (QubitBasis q) ℂ
  | 0, _, _ => workspaceInitEmbed (initAdaptiveWorkspace L w) q
  | t + 1, ht, P =>
      let P_prev : Fin t → QubitBasis L := fun s => P s.castSucc
      let b : QubitBasis L := P (Fin.last t)
      ((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis q) (QubitBasis q) ℂ)) *
        embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht))
          (V.stage ⟨t, Nat.lt_succ_of_lt ht⟩) *
        rawLocalPrefixOp V t (Nat.le_of_lt ht) P_prev

private lemma idxProj_kron_mul_apply {L w K : ℕ} (b : QubitBasis L)
    (B : Matrix (AdaptiveWorkspace L w × QubitBasis K) (QubitBasis K) ℂ)
    (ws : AdaptiveWorkspace L w) (x y : QubitBasis K) :
    (((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis K) (QubitBasis K) ℂ)) * B)
        (ws, x) y =
      if ws.1 = b then B (ws, x) y else 0 := by
  rw [Matrix.mul_apply]
  have hterm : ∀ p : AdaptiveWorkspace L w × QubitBasis K,
      (((adaptiveIdxProj L w b) ⊗ₖ (1 : Matrix (QubitBasis K) (QubitBasis K) ℂ))
          (ws, x) p) * B p y =
        if p = (ws, x) then (if ws.1 = b then B (ws, x) y else 0) else 0 := by
    rintro ⟨ws', x'⟩
    simp only [Matrix.kroneckerMap_apply, adaptiveIdxProj, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hws : ws = ws' <;> by_cases hxx : x = x'
    · subst hws; subst hxx
      by_cases hb : ws.1 = b <;> simp [hb]
    · have hxx' : x' ≠ x := Ne.symm hxx; simp [hws, hxx, hxx']
    · have hws' : ws' ≠ ws := Ne.symm hws; simp [hws, hws', hxx]
    · have hws' : ws' ≠ ws := Ne.symm hws; have hxx' : x' ≠ x := Ne.symm hxx
      simp [hws, hws', hxx, hxx']
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (ws, x)]
  simp

private lemma sum_prod_swap_mid {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ]
    (f : α × (β × γ) → ℂ) :
    (∑ p : α × (β × γ), f p) = ∑ c : γ, ∑ p : α × β, f (p.1, (p.2, c)) := by
  let e : (α × (β × γ)) ≃ (γ × (α × β)) :=
    { toFun := fun p => (p.2.2, (p.1, p.2.1))
      invFun := fun q => (q.2.1, (q.2.2, q.1))
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [← Equiv.sum_comp e.symm]
  exact Fintype.sum_prod_type (fun q : γ × (α × β) => f (e.symm q))

private lemma embedLocalOp_stage_mul_merge {M q w L t : ℕ} (ht : t ≤ q)
    (fullWires : Fin q ↪ Fin M)
    (U_t : Matrix (AdaptiveWorkspace L w × QubitBasis t)
      (AdaptiveWorkspace L w × QubitBasis t) ℂ)
    (B_M : Matrix (AdaptiveWorkspace L w × QubitBasis M) (QubitBasis M) ℂ)
    (B_q : Matrix (AdaptiveWorkspace L w × QubitBasis q) (QubitBasis q) ℂ)
    (hB : ∀ (ws : AdaptiveWorkspace L w) (u₁ u₂ : QubitBasis q)
        (v₁ v₂ : ComplWires fullWires → Bool),
        B_M (ws, mergeWires fullWires u₁ v₁) (mergeWires fullWires u₂ v₂) =
          if v₁ = v₂ then B_q (ws, u₁) u₂ else 0)
    (w_out : AdaptiveWorkspace L w) (u₁ u₂ : QubitBasis q)
    (v₁ v₂ : ComplWires fullWires → Bool) :
    (embedLocalOp (prefixWires ht fullWires) U_t * B_M)
        (w_out, mergeWires fullWires u₁ v₁) (mergeWires fullWires u₂ v₂) =
      if v₁ = v₂ then
        (embedLocalOp (Fin.castLEEmb ht) U_t * B_q) (w_out, u₁) u₂
      else 0 := by
  let e := Equiv.prodCongr (Equiv.refl (AdaptiveWorkspace L w)) (splitWiresEquiv fullWires)
  rw [Matrix.mul_apply, ← Equiv.sum_comp e]
  have hU_entry : ∀ (ws_mid : AdaptiveWorkspace L w) (u_mid : QubitBasis q)
      (v_mid : ComplWires fullWires → Bool),
      embedLocalOp (prefixWires ht fullWires) U_t
          (w_out, mergeWires fullWires u₁ v₁) (ws_mid, mergeWires fullWires u_mid v_mid) =
        if v₁ = v_mid then
          embedLocalOp (Fin.castLEEmb ht) U_t (w_out, u₁) (ws_mid, u_mid)
        else 0 := by
    intro ws_mid u_mid v_mid
    simp only [embedLocalOp, Matrix.of_apply]
    have hpull₁ : (fun a : Fin t =>
        mergeWires fullWires u₁ v₁ (prefixWires ht fullWires a)) =
        (fun a : Fin t => u₁ (Fin.castLEEmb ht a)) := by
      ext a
      exact mergeWires_wires fullWires u₁ v₁ (Fin.castLEEmb ht a)
    have hpull₂ : (fun a : Fin t =>
        mergeWires fullWires u_mid v_mid (prefixWires ht fullWires a)) =
        (fun a : Fin t => u_mid (Fin.castLEEmb ht a)) := by
      ext a
      exact mergeWires_wires fullWires u_mid v_mid (Fin.castLEEmb ht a)
    rw [hpull₁, hpull₂]
    have hcond :
        (∀ j : Fin M, (∀ a : Fin t, prefixWires ht fullWires a ≠ j) →
          mergeWires fullWires u₁ v₁ j = mergeWires fullWires u_mid v_mid j) ↔
        (v₁ = v_mid ∧ ∀ k : Fin q, (∀ a : Fin t, Fin.castLEEmb ht a ≠ k) → u₁ k = u_mid k) := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · ext jc
          simpa only [mergeWires_compl] using
            h jc.1 (fun a => jc.2 (Fin.castLEEmb ht a))
        · intro k hk
          simpa only [mergeWires_wires] using
            h (fullWires k) (fun a ha => hk a (fullWires.injective ha))
      · rintro ⟨rfl, hu⟩ j hj
        by_cases hex : ∃ k : Fin q, fullWires k = j
        · rcases hex with ⟨k, rfl⟩
          simp only [mergeWires_wires]
          exact hu k (fun a ha => hj a (congrArg fullWires ha))
        · let jc : ComplWires fullWires := ⟨j, fun k hk => hex ⟨k, hk⟩⟩
          exact (mergeWires_compl fullWires u₁ v₁ jc).trans
            (mergeWires_compl fullWires u_mid v₁ jc).symm
    simp only [hcond]
    by_cases hv : v₁ = v_mid <;> simp [hv]
  have hpoint : ∀ p : AdaptiveWorkspace L w × (QubitBasis q × (ComplWires fullWires → Bool)),
      embedLocalOp (prefixWires ht fullWires) U_t
          (w_out, mergeWires fullWires u₁ v₁) (e p) *
        B_M (e p) (mergeWires fullWires u₂ v₂) =
      (if v₁ = p.2.2 then embedLocalOp (Fin.castLEEmb ht) U_t (w_out, u₁) (p.1, p.2.1) else 0) *
        (if p.2.2 = v₂ then B_q (p.1, p.2.1) u₂ else 0) := by
    rintro ⟨ws_mid, ⟨u_mid, v_mid⟩⟩
    change embedLocalOp (prefixWires ht fullWires) U_t
          (w_out, mergeWires fullWires u₁ v₁) (ws_mid, mergeWires fullWires u_mid v_mid) *
        B_M (ws_mid, mergeWires fullWires u_mid v_mid) (mergeWires fullWires u₂ v₂) = _
    rw [hU_entry, hB]
  simp_rw [hpoint]
  rw [sum_prod_swap_mid]
  by_cases hv : v₁ = v₂
  · subst hv
    simp only [↓reduceIte]
    have hterm : ∀ v : ComplWires fullWires → Bool,
        (∑ p : AdaptiveWorkspace L w × QubitBasis q,
          (if v₁ = v then embedLocalOp (Fin.castLEEmb ht) U_t (w_out, u₁) p else 0) *
            (if v = v₁ then B_q p u₂ else 0)) =
        if v = v₁ then
          ∑ p : AdaptiveWorkspace L w × QubitBasis q,
            embedLocalOp (Fin.castLEEmb ht) U_t (w_out, u₁) p * B_q p u₂
        else 0 := by
      intro v
      by_cases hvv : v = v₁
      · subst hvv; simp
      · have hvv' : v₁ ≠ v := Ne.symm hvv
        simp [hvv, hvv']
    simp_rw [hterm, Finset.sum_ite_eq' Finset.univ v₁]
    simp [Matrix.mul_apply]
  · simp only [hv, ↓reduceIte]
    refine Finset.sum_eq_zero fun v _ => Finset.sum_eq_zero fun p _ => ?_
    by_cases hv1 : v₁ = v
    · subst hv1; simp [hv]
    · simp [hv1]

theorem adaptivePrefixOp_eq_rawLocalPrefixOp_merge {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (fullWires : Fin q ↪ Fin M) :
    ∀ (t : ℕ) (ht : t ≤ q) (ws : AdaptiveWorkspace L w)
      (u₁ u₂ : QubitBasis q) (v₁ v₂ : ComplWires fullWires → Bool),
      adaptivePrefixOp V t ht (prefixWires ht fullWires)
          (ws, mergeWires fullWires u₁ v₁) (mergeWires fullWires u₂ v₂) =
        if v₁ = v₂ then
          rawLocalPrefixOp V t ht
            (fun s : Fin t => natToBitVec L (fullWires (Fin.castLEEmb ht s)).val) (ws, u₁) u₂
        else 0
  | 0, _, ws, u₁, u₂, v₁, v₂ => by
      simp only [adaptivePrefixOp, rawLocalPrefixOp, workspaceInitEmbed, Matrix.of_apply,
        mergeWires_inj]
      by_cases hv : v₁ = v₂ <;> by_cases hu : u₁ = u₂ <;> simp [hv, hu]
  | t + 1, ht, ws, u₁, u₂, v₁, v₂ => by
      have hprev :
          prefixWires (Nat.le_succ t) (prefixWires ht fullWires) =
            prefixWires (Nat.le_of_lt ht) fullWires := by
        ext a; rfl
      dsimp only [adaptivePrefixOp, rawLocalPrefixOp]
      rw [hprev]
      simp only [Matrix.mul_assoc]
      rw [idxProj_kron_mul_apply, idxProj_kron_mul_apply]
      have hb_eq :
          natToBitVec L (prefixWires ht fullWires ⟨t, Nat.lt_succ_self t⟩).val =
            natToBitVec L (fullWires (Fin.castLEEmb ht (Fin.last t))).val := rfl
      rw [hb_eq]
      have hP_prev :
          (fun s : Fin t => natToBitVec L (fullWires (Fin.castLEEmb ht s.castSucc)).val) =
            (fun s : Fin t =>
              natToBitVec L (fullWires (Fin.castLEEmb (Nat.le_of_lt ht) s)).val) := rfl
      rw [hP_prev]
      rw [embedLocalOp_stage_mul_merge (Nat.le_of_lt ht) fullWires
        (V.stage ⟨t, Nat.lt_succ_of_lt ht⟩) _ _
        (adaptivePrefixOp_eq_rawLocalPrefixOp_merge V fullWires t (Nat.le_of_lt ht))]
      by_cases hws : ws.1 = natToBitVec L (fullWires (Fin.castLEEmb ht (Fin.last t))).val <;>
        by_cases hv : v₁ = v₂ <;> simp [hws, hv]

/-- Relates `adaptiveOutcomeOp V S accept` on `QubitBasis M` directly to
`V.stage q * rawLocalPrefixOp V q _ (encodePathBits L S)` on `QubitBasis q`. -/
theorem adaptiveOutcomeOp_eq_rawLocalPrefixOp_merge {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) (accept : Bool)
    (ws : AdaptiveWorkspace L w) (u₁ u₂ : QubitBasis q) (v₁ v₂ : ComplWires S → Bool) :
    adaptiveOutcomeOp V S accept (ws, mergeWires S u₁ v₁) (mergeWires S u₂ v₂) =
      if v₁ = v₂ then
        if ws.2.1 = accept then
          (V.stage ⟨q, Nat.lt_succ_self q⟩ *
            rawLocalPrefixOp V q (le_refl q) (encodePathBits L S)) (ws, u₁) u₂
        else 0
      else 0 := by
  have hpw : prefixWires (le_refl q) S = S := by ext a; rfl
  have hcast_id : embedLocalOp (Fin.castLEEmb (le_refl q)) (V.stage ⟨q, Nat.lt_succ_self q⟩) =
      V.stage ⟨q, Nat.lt_succ_self q⟩ := by
    ext ⟨w₁, x₁⟩ ⟨w₂, x₂⟩
    unfold embedLocalOp
    rw [Matrix.of_apply]
    have hvac : ∀ k : Fin q, (∀ a : Fin q, Fin.castLEEmb (le_refl q) a ≠ k) → x₁ k = x₂ k :=
      fun k hk => False.elim (hk k rfl)
    rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hvac)]
    rfl
  unfold adaptiveOutcomeOp
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  have hout : ∀ p : AdaptiveWorkspace L w × QubitBasis M,
      (((adaptiveOutProj L w accept) ⊗ₖ (1 : Matrix (QubitBasis M) (QubitBasis M) ℂ))
          (ws, mergeWires S u₁ v₁) p) *
        (embedLocalOp S (V.stage ⟨q, Nat.lt_succ_self q⟩) *
          adaptivePrefixOp V q (le_refl q) S) p (mergeWires S u₂ v₂) =
      if p = (ws, mergeWires S u₁ v₁) then
        (if ws.2.1 = accept then
          (embedLocalOp S (V.stage ⟨q, Nat.lt_succ_self q⟩) *
            adaptivePrefixOp V q (le_refl q) S)
            (ws, mergeWires S u₁ v₁) (mergeWires S u₂ v₂)
        else 0)
      else 0 := by
    rintro ⟨ws', x'⟩
    simp only [Matrix.kroneckerMap_apply, adaptiveOutProj, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hws : ws = ws' <;> by_cases hxx : mergeWires S u₁ v₁ = x'
    · subst hws; subst hxx
      by_cases ha : ws.2.1 = accept <;> simp [ha]
    · have hxx' : x' ≠ mergeWires S u₁ v₁ := Ne.symm hxx; simp [hws, hxx, hxx']
    · have hws' : ws' ≠ ws := Ne.symm hws; simp [hws, hws', hxx]
    · have hws' : ws' ≠ ws := Ne.symm hws; have hxx' : x' ≠ mergeWires S u₁ v₁ := Ne.symm hxx
      simp [hws, hws', hxx, hxx']
  simp_rw [hout, Finset.sum_ite_eq' Finset.univ (ws, mergeWires S u₁ v₁)]
  simp only [Finset.mem_univ, ↓reduceIte]
  have hstep := embedLocalOp_stage_mul_merge (le_refl q) S (V.stage ⟨q, Nat.lt_succ_self q⟩)
    (adaptivePrefixOp V q (le_refl q) (prefixWires (le_refl q) S))
    (rawLocalPrefixOp V q (le_refl q)
      (fun s : Fin q => natToBitVec L (S (Fin.castLEEmb (le_refl q) s)).val))
    (adaptivePrefixOp_eq_rawLocalPrefixOp_merge V S q (le_refl q))
    ws u₁ u₂ v₁ v₂
  rw [hpw] at hstep
  rw [hstep, hcast_id]
  have henc : (fun s : Fin q => natToBitVec L (S (Fin.castLEEmb (le_refl q) s)).val) =
      encodePathBits L S := rfl
  rw [henc]
  by_cases ha : ws.2.1 = accept <;> by_cases hv : v₁ = v₂ <;> simp [ha, hv]

/-- Under `ValidDistinctQueries V`, any raw `t`-step path `P : Fin t → QubitBasis L` with an
out-of-range (`≥ M`) or duplicate entry produces `rawLocalPrefixOp V t ht P = 0`. -/
theorem rawLocalPrefixOp_eq_zero_of_invalid {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (hvalid : ValidDistinctQueries V) :
    ∀ (t : ℕ) (ht : t ≤ q) (P : Fin t → QubitBasis L),
      ((∃ s : Fin t, M ≤ bitVecToNat (P s)) ∨
        ¬ Function.Injective (fun s : Fin t => bitVecToNat (P s))) →
        rawLocalPrefixOp V t ht P = 0
  | 0, _, P, hbad => by
      rcases hbad with ⟨s, _⟩ | hninj
      · exact Fin.elim0 s
      · exact False.elim (hninj fun a => Fin.elim0 a)
  | t + 1, ht, P, hbad => by
      let P_prev : Fin t → QubitBasis L := fun s => P s.castSucc
      let b : QubitBasis L := P (Fin.last t)
      by_cases hprev_bad :
          (∃ s : Fin t, M ≤ bitVecToNat (P_prev s)) ∨
            ¬ Function.Injective (fun s : Fin t => bitVecToNat (P_prev s))
      · have ih := rawLocalPrefixOp_eq_zero_of_invalid V hvalid t (Nat.le_of_lt ht) P_prev hprev_bad
        dsimp only [rawLocalPrefixOp]
        change _ * rawLocalPrefixOp V t (Nat.le_of_lt ht) P_prev = 0
        rw [ih, Matrix.mul_zero]
      · have hprev_lt : ∀ s : Fin t, bitVecToNat (P_prev s) < M := by
          intro s
          by_contra hge
          exact hprev_bad (Or.inl ⟨s, Nat.le_of_not_lt hge⟩)
        have hprev_inj : Function.Injective (fun s : Fin t => bitVecToNat (P_prev s)) := by
          by_contra hninj
          exact hprev_bad (Or.inr hninj)
        let prev : Fin t ↪ Fin M :=
          ⟨fun s => ⟨bitVecToNat (P_prev s), hprev_lt s⟩,
           fun s₁ s₂ h => hprev_inj (congrArg Fin.val h)⟩
        have hstep_bad : M ≤ bitVecToNat b ∨ ∃ s : Fin t, (prev s).val = bitVecToNat b := by
          by_cases hbM : M ≤ bitVecToNat b
          · exact Or.inl hbM
          · right
            rcases hbad with ⟨idx, hge⟩ | hninj
            · refine Fin.lastCases (fun h => False.elim (hbM h)) (fun s hs => ?_) idx hge
              exact False.elim (Nat.not_le_of_gt (hprev_lt s) hs)
            · by_contra hno
              apply hninj
              intro i₁ i₂ heq
              refine Fin.lastCases ?_ ?_ i₁ heq
              · refine Fin.lastCases (fun _ => rfl) (fun s₂ hs₂ => ?_) i₂
                exact False.elim (hno ⟨s₂, hs₂.symm⟩)
              · intro s₁
                refine Fin.lastCases (fun hs₁ => False.elim (hno ⟨s₁, hs₁⟩)) (fun s₂ hs => ?_) i₂
                exact congrArg Fin.castSucc (hprev_inj hs)
        obtain ⟨fullWires, hfull⟩ := exists_extend_wires (Nat.le_of_lt ht) hvalid.1 prev
        have hP_prev_eq : P_prev =
            (fun s : Fin t =>
              natToBitVec L (fullWires (Fin.castLEEmb (Nat.le_of_lt ht) s)).val) := by
          funext s
          have hfw : (fullWires (Fin.castLEEmb (Nat.le_of_lt ht) s)).val = (prev s).val := by
            rw [← hfull]; rfl
          rw [hfw]
          exact (natToBitVec_bitVecToNat (P_prev s)).symm
        have hzero_M := hvalid.2 t ht prev b hstep_bad
        rw [← hfull] at hzero_M
        ext ⟨ws, u₁⟩ u₂
        dsimp only [rawLocalPrefixOp]
        rw [Matrix.mul_assoc, idxProj_kron_mul_apply]
        change (if ws.1 = b then
          (embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) (V.stage ⟨t, Nat.lt_succ_of_lt ht⟩) *
            rawLocalPrefixOp V t (Nat.le_of_lt ht) P_prev) (ws, u₁) u₂
          else 0) = 0
        rw [hP_prev_eq]
        let v₀ : ComplWires fullWires → Bool := fun _ => false
        have hentry := congr_fun (congr_fun hzero_M (ws, mergeWires fullWires u₁ v₀))
          (mergeWires fullWires u₂ v₀)
        rw [Matrix.mul_assoc, idxProj_kron_mul_apply] at hentry
        rw [embedLocalOp_stage_mul_merge (Nat.le_of_lt ht) fullWires
          (V.stage ⟨t, Nat.lt_succ_of_lt ht⟩) _ _
          (adaptivePrefixOp_eq_rawLocalPrefixOp_merge V fullWires t (Nat.le_of_lt ht))] at hentry
        simpa using hentry

/-- Exact squared-Frobenius norm identity connecting `rawLocalPrefixOp V q _ (encodePathBits L S)`
to `dummyPathProb V S`. -/
theorem rawLocalPrefixOp_dummyPathProb {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (S : Fin q ↪ Fin M) :
    ((1 : ℝ) / (2 : ℝ) ^ q) *
      (∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q,
        ‖rawLocalPrefixOp V q (le_refl q) (encodePathBits L S) p u₂‖ ^ 2) =
      dummyPathProb V S := by
  have hpw : prefixWires (le_refl q) S = S := by ext a; rfl
  let P_M : Matrix (AdaptiveWorkspace L w × QubitBasis M) (QubitBasis M) ℂ :=
    adaptivePrefixOp V q (le_refl q) S
  let P_q : Matrix (AdaptiveWorkspace L w × QubitBasis q) (QubitBasis q) ℂ :=
    rawLocalPrefixOp V q (le_refl q) (encodePathBits L S)
  have hcard_prod : (2 ^ q : ℕ) * Fintype.card (ComplWires S → Bool) = 2 ^ M := by
    have hc := Fintype.card_congr (splitWiresEquiv S)
    simpa [Fintype.card_prod, QubitBasis] using hc
  have hPM_merge : ∀ (ws : AdaptiveWorkspace L w) (u₁ u₂ : QubitBasis q)
      (v₁ v₂ : ComplWires S → Bool),
      P_M (ws, mergeWires S u₁ v₁) (mergeWires S u₂ v₂) =
        if v₁ = v₂ then P_q (ws, u₁) u₂ else 0 := by
    intro ws u₁ u₂ v₁ v₂
    have h := adaptivePrefixOp_eq_rawLocalPrefixOp_merge V S q (le_refl q) ws u₁ u₂ v₁ v₂
    rwa [hpw] at h
  have hd_eq : dummyPathProb V S =
      (P_Mᴴ * P_M * ((((1 : ℝ) / (2 ^ M : ℝ) : ℝ) : ℂ) • 1)).trace.re := rfl
  rw [hd_eq, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have htr : (P_Mᴴ * P_M).trace.re =
      (Fintype.card (ComplWires S → Bool) : ℝ) *
        (∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q,
          ‖P_q p u₂‖ ^ 2) := by
    rw [Matrix.trace, ← Equiv.sum_comp (splitWiresEquiv S), Fintype.sum_prod_type]
    let e := Equiv.prodCongr (Equiv.refl (AdaptiveWorkspace L w)) (splitWiresEquiv S)
    have hdiag : ∀ (u₂ : QubitBasis q) (v₂ : ComplWires S → Bool),
        ((P_Mᴴ * P_M).diag (splitWiresEquiv S (u₂, v₂))).re =
          ∑ p : AdaptiveWorkspace L w × QubitBasis q, ‖P_q p u₂‖ ^ 2 := by
      intro u₂ v₂
      rw [Matrix.diag_apply, Matrix.mul_apply, ← Equiv.sum_comp e]
      have hpt : ∀ p : AdaptiveWorkspace L w × (QubitBasis q × (ComplWires S → Bool)),
          (P_Mᴴ (splitWiresEquiv S (u₂, v₂)) (e p)) *
            (P_M (e p) (splitWiresEquiv S (u₂, v₂))) =
          star (if p.2.2 = v₂ then P_q (p.1, p.2.1) u₂ else 0) *
            (if p.2.2 = v₂ then P_q (p.1, p.2.1) u₂ else 0) := by
        rintro ⟨ws, ⟨u₁, v₁⟩⟩
        rw [Matrix.conjTranspose_apply]
        change star (P_M (ws, mergeWires S u₁ v₁) (mergeWires S u₂ v₂)) *
            P_M (ws, mergeWires S u₁ v₁) (mergeWires S u₂ v₂) = _
        rw [hPM_merge]
      simp_rw [hpt]
      rw [sum_prod_swap_mid, Complex.re_sum]
      have hterm : ∀ v₁ : ComplWires S → Bool,
          (∑ p : AdaptiveWorkspace L w × QubitBasis q,
            star (if v₁ = v₂ then P_q p u₂ else 0) *
              (if v₁ = v₂ then P_q p u₂ else 0)).re =
          if v₁ = v₂ then
            ∑ p : AdaptiveWorkspace L w × QubitBasis q, ‖P_q p u₂‖ ^ 2
          else 0 := by
        intro v₁
        by_cases hv : v₁ = v₂
        · subst hv
          simp only [↓reduceIte, Complex.re_sum]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        · simp [hv]
      simp_rw [hterm, Finset.sum_ite_eq' Finset.univ v₂]
      simp
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum, hdiag]
    rw [Finset.sum_comm]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 1
    exact Finset.sum_comm
  rw [htr]
  have hcr : ((2 : ℝ) ^ q) * (Fintype.card (ComplWires S → Bool) : ℝ) = (2 : ℝ) ^ M := by
    exact_mod_cast hcard_prod
  have h2M_ne : ((2 : ℝ) ^ M) ≠ 0 := by positivity
  have h2q_ne : ((2 : ℝ) ^ q) ≠ 0 := by positivity
  have hratio : ((1 : ℝ) / (2 ^ M : ℝ)) * (Fintype.card (ComplWires S → Bool) : ℝ) =
      (1 : ℝ) / (2 : ℝ) ^ q := by
    field_simp [h2M_ne, h2q_ne]
    linarith
  linarith [show ((1 : ℝ) / (2 ^ M : ℝ)) *
      ((Fintype.card (ComplWires S → Bool) : ℝ) *
        ∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q, ‖P_q p u₂‖ ^ 2) =
    (((1 : ℝ) / (2 ^ M : ℝ)) * (Fintype.card (ComplWires S → Bool) : ℝ)) *
      ∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q, ‖P_q p u₂‖ ^ 2 by ring,
    congrArg (fun c : ℝ => c *
      ∑ p : AdaptiveWorkspace L w × QubitBasis q, ∑ u₂ : QubitBasis q, ‖P_q p u₂‖ ^ 2) hratio]

/-! ## 3. Prefix `flatMap` Recursion and Local Dummy-Trial / Path-Simulation Circuits -/

/-- Recursive prefix decomposition of `(List.finRange K).flatMap f` for clean `t`-step inductions. -/
def finPrefixFlatMap {K : ℕ} {β : Type*} (f : Fin K → List β) : ∀ (t : ℕ), t ≤ K → List β
  | 0, _ => []
  | t + 1, ht => finPrefixFlatMap f t (Nat.le_of_lt ht) ++ f ⟨t, ht⟩

lemma finRange_flatMap_eq_finPrefixFlatMap {K : ℕ} {β : Type*} (f : Fin K → List β) :
    (List.finRange K).flatMap f = finPrefixFlatMap f K (le_refl K) := by
  suffices h : ∀ (t : ℕ) (ht : t ≤ K),
      ((List.finRange K).take t).flatMap f = finPrefixFlatMap f t ht by
    have hK := h K (le_refl K)
    rwa [List.take_of_length_le (by simp)] at hK
  intro t ht
  induction t with
  | zero => simp [finPrefixFlatMap]
  | succ m ih =>
      have hlen : m < (List.finRange K).length := by simp; omega
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, Option.toList_some,
        List.flatMap_append, ih (Nat.le_of_lt ht), List.flatMap_singleton,
        List.getElem_finRange]
      rfl

private lemma templateStep_ctrlStage_eq {q L w N : ℕ} (t : Fin (q + 1)) (inv : Bool)
    {c₁ c₂ : Fin N} {w₁ w₂ : Fin (L + 1 + w + t.val) ↪ Fin N}
    {h₁ : ∀ i, w₁ i ≠ c₁} {h₂ : ∀ i, w₂ i ≠ c₂}
    (hc : c₁ = c₂) (hw : ∀ i, w₁ i = w₂ i) :
    (TemplateStep.ctrlStage t inv c₁ w₁ h₁ : TemplateStep q L w N) =
      .ctrlStage t inv c₂ w₂ h₂ := by
  have hw' : w₁ = w₂ := Function.Embedding.ext hw
  subst hc; subst hw'; rfl

/-- Local wire width `(L + 1 + w) + q * L + q` of the quantum registers modified by
`ctrlPathSimCircuit` (`simWS`, `simHist`, `activePf`). -/
abbrev simActiveWidth (q w L : ℕ) : ℕ := (L + 1 + w) + q * L + q

/-- Local `(dummyTrialWidth q w L + 1)`-wire Bell-pair dummy adaptive trial circuit (wire `0` is
`oneW`, wires `u + 1` are `blk u`). -/
def localDummyTrialCircuit (q w L : ℕ) :
    TemplateCircuit q L w (dummyTrialWidth q w L + 1) :=
  let oneLoc : Fin (dummyTrialWidth q w L + 1) := ⟨0, by omega⟩
  let blkLoc : Fin (dummyTrialWidth q w L) ↪ Fin (dummyTrialWidth q w L + 1) :=
    ⟨fun u => ⟨u.val + 1, by omega⟩, fun u₁ u₂ h => Fin.ext (by
      have hv := congrArg Fin.val h
      change u₁.val + 1 = u₂.val + 1 at hv
      omega)⟩
  dummyTrialCircuit oneLoc blkLoc (fun u h => by
    have hv := congrArg Fin.val h
    change u.val + 1 = 0 at hv
    omega)

/-- Embedding `Fin (dummyTrialWidth q w L + 1) ↪ Fin N` mapping `0 ↦ oneW` and `u + 1 ↦ blk u`. -/
def embDummyBlock {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (dummyTrialWidth q w L) ↪ Fin N) (hone : ∀ u, blk u ≠ oneW) :
    Fin (dummyTrialWidth q w L + 1) ↪ Fin N where
  toFun idx :=
    if h0 : idx.val = 0 then oneW
    else blk ⟨idx.val - 1, by omega⟩
  inj' a b hab := by
    dsimp at hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact False.elim (hone _ hab.symm)
    · simp only [ha, hb, ↓reduceDIte] at hab
      exact False.elim (hone _ hab)
    · simp only [ha, hb, ↓reduceDIte] at hab
      have h' := congrArg Fin.val (blk.injective hab)
      change a.val - 1 = b.val - 1 at h'
      exact Fin.ext (by omega)

@[simp]
lemma embDummyBlock_zero {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (dummyTrialWidth q w L) ↪ Fin N) (hone : ∀ u, blk u ≠ oneW) :
    embDummyBlock oneW blk hone ⟨0, by omega⟩ = oneW := rfl

@[simp]
lemma embDummyBlock_succ {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (dummyTrialWidth q w L) ↪ Fin N) (hone : ∀ u, blk u ≠ oneW)
    (u : Fin (dummyTrialWidth q w L)) :
    embDummyBlock oneW blk hone ⟨u.val + 1, by omega⟩ = blk u := rfl

lemma dummyTrialCircuit_eq_mapTemplateCircuit {q L w N : ℕ} (oneW : Fin N)
    (blk : Fin (dummyTrialWidth q w L) ↪ Fin N) (hone : ∀ u, blk u ≠ oneW) :
    dummyTrialCircuit oneW blk hone =
      mapTemplateCircuit (embDummyBlock oneW blk hone) (localDummyTrialCircuit q w L) := by
  unfold localDummyTrialCircuit dummyTrialCircuit mapTemplateCircuit
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil, List.map_map,
    List.singleton_append]
  rfl

/-- Local `(simActiveWidth q w L + 1)`-wire `1`-controlled Stinespring path-simulation circuit
(wire `0` is `ctrl`, wires `u + 1` are `(simWS, simHist, activePf)`). -/
def localCtrlPathSimCircuit (q w L : ℕ) :
    TemplateCircuit q L w (simActiveWidth q w L + 1) :=
  let ctrlLoc : Fin (simActiveWidth q w L + 1) := ⟨0, by omega⟩
  let subIdx (tStage : Fin (q + 1)) (idx : Fin (L + 1 + w + tStage.val)) :
      Fin (simActiveWidth q w L + 1) :=
    if hk : idx.val < L + 1 + w then
      ⟨idx.val + 1, by unfold simActiveWidth; omega⟩
    else
      ⟨((L + 1 + w) + q * L + (idx.val - (L + 1 + w))) + 1, by
        have ht : tStage.val ≤ q := Nat.lt_succ_iff.mp tStage.isLt
        unfold simActiveWidth; omega⟩
  let mkStageWires (tStage : Fin (q + 1)) :
      Fin (L + 1 + w + tStage.val) ↪ Fin (simActiveWidth q w L + 1) :=
    ⟨subIdx tStage, fun i₁ i₂ h => by
      have hv := congrArg Fin.val h
      dsimp only [subIdx] at hv
      by_cases h1 : i₁.val < L + 1 + w <;> by_cases h2 : i₂.val < L + 1 + w <;>
        simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩
  have hStageDisj : ∀ (tStage : Fin (q + 1)) idx, mkStageWires tStage idx ≠ ctrlLoc := by
    intro tStage idx heq
    have hv := congrArg Fin.val heq
    change (subIdx tStage idx).val = 0 at hv
    dsimp only [subIdx] at hv
    by_cases h1 : idx.val < L + 1 + w <;> simp only [h1, ↓reduceDIte] at hv <;> omega
  let preStages : TemplateCircuit q L w (simActiveWidth q w L + 1) :=
    (List.finRange q).flatMap fun s =>
      let tStage : Fin (q + 1) := ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
      [.ctrlStage tStage false ctrlLoc (mkStageWires tStage) (hStageDisj tStage)] ++
        ((List.finRange L).map fun bit =>
          let wsBit : Fin (simActiveWidth q w L + 1) :=
            ⟨bit.val + 1, by unfold simActiveWidth; omega⟩
          let histBit : Fin (simActiveWidth q w L + 1) :=
            ⟨((L + 1 + w) + (s.val * L + bit.val)) + 1, by
              have := pairIdx_lt s.isLt bit.isLt; unfold simActiveWidth; omega⟩
          .toffoli ctrlLoc wsBit histBit
            (fun h => by have hv := congrArg Fin.val h; change 0 = bit.val + 1 at hv; omega)
            (fun h => by
              have hv := congrArg Fin.val h
              change 0 = ((L + 1 + w) + (s.val * L + bit.val)) + 1 at hv; omega)
            (fun h => by
              have hv := congrArg Fin.val h
              change bit.val + 1 = ((L + 1 + w) + (s.val * L + bit.val)) + 1 at hv; omega))
  let finalStage : TemplateCircuit q L w (simActiveWidth q w L + 1) :=
    let tLast : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
    [.ctrlStage tLast false ctrlLoc (mkStageWires tLast) (hStageDisj tLast)]
  preStages ++ finalStage

/-- Embedding `Fin (simActiveWidth q w L + 1) ↪ Fin (verTotalWires M q w L R T)` for round `r`
controlled on `ctrl`. -/
def embPathSim (M q w L R T : ℕ) (r : Fin R) (ctrl : Fin (verTotalWires M q w L R T))
    (hctrl : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ ctrl) :
    Fin (simActiveWidth q w L + 1) ↪ Fin (verTotalWires M q w L R T) where
  toFun idx :=
    if h0 : idx.val = 0 then ctrl
    else
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r
        ⟨idx.val - 1, by
          have := idx.isLt
          unfold roundSimWidth; unfold simActiveWidth at this; omega⟩)
  inj' a b hab := by
    dsimp at hab
    by_cases ha : a.val = 0 <;> by_cases hb : b.val = 0
    · exact Fin.ext (ha.trans hb.symm)
    · simp only [ha, hb] at hab
      exact False.elim (hctrl _ hab.symm)
    · simp only [ha, hb] at hab
      exact False.elim (hctrl _ hab)
    · simp only [ha, hb] at hab
      have h1 := liftSelWire_injective hab
      have h2 := mkBlockWire_inj h1
      have h3 : a.val - 1 = b.val - 1 := Nat.add_left_cancel h2
      exact Fin.ext (by omega)

@[simp]
lemma embPathSim_zero (M q w L R T : ℕ) (r : Fin R)
    (ctrl : Fin (verTotalWires M q w L R T))
    (hctrl : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ ctrl) :
    embPathSim M q w L R T r ctrl hctrl ⟨0, by omega⟩ = ctrl := rfl

@[simp]
lemma embPathSim_succ (M q w L R T : ℕ) (r : Fin R)
    (ctrl : Fin (verTotalWires M q w L R T))
    (hctrl : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ ctrl)
    (u : Fin (simActiveWidth q w L)) :
    embPathSim M q w L R T r ctrl hctrl ⟨u.val + 1, by omega⟩ =
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r
        ⟨u.val, by have := u.isLt; unfold roundSimWidth; unfold simActiveWidth at this; omega⟩) := rfl

lemma ctrlPathSimCircuit_eq_mapTemplateCircuit (M q w L R T : ℕ) (r : Fin R)
    (ctrl : Fin (verTotalWires M q w L R T))
    (hctrl : ∀ u : Fin (roundSimWidth q w L),
      vWire M q w L R T (selRoundSimBlockWire M q w L R T r u) ≠ ctrl) :
    ctrlPathSimCircuit M q w L R T r ctrl hctrl =
      mapTemplateCircuit (embPathSim M q w L R T r ctrl hctrl) (localCtrlPathSimCircuit q w L) := by
  unfold localCtrlPathSimCircuit ctrlPathSimCircuit mapTemplateCircuit
  simp only [List.map_append, List.map_flatMap, List.map_cons, List.map_nil, List.map_map,
    List.singleton_append]
  congr 1
  · congr 1
    funext s
    congr 1
    refine templateStep_ctrlStage_eq _ _ rfl fun idx => ?_
    dsimp [Function.Embedding.trans]
    by_cases hk : idx.val < L + 1 + w <;> (simp only [hk, ↓reduceDIte]; rfl)
  · congr 1
    refine templateStep_ctrlStage_eq _ _ rfl fun idx => ?_
    dsimp [Function.Embedding.trans]
    by_cases hk : idx.val < L + 1 + w <;> (simp only [hk, ↓reduceDIte]; rfl)

/-! ### Coordinate Equivalences for `dummyTrialWidth` and `simActiveWidth` -/

/-- Pack `(path, ws, bellSys, bellEnv)` onto `dummyTrialWidth q w L` bits. -/
def encodeDummyWires {q w L : ℕ}
    (p : (Fin q → QubitBasis L) × AdaptiveWorkspace L w × QubitBasis q × QubitBasis q) :
    QubitBasis (dummyTrialWidth q w L) :=
  fun idx =>
    if h1 : idx.val < q * L then
      have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
      p.1 ⟨idx.val / L, (Nat.div_lt_iff_lt_mul hL).mpr h1⟩ ⟨idx.val % L, Nat.mod_lt _ hL⟩
    else if h2 : idx.val < q * L + (L + 1 + w) then
      let k := idx.val - q * L
      if hkL : k < L then p.2.1.1 ⟨k, hkL⟩
      else if _ : k = L then p.2.1.2.1
      else p.2.1.2.2 ⟨k - (L + 1), by omega⟩
    else if _ : idx.val < q * L + (L + 1 + w) + q then
      p.2.2.1 ⟨idx.val - (q * L + (L + 1 + w)), by omega⟩
    else
      p.2.2.2 ⟨idx.val - (q * L + (L + 1 + w) + q), by
        have := idx.isLt; unfold dummyTrialWidth at this; omega⟩

/-- Unpack `dummyTrialWidth q w L` bits into `(path, ws, bellSys, bellEnv)`. -/
def decodeDummyWires {q w L : ℕ} (bits : QubitBasis (dummyTrialWidth q w L)) :
    (Fin q → QubitBasis L) × AdaptiveWorkspace L w × QubitBasis q × QubitBasis q :=
  (fun s bit => bits ⟨s.val * L + bit.val, by
      have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega⟩,
   ((fun i => bits ⟨q * L + i.val, by unfold dummyTrialWidth; omega⟩,
     bits ⟨q * L + L, by unfold dummyTrialWidth; omega⟩,
     fun j => bits ⟨q * L + (L + 1) + j.val, by unfold dummyTrialWidth; omega⟩),
    (fun s => bits ⟨q * L + (L + 1 + w) + s.val, by unfold dummyTrialWidth; omega⟩,
     fun s => bits ⟨q * L + (L + 1 + w) + q + s.val, by unfold dummyTrialWidth; omega⟩)))

/-- Bijection between structured dummy-trial states and `QubitBasis (dummyTrialWidth q w L)`. -/
def dummyWiresEquiv (q w L : ℕ) :
    ((Fin q → QubitBasis L) × AdaptiveWorkspace L w × QubitBasis q × QubitBasis q) ≃
      QubitBasis (dummyTrialWidth q w L) where
  toFun := encodeDummyWires
  invFun := decodeDummyWires
  left_inv := fun ⟨P, ⟨⟨idx, out, anc⟩, ⟨u_sys, u_env⟩⟩⟩ => by
    have hP : (decodeDummyWires (encodeDummyWires (P, ((idx, out, anc), (u_sys, u_env))))).1 = P := by
      funext s bit
      dsimp [decodeDummyWires, encodeDummyWires]
      have h1 : s.val * L + bit.val < q * L := pairIdx_lt s.isLt bit.isLt
      have hL : 0 < L := Nat.zero_lt_of_lt bit.isLt
      simp only [h1, ↓reduceDIte]
      have hdiv : (s.val * L + bit.val) / L = s.val := by
        rw [Nat.mul_comm s.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
      have hmod : (s.val * L + bit.val) % L = bit.val := by
        rw [Nat.mul_comm s.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
      congr 1 <;> exact Fin.ext (by assumption)
    have hidx : (decodeDummyWires (encodeDummyWires (P, ((idx, out, anc), (u_sys, u_env))))).2.1.1 = idx := by
      funext i
      dsimp [decodeDummyWires, encodeDummyWires]
      have h1 : ¬ (q * L + i.val < q * L) := by omega
      have h2 : q * L + i.val < q * L + (L + 1 + w) := by omega
      have hkL : (q * L + i.val) - q * L < L := by omega
      simp only [h1, h2, hkL, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hout : (decodeDummyWires (encodeDummyWires (P, ((idx, out, anc), (u_sys, u_env))))).2.1.2.1 = out := by
      dsimp [decodeDummyWires, encodeDummyWires]
      have h1 : ¬ (q * L + L < q * L) := by omega
      have h2 : q * L + L < q * L + (L + 1 + w) := by omega
      simp [h1, h2]
    have hanc : (decodeDummyWires (encodeDummyWires (P, ((idx, out, anc), (u_sys, u_env))))).2.1.2.2 = anc := by
      funext j
      dsimp [decodeDummyWires, encodeDummyWires]
      have h1 : ¬ (q * L + (L + 1) + j.val < q * L) := by omega
      have h2 : q * L + (L + 1) + j.val < q * L + (L + 1 + w) := by omega
      have hkL : ¬ ((q * L + (L + 1) + j.val) - q * L < L) := by omega
      have hkE : ¬ ((q * L + (L + 1) + j.val) - q * L = L) := by omega
      simp only [h1, h2, hkL, hkE, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hsys : (decodeDummyWires (encodeDummyWires (P, ((idx, out, anc), (u_sys, u_env))))).2.2.1 = u_sys := by
      funext s
      dsimp [decodeDummyWires, encodeDummyWires]
      have h1 : ¬ (q * L + (L + 1 + w) + s.val < q * L) := by omega
      have h2 : ¬ (q * L + (L + 1 + w) + s.val < q * L + (L + 1 + w)) := by omega
      have h3 : q * L + (L + 1 + w) + s.val < q * L + (L + 1 + w) + q := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    have henv : (decodeDummyWires (encodeDummyWires (P, ((idx, out, anc), (u_sys, u_env))))).2.2.2 = u_env := by
      funext s
      dsimp [decodeDummyWires, encodeDummyWires]
      have h1 : ¬ (q * L + (L + 1 + w) + q + s.val < q * L) := by omega
      have h2 : ¬ (q * L + (L + 1 + w) + q + s.val < q * L + (L + 1 + w)) := by omega
      have h3 : ¬ (q * L + (L + 1 + w) + q + s.val < q * L + (L + 1 + w) + q) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    exact Prod.ext hP (Prod.ext (Prod.ext hidx (Prod.ext hout hanc)) (Prod.ext hsys henv))
  right_inv bits := by
    funext idx
    dsimp [encodeDummyWires, decodeDummyWires]
    by_cases h1 : idx.val < q * L
    · simp only [h1, ↓reduceDIte]
      have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
      congr 1; exact Fin.ext (by dsimp; have := Nat.div_add_mod idx.val L; rw [Nat.mul_comm] at this; omega)
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : idx.val < q * L + (L + 1 + w)
      · simp only [h2, ↓reduceDIte]
        by_cases hkL : idx.val - q * L < L
        · simp only [hkL, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        · simp only [hkL, ↓reduceDIte]
          by_cases hkE : idx.val - q * L = L
          · simp only [hkE, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
          · simp only [hkE, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
      · simp only [h2, ↓reduceDIte]
        by_cases h3 : idx.val < q * L + (L + 1 + w) + q
        · simp only [h3, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        · simp only [h3, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)

/-- Pack `(ws, hist, activePf)` onto `simActiveWidth q w L` bits. -/
def encodeSimActiveWires {q w L : ℕ}
    (p : AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q) :
    QubitBasis (simActiveWidth q w L) :=
  fun idx =>
    if h1 : idx.val < L + 1 + w then
      if hkL : idx.val < L then p.1.1 ⟨idx.val, hkL⟩
      else if _ : idx.val = L then p.1.2.1
      else p.1.2.2 ⟨idx.val - (L + 1), by omega⟩
    else if h2 : idx.val < (L + 1 + w) + q * L then
      let m := idx.val - (L + 1 + w)
      have hm : m < q * L := by omega
      have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
      p.2.1 ⟨m / L, (Nat.div_lt_iff_lt_mul hL).mpr hm⟩ ⟨m % L, Nat.mod_lt _ hL⟩
    else
      p.2.2 ⟨idx.val - ((L + 1 + w) + q * L), by
        have := idx.isLt; unfold simActiveWidth at this; omega⟩

/-- Unpack `simActiveWidth q w L` bits into `(ws, hist, activePf)`. -/
def decodeSimActiveWires {q w L : ℕ} (bits : QubitBasis (simActiveWidth q w L)) :
    AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q :=
  (((fun i => bits ⟨i.val, by unfold simActiveWidth; omega⟩,
     bits ⟨L, by unfold simActiveWidth; omega⟩,
     fun j => bits ⟨L + 1 + j.val, by unfold simActiveWidth; omega⟩),
    (fun s bit => bits ⟨(L + 1 + w) + (s.val * L + bit.val), by
       have := pairIdx_lt s.isLt bit.isLt; unfold simActiveWidth; omega⟩,
     fun s => bits ⟨(L + 1 + w) + q * L + s.val, by unfold simActiveWidth; omega⟩)))

/-- Bijection between structured round-simulation states and `QubitBasis (simActiveWidth q w L)`. -/
def simActiveWiresEquiv (q w L : ℕ) :
    (AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q) ≃
      QubitBasis (simActiveWidth q w L) where
  toFun := encodeSimActiveWires
  invFun := decodeSimActiveWires
  left_inv := fun ⟨⟨idx, out, anc⟩, ⟨P, u⟩⟩ => by
    have hidx : (decodeSimActiveWires (encodeSimActiveWires ((idx, out, anc), (P, u)))).1.1 = idx := by
      funext i; dsimp [decodeSimActiveWires, encodeSimActiveWires]
      have h1 : i.val < L + 1 + w := by omega
      simp [h1]
    have hout : (decodeSimActiveWires (encodeSimActiveWires ((idx, out, anc), (P, u)))).1.2.1 = out := by
      dsimp [decodeSimActiveWires, encodeSimActiveWires]
      have h1 : L < L + 1 + w := by omega
      simp [h1]
    have hanc : (decodeSimActiveWires (encodeSimActiveWires ((idx, out, anc), (P, u)))).1.2.2 = anc := by
      funext j; dsimp [decodeSimActiveWires, encodeSimActiveWires]
      have h1 : L + 1 + j.val < L + 1 + w := by omega
      have h2 : ¬ (L + 1 + j.val < L) := by omega
      have h3 : ¬ (L + 1 + j.val = L) := by omega
      simp only [h1, h2, h3, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    have hP : (decodeSimActiveWires (encodeSimActiveWires ((idx, out, anc), (P, u)))).2.1 = P := by
      funext s bit; dsimp [decodeSimActiveWires, encodeSimActiveWires]
      have hlt : s.val * L + bit.val < q * L := pairIdx_lt s.isLt bit.isLt
      have h1 : ¬ ((L + 1 + w) + (s.val * L + bit.val) < L + 1 + w) := by omega
      have h2 : (L + 1 + w) + (s.val * L + bit.val) < (L + 1 + w) + q * L := by omega
      have hL : 0 < L := Nat.zero_lt_of_lt bit.isLt
      simp only [h1, h2, ↓reduceDIte]
      have hm : (L + 1 + w) + (s.val * L + bit.val) - (L + 1 + w) = s.val * L + bit.val := by omega
      have hdiv : ((L + 1 + w) + (s.val * L + bit.val) - (L + 1 + w)) / L = s.val := by
        rw [hm, Nat.mul_comm s.val L, Nat.mul_add_div hL, Nat.div_eq_of_lt bit.isLt, Nat.add_zero]
      have hmod : ((L + 1 + w) + (s.val * L + bit.val) - (L + 1 + w)) % L = bit.val := by
        rw [hm, Nat.mul_comm s.val L, Nat.mul_add_mod, Nat.mod_eq_of_lt bit.isLt]
      congr 1 <;> exact Fin.ext (by assumption)
    have hu : (decodeSimActiveWires (encodeSimActiveWires ((idx, out, anc), (P, u)))).2.2 = u := by
      funext s; dsimp [decodeSimActiveWires, encodeSimActiveWires]
      have h1 : ¬ ((L + 1 + w) + q * L + s.val < L + 1 + w) := by omega
      have h2 : ¬ ((L + 1 + w) + q * L + s.val < (L + 1 + w) + q * L) := by omega
      simp only [h1, h2, ↓reduceDIte]
      congr 1; exact Fin.ext (by dsimp; omega)
    exact Prod.ext (Prod.ext hidx (Prod.ext hout hanc)) (Prod.ext hP hu)
  right_inv bits := by
    funext idx; dsimp [encodeSimActiveWires, decodeSimActiveWires]
    by_cases h1 : idx.val < L + 1 + w
    · simp only [h1, ↓reduceDIte]
      by_cases hkL : idx.val < L
      · simp [hkL]
      · simp only [hkL, ↓reduceDIte]
        by_cases hkE : idx.val = L
        · simp only [hkE, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
        · simp only [hkE, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)
    · simp only [h1, ↓reduceDIte]
      by_cases h2 : idx.val < (L + 1 + w) + q * L
      · simp only [h2, ↓reduceDIte]
        have hm : idx.val - (L + 1 + w) < q * L := by omega
        have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm
        congr 1; exact Fin.ext (by
          dsimp
          have hdm := Nat.div_add_mod (idx.val - (L + 1 + w)) L
          rw [Nat.mul_comm] at hdm
          omega)
      · simp only [h2, ↓reduceDIte]
        congr 1; exact Fin.ext (by dsimp; omega)

/-- Split `QubitBasis (K + 1)` into `(ctrlBit : Bool) × QubitBasis K` (wire `0` is `ctrlBit`,
wires `u + 1` are `QubitBasis K`). -/
def consWireEquiv (K : ℕ) : (Bool × QubitBasis K) ≃ QubitBasis (K + 1) where
  toFun p i := if h0 : i.val = 0 then p.1 else p.2 ⟨i.val - 1, by omega⟩
  invFun x := (x ⟨0, by omega⟩, fun u => x ⟨u.val + 1, by omega⟩)
  left_inv := fun ⟨c, u⟩ => by
    ext
    · simp
    · rename_i k
      dsimp
  right_inv x := by
    funext i
    dsimp
    by_cases h0 : i.val = 0
    · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext h0.symm
    · simp only [h0, ↓reduceDIte]; congr 1; exact Fin.ext (by dsimp; omega)

/-! ### Controlled-On-Wire `0` Invariance -/

/-- Steps controlled positively on wire `c : Fin N` (leaving `c` unread/unmodified when `y c = false`,
and never modifying `c` itself). -/
def stepControlledOnWire {q L w N : ℕ} (c : Fin N) (g : TemplateStep q L w N) : Prop :=
  match g with
  | .toffoli c₁ _ _ _ _ _ => c₁ = c
  | .ctrlStage _ _ ctrl _ _ => ctrl = c
  | _ => False

lemma evalTemplateStep_of_controlledOnWire {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) {c : Fin N} {g : TemplateStep q L w N}
    (hg : stepControlledOnWire c g) (x y : QubitBasis N) :
    (x c ≠ y c → evalTemplateStep V g x y = 0) ∧
    (y c = false → evalTemplateStep V g x y = if x = y then 1 else 0) := by
  cases g with
  | hadamard _ | pauliX _ | pauliZ _ | cnot _ _ _ =>
      exact False.elim hg
  | toffoli c₁ c₂ targ h₁₂ h₁t h₂t =>
      dsimp [stepControlledOnWire] at hg
      subst hg
      refine ⟨?_, ?_⟩
      · intro hne
        simp only [evalTemplateStep, Matrix.of_apply]
        rw [ite_eq_right_iff.mpr]
        intro heq
        have hc := congrFun heq c₁
        simp only [updateWire, h₁t, ↓reduceIte] at hc
        exact False.elim (hne hc)
      · intro hyc
        simp only [evalTemplateStep, Matrix.of_apply, hyc, Bool.false_and, Bool.false_xor]
        have hid : updateWire y targ (y targ) = y := by
          funext i; unfold updateWire; by_cases h : i = targ <;> simp [h]
        rw [hid]
  | ctrlStage t inv ctrl wires hdisj =>
      dsimp [stepControlledOnWire] at hg
      subst hg
      refine ⟨?_, ?_⟩
      · intro hne
        simp [evalTemplateStep, hne]
      · intro hyc
        simp only [evalTemplateStep, Matrix.of_apply, hyc, Bool.false_eq_true, ↓reduceIte]
        by_cases hxy : x = y
        · subst hxy; simp [hyc]
        · by_cases hxc : x ctrl = false
          · simp [hxc, hxy]
          · simp [hxc, hxy]

lemma evalTemplateCircuit_of_controlledOnWire {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) (c : Fin N) (C : TemplateCircuit q L w N)
    (hC : ∀ g ∈ C, stepControlledOnWire c g) (x y : QubitBasis N) :
    (x c ≠ y c → evalTemplateCircuit V C x y = 0) ∧
    (y c = false → evalTemplateCircuit V C x y = if x = y then 1 else 0) := by
  induction C generalizing x y with
  | nil =>
      simp only [evalTemplateCircuit_nil, Matrix.one_apply]
      exact ⟨fun hne => ite_eq_right_iff.mpr fun hxy => False.elim (hne (congrFun hxy c)),
        fun _ => trivial⟩
  | cons g rest ih =>
      have hsplit : g :: rest = [g] ++ rest := rfl
      have hg := hC g List.mem_cons_self
      have hrest : ∀ g' ∈ rest, stepControlledOnWire c g' :=
        fun g' hm => hC g' (List.mem_cons_of_mem _ hm)
      rw [hsplit, evalTemplateCircuit_append, evalTemplateCircuit_singleton]
      refine ⟨?_, ?_⟩
      · intro hne
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun z _ => ?_
        by_cases hzc : z c = y c
        · have hxzc : x c ≠ z c := fun h => hne (h.trans hzc)
          rw [(ih hrest x z).1 hxzc, zero_mul]
        · rw [(evalTemplateStep_of_controlledOnWire V hg z y).1 hzc, mul_zero]
      · intro hyc
        rw [Matrix.mul_apply]
        have hterm : ∀ z : QubitBasis N,
            evalTemplateCircuit V rest x z * evalTemplateStep V g z y =
            if z = y then evalTemplateCircuit V rest x y else 0 := by
          intro z
          rw [(evalTemplateStep_of_controlledOnWire V hg z y).2 hyc]
          by_cases hzy : z = y
          · subst hzy; simp
          · simp [hzy]
        simp_rw [hterm, Finset.sum_ite_eq' Finset.univ y]
        simp only [Finset.mem_univ, ↓reduceIte]
        exact (ih hrest x y).2 hyc

lemma stepControlledOnWire_localCtrlPathSim (q w L : ℕ) :
    ∀ g ∈ localCtrlPathSimCircuit q w L,
      stepControlledOnWire (⟨0, by omega⟩ : Fin (simActiveWidth q w L + 1)) g := by
  unfold localCtrlPathSimCircuit
  dsimp only
  intro g hg
  rcases List.mem_append.mp hg with hpre | hfin
  · rcases List.mem_flatMap.mp hpre with ⟨s, _, hs⟩
    rcases List.mem_append.mp hs with h1 | h2
    · simp only [List.mem_singleton] at h1; subst h1; rfl
    · rcases List.mem_map.mp h2 with ⟨bit, _, rfl⟩; rfl
  · simp only [List.mem_singleton] at hfin; subst hfin; rfl

lemma stepControlledOnWire_invert {q L w N : ℕ} {c : Fin N} {g : TemplateStep q L w N}
    (hg : stepControlledOnWire c g) : stepControlledOnWire c (invertTemplateStep g) := by
  cases g <;> exact hg

lemma stepControlledOnWire_invertCircuit {q L w N : ℕ} {c : Fin N}
    {C : TemplateCircuit q L w N} (hC : ∀ g ∈ C, stepControlledOnWire c g) :
    ∀ g ∈ invertTemplateCircuit C, stepControlledOnWire c g := by
  intro g hg
  unfold invertTemplateCircuit at hg
  rcases List.mem_map.mp hg with ⟨g₀, hg₀, rfl⟩
  exact stepControlledOnWire_invert (hC g₀ (List.mem_reverse.mp hg₀))

/-! ### Exact Matrix Elements of `localCtrlPathSimCircuit` and `localDummyTrialCircuit` -/

private lemma classical_invol_mul_apply {M q w L N : ℕ}
    (V : AdaptiveQPCPVerifier M q w L) {C : TemplateCircuit q L w N}
    (hC : IsClassicalCircuit C)
    (hinv : ∀ z : QubitBasis N, runClassicalCircuit C (runClassicalCircuit C z) = z)
    (A : Matrix (QubitBasis N) (QubitBasis N) ℂ) (x y : QubitBasis N) :
    (evalTemplateCircuit V C * A) x y = A (runClassicalCircuit C x) y := by
  rw [evalTemplateCircuit_of_isClassical V hC, Matrix.mul_apply]
  simp only [Matrix.of_apply]
  have hterm : ∀ z : QubitBasis N,
      (if x = runClassicalCircuit C z then (1 : ℂ) else 0) * A z y =
        if z = runClassicalCircuit C x then A (runClassicalCircuit C x) y else 0 := by
    intro z
    by_cases hz : z = runClassicalCircuit C x
    · subst hz; simp [hinv x]
    · have hx : x ≠ runClassicalCircuit C z := fun h => hz (by rw [h, hinv z])
      simp [hz, hx]
  simp_rw [hterm, Finset.sum_ite_eq' Finset.univ (runClassicalCircuit C x)]
  simp

/-- Structured state constructor on `simActiveWidth q w L + 1` wires. -/
def mkSimLocState {q w L : ℕ} (c : Bool) (ws : AdaptiveWorkspace L w)
    (P : Fin q → QubitBasis L) (u : QubitBasis q) :
    QubitBasis (simActiveWidth q w L + 1) :=
  consWireEquiv (simActiveWidth q w L) (c, encodeSimActiveWires (ws, (P, u)))

@[simp]
lemma mkSimLocState_zero {q w L : ℕ} (c : Bool) (ws : AdaptiveWorkspace L w)
    (P : Fin q → QubitBasis L) (u : QubitBasis q) :
    mkSimLocState c ws P u ⟨0, by omega⟩ = c := rfl

@[simp]
lemma mkSimLocState_succ {q w L : ℕ} (c : Bool) (ws : AdaptiveWorkspace L w)
    (P : Fin q → QubitBasis L) (u : QubitBasis q) (k : Fin (simActiveWidth q w L)) :
    mkSimLocState c ws P u ⟨k.val + 1, by omega⟩ = encodeSimActiveWires (ws, (P, u)) k := rfl

lemma mkSimLocState_inj {q w L : ℕ} {c₁ c₂ : Bool} {ws₁ ws₂ : AdaptiveWorkspace L w}
    {P₁ P₂ : Fin q → QubitBasis L} {u₁ u₂ : QubitBasis q} :
    mkSimLocState c₁ ws₁ P₁ u₁ = mkSimLocState c₂ ws₂ P₂ u₂ ↔
      c₁ = c₂ ∧ ws₁ = ws₂ ∧ P₁ = P₂ ∧ u₁ = u₂ := by
  constructor
  · intro h
    have h1 := (consWireEquiv (simActiveWidth q w L)).injective h
    have h2 := (simActiveWiresEquiv q w L).injective (congrArg Prod.snd h1)
    exact ⟨congrArg Prod.fst h1, congrArg Prod.fst h2,
      congrArg Prod.fst (congrArg Prod.snd h2), congrArg Prod.snd (congrArg Prod.snd h2)⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Bijection between structured `(Bool × AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q)`
and `QubitBasis (simActiveWidth q w L + 1)`. -/
def simLocAllEquiv (q w L : ℕ) :
    (Bool × (AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q)) ≃
      QubitBasis (simActiveWidth q w L + 1) :=
  ((Equiv.refl Bool).prodCongr (simActiveWiresEquiv q w L)).trans
    (consWireEquiv (simActiveWidth q w L))

@[simp]
lemma simLocAllEquiv_apply {q w L : ℕ} (c : Bool) (ws : AdaptiveWorkspace L w)
    (P : Fin q → QubitBasis L) (u : QubitBasis q) :
    simLocAllEquiv q w L (c, (ws, (P, u))) = mkSimLocState c ws P u := rfl

def simLocStageWires (q w L : ℕ) (tStage : Fin (q + 1)) :
    Fin (L + 1 + w + tStage.val) ↪ Fin (simActiveWidth q w L + 1) :=
  ⟨fun idx =>
    if hk : idx.val < L + 1 + w then
      ⟨idx.val + 1, by unfold simActiveWidth; omega⟩
    else
      ⟨((L + 1 + w) + q * L + (idx.val - (L + 1 + w))) + 1, by
        have _ht : tStage.val ≤ q := Nat.lt_succ_iff.mp tStage.isLt
        unfold simActiveWidth; omega⟩,
   fun i₁ i₂ h => by
    have hv := congrArg Fin.val h
    dsimp only at hv
    by_cases h1 : i₁.val < L + 1 + w <;> by_cases h2 : i₂.val < L + 1 + w <;>
      simp only [h1, h2, ↓reduceDIte] at hv <;> exact Fin.ext (by omega)⟩

private lemma simLocStageWires_lt {q w L : ℕ} (tStage : Fin (q + 1))
    (idx : Fin (L + 1 + w + tStage.val)) (hk : idx.val < L + 1 + w) :
    simLocStageWires q w L tStage idx = ⟨idx.val + 1, by unfold simActiveWidth; omega⟩ := by
  apply Fin.ext
  unfold simLocStageWires
  change (if _ : idx.val < L + 1 + w then
    (⟨idx.val + 1, _⟩ : Fin (simActiveWidth q w L + 1))
    else ⟨_, _⟩).val = idx.val + 1
  simp only [hk, ↓reduceDIte]

private lemma simLocStageWires_ge {q w L : ℕ} (tStage : Fin (q + 1))
    (idx : Fin (L + 1 + w + tStage.val)) (hk : ¬ idx.val < L + 1 + w) :
    simLocStageWires q w L tStage idx =
      ⟨((L + 1 + w) + q * L + (idx.val - (L + 1 + w))) + 1, by
        have _ht : tStage.val ≤ q := Nat.lt_succ_iff.mp tStage.isLt
        unfold simActiveWidth; omega⟩ := by
  apply Fin.ext
  unfold simLocStageWires
  change (if _ : idx.val < L + 1 + w then
    (⟨idx.val + 1, _⟩ : Fin (simActiveWidth q w L + 1))
    else ⟨_, _⟩).val = ((L + 1 + w) + q * L + (idx.val - (L + 1 + w))) + 1
  simp only [hk, ↓reduceDIte]

lemma simLocStageWires_disj (q w L : ℕ) (tStage : Fin (q + 1))
    (idx : Fin (L + 1 + w + tStage.val)) :
    simLocStageWires q w L tStage idx ≠ (⟨0, by omega⟩ : Fin (simActiveWidth q w L + 1)) := by
  intro heq
  by_cases hk : idx.val < L + 1 + w
  · rw [simLocStageWires_lt tStage idx hk] at heq
    have hv := congrArg Fin.val heq; change idx.val + 1 = 0 at hv; omega
  · rw [simLocStageWires_ge tStage idx hk] at heq
    have hv := congrArg Fin.val heq
    change ((L + 1 + w) + q * L + (idx.val - (L + 1 + w))) + 1 = 0 at hv; omega

private lemma decodeAdaptiveWires_mkSimLocState {q w L : ℕ} (tStage : Fin (q + 1))
    (c : Bool) (ws : AdaptiveWorkspace L w) (P : Fin q → QubitBasis L) (u : QubitBasis q) :
    decodeAdaptiveWires L w tStage.val
        (fun i => mkSimLocState c ws P u (simLocStageWires q w L tStage i)) =
      (ws, fun a : Fin tStage.val =>
        u ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.lt_succ_iff.mp tStage.isLt)⟩) := by
  have hdec := (simActiveWiresEquiv q w L).left_inv (ws, (P, u))
  change decodeSimActiveWires (encodeSimActiveWires (ws, (P, u))) = (ws, (P, u)) at hdec
  rcases ws with ⟨idx, out, anc⟩
  have h1 : (decodeAdaptiveWires L w tStage.val
      (fun i => mkSimLocState c (idx, out, anc) P u (simLocStageWires q w L tStage i))).1.1 = idx := by
    funext i
    change mkSimLocState c (idx, out, anc) P u (simLocStageWires q w L tStage ⟨i.val, by omega⟩) = idx i
    rw [simLocStageWires_lt tStage ⟨i.val, by omega⟩ (by dsimp; omega)]
    let ki : Fin (simActiveWidth q w L) := ⟨i.val, by unfold simActiveWidth; omega⟩
    have hki : (⟨i.val + 1, by unfold simActiveWidth; omega⟩ : Fin (simActiveWidth q w L + 1)) =
        ⟨ki.val + 1, by omega⟩ := rfl
    rw [hki, mkSimLocState_succ]
    exact congrFun (congrArg (fun x => x.1.1) hdec) i
  have h2 : (decodeAdaptiveWires L w tStage.val
      (fun i => mkSimLocState c (idx, out, anc) P u (simLocStageWires q w L tStage i))).1.2.1 = out := by
    change mkSimLocState c (idx, out, anc) P u (simLocStageWires q w L tStage ⟨L, by omega⟩) = out
    rw [simLocStageWires_lt tStage ⟨L, by omega⟩ (by dsimp; omega)]
    let kL : Fin (simActiveWidth q w L) := ⟨L, by unfold simActiveWidth; omega⟩
    have hkL : (⟨L + 1, by unfold simActiveWidth; omega⟩ : Fin (simActiveWidth q w L + 1)) =
        ⟨kL.val + 1, by omega⟩ := rfl
    rw [hkL, mkSimLocState_succ]
    exact congrArg (fun x => x.1.2.1) hdec
  have h3 : (decodeAdaptiveWires L w tStage.val
      (fun i => mkSimLocState c (idx, out, anc) P u (simLocStageWires q w L tStage i))).1.2.2 = anc := by
    funext j
    change mkSimLocState c (idx, out, anc) P u
      (simLocStageWires q w L tStage ⟨L + 1 + j.val, by omega⟩) = anc j
    rw [simLocStageWires_lt tStage ⟨L + 1 + j.val, by omega⟩ (by dsimp; omega)]
    let kj : Fin (simActiveWidth q w L) := ⟨L + 1 + j.val, by unfold simActiveWidth; omega⟩
    have hkj : (⟨(L + 1 + j.val) + 1, by unfold simActiveWidth; omega⟩ :
        Fin (simActiveWidth q w L + 1)) = ⟨kj.val + 1, by omega⟩ := rfl
    rw [hkj, mkSimLocState_succ]
    exact congrFun (congrArg (fun x => x.1.2.2) hdec) j
  have h4 : (decodeAdaptiveWires L w tStage.val
      (fun i => mkSimLocState c (idx, out, anc) P u (simLocStageWires q w L tStage i))).2 =
      (fun a : Fin tStage.val =>
        u ⟨a.val, Nat.lt_of_lt_of_le a.isLt (Nat.lt_succ_iff.mp tStage.isLt)⟩) := by
    funext a
    change mkSimLocState c (idx, out, anc) P u
      (simLocStageWires q w L tStage ⟨L + 1 + w + a.val, by omega⟩) = _
    rw [simLocStageWires_ge tStage ⟨L + 1 + w + a.val, by omega⟩ (by dsimp; omega)]
    have ht_le : tStage.val ≤ q := Nat.lt_succ_iff.mp tStage.isLt
    let ka : Fin (simActiveWidth q w L) :=
      ⟨(L + 1 + w) + q * L + a.val, by unfold simActiveWidth; omega⟩
    have hka : (⟨((L + 1 + w) + q * L + (L + 1 + w + a.val - (L + 1 + w))) + 1,
        by unfold simActiveWidth; omega⟩ : Fin (simActiveWidth q w L + 1)) =
        ⟨ka.val + 1, by omega⟩ := Fin.ext (by dsimp [ka]; omega)
    rw [hka, mkSimLocState_succ]
    exact congrFun (congrArg (fun x => x.2.2) hdec) ⟨a.val, Nat.lt_of_lt_of_le a.isLt ht_le⟩
  exact Prod.ext (Prod.ext h1 (Prod.ext h2 h3)) h4

private lemma eval_simLocStageStep {M q w L : ℕ} (V : AdaptiveQPCPVerifier M q w L)
    (tStage : Fin (q + 1)) (c₁ : Bool) (ws₁ ws₂ : AdaptiveWorkspace L w)
    (P₁ P₂ : Fin q → QubitBasis L) (u₁ u₂ : QubitBasis q) :
    evalTemplateStep V
        (.ctrlStage tStage false ⟨0, by omega⟩ (simLocStageWires q w L tStage)
          (simLocStageWires_disj q w L tStage))
        (mkSimLocState c₁ ws₁ P₁ u₁) (mkSimLocState true ws₂ P₂ u₂) =
      if c₁ = true ∧ P₁ = P₂ then
        embedLocalOp (Fin.castLEEmb (Nat.lt_succ_iff.mp tStage.isLt))
          (V.stage tStage) (ws₁, u₁) (ws₂, u₂)
      else 0 := by
  simp only [evalTemplateStep, Matrix.of_apply, mkSimLocState_zero, ↓reduceIte, Bool.false_eq_true,
    decodeAdaptiveWires_mkSimLocState]
  by_cases hc : c₁ = true
  · subst hc
    simp only [↓reduceIte, true_and]
    have hcond :
        (∀ j : Fin (simActiveWidth q w L + 1),
          (∀ i : Fin (L + 1 + w + tStage.val), simLocStageWires q w L tStage i ≠ j) →
            mkSimLocState true ws₁ P₁ u₁ j = mkSimLocState true ws₂ P₂ u₂ j) ↔
        (P₁ = P₂ ∧ ∀ k : Fin q,
          (∀ a : Fin tStage.val,
            Fin.castLEEmb (Nat.lt_succ_iff.mp tStage.isLt) a ≠ k) → u₁ k = u₂ k) := by
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · funext s bit
          let j : Fin (simActiveWidth q w L + 1) :=
            ⟨((L + 1 + w) + (s.val * L + bit.val)) + 1, by
              have := pairIdx_lt s.isLt bit.isLt; unfold simActiveWidth; omega⟩
          have hj_not : ∀ i : Fin (L + 1 + w + tStage.val), simLocStageWires q w L tStage i ≠ j := by
            intro i hi
            by_cases h1 : i.val < L + 1 + w
            · rw [simLocStageWires_lt tStage i h1] at hi
              have hv := congrArg Fin.val hi
              change i.val + 1 = ((L + 1 + w) + (s.val * L + bit.val)) + 1 at hv; omega
            · rw [simLocStageWires_ge tStage i h1] at hi
              have hv := congrArg Fin.val hi
              have hlt := pairIdx_lt s.isLt bit.isLt
              change ((L + 1 + w) + q * L + (i.val - (L + 1 + w))) + 1 =
                ((L + 1 + w) + (s.val * L + bit.val)) + 1 at hv; omega
          have heq := h j hj_not
          have hpull : ∀ (ws : AdaptiveWorkspace L w) (P : Fin q → QubitBasis L) (u : QubitBasis q),
              mkSimLocState true ws P u j = P s bit := by
            intro ws P u
            exact congrFun (congrFun (congrArg (fun x => x.2.1)
              ((simActiveWiresEquiv q w L).left_inv (ws, (P, u)))) s) bit
          rwa [hpull, hpull] at heq
        · intro k hk
          let j : Fin (simActiveWidth q w L + 1) :=
            ⟨((L + 1 + w) + q * L + k.val) + 1, by unfold simActiveWidth; omega⟩
          have hj_not : ∀ i : Fin (L + 1 + w + tStage.val), simLocStageWires q w L tStage i ≠ j := by
            intro i hi
            by_cases h1 : i.val < L + 1 + w
            · rw [simLocStageWires_lt tStage i h1] at hi
              have hv := congrArg Fin.val hi
              change i.val + 1 = ((L + 1 + w) + q * L + k.val) + 1 at hv; omega
            · rw [simLocStageWires_ge tStage i h1] at hi
              have hv := congrArg Fin.val hi
              change ((L + 1 + w) + q * L + (i.val - (L + 1 + w))) + 1 =
                ((L + 1 + w) + q * L + k.val) + 1 at hv
              have ha_lt : i.val - (L + 1 + w) < tStage.val := by omega
              exact hk ⟨i.val - (L + 1 + w), ha_lt⟩ (Fin.ext (by dsimp; omega))
          have heq := h j hj_not
          have hpull : ∀ (ws : AdaptiveWorkspace L w) (P : Fin q → QubitBasis L) (u : QubitBasis q),
              mkSimLocState true ws P u j = u k := by
            intro ws P u
            exact congrFun (congrArg (fun x => x.2.2)
              ((simActiveWiresEquiv q w L).left_inv (ws, (P, u)))) k
          rwa [hpull, hpull] at heq
      · rintro ⟨rfl, hu⟩ j hj
        by_cases hj0 : j.val = 0
        · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
          rw [hjeq, mkSimLocState_zero, mkSimLocState_zero]
        · let mk : Fin (simActiveWidth q w L) := ⟨j.val - 1, by omega⟩
          have hjeq : j = ⟨mk.val + 1, by omega⟩ := Fin.ext (by dsimp [mk]; omega)
          rw [hjeq, mkSimLocState_succ, mkSimLocState_succ]
          by_cases h1 : mk.val < L + 1 + w
          · exfalso
            refine hj ⟨mk.val, by omega⟩ ?_
            rw [simLocStageWires_lt tStage ⟨mk.val, by omega⟩ h1]
            exact Fin.ext (by dsimp [mk]; omega)
          · by_cases h2 : mk.val < (L + 1 + w) + q * L
            · dsimp [encodeSimActiveWires]
              simp [h1, h2]
            · let k : Fin q := ⟨mk.val - ((L + 1 + w) + q * L), by
                have := mk.isLt; unfold simActiveWidth at this; omega⟩
              have hk_cond : ∀ a : Fin tStage.val,
                  Fin.castLEEmb (Nat.lt_succ_iff.mp tStage.isLt) a ≠ k := by
                intro a ha
                have hva : a.val = mk.val - ((L + 1 + w) + q * L) := congrArg Fin.val ha
                refine hj ⟨L + 1 + w + a.val, by omega⟩ ?_
                rw [simLocStageWires_ge tStage ⟨L + 1 + w + a.val, by omega⟩ (by dsimp; omega)]
                apply Fin.ext
                change ((L + 1 + w) + q * L + (L + 1 + w + a.val - (L + 1 + w))) + 1 = j.val
                have hmk : mk.val = j.val - 1 := rfl
                omega
              dsimp [encodeSimActiveWires]
              simp only [h1, h2, ↓reduceDIte]
              exact hu k hk_cond
    simp only [hcond, embedLocalOp, Matrix.of_apply]
    by_cases hP : P₁ = P₂ <;> simp [hP]; rfl
  · simp [hc]

def simLocCopyCircuit (q w L : ℕ) (s : Fin q) :
    TemplateCircuit q L w (simActiveWidth q w L + 1) :=
  let ctrlLoc : Fin (simActiveWidth q w L + 1) := ⟨0, by omega⟩
  (List.finRange L).map fun bit =>
    let wsBit : Fin (simActiveWidth q w L + 1) :=
      ⟨bit.val + 1, by unfold simActiveWidth; omega⟩
    let histBit : Fin (simActiveWidth q w L + 1) :=
      ⟨((L + 1 + w) + (s.val * L + bit.val)) + 1, by
        have := pairIdx_lt s.isLt bit.isLt; unfold simActiveWidth; omega⟩
    .toffoli ctrlLoc wsBit histBit
      (fun h => by have hv := congrArg Fin.val h; change 0 = bit.val + 1 at hv; omega)
      (fun h => by
        have hv := congrArg Fin.val h
        change 0 = ((L + 1 + w) + (s.val * L + bit.val)) + 1 at hv; omega)
      (fun h => by
        have hv := congrArg Fin.val h
        change bit.val + 1 = ((L + 1 + w) + (s.val * L + bit.val)) + 1 at hv; omega)

private lemma isClassical_simLocCopyCircuit (q w L : ℕ) (s : Fin q) :
    IsClassicalCircuit (simLocCopyCircuit q w L s) := by
  unfold simLocCopyCircuit
  rw [list_map_eq_flatMap_singleton]
  exact isClassicalCircuit_flatMap _ _ fun _ _ g hg => by
    simp only [List.mem_singleton] at hg; subst hg; rfl

private abbrev simHistBitWire (q w L : ℕ) (s : Fin q) (bit : Fin L) :
    Fin (simActiveWidth q w L + 1) :=
  ⟨((L + 1 + w) + (s.val * L + bit.val)) + 1, by
    have := pairIdx_lt s.isLt bit.isLt; unfold simActiveWidth; omega⟩

private lemma runClassical_simLocCopyCircuit (q w L : ℕ) (s : Fin q)
    (y : QubitBasis (simActiveWidth q w L + 1)) :
    (∀ z : Fin (simActiveWidth q w L + 1), (∀ bit : Fin L, z ≠ simHistBitWire q w L s bit) →
      runClassicalCircuit (simLocCopyCircuit q w L s) y z = y z) ∧
    (∀ bit : Fin L,
      runClassicalCircuit (simLocCopyCircuit q w L s) y (simHistBitWire q w L s bit) =
        xor (y ⟨0, by omega⟩ && y ⟨bit.val + 1, by unfold simActiveWidth; omega⟩)
          (y (simHistBitWire q w L s bit))) := by
  have hinj : Function.Injective (simHistBitWire q w L s) := fun b₁ b₂ h => by
    have hv := congrArg Fin.val h
    dsimp [simHistBitWire] at hv
    exact Fin.ext (by omega)
  unfold simLocCopyCircuit
  rw [list_map_eq_flatMap_singleton]
  refine runClassicalCircuit_finRange_pointwise _ (simHistBitWire q w L s) hinj _ y
    fun bit st hother hself => ?_
  have hc0 : st ⟨0, by omega⟩ = y ⟨0, by omega⟩ :=
    hother _ fun b hb => by have hv := congrArg Fin.val hb; dsimp [simHistBitWire] at hv; omega
  have hws : st ⟨bit.val + 1, by unfold simActiveWidth; omega⟩ =
      y ⟨bit.val + 1, by unfold simActiveWidth; omega⟩ :=
    hother _ fun b hb => by have hv := congrArg Fin.val hb; dsimp [simHistBitWire] at hv; omega
  change updateWire st (simHistBitWire q w L s bit)
      (xor (st ⟨0, by omega⟩ && st ⟨bit.val + 1, by unfold simActiveWidth; omega⟩)
        (st (simHistBitWire q w L s bit))) = _
  rw [hc0, hws, hself]

private lemma runClassical_simLocCopyCircuit_invol (q w L : ℕ) (s : Fin q)
    (y : QubitBasis (simActiveWidth q w L + 1)) :
    runClassicalCircuit (simLocCopyCircuit q w L s)
      (runClassicalCircuit (simLocCopyCircuit q w L s) y) = y := by
  have h1 := runClassical_simLocCopyCircuit q w L s y
  have h2 := runClassical_simLocCopyCircuit q w L s
    (runClassicalCircuit (simLocCopyCircuit q w L s) y)
  funext z
  by_cases hz : ∃ bit : Fin L, z = simHistBitWire q w L s bit
  · rcases hz with ⟨bit, rfl⟩
    have hc0 : runClassicalCircuit (simLocCopyCircuit q w L s) y ⟨0, by omega⟩ =
        y ⟨0, by omega⟩ :=
      h1.1 _ fun b hb => by have hv := congrArg Fin.val hb; dsimp [simHistBitWire] at hv; omega
    have hws : runClassicalCircuit (simLocCopyCircuit q w L s) y
        ⟨bit.val + 1, by unfold simActiveWidth; omega⟩ =
        y ⟨bit.val + 1, by unfold simActiveWidth; omega⟩ :=
      h1.1 _ fun b hb => by have hv := congrArg Fin.val hb; dsimp [simHistBitWire] at hv; omega
    rw [h2.2 bit, hc0, hws, h1.2 bit]
    cases (y ⟨0, by omega⟩ && y ⟨bit.val + 1, by unfold simActiveWidth; omega⟩) <;>
      cases (y (simHistBitWire q w L s bit)) <;> rfl
  · have hall : ∀ bit : Fin L, z ≠ simHistBitWire q w L s bit :=
      fun bit h => hz ⟨bit, h⟩
    rw [h2.1 z hall, h1.1 z hall]

private lemma runClassical_simLocCopyCircuit_mkSimLocState (q w L : ℕ) (s : Fin q)
    (c : Bool) (ws : AdaptiveWorkspace L w) (P : Fin q → QubitBasis L) (u : QubitBasis q) :
    runClassicalCircuit (simLocCopyCircuit q w L s) (mkSimLocState c ws P u) =
      mkSimLocState c ws
        (fun s' bit => if s' = s then xor (c && ws.1 bit) (P s bit) else P s' bit) u := by
  have h1 := runClassical_simLocCopyCircuit q w L s (mkSimLocState c ws P u)
  obtain ⟨⟨c', ⟨ws', P', u'⟩⟩, hy'⟩ := (simLocAllEquiv q w L).surjective
    (runClassicalCircuit (simLocCopyCircuit q w L s) (mkSimLocState c ws P u))
  rw [simLocAllEquiv_apply] at hy'
  rw [← hy', mkSimLocState_inj]
  have hwire : ∀ z : Fin (simActiveWidth q w L + 1),
      mkSimLocState c' ws' P' u' z =
        runClassicalCircuit (simLocCopyCircuit q w L s) (mkSimLocState c ws P u) z :=
    fun z => congrFun hy' z
  have hc_eq : c' = c := by
    have h0 := hwire ⟨0, by omega⟩
    refine h0.trans (h1.1 _ fun bit hb => ?_)
    have hv := congrArg Fin.val hb; dsimp [simHistBitWire] at hv; omega
  have hws_eq : ws' = ws := by
    have hpull : ∀ (c₀ : Bool) (ws₀ : AdaptiveWorkspace L w) (P₀ : Fin q → QubitBasis L)
        (u₀ : QubitBasis q),
        (decodeSimActiveWires
          (fun (k : Fin (simActiveWidth q w L)) =>
            mkSimLocState c₀ ws₀ P₀ u₀ ⟨k.val + 1, by omega⟩)).1 = ws₀ :=
      fun c₀ ws₀ P₀ u₀ =>
        congrArg Prod.fst ((simActiveWiresEquiv q w L).left_inv (ws₀, (P₀, u₀)))
    rw [← hpull c' ws' P' u', ← hpull c ws P u]
    have heq_ws : ∀ k : Fin (L + 1 + w),
        mkSimLocState c' ws' P' u' ⟨k.val + 1, by unfold simActiveWidth; omega⟩ =
          mkSimLocState c ws P u ⟨k.val + 1, by unfold simActiveWidth; omega⟩ := by
      intro k
      rw [hwire]
      refine h1.1 _ fun bit hb => ?_
      have hv := congrArg Fin.val hb; dsimp [simHistBitWire] at hv; omega
    rcases ws' with ⟨i₁, o₁, a₁⟩
    rcases ws with ⟨i₂, o₂, a₂⟩
    dsimp [decodeSimActiveWires]
    refine Prod.ext (funext fun i => heq_ws ⟨i.val, by omega⟩)
      (Prod.ext (heq_ws ⟨L, by omega⟩) (funext fun j => heq_ws ⟨L + 1 + j.val, by omega⟩))
  have hu_eq : u' = u := by
    funext k
    have hpull : ∀ (c₀ : Bool) (ws₀ : AdaptiveWorkspace L w) (P₀ : Fin q → QubitBasis L)
        (u₀ : QubitBasis q),
        mkSimLocState c₀ ws₀ P₀ u₀
          ⟨((L + 1 + w) + q * L + k.val) + 1, by unfold simActiveWidth; omega⟩ = u₀ k :=
      fun c₀ ws₀ P₀ u₀ =>
        congrFun (congrArg (fun x => x.2.2)
          ((simActiveWiresEquiv q w L).left_inv (ws₀, (P₀, u₀)))) k
    rw [← hpull c' ws' P' u', ← hpull c ws P u, hwire]
    refine h1.1 _ fun bit hb => ?_
    have hv := congrArg Fin.val hb; dsimp [simHistBitWire] at hv
    have := pairIdx_lt s.isLt bit.isLt; omega
  have hP_eq : P' = (fun s' bit => if s' = s then xor (c && ws.1 bit) (P s bit) else P s' bit) := by
    funext s' bit
    have hpull : ∀ (c₀ : Bool) (ws₀ : AdaptiveWorkspace L w) (P₀ : Fin q → QubitBasis L)
        (u₀ : QubitBasis q),
        mkSimLocState c₀ ws₀ P₀ u₀ (simHistBitWire q w L s' bit) = P₀ s' bit :=
      fun c₀ ws₀ P₀ u₀ =>
        congrFun (congrFun (congrArg (fun x => x.2.1)
          ((simActiveWiresEquiv q w L).left_inv (ws₀, (P₀, u₀)))) s') bit
    rw [← hpull c' ws' P' u', hwire]
    by_cases hss : s' = s
    · subst hss
      simp only [↓reduceIte]
      have hz := h1.2 bit
      have hc0 : mkSimLocState c ws P u ⟨0, by omega⟩ = c := rfl
      have hwsb : mkSimLocState c ws P u ⟨bit.val + 1, by unfold simActiveWidth; omega⟩ =
          ws.1 bit :=
        congrFun (congrArg (fun x => x.1.1)
          ((simActiveWiresEquiv q w L).left_inv (ws, (P, u)))) bit
      rw [hc0, hwsb, hpull c ws P u] at hz
      exact hz
    · simp only [hss, ↓reduceIte]
      rw [← hpull c ws P u]
      refine h1.1 _ fun b₂ hb => ?_
      have hv := congrArg Fin.val hb; dsimp [simHistBitWire] at hv
      have hpair : s'.val * L + bit.val = s.val * L + b₂.val := by omega
      exact hss (Fin.ext (pairIdx_inj bit.isLt b₂.isLt hpair).1)
  exact ⟨hc_eq, hws_eq, hP_eq, hu_eq⟩

theorem evalTemplateCircuit_localCtrlPathSimCircuit_true {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (c : Bool) (ws_out : AdaptiveWorkspace L w) (P : Fin q → QubitBasis L)
    (u_out u_in : QubitBasis q) :
    evalTemplateCircuit V (localCtrlPathSimCircuit q w L)
        (mkSimLocState c ws_out P u_out)
        (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in) =
      if c = true then
        (V.stage ⟨q, Nat.lt_succ_self q⟩ *
          rawLocalPrefixOp V q (le_refl q) P) (ws_out, u_out) u_in
      else 0 := by
  let stepFn (s : Fin q) : TemplateCircuit q L w (simActiveWidth q w L + 1) :=
    let tStage : Fin (q + 1) := ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
    [.ctrlStage tStage false ⟨0, by omega⟩ (simLocStageWires q w L tStage)
      (simLocStageWires_disj q w L tStage)] ++ simLocCopyCircuit q w L s
  let tLast : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
  have hdecomp : localCtrlPathSimCircuit q w L =
      finPrefixFlatMap stepFn q (le_refl q) ++
        [.ctrlStage tLast false ⟨0, by omega⟩ (simLocStageWires q w L tLast)
          (simLocStageWires_disj q w L tLast)] := by
    rw [← finRange_flatMap_eq_finPrefixFlatMap]
    rfl
  let eSwap : ((Fin q → QubitBasis L) × (AdaptiveWorkspace L w × QubitBasis q)) ≃
      (AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q) :=
    { toFun := fun p => (p.2.1, (p.1, p.2.2))
      invFun := fun q => (q.2.1, (q.1, q.2.2))
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  have hpre : ∀ (t : ℕ) (ht : t ≤ q) (c₀ : Bool) (ws₀ : AdaptiveWorkspace L w)
      (P₀ : Fin q → QubitBasis L) (u₀ : QubitBasis q),
      evalTemplateCircuit V (finPrefixFlatMap stepFn t ht)
          (mkSimLocState c₀ ws₀ P₀ u₀)
          (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in) =
        if c₀ = true ∧ (∀ s : Fin q, t ≤ s.val → P₀ s = zeroQubits L) then
          rawLocalPrefixOp V t ht
            (fun s : Fin t => P₀ ⟨s.val, Nat.lt_of_lt_of_le s.isLt ht⟩) (ws₀, u₀) u_in
        else 0 := by
    intro t
    induction t with
    | zero =>
        intro ht c₀ ws₀ P₀ u₀
        simp only [finPrefixFlatMap, evalTemplateCircuit_nil, Matrix.one_apply, mkSimLocState_inj,
          rawLocalPrefixOp, workspaceInitEmbed, Matrix.of_apply, Nat.zero_le, forall_true_left]
        have hP_iff : (P₀ = fun _ => zeroQubits L) ↔ (∀ s : Fin q, P₀ s = zeroQubits L) :=
          ⟨fun h s => congrFun h s, fun h => funext h⟩
        simp only [hP_iff]
        by_cases hc : c₀ = true <;> by_cases hP : ∀ s : Fin q, P₀ s = zeroQubits L <;>
          by_cases hws : ws₀ = initAdaptiveWorkspace L w <;> by_cases hu : u₀ = u_in <;>
          simp [hc, hP, hws, hu]
    | succ m ih =>
        intro ht c₀ ws₀ P₀ u₀
        let s_m : Fin q := ⟨m, ht⟩
        let tStage : Fin (q + 1) := ⟨m, Nat.lt_succ_of_lt ht⟩
        have hstep_eq : finPrefixFlatMap stepFn (m + 1) ht =
            (finPrefixFlatMap stepFn m (Nat.le_of_lt ht) ++
              [.ctrlStage tStage false ⟨0, by omega⟩ (simLocStageWires q w L tStage)
                (simLocStageWires_disj q w L tStage)]) ++
              simLocCopyCircuit q w L s_m := by
          simp [finPrefixFlatMap, stepFn, List.append_assoc, tStage, s_m]
        rw [hstep_eq, evalTemplateCircuit_append]
        rw [classical_invol_mul_apply V (isClassical_simLocCopyCircuit q w L s_m)
          (runClassical_simLocCopyCircuit_invol q w L s_m)]
        rw [runClassical_simLocCopyCircuit_mkSimLocState]
        set P' : Fin q → QubitBasis L :=
          fun s' bit => if s' = s_m then xor (c₀ && ws₀.1 bit) (P₀ s_m bit) else P₀ s' bit
        rw [evalTemplateCircuit_append, evalTemplateCircuit_singleton, Matrix.mul_apply,
          ← Equiv.sum_comp (simLocAllEquiv q w L)]
        by_cases hc : c₀ = true
        · subst hc
          have hpt : ∀ p : Bool × (AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q),
              evalTemplateStep V
                  (.ctrlStage tStage false ⟨0, by omega⟩ (simLocStageWires q w L tStage)
                    (simLocStageWires_disj q w L tStage))
                  (mkSimLocState true ws₀ P' u₀) (simLocAllEquiv q w L p) *
                evalTemplateCircuit V (finPrefixFlatMap stepFn m (Nat.le_of_lt ht))
                  (simLocAllEquiv q w L p)
                  (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in) =
              if p.1 = true ∧ p.2.2.1 = P' ∧
                  (∀ s : Fin q, m ≤ s.val → P' s = zeroQubits L) then
                embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) (V.stage tStage)
                    (ws₀, u₀) (p.2.1, p.2.2.2) *
                  rawLocalPrefixOp V m (Nat.le_of_lt ht)
                    (fun s : Fin m => P' ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩)
                    (p.2.1, p.2.2.2) u_in
              else 0 := by
            rintro ⟨cm, ⟨wsm, Pm, um⟩⟩
            rw [simLocAllEquiv_apply, ih (Nat.le_of_lt ht) cm wsm Pm um]
            by_cases hcm : cm = true
            · subst hcm
              rw [eval_simLocStageStep]
              by_cases hPP : P' = Pm <;>
                by_cases htail : ∀ s : Fin q, m ≤ s.val → Pm s = zeroQubits L
              · subst hPP
                rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, rfl⟩),
                  ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, htail⟩),
                  ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, rfl, htail⟩)]
              · simp [hPP, htail]
              · have hPP' : Pm ≠ P' := Ne.symm hPP; simp [hPP, hPP']
              · have hPP' : Pm ≠ P' := Ne.symm hPP; simp [hPP, hPP']
            · simp [hcm]
          simp_rw [hpt]
          have hP'_cond :
              (∀ s : Fin q, m ≤ s.val → P' s = zeroQubits L) ↔
              ((∀ s : Fin q, m + 1 ≤ s.val → P₀ s = zeroQubits L) ∧ ws₀.1 = P₀ s_m) := by
            constructor
            · intro h
              refine ⟨fun s hs => ?_, ?_⟩
              · have hne : s ≠ s_m := fun heq => by subst heq; dsimp [s_m] at hs; omega
                have hs' := h s (by omega)
                funext bit
                have hb := congrFun hs' bit
                dsimp [P'] at hb
                simpa [hne] using hb
              · have hsm := h s_m (le_refl m)
                funext bit
                have hb := congrFun hsm bit
                dsimp [P', zeroQubits] at hb
                simp only [↓reduceIte, Bool.true_and, bne_eq_false_iff_eq] at hb
                exact hb
            · rintro ⟨htail, hws_eq⟩ s hs
              by_cases hss : s = s_m
              · subst hss
                funext bit
                dsimp [P', zeroQubits]
                simp [hws_eq]
              · have hgt : m + 1 ≤ s.val := by
                  have hne_val : s.val ≠ m := fun hv => hss (Fin.ext hv)
                  omega
                have hs0 := htail s hgt
                funext bit
                dsimp [P']
                simp [hss, congrFun hs0 bit]
          by_cases hgood : (∀ s : Fin q, m + 1 ≤ s.val → P₀ s = zeroQubits L) ∧ ws₀.1 = P₀ s_m
          · have hP'_ok : ∀ s : Fin q, m ≤ s.val → P' s = zeroQubits L := hP'_cond.mpr hgood
            rcases hgood with ⟨htail, hws_eq⟩
            rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, htail⟩)]
            have hP_prev_eq :
                (fun s : Fin m => P' ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩) =
                  (fun s : Fin m => P₀ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩) := by
              funext s
              have hne : (⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩ : Fin q) ≠ s_m :=
                fun heq => Nat.ne_of_lt s.isLt (congrArg Fin.val heq)
              funext bit
              dsimp [P']
              simp [hne]
            rw [hP_prev_eq]
            have hraw_succ :
                rawLocalPrefixOp V (m + 1) ht
                    (fun s : Fin (m + 1) => P₀ ⟨s.val, Nat.lt_of_lt_of_le s.isLt ht⟩) (ws₀, u₀) u_in =
                  (embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) (V.stage tStage) *
                    rawLocalPrefixOp V m (Nat.le_of_lt ht)
                      (fun s : Fin m =>
                        P₀ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩)) (ws₀, u₀) u_in := by
              conv_lhs => unfold rawLocalPrefixOp
              rw [Matrix.mul_assoc, idxProj_kron_mul_apply]
              exact ite_eq_left_iff.mpr fun hn => False.elim (hn hws_eq)
            rw [hraw_succ]
            rw [Fintype.sum_prod_type, Fintype.sum_bool]
            have hfalse : (∑ x : AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q,
                if false = true ∧ x.2.1 = P' ∧ (∀ s : Fin q, m ≤ s.val → P' s = zeroQubits L) then
                  embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) (V.stage tStage)
                      (ws₀, u₀) (x.1, x.2.2) *
                    rawLocalPrefixOp V m (Nat.le_of_lt ht)
                      (fun s : Fin m =>
                        P₀ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩)
                      (x.1, x.2.2) u_in
                else 0) = 0 := Finset.sum_eq_zero fun _ _ => by simp
            rw [hfalse, add_zero, ← Equiv.sum_comp eSwap, Fintype.sum_prod_type]
            have hPsum : ∀ Pm : Fin q → QubitBasis L,
                (∑ qv : AdaptiveWorkspace L w × QubitBasis q,
                  if true = true ∧ (eSwap (Pm, qv)).2.1 = P' ∧
                      (∀ s : Fin q, m ≤ s.val → P' s = zeroQubits L) then
                    embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) (V.stage tStage)
                        (ws₀, u₀) ((eSwap (Pm, qv)).1, (eSwap (Pm, qv)).2.2) *
                      rawLocalPrefixOp V m (Nat.le_of_lt ht)
                        (fun s : Fin m =>
                          P₀ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩)
                        ((eSwap (Pm, qv)).1, (eSwap (Pm, qv)).2.2) u_in
                  else 0) =
                if Pm = P' then
                  (embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) (V.stage tStage) *
                    rawLocalPrefixOp V m (Nat.le_of_lt ht)
                      (fun s : Fin m =>
                        P₀ ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩)) (ws₀, u₀) u_in
                else 0 := by
              intro Pm
              by_cases h : Pm = P'
              · subst h
                rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl), Matrix.mul_apply]
                refine Finset.sum_congr rfl fun qv _ => ?_
                exact ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, rfl, hP'_ok⟩)
              · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn)]
                exact Finset.sum_eq_zero fun qv _ =>
                  ite_eq_right_iff.mpr fun hn => False.elim (h hn.2.1)
            rw [Finset.sum_congr rfl fun Pm _ => hPsum Pm, Finset.sum_ite_eq' Finset.univ P']
            exact ite_eq_left_iff.mpr fun hn => False.elim (hn (Finset.mem_univ P'))
          · have hP'_bad : ¬ (∀ s : Fin q, m ≤ s.val → P' s = zeroQubits L) :=
              fun h => hgood (hP'_cond.mp h)
            have hsum0 : (∑ x : Bool × (AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q),
                if x.1 = true ∧ x.2.2.1 = P' ∧ (∀ s : Fin q, m ≤ s.val → P' s = zeroQubits L) then
                  embedLocalOp (Fin.castLEEmb (Nat.le_of_lt ht)) (V.stage tStage)
                      (ws₀, u₀) (x.2.1, x.2.2.2) *
                    rawLocalPrefixOp V m (Nat.le_of_lt ht)
                      (fun s : Fin m => P' ⟨s.val, Nat.lt_of_lt_of_le s.isLt (Nat.le_of_lt ht)⟩)
                      (x.2.1, x.2.2.2) u_in
                else 0) = 0 :=
              Finset.sum_eq_zero fun x _ =>
                ite_eq_right_iff.mpr fun hn => False.elim (hP'_bad hn.2.2)
            rw [hsum0]
            by_cases htail : ∀ s : Fin q, m + 1 ≤ s.val → P₀ s = zeroQubits L
            · have hws_ne : ws₀.1 ≠ P₀ s_m := fun h => hgood ⟨htail, h⟩
              rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, htail⟩)]
              symm
              conv_lhs => unfold rawLocalPrefixOp
              rw [Matrix.mul_assoc, idxProj_kron_mul_apply]
              exact ite_eq_right_iff.mpr fun h => False.elim (hws_ne h)
            · symm
              exact ite_eq_right_iff.mpr fun hn => False.elim (htail hn.2)
        · rw [ite_eq_right_iff.mpr fun hn => False.elim (hc hn.1)]
          refine Finset.sum_eq_zero fun p _ => ?_
          rcases p with ⟨cm, ⟨wsm, Pm, um⟩⟩
          rw [simLocAllEquiv_apply]
          by_cases hcm : cm = true
          · subst hcm
            rw [eval_simLocStageStep]
            simp [hc]
          · rw [ih (Nat.le_of_lt ht) cm wsm Pm um]
            simp [hcm]
  rw [hdecomp, evalTemplateCircuit_append, evalTemplateCircuit_singleton, Matrix.mul_apply,
    ← Equiv.sum_comp (simLocAllEquiv q w L)]
  by_cases hc : c = true
  · subst hc
    rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (by trivial))]
    have hcast_id : ∀ (ws₁ ws₂ : AdaptiveWorkspace L w) (u₁ u₂ : QubitBasis q),
        embedLocalOp (Fin.castLEEmb (Nat.lt_succ_iff.mp tLast.isLt)) (V.stage tLast)
          (ws₁, u₁) (ws₂, u₂) = V.stage ⟨q, Nat.lt_succ_self q⟩ (ws₁, u₁) (ws₂, u₂) := by
      intro ws₁ ws₂ u₁ u₂
      unfold embedLocalOp
      rw [Matrix.of_apply]
      have hvac : ∀ k : Fin q,
          (∀ a : Fin tLast.val, Fin.castLEEmb (Nat.lt_succ_iff.mp tLast.isLt) a ≠ k) →
            u₁ k = u₂ k :=
        fun k hk => False.elim (hk ⟨k.val, k.isLt⟩ (Fin.ext rfl))
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hvac)]
      rfl
    have hpt : ∀ p : Bool × (AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q),
        evalTemplateStep V
            (.ctrlStage tLast false ⟨0, by omega⟩ (simLocStageWires q w L tLast)
              (simLocStageWires_disj q w L tLast))
            (mkSimLocState true ws_out P u_out) (simLocAllEquiv q w L p) *
          evalTemplateCircuit V (finPrefixFlatMap stepFn q (le_refl q))
            (simLocAllEquiv q w L p)
            (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in) =
        if p.1 = true ∧ p.2.2.1 = P then
          V.stage ⟨q, Nat.lt_succ_self q⟩ (ws_out, u_out) (p.2.1, p.2.2.2) *
            rawLocalPrefixOp V q (le_refl q) P (p.2.1, p.2.2.2) u_in
        else 0 := by
      rintro ⟨cm, ⟨wsm, Pm, um⟩⟩
      rw [simLocAllEquiv_apply, hpre q (le_refl q) cm wsm Pm um]
      have hvac_q : ∀ s : Fin q, q ≤ s.val → Pm s = zeroQubits L :=
        fun s hs => False.elim (Nat.not_le_of_gt s.isLt hs)
      by_cases hcm : cm = true
      · subst hcm
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, hvac_q⟩)]
        rw [eval_simLocStageStep]
        by_cases hPP : P = Pm
        · subst hPP
          rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, rfl⟩),
            ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, rfl⟩), hcast_id]
        · have hPP' : Pm ≠ P := Ne.symm hPP
          simp [hPP, hPP']
      · simp [hcm]
    simp_rw [hpt]
    rw [Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : (∑ x : AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q,
        if false = true ∧ x.2.1 = P then
          V.stage ⟨q, Nat.lt_succ_self q⟩ (ws_out, u_out) (x.1, x.2.2) *
            rawLocalPrefixOp V q (le_refl q) P (x.1, x.2.2) u_in
        else 0) = 0 := Finset.sum_eq_zero fun _ _ => by simp
    rw [hfalse, add_zero, ← Equiv.sum_comp eSwap, Fintype.sum_prod_type]
    have hPsum : ∀ Pm : Fin q → QubitBasis L,
        (∑ qv : AdaptiveWorkspace L w × QubitBasis q,
          if true = true ∧ (eSwap (Pm, qv)).2.1 = P then
            V.stage ⟨q, Nat.lt_succ_self q⟩ (ws_out, u_out) ((eSwap (Pm, qv)).1, (eSwap (Pm, qv)).2.2) *
              rawLocalPrefixOp V q (le_refl q) P ((eSwap (Pm, qv)).1, (eSwap (Pm, qv)).2.2) u_in
          else 0) =
        if Pm = P then
          (V.stage ⟨q, Nat.lt_succ_self q⟩ * rawLocalPrefixOp V q (le_refl q) P) (ws_out, u_out) u_in
        else 0 := by
      intro Pm
      by_cases h : Pm = P
      · subst h
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl), Matrix.mul_apply]
        refine Finset.sum_congr rfl fun qv _ => ?_
        exact ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨by trivial, rfl⟩)
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn)]
        exact Finset.sum_eq_zero fun qv _ =>
          ite_eq_right_iff.mpr fun hn => False.elim (h hn.2)
    rw [Finset.sum_congr rfl fun Pm _ => hPsum Pm, Finset.sum_ite_eq' Finset.univ P]
    exact ite_eq_left_iff.mpr fun hn => False.elim (hn (Finset.mem_univ P))
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hc hn)]
    refine Finset.sum_eq_zero fun p _ => ?_
    rcases p with ⟨cm, ⟨wsm, Pm, um⟩⟩
    rw [simLocAllEquiv_apply]
    by_cases hcm : cm = true
    · subst hcm; rw [eval_simLocStageStep]; simp [hc]
    · rw [hpre q (le_refl q) cm wsm Pm um]; simp [hcm]

/-! ### `localDummyTrialCircuit` Amplitudes via Subsystem Isomorphism to `localPreStagesCircuit` -/

/-- The `q`-stage prefix subcircuit of `localCtrlPathSimCircuit` (without `finalStage`). -/
def localPreStagesCircuit (q w L : ℕ) :
    TemplateCircuit q L w (simActiveWidth q w L + 1) :=
  (List.finRange q).flatMap fun s =>
    let tStage : Fin (q + 1) := ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
    [.ctrlStage tStage false ⟨0, by omega⟩ (simLocStageWires q w L tStage)
      (simLocStageWires_disj q w L tStage)] ++ simLocCopyCircuit q w L s

theorem evalTemplateCircuit_localPreStagesCircuit {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (c : Bool) (ws_out : AdaptiveWorkspace L w) (P : Fin q → QubitBasis L)
    (u_out u_in : QubitBasis q) :
    evalTemplateCircuit V (localPreStagesCircuit q w L)
        (mkSimLocState c ws_out P u_out)
        (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in) =
      if c = true then
        rawLocalPrefixOp V q (le_refl q) P (ws_out, u_out) u_in
      else 0 := by
  let tLast : Fin (q + 1) := ⟨q, Nat.lt_succ_self q⟩
  let gLast : TemplateStep q L w (simActiveWidth q w L + 1) :=
    .ctrlStage tLast false ⟨0, by omega⟩ (simLocStageWires q w L tLast)
      (simLocStageWires_disj q w L tLast)
  have hfull : localCtrlPathSimCircuit q w L = localPreStagesCircuit q w L ++ [gLast] := rfl
  have hpre_ctrl : ∀ g ∈ localPreStagesCircuit q w L,
      stepControlledOnWire (⟨0, by omega⟩ : Fin (simActiveWidth q w L + 1)) g := by
    intro g hg
    exact stepControlledOnWire_localCtrlPathSim q w L g (by rw [hfull]; exact List.mem_append_left _ hg)
  by_cases hc : c = true
  · subst hc
    rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)]
    have hUq : (V.stage tLast)ᴴ * V.stage tLast = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (V.stage_unitary tLast)
    have hcast_id : ∀ (ws₁ ws₂ : AdaptiveWorkspace L w) (u₁ u₂ : QubitBasis q),
        embedLocalOp (Fin.castLEEmb (Nat.lt_succ_iff.mp tLast.isLt)) (V.stage tLast)
          (ws₁, u₁) (ws₂, u₂) = V.stage tLast (ws₁, u₁) (ws₂, u₂) := by
      intro ws₁ ws₂ u₁ u₂
      unfold embedLocalOp; rw [Matrix.of_apply]
      have hvac : ∀ k : Fin q,
          (∀ a : Fin tLast.val, Fin.castLEEmb (Nat.lt_succ_iff.mp tLast.isLt) a ≠ k) →
            u₁ k = u₂ k :=
        fun k hk => False.elim (hk ⟨k.val, k.isLt⟩ (Fin.ext rfl))
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn hvac)]; rfl
    have hrel : ∀ (ws₁ : AdaptiveWorkspace L w) (u₁ : QubitBasis q),
        (V.stage tLast * rawLocalPrefixOp V q (le_refl q) P) (ws₁, u₁) u_in =
          ∑ qv : AdaptiveWorkspace L w × QubitBasis q,
            V.stage tLast (ws₁, u₁) qv *
              evalTemplateCircuit V (localPreStagesCircuit q w L)
                (mkSimLocState true qv.1 P qv.2)
                (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in) := by
      intro ws₁ u₁
      have hlhs := evalTemplateCircuit_localCtrlPathSimCircuit_true V true ws₁ P u₁ u_in
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)] at hlhs
      have hf : (∑ x : AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q,
          evalTemplateStep V gLast (mkSimLocState true ws₁ P u₁)
              (simLocAllEquiv q w L (false, x)) *
            evalTemplateCircuit V (localPreStagesCircuit q w L)
              (simLocAllEquiv q w L (false, x))
              (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in)) = 0 := by
        refine Finset.sum_eq_zero fun x _ => ?_
        rw [simLocAllEquiv_apply, (evalTemplateCircuit_of_controlledOnWire V _ _ hpre_ctrl _ _).1
          (fun h => Bool.false_ne_true h)]
        ring
      let eSwap : ((Fin q → QubitBasis L) × (AdaptiveWorkspace L w × QubitBasis q)) ≃
          (AdaptiveWorkspace L w × (Fin q → QubitBasis L) × QubitBasis q) :=
        { toFun := fun p => (p.2.1, (p.1, p.2.2))
          invFun := fun q => (q.2.1, (q.1, q.2.2))
          left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
          right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
      have hsum_split :
          (evalTemplateStep V gLast * evalTemplateCircuit V (localPreStagesCircuit q w L))
              (mkSimLocState true ws₁ P u₁)
              (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in) =
            ∑ Pm : Fin q → QubitBasis L,
              ∑ qv : AdaptiveWorkspace L w × QubitBasis q,
                evalTemplateStep V gLast (mkSimLocState true ws₁ P u₁)
                    (simLocAllEquiv q w L (true, eSwap (Pm, qv))) *
                  evalTemplateCircuit V (localPreStagesCircuit q w L)
                    (simLocAllEquiv q w L (true, eSwap (Pm, qv)))
                    (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in) := by
        rw [Matrix.mul_apply, ← Equiv.sum_comp (simLocAllEquiv q w L),
          Fintype.sum_prod_type, Fintype.sum_bool, hf, add_zero,
          ← Equiv.sum_comp eSwap, Fintype.sum_prod_type]
      rw [← hlhs, hfull, evalTemplateCircuit_append, evalTemplateCircuit_singleton, hsum_split]
      have hPm : ∀ Pm : Fin q → QubitBasis L,
          (∑ qv : AdaptiveWorkspace L w × QubitBasis q,
            evalTemplateStep V gLast (mkSimLocState true ws₁ P u₁)
                (simLocAllEquiv q w L (true, eSwap (Pm, qv))) *
              evalTemplateCircuit V (localPreStagesCircuit q w L)
                (simLocAllEquiv q w L (true, eSwap (Pm, qv)))
                (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in)) =
          if Pm = P then
            ∑ qv : AdaptiveWorkspace L w × QubitBasis q,
              V.stage tLast (ws₁, u₁) qv *
                evalTemplateCircuit V (localPreStagesCircuit q w L)
                  (mkSimLocState true qv.1 P qv.2)
                  (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in)
          else 0 := by
        intro Pm
        by_cases h : Pm = P
        · subst h
          rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl)]
          refine Finset.sum_congr rfl fun ⟨wsm, um⟩ _ => ?_
          have heS : eSwap (Pm, (wsm, um)) = (wsm, (Pm, um)) := rfl
          rw [heS, simLocAllEquiv_apply, eval_simLocStageStep,
            ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨rfl, rfl⟩), hcast_id]
        · rw [ite_eq_right_iff.mpr fun hn => False.elim (h hn)]
          refine Finset.sum_eq_zero fun ⟨wsm, um⟩ _ => ?_
          have heS : eSwap (Pm, (wsm, um)) = (wsm, (Pm, um)) := rfl
          rw [heS, simLocAllEquiv_apply, eval_simLocStageStep,
            ite_eq_right_iff.mpr fun hn => False.elim (h hn.2.symm), zero_mul]
      rw [Finset.sum_congr rfl fun Pm _ => hPm Pm, Finset.sum_ite_eq' Finset.univ P]
      exact ite_eq_left_iff.mpr fun hn => False.elim (hn (Finset.mem_univ P))
    let vecL : AdaptiveWorkspace L w × QubitBasis q → ℂ :=
      fun qv => rawLocalPrefixOp V q (le_refl q) P qv u_in
    let vecR : AdaptiveWorkspace L w × QubitBasis q → ℂ :=
      fun qv => evalTemplateCircuit V (localPreStagesCircuit q w L)
        (mkSimLocState true qv.1 P qv.2)
        (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) u_in)
    have hmulVec : V.stage tLast *ᵥ vecL = V.stage tLast *ᵥ vecR := by
      ext ⟨ws₁, u₁⟩
      simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, vecL, vecR] using hrel ws₁ u₁
    have heq_vec : vecL = vecR := by
      calc
        vecL = ((V.stage tLast)ᴴ * V.stage tLast) *ᵥ vecL := by rw [hUq, Matrix.one_mulVec]
        _ = (V.stage tLast)ᴴ *ᵥ (V.stage tLast *ᵥ vecL) := by rw [← Matrix.mulVec_mulVec]
        _ = (V.stage tLast)ᴴ *ᵥ (V.stage tLast *ᵥ vecR) := by rw [hmulVec]
        _ = ((V.stage tLast)ᴴ * V.stage tLast) *ᵥ vecR := by rw [Matrix.mulVec_mulVec]
        _ = vecR := by rw [hUq, Matrix.one_mulVec]
    exact (congrFun heq_vec (ws_out, u_out)).symm
  · rw [ite_eq_right_iff.mpr fun hn => False.elim (hc hn)]
    have hcf : c = false := Bool.eq_false_iff.mpr hc
    subst hcf
    exact (evalTemplateCircuit_of_controlledOnWire V _ _ hpre_ctrl _ _).1
      (fun h => Bool.false_ne_true h)

/-- Structured state constructor on `dummyTrialWidth q w L + 1` wires. -/
def mkDummyLocState {q w L : ℕ} (c : Bool) (P : Fin q → QubitBasis L)
    (ws : AdaptiveWorkspace L w) (u_sys u_env : QubitBasis q) :
    QubitBasis (dummyTrialWidth q w L + 1) :=
  consWireEquiv (dummyTrialWidth q w L) (c, encodeDummyWires (P, (ws, (u_sys, u_env))))

@[simp]
lemma mkDummyLocState_zero {q w L : ℕ} (c : Bool) (P : Fin q → QubitBasis L)
    (ws : AdaptiveWorkspace L w) (u_sys u_env : QubitBasis q) :
    mkDummyLocState c P ws u_sys u_env ⟨0, by omega⟩ = c := rfl

@[simp]
lemma mkDummyLocState_succ {q w L : ℕ} (c : Bool) (P : Fin q → QubitBasis L)
    (ws : AdaptiveWorkspace L w) (u_sys u_env : QubitBasis q)
    (k : Fin (dummyTrialWidth q w L)) :
    mkDummyLocState c P ws u_sys u_env ⟨k.val + 1, by omega⟩ =
      encodeDummyWires (P, (ws, (u_sys, u_env))) k := rfl

/-- Bijection between structured dummy-trial states with control wire `0` and
`QubitBasis (dummyTrialWidth q w L + 1)`. -/
def dummyLocAllEquiv (q w L : ℕ) :
    (Bool × ((Fin q → QubitBasis L) × AdaptiveWorkspace L w × QubitBasis q × QubitBasis q)) ≃
      QubitBasis (dummyTrialWidth q w L + 1) :=
  ((Equiv.refl Bool).prodCongr (dummyWiresEquiv q w L)).trans
    (consWireEquiv (dummyTrialWidth q w L))

@[simp]
lemma dummyLocAllEquiv_apply {q w L : ℕ} (c : Bool) (P : Fin q → QubitBasis L)
    (ws : AdaptiveWorkspace L w) (u_sys u_env : QubitBasis q) :
    dummyLocAllEquiv q w L (c, (P, (ws, (u_sys, u_env)))) =
      mkDummyLocState c P ws u_sys u_env := rfl

lemma mkDummyLocState_zero_all {q w L : ℕ} (c : Bool) :
    mkDummyLocState c (fun _ => zeroQubits L) (initAdaptiveWorkspace L w)
      (zeroQubits q) (zeroQubits q) =
      consWireEquiv (dummyTrialWidth q w L) (c, zeroQubits (dummyTrialWidth q w L)) := by
  unfold mkDummyLocState
  congr 2
  funext idx
  dsimp [encodeDummyWires, zeroQubits, initAdaptiveWorkspace]
  split_ifs <;> rfl

/-- Pure natural-number wire map underlying `embSimIntoDummy`. -/
def embSimIntoDummyVal (q w L i : ℕ) : ℕ :=
  if i = 0 then 0
  else
    let u := i - 1
    if u < L + 1 + w then (q * L + u) + 1
    else if u < (L + 1 + w) + q * L then (u - (L + 1 + w)) + 1
    else (q * L + (L + 1 + w) + (u - ((L + 1 + w) + q * L))) + 1

lemma embSimIntoDummyVal_lt {q w L i : ℕ} (hi : i < simActiveWidth q w L + 1) :
    embSimIntoDummyVal q w L i < dummyTrialWidth q w L + 1 := by
  unfold embSimIntoDummyVal dummyTrialWidth
  unfold simActiveWidth at hi
  dsimp only
  split_ifs <;> omega

/-- Embedding of `simActiveWidth q w L + 1` into `dummyTrialWidth q w L + 1` (mapping `0 ↦ 0`,
`simWS ↦ dummyWS`, `simHist ↦ dummyPath`, `activePf ↦ bellSys`, with complement `bellEnv`). -/
def embSimIntoDummy (q w L : ℕ) :
    Fin (simActiveWidth q w L + 1) ↪ Fin (dummyTrialWidth q w L + 1) where
  toFun i := ⟨embSimIntoDummyVal q w L i.val, embSimIntoDummyVal_lt i.isLt⟩
  inj' a b hab := by
    have hv : embSimIntoDummyVal q w L a.val = embSimIntoDummyVal q w L b.val :=
      congrArg Fin.val hab
    have ha_lt := a.isLt; have hb_lt := b.isLt
    unfold simActiveWidth at ha_lt hb_lt
    unfold embSimIntoDummyVal at hv
    dsimp only at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

private lemma mergeWires_embSimIntoDummy {q w L : ℕ}
    (c : Bool) (ws : AdaptiveWorkspace L w) (P : Fin q → QubitBasis L)
    (u_sys : QubitBasis q) (v_env : ComplWires (embSimIntoDummy q w L) → Bool) :
    let u_env : QubitBasis q := fun s =>
      v_env ⟨⟨(q * L + (L + 1 + w) + q + s.val) + 1, by unfold dummyTrialWidth; omega⟩, by
        intro a ha
        have hv : embSimIntoDummyVal q w L a.val = (q * L + (L + 1 + w) + q + s.val) + 1 :=
          congrArg Fin.val ha
        have ha_lt := a.isLt; unfold simActiveWidth at ha_lt
        unfold embSimIntoDummyVal at hv; dsimp only at hv
        split_ifs at hv <;> omega⟩
    mergeWires (embSimIntoDummy q w L) (mkSimLocState c ws P u_sys) v_env =
      mkDummyLocState c P ws u_sys u_env := by
  intro u_env
  funext j
  by_cases hj0 : j.val = 0
  · have hjeq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hjeq]
    have hemb0 : embSimIntoDummy q w L ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
    rw [← hemb0, mergeWires_wires, hemb0, mkSimLocState_zero, mkDummyLocState_zero]
  · let dk : Fin (dummyTrialWidth q w L) := ⟨j.val - 1, by omega⟩
    have hjeq : j = ⟨dk.val + 1, by omega⟩ := Fin.ext (by dsimp [dk]; omega)
    rw [hjeq, mkDummyLocState_succ]
    by_cases h1 : dk.val < q * L
    · let ak : Fin (simActiveWidth q w L) :=
        ⟨(L + 1 + w) + dk.val, by unfold simActiveWidth; omega⟩
      have ha_eq : embSimIntoDummy q w L ⟨ak.val + 1, by omega⟩ = ⟨dk.val + 1, by omega⟩ := by
        apply Fin.ext
        change embSimIntoDummyVal q w L (ak.val + 1) = dk.val + 1
        dsimp [ak]; unfold embSimIntoDummyVal; dsimp only
        split_ifs <;> omega
      rw [← ha_eq, mergeWires_wires, mkSimLocState_succ]
      dsimp [ak, encodeSimActiveWires, encodeDummyWires]
      have hn1 : ¬ ((L + 1 + w) + dk.val < L + 1 + w) := by omega
      have hn2 : (L + 1 + w) + dk.val < (L + 1 + w) + q * L := by omega
      have hsub : (L + 1 + w) + dk.val - (L + 1 + w) = dk.val := by omega
      simp only [hn1, hn2, h1, ↓reduceDIte]
      have hL : 0 < L := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h1
      congr 1 <;> exact Fin.ext (by dsimp; rw [hsub])
    · by_cases h2 : dk.val < q * L + (L + 1 + w)
      · let ak : Fin (simActiveWidth q w L) :=
          ⟨dk.val - q * L, by unfold simActiveWidth; omega⟩
        have ha_eq : embSimIntoDummy q w L ⟨ak.val + 1, by omega⟩ = ⟨dk.val + 1, by omega⟩ := by
          apply Fin.ext
          change embSimIntoDummyVal q w L (ak.val + 1) = dk.val + 1
          dsimp [ak]; unfold embSimIntoDummyVal; dsimp only
          split_ifs <;> omega
        rw [← ha_eq, mergeWires_wires, mkSimLocState_succ]
        dsimp [ak, encodeSimActiveWires, encodeDummyWires]
        have hn1 : dk.val - q * L < L + 1 + w := by omega
        simp only [hn1, h1, h2, ↓reduceDIte]
      · by_cases h3 : dk.val < q * L + (L + 1 + w) + q
        · let ak : Fin (simActiveWidth q w L) :=
            ⟨(L + 1 + w) + q * L + (dk.val - (q * L + (L + 1 + w))), by
              unfold simActiveWidth; omega⟩
          have ha_eq : embSimIntoDummy q w L ⟨ak.val + 1, by omega⟩ = ⟨dk.val + 1, by omega⟩ := by
            apply Fin.ext
            change embSimIntoDummyVal q w L (ak.val + 1) = dk.val + 1
            dsimp [ak]; unfold embSimIntoDummyVal; dsimp only
            split_ifs <;> omega
          rw [← ha_eq, mergeWires_wires, mkSimLocState_succ]
          dsimp [ak, encodeSimActiveWires, encodeDummyWires]
          have hn1 : ¬ ((L + 1 + w) + q * L + (dk.val - (q * L + (L + 1 + w))) < L + 1 + w) := by omega
          have hn2 : ¬ ((L + 1 + w) + q * L + (dk.val - (q * L + (L + 1 + w))) <
              (L + 1 + w) + q * L) := by omega
          simp only [hn1, hn2, h1, h2, h3, ↓reduceDIte]
          congr 1; exact Fin.ext (by dsimp; omega)
        · have hnot : ∀ a : Fin (simActiveWidth q w L + 1),
              embSimIntoDummy q w L a ≠ ⟨dk.val + 1, by omega⟩ := by
            intro a ha
            have hv : embSimIntoDummyVal q w L a.val = dk.val + 1 := congrArg Fin.val ha
            have ha_lt := a.isLt; unfold simActiveWidth at ha_lt
            unfold embSimIntoDummyVal at hv; dsimp only at hv
            split_ifs at hv <;> omega
          let jc : ComplWires (embSimIntoDummy q w L) := ⟨⟨dk.val + 1, by omega⟩, hnot⟩
          change mergeWires (embSimIntoDummy q w L) _ v_env jc.1 = _
          rw [mergeWires_compl]
          dsimp [encodeDummyWires, u_env]
          simp only [h1, h2, h3, ↓reduceDIte]
          congr 1
          exact Subtype.ext (Fin.ext (by dsimp [jc]; omega))

/-- Bell-pair preparation half of `localDummyTrialCircuit`. -/
def localBellPrepCircuit (q w L : ℕ) :
    TemplateCircuit q L w (dummyTrialWidth q w L + 1) :=
  (List.finRange q).flatMap fun s =>
    let sysW : Fin (dummyTrialWidth q w L + 1) :=
      ⟨(q * L + (L + 1 + w) + s.val) + 1, by unfold dummyTrialWidth; omega⟩
    let envW : Fin (dummyTrialWidth q w L + 1) :=
      ⟨(q * L + (L + 1 + w) + q + s.val) + 1, by unfold dummyTrialWidth; omega⟩
    [.hadamard sysW,
     .cnot sysW envW (fun h => by
       have hv := congrArg Fin.val h
       change (q * L + (L + 1 + w) + s.val) + 1 = (q * L + (L + 1 + w) + q + s.val) + 1 at hv
       omega)]

def dummyStageWireVal (q w L idx : ℕ) : ℕ :=
  if idx < L + 1 + w then (q * L + idx) + 1
  else (q * L + (L + 1 + w) + (idx - (L + 1 + w))) + 1

lemma dummyStageWireVal_lt {q w L s idx : ℕ} (hs : s < q) (hidx : idx < L + 1 + w + s) :
    dummyStageWireVal q w L idx < dummyTrialWidth q w L + 1 := by
  unfold dummyStageWireVal dummyTrialWidth
  split_ifs <;> omega

def dummyStageWires (q w L : ℕ) (s : Fin q) :
    Fin (L + 1 + w + s.val) ↪ Fin (dummyTrialWidth q w L + 1) where
  toFun idx := ⟨dummyStageWireVal q w L idx.val, dummyStageWireVal_lt s.isLt idx.isLt⟩
  inj' i₁ i₂ h := by
    have hv : dummyStageWireVal q w L i₁.val = dummyStageWireVal q w L i₂.val :=
      congrArg Fin.val h
    unfold dummyStageWireVal at hv
    split_ifs at hv <;> exact Fin.ext (by omega)

lemma dummyStageWires_disj (q w L : ℕ) (s : Fin q)
    (idx : Fin (L + 1 + w + s.val)) :
    dummyStageWires q w L s idx ≠ ⟨0, by omega⟩ := by
  intro h
  have hv : dummyStageWireVal q w L idx.val = 0 := congrArg Fin.val h
  by_cases h1 : idx.val < L + 1 + w <;> simp [dummyStageWireVal, h1] at hv

/-- Stage-execution half of `localDummyTrialCircuit`. -/
def localDummyStagesCircuit (q w L : ℕ) :
    TemplateCircuit q L w (dummyTrialWidth q w L + 1) :=
  let oneLoc : Fin (dummyTrialWidth q w L + 1) := ⟨0, by omega⟩
  (List.finRange q).flatMap fun s =>
    let tStage : Fin (q + 1) := ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩
    [.ctrlStage tStage false oneLoc (dummyStageWires q w L s) (dummyStageWires_disj q w L s)] ++
      ((List.finRange L).map fun bit =>
        let wsBit : Fin (dummyTrialWidth q w L + 1) :=
          ⟨(q * L + bit.val) + 1, by unfold dummyTrialWidth; omega⟩
        let pathBit : Fin (dummyTrialWidth q w L + 1) :=
          ⟨(s.val * L + bit.val) + 1, by
            have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega⟩
        .cnot wsBit pathBit (fun h => by
          have hv := congrArg Fin.val h
          have hlt := pairIdx_lt s.isLt bit.isLt
          change (q * L + bit.val) + 1 = (s.val * L + bit.val) + 1 at hv; omega))

private lemma forall₂_append_aux {α : Type} {R : α → α → Prop} {l₁ l₂ r₁ r₂ : List α}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hg _ ih => exact List.Forall₂.cons hg ih

private lemma forall₂_flatMap_aux {ι α : Type} (l : List ι) (f₁ f₂ : ι → List α)
    {R : α → α → Prop} (h : ∀ i ∈ l, List.Forall₂ R (f₁ i) (f₂ i)) :
    List.Forall₂ R (l.flatMap f₁) (l.flatMap f₂) := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons i rest ih =>
      exact forall₂_append_aux (h i List.mem_cons_self)
        (ih fun j hj => h j (List.mem_cons_of_mem _ hj))

private lemma eval_localDummyStages_eq_mapPreStages_on_true {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (x y : QubitBasis (dummyTrialWidth q w L + 1)) (hy : y ⟨0, by omega⟩ = true) :
    evalTemplateCircuit V (localDummyStagesCircuit q w L) x y =
      evalTemplateCircuit V
        (mapTemplateCircuit (embSimIntoDummy q w L) (localPreStagesCircuit q w L)) x y := by
  have hstep_pair :
      ∀ (C₁ C₂ : TemplateCircuit q L w (dummyTrialWidth q w L + 1)),
        List.Forall₂
          (fun g₁ g₂ =>
            ∀ a b : QubitBasis (dummyTrialWidth q w L + 1),
              (a ⟨0, by omega⟩ ≠ b ⟨0, by omega⟩ →
                evalTemplateStep V g₁ a b = 0 ∧ evalTemplateStep V g₂ a b = 0) ∧
              (b ⟨0, by omega⟩ = true → evalTemplateStep V g₁ a b = evalTemplateStep V g₂ a b))
          C₁ C₂ →
        ∀ a b : QubitBasis (dummyTrialWidth q w L + 1),
          (a ⟨0, by omega⟩ ≠ b ⟨0, by omega⟩ →
            evalTemplateCircuit V C₁ a b = 0 ∧ evalTemplateCircuit V C₂ a b = 0) ∧
          (b ⟨0, by omega⟩ = true →
            evalTemplateCircuit V C₁ a b = evalTemplateCircuit V C₂ a b) := by
    intro C₁ C₂ hrel
    induction hrel with
    | nil =>
        intro a b
        simp only [evalTemplateCircuit_nil, Matrix.one_apply]
        refine ⟨fun hne => ⟨ite_eq_right_iff.mpr fun h => False.elim (hne (congrFun h _)),
                            ite_eq_right_iff.mpr fun h => False.elim (hne (congrFun h _))⟩,
                fun _ => trivial⟩
    | @cons g₁ g₂ r₁ r₂ hg hr ih =>
        intro a b
        have hs₁ : g₁ :: r₁ = [g₁] ++ r₁ := rfl
        have hs₂ : g₂ :: r₂ = [g₂] ++ r₂ := rfl
        rw [hs₁, hs₂, evalTemplateCircuit_append, evalTemplateCircuit_append,
          evalTemplateCircuit_singleton, evalTemplateCircuit_singleton]
        refine ⟨?_, ?_⟩
        · intro hne
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine ⟨Finset.sum_eq_zero fun z _ => ?_, Finset.sum_eq_zero fun z _ => ?_⟩
          · by_cases hzb : z ⟨0, by omega⟩ = b ⟨0, by omega⟩
            · rw [(ih a z).1 (fun h => hne (h.trans hzb)) |>.1, zero_mul]
            · rw [(hg z b).1 hzb |>.1, mul_zero]
          · by_cases hzb : z ⟨0, by omega⟩ = b ⟨0, by omega⟩
            · rw [(ih a z).1 (fun h => hne (h.trans hzb)) |>.2, zero_mul]
            · rw [(hg z b).1 hzb |>.2, mul_zero]
        · intro hb
          rw [Matrix.mul_apply, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hzb : z ⟨0, by omega⟩ = true
          · rw [(ih a z).2 hzb, (hg z b).2 hb]
          · have hne : z ⟨0, by omega⟩ ≠ b ⟨0, by omega⟩ := by rw [hb]; exact hzb
            rw [(hg z b).1 hne |>.1, (hg z b).1 hne |>.2, mul_zero, mul_zero]
  unfold localDummyStagesCircuit localPreStagesCircuit mapTemplateCircuit
  rw [List.map_flatMap]
  refine (hstep_pair _ _ (forall₂_flatMap_aux _ _ _ fun s _ => ?_) x y).2 hy
  rw [List.map_append, List.map_cons, List.map_nil]
  refine forall₂_append_aux (List.Forall₂.cons ?_ List.Forall₂.nil) ?_
  · have hge :
        mapTemplateStep (embSimIntoDummy q w L)
          (.ctrlStage ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ false ⟨0, by omega⟩
            (simLocStageWires q w L ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩)
            (simLocStageWires_disj q w L ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩)) =
        .ctrlStage ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ false ⟨0, by omega⟩
          (dummyStageWires q w L s) (dummyStageWires_disj q w L s) := by
      dsimp [mapTemplateStep]
      refine templateStep_ctrlStage_eq _ _ rfl fun idx => ?_
      dsimp [Function.Embedding.trans, dummyStageWires]
      by_cases hk : idx.val < L + 1 + w
      · rw [simLocStageWires_lt _ idx hk]
        apply Fin.ext
        change embSimIntoDummyVal q w L (idx.val + 1) = dummyStageWireVal q w L idx.val
        unfold embSimIntoDummyVal dummyStageWireVal; dsimp only; split_ifs <;> omega
      · rw [simLocStageWires_ge _ idx hk]
        apply Fin.ext
        change embSimIntoDummyVal q w L (((L + 1 + w) + q * L + (idx.val - (L + 1 + w))) + 1) =
          dummyStageWireVal q w L idx.val
        have hi := idx.isLt
        unfold embSimIntoDummyVal dummyStageWireVal; dsimp only; split_ifs <;> omega
    rw [hge]
    intro a b
    refine ⟨fun hne => ?_, fun _ => rfl⟩
    let gStage : TemplateStep q L w (dummyTrialWidth q w L + 1) :=
      .ctrlStage ⟨s.val, Nat.lt_succ_of_lt s.isLt⟩ false ⟨0, by omega⟩
        (dummyStageWires q w L s) (dummyStageWires_disj q w L s)
    have h0 : evalTemplateStep V gStage a b = 0 :=
      (evalTemplateStep_of_controlledOnWire V (c := ⟨0, by omega⟩) (g := gStage) rfl a b).1 hne
    exact ⟨h0, h0⟩
  · unfold simLocCopyCircuit
    rw [List.map_map]
    clear hstep_pair
    suffices hmap : ∀ l : List (Fin L),
        List.Forall₂
          (fun g₁ g₂ =>
            ∀ a b : QubitBasis (dummyTrialWidth q w L + 1),
              (a ⟨0, by omega⟩ ≠ b ⟨0, by omega⟩ →
                evalTemplateStep V g₁ a b = 0 ∧ evalTemplateStep V g₂ a b = 0) ∧
              (b ⟨0, by omega⟩ = true → evalTemplateStep V g₁ a b = evalTemplateStep V g₂ a b))
          (l.map fun bit =>
            let wsBit : Fin (dummyTrialWidth q w L + 1) :=
              ⟨(q * L + bit.val) + 1, by unfold dummyTrialWidth; omega⟩
            let pathBit : Fin (dummyTrialWidth q w L + 1) :=
              ⟨(s.val * L + bit.val) + 1, by
                have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega⟩
            TemplateStep.cnot wsBit pathBit (fun h => by
              have hv := congrArg Fin.val h
              have hlt := pairIdx_lt s.isLt bit.isLt
              change (q * L + bit.val) + 1 = (s.val * L + bit.val) + 1 at hv; omega))
          (l.map (mapTemplateStep (embSimIntoDummy q w L) ∘ fun bit =>
            let wsBit : Fin (simActiveWidth q w L + 1) :=
              ⟨bit.val + 1, by unfold simActiveWidth; omega⟩
            let histBit : Fin (simActiveWidth q w L + 1) :=
              ⟨((L + 1 + w) + (s.val * L + bit.val)) + 1, by
                have := pairIdx_lt s.isLt bit.isLt; unfold simActiveWidth; omega⟩
            TemplateStep.toffoli ⟨0, by omega⟩ wsBit histBit
              (fun h => by have hv := congrArg Fin.val h; change 0 = bit.val + 1 at hv; omega)
              (fun h => by
                have hv := congrArg Fin.val h
                change 0 = ((L + 1 + w) + (s.val * L + bit.val)) + 1 at hv; omega)
              (fun h => by
                have hv := congrArg Fin.val h
                change bit.val + 1 = ((L + 1 + w) + (s.val * L + bit.val)) + 1 at hv; omega))) from
      hmap (List.finRange L)
    intro l
    induction l with
    | nil => exact List.Forall₂.nil
    | cons bit rest ih =>
        refine List.Forall₂.cons ?_ ih
        intro a b
        have hws_map : embSimIntoDummy q w L ⟨bit.val + 1, by unfold simActiveWidth; omega⟩ =
            ⟨(q * L + bit.val) + 1, by unfold dummyTrialWidth; omega⟩ := by
          apply Fin.ext
          change embSimIntoDummyVal q w L (bit.val + 1) = (q * L + bit.val) + 1
          have hbL := bit.isLt
          unfold embSimIntoDummyVal; dsimp only; split_ifs <;> omega
        have hpath_map : embSimIntoDummy q w L
            ⟨((L + 1 + w) + (s.val * L + bit.val)) + 1, by
              have := pairIdx_lt s.isLt bit.isLt; unfold simActiveWidth; omega⟩ =
            ⟨(s.val * L + bit.val) + 1, by
              have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega⟩ := by
          apply Fin.ext
          change embSimIntoDummyVal q w L (((L + 1 + w) + (s.val * L + bit.val)) + 1) =
            (s.val * L + bit.val) + 1
          have hlt := pairIdx_lt s.isLt bit.isLt
          unfold embSimIntoDummyVal; dsimp only; split_ifs <;> omega
        have hc0_map : embSimIntoDummy q w L ⟨0, by omega⟩ = ⟨0, by omega⟩ := rfl
        dsimp only [Function.comp_apply, mapTemplateStep]
        simp only [evalTemplateStep, Matrix.of_apply, hc0_map, hws_map, hpath_map]
        refine ⟨?_, ?_⟩
        · intro hne
          have h0_ne : (⟨(s.val * L + bit.val) + 1,
              by have := pairIdx_lt s.isLt bit.isLt; unfold dummyTrialWidth; omega⟩ :
              Fin (dummyTrialWidth q w L + 1)) ≠ ⟨0, by omega⟩ := by
            intro h; have hv := congrArg Fin.val h
            change (s.val * L + bit.val) + 1 = 0 at hv; omega
          refine ⟨ite_eq_right_iff.mpr fun heq => ?_, ite_eq_right_iff.mpr fun heq => ?_⟩
          · have hc := congrFun heq ⟨0, by omega⟩
            simp only [updateWire, h0_ne.symm, ↓reduceIte] at hc
            exact False.elim (hne hc)
          · have hc := congrFun heq ⟨0, by omega⟩
            simp only [updateWire, h0_ne.symm, ↓reduceIte] at hc
            exact False.elim (hne hc)
        · intro hb
          rw [hb, Bool.true_and]

private lemma eval_localBellPrepCircuit {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (c : Bool) (P : Fin q → QubitBasis L) (ws : AdaptiveWorkspace L w)
    (u_sys u_env : QubitBasis q) :
    evalTemplateCircuit V (localBellPrepCircuit q w L)
        (mkDummyLocState c P ws u_sys u_env)
        (mkDummyLocState true (fun _ => zeroQubits L) (initAdaptiveWorkspace L w)
          (zeroQubits q) (zeroQubits q)) =
      if c = true ∧ P = (fun _ => zeroQubits L) ∧ ws = initAdaptiveWorkspace L w ∧
          u_sys = u_env then
        (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q)
      else 0 := by
  let pairStep (s : Fin q) : TemplateCircuit q L w (dummyTrialWidth q w L + 1) :=
    let sysW : Fin (dummyTrialWidth q w L + 1) :=
      ⟨(q * L + (L + 1 + w) + s.val) + 1, by unfold dummyTrialWidth; omega⟩
    let envW : Fin (dummyTrialWidth q w L + 1) :=
      ⟨(q * L + (L + 1 + w) + q + s.val) + 1, by unfold dummyTrialWidth; omega⟩
    [.hadamard sysW,
     .cnot sysW envW (fun h => by
       have hv := congrArg Fin.val h
       change (q * L + (L + 1 + w) + s.val) + 1 = (q * L + (L + 1 + w) + q + s.val) + 1 at hv
       omega)]
  have hbell_eq : localBellPrepCircuit q w L = finPrefixFlatMap pairStep q (le_refl q) :=
    finRange_flatMap_eq_finPrefixFlatMap pairStep
  have mkDummy_inj : ∀ {c₁ c₂ P₁ P₂ ws₁ ws₂ us₁ us₂ ue₁ ue₂},
      mkDummyLocState (q := q) (w := w) (L := L) c₁ P₁ ws₁ us₁ ue₁ =
        mkDummyLocState c₂ P₂ ws₂ us₂ ue₂ ↔
      c₁ = c₂ ∧ P₁ = P₂ ∧ ws₁ = ws₂ ∧ us₁ = us₂ ∧ ue₁ = ue₂ := by
    intro c₁ c₂ P₁ P₂ ws₁ ws₂ us₁ us₂ ue₁ ue₂
    constructor
    · intro h
      have h1 := (dummyLocAllEquiv q w L).injective
        (show dummyLocAllEquiv q w L (c₁, (P₁, (ws₁, (us₁, ue₁)))) =
          dummyLocAllEquiv q w L (c₂, (P₂, (ws₂, (us₂, ue₂)))) from h)
      exact ⟨congrArg Prod.fst h1,
        congrArg (fun x => x.2.1) h1,
        congrArg (fun x => x.2.2.1) h1,
        congrArg (fun x => x.2.2.2.1) h1,
        congrArg (fun x => x.2.2.2.2) h1⟩
    · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩; rfl
  suffices hind : ∀ (t : ℕ) (ht : t ≤ q) (c₀ : Bool) (P₀ : Fin q → QubitBasis L)
      (ws₀ : AdaptiveWorkspace L w) (us₀ ue₀ : QubitBasis q),
      evalTemplateCircuit V (finPrefixFlatMap pairStep t ht)
          (mkDummyLocState c₀ P₀ ws₀ us₀ ue₀)
          (mkDummyLocState true (fun _ => zeroQubits L) (initAdaptiveWorkspace L w)
            (zeroQubits q) (zeroQubits q)) =
        if c₀ = true ∧ P₀ = (fun _ => zeroQubits L) ∧ ws₀ = initAdaptiveWorkspace L w ∧
            (∀ s : Fin q, s.val < t → us₀ s = ue₀ s) ∧
            (∀ s : Fin q, t ≤ s.val → us₀ s = false ∧ ue₀ s = false) then
          (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ t)
        else 0 by
    rw [hbell_eq, hind q (le_refl q)]
    have heq_iff :
        ((∀ s : Fin q, s.val < q → u_sys s = u_env s) ∧
          (∀ s : Fin q, q ≤ s.val → u_sys s = false ∧ u_env s = false)) ↔
        u_sys = u_env := by
      constructor
      · rintro ⟨h1, _⟩; funext s; exact h1 s s.isLt
      · rintro rfl; exact ⟨fun _ _ => rfl, fun s hs => False.elim (Nat.not_le_of_gt s.isLt hs)⟩
    simp only [heq_iff]
  intro t
  induction t with
  | zero =>
      intro ht c₀ P₀ ws₀ us₀ ue₀
      simp only [finPrefixFlatMap, evalTemplateCircuit_nil, Matrix.one_apply, mkDummy_inj, pow_zero]
      have hz_iff :
          (us₀ = zeroQubits q ∧ ue₀ = zeroQubits q) ↔
            ((∀ s : Fin q, s.val < 0 → us₀ s = ue₀ s) ∧
             (∀ s : Fin q, 0 ≤ s.val → us₀ s = false ∧ ue₀ s = false)) := by
        constructor
        · rintro ⟨rfl, rfl⟩
          exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => ⟨rfl, rfl⟩⟩
        · rintro ⟨_, h⟩
          exact ⟨funext fun s => (h s (Nat.zero_le _)).1, funext fun s => (h s (Nat.zero_le _)).2⟩
      simp only [hz_iff]
  | succ m ih =>
      intro ht c₀ P₀ ws₀ us₀ ue₀
      let s_m : Fin q := ⟨m, ht⟩
      let sysW : Fin (dummyTrialWidth q w L + 1) :=
        ⟨(q * L + (L + 1 + w) + m) + 1, by unfold dummyTrialWidth; omega⟩
      let envW : Fin (dummyTrialWidth q w L + 1) :=
        ⟨(q * L + (L + 1 + w) + q + m) + 1, by unfold dummyTrialWidth; omega⟩
      have hne_se : sysW ≠ envW := fun h => by
        have hv := congrArg Fin.val h
        change (q * L + (L + 1 + w) + m) + 1 = (q * L + (L + 1 + w) + q + m) + 1 at hv; omega
      let cnotC : TemplateCircuit q L w (dummyTrialWidth q w L + 1) :=
        [.cnot sysW envW hne_se]
      have hstep_eq : finPrefixFlatMap pairStep (m + 1) ht =
          (finPrefixFlatMap pairStep m (Nat.le_of_lt ht) ++ [.hadamard sysW]) ++ cnotC := by
        simp [finPrefixFlatMap, pairStep, List.append_assoc, sysW, envW, cnotC]
      rw [hstep_eq, evalTemplateCircuit_append]
      have hcls_cnot : IsClassicalCircuit cnotC :=
        fun g hg => by simp only [cnotC, List.mem_singleton] at hg; subst hg; rfl
      have hinv_cnot : ∀ z : QubitBasis (dummyTrialWidth q w L + 1),
          runClassicalCircuit cnotC (runClassicalCircuit cnotC z) = z :=
        fun z => runClassicalStep_invol (.cnot sysW envW hne_se :
          TemplateStep q L w (dummyTrialWidth q w L + 1)) z
      rw [classical_invol_mul_apply V hcls_cnot hinv_cnot]
      have hrun_cnot :
          runClassicalCircuit cnotC
            (mkDummyLocState c₀ P₀ ws₀ us₀ ue₀) =
          mkDummyLocState c₀ P₀ ws₀ us₀ (updateWire ue₀ s_m (xor (us₀ s_m) (ue₀ s_m))) := by
        change updateWire (mkDummyLocState c₀ P₀ ws₀ us₀ ue₀) envW
            (xor (mkDummyLocState c₀ P₀ ws₀ us₀ ue₀ sysW)
              (mkDummyLocState c₀ P₀ ws₀ us₀ ue₀ envW)) = _
        have hsys_val : mkDummyLocState c₀ P₀ ws₀ us₀ ue₀ sysW = us₀ s_m :=
          congrFun (congrArg (fun x => x.2.2.1)
            ((dummyWiresEquiv q w L).left_inv (P₀, (ws₀, (us₀, ue₀))))) s_m
        have henv_val : mkDummyLocState c₀ P₀ ws₀ us₀ ue₀ envW = ue₀ s_m :=
          congrFun (congrArg (fun x => x.2.2.2)
            ((dummyWiresEquiv q w L).left_inv (P₀, (ws₀, (us₀, ue₀))))) s_m
        rw [hsys_val, henv_val]
        funext idx
        by_cases hidx : idx = envW
        · subst hidx
          simp only [updateWire, ↓reduceIte]
          have h2 : mkDummyLocState c₀ P₀ ws₀ us₀
              (updateWire ue₀ s_m (xor (us₀ s_m) (ue₀ s_m))) envW =
              updateWire ue₀ s_m (xor (us₀ s_m) (ue₀ s_m)) s_m :=
            congrFun (congrArg (fun x => x.2.2.2)
              ((dummyWiresEquiv q w L).left_inv
                (P₀, (ws₀, (us₀, updateWire ue₀ s_m (xor (us₀ s_m) (ue₀ s_m))))))) s_m
          rw [h2]; simp [updateWire]
        · simp only [updateWire, hidx, ↓reduceIte]
          by_cases h0 : idx.val = 0
          · have heq0 : idx = ⟨0, by omega⟩ := Fin.ext h0
            rw [heq0]; rfl
          · let dk : Fin (dummyTrialWidth q w L) := ⟨idx.val - 1, by omega⟩
            have heqd : idx = ⟨dk.val + 1, by omega⟩ := Fin.ext (by dsimp [dk]; omega)
            rw [heqd, mkDummyLocState_succ, mkDummyLocState_succ]
            by_cases h1 : dk.val < q * L
            · simp only [encodeDummyWires, h1, ↓reduceDIte]
            · by_cases h2 : dk.val < q * L + (L + 1 + w)
              · simp only [encodeDummyWires, h1, h2, ↓reduceDIte]
              · by_cases h3 : dk.val < q * L + (L + 1 + w) + q
                · simp only [encodeDummyWires, h1, h2, h3, ↓reduceDIte]
                · simp only [encodeDummyWires, h1, h2, h3, ↓reduceDIte]
                  have hne_s : (⟨dk.val - (q * L + (L + 1 + w) + q), by
                      have := dk.isLt; unfold dummyTrialWidth at this; omega⟩ : Fin q) ≠ s_m := by
                    intro hs
                    have hvs := congrArg Fin.val hs
                    have hiv : idx.val = dk.val + 1 := congrArg Fin.val heqd
                    change dk.val - (q * L + (L + 1 + w) + q) = m at hvs
                    exact hidx (Fin.ext (by change idx.val = (q * L + (L + 1 + w) + q + m) + 1; omega))
                  simp [updateWire, hne_s]
      rw [hrun_cnot]
      set ue' := updateWire ue₀ s_m (xor (us₀ s_m) (ue₀ s_m))
      rw [evalTemplateCircuit_append, evalTemplateCircuit_singleton, Matrix.mul_apply,
        ← Equiv.sum_comp (dummyLocAllEquiv q w L)]
      have hhad : ∀ (c₁ : Bool) (P₁ : Fin q → QubitBasis L) (ws₁ : AdaptiveWorkspace L w)
          (us₁ ue₁ : QubitBasis q),
          evalTemplateStep V (.hadamard sysW)
            (mkDummyLocState c₀ P₀ ws₀ us₀ ue')
            (mkDummyLocState c₁ P₁ ws₁ us₁ ue₁) =
          if c₁ = c₀ ∧ P₁ = P₀ ∧ ws₁ = ws₀ ∧ ue₁ = ue' ∧
              (∀ s : Fin q, s ≠ s_m → us₁ s = us₀ s) then
            ((1 / Real.sqrt 2 : ℝ) : ℂ) * (if us₀ s_m && us₁ s_m then -1 else 1)
          else 0 := by
        intro c₁ P₁ ws₁ us₁ ue₁
        simp only [evalTemplateStep, Matrix.of_apply]
        have hsys₀ : mkDummyLocState c₀ P₀ ws₀ us₀ ue' sysW = us₀ s_m :=
          congrFun (congrArg (fun x => x.2.2.1)
            ((dummyWiresEquiv q w L).left_inv (P₀, (ws₀, (us₀, ue'))))) s_m
        have hsys₁ : mkDummyLocState c₁ P₁ ws₁ us₁ ue₁ sysW = us₁ s_m :=
          congrFun (congrArg (fun x => x.2.2.1)
            ((dummyWiresEquiv q w L).left_inv (P₁, (ws₁, (us₁, ue₁))))) s_m
        rw [hsys₀, hsys₁]
        have hoff :
            (∀ i : Fin (dummyTrialWidth q w L + 1), i ≠ sysW →
              mkDummyLocState c₀ P₀ ws₀ us₀ ue' i = mkDummyLocState c₁ P₁ ws₁ us₁ ue₁ i) ↔
            (c₁ = c₀ ∧ P₁ = P₀ ∧ ws₁ = ws₀ ∧ ue₁ = ue' ∧
              (∀ s : Fin q, s ≠ s_m → us₁ s = us₀ s)) := by
          constructor
          · intro h
            have hupd : mkDummyLocState c₀ P₀ ws₀ (updateWire us₀ s_m (us₁ s_m)) ue' =
                mkDummyLocState c₁ P₁ ws₁ us₁ ue₁ := by
              funext i
              by_cases hi : i = sysW
              · subst hi
                have hL : mkDummyLocState c₀ P₀ ws₀ (updateWire us₀ s_m (us₁ s_m)) ue' sysW =
                    updateWire us₀ s_m (us₁ s_m) s_m :=
                  congrFun (congrArg (fun x => x.2.2.1)
                    ((dummyWiresEquiv q w L).left_inv
                      (P₀, (ws₀, (updateWire us₀ s_m (us₁ s_m), ue'))))) s_m
                rw [hL, hsys₁]; simp [updateWire]
              · have hi' := h i hi
                rw [← hi']
                by_cases h0 : i.val = 0
                · have heq0 : i = ⟨0, by omega⟩ := Fin.ext h0; rw [heq0]; rfl
                · let dk : Fin (dummyTrialWidth q w L) := ⟨i.val - 1, by omega⟩
                  have heqd : i = ⟨dk.val + 1, by omega⟩ := Fin.ext (by dsimp [dk]; omega)
                  rw [heqd, mkDummyLocState_succ, mkDummyLocState_succ]
                  by_cases h1 : dk.val < q * L
                  · simp only [encodeDummyWires, h1, ↓reduceDIte]
                  · by_cases h2 : dk.val < q * L + (L + 1 + w)
                    · simp only [encodeDummyWires, h1, h2, ↓reduceDIte]
                    · by_cases h3 : dk.val < q * L + (L + 1 + w) + q
                      · simp only [encodeDummyWires, h1, h2, h3, ↓reduceDIte]
                        have hne_s : (⟨dk.val - (q * L + (L + 1 + w)), by omega⟩ : Fin q) ≠ s_m := by
                          intro hs
                          have hvs := congrArg Fin.val hs
                          have hiv : i.val = dk.val + 1 := congrArg Fin.val heqd
                          change dk.val - (q * L + (L + 1 + w)) = m at hvs
                          exact hi (Fin.ext (by change i.val = (q * L + (L + 1 + w) + m) + 1; omega))
                        simp [updateWire, hne_s]
                      · simp only [encodeDummyWires, h1, h2, h3, ↓reduceDIte]
            rcases (mkDummy_inj.mp hupd.symm) with ⟨hc, hP, hws, hus, hue⟩
            refine ⟨hc, hP, hws, hue, fun s hs => ?_⟩
            have h1 := congrFun hus s
            simpa [updateWire, hs] using h1
          · rintro ⟨rfl, rfl, rfl, rfl, hus⟩ i hi
            by_cases h0 : i.val = 0
            · have heq0 : i = ⟨0, by omega⟩ := Fin.ext h0; rw [heq0]; rfl
            · let dk : Fin (dummyTrialWidth q w L) := ⟨i.val - 1, by omega⟩
              have heqd : i = ⟨dk.val + 1, by omega⟩ := Fin.ext (by dsimp [dk]; omega)
              rw [heqd, mkDummyLocState_succ, mkDummyLocState_succ]
              by_cases h1 : dk.val < q * L
              · simp only [encodeDummyWires, h1, ↓reduceDIte]
              · by_cases h2 : dk.val < q * L + (L + 1 + w)
                · simp only [encodeDummyWires, h1, h2, ↓reduceDIte]
                · by_cases h3 : dk.val < q * L + (L + 1 + w) + q
                  · simp only [encodeDummyWires, h1, h2, h3, ↓reduceDIte]
                    have hne_s : (⟨dk.val - (q * L + (L + 1 + w)), by omega⟩ : Fin q) ≠ s_m := by
                      intro hs
                      have hvs := congrArg Fin.val hs
                      have hiv : i.val = dk.val + 1 := congrArg Fin.val heqd
                      change dk.val - (q * L + (L + 1 + w)) = m at hvs
                      exact hi (Fin.ext (by change i.val = (q * L + (L + 1 + w) + m) + 1; omega))
                    exact (hus _ hne_s).symm
                  · simp only [encodeDummyWires, h1, h2, h3, ↓reduceDIte]
        simp only [hoff]
      let p₀ : Bool × ((Fin q → QubitBasis L) × AdaptiveWorkspace L w ×
          QubitBasis q × QubitBasis q) :=
        (c₀, (P₀, (ws₀, (updateWire us₀ s_m false, ue'))))
      have hsingle : ∀ p, p ≠ p₀ →
          evalTemplateStep V (.hadamard sysW)
              (mkDummyLocState c₀ P₀ ws₀ us₀ ue') (dummyLocAllEquiv q w L p) *
            evalTemplateCircuit V (finPrefixFlatMap pairStep m (Nat.le_of_lt ht))
              (dummyLocAllEquiv q w L p)
              (mkDummyLocState true (fun _ => zeroQubits L) (initAdaptiveWorkspace L w)
                (zeroQubits q) (zeroQubits q)) = 0 := by
        rintro ⟨c₁, ⟨P₁, ws₁, us₁, ue₁⟩⟩ hpne
        rw [dummyLocAllEquiv_apply, hhad, ih (Nat.le_of_lt ht)]
        by_cases h1 : c₁ = c₀ ∧ P₁ = P₀ ∧ ws₁ = ws₀ ∧ ue₁ = ue' ∧
            (∀ s : Fin q, s ≠ s_m → us₁ s = us₀ s)
        · rcases h1 with ⟨rfl, rfl, rfl, rfl, hus⟩
          by_cases h2 : c₁ = true ∧ P₁ = (fun _ => zeroQubits L) ∧
              ws₁ = initAdaptiveWorkspace L w ∧
              (∀ s : Fin q, s.val < m → us₁ s = ue' s) ∧
              (∀ s : Fin q, m ≤ s.val → us₁ s = false ∧ ue' s = false)
          · exfalso
            apply hpne
            have hus_m : us₁ s_m = false := (h2.2.2.2.2 s_m (le_refl m)).1
            have hus_eq : us₁ = updateWire us₀ s_m false := by
              funext s
              by_cases hs : s = s_m
              · subst hs; simp [updateWire, hus_m]
              · simp [updateWire, hs, hus s hs]
            dsimp [p₀]; rw [hus_eq]
          · simp [h2]
        · simp [h1]
      rw [Finset.sum_eq_single p₀ (fun p _ hp => hsingle p hp)
        (fun h => False.elim (h (Finset.mem_univ p₀)))]
      dsimp [p₀]
      rw [hhad, ih (Nat.le_of_lt ht)]
      have hus_other : ∀ s : Fin q, s ≠ s_m → updateWire us₀ s_m false s = us₀ s := by
        intro s hs; simp [updateWire, hs]
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨rfl, rfl, rfl, rfl, hus_other⟩)]
      have hsm_false : updateWire us₀ s_m false s_m = false := by simp [updateWire]
      rw [hsm_false, Bool.and_false]
      simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
      have hcond_eq :
          (c₀ = true ∧ P₀ = (fun _ => zeroQubits L) ∧ ws₀ = initAdaptiveWorkspace L w ∧
            (∀ s : Fin q, s.val < m → updateWire us₀ s_m false s = ue' s) ∧
            (∀ s : Fin q, m ≤ s.val → updateWire us₀ s_m false s = false ∧ ue' s = false)) ↔
          (c₀ = true ∧ P₀ = (fun _ => zeroQubits L) ∧ ws₀ = initAdaptiveWorkspace L w ∧
            (∀ s : Fin q, s.val < m + 1 → us₀ s = ue₀ s) ∧
            (∀ s : Fin q, m + 1 ≤ s.val → us₀ s = false ∧ ue₀ s = false)) := by
        refine and_congr_right fun _ => and_congr_right fun _ => and_congr_right fun _ => ?_
        constructor
        · rintro ⟨hlt, hge⟩
          refine ⟨fun s hs => ?_, fun s hs => ?_⟩
          · by_cases hsm : s = s_m
            · subst hsm
              have he0 : ue' s_m = false := (hge s_m (le_refl m)).2
              dsimp [ue'] at he0
              simp only [updateWire, ↓reduceIte, bne_eq_false_iff_eq] at he0
              exact he0
            · have hlt' : s.val < m := by
                have hne_v : s.val ≠ m := fun hv => hsm (Fin.ext hv); omega
              have h := hlt s hlt'
              dsimp [ue'] at h
              simpa [updateWire, hsm] using h
          · have hsm : s ≠ s_m := fun heq => by subst heq; dsimp [s_m] at hs; omega
            have h := hge s (by omega)
            dsimp [ue'] at h
            simpa [updateWire, hsm] using h
        · rintro ⟨hlt, hge⟩
          refine ⟨fun s hs => ?_, fun s hs => ?_⟩
          · have hsm : s ≠ s_m := fun heq => by subst heq; dsimp [s_m] at hs; omega
            dsimp [ue']
            simp [updateWire, hsm, hlt s (by omega)]
          · by_cases hsm : s = s_m
            · subst hsm
              have heq_m := hlt s_m (Nat.lt_succ_self m)
              dsimp [ue']
              simp [updateWire, heq_m]
            · have hgt : m + 1 ≤ s.val := by
                have hne_v : s.val ≠ m := fun hv => hsm (Fin.ext hv); omega
              dsimp [ue']
              simp [updateWire, hsm, (hge s hgt).1, (hge s hgt).2]
      by_cases hg : c₀ = true ∧ P₀ = (fun _ => zeroQubits L) ∧ ws₀ = initAdaptiveWorkspace L w ∧
          (∀ s : Fin q, s.val < m + 1 → us₀ s = ue₀ s) ∧
          (∀ s : Fin q, m + 1 ≤ s.val → us₀ s = false ∧ ue₀ s = false)
      · rw [ite_eq_left_iff.mpr fun hn => False.elim (hn (hcond_eq.mpr hg)),
            ite_eq_left_iff.mpr fun hn => False.elim (hn hg), pow_succ']
      · rw [ite_eq_right_iff.mpr fun hn => False.elim (hg (hcond_eq.mp hn)),
            ite_eq_right_iff.mpr fun hn => False.elim (hg hn), mul_zero]

/-- Complete matrix-column formula for `localDummyTrialCircuit q w L` starting from `(true, 0)`. -/
theorem evalTemplateCircuit_localDummyTrialCircuit {M q w L : ℕ}
    (V : AdaptiveQPCPVerifier M q w L)
    (c : Bool) (P : Fin q → QubitBasis L) (ws : AdaptiveWorkspace L w)
    (u_sys u_env : QubitBasis q) :
    evalTemplateCircuit V (localDummyTrialCircuit q w L)
        (mkDummyLocState c P ws u_sys u_env)
        (consWireEquiv (dummyTrialWidth q w L) (true, zeroQubits (dummyTrialWidth q w L))) =
      if c = true then
        (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) *
          rawLocalPrefixOp V q (le_refl q) P (ws, u_sys) u_env
      else 0 := by
  classical
  rw [← mkDummyLocState_zero_all true]
  have hdecomp : localDummyTrialCircuit q w L =
      localBellPrepCircuit q w L ++ localDummyStagesCircuit q w L := by
    unfold localDummyTrialCircuit dummyTrialCircuit localBellPrepCircuit localDummyStagesCircuit
    dsimp only
    congr 1
    congr 1; funext s; congr 1; congr 1
    refine templateStep_ctrlStage_eq _ _ rfl fun idx => ?_
    apply Fin.ext
    change ((if hk : idx.val < L + 1 + w then
        (⟨q * L + idx.val, by unfold dummyTrialWidth; omega⟩ : Fin (dummyTrialWidth q w L))
      else
        ⟨q * L + (L + 1 + w) + (idx.val - (L + 1 + w)), by
          have := idx.isLt; unfold dummyTrialWidth; omega⟩).val + 1) =
      dummyStageWireVal q w L idx.val
    unfold dummyStageWireVal
    by_cases hk : idx.val < L + 1 + w <;> simp only [hk, ↓reduceDIte, ↓reduceIte]
  rw [hdecomp, evalTemplateCircuit_append, Matrix.mul_apply,
    ← Equiv.sum_comp (dummyLocAllEquiv q w L)]
  let v_of (ue : QubitBasis q) : ComplWires (embSimIntoDummy q w L) → Bool :=
    fun j => mkDummyLocState true P ws u_sys ue j.1
  have hv_pull : ∀ (ue : QubitBasis q) (s : Fin q),
      v_of ue ⟨⟨(q * L + (L + 1 + w) + q + s.val) + 1, by unfold dummyTrialWidth; omega⟩, by
        intro a ha
        have hv : embSimIntoDummyVal q w L a.val = (q * L + (L + 1 + w) + q + s.val) + 1 :=
          congrArg Fin.val ha
        have ha_lt := a.isLt; unfold simActiveWidth at ha_lt
        unfold embSimIntoDummyVal at hv; dsimp only at hv; split_ifs at hv <;> omega⟩ =
        ue s := by
    intro ue s
    exact congrFun (congrArg (fun x => x.2.2.2)
      ((dummyWiresEquiv q w L).left_inv (P, (ws, (u_sys, ue))))) s
  have hpt : ∀ p : Bool × ((Fin q → QubitBasis L) × AdaptiveWorkspace L w ×
      QubitBasis q × QubitBasis q),
      evalTemplateCircuit V (localDummyStagesCircuit q w L)
          (mkDummyLocState c P ws u_sys u_env) (dummyLocAllEquiv q w L p) *
        evalTemplateCircuit V (localBellPrepCircuit q w L)
          (dummyLocAllEquiv q w L p)
          (mkDummyLocState true (fun _ => zeroQubits L) (initAdaptiveWorkspace L w)
            (zeroQubits q) (zeroQubits q)) =
      if p = (true, ((fun (_ : Fin q) => zeroQubits L), (initAdaptiveWorkspace L w, (u_env, u_env)))) then
        (if c = true then
          (((1 / Real.sqrt 2 : ℝ) : ℂ) ^ q) *
            rawLocalPrefixOp V q (le_refl q) P (ws, u_sys) u_env
         else 0)
      else 0 := by
    rintro ⟨cm, ⟨Pm, wsm, usm, uem⟩⟩
    rw [dummyLocAllEquiv_apply, eval_localBellPrepCircuit]
    by_cases hb : cm = true ∧ Pm = (fun _ => zeroQubits L) ∧ wsm = initAdaptiveWorkspace L w ∧
        usm = uem
    · rcases hb with ⟨rfl, rfl, rfl, rfl⟩
      rw [ite_eq_left_iff.mpr fun hn => False.elim (hn ⟨rfl, rfl, rfl, rfl⟩)]
      rw [eval_localDummyStages_eq_mapPreStages_on_true V _ _ rfl]
      have hmerge_L : mkDummyLocState c P ws u_sys u_env =
          mergeWires (embSimIntoDummy q w L) (mkSimLocState c ws P u_sys) (v_of u_env) := by
        have hm := mergeWires_embSimIntoDummy c ws P u_sys (v_of u_env)
        have hue : (fun s => v_of u_env ⟨⟨(q * L + (L + 1 + w) + q + s.val) + 1, _⟩, _⟩) = u_env :=
          funext (hv_pull u_env)
        dsimp only at hm
        exact (hm.trans (by rw [hue])).symm
      have hmerge_R : mkDummyLocState true (fun _ => zeroQubits L) (initAdaptiveWorkspace L w)
          usm usm =
          mergeWires (embSimIntoDummy q w L)
            (mkSimLocState true (initAdaptiveWorkspace L w) (fun _ => zeroQubits L) usm)
            (v_of usm) := by
        have hm := mergeWires_embSimIntoDummy true (initAdaptiveWorkspace L w)
          (fun _ => zeroQubits L) usm (v_of usm)
        have hue : (fun s => v_of usm ⟨⟨(q * L + (L + 1 + w) + q + s.val) + 1, _⟩, _⟩) = usm :=
          funext (hv_pull usm)
        dsimp only at hm
        exact (hm.trans (by rw [hue])).symm
      rw [hmerge_L, hmerge_R, evalTemplateCircuit_mapTemplateCircuit]
      by_cases hu : usm = u_env
      · subst hu
        rw [ite_eq_left_iff.mpr fun hn => False.elim (hn rfl),
          ite_eq_left_iff.mpr fun hn => False.elim (hn rfl),
          evalTemplateCircuit_localPreStagesCircuit]
        by_cases hc : c = true
        · subst hc; simp [mul_comm]
        · simp [hc]
      · have hv_ne : v_of u_env ≠ v_of usm := by
          intro heq
          apply hu
          funext s
          have h1 := hv_pull u_env s
          have h2 := hv_pull usm s
          rw [← h1, ← h2, heq]
        have hp_ne : (true, (fun (_ : Fin q) => zeroQubits L, initAdaptiveWorkspace L w, usm, usm)) ≠
            (true, (fun (_ : Fin q) => zeroQubits L, initAdaptiveWorkspace L w, u_env, u_env)) := by
          intro heq
          exact hu (congrArg (fun x => x.2.2.2.1) heq)
        rw [ite_eq_right_iff.mpr fun hn => False.elim (hv_ne hn),
          ite_eq_right_iff.mpr fun hn => False.elim (hp_ne hn), zero_mul]
    · rw [ite_eq_right_iff.mpr fun hn => False.elim (hb hn), mul_zero]
      have hp_ne : (cm, (Pm, wsm, usm, uem)) ≠
          (true, (fun (_ : Fin q) => zeroQubits L, initAdaptiveWorkspace L w, u_env, u_env)) := by
        rintro heq
        rcases Prod.mk.inj heq with ⟨rfl, h2⟩
        rcases Prod.mk.inj h2 with ⟨rfl, h3⟩
        rcases Prod.mk.inj h3 with ⟨rfl, h4⟩
        rcases Prod.mk.inj h4 with ⟨rfl, rfl⟩
        exact hb ⟨rfl, rfl, rfl, rfl⟩
      exact (ite_eq_right_iff.mpr fun hn => False.elim (hp_ne hn)).symm
  simp_rw [hpt]
  rw [Finset.sum_ite_eq' Finset.univ]
  simp

end TruthMines.Results.PerfectCompletenessQPCP
end
