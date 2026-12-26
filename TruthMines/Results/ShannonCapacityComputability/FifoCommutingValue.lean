module

public import TruthMines.Results.ShannonCapacityComputability.SpatialTensorBound

/-!
# Exact Commuting-Operator Value `|V|` and Refutation of Meiburg's Conjecture 1 Under the Unmixed NPO Model

Constructs a non-tensor infinite-dimensional two-sided FIFO matching-queue partial-isometry
commuting-operator family `attainedFifoNPO V g₀ P` (`P : ℕ`) on the separable complex Hilbert space
`ℓ²(FifoState V)` (`L2Seq (FifoState V)`), and combines it with the unrestricted spatial
tensor-product bound of `SpatialTensorBound.lean` to refute **Conjecture 1** of Alexander Meiburg,
*"Bounding the Graph Capacity With Quantum Mechanics and Finite Automata"*,
*IEEE Transactions on Information Theory* **71**(5), 3305–3316 (May 2025),
`DOI: 10.1109/TIT.2025.3544970` (`arXiv:2403.10985v1`, Section 6.5, Conjecture 1: *"The
tensor-product and commuting operator values of the problem defined in Sections 6.2 and 6.3 are
equal"*) **under the unmixed Section 6.4.1 / Appendix B partial-isometry transition formulation**
(`IsMeiburgForwardNPO`; Conjecture 1 under the literal Section 6.2 mixed-positivity inequality
`0 ≤ U_{g,0} U_{0,g}† ≤ 1` remains open):

1. **Exact commuting-operator value `= |V|` on every nonempty finite simple graph under the unmixed
   formulation (`meiburgForwardCommutingValue_eq_card`, `meiburgBackwardCommutingValue_eq_card`)**:
   Whereas the spatial tensor-product shift `attainedFockNPO V g₀ P` on `ℓ²(V*) ⊗̂ ℓ²(V*)` requires
   `|V|^{expCount P n}` orthogonal diagonal basis states at height `n` (losing a factor of `1/√|V|`
   per branching step and capping at `√|V|`), the non-tensor FIFO matching queue `FifoState V`
   maintains a **single** unit diagonal state `FifoState.diag m` at each height `m : ℕ` while
   queuing unmatched left or right transitions in `waitR` / `waitL` until matched in FIFO order by
   the commuting partner operator. Consequently, at every branching height `m`, all `|V|` diagonal
   operators `U_{g,g}` map `diag (m + 1)` coherently onto the single unit vector `diag m` (gain
   `|V|`) while `U_{g,h} D = 0` for all `g ≠ h`. For `2 ≤ |V|`, with `allowStep g₀ P` damping,
   `objectiveOp (attainedFifoNPO V g₀ P)` **attains exact maximum real right eigenvalue**
   `|V|^{P / (P + 1)}` (`→ |V|` as `P → ∞`) for **every** simple graph `G : SimpleGraph V` under
   **both** forward and backwards closure (using `F = 1`, so the `|V|` value does not depend on a
   nontrivial final-subspace projection `F`); for `|V| = 1`, eigenvalue `1` is attained directly by
   the `1`-dimensional finite-dimensional witness `one_mem_finiteTensorScoreSets` (whereas for
   `|V| = 1`, `attainedFifoNPO` reduces to an unweighted backward shift on `ℓ²(ℕ)` without an `ℓ²`
   eigenvector at `1`). Combining both cases proves `meiburgForwardCommutingValue G = |V|` and
   `meiburgBackwardCommutingValue G = |V|` for every nonempty finite simple graph `G`. In particular,
   under the unmixed Section 6.4.1 / Appendix B formulation, the commuting-operator relaxation
   (and the corresponding SOS hierarchy upper bound) is completely independent of the edge set of
   `G`.
2. **Refutation of Meiburg's Conjecture 1 under the unmixed formulation and three-tier separation
   (`meiburg_unmixed_conjecture1_spatial_vs_commuting_refuted`)**:
   For every finite vertex type `V` with `2 ≤ |V|`, on `(⊤ : SimpleGraph V)` (`K_{|V|}`):
   * `meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1` (`= shannonCapacity ⊤`),
   * `meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) = √|V|`, and
   * `meiburgForwardCommutingValue (⊤ : SimpleGraph V) = |V|`
     (and `meiburgBackwardCommutingValue (⊤ : SimpleGraph V) = |V|`),
   establishing `1 < √|V| < |V|` under the unmixed Section 6.4.1 / Appendix B NPO formulation even
   when infinite-dimensional spatial tensor-product Hilbert spaces `H_A ⊗̂ H_B` are allowed.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.ShannonCapacityComputability

open SimpleGraph ContinuousLinearMap InnerProductSpace
open scoped ComplexConjugate ENNReal

noncomputable section

/-! ## Two-sided FIFO matching-queue Hilbert basis `FifoState V` -/

/-- Basis states of the non-tensor two-sided FIFO matching-queue Hilbert space `ℓ²(FifoState V)`:
* `diag m`: balanced state at height `m` (`m_L = m_R = m`);
* `waitR m a w`: `1 + |w|` unmatched `U_L` transitions queued (`a` newest at head, oldest at tail,
  `m_L = m`, `m_R = m + 1 + |w|`), waiting for `U_R` to match the oldest symbol;
* `waitL m a w`: `1 + |w|` unmatched `U_R` transitions queued (`a` newest at head, oldest at tail,
  `m_R = m`, `m_L = m + 1 + |w|`), waiting for `U_L` to match the oldest symbol. -/
inductive FifoState (V : Type*) where
  | diag (m : ℕ) : FifoState V
  | waitR (m : ℕ) (head : V) (tail : List V) : FifoState V
  | waitL (m : ℕ) (head : V) (tail : List V) : FifoState V
  deriving DecidableEq

/-- Involutive swap equivalence exchanging `waitR` and `waitL` while fixing `diag`. -/
def fifoSwap {V : Type*} : FifoState V ≃ FifoState V where
  toFun
    | .diag m => .diag m
    | .waitR m a w => .waitL m a w
    | .waitL m a w => .waitR m a w
  invFun
    | .diag m => .diag m
    | .waitR m a w => .waitL m a w
    | .waitL m a w => .waitR m a w
  left_inv s := by cases s <;> rfl
  right_inv s := by cases s <;> rfl

@[simp]
theorem fifoSwap_symm {V : Type*} : (fifoSwap (V := V)).symm = fifoSwap := rfl

@[simp]
theorem fifoSwap_involutive {V : Type*} (s : FifoState V) :
    fifoSwap (fifoSwap s) = s := by
  cases s <;> rfl

/-- Diagonal basis predicate on `FifoState V`. -/
def isFifoDiag {V : Type*} : FifoState V → Prop
  | .diag _ => True
  | _ => False

instance {V : Type*} : DecidablePred (isFifoDiag (V := V)) := fun s => by
  cases s <;> unfold isFifoDiag <;> infer_instance

/-- Globally injective preimage map for left transition `U_L g` on `FifoState V` (on masked-out
states `waitR m a w` with `a ≠ g`, assigns a disjoint unused `waitL` preimage ending in `a ≠ g` so
that `pullCLM` applies directly). -/
def fifoNextL {V : Type*} [DecidableEq V] (g : V) : FifoState V → FifoState V
  | .diag m => .waitL m g []
  | .waitL m c u => .waitL m c (u ++ [g])
  | .waitR m a [] => if a = g then .diag (m + 1) else .waitL m a []
  | .waitR m a (b :: w) => if a = g then .waitR (m + 1) b w else .waitL m b (w ++ [a])

private lemma append_singleton_inj {V : Type*} {u₁ u₂ : List V} {x₁ x₂ : V}
    (h : u₁ ++ [x₁] = u₂ ++ [x₂]) : u₁ = u₂ ∧ x₁ = x₂ := by
  have hrev := congrArg List.reverse h
  simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.cons.injEq] at hrev
  exact ⟨List.reverse_inj.mp hrev.2, hrev.1⟩

theorem fifoNextL_injective {V : Type*} [DecidableEq V] (g : V) :
    Function.Injective (fifoNextL g) := by
  intro s₁ s₂ hEq
  cases s₁ with
  | diag m₁ =>
      cases s₂ with
      | diag m₂ =>
          dsimp only [fifoNextL] at hEq
          injection hEq with hm
          rw [hm]
      | waitL m₂ c₂ u₂ =>
          dsimp only [fifoNextL] at hEq
          injection hEq with _ _ hu
          have hlen := congrArg List.length hu
          simp at hlen
      | waitR m₂ a₂ w₂ =>
          cases w₂ with
          | nil =>
              dsimp only [fifoNextL] at hEq
              by_cases ha₂ : a₂ = g
              · simp [ha₂] at hEq
              · simp only [ha₂, ↓reduceIte] at hEq
                injection hEq with _ ha
                exact False.elim (ha₂ ha.symm)
          | cons b₂ w₂' =>
              dsimp only [fifoNextL] at hEq
              by_cases ha₂ : a₂ = g
              · simp [ha₂] at hEq
              · simp only [ha₂, ↓reduceIte] at hEq
                injection hEq with _ _ hw
                have hlen := congrArg List.length hw
                simp at hlen
  | waitL m₁ c₁ u₁ =>
      cases s₂ with
      | diag m₂ =>
          dsimp only [fifoNextL] at hEq
          injection hEq with _ _ hu
          have hlen := congrArg List.length hu
          simp at hlen
      | waitL m₂ c₂ u₂ =>
          dsimp only [fifoNextL] at hEq
          injection hEq with hm hc hu
          rcases append_singleton_inj hu with ⟨hu', _⟩
          rw [hm, hc, hu']
      | waitR m₂ a₂ w₂ =>
          cases w₂ with
          | nil =>
              dsimp only [fifoNextL] at hEq
              by_cases ha₂ : a₂ = g
              · simp [ha₂] at hEq
              · simp only [ha₂, ↓reduceIte] at hEq
                injection hEq with _ _ hu
                have hlen := congrArg List.length hu
                simp at hlen
          | cons b₂ w₂' =>
              dsimp only [fifoNextL] at hEq
              by_cases ha₂ : a₂ = g
              · simp [ha₂] at hEq
              · simp only [ha₂, ↓reduceIte] at hEq
                injection hEq with _ _ hu
                rcases append_singleton_inj hu with ⟨_, hga⟩
                exact False.elim (ha₂ hga.symm)
  | waitR m₁ a₁ w₁ =>
      cases w₁ with
      | nil =>
          dsimp only [fifoNextL] at hEq
          by_cases ha₁ : a₁ = g
          · simp only [ha₁, ↓reduceIte] at hEq
            cases s₂ with
            | diag m₂ => dsimp only [fifoNextL] at hEq; nomatch hEq
            | waitL m₂ c₂ u₂ => dsimp only [fifoNextL] at hEq; nomatch hEq
            | waitR m₂ a₂ w₂ =>
                cases w₂ with
                | nil =>
                    dsimp only [fifoNextL] at hEq
                    by_cases ha₂ : a₂ = g
                    · simp only [ha₂, ↓reduceIte] at hEq
                      injection hEq with hm
                      have hm' : m₁ = m₂ := Nat.succ.inj hm
                      rw [hm', ha₁, ha₂]
                    · simp [ha₂] at hEq
                | cons b₂ w₂' =>
                    dsimp only [fifoNextL] at hEq
                    by_cases ha₂ : a₂ = g <;> simp [ha₂] at hEq
          · simp only [ha₁, ↓reduceIte] at hEq
            cases s₂ with
            | diag m₂ =>
                dsimp only [fifoNextL] at hEq
                injection hEq with _ ha
                exact False.elim (ha₁ ha)
            | waitL m₂ c₂ u₂ =>
                dsimp only [fifoNextL] at hEq
                injection hEq with _ _ hu
                have hlen := congrArg List.length hu
                simp at hlen
            | waitR m₂ a₂ w₂ =>
                cases w₂ with
                | nil =>
                    dsimp only [fifoNextL] at hEq
                    by_cases ha₂ : a₂ = g
                    · simp [ha₂] at hEq
                    · simp only [ha₂, ↓reduceIte] at hEq
                      injection hEq with hm ha
                      rw [hm, ha]
                | cons b₂ w₂' =>
                    dsimp only [fifoNextL] at hEq
                    by_cases ha₂ : a₂ = g
                    · simp [ha₂] at hEq
                    · simp only [ha₂, ↓reduceIte] at hEq
                      injection hEq with _ _ hw
                      have hlen := congrArg List.length hw
                      simp at hlen
      | cons b₁ w₁' =>
          dsimp only [fifoNextL] at hEq
          by_cases ha₁ : a₁ = g
          · simp only [ha₁, ↓reduceIte] at hEq
            cases s₂ with
            | diag m₂ => dsimp only [fifoNextL] at hEq; nomatch hEq
            | waitL m₂ c₂ u₂ => dsimp only [fifoNextL] at hEq; nomatch hEq
            | waitR m₂ a₂ w₂ =>
                cases w₂ with
                | nil =>
                    dsimp only [fifoNextL] at hEq
                    by_cases ha₂ : a₂ = g <;> simp [ha₂] at hEq
                | cons b₂ w₂' =>
                    dsimp only [fifoNextL] at hEq
                    by_cases ha₂ : a₂ = g
                    · simp only [ha₂, ↓reduceIte] at hEq
                      injection hEq with hm hb hw
                      have hm' : m₁ = m₂ := Nat.succ.inj hm
                      rw [hm', ha₁, ha₂, hb, hw]
                    · simp [ha₂] at hEq
          · simp only [ha₁, ↓reduceIte] at hEq
            cases s₂ with
            | diag m₂ =>
                dsimp only [fifoNextL] at hEq
                injection hEq with _ _ hw
                have hlen := congrArg List.length hw
                simp at hlen
            | waitL m₂ c₂ u₂ =>
                dsimp only [fifoNextL] at hEq
                injection hEq with _ _ hu
                rcases append_singleton_inj hu with ⟨_, hag⟩
                exact False.elim (ha₁ hag)
            | waitR m₂ a₂ w₂ =>
                cases w₂ with
                | nil =>
                    dsimp only [fifoNextL] at hEq
                    by_cases ha₂ : a₂ = g
                    · simp [ha₂] at hEq
                    · simp only [ha₂, ↓reduceIte] at hEq
                      injection hEq with _ _ hw
                      have hlen := congrArg List.length hw
                      simp at hlen
                | cons b₂ w₂' =>
                    dsimp only [fifoNextL] at hEq
                    by_cases ha₂ : a₂ = g
                    · simp [ha₂] at hEq
                    · simp only [ha₂, ↓reduceIte] at hEq
                      injection hEq with hm hb hw
                      rcases append_singleton_inj hw with ⟨hw', ha'⟩
                      rw [hm, ha', hb, hw']


/-- Swap-conjugate preimage map for right transition `U_R h` on `FifoState V`. -/
def fifoNextR {V : Type*} [DecidableEq V] (h : V) (s : FifoState V) : FifoState V :=
  fifoSwap (fifoNextL h (fifoSwap s))

theorem fifoNextR_injective {V : Type*} [DecidableEq V] (h : V) :
    Function.Injective (fifoNextR h) :=
  fifoSwap.injective.comp ((fifoNextL_injective h).comp fifoSwap.injective)

/-- Domain/allowance mask for left transition `U_L g` on `FifoState V`: permits `g` according to
`allowStep g₀ P g m_L` when queuing on `diag` or `waitL`, and additionally requires FIFO head match
`a = g` when dequeuing from `waitR m a w`. -/
def fifoAllowL {V : Type*} (g₀ : V) (P : ℕ) (g : V) : FifoState V → Prop
  | .diag m => allowStep g₀ P g m
  | .waitL m _ u => allowStep g₀ P g (m + 1 + u.length)
  | .waitR m a _ => a = g ∧ allowStep g₀ P g m

instance {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (g : V) :
    DecidablePred (fifoAllowL g₀ P g) := fun s => by
  cases s <;> unfold fifoAllowL <;> infer_instance

/-- Swap-conjugate allowance mask for right transition `U_R h` on `FifoState V`. -/
def fifoAllowR {V : Type*} (g₀ : V) (P : ℕ) (h : V) (s : FifoState V) : Prop :=
  fifoAllowL g₀ P h (fifoSwap s)

instance {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (h : V) :
    DecidablePred (fifoAllowR g₀ P h) := fun s => by
  unfold fifoAllowR; infer_instance

/-! ## Non-tensor FIFO commuting-operator assignment `attainedFifoNPO` -/

/-- Non-tensor infinite-dimensional two-sided FIFO matching-queue NPO assignment on
`ℓ²(FifoState V)` (`F = 1`, `D = maskCLM isFifoDiag`), attaining exact maximum real right
eigenvalue `|V|^{P / (P + 1)}` when `2 ≤ |V|`. -/
def attainedFifoNPO (V : Type*) [DecidableEq V] (g₀ : V) (P : ℕ) :
    MeiburgNPOOperatorData V (L2Seq (FifoState V)) where
  U_L g := maskCLM (fifoAllowL g₀ P g) * pullCLM (fifoNextL g) (fifoNextL_injective g)
  U_R h := maskCLM (fifoAllowR g₀ P h) * pullCLM (fifoNextR h) (fifoNextR_injective h)
  U g h := (maskCLM (fifoAllowL g₀ P g) * pullCLM (fifoNextL g) (fifoNextL_injective g)) *
           (maskCLM (fifoAllowR g₀ P h) * pullCLM (fifoNextR h) (fifoNextR_injective h))
  S := pullCLM fifoSwap fifoSwap.injective
  D := maskCLM isFifoDiag
  F := 1

theorem attainedFifoNPO_comm {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (g h : V) :
    (attainedFifoNPO V g₀ P).U_L g * (attainedFifoNPO V g₀ P).U_R h =
      (attainedFifoNPO V g₀ P).U_R h * (attainedFifoNPO V g₀ P).U_L g := by
  ext f : 1
  apply lp.ext
  funext s
  simp only [attainedFifoNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply]
  cases s with
  | diag m =>
      dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk]
      by_cases hgh : g = h
      · subst hgh
        by_cases ha : allowStep g₀ P g m <;> simp [ha]
      · have hhg : ¬ (h = g) := fun heq => hgh heq.symm
        by_cases ha1 : allowStep g₀ P g m <;>
          by_cases ha2 : allowStep g₀ P h m <;> simp [ha1, ha2, hgh, hhg]
  | waitL m a w =>
      cases w with
      | nil =>
          dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk,
            List.nil_append, List.length_nil]
          by_cases hah : a = h
          · subst hah
            by_cases ha1 : allowStep g₀ P g (m + 1 + 0) <;>
              by_cases ha2 : allowStep g₀ P a m <;> simp [ha1, ha2]
          · by_cases ha1 : allowStep g₀ P g (m + 1 + 0) <;> simp [ha1, hah]
      | cons b w' =>
          dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk,
            List.cons_append, List.length_cons]
          by_cases hah : a = h
          · subst hah
            have ha_iff : allowStep g₀ P g (m + 1 + (w'.length + 1)) ↔
                allowStep g₀ P g (m + 1 + 1 + w'.length) := by
              have hlen : m + 1 + (w'.length + 1) = m + 1 + 1 + w'.length := by omega
              rw [hlen]
            by_cases ha1 : allowStep g₀ P g (m + 1 + (w'.length + 1))
            · have ha1' : allowStep g₀ P g (m + 1 + 1 + w'.length) := ha_iff.mp ha1
              by_cases ha2 : allowStep g₀ P a m <;> simp [ha1, ha1', ha2]
            · have ha1' : ¬ allowStep g₀ P g (m + 1 + 1 + w'.length) := fun h => ha1 (ha_iff.mpr h)
              by_cases ha2 : allowStep g₀ P a m <;> simp [ha1, ha1', ha2]
          · by_cases ha1 : allowStep g₀ P g (m + 1 + (w'.length + 1)) <;> simp [ha1, hah]
  | waitR m a w =>
      cases w with
      | nil =>
          dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk,
            List.nil_append, List.length_nil]
          by_cases hag : a = g
          · subst hag
            by_cases ha1 : allowStep g₀ P a m <;>
              by_cases ha2 : allowStep g₀ P h (m + 1 + 0) <;> simp [ha1, ha2]
          · by_cases ha2 : allowStep g₀ P h (m + 1 + 0) <;> simp [ha2, hag]
      | cons b w' =>
          dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk,
            List.cons_append, List.length_cons]
          by_cases hag : a = g
          · subst hag
            have ha_iff : allowStep g₀ P h (m + 1 + (w'.length + 1)) ↔
                allowStep g₀ P h (m + 1 + 1 + w'.length) := by
              have hlen : m + 1 + (w'.length + 1) = m + 1 + 1 + w'.length := by omega
              rw [hlen]
            by_cases ha2 : allowStep g₀ P h (m + 1 + (w'.length + 1))
            · have ha2' : allowStep g₀ P h (m + 1 + 1 + w'.length) := ha_iff.mp ha2
              by_cases ha1 : allowStep g₀ P a m <;> simp [ha1, ha2, ha2']
            · have ha2' : ¬ allowStep g₀ P h (m + 1 + 1 + w'.length) := fun h => ha2 (ha_iff.mpr h)
              by_cases ha1 : allowStep g₀ P a m <;> simp [ha1, ha2, ha2']
          · by_cases ha2 : allowStep g₀ P h (m + 1 + (w'.length + 1)) <;> simp [ha2, hag]

theorem attainedFifoNPO_U_diag_apply {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (g h : V)
    (f : L2Seq (FifoState V)) (s : FifoState V) :
    ((attainedFifoNPO V g₀ P).U g h ((attainedFifoNPO V g₀ P).D f)) s =
      match s with
      | .diag m => if g = h ∧ allowStep g₀ P g m then f (.diag (m + 1)) else 0
      | .waitR _ _ _ => 0
      | .waitL _ _ _ => 0 := by
  simp only [attainedFifoNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply]
  cases s with
  | diag m =>
      dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk,
        isFifoDiag]
      by_cases hgh : g = h
      · subst hgh
        by_cases ha : allowStep g₀ P g m <;> simp [ha]
      · by_cases ha : allowStep g₀ P g m <;> simp [ha, hgh]
  | waitL m c u =>
      cases u with
      | nil =>
          dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk,
            List.nil_append, List.length_nil]
          by_cases ha1 : allowStep g₀ P g (m + 1 + 0)
          · simp only [ha1, ↓reduceIte]
            by_cases hch : c = h
            · subst hch
              by_cases ha2 : allowStep g₀ P c m <;> simp [ha2, isFifoDiag]
            · simp [hch]
          · simp [ha1]
      | cons b u' =>
          dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk,
            List.cons_append, List.length_cons]
          by_cases ha1 : allowStep g₀ P g (m + 1 + (u'.length + 1))
          · simp only [ha1, ↓reduceIte]
            by_cases hch : c = h
            · subst hch
              by_cases ha2 : allowStep g₀ P c m <;> simp [ha2, isFifoDiag]
            · simp [hch]
          · simp [ha1]
  | waitR m a w =>
      cases w with
      | nil =>
          dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk]
          by_cases hag : a = g
          · subst hag
            by_cases ha1 : allowStep g₀ P a m
            · simp only [true_and, ha1, ↓reduceIte]
              by_cases ha2 : allowStep g₀ P h (m + 1) <;> simp [ha2, isFifoDiag]
            · simp [ha1]
          · simp [hag]
      | cons b w' =>
          dsimp only [fifoAllowL, fifoAllowR, fifoNextL, fifoNextR, fifoSwap, Equiv.coe_fn_mk]
          by_cases hag : a = g
          · subst hag
            by_cases ha1 : allowStep g₀ P a m
            · simp only [true_and, ha1, ↓reduceIte]
              by_cases ha2 : allowStep g₀ P h (m + 1 + 1 + w'.length) <;> simp [ha2, isFifoDiag]
            · simp [ha1]
          · simp [hag]

/-- `attainedFifoNPO V g₀ P` satisfies **both** `IsMeiburgForwardNPO G` and
`IsMeiburgBackwardNPO G` simultaneously for **every** simple graph `G : SimpleGraph V`. -/
theorem attainedFifoNPO_valid {V : Type*} [DecidableEq V] (g₀ : V) (P : ℕ) (G : SimpleGraph V) :
    IsMeiburgForwardNPO G (attainedFifoNPO V g₀ P) ∧
      IsMeiburgBackwardNPO G (attainedFifoNPO V g₀ P) := by
  let op := attainedFifoNPO V g₀ P
  have hS_sa : star op.S = op.S := by
    dsimp only [op, attainedFifoNPO]
    rw [pullCLM_equiv_star]
    rfl
  have hD_sa : star op.D = op.D := maskCLM_star _
  have hD_id : op.D * op.D = op.D := maskCLM_idem _
  have hF_sa : star op.F = op.F := by dsimp only [op, attainedFifoNPO]; exact star_one _
  have hF_id : op.F * op.F = op.F := by dsimp only [op, attainedFifoNPO]; exact mul_one 1
  have hD_le_F : op.D ≤ op.F := maskCLM_le_one _
  have hcore : IsMeiburgCoreValid G op :=
    { comm := fun g h => (attainedFifoNPO_comm g₀ P g h).symm
      prod_eq := fun _ _ => rfl
      ul_dom_le := fun g => maskedPull_dom_bounds _ _ (fifoNextL_injective g)
      ul_cod_le := fun g => maskedPull_cod_bounds _ _ (fifoNextL_injective g)
      ul_partialIso := fun g => maskedPull_partialIso _ _ (fifoNextL_injective g)
      ur_dom_le := fun h => maskedPull_dom_bounds _ _ (fifoNextR_injective h)
      ur_cod_le := fun h => maskedPull_cod_bounds _ _ (fifoNextR_injective h)
      ur_partialIso := fun h => maskedPull_partialIso _ _ (fifoNextR_injective h)
      swap_selfAdjoint := hS_sa
      swap_sq := by
        ext f : 1; apply lp.ext; funext s
        simp only [op, attainedFifoNPO, mul_apply_eq_comp, pullCLM_apply, fifoSwap_involutive]
        rfl
      swap_intertwine := fun g => by
        ext f : 1; apply lp.ext; funext s
        simp only [op, attainedFifoNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply,
          fifoAllowR, fifoNextR, fifoSwap_involutive]
      diag_selfAdjoint := hD_sa
      diag_idem := hD_id
      final_selfAdjoint := hF_sa
      final_idem := hF_id
      swap_comm_diag := by
        ext f : 1; apply lp.ext; funext s
        simp only [op, attainedFifoNPO, mul_apply_eq_comp, maskCLM_apply, pullCLM_apply]
        cases s <;> rfl
      swap_comm_final := by
        dsimp only [op, attainedFifoNPO]; simp
      diag_comm_final := by
        dsimp only [op, attainedFifoNPO]; simp
      diag_le_final := hD_le_F
      diag_closed := fun g => by
        rw [proj_conj_eq_iff hD_sa hD_id]
        ext f : 1; apply lp.ext; funext s
        simp only [mul_apply_eq_comp]
        change (if isFifoDiag s then (op.U g g (op.D f)) s else 0) = (op.U g g (op.D f)) s
        rw [attainedFifoNPO_U_diag_apply]
        cases s <;> simp [isFifoDiag]
      confusable_orth := fun g h hadj => by
        rw [confusable_orth_iff hD_sa hD_id hF_sa]
        have hne : g ≠ h := G.ne_of_adj hadj
        ext f : 1; apply lp.ext; funext s
        simp only [op, attainedFifoNPO, one_mul, mul_apply_eq_comp, zero_apply]
        change ((attainedFifoNPO V g₀ P).U g h ((attainedFifoNPO V g₀ P).D f)) s = 0
        rw [attainedFifoNPO_U_diag_apply]
        cases s <;> simp [hne] }
  have hFU : ∀ T : L2Seq (FifoState V) →L[ℂ] L2Seq (FifoState V),
      op.F * T * op.F = T * op.F := fun T => by
    dsimp only [op, attainedFifoNPO]; simp
  have hfwd : IsForwardFinalClosed G op :=
    ⟨fun g => (proj_conj_eq_iff hF_sa hF_id _).mpr (hFU (op.U g g)),
     fun g h _ => (proj_conj_eq_iff hF_sa hF_id _).mpr (hFU (op.U g h))⟩
  have hbwd : IsBackwardFinalClosed G op :=
    ⟨fun g => by
        have := (proj_conj_eq_iff hF_sa hF_id (star (op.U g g))).mpr (hFU (star (op.U g g)))
        simpa [star_star] using this,
     fun g h _ => by
        have := (proj_conj_eq_iff hF_sa hF_id (star (op.U g h))).mpr (hFU (star (op.U g h)))
        simpa [star_star] using this⟩
  exact ⟨⟨hcore, hfwd⟩, ⟨hcore, hbwd⟩⟩

/-! ## Exact attainment and maximality of `fifoMaxEigenvalue V P = |V|^{P / (P + 1)}` -/

/-- Exact maximum real right eigenvalue `|V|^{P / (P + 1)} = (fockMaxEigenvalue V P)^2` of
`objectiveOp (attainedFifoNPO V g₀ P)` when `2 ≤ |V|`. -/
def fifoMaxEigenvalue (V : Type*) [Fintype V] (P : ℕ) : ℝ :=
  (fockMaxEigenvalue V P) ^ 2

theorem fifoMaxEigenvalue_pos {V : Type*} [Fintype V] [Nonempty V] (P : ℕ) :
    0 < fifoMaxEigenvalue V P :=
  sq_pos_of_pos (fockMaxEigenvalue_pos P)

theorem fifoMaxEigenvalue_pow_succ (V : Type*) [Fintype V] (P : ℕ) :
    (fifoMaxEigenvalue V P) ^ (P + 1) = (Fintype.card V : ℝ) ^ P := by
  unfold fifoMaxEigenvalue
  rw [← pow_mul, fockMaxEigenvalue_pow_two_mul_succ]

/-- Coordinate function of the attained boundary eigenvector of `attainedFifoNPO V g₀ P` at
eigenvalue `fifoMaxEigenvalue V P`, supported solely on the diagonal basis `FifoState.diag n`. -/
def fifoEigFun (V : Type*) [Fintype V] (P : ℕ) : FifoState V → ℂ
  | .diag n => (((fifoMaxEigenvalue V P) ^ n /
      ((Fintype.card V : ℝ) ^ (expCount P n))) : ℝ)
  | .waitR _ _ _ => 0
  | .waitL _ _ _ => 0

private lemma fifo_two_toReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num

private lemma fifo_two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num

private lemma mul_le_succ_mul_expCount (P n : ℕ) :
    P * n ≤ (P + 1) * expCount P n := by
  let q := n / (P + 1)
  let r := n % (P + 1)
  have hdm : (P + 1) * q + r = n := Nat.div_add_mod n (P + 1)
  unfold expCount
  change P * n ≤ (P + 1) * (P * q + r + Nat.sqrt q)
  have h1 : P * n = P * ((P + 1) * q + r) := by rw [hdm]
  nlinarith

theorem memℓp_fifoEigFun (V : Type*) [Fintype V] [DecidableEq V]
    (hk2 : 2 ≤ Fintype.card V) (P : ℕ) :
    Memℓp (fifoEigFun V P) 2 := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let g₀ : V := Classical.arbitrary V
  let k : ℝ := (Fintype.card V : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  have hk_ge1 : (1 : ℝ) ≤ k := by dsimp only [k]; exact_mod_cast (by omega : 1 ≤ Fintype.card V)
  have hΛ_pos : 0 < fifoMaxEigenvalue V P := fifoMaxEigenvalue_pos P
  have hΛf_pos : 0 < fockMaxEigenvalue V P := fockMaxEigenvalue_pos P
  let ψFock : L2Seq (List V × List V) := ⟨attainedEigFun V g₀ P, memℓp_attainedEigFun hk2 g₀ P⟩
  refine memℓp_gen' (C := ‖ψFock‖ ^ (2 : ℝ≥0∞).toReal) fun s => ?_
  let lvl : FifoState V → ℕ
    | .diag n => n
    | _ => 0
  let B : ℕ := s.sup lvl + 1
  let x : ℕ → ℝ := fun n => (fifoMaxEigenvalue V P) ^ n / (k ^ (expCount P n))
  have hx_nonneg : ∀ n : ℕ, 0 ≤ x n := fun n =>
    div_nonneg (pow_nonneg hΛ_pos.le n) (pow_nonneg hk_pos.le _)
  have hx_le_one : ∀ n : ℕ, x n ≤ 1 := by
    intro n
    have hpow_le : (x n) ^ (P + 1) ≤ 1 := by
      dsimp only [x]
      rw [div_pow, ← pow_mul, mul_comm n (P + 1), pow_mul, fifoMaxEigenvalue_pow_succ,
          ← pow_mul, ← pow_mul, mul_comm (expCount P n) (P + 1)]
      exact (div_le_one (pow_pos hk_pos _)).mpr
        (pow_le_pow_right₀ hk_ge1 (mul_le_succ_mul_expCount P n))
    by_contra hgt
    have hlt : 1 < x n := lt_of_not_ge hgt
    have h1 : (1 : ℝ) ^ (P + 1) < (x n) ^ (P + 1) :=
      pow_lt_pow_left₀ hlt zero_le_one (Nat.succ_ne_zero P)
    rw [one_pow] at h1
    linarith
  have hx_sq_le : ∀ n : ℕ, (x n) ^ 2 ≤ x n := fun n => by
    nlinarith [hx_nonneg n, hx_le_one n]
  let diagEmb : ℕ ↪ FifoState V := ⟨FifoState.diag, fun _ _ h => by injection h⟩
  have hterm : ∀ st : FifoState V,
      ‖fifoEigFun V P st‖ ^ (2 : ℝ≥0∞).toReal =
        if isFifoDiag st then (x (lvl st)) ^ 2 else 0 := by
    intro st
    cases st with
    | diag n =>
        change ‖(((x n) : ℝ) : ℂ)‖ ^ (2 : ℝ≥0∞).toReal = if True then (x n) ^ 2 else 0
        simp only [↓reduceIte, fifo_two_toReal, Real.rpow_two, Complex.norm_real,
            Real.norm_of_nonneg (hx_nonneg n)]
    | waitR _ _ _ =>
        change ‖(0 : ℂ)‖ ^ (2 : ℝ≥0∞).toReal = if False then _ else 0
        simp only [↓reduceIte, norm_zero, Real.zero_rpow fifo_two_toReal_pos.ne']
    | waitL _ _ _ =>
        change ‖(0 : ℂ)‖ ^ (2 : ℝ≥0∞).toReal = if False then _ else 0
        simp only [↓reduceIte, norm_zero, Real.zero_rpow fifo_two_toReal_pos.ne']
  have hsub : s.filter isFifoDiag ⊆ (Finset.range B).map diagEmb := by
    intro st hst
    rcases Finset.mem_filter.mp hst with ⟨hmem, hdiag⟩
    cases st with
    | diag n =>
        refine Finset.mem_map.mpr ⟨n, Finset.mem_range.mpr ?_, rfl⟩
        have hle : lvl (.diag n) ≤ s.sup lvl := Finset.le_sup (f := lvl) hmem
        exact Nat.lt_succ_of_le hle
    | waitR _ _ _ => exact False.elim hdiag
    | waitL _ _ _ => exact False.elim hdiag
  have hfock_sum : ∑ n ∈ Finset.range B, x n =
      ∑ p ∈ diagTreeWordsBelow V g₀ P B, ‖ψFock p‖ ^ (2 : ℝ≥0∞).toReal := by
    unfold diagTreeWordsBelow
    rw [Finset.sum_biUnion]
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [Finset.sum_map]
      have hconst : ∀ w ∈ treeWords V g₀ P n,
          ‖ψFock ((⟨fun w => (w, w), fun _ _ h => (Prod.mk.inj h).1⟩ :
              List V ↪ List V × List V) w)‖ ^ (2 : ℝ≥0∞).toReal =
            (fockMaxEigenvalue V P) ^ (2 * n) / (k ^ (2 * expCount P n)) := by
        intro w hw
        rcases mem_treeWords_iff.mp hw with ⟨hlen, htr⟩
        change ‖attainedEigFun V g₀ P (w, w)‖ ^ (2 : ℝ≥0∞).toReal = _
        unfold attainedEigFun
        simp only [htr, and_self, ↓reduceIte, hlen]
        have hnn : 0 ≤ (fockMaxEigenvalue V P) ^ n / (k ^ (expCount P n)) :=
          div_nonneg (pow_nonneg hΛf_pos.le n) (pow_nonneg hk_pos.le _)
        rw [fifo_two_toReal, Real.rpow_two, Complex.norm_real, Real.norm_of_nonneg hnn,
            div_pow, ← pow_mul, ← pow_mul, mul_comm n 2, mul_comm (expCount P n) 2]
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_treeWords, nsmul_eq_mul,
          Nat.cast_pow]
      have hpow_ne : k ^ (expCount P n) ≠ 0 := pow_ne_zero _ hk_pos.ne'
      have htwo : k ^ (2 * expCount P n) = k ^ (expCount P n) * k ^ (expCount P n) := by
        rw [two_mul, pow_add]
      have hnum : (fifoMaxEigenvalue V P) ^ n = (fockMaxEigenvalue V P) ^ (2 * n) := by
        unfold fifoMaxEigenvalue; rw [← pow_mul]
      dsimp only [x, k] at hpow_ne htwo ⊢
      rw [hnum, htwo]
      field_simp [hpow_ne]
    · intro n₁ _ n₂ _ hne t ht₁ ht₂ p hp
      rcases Finset.mem_map.mp (ht₁ hp) with ⟨w₁, hw₁, rfl⟩
      rcases Finset.mem_map.mp (ht₂ hp) with ⟨w₂, hw₂, hEq⟩
      have hw : w₂ = w₁ := (Prod.mk.inj hEq).1
      subst hw
      exact False.elim
        (hne ((mem_treeWords_iff.mp hw₁).1.symm.trans (mem_treeWords_iff.mp hw₂).1))
  calc
    ∑ st ∈ s, ‖fifoEigFun V P st‖ ^ (2 : ℝ≥0∞).toReal
        = ∑ st ∈ s, (if isFifoDiag st then (x (lvl st)) ^ 2 else 0) := by
            simp_rw [hterm]
    _ = ∑ st ∈ s.filter isFifoDiag, (x (lvl st)) ^ 2 := by
            rw [← Finset.sum_filter]
    _ ≤ ∑ st ∈ (Finset.range B).map diagEmb, (x (lvl st)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
    _ = ∑ n ∈ Finset.range B, (x n) ^ 2 := by
            rw [Finset.sum_map]; rfl
    _ ≤ ∑ n ∈ Finset.range B, x n :=
            Finset.sum_le_sum fun n _ => hx_sq_le n
    _ = ∑ p ∈ diagTreeWordsBelow V g₀ P B, ‖ψFock p‖ ^ (2 : ℝ≥0∞).toReal := hfock_sum
    _ ≤ ‖ψFock‖ ^ (2 : ℝ≥0∞).toReal :=
            lp.sum_rpow_le_norm_rpow fifo_two_toReal_pos ψFock _

theorem objectiveOp_attainedFifoNPO_apply {V : Type*} [Fintype V] [DecidableEq V]
    (g₀ : V) (P : ℕ) (f : L2Seq (FifoState V)) (s : FifoState V) :
    (objectiveOp (attainedFifoNPO V g₀ P) f) s =
      match s with
      | .diag m => ((allowedSymbols g₀ P m).card : ℂ) * f (.diag (m + 1))
      | .waitR _ _ _ => 0
      | .waitL _ _ _ => 0 := by
  unfold objectiveOp
  rw [mul_apply_eq_comp, mul_apply_eq_comp]
  change (if isFifoDiag s then
      (((∑ g : V, (attainedFifoNPO V g₀ P).U g g) ((attainedFifoNPO V g₀ P).D f))) s
    else 0) = _
  cases s with
  | diag m =>
      dsimp only [isFifoDiag]
      simp only [↓reduceIte, sum_apply, lp.coeFn_sum, Finset.sum_apply]
      have hterm : ∀ g : V,
          ((attainedFifoNPO V g₀ P).U g g ((attainedFifoNPO V g₀ P).D f)) (.diag m) =
            if allowStep g₀ P g m then f (.diag (m + 1)) else 0 := by
        intro g
        rw [attainedFifoNPO_U_diag_apply]
        simp
      simp_rw [hterm]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rfl
  | waitR m a w =>
      dsimp only [isFifoDiag]; simp
  | waitL m a w =>
      dsimp only [isFifoDiag]; simp

private lemma fifo_one_add_mul_le_pow {δ : ℝ} (hδ : 0 ≤ δ) :
    ∀ m : ℕ, 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m
  | 0 => by simp
  | m + 1 => by
      have ih := fifo_one_add_mul_le_pow hδ m
      have hm : 0 ≤ (m : ℝ) * δ ^ 2 := by positivity
      calc
        1 + ((m + 1 : ℕ) : ℝ) * δ = (1 + (m : ℝ) * δ) * (1 + δ) - (m : ℝ) * δ ^ 2 := by
          push_cast; ring
        _ ≤ (1 + (m : ℝ) * δ) * (1 + δ) := by linarith
        _ ≤ (1 + δ) ^ m * (1 + δ) := mul_le_mul_of_nonneg_right ih (by linarith)
        _ = (1 + δ) ^ (m + 1) := (pow_succ _ _).symm

/-- **Exact Attained Maximum Right Eigenvalue of `attainedFifoNPO V g₀ P`**:
For every finite vertex type `V` with `2 ≤ |V|`, designated symbol `g₀ : V`, and period parameter
`P : ℕ`, `objectiveOp (attainedFifoNPO V g₀ P)` attains exact maximum real right eigenvalue
`fifoMaxEigenvalue V P = |V|^{P / (P + 1)}`. -/
theorem attainedFifoNPO_hasMaxRightEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (hk2 : 2 ≤ Fintype.card V) (g₀ : V) (P : ℕ) :
    HasMaxRightEigenvalue (objectiveOp (attainedFifoNPO V g₀ P)) (fifoMaxEigenvalue V P) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let op := attainedFifoNPO V g₀ P
  let k : ℝ := (Fintype.card V : ℝ)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  let Λ : ℝ := fifoMaxEigenvalue V P
  have hΛ_pos : 0 < Λ := fifoMaxEigenvalue_pos P
  let ψ : L2Seq (FifoState V) := ⟨fifoEigFun V P, memℓp_fifoEigFun V hk2 P⟩
  have hψ_ne : ψ ≠ 0 := by
    intro h0
    have h1 : ψ (.diag 0) = (0 : L2Seq (FifoState V)) (.diag 0) :=
      congrArg (fun f => f (.diag 0)) h0
    have hval : ψ (.diag 0) = 1 := by
      change fifoEigFun V P (.diag 0) = 1
      simp [fifoEigFun]
    rw [hval] at h1
    exact one_ne_zero h1
  have hMψ : objectiveOp op ψ = (Λ : ℂ) • ψ := by
    apply lp.ext; funext s
    rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, objectiveOp_attainedFifoNPO_apply]
    cases s with
    | diag m =>
        change ((allowedSymbols g₀ P m).card : ℂ) *
            (((Λ ^ (m + 1) / (k ^ (expCount P (m + 1)))) : ℝ) : ℂ) =
          (Λ : ℂ) * (((Λ ^ m / (k ^ (expCount P m))) : ℝ) : ℂ)
        have hcard_pow :
            ((allowedSymbols g₀ P m).card : ℝ) * k ^ (expCount P m) =
              k ^ (expCount P (m + 1)) := by
          dsimp only [k]
          exact_mod_cast card_allowedSymbols_mul_pow g₀ P m
        have hk_ne1 : k ^ (expCount P m) ≠ 0 := pow_ne_zero _ hk_pos.ne'
        have hk_ne2 : k ^ (expCount P (m + 1)) ≠ 0 := pow_ne_zero _ hk_pos.ne'
        have hcard_ne : ((allowedSymbols g₀ P m).card : ℝ) ≠ 0 := by
          intro h0; rw [h0, zero_mul] at hcard_pow; exact hk_ne2 hcard_pow.symm
        have hreal :
            ((allowedSymbols g₀ P m).card : ℝ) * (Λ ^ (m + 1) / k ^ (expCount P (m + 1))) =
              Λ * (Λ ^ m / k ^ (expCount P m)) := by
          rw [← hcard_pow, pow_succ']
          field_simp [hk_ne1, hk_ne2, hcard_ne]
        exact_mod_cast hreal
    | waitR _ _ _ =>
        change (0 : ℂ) = (Λ : ℂ) * 0; simp
    | waitL _ _ _ =>
        change (0 : ℂ) = (Λ : ℂ) * 0; simp
  refine ⟨Or.inr ⟨hΛ_pos, ψ, hψ_ne, hMψ⟩, ?_⟩
  rintro mu (rfl | ⟨hmupos, ϕ, hϕ_ne, hMϕ⟩)
  · exact hΛ_pos.le
  · by_contra hgt
    have hmu_gt : Λ < mu := lt_of_not_ge hgt
    have hmu_c_ne : (mu : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hmupos.ne'
    have hϕ_coord_le : ∀ s : FifoState V, ‖ϕ s‖ ≤ ‖ϕ‖ := by
      intro s
      have h1 := lp.sum_rpow_le_norm_rpow fifo_two_toReal_pos ϕ {s}
      rw [Finset.sum_singleton, fifo_two_toReal, Real.rpow_two, Real.rpow_two] at h1
      exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1
    let F : ℕ → ℝ := fun n => k ^ (expCount P n) * ‖ϕ (.diag n)‖
    have hF_step : ∀ n : ℕ, F (n + 1) = mu * F n := by
      intro n
      have hEq : (objectiveOp op ϕ) (.diag n) = ((mu : ℂ) • ϕ) (.diag n) :=
        congrArg (fun f => f (.diag n)) hMϕ
      rw [objectiveOp_attainedFifoNPO_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at hEq
      have hnorm := congrArg norm hEq
      rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_real,
          Real.norm_of_nonneg hmupos.le] at hnorm
      have hcard_pow :
          ((allowedSymbols g₀ P n).card : ℝ) * k ^ (expCount P n) =
            k ^ (expCount P (n + 1)) := by
        dsimp only [k]
        exact_mod_cast card_allowedSymbols_mul_pow g₀ P n
      dsimp only [F]
      calc
        k ^ (expCount P (n + 1)) * ‖ϕ (.diag (n + 1))‖
            = (((allowedSymbols g₀ P n).card : ℝ) * k ^ (expCount P n)) *
                ‖ϕ (.diag (n + 1))‖ := by rw [← hcard_pow]
        _ = k ^ (expCount P n) * (((allowedSymbols g₀ P n).card : ℝ) *
              ‖ϕ (.diag (n + 1))‖) := by ring
        _ = k ^ (expCount P n) * (mu * ‖ϕ (.diag n)‖) := by rw [hnorm]
        _ = mu * (k ^ (expCount P n) * ‖ϕ (.diag n)‖) := by ring
    have hF_iter : ∀ n : ℕ, F n = mu ^ n * F 0 := by
      intro n
      induction n with
      | zero => simp
      | succ t ih => rw [hF_step t, ih, pow_succ']; ring
    have hF0_pos : 0 < F 0 := by
      have hF0_nn : 0 ≤ F 0 := by dsimp only [F]; positivity
      refine lt_of_le_of_ne hF0_nn fun h0 => hϕ_ne ?_
      apply lp.ext; funext s
      rw [lp.coeFn_zero, Pi.zero_apply]
      cases s with
      | diag n =>
          have hFn : F n = 0 := by rw [hF_iter n, ← h0, mul_zero]
          dsimp only [F] at hFn
          have hkn_ne : k ^ (expCount P n) ≠ 0 := pow_ne_zero _ hk_pos.ne'
          exact norm_eq_zero.mp ((mul_eq_zero.mp hFn).resolve_left hkn_ne)
      | waitR m a w =>
          have hEq : (objectiveOp op ϕ) (.waitR m a w) = ((mu : ℂ) • ϕ) (.waitR m a w) :=
            congrArg (fun f => f (.waitR m a w)) hMϕ
          rw [objectiveOp_attainedFifoNPO_apply, lp.coeFn_smul, Pi.smul_apply,
              smul_eq_mul] at hEq
          exact (mul_eq_zero.mp hEq.symm).resolve_left hmu_c_ne
      | waitL m a w =>
          have hEq : (objectiveOp op ϕ) (.waitL m a w) = ((mu : ℂ) • ϕ) (.waitL m a w) :=
            congrArg (fun f => f (.waitL m a w)) hMϕ
          rw [objectiveOp_attainedFifoNPO_apply, lp.coeFn_smul, Pi.smul_apply,
              smul_eq_mul] at hEq
          exact (mul_eq_zero.mp hEq.symm).resolve_left hmu_c_ne
    have hpow_gt : k ^ P < mu ^ (P + 1) := by
      rw [← fifoMaxEigenvalue_pow_succ V P]
      exact pow_lt_pow_left₀ hmu_gt hΛ_pos.le (Nat.succ_ne_zero P)
    let ρ : ℝ := mu ^ (P + 1) / (k ^ P)
    have hρ_gt1 : 1 < ρ := (one_lt_div (pow_pos hk_pos P)).mpr hpow_gt
    let δ : ℝ := ρ - 1
    have hδ_pos : 0 < δ := sub_pos.mpr hρ_gt1
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt (2 * k / δ)
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt (‖ϕ‖ / F 0)
    let m : ℕ := max 1 (max m₁ m₂)
    let n : ℕ := (P + 1) * m ^ 2
    have hbound_n : mu ^ n * F 0 ≤ ‖ϕ‖ * k ^ (expCount P n) := by
      calc
        mu ^ n * F 0 = F n := (hF_iter n).symm
        _ = k ^ (expCount P n) * ‖ϕ (.diag n)‖ := rfl
        _ ≤ k ^ (expCount P n) * ‖ϕ‖ :=
              mul_le_mul_of_nonneg_left (hϕ_coord_le (.diag n)) (by positivity)
        _ = ‖ϕ‖ * k ^ (expCount P n) := mul_comm _ _
    have hρ_m : 2 * k ≤ ρ ^ m := by
      have hm_ge1 : m₁ ≤ m := le_trans (le_max_left m₁ m₂) (le_max_right _ _)
      have hm_δ : 2 * k < (m : ℝ) * δ := by
        have h1 : 2 * k < (m₁ : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hm₁
        have h2 : (m₁ : ℝ) * δ ≤ (m : ℝ) * δ :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_ge1) hδ_pos.le
        linarith
      have hbern := fifo_one_add_mul_le_pow hδ_pos.le m
      have hρ_eq : 1 + δ = ρ := by simp [δ]
      rw [hρ_eq] at hbern
      linarith
    have hρ_msq : (2 : ℝ) ^ m * k ^ m ≤ ρ ^ (m ^ 2) := by
      calc
        (2 : ℝ) ^ m * k ^ m = (2 * k) ^ m := (mul_pow 2 k m).symm
        _ ≤ (ρ ^ m) ^ m := pow_le_pow_left₀ (by positivity) hρ_m m
        _ = ρ ^ (m ^ 2) := by rw [← pow_mul, sq]
    have hmu_n : mu ^ n = ρ ^ (m ^ 2) * (k ^ P) ^ (m ^ 2) := by
      have h1 : mu ^ n = (mu ^ (P + 1)) ^ (m ^ 2) := by
        dsimp only [n]; rw [pow_mul]
      have h2 : ρ * k ^ P = mu ^ (P + 1) := div_mul_cancel₀ _ (pow_ne_zero P hk_pos.ne')
      rw [h1, ← h2, mul_pow]
    have hexp_n : k ^ (expCount P n) = (k ^ P) ^ (m ^ 2) * k ^ m := by
      dsimp only [n]; rw [expCount_mul_sq, pow_add, pow_mul]
    rw [hmu_n, hexp_n] at hbound_n
    have hcancel_pos : (0 : ℝ) < (k ^ P) ^ (m ^ 2) * k ^ m := by positivity
    have h2m_F : (2 : ℝ) ^ m * F 0 ≤ ‖ϕ‖ := by
      have hlow : ((2 : ℝ) ^ m * F 0) * ((k ^ P) ^ (m ^ 2) * k ^ m) ≤
          ‖ϕ‖ * ((k ^ P) ^ (m ^ 2) * k ^ m) := by
        calc
          ((2 : ℝ) ^ m * F 0) * ((k ^ P) ^ (m ^ 2) * k ^ m)
              = ((2 : ℝ) ^ m * k ^ m) * ((k ^ P) ^ (m ^ 2) * F 0) := by ring
          _ ≤ ρ ^ (m ^ 2) * ((k ^ P) ^ (m ^ 2) * F 0) :=
                mul_le_mul_of_nonneg_right hρ_msq (by positivity)
          _ = ρ ^ (m ^ 2) * (k ^ P) ^ (m ^ 2) * F 0 := by ring
          _ ≤ ‖ϕ‖ * ((k ^ P) ^ (m ^ 2) * k ^ m) := hbound_n
      exact le_of_mul_le_mul_right hlow hcancel_pos
    have h2m_gt : ‖ϕ‖ < (2 : ℝ) ^ m * F 0 := by
      have hm_ge2 : m₂ ≤ m := le_trans (le_max_right m₁ m₂) (le_max_right _ _)
      have hm2_gt : ‖ϕ‖ < (m₂ : ℝ) * F 0 := (div_lt_iff₀ hF0_pos).mp hm₂
      have hm_gt : ‖ϕ‖ < (m : ℝ) * F 0 :=
        lt_of_lt_of_le hm2_gt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm_ge2) hF0_pos.le)
      have hbern2 : 1 + (m : ℝ) * 1 ≤ (1 + (1 : ℝ)) ^ m :=
        fifo_one_add_mul_le_pow zero_le_one m
      have h2m_ge : (m : ℝ) ≤ (2 : ℝ) ^ m := by norm_num at hbern2; linarith
      exact lt_of_lt_of_le hm_gt (mul_le_mul_of_nonneg_right h2m_ge hF0_pos.le)
    linarith

/-- Appendix-C Hermitianized corollary of `attainedFifoNPO_hasMaxRightEigenvalue`. -/
theorem attainedFifoNPO_hasMaxHermitianSqEigenvalue {V : Type*} [Fintype V] [DecidableEq V]
    (hk2 : 2 ≤ Fintype.card V) (g₀ : V) (P : ℕ) :
    HasMaxHermitianSqEigenvalue (objectiveOp (attainedFifoNPO V g₀ P)) (fifoMaxEigenvalue V P) :=
  hasMaxRightEigenvalue_iff_hasMaxHermitianSqEigenvalue.mp
    (attainedFifoNPO_hasMaxRightEigenvalue hk2 g₀ P)

/-! ## Exact commuting-operator value `= |V|` and refutation of Meiburg's Conjecture 1 -/

private lemma card_le_of_forall_fifoMaxEigenvalue_le {k : ℕ} (hk2 : 2 ≤ k) {val : ℝ}
    (hall : ∀ P : ℕ, fifoMaxEigenvalue (Fin k) P ≤ val) :
    (k : ℝ) ≤ val := by
  by_contra hlt
  have hlt' : val < (k : ℝ) := lt_of_not_ge hlt
  have h1_lt : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  let M : ℝ := max 1 val
  have hM_ge1 : 1 ≤ M := le_max_left 1 val
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one hM_ge1
  have hM_lt : M < (k : ℝ) := max_lt h1_lt hlt'
  have hpow_le : ∀ P : ℕ, ((k : ℝ) / M) ^ P ≤ M := by
    intro P
    have : Nonempty (Fin k) := ⟨⟨0, by omega⟩⟩
    have hΛ_le : fifoMaxEigenvalue (Fin k) P ≤ M := le_trans (hall P) (le_max_right 1 val)
    have hΛ_pos : 0 ≤ fifoMaxEigenvalue (Fin k) P := (fifoMaxEigenvalue_pos P).le
    have h1 : (fifoMaxEigenvalue (Fin k) P) ^ (P + 1) ≤ M ^ (P + 1) :=
      pow_le_pow_left₀ hΛ_pos hΛ_le _
    rw [fifoMaxEigenvalue_pow_succ, Fintype.card_fin, pow_succ'] at h1
    rw [div_pow, div_le_iff₀ (pow_pos hM_pos P)]
    exact h1
  have hdiv_le1 : (k : ℝ) / M ≤ 1 := le_one_of_pow_le hpow_le
  have hk_le : (k : ℝ) ≤ M := by
    have := (div_le_iff₀ hM_pos).mp hdiv_le1
    linarith
  linarith

/-- **Exact Forward-Closed Commuting-Operator Value on Every Nonempty Finite Simple Graph**:
For **every** nonempty finite simple graph `G : SimpleGraph V`,
`meiburgForwardCommutingValue G = |V|` (independent of the edge set of `G`). -/
theorem meiburgForwardCommutingValue_eq_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    meiburgForwardCommutingValue G = (Fintype.card V : ℝ) := by
  refine le_antisymm (meiburgForwardCommutingValue_le_card G) ?_
  classical
  let k : ℕ := Fintype.card V
  have hk1 : 1 ≤ k := Fintype.card_pos
  rcases eq_or_lt_of_le hk1 with h1 | hk_gt1
  · have hcard1 : (Fintype.card V : ℝ) = 1 := by
      have : Fintype.card V = 1 := h1.symm
      exact_mod_cast this
    rw [hcard1]
    exact le_csSup (bddAbove_forwardCommutingScoreSet G)
      (forwardFiniteTensorScoreSet_subset_commuting G (one_mem_finiteTensorScoreSets G).1)
  · have hk2 : 2 ≤ k := hk_gt1
    let e : V ≃ Fin k := Fintype.equivFin V
    let g₀ : Fin k := ⟨0, by omega⟩
    have hcard_fin : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk2
    refine card_le_of_forall_fifoMaxEigenvalue_le hk2 fun P => ?_
    have hval' := (attainedFifoNPO_valid (V := Fin k) g₀ P (⊤ : SimpleGraph (Fin k))).1
    let opV : MeiburgNPOOperatorData V (L2Seq (FifoState (Fin k))) :=
      reindexNPO e (attainedFifoNPO (Fin k) g₀ P)
    have hvalidV : IsMeiburgForwardNPO G opV :=
      { left :=
          { comm := fun g h => hval'.1.comm (e g) (e h)
            prod_eq := fun g h => hval'.1.prod_eq (e g) (e h)
            ul_dom_le := fun g => hval'.1.ul_dom_le (e g)
            ul_cod_le := fun g => hval'.1.ul_cod_le (e g)
            ul_partialIso := fun g => hval'.1.ul_partialIso (e g)
            ur_dom_le := fun h => hval'.1.ur_dom_le (e h)
            ur_cod_le := fun h => hval'.1.ur_cod_le (e h)
            ur_partialIso := fun h => hval'.1.ur_partialIso (e h)
            swap_selfAdjoint := hval'.1.swap_selfAdjoint
            swap_sq := hval'.1.swap_sq
            swap_intertwine := fun g => hval'.1.swap_intertwine (e g)
            diag_selfAdjoint := hval'.1.diag_selfAdjoint
            diag_idem := hval'.1.diag_idem
            final_selfAdjoint := hval'.1.final_selfAdjoint
            final_idem := hval'.1.final_idem
            swap_comm_diag := hval'.1.swap_comm_diag
            swap_comm_final := hval'.1.swap_comm_final
            diag_comm_final := hval'.1.diag_comm_final
            diag_le_final := hval'.1.diag_le_final
            diag_closed := fun g => hval'.1.diag_closed (e g)
            confusable_orth := fun g h hadj =>
              hval'.1.confusable_orth (e g) (e h) (e.injective.ne (G.ne_of_adj hadj)) }
        right :=
          ⟨fun g => hval'.2.1 (e g),
           fun g h hadj => hval'.2.2 (e g) (e h) (e.injective.ne (G.ne_of_adj hadj))⟩ }
    have hscore : HasMaxHermitianSqEigenvalue (objectiveOp opV) (fifoMaxEigenvalue (Fin k) P) := by
      rw [objectiveOp_reindexNPO e (attainedFifoNPO (Fin k) g₀ P)]
      exact attainedFifoNPO_hasMaxHermitianSqEigenvalue hcard_fin g₀ P
    have hmem : fifoMaxEigenvalue (Fin k) P ∈ forwardCommutingScoreSet G :=
      Or.inr ⟨L2Seq (FifoState (Fin k)), inferInstance, inferInstance, inferInstance,
        opV, hvalidV, hscore⟩
    exact le_csSup (bddAbove_forwardCommutingScoreSet G) hmem

/-- **Exact Backwards-Closed Commuting-Operator Value on Every Nonempty Finite Simple Graph**:
For **every** nonempty finite simple graph `G : SimpleGraph V`,
`meiburgBackwardCommutingValue G = |V|` (independent of the edge set of `G`). -/
theorem meiburgBackwardCommutingValue_eq_card {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) :
    meiburgBackwardCommutingValue G = (Fintype.card V : ℝ) := by
  refine le_antisymm (meiburgBackwardCommutingValue_le_card G) ?_
  classical
  let k : ℕ := Fintype.card V
  have hk1 : 1 ≤ k := Fintype.card_pos
  rcases eq_or_lt_of_le hk1 with h1 | hk_gt1
  · have hcard1 : (Fintype.card V : ℝ) = 1 := by
      have : Fintype.card V = 1 := h1.symm
      exact_mod_cast this
    rw [hcard1]
    exact le_csSup (bddAbove_backwardCommutingScoreSet G)
      (backwardFiniteTensorScoreSet_subset_commuting G (one_mem_finiteTensorScoreSets G).2)
  · have hk2 : 2 ≤ k := hk_gt1
    let e : V ≃ Fin k := Fintype.equivFin V
    let g₀ : Fin k := ⟨0, by omega⟩
    have hcard_fin : 2 ≤ Fintype.card (Fin k) := by simpa [Fintype.card_fin] using hk2
    refine card_le_of_forall_fifoMaxEigenvalue_le hk2 fun P => ?_
    have hval' := (attainedFifoNPO_valid (V := Fin k) g₀ P (⊤ : SimpleGraph (Fin k))).2
    let opV : MeiburgNPOOperatorData V (L2Seq (FifoState (Fin k))) :=
      reindexNPO e (attainedFifoNPO (Fin k) g₀ P)
    have hvalidV : IsMeiburgBackwardNPO G opV :=
      { left :=
          { comm := fun g h => hval'.1.comm (e g) (e h)
            prod_eq := fun g h => hval'.1.prod_eq (e g) (e h)
            ul_dom_le := fun g => hval'.1.ul_dom_le (e g)
            ul_cod_le := fun g => hval'.1.ul_cod_le (e g)
            ul_partialIso := fun g => hval'.1.ul_partialIso (e g)
            ur_dom_le := fun h => hval'.1.ur_dom_le (e h)
            ur_cod_le := fun h => hval'.1.ur_cod_le (e h)
            ur_partialIso := fun h => hval'.1.ur_partialIso (e h)
            swap_selfAdjoint := hval'.1.swap_selfAdjoint
            swap_sq := hval'.1.swap_sq
            swap_intertwine := fun g => hval'.1.swap_intertwine (e g)
            diag_selfAdjoint := hval'.1.diag_selfAdjoint
            diag_idem := hval'.1.diag_idem
            final_selfAdjoint := hval'.1.final_selfAdjoint
            final_idem := hval'.1.final_idem
            swap_comm_diag := hval'.1.swap_comm_diag
            swap_comm_final := hval'.1.swap_comm_final
            diag_comm_final := hval'.1.diag_comm_final
            diag_le_final := hval'.1.diag_le_final
            diag_closed := fun g => hval'.1.diag_closed (e g)
            confusable_orth := fun g h hadj =>
              hval'.1.confusable_orth (e g) (e h) (e.injective.ne (G.ne_of_adj hadj)) }
        right :=
          ⟨fun g => hval'.2.1 (e g),
           fun g h hadj => hval'.2.2 (e g) (e h) (e.injective.ne (G.ne_of_adj hadj))⟩ }
    have hscore : HasMaxHermitianSqEigenvalue (objectiveOp opV) (fifoMaxEigenvalue (Fin k) P) := by
      rw [objectiveOp_reindexNPO e (attainedFifoNPO (Fin k) g₀ P)]
      exact attainedFifoNPO_hasMaxHermitianSqEigenvalue hcard_fin g₀ P
    have hmem : fifoMaxEigenvalue (Fin k) P ∈ backwardCommutingScoreSet G :=
      Or.inr ⟨L2Seq (FifoState (Fin k)), inferInstance, inferInstance, inferInstance,
        opV, hvalidV, hscore⟩
    exact le_csSup (bddAbove_backwardCommutingScoreSet G) hmem

/-- **Refutation of Meiburg's Conjecture 1 Under the Unmixed NPO Model and Exact Three-Tier
Separation on Complete Graphs (`1 < √|V| < |V|`)**
(Meiburg, *IEEE Trans. Inform. Theory* **71**(5), 3305–3316, May 2025, Section 6.5, Conjecture 1,
evaluated under the unmixed Section 6.4.1 / Appendix B partial-isometry transition constraints):
For every finite vertex type `V` with `2 ≤ |V|`, on `(⊤ : SimpleGraph V)`:
1. `meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1` (`= shannonCapacity ⊤`),
2. `meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) = √|V|`,
3. `meiburgForwardCommutingValue (⊤ : SimpleGraph V) = |V|` and
   `meiburgBackwardCommutingValue (⊤ : SimpleGraph V) = |V|`, and
`1 = meiburgForwardFiniteTensorValue ⊤ < meiburgForwardSpatialTensorValue ⊤ <
  meiburgForwardCommutingValue ⊤`. -/
theorem meiburg_unmixed_conjecture1_spatial_vs_commuting_refuted {V : Type*} [Fintype V]
    (hV : 2 ≤ Fintype.card V) :
    meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 ∧
      meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) = Real.sqrt (Fintype.card V : ℝ) ∧
      meiburgForwardCommutingValue (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) ∧
      meiburgBackwardCommutingValue (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) ∧
      meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) <
        meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) ∧
      meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) <
        meiburgForwardCommutingValue (⊤ : SimpleGraph V) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hfin : meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) = 1 :=
    meiburgForwardFiniteTensorValue_top_eq_one
  have hspat : meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) =
      Real.sqrt (Fintype.card V : ℝ) :=
    meiburgForwardSpatialTensorValue_top_eq_sqrt_card
  have hcommF : meiburgForwardCommutingValue (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) :=
    meiburgForwardCommutingValue_eq_card (⊤ : SimpleGraph V)
  have hcommB : meiburgBackwardCommutingValue (⊤ : SimpleGraph V) = (Fintype.card V : ℝ) :=
    meiburgBackwardCommutingValue_eq_card (⊤ : SimpleGraph V)
  have hx1 : (1 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast (by omega : 1 < Fintype.card V)
  have hx_pos : (0 : ℝ) < (Fintype.card V : ℝ) := lt_trans zero_lt_one hx1
  have hlt1 : meiburgForwardFiniteTensorValue (⊤ : SimpleGraph V) <
      meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) := by
    rw [hfin, hspat]
    have hsq1 : (1 : ℝ) ^ 2 < (Real.sqrt (Fintype.card V : ℝ)) ^ 2 := by
      rw [one_pow, Real.sq_sqrt hx_pos.le]; exact hx1
    exact (sq_lt_sq₀ zero_le_one (Real.sqrt_nonneg _)).mp hsq1
  have hlt2 : meiburgForwardSpatialTensorValue (⊤ : SimpleGraph V) <
      meiburgForwardCommutingValue (⊤ : SimpleGraph V) := by
    rw [hspat, hcommF]
    have hsq2 : (Real.sqrt (Fintype.card V : ℝ)) ^ 2 < (Fintype.card V : ℝ) ^ 2 := by
      rw [Real.sq_sqrt hx_pos.le]; nlinarith
    exact (sq_lt_sq₀ (Real.sqrt_nonneg _) hx_pos.le).mp hsq2
  exact ⟨hfin, hspat, hcommF, hcommB, hlt1, hlt2⟩

end

end TruthMines.Results.ShannonCapacityComputability
