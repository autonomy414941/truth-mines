import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.Ring

/-!
# Squarefree Algebra `R[X₁, ..., Xₘ] / (Xᵢ²)` via Finset Functions

We model the squarefree commutative algebra `A = R[X₁, ..., Xₘ] / (Xᵢ²)` directly as
`SqFree m R := Finset (Fin m) → R`, where `f S` is the coefficient of `X_S = ∏ i ∈ S, Xᵢ`.
Multiplication by a linear form `L = ∑ i, L i * Xᵢ` is the linear operator

    (mulLin L f) S = ∑ i ∈ S, L i * f (S.erase i).

This avoids quotient-ring boilerplate and makes commutativity, the `k!`-subset formula for
`(mulLin L)^[k]`, characteristic-`p` nilpotency `(mulLin L)^[p] = 0`, unipotent invariance of
`∏ b, (mulLin L_b)^[p - 1]`, and variable rescaling immediate Finset identities.
-/

namespace TruthMines.FrobeniusBidegreeNrcBarrier

open Finset

section SqFree

variable {m : ℕ} {R : Type*} [CommRing R]

/-- Elements of `R[X₁, ..., Xₘ] / (Xᵢ²)` represented by their squarefree coefficients. -/
abbrev SqFree (m : ℕ) (R : Type*) := Finset (Fin m) → R

/-- The multiplicative identity `1 = X_∅` in `SqFree m R`. -/
def sqOne : SqFree m R :=
  fun S => if S = ∅ then 1 else 0

/-- Multiplication by the linear form `L = ∑ i, L i * Xᵢ` in `R[X₁, ..., Xₘ] / (Xᵢ²)`. -/
def mulLin (L : Fin m → R) (f : SqFree m R) : SqFree m R :=
  fun S => ∑ i ∈ S, L i * f (S.erase i)

/-- Diagonal variable rescaling `Xᵢ ↦ w i * Xᵢ`. -/
def scaleSq (w : Fin m → R) (f : SqFree m R) : SqFree m R :=
  fun S => (∏ i ∈ S, w i) * f S

/-- Multiplication by the monomial `X_T` in `R[X₁, ..., Xₘ] / (Xᵢ²)`. -/
def mulMonomial (T : Finset (Fin m)) (f : SqFree m R) : SqFree m R :=
  fun S => if T ⊆ S then f (S \ T) else 0

theorem mulLin_zero (f : SqFree m R) : mulLin (0 : Fin m → R) f = 0 := by
  ext S; simp [mulLin]

theorem mulLin_map_zero (L : Fin m → R) : mulLin L (0 : SqFree m R) = 0 := by
  ext S; simp [mulLin]

theorem mulLin_map_add (L : Fin m → R) (f g : SqFree m R) :
    mulLin L (f + g) = mulLin L f + mulLin L g := by
  ext S
  simp [mulLin, mul_add, Finset.sum_add_distrib]

theorem mulLin_map_smul (L : Fin m → R) (a : R) (f : SqFree m R) :
    mulLin L (a • f) = a • mulLin L f := by
  ext S
  simp only [mulLin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem mulLin_add (L₁ L₂ : Fin m → R) (f : SqFree m R) :
    mulLin (L₁ + L₂) f = mulLin L₁ f + mulLin L₂ f := by
  ext S
  simp [mulLin, add_mul, Finset.sum_add_distrib]

theorem mulLin_smul (a : R) (L : Fin m → R) (f : SqFree m R) :
    mulLin (a • L) f = a • mulLin L f := by
  ext S
  simp only [mulLin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem mulLin_sum {ι : Type*} (s : Finset ι) (L : ι → Fin m → R) (f : SqFree m R) :
    mulLin (fun i => ∑ a ∈ s, L a i) f = ∑ a ∈ s, mulLin (L a) f := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext S; simp [mulLin]
  | insert a s ha ih =>
    have hfun : (fun i => ∑ b ∈ insert a s, L b i) = L a + fun i => ∑ b ∈ s, L b i := by
      ext i; simp [Finset.sum_insert ha]
    rw [hfun, mulLin_add, ih, Finset.sum_insert ha]

theorem mulLin_comm (L₁ L₂ : Fin m → R) (f : SqFree m R) :
    mulLin L₁ (mulLin L₂ f) = mulLin L₂ (mulLin L₁ f) := by
  ext S
  simp only [mulLin, Finset.mul_sum]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
  · intro p₁ _ p₂ _ h
    have h1 : p₁.2 = p₂.2 := congrArg Sigma.fst h
    have h2 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
    exact Sigma.ext h2 (heq_of_eq h1)
  · intro p hp
    refine ⟨⟨p.2, p.1⟩, ?_, rfl⟩
    simp only [Finset.mem_sigma, Finset.mem_erase] at hp ⊢
    exact ⟨hp.2.2, hp.2.1.symm, hp.1⟩
  · intro p _
    rw [Finset.erase_right_comm]
    ring

/-- Linear-map wrapper for `mulLin L`. -/
def mulLinLM (L : Fin m → R) : SqFree m R →ₗ[R] SqFree m R where
  toFun := mulLin L
  map_add' := mulLin_map_add L
  map_smul' := mulLin_map_smul L

theorem mulLinLM_apply (L : Fin m → R) (f : SqFree m R) : mulLinLM L f = mulLin L f := rfl

theorem mulLinLM_add (L₁ L₂ : Fin m → R) :
    mulLinLM (L₁ + L₂) = mulLinLM L₁ + mulLinLM L₂ :=
  LinearMap.ext fun f => mulLin_add L₁ L₂ f

theorem mulLinLM_smul (a : R) (L : Fin m → R) :
    mulLinLM (a • L) = a • mulLinLM L :=
  LinearMap.ext fun f => mulLin_smul a L f

theorem mulLinLM_comm (L₁ L₂ : Fin m → R) :
    Commute (mulLinLM L₁) (mulLinLM L₂) :=
  LinearMap.ext fun f => mulLin_comm L₁ L₂ f

theorem mulLinLM_pow_apply (L : Fin m → R) (k : ℕ) (f : SqFree m R) :
    ((mulLinLM L) ^ k) f = (mulLin L)^[k] f := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, Function.iterate_succ_apply']
    rfl

theorem mulLin_iterate_comm (L₁ L₂ : Fin m → R) (k₁ k₂ : ℕ) (f : SqFree m R) :
    (mulLin L₁)^[k₁] ((mulLin L₂)^[k₂] f) = (mulLin L₂)^[k₂] ((mulLin L₁)^[k₁] f) := by
  rw [← mulLinLM_pow_apply, ← mulLinLM_pow_apply, ← mulLinLM_pow_apply, ← mulLinLM_pow_apply]
  have h := ((mulLinLM_comm L₁ L₂).pow_left k₁).pow_right k₂
  exact congrFun (congrArg DFunLike.coe h) f

/-- Exact `k!`-subset formula for `(mulLin L)^[k] f`. -/
theorem mulLin_iterate_apply (L : Fin m → R) (k : ℕ) (f : SqFree m R) (S : Finset (Fin m)) :
    (mulLin L)^[k] f S =
      ∑ t ∈ S.powersetCard k, (k.factorial : R) * (∏ i ∈ t, L i) * f (S \ t) := by
  induction k generalizing S with
  | zero =>
    simp [Finset.powersetCard_zero]
  | succ k ih =>
    rw [Function.iterate_succ_apply', mulLin]
    simp_rw [ih]
    have hstep :
        ∑ i ∈ S, L i * ∑ t' ∈ (S.erase i).powersetCard k,
            (k.factorial : R) * (∏ j ∈ t', L j) * f ((S.erase i) \ t') =
        ∑ t ∈ S.powersetCard (k + 1),
            ∑ i ∈ t, (k.factorial : R) * (∏ j ∈ t, L j) * f (S \ t) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_sigma', Finset.sum_sigma']
      refine Finset.sum_bij
        (fun p _ => ⟨insert p.1 p.2, p.1⟩) ?_ ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase] at hp ⊢
        refine ⟨⟨Finset.insert_subset hp.1 hp.2.1.1, ?_⟩, Finset.mem_insert_self _ _⟩
        rw [Finset.card_insert_of_notMem hp.2.1.2, hp.2.2]
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase] at hp₁ hp₂
        have h1 : p₁.1 = p₂.1 := by simpa using congrArg Sigma.snd h
        have h2 : insert p₁.1 p₁.2 = insert p₂.1 p₂.2 := by simpa using congrArg Sigma.fst h
        have h3 : p₁.2 = p₂.2 := by
          rw [← Finset.erase_insert hp₁.2.1.2, ← Finset.erase_insert hp₂.2.1.2, h2, h1]
        exact Sigma.ext h1 (heq_of_eq h3)
      · intro q hq
        simp only [Finset.mem_sigma, Finset.mem_powersetCard] at hq
        refine ⟨⟨q.2, q.1.erase q.2⟩, ?_, ?_⟩
        · simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase]
          refine ⟨hq.1.1 hq.2, ⟨?_, Finset.notMem_erase _ _⟩, ?_⟩
          · exact (Finset.erase_subset_erase q.2 hq.1.1).trans (Finset.erase_subset _ _)
          · rw [Finset.card_erase_of_mem hq.2, hq.1.2]; omega
        · ext
          · simp [Finset.insert_erase hq.2]
          · rfl
      · intro p hp
        simp only [Finset.mem_sigma, Finset.mem_powersetCard, Finset.subset_erase] at hp
        have hprod : ∏ j ∈ insert p.1 p.2, L j = L p.1 * ∏ j ∈ p.2, L j :=
          Finset.prod_insert hp.2.1.2
        have hsdiff : S \ insert p.1 p.2 = (S.erase p.1) \ p.2 := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase, not_or]
          tauto
        rw [hprod, hsdiff]
        ring
    rw [hstep]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Finset.sum_const, (Finset.mem_powersetCard.mp ht).2, nsmul_eq_mul]
    rw [Nat.factorial_succ, Nat.cast_mul]
    ring

/-- Characteristic-`p` nilpotency: `(mulLin L)^[p] = 0` in characteristic `p ≥ 1`. -/
theorem mulLin_iterate_charP (p : ℕ) [CharP R p] (hp : p ≠ 0) (L : Fin m → R) (f : SqFree m R) :
    (mulLin L)^[p] f = 0 := by
  ext S
  rw [mulLin_iterate_apply]
  have hp0 : (p.factorial : R) = 0 :=
    (CharP.cast_eq_zero_iff R p _).mpr (Nat.dvd_factorial (Nat.pos_of_ne_zero hp) le_rfl)
  simp [hp0]

theorem mulLinLM_pow_charP (p : ℕ) [CharP R p] (hp : p ≠ 0) (L : Fin m → R) :
    (mulLinLM L) ^ p = 0 :=
  LinearMap.ext fun f => by
    rw [mulLinLM_pow_apply, mulLin_iterate_charP p hp L f]
    rfl

/-- Adding a scalar multiple of `L₂` to `L₁` does not change `(mulLin L₁)^(p-1) (mulLin L₂)^(p-1)`. -/
theorem mulLinLM_pow_pred_add_mul (p : ℕ) [CharP R p] (hp : p ≠ 0)
    (L₁ L₂ : Fin m → R) (a : R) :
    (mulLinLM (L₁ + a • L₂)) ^ (p - 1) * (mulLinLM L₂) ^ (p - 1) =
      (mulLinLM L₁) ^ (p - 1) * (mulLinLM L₂) ^ (p - 1) := by
  rw [mulLinLM_add, mulLinLM_smul]
  have hcomm : Commute (mulLinLM L₁) (a • mulLinLM L₂) :=
    (mulLinLM_comm L₁ L₂).smul_right a
  rw [hcomm.add_pow, Finset.sum_mul]
  rw [Finset.sum_eq_single (p - 1)]
  · simp
  · intro k hk hkne
    have hklt : k < p - 1 := by
      have := Finset.mem_range.mp hk
      omega
    have hge : p ≤ (p - 1 - k) + (p - 1) := by omega
    have hzero : (mulLinLM L₂) ^ ((p - 1 - k) + (p - 1)) = 0 := by
      rw [← Nat.add_sub_of_le hge, pow_add, mulLinLM_pow_charP p hp L₂, zero_mul]
    have hpow : (a • mulLinLM L₂) ^ (p - 1 - k) * (mulLinLM L₂) ^ (p - 1) =
        a ^ (p - 1 - k) • ((mulLinLM L₂) ^ ((p - 1 - k) + (p - 1))) := by
      rw [smul_pow, Algebra.smul_mul_assoc, ← pow_add]
    have hcast :
        (((p - 1).choose k : ℕ) : Module.End R (SqFree m R)) * (mulLinLM L₂) ^ (p - 1) =
          (mulLinLM L₂) ^ (p - 1) * (((p - 1).choose k : ℕ) : Module.End R (SqFree m R)) :=
      (Nat.commute_cast _ _).symm.eq
    calc
      (mulLinLM L₁) ^ k * (a • mulLinLM L₂) ^ (p - 1 - k) *
          (((p - 1).choose k : ℕ) : Module.End R (SqFree m R)) * (mulLinLM L₂) ^ (p - 1)
          = (mulLinLM L₁) ^ k * (a • mulLinLM L₂) ^ (p - 1 - k) *
              ((((p - 1).choose k : ℕ) : Module.End R (SqFree m R)) * (mulLinLM L₂) ^ (p - 1)) := by
            rw [mul_assoc]
      _ = (mulLinLM L₁) ^ k * ((a • mulLinLM L₂) ^ (p - 1 - k) * (mulLinLM L₂) ^ (p - 1)) *
            (((p - 1).choose k : ℕ) : Module.End R (SqFree m R)) := by
            rw [hcast]; simp only [mul_assoc]
      _ = 0 := by
            rw [hpow, hzero, smul_zero, mul_zero, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_range.mpr (Nat.lt_succ_self _)))

/-- `scaleSq w` intertwines `mulLin L` with `mulLin (fun i => w i * L i)`. -/
theorem scaleSq_mulLin (w L : Fin m → R) (f : SqFree m R) :
    scaleSq w (mulLin L f) = mulLin (fun i => w i * L i) (scaleSq w f) := by
  ext S
  simp only [scaleSq, mulLin, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.mul_prod_erase S w hi]
  ring

theorem scaleSq_mulLin_iterate (w L : Fin m → R) (k : ℕ) (f : SqFree m R) :
    scaleSq w ((mulLin L)^[k] f) = (mulLin (fun i => w i * L i))^[k] (scaleSq w f) := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', scaleSq_mulLin, ih]

theorem scaleSq_sqOne (w : Fin m → R) : scaleSq w (sqOne : SqFree m R) = sqOne := by
  ext S
  by_cases hS : S = ∅
  · subst hS; simp [scaleSq, sqOne]
  · simp [scaleSq, sqOne, hS]

/-- `mulLin L` commutes with `mulMonomial T` (multiplication by `X_T`). -/
theorem mulLin_mulMonomial (L : Fin m → R) (T : Finset (Fin m)) (f : SqFree m R) :
    mulLin L (mulMonomial T f) = mulMonomial T (mulLin L f) := by
  ext S
  simp only [mulLin, mulMonomial]
  by_cases hT : T ⊆ S
  · simp only [hT, ↓reduceIte]
    calc
      ∑ i ∈ S, L i * (if T ⊆ S.erase i then f ((S.erase i) \ T) else 0)
          = ∑ i ∈ S, if i ∉ T then L i * f ((S \ T).erase i) else 0 := by
            refine Finset.sum_congr rfl fun i hi => ?_
            by_cases hiT : i ∈ T
            · have hnot : ¬ T ⊆ S.erase i := fun h => (Finset.subset_erase.mp h).2 hiT
              simp [hiT, hnot]
            · have hsub : T ⊆ S.erase i := Finset.subset_erase.mpr ⟨hT, hiT⟩
              simp only [hiT, hsub, not_false_eq_true, ↓reduceIte]
              congr 2
              ext x; simp [Finset.mem_sdiff, Finset.mem_erase]; tauto
      _ = ∑ i ∈ S.filter (fun i => i ∉ T), L i * f ((S \ T).erase i) := by
            rw [Finset.sum_filter]
      _ = ∑ i ∈ S \ T, L i * f ((S \ T).erase i) := by
            congr 1; ext x; simp [Finset.mem_sdiff]
  · simp only [hT, ↓reduceIte]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬ T ⊆ S.erase i := fun h => hT (h.trans (Finset.erase_subset _ _))
    simp [hnot]

/-- Helper to peel off one element from `Finset.noncommProd`. -/
theorem noncommProd_eq_mul_erase {ι M : Type*} [DecidableEq ι] [Monoid M]
    (s : Finset ι) (F : ι → M)
    (hcomm : Set.Pairwise (↑s : Set ι) (Function.onFun Commute F))
    {b : ι} (hb : b ∈ s) :
    s.noncommProd F hcomm =
      F b * (s.erase b).noncommProd F (hcomm.mono (by simp)) := by
  have hins : s = insert b (s.erase b) := (Finset.insert_erase hb).symm
  have hcomm' : Set.Pairwise (↑(insert b (s.erase b)) : Set ι) (Function.onFun Commute F) := by
    rwa [← hins]
  calc
    s.noncommProd F hcomm
        = (insert b (s.erase b)).noncommProd F hcomm' :=
          Finset.noncommProd_congr hins (fun _ _ => rfl) hcomm
    _ = F b * (s.erase b).noncommProd F (hcomm'.mono (by simp)) :=
          Finset.noncommProd_insert_of_notMem _ _ _ _ (Finset.notMem_erase b s)

/-- Partial product `∏ b ∈ s, (mulLinLM (L b)) ^ (p - 1)`. -/
def frobeniusSocleOpOn (p e : ℕ) (L : Fin (e + 1) → Fin m → R)
    (s : Finset (Fin (e + 1))) : SqFree m R →ₗ[R] SqFree m R :=
  s.noncommProd
    (fun b => (mulLinLM (L b)) ^ (p - 1))
    (fun b₁ _ b₂ _ _ => ((mulLinLM_comm (L b₁) (L b₂)).pow_left (p - 1)).pow_right (p - 1))

theorem frobeniusSocleOpOn_empty (p e : ℕ) (L : Fin (e + 1) → Fin m → R) :
    frobeniusSocleOpOn p e L ∅ = 1 := by
  unfold frobeniusSocleOpOn
  exact Finset.noncommProd_empty (fun b => (mulLinLM (L b)) ^ (p - 1)) _

theorem frobeniusSocleOpOn_insert (p e : ℕ) (L : Fin (e + 1) → Fin m → R)
    (s : Finset (Fin (e + 1))) {b : Fin (e + 1)} (hb : b ∉ s) :
    frobeniusSocleOpOn p e L (insert b s) =
      (mulLinLM (L b)) ^ (p - 1) * frobeniusSocleOpOn p e L s := by
  unfold frobeniusSocleOpOn
  exact Finset.noncommProd_insert_of_notMem _ _ _ _ hb

theorem frobeniusSocleOpOn_eq_mul_erase (p e : ℕ) (L : Fin (e + 1) → Fin m → R)
    (s : Finset (Fin (e + 1))) {b : Fin (e + 1)} (hb : b ∈ s) :
    frobeniusSocleOpOn p e L s =
      (mulLinLM (L b)) ^ (p - 1) * frobeniusSocleOpOn p e L (s.erase b) := by
  unfold frobeniusSocleOpOn
  exact noncommProd_eq_mul_erase s _ _ hb

theorem frobeniusSocleOpOn_congr (p e : ℕ) (L₁ L₂ : Fin (e + 1) → Fin m → R)
    (s : Finset (Fin (e + 1))) (h : ∀ b ∈ s, L₁ b = L₂ b) :
    frobeniusSocleOpOn p e L₁ s = frobeniusSocleOpOn p e L₂ s := by
  unfold frobeniusSocleOpOn
  refine Finset.noncommProd_congr rfl (fun b hb => ?_) _
  rw [h b hb]

/-- Product of commuting linear operators `(mulLinLM (L b)) ^ (p - 1)` for `b : Fin (e + 1)`. -/
def frobeniusSocleOp (p e : ℕ) (L : Fin (e + 1) → Fin m → R) :
    SqFree m R →ₗ[R] SqFree m R :=
  frobeniusSocleOpOn p e L Finset.univ

/-- The Frobenius socle `Σ = ∏_{b=0}^e L_b^{p-1}` in `SqFree m R`. -/
def frobeniusSocle (p e : ℕ) (L : Fin (e + 1) → Fin m → R) : SqFree m R :=
  frobeniusSocleOp p e L sqOne

/-- Unipotent invariance of `frobeniusSocleOp`: replacing each `L b` by
`L b + ∑ r < b, α b r • L r` preserves the operator `∏ b, (mulLinLM (L b))^(p - 1)`. -/
theorem frobeniusSocleOp_unipotent (p : ℕ) [CharP R p] (hp : p ≠ 0) (e : ℕ)
    (L : Fin (e + 1) → Fin m → R) (α : Fin (e + 1) → Fin (e + 1) → R) :
    frobeniusSocleOp p e (fun b => L b + ∑ r ∈ Finset.univ.filter (· < b), α b r • L r) =
      frobeniusSocleOp p e L := by
  -- Helper: replace the single entry `b` by `L b + a • L r` (for `r ≠ b`).
  have replace_one : ∀ (M : Fin (e + 1) → Fin m → R) (b r : Fin (e + 1)) (hrb : r ≠ b) (a : R),
      frobeniusSocleOp p e (Function.update M b (M b + a • M r)) = frobeniusSocleOp p e M := by
    intro M b r hrb a
    unfold frobeniusSocleOp
    have hb : b ∈ (Finset.univ : Finset (Fin (e + 1))) := Finset.mem_univ b
    have hr : r ∈ (Finset.univ : Finset (Fin (e + 1))).erase b :=
      Finset.mem_erase.mpr ⟨hrb, Finset.mem_univ r⟩
    rw [frobeniusSocleOpOn_eq_mul_erase p e _ _ hb, frobeniusSocleOpOn_eq_mul_erase p e _ _ hb]
    rw [frobeniusSocleOpOn_eq_mul_erase p e _ _ hr, frobeniusSocleOpOn_eq_mul_erase p e _ _ hr]
    rw [← mul_assoc, ← mul_assoc]
    have hrest :
        frobeniusSocleOpOn p e (Function.update M b (M b + a • M r)) ((Finset.univ.erase b).erase r) =
        frobeniusSocleOpOn p e M ((Finset.univ.erase b).erase r) := by
      refine frobeniusSocleOpOn_congr p e _ _ _ fun j hj => ?_
      have hjb : j ≠ b := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
      simp [Function.update_of_ne hjb]
    rw [hrest]
    congr 1
    simp only [Function.update_self, Function.update_of_ne hrb]
    exact mulLinLM_pow_pred_add_mul p hp (M b) (M r) a
  -- Now add the terms `α b r • L r` one at a time, ordered from `b = e` down to `0`.
  -- Induct on `k` from `0` to `e + 1`, modifying only indices `b` with `e + 1 - k ≤ b.val`.
  suffices h : ∀ k : ℕ, k ≤ e + 1 →
      frobeniusSocleOp p e (fun b => if e + 1 - k ≤ b.val
          then L b + ∑ r ∈ Finset.univ.filter (· < b), α b r • L r
          else L b) = frobeniusSocleOp p e L by
    simpa using h (e + 1) le_rfl
  intro k hk
  induction k with
  | zero =>
    have hfun : (fun b : Fin (e + 1) => if e + 1 - 0 ≤ b.val
        then L b + ∑ r ∈ Finset.univ.filter (· < b), α b r • L r else L b) = L := by
      ext b i
      split_ifs with hc
      · omega
      · rfl
    rw [hfun]
  | succ k ih =>
    let b₀ : Fin (e + 1) := ⟨e - k, by omega⟩
    let M₀ : Fin (e + 1) → Fin m → R := fun b =>
      if e + 1 - k ≤ b.val
        then L b + ∑ r ∈ Finset.univ.filter (· < b), α b r • L r
        else L b
    have hM₀_lt : ∀ r : Fin (e + 1), r < b₀ → M₀ r = L r := by
      intro r hr
      have hlt : r.val < e - k := hr
      dsimp only [M₀]
      split_ifs with hc
      · omega
      · rfl
    have hM₀_b₀ : M₀ b₀ = L b₀ := by
      dsimp only [M₀]
      split_ifs with hc
      · change e + 1 - k ≤ e - k at hc; omega
      · rfl
    -- Show adding a subset `s ⊆ univ.filter (· < b₀)` of terms at `b₀` preserves `frobeniusSocleOp`.
    have hsub : ∀ s : Finset (Fin (e + 1)), (∀ r ∈ s, r < b₀) →
        frobeniusSocleOp p e (Function.update M₀ b₀ (M₀ b₀ + ∑ r ∈ s, α b₀ r • L r)) =
          frobeniusSocleOp p e M₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        intro _; simp [Function.update_eq_self]
      | insert r s hrs ihs =>
        intro hlt
        have hr_lt : r < b₀ := hlt r (Finset.mem_insert_self r s)
        have hrb : r ≠ b₀ := ne_of_lt hr_lt
        have hrest_lt : ∀ r' ∈ s, r' < b₀ := fun r' hr' => hlt r' (Finset.mem_insert_of_mem hr')
        let M₁ := Function.update M₀ b₀ (M₀ b₀ + ∑ r' ∈ s, α b₀ r' • L r')
        have hM₁_r : M₁ r = L r := by
          simp [M₁, Function.update_of_ne hrb, hM₀_lt r hr_lt]
        have hupd : Function.update M₀ b₀ (M₀ b₀ + ∑ r' ∈ insert r s, α b₀ r' • L r') =
            Function.update M₁ b₀ (M₁ b₀ + α b₀ r • M₁ r) := by
          ext b i
          by_cases hb : b = b₀
          · subst hb
            simp only [M₁, hM₁_r, Function.update_self, Pi.add_apply, Pi.smul_apply,
              smul_eq_mul, Finset.sum_insert hrs, Finset.sum_apply]
            ring
          · simp [M₁, Function.update_of_ne hb]
        rw [hupd, replace_one M₁ b₀ r hrb (α b₀ r)]
        exact ihs hrest_lt
    have heq_target : (fun b : Fin (e + 1) => if e + 1 - (k + 1) ≤ b.val
          then L b + ∑ r ∈ Finset.univ.filter (· < b), α b r • L r else L b) =
        Function.update M₀ b₀ (M₀ b₀ + ∑ r ∈ Finset.univ.filter (· < b₀), α b₀ r • L r) := by
      ext b i
      by_cases hb : b = b₀
      · subst hb
        rw [Function.update_self, hM₀_b₀]
        split_ifs with hc
        · rfl
        · exfalso; apply hc; change e + 1 - (k + 1) ≤ e - k; omega
      · have hne : b.val ≠ e - k := fun h => hb (Fin.ext h)
        rw [Function.update_of_ne hb]
        dsimp only [M₀]
        split_ifs <;> first | rfl | omega
    rw [heq_target, hsub _ (fun r hr => (Finset.mem_filter.mp hr).2)]
    exact ih (by omega)

/-- Any linear form in the span of `L 0, ..., L e` annihilates `frobeniusSocle p e L`. -/
theorem mulLin_frobeniusSocle_eq_zero (p : ℕ) [CharP R p] (hp : p ≠ 0) (e : ℕ)
    (L : Fin (e + 1) → Fin m → R) (b : Fin (e + 1)) :
    mulLin (L b) (frobeniusSocle p e L) = 0 := by
  change (mulLinLM (L b) * frobeniusSocleOp p e L) sqOne = 0
  unfold frobeniusSocleOp
  rw [frobeniusSocleOpOn_eq_mul_erase p e L Finset.univ (Finset.mem_univ b)]
  rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel (Nat.pos_of_ne_zero hp),
      mulLinLM_pow_charP p hp (L b), zero_mul]
  rfl

/-- Evaluation of `frobeniusSocle` at the homogeneous degree-`e` monomials `x_i^b y_i^(e - b)`. -/
def cauchyCoeff (p e : ℕ) (x y : Fin m → R) (E : Finset (Fin m)) : R :=
  frobeniusSocle p e (fun b i => x i ^ (b : ℕ) * y i ^ (e - (b : ℕ))) E

/-- For `m = (p - 1) * (e + 1)`, the full-set coefficient `c(x, y)` on `Finset.univ`. -/
def cauchyCoeffFull (p e : ℕ) (x y : Fin ((p - 1) * (e + 1)) → R) : R :=
  cauchyCoeff p e x y Finset.univ

end SqFree

end TruthMines.FrobeniusBidegreeNrcBarrier
