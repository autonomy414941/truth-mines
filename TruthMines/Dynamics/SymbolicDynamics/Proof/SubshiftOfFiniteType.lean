/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Dynamics.SymbolicDynamics.Statement
import TruthMines.Dynamics.SymbolicDynamics.Proof.CurtisHedlundLyndon
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Matrix.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.Constructions

/-!
# Subshifts of Finite Type and Vertex Shifts

Proves:
- `Claim.sft_conjugate_vertex_shift` (Lind & Marcus 2021, Theorem 2.3.2, §2.3)
- `Claim.sft_conjugacy_invariant` (Lind & Marcus 2021, Theorem 2.1.10)
- `Claim.vertex_shift_periodic_points_eq_trace` (Lind & Marcus 2021, Proposition 2.2.12)
- `Claim.vertex_shift_mixing_iff_primitive` (Lind & Marcus 2021, Proposition 4.5.10)

Also provides reusable path-counting and vertex-shift word-count theorems for
`Proof/TopologicalEntropy.lean`.
-/

set_option autoImplicit false

@[expose] public section

open SymbolicDynamics.FullShift Set Matrix

namespace TruthMines.Dynamics.SymbolicDynamics

/-- A valid path of length `m` in the directed graph of a matrix `A : Matrix V V ℕ`. -/
def ValidPath {V : Type*} (A : Matrix V V ℕ) (m : ℕ) (p : Fin (m + 1) → V) : Prop :=
  ∀ k : Fin m, A (p k.castSucc) (p k.succ) = 1

/-- Entry `(u, v)` of `A ^ m` counts valid paths of length `m` from `u` to `v` for any
`0`-`1` adjacency matrix `A`. -/
theorem matrix_pow_eq_card_paths {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (h01 : IsZeroOneMatrix A) :
    ∀ (m : ℕ) (u v : V),
      (A ^ m) u v =
        Nat.card {p : Fin (m + 1) → V //
          p 0 = u ∧ p (Fin.last m) = v ∧ ValidPath A m p} := by
  intro m
  induction m with
  | zero =>
    intro u v
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have : Unique {p : Fin 1 → V // p 0 = u ∧ p (Fin.last 0) = u ∧ ValidPath A 0 p} :=
        { default := ⟨fun _ => u, rfl, rfl, fun k => Fin.elim0 k⟩
          uniq := by
            rintro ⟨p, hp0, -, -⟩
            apply Subtype.ext
            funext k
            rw [Fin.eq_zero k]
            exact hp0 }
      exact (Nat.card_unique).symm
    · simp only [huv, ↓reduceIte]
      have hempty : IsEmpty {p : Fin 1 → V // p 0 = u ∧ p (Fin.last 0) = v ∧ ValidPath A 0 p} :=
        ⟨fun ⟨p, hp0, hpl, _⟩ => huv (hp0.symm.trans hpl)⟩
      exact (Nat.card_eq_zero.mpr (Or.inl hempty)).symm
  | succ m ih =>
    intro u v
    rw [pow_succ, Matrix.mul_apply]
    let Q (w : V) :=
      {p : Fin (m + 2) → V //
        p 0 = u ∧ p (Fin.last m).castSucc = w ∧ p (Fin.last (m + 1)) = v ∧
        ValidPath A (m + 1) p}
    let eSplit :
        {p : Fin (m + 2) → V // p 0 = u ∧ p (Fin.last (m + 1)) = v ∧ ValidPath A (m + 1) p} ≃
        Σ w : V, Q w :=
      { toFun := fun p => ⟨p.1 (Fin.last m).castSucc, ⟨p.1, p.2.1, rfl, p.2.2.1, p.2.2.2⟩⟩
        invFun := fun s => ⟨s.2.1, s.2.2.1, s.2.2.2.2.1, s.2.2.2.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun ⟨_, ⟨_, _, rfl, _, _⟩⟩ => rfl }
    rw [Nat.card_congr eSplit]
    have hfinQ : ∀ w : V, Finite (Q w) := fun _ => Subtype.finite
    rw [Nat.card_sigma]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases h01 w v with h0 | h1
    · rw [h0, mul_zero]
      have hempty : IsEmpty (Q w) := by
        refine ⟨fun ⟨p, _, hpw, hpv, hval⟩ => ?_⟩
        have hstep := hval (Fin.last m)
        rw [hpw] at hstep
        have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
        rw [hlast, hpv, h0] at hstep
        exact Nat.zero_ne_one hstep
      exact (Nat.card_eq_zero.mpr (Or.inl hempty)).symm
    · rw [h1, mul_one, ih u w]
      let eStep :
          {p : Fin (m + 1) → V // p 0 = u ∧ p (Fin.last m) = w ∧ ValidPath A m p} ≃ Q w :=
        { toFun := fun q =>
            ⟨Fin.snoc (α := fun _ => V) q.1 v, by
              refine ⟨?_, ?_, ?_, ?_⟩
              · change Fin.snoc (α := fun _ => V) q.1 v (Fin.castSucc (0 : Fin (m + 1))) = u
                rw [Fin.snoc_castSucc]
                exact q.2.1
              · rw [Fin.snoc_castSucc]
                exact q.2.2.1
              · exact Fin.snoc_last (α := fun _ => V) v q.1
              · intro k
                refine Fin.lastCases ?_ ?_ k
                · have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
                  rw [hlast, Fin.snoc_castSucc, Fin.snoc_last, q.2.2.1]
                  exact h1
                · intro j
                  have hsucc : j.castSucc.succ = j.succ.castSucc := rfl
                  rw [hsucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
                  exact q.2.2.2 j⟩
          invFun := fun p =>
            ⟨fun k => p.1 k.castSucc, p.2.1, p.2.2.1, fun k => p.2.2.2.2 k.castSucc⟩
          left_inv := by
            intro q
            apply Subtype.ext
            funext k
            exact Fin.snoc_castSucc (α := fun _ => V) v q.1 k
          right_inv := by
            intro p
            apply Subtype.ext
            funext k
            dsimp only
            refine Fin.lastCases ?_ ?_ k
            · rw [Fin.snoc_last, p.2.2.2.1]
            · intro j
              rw [Fin.snoc_castSucc] }
      exact Nat.card_congr eStep

theorem matrix_pow_pos_iff_exists_path {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℕ) (h01 : IsZeroOneMatrix A) (m : ℕ) (u v : V) :
    0 < (A ^ m) u v ↔
      ∃ p : Fin (m + 1) → V, p 0 = u ∧ p (Fin.last m) = v ∧ ValidPath A m p := by
  rw [matrix_pow_eq_card_paths A h01 m u v, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨p, hp⟩, _⟩ => ⟨p, hp⟩, fun ⟨p, hp⟩ => ⟨⟨p, hp⟩, Subtype.finite⟩⟩

/-- Every valid path in an essential `0`-`1` matrix extends bi-infinitely to a point in the
vertex shift. -/
theorem exists_mem_vertexShift_of_validPath {V : Type*} (A : Matrix V V ℕ)
    (h01 : IsZeroOneMatrix A) (hess : IsEssential A) {m : ℕ}
    {p : Fin (m + 1) → V} (hp : ValidPath A m p) :
    ∃ x ∈ vertexShiftCarrier A, ∀ k : Fin (m + 1), x (k : ℤ) = p k := by
  have hnext : ∀ i : V, ∃ j : V, A i j = 1 := fun i => by
    rcases hess.1 i with ⟨j, hj⟩
    rcases h01 i j with h0 | h1
    · exact absurd h0 hj
    · exact ⟨j, h1⟩
  have hprev : ∀ j : V, ∃ i : V, A i j = 1 := fun j => by
    rcases hess.2 j with ⟨i, hi⟩
    rcases h01 i j with h0 | h1
    · exact absurd h0 hi
    · exact ⟨i, h1⟩
  choose nxt hnxt using hnext
  choose prv hprv using hprev
  let x : ℤ → V := fun n =>
    if hneg : n < 0 then
      prv^[(-n).toNat] (p 0)
    else if hle : n ≤ (m : ℤ) then
      p ⟨n.toNat, by omega⟩
    else
      nxt^[(n - (m : ℤ)).toNat] (p (Fin.last m))
  refine ⟨x, ?_, ?_⟩
  · intro n
    by_cases h1 : n < -1
    · have hn0 : n < 0 := by omega
      have hn1 : n + 1 < 0 := by omega
      have hsucc : (-n).toNat = (-(n + 1)).toNat + 1 := by omega
      simp only [x, hn0, hn1, ↓reduceDIte, hsucc, Function.iterate_succ_apply']
      exact hprv _
    · by_cases h2 : n = -1
      · subst h2
        have hlt : (-1 : ℤ) < 0 := by omega
        have hsum : (-1 : ℤ) + 1 = 0 := by omega
        have h0neg : ¬ ((0 : ℤ) < 0) := by omega
        have h0le : (0 : ℤ) ≤ (m : ℤ) := by omega
        rw [hsum]
        simp only [x, hlt, h0neg, h0le, ↓reduceDIte]
        have h1nat : (-(-1 : ℤ)).toNat = 1 := by omega
        have h0idx : (⟨(0 : ℤ).toNat, by omega⟩ : Fin (m + 1)) = 0 := by ext; rfl
        rw [h1nat, Function.iterate_one, h0idx]
        exact hprv (p 0)
      · by_cases h3 : n < (m : ℤ)
        · have hn0 : ¬ (n < 0) := by omega
          have hnle : n ≤ (m : ℤ) := by omega
          have hn10 : ¬ (n + 1 < 0) := by omega
          have hn1le : n + 1 ≤ (m : ℤ) := by omega
          simp only [x, hn0, hnle, hn10, hn1le, ↓reduceDIte]
          have hstep := hp ⟨n.toNat, by omega⟩
          have hcast : (⟨n.toNat, by omega⟩ : Fin m).castSucc = ⟨n.toNat, by omega⟩ := rfl
          have hsucc : (⟨n.toNat, by omega⟩ : Fin m).succ = ⟨(n + 1).toNat, by omega⟩ := by
            ext; simp; omega
          simpa [hcast, hsucc] using hstep
        · by_cases h4 : n = (m : ℤ)
          · subst h4
            have hm0 : ¬ ((m : ℤ) < 0) := by omega
            have hmle : (m : ℤ) ≤ (m : ℤ) := le_rfl
            have hm10 : ¬ ((m : ℤ) + 1 < 0) := by omega
            have hm1le : ¬ ((m : ℤ) + 1 ≤ (m : ℤ)) := by omega
            simp only [x, hm0, hmle, hm10, hm1le, ↓reduceDIte]
            have hidx : (⟨(m : ℤ).toNat, by omega⟩ : Fin (m + 1)) = Fin.last m := by
              ext; simp
            have hone : (((m : ℤ) + 1 - (m : ℤ)).toNat) = 1 := by omega
            rw [hidx, hone, Function.iterate_one]
            exact hnxt (p (Fin.last m))
          · have hn0 : ¬ (n < 0) := by omega
            have hnle : ¬ (n ≤ (m : ℤ)) := by omega
            have hn10 : ¬ (n + 1 < 0) := by omega
            have hn1le : ¬ (n + 1 ≤ (m : ℤ)) := by omega
            have hsucc : (n + 1 - (m : ℤ)).toNat = (n - (m : ℤ)).toNat + 1 := by omega
            simp only [x, hn0, hnle, hn10, hn1le, ↓reduceDIte, hsucc, Function.iterate_succ_apply']
            exact hnxt _
  · intro k
    have h0 : ¬ ((k : ℤ) < 0) := by omega
    have hle : (k : ℤ) ≤ (m : ℤ) := by omega
    simp only [x, h0, hle, ↓reduceDIte]
    exact congrArg p (by ext; simp)

theorem nonempty_vertexShift_of_essential {V : Type*} [Nonempty V] [TopologicalSpace V]
    (A : Matrix V V ℕ) (X : Subshift V ℤ) (h01 : IsZeroOneMatrix A) (hess : IsEssential A)
    (hX : IsVertexShift X A) : X.carrier.Nonempty := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨x, hx, _⟩ := exists_mem_vertexShift_of_validPath A h01 hess
    (m := 0) (p := fun _ => v₀) (fun k => Fin.elim0 k)
  exact ⟨x, by rw [hX]; exact hx⟩

theorem wordCount_vertexShift_eq_sum_pow {V : Type*} [Fintype V] [DecidableEq V]
    [TopologicalSpace V] (A : Matrix V V ℕ) (X : Subshift V ℤ)
    (h01 : IsZeroOneMatrix A) (hess : IsEssential A) (hX : IsVertexShift X A) (n : ℕ) :
    wordCount X (n + 1) = ∑ i : V, ∑ j : V, (A ^ n) i j := by
  have hiff : ∀ w : Fin (n + 1) → V, IsWord X (n + 1) w ↔ ValidPath A n w := by
    intro w
    constructor
    · rintro ⟨x, hx, hxw⟩ k
      have hx' : x ∈ vertexShiftCarrier A := by rw [← hX]; exact hx
      have h1 := hx' (k : ℤ)
      rw [← hxw k.castSucc, ← hxw k.succ]
      simpa [Fin.val_succ, Nat.cast_add] using h1
    · intro hw
      obtain ⟨x, hx, hxw⟩ := exists_mem_vertexShift_of_validPath A h01 hess hw
      exact ⟨x, by rw [hX]; exact hx, hxw⟩
  let e1 : {w : Fin (n + 1) → V // IsWord X (n + 1) w} ≃
      {w : Fin (n + 1) → V // ValidPath A n w} :=
    Equiv.subtypeEquivRight hiff
  let e2 : {w : Fin (n + 1) → V // ValidPath A n w} ≃
      Σ i : V, Σ j : V, {p : Fin (n + 1) → V // p 0 = i ∧ p (Fin.last n) = j ∧ ValidPath A n p} :=
    { toFun := fun w => ⟨w.1 0, w.1 (Fin.last n), ⟨w.1, rfl, rfl, w.2⟩⟩
      invFun := fun s => ⟨s.2.2.1, s.2.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, _, ⟨_, rfl, rfl, _⟩⟩ => rfl }
  unfold wordCount
  rw [Nat.card_congr (e1.trans e2)]
  have hfin1 : ∀ i : V, Finite (Σ j : V,
      {p : Fin (n + 1) → V // p 0 = i ∧ p (Fin.last n) = j ∧ ValidPath A n p}) :=
    fun _ => Finite.instSigma
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hfin2 : ∀ j : V,
      Finite {p : Fin (n + 1) → V // p 0 = i ∧ p (Fin.last n) = j ∧ ValidPath A n p} :=
    fun _ => Subtype.finite
  rw [Nat.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact (matrix_pow_eq_card_paths A h01 n i j).symm

/-- Explicit 1-step vertex shift subshift attached to any matrix `A` on a discrete alphabet `V`. -/
def vertexShiftSubshift {V : Type*} [TopologicalSpace V] [DiscreteTopology V]
    (A : Matrix V V ℕ) : Subshift V ℤ where
  carrier := vertexShiftCarrier A
  isClosed := by
    have heq : vertexShiftCarrier A = ⋂ n : ℤ,
        (fun x : ℤ → V => (x n, x (n + 1))) ⁻¹' {p : V × V | A p.1 p.2 = 1} := by
      ext x; simp [vertexShiftCarrier]
    rw [heq]
    refine isClosed_iInter fun n => (isClosed_discrete _).preimage ?_
    exact (continuous_apply n).prodMk (continuous_apply (n + 1))
  mapsTo := fun g x hx n => by
    have := hx (g + n)
    simpa [shift, add_assoc] using this

/-- Periodic points of period `n ≥ 1` in a vertex shift are counted by `Matrix.trace (A ^ n)`. -/
theorem vertex_shift_periodic_points_eq_trace_proof.{u} :
    Claim.vertex_shift_periodic_points_eq_trace.{u} := by
  intro V _ _ _ _ A h01
  refine ⟨⟨vertexShiftSubshift A, rfl⟩, ?_⟩
  intro X hX n hn
  have hper_mul : ∀ (x : ℤ → V), shift (n : ℤ) x = x →
      ∀ (q : ℤ) (r : ℤ), x (q * (n : ℤ) + r) = x r := by
    intro x hper q
    refine Int.induction_on q ?zero ?succ ?pred
    · intro r; simp
    · intro k ih r
      have h1 : x (((k : ℤ) + 1) * (n : ℤ) + r) = x ((n : ℤ) + ((k : ℤ) * (n : ℤ) + r)) := by
        congr 1; ring
      rw [h1]
      have hsh := congrFun hper ((k : ℤ) * (n : ℤ) + r)
      simpa [shift] using hsh.trans (ih r)
    · intro k ih r
      have h1 : x (-(k : ℤ) * (n : ℤ) + r) = x ((n : ℤ) + ((-(k : ℤ) - 1) * (n : ℤ) + r)) := by
        congr 1; ring
      have hsh := congrFun hper ((-(k : ℤ) - 1) * (n : ℤ) + r)
      simp only [shift] at hsh
      rw [← h1, ih r] at hsh
      exact hsh.symm
  let e1 : {x : X.carrier // shift (n : ℤ) x.1 = x.1} ≃
      {p : Fin (n + 1) → V // p (Fin.last n) = p 0 ∧ ValidPath A n p} :=
    { toFun := fun x =>
        ⟨fun k : Fin (n + 1) => x.1.1 (k : ℤ),
          by
            have h0 := congrFun x.2 0
            simpa [shift, Fin.last] using h0,
          fun k => by
            have hx : x.1.1 ∈ vertexShiftCarrier A := by rw [← hX]; exact x.1.2
            have hstep := hx (k : ℤ)
            simpa [Fin.val_succ, Nat.cast_add] using hstep⟩
      invFun := fun s =>
        let p := s.1
        let x : ℤ → V := fun m => p ⟨(m % (n : ℤ)).toNat, by
          have h1 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
          have h2 : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
          omega⟩
        have hx_mem : x ∈ X.carrier := by
          rw [hX]
          intro m
          have h1 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
          have h2 : m % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos m (by omega)
          set r : ℕ := (m % (n : ℤ)).toNat
          have hr_lt : r < n := by omega
          have hr_eq : (r : ℤ) = m % (n : ℤ) := by omega
          by_cases hlast : r + 1 < n
          · have hmod : (m + 1) % (n : ℤ) = (r : ℤ) + 1 := by
              rw [Int.add_emod, ← hr_eq]
              have h1mod : (1 : ℤ) % (n : ℤ) = 1 := Int.emod_eq_of_lt (by omega) (by omega)
              rw [h1mod]
              exact Int.emod_eq_of_lt (by omega) (by omega)
            have hstep := s.2.2 ⟨r, hr_lt⟩
            have hidx1 : (⟨(m % (n : ℤ)).toNat, by omega⟩ : Fin (n + 1)) =
                (⟨r, hr_lt⟩ : Fin n).castSucc := by ext; rfl
            have hidx2 : (⟨((m + 1) % (n : ℤ)).toNat, by omega⟩ : Fin (n + 1)) =
                (⟨r, hr_lt⟩ : Fin n).succ := by ext; simp [hmod]
            simpa [x, hidx1, hidx2] using hstep
          · have hr_eq_pred : r + 1 = n := by omega
            have hmod : (m + 1) % (n : ℤ) = 0 := by
              have hstep1 : (m + 1) % (n : ℤ) = (m % (n : ℤ) + 1) % (n : ℤ) := by
                rw [Int.add_emod, Int.add_emod (m % (n : ℤ)) 1, Int.emod_emod]
              rw [hstep1, ← hr_eq]
              have hsum : (r : ℤ) + 1 = (n : ℤ) := by omega
              rw [hsum, Int.emod_self]
            have hstep := s.2.2 ⟨r, hr_lt⟩
            have hidx1 : (⟨(m % (n : ℤ)).toNat, by omega⟩ : Fin (n + 1)) =
                (⟨r, hr_lt⟩ : Fin n).castSucc := by ext; rfl
            have hidx2 : (⟨((m + 1) % (n : ℤ)).toNat, by omega⟩ : Fin (n + 1)) = 0 := by
              ext; simp [hmod]
            have hsucc_last : (⟨r, hr_lt⟩ : Fin n).succ = Fin.last n := by
              ext; simp [Fin.last, hr_eq_pred]
            rw [hsucc_last, s.2.1] at hstep
            simpa [x, hidx1, hidx2] using hstep
        have hx_per : shift (n : ℤ) x = x := by
          ext m
          simp only [x, shift]
          have hmod : ((n : ℤ) + m) % (n : ℤ) = m % (n : ℤ) := by
            rw [add_comm, Int.add_emod_right]
          exact congrArg p (by ext; simp [hmod])
        ⟨⟨x, hx_mem⟩, hx_per⟩
      left_inv := by
        rintro ⟨⟨x, hx⟩, hper⟩
        apply Subtype.ext
        apply Subtype.ext
        funext m
        have hdiv : (n : ℤ) * (m / (n : ℤ)) + m % (n : ℤ) = m := Int.mul_ediv_add_emod m (n : ℤ)
        have h1 : 0 ≤ m % (n : ℤ) := Int.emod_nonneg m (by omega)
        have hcast : ((m % (n : ℤ)).toNat : ℤ) = m % (n : ℤ) := by omega
        change x ((m % (n : ℤ)).toNat : ℤ) = x m
        rw [hcast]
        have hm := hper_mul x hper (m / (n : ℤ)) (m % (n : ℤ))
        have hmul : m / (n : ℤ) * (n : ℤ) + m % (n : ℤ) = m := by linarith
        rw [hmul] at hm
        exact hm.symm
      right_inv := by
        rintro ⟨p, hpn, hval⟩
        apply Subtype.ext
        funext k
        by_cases hk : k.1 < n
        · have hmod : (k : ℤ) % (n : ℤ) = (k : ℤ) := Int.emod_eq_of_lt (by omega) (by omega)
          have hidx : (⟨((k : ℤ) % (n : ℤ)).toNat, by omega⟩ : Fin (n + 1)) = k := by
            ext; simp [hmod]
          exact congrArg p hidx
        · have hkeq : k = Fin.last n := by ext; simp [Fin.last]; omega
          subst hkeq
          have hmod : (((Fin.last n : Fin (n + 1)) : ℤ) % (n : ℤ)) = 0 := by simp [Fin.last]
          have hidx : (⟨(((Fin.last n : Fin (n + 1)) : ℤ) % (n : ℤ)).toNat,
              by rw [hmod]; omega⟩ : Fin (n + 1)) = 0 := by ext; simp
          change p ⟨(((Fin.last n : Fin (n + 1)) : ℤ) % (n : ℤ)).toNat, _⟩ = p (Fin.last n)
          rw [hidx, hpn] }
  let e2 : {p : Fin (n + 1) → V // p (Fin.last n) = p 0 ∧ ValidPath A n p} ≃
      Σ u : V, {p : Fin (n + 1) → V // p 0 = u ∧ p (Fin.last n) = u ∧ ValidPath A n p} :=
    { toFun := fun p => ⟨p.1 0, ⟨p.1, rfl, p.2.1, p.2.2⟩⟩
      invFun := fun s => ⟨s.2.1, s.2.2.2.1.trans s.2.2.1.symm, s.2.2.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun ⟨_, ⟨_, rfl, _, _⟩⟩ => rfl }
  rw [Nat.card_congr (e1.trans e2)]
  have hfin : ∀ u : V,
      Finite {p : Fin (n + 1) → V // p 0 = u ∧ p (Fin.last n) = u ∧ ValidPath A n p} :=
    fun _ => Subtype.finite
  rw [Nat.card_sigma, Matrix.trace]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact (matrix_pow_eq_card_paths A h01 n u u).symm

/-- For an essential `0`-`1` matrix on a nonempty finite vertex set, the vertex shift is
topologically mixing if and only if the matrix is primitive. -/
theorem vertex_shift_mixing_iff_primitive_proof.{u} :
    Claim.vertex_shift_mixing_iff_primitive.{u} := by
  intro V _ _ _ _ _ A X h01 hess hX
  constructor
  · intro hmix
    have hpoint : ∀ v : V, ∃ x : X.carrier, x.1 0 = v := by
      intro v
      obtain ⟨x, hx, hxw⟩ := exists_mem_vertexShift_of_validPath A h01 hess
        (m := 0) (p := fun _ => v) (fun k => Fin.elim0 k)
      exact ⟨⟨x, by rw [hX]; exact hx⟩, hxw 0⟩
    have hex : ∀ p : V × V, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < (A ^ n) p.1 p.2 := by
      intro ⟨i, j⟩
      let U : Set X.carrier := ((fun x : ℤ → V => x 0) ∘ Subtype.val) ⁻¹' {i}
      let W : Set X.carrier := ((fun x : ℤ → V => x 0) ∘ Subtype.val) ⁻¹' {j}
      have hUopen : IsOpen U :=
        (isOpen_discrete {i}).preimage ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)
      have hWopen : IsOpen W :=
        (isOpen_discrete {j}).preimage ((continuous_apply (0 : ℤ)).comp continuous_subtype_val)
      obtain ⟨xi, hxi⟩ := hpoint i
      obtain ⟨xj, hxj⟩ := hpoint j
      rcases hmix U W hUopen hWopen ⟨xi, hxi⟩ ⟨xj, hxj⟩ with ⟨N, hN⟩
      refine ⟨N, fun n hn => ?_⟩
      rcases hN n hn with ⟨x, hxU, ⟨y, hyW, hxy⟩⟩
      rw [matrix_pow_pos_iff_exists_path A h01 n i j]
      refine ⟨fun k : Fin (n + 1) => x.1 (k : ℤ), hxU, ?_, ?_⟩
      · have h0 := congrFun hxy 0
        simp only [shift, add_zero] at h0
        have hy0 : y.1 0 = j := hyW
        simpa [Fin.last, ← h0] using hy0
      · intro k
        have hx' : x.1 ∈ vertexShiftCarrier A := by rw [← hX]; exact x.2
        have hstep := hx' (k : ℤ)
        simpa [Fin.val_succ, Nat.cast_add] using hstep
    choose N_fn hN_fn using hex
    let N : ℕ := max 1 (Finset.univ.sup N_fn)
    refine ⟨N, by omega, fun i j => ?_⟩
    have hle : N_fn (i, j) ≤ N :=
      le_trans (Finset.le_sup (Finset.mem_univ (i, j))) (le_max_right _ _)
    exact hN_fn (i, j) N hle
  · rintro ⟨N₀, hN₀pos, hprim⟩
    have hprim_add : ∀ k : ℕ, ∀ i j : V, 0 < (A ^ (N₀ + k)) i j := by
      intro k
      induction k with
      | zero => simpa using hprim
      | succ k ih =>
        intro i j
        have hpow : N₀ + (k + 1) = (N₀ + k) + 1 := by omega
        rw [hpow, pow_succ, Matrix.mul_apply]
        rcases hess.2 j with ⟨w, hw⟩
        have hpos1 : 0 < (A ^ (N₀ + k)) i w := ih i w
        have hpos2 : 0 < A w j := Nat.pos_of_ne_zero hw
        have hterm : 0 < (A ^ (N₀ + k)) i w * A w j := Nat.mul_pos hpos1 hpos2
        exact lt_of_lt_of_le hterm
          (Finset.single_le_sum (f := fun r => (A ^ (N₀ + k)) i r * A r j)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ w))
    have hprim_ge : ∀ m : ℕ, N₀ ≤ m → ∀ i j : V, 0 < (A ^ m) i j := by
      intro m hm
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
      exact hprim_add k
    intro U W hUopen hWopen ⟨u₀, hu₀⟩ ⟨w₀, hw₀⟩
    rcases exists_box_cylinder_subset_open hUopen hu₀ with ⟨rU, hrU⟩
    rcases exists_box_cylinder_subset_open hWopen hw₀ with ⟨rW, hrW⟩
    let R : ℕ := max rU rW
    refine ⟨2 * R + N₀, fun n hn => ?_⟩
    let m : ℕ := n - 2 * R
    have hm_ge : N₀ ≤ m := by omega
    have hpos : 0 < (A ^ m) (u₀.1 (R : ℤ)) (w₀.1 (-(R : ℤ))) := hprim_ge m hm_ge _ _
    rw [matrix_pow_pos_iff_exists_path A h01 m] at hpos
    rcases hpos with ⟨p, hp0, hpm, hval⟩
    let x : ℤ → V := fun k =>
      if hk1 : k ≤ (R : ℤ) then
        u₀.1 k
      else if hk2 : k ≤ (R : ℤ) + (m : ℤ) then
        p ⟨(k - (R : ℤ)).toNat, by omega⟩
      else
        w₀.1 (k - (n : ℤ))
    have hx_mem : x ∈ X.carrier := by
      rw [hX]
      intro k
      have hu₀' : u₀.1 ∈ vertexShiftCarrier A := by rw [← hX]; exact u₀.2
      have hw₀' : w₀.1 ∈ vertexShiftCarrier A := by rw [← hX]; exact w₀.2
      by_cases h1 : k + 1 ≤ (R : ℤ)
      · have hk1 : k ≤ (R : ℤ) := by omega
        simp only [x, hk1, h1, ↓reduceDIte]
        exact hu₀' k
      · by_cases h2 : k = (R : ℤ)
        · subst h2
          have hk1 : (R : ℤ) ≤ (R : ℤ) := le_rfl
          have hk2 : ¬ ((R : ℤ) + 1 ≤ (R : ℤ)) := by omega
          by_cases hm0 : m = 0
          · have hR1 : ¬ ((R : ℤ) + 1 ≤ (R : ℤ) + (m : ℤ)) := by omega
            simp only [x, hk1, hk2, hR1, ↓reduceDIte]
            have hpeq : u₀.1 (R : ℤ) = w₀.1 (-(R : ℤ)) := by
              rw [← hp0, ← hpm]
              congr 1; ext; simp [hm0]
            rw [hpeq]
            have harg : (R : ℤ) + 1 - (n : ℤ) = -(R : ℤ) + 1 := by omega
            rw [harg]
            exact hw₀' (-(R : ℤ))
          · have hR1 : (R : ℤ) + 1 ≤ (R : ℤ) + (m : ℤ) := by omega
            simp only [x, hk1, hk2, hR1, ↓reduceDIte]
            have hstep := hval ⟨0, by omega⟩
            have hidx : (⟨((R : ℤ) + 1 - (R : ℤ)).toNat, by omega⟩ : Fin (m + 1)) =
                (⟨0, by omega⟩ : Fin m).succ := by ext; simp
            rw [hidx, ← hp0]
            exact hstep
        · by_cases h3 : k + 1 ≤ (R : ℤ) + (m : ℤ)
          · have hk1 : ¬ (k ≤ (R : ℤ)) := by omega
            have hk2 : k ≤ (R : ℤ) + (m : ℤ) := by omega
            have hk1' : ¬ (k + 1 ≤ (R : ℤ)) := by omega
            simp only [x, hk1, hk2, hk1', h3, ↓reduceDIte]
            have hstep := hval ⟨(k - (R : ℤ)).toNat, by omega⟩
            have hidx1 : (⟨(k - (R : ℤ)).toNat, by omega⟩ : Fin (m + 1)) =
                (⟨(k - (R : ℤ)).toNat, by omega⟩ : Fin m).castSucc := rfl
            have hidx2 : (⟨(k + 1 - (R : ℤ)).toNat, by omega⟩ : Fin (m + 1)) =
                (⟨(k - (R : ℤ)).toNat, by omega⟩ : Fin m).succ := by
              ext; simp; omega
            rw [hidx1, hidx2]
            exact hstep
          · by_cases h4 : k = (R : ℤ) + (m : ℤ)
            · subst h4
              have hk1 : ¬ ((R : ℤ) + (m : ℤ) ≤ (R : ℤ)) := by omega
              have hk2 : (R : ℤ) + (m : ℤ) ≤ (R : ℤ) + (m : ℤ) := le_rfl
              have hk1' : ¬ ((R : ℤ) + (m : ℤ) + 1 ≤ (R : ℤ)) := by omega
              have hk2' : ¬ ((R : ℤ) + (m : ℤ) + 1 ≤ (R : ℤ) + (m : ℤ)) := by omega
              simp only [x, hk1, hk2, hk1', hk2', ↓reduceDIte]
              have hidx : (⟨((R : ℤ) + (m : ℤ) - (R : ℤ)).toNat, by omega⟩ : Fin (m + 1)) =
                  Fin.last m := by ext; simp [Fin.last]
              rw [hidx, hpm]
              have harg : (R : ℤ) + (m : ℤ) + 1 - (n : ℤ) = -(R : ℤ) + 1 := by omega
              rw [harg]
              exact hw₀' (-(R : ℤ))
            · have hk1 : ¬ (k ≤ (R : ℤ)) := by omega
              have hk2 : ¬ (k ≤ (R : ℤ) + (m : ℤ)) := by omega
              have hk1' : ¬ (k + 1 ≤ (R : ℤ)) := by omega
              have hk2' : ¬ (k + 1 ≤ (R : ℤ) + (m : ℤ)) := by omega
              simp only [x, hk1, hk2, hk1', hk2', ↓reduceDIte]
              have harg : k + 1 - (n : ℤ) = (k - (n : ℤ)) + 1 := by ring
              rw [harg]
              exact hw₀' (k - (n : ℤ))
    refine ⟨⟨x, hx_mem⟩, ?_, ?_⟩
    · apply hrU
      intro j hlo hhi
      have hj : j ≤ (R : ℤ) := by omega
      simp [x, hj]
    · refine ⟨⟨shift (n : ℤ) x, X.mapsTo (n : ℤ) hx_mem⟩, ?_, rfl⟩
      apply hrW
      intro j hlo hhi
      simp only [shift]
      by_cases hj : j = -(R : ℤ)
      · subst hj
        have harg : (n : ℤ) + -(R : ℤ) = (R : ℤ) + (m : ℤ) := by omega
        rw [harg]
        by_cases hm0 : m = 0
        · have hle : (R : ℤ) + (m : ℤ) ≤ (R : ℤ) := by omega
          simp only [x, hle, ↓reduceDIte]
          have hadd : (R : ℤ) + (m : ℤ) = (R : ℤ) := by omega
          rw [hadd, ← hp0, ← hpm]
          congr 1; ext; simp [hm0]
        · have hgt : ¬ ((R : ℤ) + (m : ℤ) ≤ (R : ℤ)) := by omega
          have hle : (R : ℤ) + (m : ℤ) ≤ (R : ℤ) + (m : ℤ) := le_rfl
          simp only [x, hgt, hle, ↓reduceDIte]
          have hidx : (⟨((R : ℤ) + (m : ℤ) - (R : ℤ)).toNat, by omega⟩ : Fin (m + 1)) =
              Fin.last m := by ext; simp [Fin.last]
          rw [hidx, hpm]
      · have hgt1 : ¬ ((n : ℤ) + j ≤ (R : ℤ)) := by omega
        have hgt2 : ¬ ((n : ℤ) + j ≤ (R : ℤ) + (m : ℤ)) := by omega
        simp only [x, hgt1, hgt2, ↓reduceDIte]
        exact congrArg w₀.1 (by ring)

/-- Every subshift of finite type over a finite discrete inhabited alphabet is topologically
conjugate to a 1-step vertex shift of a `0`-`1` adjacency matrix over a finite discrete alphabet. -/
theorem sft_conjugate_vertex_shift_proof.{u} : Claim.sft_conjugate_vertex_shift.{u} := by
  classical
  intro A _ _ _ _ X ⟨F, hFfin, hXeq⟩
  by_cases hempty : ∃ p ∈ F, p.support = ∅
  · rcases hempty with ⟨p₀, hp₀F, hp₀supp⟩
    have hXempty : X.carrier = ∅ := by
      rw [hXeq]
      ext x
      simp only [Subshift.ofForbidden, forbidden, Set.mem_ofPred_eq, mem_empty_iff_false, iff_false,
        not_forall, not_not]
      exact ⟨p₀, hp₀F, 0, fun h hh => by simp [hp₀supp] at hh⟩
    let _tEmpty : TopologicalSpace (PEmpty.{u + 1}) := ⊥
    have hdisc : DiscreteTopology (PEmpty.{u + 1}) := ⟨rfl⟩
    let M : Matrix (PEmpty.{u + 1}) (PEmpty.{u + 1}) ℕ := fun i => i.elim
    let Y : Subshift (PEmpty.{u + 1}) ℤ := fullShift (PEmpty.{u + 1}) ℤ
    have hYempty : Y.carrier = ∅ := by
      ext y; exact (y 0).elim
    have hMempty : vertexShiftCarrier M = ∅ := by
      ext y; exact (y 0).elim
    have : IsEmpty X.carrier := ⟨fun x => by rw [hXempty] at x; exact x.2⟩
    have : IsEmpty Y.carrier := ⟨fun y => by rw [hYempty] at y; exact y.2⟩
    let e : X.carrier ≃ₜ Y.carrier :=
      { toFun := isEmptyElim
        invFun := isEmptyElim
        left_inv := isEmptyElim
        right_inv := isEmptyElim
        continuous_toFun := continuous_of_discreteTopology
        continuous_invFun := continuous_of_discreteTopology }
    exact ⟨PEmpty.{u + 1}, inferInstance, ⊥, hdisc, M, Y, fun i => i.elim,
      hYempty.trans hMempty.symm, ⟨e, fun x => isEmptyElim x⟩⟩
  · push Not at hempty
    have hsupp_ne : ∀ p ∈ F, p.support.Nonempty := hempty
    let F_fin : Finset (Pattern A ℤ) := hFfin.toFinset
    let span (p : Pattern A ℤ) : ℕ :=
      if hp : p.support.Nonempty then (p.support.max' hp - p.support.min' hp).toNat else 0
    let L : ℕ := F_fin.sup span
    let N : ℕ := max L 1
    have hNpos : 1 ≤ N := le_max_right _ _
    let V : Type u := Fin N → A
    have : Finite V := Pi.finite
    let fV : Fintype V := Fintype.ofFinite V
    have hdiscV : DiscreteTopology V := inferInstance
    let EdgeOK (u v : V) : Prop :=
      (∀ j : Fin (N - 1), u ⟨j.1 + 1, by omega⟩ = v ⟨j.1, by omega⟩) ∧
      (∀ p ∈ F_fin, ∀ (hp : p.support.Nonempty),
        ¬ (∀ h ∈ p.support,
          (if hd : (h - p.support.min' hp).toNat < N then
            u ⟨(h - p.support.min' hp).toNat, hd⟩
          else
            v ⟨N - 1, by omega⟩) = p.config h))
    let M : Matrix V V ℕ := fun u v => if EdgeOK u v then 1 else 0
    have hM01 : IsZeroOneMatrix M := fun u v => by
      dsimp only [M]; split_ifs <;> simp
    have hclosed : IsClosed (vertexShiftCarrier M) := by
      have heq : vertexShiftCarrier M = ⋂ n : ℤ, {y : ℤ → V | M (y n) (y (n + 1)) = 1} := by
        ext y; simp [vertexShiftCarrier]
      rw [heq]
      refine isClosed_iInter fun n => ?_
      let g : (ℤ → V) → V × V := fun y => (y n, y (n + 1))
      have hg : Continuous g := (continuous_apply n).prodMk (continuous_apply (n + 1))
      have hset : {y : ℤ → V | M (y n) (y (n + 1)) = 1} = g ⁻¹' {q : V × V | M q.1 q.2 = 1} := rfl
      rw [hset]
      exact (isClosed_discrete _).preimage hg
    let Y : Subshift V ℤ :=
      { carrier := vertexShiftCarrier M
        isClosed := hclosed
        mapsTo := fun g y hy n => by
          have hstep := hy (g + n)
          simpa [shift, add_assoc] using hstep }
    have hspan_le : ∀ p ∈ F_fin, ∀ (hp : p.support.Nonempty), ∀ h ∈ p.support,
        (h - p.support.min' hp).toNat ≤ N := by
      intro p hpF hp h hh
      have hle1 : p.support.min' hp ≤ h := Finset.min'_le _ h hh
      have hle2 : h ≤ p.support.max' hp := Finset.le_max' _ h hh
      have hle3 : span p ≤ L := Finset.le_sup (f := span) hpF
      have hspan_eq : span p = (p.support.max' hp - p.support.min' hp).toNat := by
        simp [span, hp]
      omega
    have htoY : ∀ x : X.carrier, (fun i : ℤ => fun k : Fin N => x.1 (i + (k : ℤ))) ∈ Y.carrier := by
      intro x i
      change M (fun k : Fin N => x.1 (i + (k : ℤ))) (fun k : Fin N => x.1 (i + 1 + (k : ℤ))) = 1
      dsimp only [M]
      have hok : EdgeOK (fun k : Fin N => x.1 (i + (k : ℤ)))
          (fun k : Fin N => x.1 (i + 1 + (k : ℤ))) := by
        refine ⟨fun j => ?_, fun p hpF hp hocc => ?_⟩
        · exact congrArg x.1 (by simp; ring)
        · have hpF' : p ∈ F := hFfin.mem_toFinset.mp hpF
          have hxforb : x.1 ∈ forbidden F := by
            have hcar : X.carrier = forbidden F := congrArg Subshift.carrier hXeq
            rw [← hcar]
            exact x.2
          apply hxforb p hpF' (i - p.support.min' hp)
          intro h hh
          have h1 := hocc h hh
          have hmin_le : p.support.min' hp ≤ h := Finset.min'_le _ h hh
          have hd_le : (h - p.support.min' hp).toNat ≤ N := hspan_le p hpF hp h hh
          split_ifs at h1 with hd
          · have harg : i - p.support.min' hp + h = i + ((h - p.support.min' hp).toNat : ℤ) := by omega
            rw [harg]
            exact h1
          · have hd_eq : (h - p.support.min' hp).toNat = N := by omega
            have harg : i - p.support.min' hp + h = i + 1 + ((N - 1 : ℕ) : ℤ) := by omega
            rw [harg]
            exact h1
      simp only [hok, ↓reduceIte]
    have htoX : ∀ y : Y.carrier, (fun i : ℤ => y.1 i ⟨0, by omega⟩) ∈ X.carrier := by
      intro y
      have hy_edge : ∀ i : ℤ, EdgeOK (y.1 i) (y.1 (i + 1)) := fun i => by
        have h1 : M (y.1 i) (y.1 (i + 1)) = 1 := y.2 i
        dsimp only [M] at h1
        by_contra hnot
        simp only [hnot, ↓reduceIte] at h1
        exact Nat.zero_ne_one h1
      have hcoord : ∀ (i : ℤ) (k : Fin N), y.1 i k = y.1 (i + (k : ℤ)) ⟨0, by omega⟩ := by
        intro i ⟨k, hk⟩
        induction k generalizing i with
        | zero => simp
        | succ k ih =>
          have hov := (hy_edge i).1 ⟨k, by omega⟩
          have hstep := ih (i + 1) (by omega)
          have harg : i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [harg] at hstep
          exact hov.trans hstep
      rw [hXeq]
      intro p hpF g hocc
      have hp : p.support.Nonempty := hsupp_ne p hpF
      have hpFin : p ∈ F_fin := hFfin.mem_toFinset.mpr hpF
      let i : ℤ := g + p.support.min' hp
      apply (hy_edge i).2 p hpFin hp
      intro h hh
      have hmin_le : p.support.min' hp ≤ h := Finset.min'_le _ h hh
      have hd_le : (h - p.support.min' hp).toNat ≤ N := hspan_le p hpFin hp h hh
      split_ifs with hd
      · rw [hcoord i ⟨(h - p.support.min' hp).toNat, hd⟩]
        have harg : i + ((h - p.support.min' hp).toNat : ℤ) = g + h := by omega
        rw [harg]
        exact hocc h hh
      · rw [hcoord (i + 1) ⟨N - 1, by omega⟩]
        have hd_eq : (h - p.support.min' hp).toNat = N := by omega
        have harg : i + 1 + ((N - 1 : ℕ) : ℤ) = g + h := by omega
        rw [harg]
        exact hocc h hh
    let toF : X.carrier → Y.carrier := fun x =>
      ⟨fun i : ℤ => fun k : Fin N => x.1 (i + (k : ℤ)), htoY x⟩
    let invF : Y.carrier → X.carrier := fun y =>
      ⟨fun i : ℤ => y.1 i ⟨0, by omega⟩, htoX y⟩
    have hleft : Function.LeftInverse invF toF := by
      intro x
      apply Subtype.ext
      funext i
      simp [invF, toF]
    have hright : Function.RightInverse invF toF := by
      intro y
      have hy_edge : ∀ i : ℤ, EdgeOK (y.1 i) (y.1 (i + 1)) := fun i => by
        have h1 : M (y.1 i) (y.1 (i + 1)) = 1 := y.2 i
        dsimp only [M] at h1
        by_contra hnot
        simp only [hnot, ↓reduceIte] at h1
        exact Nat.zero_ne_one h1
      have hcoord : ∀ (i : ℤ) (k : Fin N), y.1 i k = y.1 (i + (k : ℤ)) ⟨0, by omega⟩ := by
        intro i ⟨k, hk⟩
        induction k generalizing i with
        | zero => simp
        | succ k ih =>
          have hov := (hy_edge i).1 ⟨k, by omega⟩
          have hstep := ih (i + 1) (by omega)
          have harg : i + 1 + (k : ℤ) = i + ((k + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [harg] at hstep
          exact hov.trans hstep
      apply Subtype.ext
      funext i k
      exact (hcoord i k).symm
    have hcont_to : Continuous toF := by
      rw [continuous_induced_rng, continuous_pi_iff]
      intro i
      rw [continuous_pi_iff]
      intro k
      exact (continuous_apply (i + (k : ℤ))).comp continuous_subtype_val
    have hcont_inv : Continuous invF := by
      rw [continuous_induced_rng, continuous_pi_iff]
      intro i
      have hcoord_cont : Continuous (fun v : V => v ⟨0, by omega⟩) := continuous_of_discreteTopology
      exact hcoord_cont.comp ((continuous_apply i).comp continuous_subtype_val)
    let e : X.carrier ≃ₜ Y.carrier :=
      { toFun := toF
        invFun := invF
        left_inv := hleft
        right_inv := hright
        continuous_toFun := hcont_to
        continuous_invFun := hcont_inv }
    have hcomm : IsShiftCommuting X Y e := by
      intro x x' hx'
      ext i k
      change x'.1 (i + (k : ℤ)) = x.1 (1 + i + (k : ℤ))
      have hk := congrFun hx' (i + (k : ℤ))
      simp only [shift] at hk
      rw [hk]
      exact congrArg x.1 (by ring)
    exact ⟨V, fV, inferInstance, hdiscV, M, Y, hM01, rfl, ⟨e, hcomm⟩⟩

/-- Topological conjugacy preserves being a subshift of finite type. -/
theorem sft_conjugacy_invariant_proof.{u, v} : Claim.sft_conjugacy_invariant.{u, v} := by
  classical
  intro A B _ _ _ _ _ _ _ _ X Y ⟨e, hcomm⟩ ⟨F, hFfin, hXeq⟩
  by_cases hXne : X.carrier.Nonempty
  · have hYne : Y.carrier.Nonempty := by
      rcases hXne with ⟨x, hx⟩
      exact ⟨(e ⟨x, hx⟩).1, (e ⟨x, hx⟩).2⟩
    have hcomm_symm : IsShiftCommuting Y X e.symm := isShiftCommuting_symm hcomm
    have hsbc1 : IsSlidingBlockCode X Y e :=
      (curtis_hedlund_lyndon_proof X Y e).mp ⟨e.continuous, hcomm⟩
    have hsbc2 : IsSlidingBlockCode Y X e.symm :=
      (curtis_hedlund_lyndon_proof Y X e.symm).mp ⟨e.symm.continuous, hcomm_symm⟩
    rcases hsbc1 with ⟨m₁, a₁, Φ, hΦ⟩
    rcases hsbc2 with ⟨m₂, a₂, Ψ, hΨ⟩
    let Φ_ext : (Fin (m₁ + a₁ + 1) → A) → B := fun w =>
      if hw : IsWord X (m₁ + a₁ + 1) w then Φ ⟨w, hw⟩ else default
    let Ψ_ext : (Fin (m₂ + a₂ + 1) → B) → A := fun w =>
      if hw : IsWord Y (m₂ + a₂ + 1) w then Ψ ⟨w, hw⟩ else default
    let φ_ext : (ℤ → A) → (ℤ → B) := fun x i =>
      Φ_ext (fun k : Fin (m₁ + a₁ + 1) => x (i - (m₁ : ℤ) + (k : ℤ)))
    let ψ_ext : (ℤ → B) → (ℤ → A) := fun y i =>
      Ψ_ext (fun k : Fin (m₂ + a₂ + 1) => y (i - (m₂ : ℤ) + (k : ℤ)))
    have hφ_on_X : ∀ x : X.carrier, φ_ext x.1 = (e x).1 := by
      intro x
      funext i
      have hw := isWord_window x i m₁ a₁
      simp only [φ_ext, Φ_ext, hw, ↓reduceDIte]
      exact (hΦ x i hw).symm
    have hψ_on_Y : ∀ y : Y.carrier, ψ_ext y.1 = (e.symm y).1 := by
      intro y
      funext i
      have hw := isWord_window y i m₂ a₂
      simp only [ψ_ext, Ψ_ext, hw, ↓reduceDIte]
      exact (hΨ y i hw).symm
    have hψ_shift : ∀ (g : ℤ) (y : ℤ → B), ψ_ext (shift g y) = shift g (ψ_ext y) := by
      intro g y
      funext i
      simp only [ψ_ext, shift]
      congr 1
      funext k
      exact congrArg y (by ring)
    have hφ_shift : ∀ (g : ℤ) (x : ℤ → A), φ_ext (shift g x) = shift g (φ_ext x) := by
      intro g x
      funext i
      simp only [φ_ext, shift]
      congr 1
      funext k
      exact congrArg x (by ring)
    have hψ_local : ∀ (y₁ y₂ : ℤ → B) (i : ℤ),
        (∀ j : ℤ, i - (m₂ : ℤ) ≤ j → j ≤ i + (a₂ : ℤ) → y₁ j = y₂ j) →
        ψ_ext y₁ i = ψ_ext y₂ i := by
      intro y₁ y₂ i hagree
      simp only [ψ_ext]
      congr 1
      funext k
      exact hagree (i - (m₂ : ℤ) + (k : ℤ)) (by omega) (by omega)
    have hφψ_local : ∀ (y₁ y₂ : ℤ → B),
        (∀ j : ℤ, -((m₁ + m₂ : ℕ) : ℤ) ≤ j → j ≤ ((a₁ + a₂ : ℕ) : ℤ) → y₁ j = y₂ j) →
        φ_ext (ψ_ext y₁) 0 = φ_ext (ψ_ext y₂) 0 := by
      intro y₁ y₂ hagree
      simp only [φ_ext]
      congr 1
      funext k
      apply hψ_local y₁ y₂ (0 - (m₁ : ℤ) + (k : ℤ))
      intro j hlo hhi
      exact hagree j (by omega) (by omega)
    let U_p (p : Pattern A ℤ) : Finset ℤ :=
      p.support.biUnion (fun h => Finset.Icc (h - (m₂ : ℤ)) (h + (a₂ : ℤ)))
    let F_p (p : Pattern A ℤ) : Set (Pattern B ℤ) :=
      {q : Pattern B ℤ | q.support = U_p p ∧ p.occursInAt (ψ_ext q.config) 0}
    let U_id : Finset ℤ := Finset.Icc (-((m₁ + m₂ : ℕ) : ℤ)) ((a₁ + a₂ : ℕ) : ℤ)
    let F_id : Set (Pattern B ℤ) :=
      {q : Pattern B ℤ | q.support = U_id ∧ φ_ext (ψ_ext q.config) 0 ≠ q.config 0}
    let F' : Set (Pattern B ℤ) := (⋃ p ∈ F, F_p p) ∪ F_id
    have hFp_fin : ∀ p : Pattern A ℤ, (F_p p).Finite := fun p =>
      (finite_setOfPred_pattern_support_eq (U_p p)).subset (fun _ hq => hq.1)
    have hFid_fin : F_id.Finite :=
      (finite_setOfPred_pattern_support_eq U_id).subset (fun _ hq => hq.1)
    have hF'_fin : F'.Finite :=
      (hFfin.biUnion fun p _ => hFp_fin p).union hFid_fin
    have hY_eq : Y.carrier = forbidden F' := by
      ext y
      constructor
      · intro hy q hqF' g hocc
        rcases hqF' with hmem | hmem
        · simp only [Set.mem_iUnion] at hmem
          rcases hmem with ⟨p, hpF, hqsupp, hqocc⟩
          have hagree : ∀ j ∈ U_p p, shift g y j = q.config j := fun j hj => by
            rw [← hqsupp] at hj
            exact hocc j hj
          have hp_occ : p.occursInAt (ψ_ext y) g := by
            intro h hh
            have h1 : (shift g (ψ_ext y)) h = ψ_ext (shift g y) h :=
              (congrFun (hψ_shift g y) h).symm
            have h2 : ψ_ext (shift g y) h = ψ_ext q.config h := by
              apply hψ_local
              intro j hlo hhi
              exact hagree j (Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩)
            have h3 : ψ_ext q.config h = p.config h := by
              have := hqocc h hh
              simpa using this
            simpa [shift] using h1.trans (h2.trans h3)
          have hxmem : ψ_ext y ∈ X.carrier := by
            rw [hψ_on_Y ⟨y, hy⟩]
            exact (e.symm ⟨y, hy⟩).2
          rw [hXeq] at hxmem
          exact hxmem p hpF g hp_occ
        · rcases hmem with ⟨hqsupp, hqneq⟩
          have hagree : ∀ j : ℤ, -((m₁ + m₂ : ℕ) : ℤ) ≤ j → j ≤ ((a₁ + a₂ : ℕ) : ℤ) →
              shift g y j = q.config j := fun j hlo hhi => by
            apply hocc j
            rw [hqsupp]
            exact Finset.mem_Icc.mpr ⟨hlo, hhi⟩
          have h0eq : y g = q.config 0 := by
            have := hagree 0 (by omega) (by omega)
            simpa [shift] using this
          have hcomp_eq : φ_ext (ψ_ext (shift g y)) 0 = φ_ext (ψ_ext q.config) 0 :=
            hφψ_local (shift g y) q.config hagree
          have hshift_eq : φ_ext (ψ_ext (shift g y)) 0 = φ_ext (ψ_ext y) g := by
            rw [hψ_shift, hφ_shift]
            simp [shift]
          have hid : φ_ext (ψ_ext y) = y := by
            rw [hψ_on_Y ⟨y, hy⟩, hφ_on_X (e.symm ⟨y, hy⟩)]
            simp
          apply hqneq
          rw [← hcomp_eq, hshift_eq, hid, h0eq]
      · intro hy
        have hx_in_X : ψ_ext y ∈ X.carrier := by
          rw [hXeq]
          intro p hpF g hocc
          let q : Pattern B ℤ := Pattern.fromConfig (shift g y) (U_p p)
          have hq_in : q ∈ F' := by
            left
            refine Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hpF, rfl, ?_⟩⟩
            intro h hh
            have h1 : ψ_ext q.config h = ψ_ext (shift g y) h := by
              apply hψ_local
              intro j hlo hhi
              have hj : j ∈ U_p p := Finset.mem_biUnion.mpr ⟨h, hh, Finset.mem_Icc.mpr ⟨hlo, hhi⟩⟩
              simp [q, Pattern.fromConfig, hj]
            have h2 : ψ_ext (shift g y) h = ψ_ext y (g + h) := congrFun (hψ_shift g y) h
            simpa [zero_add] using h1.trans (h2.trans (hocc h hh))
          have hq_occ : q.occursInAt y g := by
            intro j hj
            simp only [q, Pattern.fromConfig] at hj ⊢
            simp [hj, shift]
          exact hy q hq_in g hq_occ
        have hφψ_id : φ_ext (ψ_ext y) = y := by
          funext g
          by_contra hneq
          let q : Pattern B ℤ := Pattern.fromConfig (shift g y) U_id
          have hq_in : q ∈ F' := by
            right
            refine ⟨rfl, ?_⟩
            have h1 : φ_ext (ψ_ext q.config) 0 = φ_ext (ψ_ext (shift g y)) 0 := by
              apply hφψ_local
              intro j hlo hhi
              have hj : j ∈ U_id := Finset.mem_Icc.mpr ⟨hlo, hhi⟩
              simp [q, Pattern.fromConfig, hj]
            have h2 : φ_ext (ψ_ext (shift g y)) 0 = φ_ext (ψ_ext y) g := by
              rw [hψ_shift, hφ_shift]
              simp [shift]
            have h0mem : (0 : ℤ) ∈ U_id := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
            have h3 : q.config 0 = y g := by simp [q, Pattern.fromConfig, h0mem, shift]
            rw [h1, h2, h3]
            exact hneq
          have hq_occ : q.occursInAt y g := by
            intro j hj
            simp only [q, Pattern.fromConfig] at hj ⊢
            simp [hj, shift]
          exact hy q hq_in g hq_occ
        have hy_eq_e : y = (e ⟨ψ_ext y, hx_in_X⟩).1 := by
          rw [← hφ_on_X ⟨ψ_ext y, hx_in_X⟩, hφψ_id]
        rw [hy_eq_e]
        exact (e ⟨ψ_ext y, hx_in_X⟩).2
    refine ⟨F', hF'_fin, ?_⟩
    cases Y
    simp only [Subshift.ofForbidden, Subshift.mk.injEq]
    exact hY_eq
  · let p₀ : Pattern B ℤ := ⟨fun _ => default, ∅, fun _ _ => rfl⟩
    have hY_eq : Y.carrier = forbidden {p₀} := by
      ext y
      constructor
      · intro hy
        exact absurd ⟨(e.symm ⟨y, hy⟩).1, (e.symm ⟨y, hy⟩).2⟩ hXne
      · intro hy
        exfalso
        exact hy p₀ (Set.mem_singleton p₀) 0 (fun h hh => by simp [p₀] at hh)
    refine ⟨{p₀}, Set.finite_singleton p₀, ?_⟩
    cases Y
    simp only [Subshift.ofForbidden, Subshift.mk.injEq]
    exact hY_eq

end TruthMines.Dynamics.SymbolicDynamics
