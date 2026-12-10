import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# All-Prime Polar-Rank Equidistribution for Degree-`≤ 2` Polynomial Queries (`arXiv:2609.35927`)

In Krajíček's `AC⁰[p]`-Frege pseudo-solution framework (`arXiv:2609.35927`, September 2026) and
subsequent analyses (`TomzxCode/p-np`, October 2026, which treated `p = 2` via `(-1)^{Q(x)}` bias
and left odd primes `p ≥ 3` open), bounding the branching skew of adaptive degree-`≤ 2` polynomial
queries over `𝔽_p` requires controlling the fiber deviation `|{u ∈ V : Q(u) = c}| - |V| / p` in
terms of the rank of the bilinear polar form `B_Q(u, v) = Q(u + v) - Q(u) - Q(v) + Q(0)`.

This module proves an **all-characteristic, complex-free, division-free `L²` and pointwise fiber
equidistribution bound** over **every** finite field `Fq` (simultaneously covering `p = 2`, every
odd prime `p ≥ 3`, and every prime power `q`):

1. **Universal Degree-`≤ 2` Polar Identity without Dividing by `2`
   (`polarQuadratic_of_affine_add_bilinear`)**:
   Every quadratic map `Q(u) = c₀ + ℓ(u) + Φ(u, u)` built from a constant `c₀`, linear form `ℓ`,
   and bilinear form `Φ` satisfies `Q(u + v) - Q(u) = B(v)(u) + (Q(v) - Q(0))` with polar form
   `B(v)(u) = Φ(u, v) + Φ(v, u)` in **every** characteristic (including `char = 2` and all odd
   primes `p ≥ 3`).

2. **Nonzero Linear Functional Exact Equidistribution (`card_linearFunctional_fiber_mul_card_field`)**:
   For any nonzero `Fq`-linear functional `φ : V →ₗ[Fq] Fq` (`φ ≠ 0`) and every `c : Fq`,
   `card {u : V // φ u = c} * card Fq = card V`.

3. **All-Prime Collision & `L²` Centered Fiber Variance Bound
   (`mul_sum_sq_fiberCount_le_of_polar`, `sum_sq_centered_fiberCount_mul_pow_le`,
   `sq_centered_fiberCount_mul_pow_le`)**:
   For any polar-quadratic map `Q : (Fin n → Fq) → Fq` with polar representation
   `B : (Fin n → Fq) →ₗ[Fq] (Fin n → Fq)` (via standard dot-product pairing) of `Fq`-rank
   `r = finrank Fq (range B)`,
   `(∑ c : Fq, ((card Fq : ℤ) * fiberCount Q c - (card (Fin n → Fq) : ℤ)) ^ 2) * (card Fq : ℤ) ^ r ≤
     (card Fq : ℤ) * ((card Fq : ℤ) - 1) * (card (Fin n → Fq) : ℤ) ^ 2`,
   and hence for **every** target branch `c : Fq`,
   `((card Fq : ℤ) * fiberCount Q c - (card (Fin n → Fq) : ℤ)) ^ 2 * (card Fq : ℤ) ^ r ≤
     (card Fq : ℤ) * ((card Fq : ℤ) - 1) * (card (Fin n → Fq) : ℤ) ^ 2`.
-/

set_option autoImplicit false

open scoped BigOperators

namespace TruthMines.PvsNPBarriers

/-- Fiber count `|{u : V // Q u = c}|` of a query `Q : V → Fq` at branch value `c : Fq`. -/
def fiberCount {V Fq : Type*} [Fintype V] [DecidableEq Fq] (Q : V → Fq) (c : Fq) : ℕ :=
  Fintype.card {u : V // Q u = c}

/-- Sum of fiber counts across all `c : Fq` equals `card V`. -/
theorem sum_fiberCount_eq_card {V Fq : Type*} [Fintype V] [Fintype Fq] [DecidableEq Fq]
    (Q : V → Fq) :
    ∑ c : Fq, fiberCount Q c = Fintype.card V := by
  unfold fiberCount
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun s => s.2.1
      invFun := fun u => ⟨Q u, ⟨u, rfl⟩⟩
      left_inv := fun ⟨_, ⟨_, hEq⟩⟩ => by
        subst hEq
        rfl
      right_inv := fun _ => rfl }

/-- Sum of squared fiber counts equals the collision cardinality `card {p : V × V // Q p.1 = Q p.2}`. -/
theorem sum_sq_fiberCount_eq_card_collisions {V Fq : Type*} [Fintype V] [Fintype Fq]
    [DecidableEq Fq] (Q : V → Fq) :
    ∑ c : Fq, (fiberCount Q c) ^ 2 = Fintype.card {p : V × V // Q p.1 = Q p.2} := by
  have hEach : ∀ c : Fq, (fiberCount Q c) ^ 2 =
      Fintype.card ({u : V // Q u = c} × {w : V // Q w = c}) := by
    intro c
    simp [fiberCount, sq, Fintype.card_prod]
  simp_rw [hEach]
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨_, ⟨u, hu⟩, ⟨w, hw⟩⟩ => ⟨(u, w), hu.trans hw.symm⟩
      invFun := fun ⟨(u, w), hEq⟩ => ⟨Q u, ⟨u, rfl⟩, ⟨w, hEq.symm⟩⟩
      left_inv := fun ⟨_, ⟨_, rfl⟩, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨(_, _), _⟩ => rfl }

/-- Every nonzero `Fq`-linear functional `φ : V →ₗ[Fq] Fq` (`φ ≠ 0`) is perfectly equidistributed:
`card {u : V // φ u = c} * card Fq = card V` for every `c : Fq`. -/
theorem card_linearFunctional_fiber_mul_card_field {Fq V : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [AddCommGroup V] [Module Fq V] [Fintype V]
    (φ : V →ₗ[Fq] Fq) (hNeZero : φ ≠ 0) (c : Fq) :
    Fintype.card {u : V // φ u = c} * Fintype.card Fq = Fintype.card V := by
  have hExists : ∃ u₀ : V, φ u₀ ≠ 0 := by
    by_contra hAllZero
    push Not at hAllZero
    apply hNeZero
    ext u
    simpa using hAllZero u
  rcases hExists with ⟨u₀, hu₀⟩
  have hSurj : ∀ y : Fq, ∃ w : V, φ w = y := by
    intro y
    refine ⟨(y * (φ u₀)⁻¹) • u₀, ?_⟩
    rw [map_smul, smul_eq_mul, mul_assoc, inv_mul_cancel₀ hu₀, mul_one]
  have hEqZero : ∀ y : Fq,
      Fintype.card {u : V // φ u = y} = Fintype.card {u : V // φ u = 0} := by
    intro y
    rcases hSurj y with ⟨w, hw⟩
    refine Fintype.card_congr
      { toFun := fun u => ⟨u.1 - w, by rw [map_sub, u.2, hw, sub_self]⟩
        invFun := fun ξ => ⟨ξ.1 + w, by rw [map_add, ξ.2, zero_add, hw]⟩
        left_inv := fun ⟨u, _⟩ => Subtype.ext (sub_add_cancel u w)
        right_inv := fun ⟨ξ, _⟩ => Subtype.ext (add_sub_cancel_right ξ w) }
  have hSum := sum_fiberCount_eq_card (fun u : V => φ u)
  unfold fiberCount at hSum
  simp_rw [hEqZero] at hSum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hSum
  rw [hEqZero c, mul_comm]
  exact hSum

/-- Standard dot-product linear functional on `Fin n → Fq` induced by a vector `w : Fin n → Fq`. -/
def dotFunctional {Fq : Type*} [CommRing Fq] {n : ℕ} (w : Fin n → Fq) :
    (Fin n → Fq) →ₗ[Fq] Fq where
  toFun u := ∑ i : Fin n, w i * u i
  map_add' u₁ u₂ := by
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' a u := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

lemma dotFunctional_ne_zero_of_ne_zero {Fq : Type*} [CommRing Fq] [Nontrivial Fq]
    {n : ℕ} {w : Fin n → Fq} (hw : w ≠ 0) :
    dotFunctional w ≠ 0 := by
  intro hZero
  apply hw
  funext i₀
  have hExists : w i₀ = 0 := by
    classical
    let e : Fin n → Fq := fun i => if i = i₀ then 1 else 0
    have hEval : dotFunctional w e = 0 := by
      rw [hZero]
      rfl
    simpa [dotFunctional, e] using hEval
  exact hExists

/-- Characteristic-free polar identity for any degree-`≤ 2` polynomial function
`Q(u) = c₀ + ℓ(u) + Φ(u, u)` built from a constant, linear form, and bilinear form (no division by
`2` required, valid over `𝔽₂` and every odd prime field `𝔽_p`). -/
theorem polarQuadratic_of_affine_add_bilinear {Fq V : Type*} [CommRing Fq]
    [AddCommGroup V] [Module Fq V]
    (c₀ : Fq) (ℓ : V →ₗ[Fq] Fq) (Φ : V →ₗ[Fq] V →ₗ[Fq] Fq) (u v : V) :
    (c₀ + ℓ (u + v) + Φ (u + v) (u + v)) - (c₀ + ℓ u + Φ u u) =
      (Φ u v + Φ v u) + ((c₀ + ℓ v + Φ v v) - (c₀ + ℓ 0 + Φ 0 0)) := by
  simp only [map_add, LinearMap.add_apply, map_zero]
  ring

/-- Polar rank `finrank Fq (range B)` of a linear polar operator `B : (Fin n → Fq) →ₗ[Fq] (Fin n → Fq)`. -/
noncomputable def polarOperatorRank {Fq : Type*} [Field Fq] {n : ℕ}
    (B : (Fin n → Fq) →ₗ[Fq] (Fin n → Fq)) : ℕ :=
  Module.finrank Fq (LinearMap.range B)

/-- Domain cardinality factors as `(card Fq) ^ (polarOperatorRank B) * card {v // B v = 0}`. -/
theorem card_vec_eq_pow_polarOperatorRank_mul_zeroFiber {Fq : Type*} [Field Fq]
    [Fintype Fq] [DecidableEq Fq] {n : ℕ}
    (B : (Fin n → Fq) →ₗ[Fq] (Fin n → Fq)) :
    Fintype.card (Fin n → Fq) =
      (Fintype.card Fq) ^ (polarOperatorRank B) *
        Fintype.card {v : Fin n → Fq // B v = 0} := by
  classical
  have hDom : Fintype.card (Fin n → Fq) =
      Fintype.card (LinearMap.range B) * Fintype.card {v : Fin n → Fq // B v = 0} := by
    have hPart : Fintype.card (Fin n → Fq) =
        Fintype.card (Σ y : LinearMap.range B, {v : Fin n → Fq // B v = y.1}) := by
      refine Fintype.card_congr
        { toFun := fun v => ⟨⟨B v, LinearMap.mem_range_self B v⟩, ⟨v, rfl⟩⟩
          invFun := fun s => s.2.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨⟨_, _⟩, ⟨_, hEq⟩⟩ => by
            dsimp only at hEq
            subst hEq
            rfl }
    rw [hPart, Fintype.card_sigma]
    have hEach : ∀ y : LinearMap.range B,
        Fintype.card {v : Fin n → Fq // B v = y.1} =
          Fintype.card {v : Fin n → Fq // B v = 0} := by
      intro ⟨y, v₀, hv₀⟩
      refine Fintype.card_congr
        { toFun := fun v => ⟨v.1 - v₀, by rw [map_sub, v.2, hv₀, sub_self]⟩
          invFun := fun ξ => ⟨ξ.1 + v₀, by rw [map_add, ξ.2, zero_add, hv₀]⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (sub_add_cancel v v₀)
          right_inv := fun ⟨ξ, _⟩ => Subtype.ext (add_sub_cancel_right ξ v₀) }
    simp [hEach]
  have hRange : Fintype.card (LinearMap.range B) =
      (Fintype.card Fq) ^ (polarOperatorRank B) := by
    unfold polarOperatorRank
    let b := Module.finBasis Fq (LinearMap.range B)
    rw [Fintype.card_congr b.equivFun.toEquiv]
    simp
  rw [← hRange, ← hDom]

/-- **All-Prime Quadratic Collision Bound**:
if `Q : (Fin n → Fq) → Fq` satisfies the polar difference identity
`Q (u + v) - Q u = dotFunctional (B v) u + (Q v - Q 0)` for a linear operator `B`, then
`(∑ c : Fq, (fiberCount Q c) ^ 2) * card Fq ≤ (card V)^2 + (card Fq - 1) * card {v // B v = 0} * card V`. -/
theorem mul_sum_sq_fiberCount_le_of_polar {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {n : ℕ} (Q : (Fin n → Fq) → Fq) (B : (Fin n → Fq) →ₗ[Fq] (Fin n → Fq))
    (hPolar : ∀ u v : Fin n → Fq,
      Q (u + v) - Q u = dotFunctional (B v) u + (Q v - Q 0)) :
    (∑ c : Fq, (fiberCount Q c) ^ 2) * Fintype.card Fq ≤
      (Fintype.card (Fin n → Fq)) ^ 2 +
        (Fintype.card Fq - 1) * Fintype.card {v : Fin n → Fq // B v = 0} *
          Fintype.card (Fin n → Fq) := by
  let V := Fin n → Fq
  rw [sum_sq_fiberCount_eq_card_collisions Q]
  have hShift : Fintype.card {p : V × V // Q p.1 = Q p.2} =
      ∑ v : V, Fintype.card {u : V // dotFunctional (B v) u = -(Q v - Q 0)} := by
    rw [← Fintype.card_sigma]
    refine Fintype.card_congr
      { toFun := fun ⟨(w, u), hEq⟩ =>
          ⟨w - u, ⟨u, by
            have hDiff : Q (u + (w - u)) - Q u = 0 := by
              rw [add_sub_cancel, hEq, sub_self]
            have hPol := hPolar u (w - u)
            rw [hDiff] at hPol
            exact eq_neg_of_add_eq_zero_left hPol.symm⟩⟩
        invFun := fun ⟨v, ⟨u, hLin⟩⟩ =>
          ⟨(u + v, u), by
            have hPol := hPolar u v
            rw [hLin, neg_add_cancel] at hPol
            exact sub_eq_zero.mp hPol⟩
        left_inv := fun ⟨(w, u), _⟩ => by
          apply Subtype.ext
          exact Prod.ext (add_sub_cancel u w) rfl
        right_inv := fun ⟨v, ⟨u, hLin⟩⟩ => by
          have mkEq : ∀ (v' : V) (_ : v' = v)
              (h' : dotFunctional (B v') u = -(Q v' - Q 0)),
              (⟨v', ⟨u, h'⟩⟩ :
                (v : V) × {u : V // dotFunctional (B v) u = -(Q v - Q 0)}) =
                ⟨v, ⟨u, hLin⟩⟩ := by
            rintro _ rfl _
            rfl
          exact mkEq (u + v - u) (add_sub_cancel_left u v) _ }
  rw [hShift, Finset.sum_mul]
  have hTermLe : ∀ v : V,
      Fintype.card {u : V // dotFunctional (B v) u = -(Q v - Q 0)} * Fintype.card Fq ≤
        Fintype.card V +
          (if B v = 0 then (Fintype.card Fq - 1) * Fintype.card V else 0) := by
    intro v
    by_cases hBv : B v = 0
    · have hIf : (if B v = 0 then (Fintype.card Fq - 1) * Fintype.card V else 0) =
          (Fintype.card Fq - 1) * Fintype.card V := by simp [hBv]
      rw [hIf]
      have hSubLe : Fintype.card {u : V // dotFunctional (B v) u = -(Q v - Q 0)} ≤
          Fintype.card V := Fintype.card_subtype_le _
      have hFqPos : 1 ≤ Fintype.card Fq := Fintype.card_pos
      have hExpand : Fintype.card V + (Fintype.card Fq - 1) * Fintype.card V =
          Fintype.card V * Fintype.card Fq := by
        have hSubAdd : 1 + (Fintype.card Fq - 1) = Fintype.card Fq := by omega
        calc
          Fintype.card V + (Fintype.card Fq - 1) * Fintype.card V
            = (1 + (Fintype.card Fq - 1)) * Fintype.card V := by ring
          _ = Fintype.card Fq * Fintype.card V := by rw [hSubAdd]
          _ = Fintype.card V * Fintype.card Fq := mul_comm _ _
      rw [hExpand]
      exact Nat.mul_le_mul_right _ hSubLe
    · have hIf : (if B v = 0 then (Fintype.card Fq - 1) * Fintype.card V else 0) = 0 := by
        simp [hBv]
      rw [hIf, add_zero]
      exact le_of_eq (card_linearFunctional_fiber_mul_card_field
        (dotFunctional (B v)) (dotFunctional_ne_zero_of_ne_zero hBv) (-(Q v - Q 0)))
  calc
    (∑ v : V, Fintype.card {u : V // dotFunctional (B v) u = -(Q v - Q 0)} *
        Fintype.card Fq)
      ≤ ∑ v : V, (Fintype.card V +
          if B v = 0 then (Fintype.card Fq - 1) * Fintype.card V else 0) :=
          Finset.sum_le_sum fun v _ => hTermLe v
    _ = (∑ _v : V, Fintype.card V) +
          ∑ v : V, (if B v = 0 then (Fintype.card Fq - 1) * Fintype.card V else 0) :=
          Finset.sum_add_distrib
    _ = (Fintype.card V) ^ 2 +
          (Fintype.card Fq - 1) * Fintype.card {v : V // B v = 0} * Fintype.card V := by
          have hFirst : (∑ _v : V, Fintype.card V) = (Fintype.card V) ^ 2 := by
            simp [sq]
          have hSecond :
              (∑ v : V, if B v = 0 then (Fintype.card Fq - 1) * Fintype.card V else 0) =
                ((Finset.univ : Finset V).filter (fun v => B v = 0)).card *
                  ((Fintype.card Fq - 1) * Fintype.card V) := by
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
          have hFilterCard :
              ((Finset.univ : Finset V).filter (fun v => B v = 0)).card =
                Fintype.card {v : V // B v = 0} :=
            (Fintype.card_subtype (fun v : V => B v = 0)).symm
          rw [hFirst, hSecond, hFilterCard]
          ring

/-- **All-Prime Centered `L²` Fiber Variance Bound for Degree-`≤ 2` Queries**:
over **every** finite field `Fq` (both `p = 2` and every odd prime `p ≥ 3`),
`(∑ c : Fq, ((card Fq : ℤ) * fiberCount Q c - card V)^2) * (card Fq)^(polarOperatorRank B) ≤
  card Fq * (card Fq - 1) * (card V)^2`. -/
theorem sum_sq_centered_fiberCount_mul_pow_le {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {n : ℕ} (Q : (Fin n → Fq) → Fq)
    (B : (Fin n → Fq) →ₗ[Fq] (Fin n → Fq))
    (hPolar : ∀ u v : Fin n → Fq,
      Q (u + v) - Q u = dotFunctional (B v) u + (Q v - Q 0)) :
    (∑ c : Fq, ((Fintype.card Fq : ℤ) * (fiberCount Q c : ℤ) -
        (Fintype.card (Fin n → Fq) : ℤ)) ^ 2) *
      (Fintype.card Fq : ℤ) ^ (polarOperatorRank B) ≤
      (Fintype.card Fq : ℤ) * ((Fintype.card Fq : ℤ) - 1) *
        (Fintype.card (Fin n → Fq) : ℤ) ^ 2 := by
  let q : ℤ := Fintype.card Fq
  let N : ℤ := Fintype.card (Fin n → Fq)
  let K : ℤ := Fintype.card {v : Fin n → Fq // B v = 0}
  let r : ℕ := polarOperatorRank B
  have hqGe : (2 : ℤ) ≤ q := by
    dsimp only [q]
    exact_mod_cast (Fintype.one_lt_card (α := Fq))
  have hSumFib : ∑ c : Fq, (fiberCount Q c : ℤ) = N := by
    dsimp only [N]
    exact_mod_cast sum_fiberCount_eq_card Q
  have hVar :
      (∑ c : Fq, (q * (fiberCount Q c : ℤ) - N) ^ 2) =
        q * ((∑ c : Fq, (fiberCount Q c : ℤ) ^ 2) * q - N ^ 2) := by
    have hExpand : ∀ c : Fq,
        (q * (fiberCount Q c : ℤ) - N) ^ 2 =
          q ^ 2 * (fiberCount Q c : ℤ) ^ 2 - (2 * q * N) * (fiberCount Q c : ℤ) + N ^ 2 := by
      intro c
      ring
    simp_rw [hExpand]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      hSumFib]
    have hConst : (∑ _c : Fq, N ^ 2) = q * N ^ 2 := by
      dsimp only [q]
      simp
    rw [hConst]
    ring
  have hCollNat := mul_sum_sq_fiberCount_le_of_polar Q B hPolar
  have hFqGeOne : 1 ≤ Fintype.card Fq := Fintype.card_pos
  have hCollInt :
      (∑ c : Fq, (fiberCount Q c : ℤ) ^ 2) * q ≤ N ^ 2 + (q - 1) * K * N := by
    dsimp only [q, N, K]
    have hCast : ((Fintype.card Fq - 1 : ℕ) : ℤ) = (Fintype.card Fq : ℤ) - 1 :=
      Int.ofNat_sub hFqGeOne
    rw [← hCast]
    exact_mod_cast hCollNat
  have hFactNat := card_vec_eq_pow_polarOperatorRank_mul_zeroFiber B
  have hFactInt : N = q ^ r * K := by
    dsimp only [N, q, r, K]
    exact_mod_cast hFactNat
  calc
    (∑ c : Fq, (q * (fiberCount Q c : ℤ) - N) ^ 2) * q ^ r
      = q * (((∑ c : Fq, (fiberCount Q c : ℤ) ^ 2) * q - N ^ 2)) * q ^ r := by
          rw [hVar]
    _ ≤ q * ((q - 1) * K * N) * q ^ r := by
          have hDiffLe : (∑ c : Fq, (fiberCount Q c : ℤ) ^ 2) * q - N ^ 2 ≤ (q - 1) * K * N := by
            linarith
          have hqNonneg : 0 ≤ q := by linarith
          have hqrNonneg : 0 ≤ q ^ r := pow_nonneg hqNonneg r
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hDiffLe hqNonneg) hqrNonneg
    _ = q * (q - 1) * (q ^ r * K) * N := by ring
    _ = q * (q - 1) * N ^ 2 := by
          rw [← hFactInt]
          ring

/-- **Pointwise Single-Branch Equidistribution Bound for Degree-`≤ 2` Queries over Every Finite Field**:
for **every** finite field `Fq` (`p = 2` and every odd prime `p ≥ 3`) and **every** branch outcome
`c : Fq`,
`((card Fq : ℤ) * fiberCount Q c - card V)^2 * (card Fq)^(polarOperatorRank B) ≤
  card Fq * (card Fq - 1) * (card V)^2`. -/
theorem sq_centered_fiberCount_mul_pow_le {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] {n : ℕ} (Q : (Fin n → Fq) → Fq)
    (B : (Fin n → Fq) →ₗ[Fq] (Fin n → Fq))
    (hPolar : ∀ u v : Fin n → Fq,
      Q (u + v) - Q u = dotFunctional (B v) u + (Q v - Q 0))
    (c : Fq) :
    ((Fintype.card Fq : ℤ) * (fiberCount Q c : ℤ) -
        (Fintype.card (Fin n → Fq) : ℤ)) ^ 2 *
      (Fintype.card Fq : ℤ) ^ (polarOperatorRank B) ≤
      (Fintype.card Fq : ℤ) * ((Fintype.card Fq : ℤ) - 1) *
        (Fintype.card (Fin n → Fq) : ℤ) ^ 2 := by
  have hSumBound := sum_sq_centered_fiberCount_mul_pow_le Q B hPolar
  set N : ℤ := (Fintype.card (Fin n → Fq) : ℤ)
  set q : ℤ := (Fintype.card Fq : ℤ)
  set r : ℕ := polarOperatorRank B
  have hSingleLe : (q * (fiberCount Q c : ℤ) - N) ^ 2 ≤
      ∑ a : Fq, (q * (fiberCount Q a : ℤ) - N) ^ 2 :=
    Finset.single_le_sum (fun a _ => sq_nonneg (q * (fiberCount Q a : ℤ) - N)) (Finset.mem_univ c)
  have hqNonneg : (0 : ℤ) ≤ q := Int.natCast_nonneg (Fintype.card Fq)
  have hPowNonneg : (0 : ℤ) ≤ q ^ r := pow_nonneg hqNonneg r
  have hStep : (q * (fiberCount Q c : ℤ) - N) ^ 2 * q ^ r ≤
      (∑ a : Fq, (q * (fiberCount Q a : ℤ) - N) ^ 2) * q ^ r :=
    mul_le_mul_of_nonneg_right hSingleLe hPowNonneg
  exact le_trans hStep hSumBound

end TruthMines.PvsNPBarriers
