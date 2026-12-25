module

public import TruthMines.Results.CFILinearSymmetricIPS.LocalGadgets
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Half-Edge Parity Involution (`μ_n(x) = 1`)

Proves that for any finite `3`-regular simple graph `G = (V, E)`, any distinguished vertex
`u ∈ V`, and any enumeration `eV : Fin (m + 1) ≃ V`, the vertex-by-vertex parity recurrence
`μ_k(x) ∈ 𝔽₂[X]` terminates at `μ_m(x) = 1`.

The proof expands `μ_m(x) + 1` as a sum over half-edge bit assignments
`B : ∀ v : V, IncidentEdge G v → 𝔽₂` satisfying an even number of local Tseitin parities,
and cancels all terms in characteristic `2` via a fixed-point-free involution `Φ` that adds
`1` to both half-edge bits of the first conflicted edge.
-/

@[expose] public section

namespace TruthMines.Results.CFILinearSymmetricIPS

/-! ## 1. Pure-`x` local parity polynomials and vertex recurrence -/

/-- Target parity `a_v = [v = u]` at vertex `v` for `F_CFI(G, u, 1)`. -/
def aTarget {V : Type*} [DecidableEq V] (u v : V) : ZMod 2 :=
  if v = u then 1 else 0

/-- Sum of cubic monomials at `v` violating the local Tseitin parity (`τ(v)(x) + 1`). -/
noncomputable def tBadPoly
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (eF : Fin 3 ≃ IncidentEdge G v) :
    MvPolynomial (CFIVar G) (ZMod 2) :=
  ∑ p : ZMod 2 × ZMod 2 × ZMod 2,
    if p.1 + p.2.1 + p.2.2 = aTarget u v then 0
    else
      MvPolynomial.X ((eF 0).1, p.1) *
      MvPolynomial.X ((eF 1).1, p.2.1) *
      MvPolynomial.X ((eF 2).1, p.2.2)

/-- Even-parity local polynomial `τ(v)(x) = 1 + tBadPoly(v)(x)`. -/
noncomputable def tauPoly
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (eF : Fin 3 ≃ IncidentEdge G v) :
    MvPolynomial (CFIVar G) (ZMod 2) :=
  1 + tBadPoly G u v eF

/-- Odd-parity local polynomial `τ̃(v)(x)` summing cubic monomials satisfying `aTarget u v`. -/
noncomputable def ttauPoly
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (eF : Fin 3 ≃ IncidentEdge G v) :
    MvPolynomial (CFIVar G) (ZMod 2) :=
  ∑ p : ZMod 2 × ZMod 2 × ZMod 2,
    if p.1 + p.2.1 + p.2.2 = aTarget u v then
      MvPolynomial.X ((eF 0).1, p.1) *
      MvPolynomial.X ((eF 1).1, p.2.1) *
      MvPolynomial.X ((eF 2).1, p.2.2)
    else 0

/-- Satisfaction bit `[∑_{e ∈ E(v)} α(e) = a_v]` in `𝔽₂` (`1` if satisfied, `0` if violated). -/
def satBit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (α : IncidentEdge G v → ZMod 2) : ZMod 2 :=
  (∑ e : IncidentEdge G v, α e) + aTarget u v + 1

lemma satBit_eq_one_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (α : IncidentEdge G v → ZMod 2) :
    satBit G u v α = 1 ↔ (∑ e : IncidentEdge G v, α e) = aTarget u v := by
  unfold satBit
  generalize (∑ e : IncidentEdge G v, α e) = s
  generalize aTarget u v = a
  rcases zmod2_cases s with rfl | rfl <;> rcases zmod2_cases a with rfl | rfl <;> decide

lemma satBit_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V)
    (α : IncidentEdge G v → ZMod 2) :
    satBit G u v α = 0 ↔ (∑ e : IncidentEdge G v, α e) ≠ aTarget u v := by
  rcases zmod2_cases (satBit G u v α) with h0 | h1
  · simp only [h0, true_iff]
    intro heq
    have h1' := (satBit_eq_one_iff G u v α).mpr heq
    rw [h0] at h1'
    exact absurd h1' (by decide)
  · simp only [h1, (by decide : ¬ ((1 : ZMod 2) = 0)), false_iff, Classical.not_not]
    exact (satBit_eq_one_iff G u v α).mp h1

lemma local_poly_eq_sum_satBit
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u v : V) (eF : Fin 3 ≃ IncidentEdge G v) :
    tBadPoly G u v eF =
      (∑ α : IncidentEdge G v → ZMod 2,
        if satBit G u v α = 0 then
          ∏ e : IncidentEdge G v, MvPolynomial.X (e.1, α e)
        else 0) ∧
    ttauPoly G u v eF =
      (∑ α : IncidentEdge G v → ZMod 2,
        if satBit G u v α = 1 then
          ∏ e : IncidentEdge G v, MvPolynomial.X (e.1, α e)
        else 0) := by
  let equivAlpha : (ZMod 2 × ZMod 2 × ZMod 2) ≃ (IncidentEdge G v → ZMod 2) :=
    { toFun := fun p => mkLocal eF p.1 p.2.1 p.2.2
      invFun := fun α => (α (eF 0), α (eF 1), α (eF 2))
      left_inv := fun ⟨i, j, k⟩ => by simp [mkLocal]
      right_inv := fun α => by
        funext e
        obtain ⟨r, rfl⟩ := eF.surjective e
        fin_cases r <;> simp [mkLocal] }
  constructor
  · rw [← Equiv.sum_comp equivAlpha]
    unfold tBadPoly
    refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ => ?_
    have hsum : (∑ e : IncidentEdge G v, equivAlpha (i, j, k) e) = i + j + k := by
      rw [← Equiv.sum_comp eF]
      simp [equivAlpha, mkLocal, Fin.sum_univ_three, add_assoc]
    have hprod : (∏ e : IncidentEdge G v, MvPolynomial.X (e.1, equivAlpha (i, j, k) e) :
        MvPolynomial (CFIVar G) (ZMod 2)) =
        MvPolynomial.X ((eF 0).1, i) * MvPolynomial.X ((eF 1).1, j) *
          MvPolynomial.X ((eF 2).1, k) := by
      rw [← Equiv.prod_comp eF]
      simp [equivAlpha, mkLocal, Fin.prod_univ_three, mul_assoc]
    by_cases h : i + j + k = aTarget u v
    · have hs : satBit G u v (equivAlpha (i, j, k)) = 1 :=
        (satBit_eq_one_iff G u v _).mpr (hsum.trans h)
      rw [hs, hprod]
      simp [h, (by decide : ¬ ((1 : ZMod 2) = 0))]
    · have hs : satBit G u v (equivAlpha (i, j, k)) = 0 :=
        (satBit_eq_zero_iff G u v _).mpr (fun heq => h (hsum.symm.trans heq))
      rw [hs, hprod]
      simp [h]
  · rw [← Equiv.sum_comp equivAlpha]
    unfold ttauPoly
    refine Finset.sum_congr rfl fun ⟨i, j, k⟩ _ => ?_
    have hsum : (∑ e : IncidentEdge G v, equivAlpha (i, j, k) e) = i + j + k := by
      rw [← Equiv.sum_comp eF]
      simp [equivAlpha, mkLocal, Fin.sum_univ_three, add_assoc]
    have hprod : (∏ e : IncidentEdge G v, MvPolynomial.X (e.1, equivAlpha (i, j, k) e) :
        MvPolynomial (CFIVar G) (ZMod 2)) =
        MvPolynomial.X ((eF 0).1, i) * MvPolynomial.X ((eF 1).1, j) *
          MvPolynomial.X ((eF 2).1, k) := by
      rw [← Equiv.prod_comp eF]
      simp [equivAlpha, mkLocal, Fin.prod_univ_three, mul_assoc]
    by_cases h : i + j + k = aTarget u v
    · have hs : satBit G u v (equivAlpha (i, j, k)) = 1 :=
        (satBit_eq_one_iff G u v _).mpr (hsum.trans h)
      rw [hs, hprod]
      simp [h]
    · have hs : satBit G u v (equivAlpha (i, j, k)) = 0 :=
        (satBit_eq_zero_iff G u v _).mpr (fun heq => h (hsum.symm.trans heq))
      rw [hs, hprod]
      simp [h, (by decide : ¬ ((0 : ZMod 2) = 1))]

/-- Inductive parity pair `(μ_k(x), μ̃_k(x))` along `k < n` for `vSeq : Fin n → V`. -/
noncomputable def muPairFin
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (u : V) (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    {n : ℕ} (vSeq : Fin n → V) :
    (k : ℕ) → k < n → MvPolynomial (CFIVar G) (ZMod 2) × MvPolynomial (CFIVar G) (ZMod 2)
  | 0, hk =>
      let v0 := vSeq ⟨0, hk⟩
      (tauPoly G u v0 (eF v0), ttauPoly G u v0 (eF v0))
  | k + 1, hk =>
      let prev := muPairFin G u eF vSeq k (Nat.lt_of_succ_lt hk)
      let vk := vSeq ⟨k + 1, hk⟩
      let tb := tBadPoly G u vk (eF vk)
      let ta := tauPoly G u vk (eF vk)
      let tta := ttauPoly G u vk (eF vk)
      (prev.1 * tb + ta + prev.2 * tta,
       prev.1 * tta + tta + prev.2 * tb)

/-! ## 2. Prefix half-edge sum over `Fin r` (`r ≤ n`) -/

/-- Sum over partial half-edge assignments on the first `r` vertices (`r ≤ n`) with total
satisfaction parity `p ∈ 𝔽₂`. -/
noncomputable def prefixParitySumFin
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    {n : ℕ} (vSeq : Fin n → V) (r : ℕ) (hr : r ≤ n) (p : ZMod 2) :
    MvPolynomial (CFIVar G) (ZMod 2) :=
  ∑ b : (∀ i : Fin r, IncidentEdge G (vSeq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) → ZMod 2),
    if (∑ i : Fin r, satBit G u (vSeq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) (b i)) = p then
      ∏ i : Fin r, ∏ e : IncidentEdge G (vSeq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩),
        MvPolynomial.X (e.1, b i e)
    else 0

lemma prefixParitySumFin_succ
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    {n : ℕ} (vSeq : Fin n → V) (r : ℕ) (hr : r + 1 ≤ n) (p : ZMod 2) :
    prefixParitySumFin G u vSeq (r + 1) hr p =
      prefixParitySumFin G u vSeq r (Nat.le_of_succ_le hr) p *
        tBadPoly G u (vSeq ⟨r, hr⟩) (eF (vSeq ⟨r, hr⟩)) +
      prefixParitySumFin G u vSeq r (Nat.le_of_succ_le hr) (p + 1) *
        ttauPoly G u (vSeq ⟨r, hr⟩) (eF (vSeq ⟨r, hr⟩)) := by
  let P : Fin (r + 1) → Type _ :=
    fun i => IncidentEdge G (vSeq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) → ZMod 2
  let snocE : (P (Fin.last r) × (∀ i : Fin r, P i.castSucc)) ≃ (∀ i : Fin (r + 1), P i) :=
    Fin.snocEquiv P
  unfold prefixParitySumFin
  rw [← Equiv.sum_comp snocE, Fintype.sum_prod_type_right]
  rw [(local_poly_eq_sum_satBit G u (vSeq ⟨r, hr⟩) (eF (vSeq ⟨r, hr⟩))).1,
      (local_poly_eq_sum_satBit G u (vSeq ⟨r, hr⟩) (eF (vSeq ⟨r, hr⟩))).2]
  rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hsum : (∑ i : Fin (r + 1),
      satBit G u (vSeq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩) (snocE (α, b) i)) =
      (∑ i : Fin r,
        satBit G u (vSeq ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) (b i)) +
      satBit G u (vSeq ⟨r, hr⟩) α := by
    rw [Fin.sum_univ_castSucc]
    simp [snocE, P]
  have hprod : (∏ i : Fin (r + 1), ∏ e : IncidentEdge G (vSeq ⟨i.1, Nat.lt_of_lt_of_le i.2 hr⟩),
      MvPolynomial.X (e.1, snocE (α, b) i e) : MvPolynomial (CFIVar G) (ZMod 2)) =
      (∏ i : Fin r,
        ∏ e : IncidentEdge G (vSeq ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩),
          MvPolynomial.X (e.1, b i e)) *
      (∏ e : IncidentEdge G (vSeq ⟨r, hr⟩), MvPolynomial.X (e.1, α e)) := by
    rw [Fin.prod_univ_castSucc]
    simp [snocE, P]
  rw [hsum, hprod]
  generalize (∑ i : Fin r,
    satBit G u (vSeq ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_of_succ_le hr)⟩) (b i)) = sb
  generalize satBit G u (vSeq ⟨r, hr⟩) α = sa
  rcases zmod2_cases sb with rfl | rfl <;>
    rcases zmod2_cases sa with rfl | rfl <;>
    rcases zmod2_cases p with rfl | rfl <;>
    simp [(by decide : (1 : ZMod 2) + 1 = 0), (by decide : (1 : ZMod 2) ≠ 0),
      (by decide : (0 : ZMod 2) = 1 ↔ False)]

lemma muPairFin_eq_prefixParitySumFin
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    {n : ℕ} (vSeq : Fin n → V) (k : ℕ) (hk : k < n) :
    (muPairFin G u eF vSeq k hk).1 + 1 = prefixParitySumFin G u vSeq (k + 1) hk 0 ∧
    (muPairFin G u eF vSeq k hk).2 = prefixParitySumFin G u vSeq (k + 1) hk 1 := by
  induction k with
  | zero =>
    have h00 : ∀ h0, prefixParitySumFin G u vSeq 0 h0 0 = 1 := by
      intro h0
      unfold prefixParitySumFin
      simp
    have h01 : ∀ h0, prefixParitySumFin G u vSeq 0 h0 1 = 0 := by
      intro h0
      unfold prefixParitySumFin
      simp [(by decide : ¬ ((0 : ZMod 2) = 1))]
    rw [prefixParitySumFin_succ G u eF vSeq 0 hk 0,
        prefixParitySumFin_succ G u eF vSeq 0 hk 1]
    simp only [zero_add, (by decide : (1 : ZMod 2) + 1 = 0)]
    rw [h00, h01]
    simp only [muPairFin, tauPoly, one_mul, zero_mul, add_zero, zero_add]
    constructor
    · calc 1 + tBadPoly G u (vSeq ⟨0, hk⟩) (eF (vSeq ⟨0, hk⟩)) + 1
          = tBadPoly G u (vSeq ⟨0, hk⟩) (eF (vSeq ⟨0, hk⟩)) +
              ((1 : MvPolynomial (CFIVar G) (ZMod 2)) + 1) := by ring
        _ = tBadPoly G u (vSeq ⟨0, hk⟩) (eF (vSeq ⟨0, hk⟩)) := by rw [zmod2_add_self, add_zero]
    · trivial
  | succ k ih =>
    have hk' : k < n := Nat.lt_of_succ_lt hk
    rw [prefixParitySumFin_succ G u eF vSeq (k + 1) hk 0,
        prefixParitySumFin_succ G u eF vSeq (k + 1) hk 1]
    simp only [zero_add, (by decide : (1 : ZMod 2) + 1 = 0)]
    have hih1 : prefixParitySumFin G u vSeq (k + 1) (Nat.le_of_succ_le hk) 0 =
        (muPairFin G u eF vSeq k hk').1 + 1 := (ih hk').1.symm
    have hih2 : prefixParitySumFin G u vSeq (k + 1) (Nat.le_of_succ_le hk) 1 =
        (muPairFin G u eF vSeq k hk').2 := (ih hk').2.symm
    rw [hih1, hih2]
    simp only [muPairFin, tauPoly]
    generalize (muPairFin G u eF vSeq k hk').1 = μ
    generalize (muPairFin G u eF vSeq k hk').2 = tμ
    generalize tBadPoly G u (vSeq ⟨k + 1, hk⟩) (eF (vSeq ⟨k + 1, hk⟩)) = tb
    generalize ttauPoly G u (vSeq ⟨k + 1, hk⟩) (eF (vSeq ⟨k + 1, hk⟩)) = tta
    have h2 : (2 : MvPolynomial (CFIVar G) (ZMod 2)) = 0 := zmod2_two_eq_zero
    constructor
    · apply sub_eq_zero.mp
      calc (μ * tb + (1 + tb) + tμ * tta + 1) - ((μ + 1) * tb + tμ * tta)
          = (2 : MvPolynomial (CFIVar G) (ZMod 2)) * 1 := by ring
        _ = 0 := by rw [h2, zero_mul]
    · ring

/-! ## 3. Global half-edge involution cancelling `prefixParitySumFin n` -/

/-- Sum of the two half-edge bits assigned by `B` to edge `e ∈ E(G)`. -/
def edgeDiscrepancy
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) (e : G.edgeSet) : ZMod 2 :=
  ∑ v : {v : V // v ∈ (e : Sym2 V)}, B v.1 ⟨e, v.2⟩

lemma sum_edgeDiscrepancy_eq_sum_all
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) :
    (∑ e : G.edgeSet, edgeDiscrepancy G B e) =
      ∑ v : V, ∑ e : IncidentEdge G v, B v e := by
  let eqSigma : (Σ e : G.edgeSet, {v : V // v ∈ (e : Sym2 V)}) ≃ (Σ v : V, IncidentEdge G v) :=
    { toFun := fun ⟨e, ⟨v, hv⟩⟩ => ⟨v, ⟨e, hv⟩⟩
      invFun := fun ⟨v, ⟨e, hv⟩⟩ => ⟨e, ⟨v, hv⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  unfold edgeDiscrepancy
  rw [← (Fintype.sum_sigma (f := fun p : Σ e : G.edgeSet, {v : V // v ∈ (e : Sym2 V)} =>
          B p.2.1 ⟨p.1, p.2.2⟩)),
      ← (Fintype.sum_sigma (f := fun q : Σ v : V, IncidentEdge G v => B q.1 q.2))]
  exact Equiv.sum_comp eqSigma (fun p => B p.1 p.2)

lemma prod_halfEdge_eq_prod_edges
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) :
    (∏ v : V, ∏ e : IncidentEdge G v, MvPolynomial.X (e.1, B v e) :
      MvPolynomial (CFIVar G) (ZMod 2)) =
    ∏ e : G.edgeSet, ∏ v : {v : V // v ∈ (e : Sym2 V)},
      MvPolynomial.X (e, B v.1 ⟨e, v.2⟩) := by
  let eqSigma : (Σ v : V, IncidentEdge G v) ≃ (Σ e : G.edgeSet, {v : V // v ∈ (e : Sym2 V)}) :=
    { toFun := fun ⟨v, ⟨e, hv⟩⟩ => ⟨e, ⟨v, hv⟩⟩
      invFun := fun ⟨e, ⟨v, hv⟩⟩ => ⟨v, ⟨e, hv⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl
      right_inv := fun ⟨_, ⟨_, _⟩⟩ => rfl }
  rw [← (Fintype.prod_sigma (f := fun p : Σ v : V, IncidentEdge G v =>
          (MvPolynomial.X (p.2.1, B p.1 p.2) : MvPolynomial (CFIVar G) (ZMod 2)))),
      ← (Fintype.prod_sigma (f := fun q : Σ e : G.edgeSet, {v : V // v ∈ (e : Sym2 V)} =>
          (MvPolynomial.X (q.1, B q.2.1 ⟨q.1, q.2.2⟩) : MvPolynomial (CFIVar G) (ZMod 2))))]
  exact Equiv.prod_comp eqSigma
    (fun q => (MvPolynomial.X (q.1, B q.2.1 ⟨q.1, q.2.2⟩) : MvPolynomial (CFIVar G) (ZMod 2)))

lemma exists_conflicted_edge_of_even_sat
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (u : V)
    (B : ∀ v : V, IncidentEdge G v → ZMod 2)
    (heven : (∑ v : V, satBit G u v (B v)) = 0) :
    ∃ e : G.edgeSet, edgeDiscrepancy G B e ≠ 0 := by
  have hcardV : (Fintype.card V : ZMod 2) = 0 := by
    have h23 := two_mul_card_edges_eq_three_mul_card_verts G hreg
    have hcast : ((2 * Fintype.card G.edgeSet : ℕ) : ZMod 2) =
        ((3 * Fintype.card V : ℕ) : ZMod 2) := congrArg Nat.cast h23
    push_cast at hcast
    have h20 : (2 : ZMod 2) = 0 := by decide
    have h31 : (3 : ZMod 2) = 1 := by decide
    rw [h20, h31, zero_mul, one_mul] at hcast
    exact hcast.symm
  have ha : (∑ v : V, aTarget u v) = 1 := by
    unfold aTarget
    simp
  have hones : (∑ _v : V, (1 : ZMod 2)) = 0 := by
    simp [hcardV]
  have hsatExpand : (∑ v : V, satBit G u v (B v)) =
      (∑ v : V, ∑ e : IncidentEdge G v, B v e) + (∑ v : V, aTarget u v) +
      (∑ _v : V, (1 : ZMod 2)) := by
    unfold satBit
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hsatExpand, ha, hones, add_zero] at heven
  have htot : (∑ e : G.edgeSet, edgeDiscrepancy G B e) = 1 := by
    rw [sum_edgeDiscrepancy_eq_sum_all]
    rcases zmod2_cases (∑ v : V, ∑ e : IncidentEdge G v, B v e) with h0 | h1
    · rw [h0] at heven; exact absurd heven (by decide)
    · exact h1
  by_contra! hall
  have hzero : (∑ e : G.edgeSet, edgeDiscrepancy G B e) = 0 :=
    Finset.sum_eq_zero fun e _ => hall e
  rw [hzero] at htot
  exact absurd htot (by decide)

/-- Adding `1` to both half-edge bits of a single target edge `eStar`. -/
def flipSingleEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eStar : G.edgeSet)
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) :
    ∀ v : V, IncidentEdge G v → ZMod 2 :=
  fun v e => if e.1 = eStar then B v e + 1 else B v e

lemma flipSingleEdge_involutive
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eStar : G.edgeSet)
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) :
    flipSingleEdge G eStar (flipSingleEdge G eStar B) = B := by
  funext v e
  unfold flipSingleEdge
  by_cases h : e.1 = eStar
  · simp only [h, ite_true, add_assoc, (by decide : (1 : ZMod 2) + 1 = 0), add_zero]
  · simp [h]

lemma flipSingleEdge_ne_self
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eStar : G.edgeSet)
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) :
    flipSingleEdge G eStar B ≠ B := by
  have h2 := card_endpoints_eq_two G eStar
  have hpos : 0 < Fintype.card {v : V // v ∈ (eStar : Sym2 V)} := by omega
  obtain ⟨⟨v, hv⟩⟩ := Fintype.card_pos_iff.mp hpos
  intro heq
  have hvEq := congrFun (congrFun heq v) ⟨eStar, hv⟩
  simp only [flipSingleEdge, ite_true] at hvEq
  rcases zmod2_cases (B v ⟨eStar, hv⟩) with h0 | h1
  · rw [h0] at hvEq
    exact absurd hvEq (by decide)
  · rw [h1] at hvEq
    exact absurd hvEq (by decide)

lemma edgeDiscrepancy_flipSingleEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eStar : G.edgeSet)
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) (e : G.edgeSet) :
    edgeDiscrepancy G (flipSingleEdge G eStar B) e = edgeDiscrepancy G B e := by
  unfold edgeDiscrepancy flipSingleEdge
  by_cases h : e = eStar
  · subst h
    simp only [ite_true]
    rw [Finset.sum_add_distrib]
    have hcard : (∑ _v : {v : V // v ∈ (e : Sym2 V)}, (1 : ZMod 2)) = 0 := by
      rw [Finset.sum_const, Finset.card_univ, card_endpoints_eq_two G e]
      decide
    rw [hcard, add_zero]
  · refine Finset.sum_congr rfl fun v _ => ?_
    simp [h]

lemma sum_satBit_flipSingleEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u : V)
    (eStar : G.edgeSet)
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) :
    (∑ v : V, satBit G u v (flipSingleEdge G eStar B v)) =
      ∑ v : V, satBit G u v (B v) := by
  have expand : ∀ B' : (∀ v : V, IncidentEdge G v → ZMod 2),
      (∑ v : V, satBit G u v (B' v)) =
        (∑ e : G.edgeSet, edgeDiscrepancy G B' e) +
        (∑ v : V, aTarget u v) + (∑ _v : V, (1 : ZMod 2)) := by
    intro B'
    rw [sum_edgeDiscrepancy_eq_sum_all]
    unfold satBit
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [expand, expand]
  simp_rw [edgeDiscrepancy_flipSingleEdge]

lemma prod_halfEdge_flipSingleEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eStar : G.edgeSet)
    (B : ∀ v : V, IncidentEdge G v → ZMod 2)
    (hconf : edgeDiscrepancy G B eStar ≠ 0) :
    (∏ v : V, ∏ e : IncidentEdge G v, MvPolynomial.X (e.1, flipSingleEdge G eStar B v e) :
      MvPolynomial (CFIVar G) (ZMod 2)) =
    ∏ v : V, ∏ e : IncidentEdge G v, MvPolynomial.X (e.1, B v e) := by
  rw [prod_halfEdge_eq_prod_edges, prod_halfEdge_eq_prod_edges]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h : e = eStar
  · subst h
    let ev2 : Fin 2 ≃ {v : V // v ∈ (e : Sym2 V)} :=
      (Fintype.equivFinOfCardEq (card_endpoints_eq_two G e)).symm
    have hsum2 : B (ev2 0).1 ⟨e, (ev2 0).2⟩ + B (ev2 1).1 ⟨e, (ev2 1).2⟩ ≠ 0 := by
      unfold edgeDiscrepancy at hconf
      rw [← Equiv.sum_comp ev2, Fin.sum_univ_two] at hconf
      exact hconf
    rw [← Equiv.prod_comp ev2, ← Equiv.prod_comp ev2, Fin.prod_univ_two, Fin.prod_univ_two]
    simp only [flipSingleEdge, ite_true]
    generalize B (ev2 0).1 ⟨e, (ev2 0).2⟩ = b0 at hsum2 ⊢
    generalize B (ev2 1).1 ⟨e, (ev2 1).2⟩ = b1 at hsum2 ⊢
    rcases zmod2_cases b0 with rfl | rfl <;> rcases zmod2_cases b1 with rfl | rfl
    · exact absurd rfl hsum2
    · simp only [(by decide : (0 : ZMod 2) + 1 = 1), (by decide : (1 : ZMod 2) + 1 = 0)]
      exact mul_comm _ _
    · simp only [(by decide : (0 : ZMod 2) + 1 = 1), (by decide : (1 : ZMod 2) + 1 = 0)]
      exact mul_comm _ _
    · exact absurd (by decide : (1 : ZMod 2) + 1 = 0) hsum2
  · refine Finset.prod_congr rfl fun v _ => ?_
    simp [flipSingleEdge, h]

private lemma min'_congr {α : Type*} [LinearOrder α] {s t : Finset α}
    (h : s = t) (hs : s.Nonempty) (ht : t.Nonempty) :
    s.min' hs = t.min' ht := by
  subst h
  rfl

private noncomputable def confFinset
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eE : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) :
    Finset (Fin (Fintype.card G.edgeSet)) :=
  (Finset.univ.filter fun e : G.edgeSet => edgeDiscrepancy G B e ≠ 0).map eE.toEmbedding

private lemma confFinset_nonempty
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (u : V)
    (eE : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (B : ∀ v : V, IncidentEdge G v → ZMod 2)
    (heven : (∑ v : V, satBit G u v (B v)) = 0) :
    (confFinset G eE B).Nonempty := by
  obtain ⟨e, he⟩ := exists_conflicted_edge_of_even_sat G hreg u B heven
  exact ⟨eE e, Finset.mem_map.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩, rfl⟩⟩

private lemma confFinset_flipSingleEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eE : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (eStar : G.edgeSet) (B : ∀ v : V, IncidentEdge G v → ZMod 2) :
    confFinset G eE (flipSingleEdge G eStar B) = confFinset G eE B := by
  unfold confFinset
  congr 1
  ext e
  simp [edgeDiscrepancy_flipSingleEdge]

private noncomputable def firstConfEdge
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eE : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (B : ∀ v : V, IncidentEdge G v → ZMod 2)
    (hne : (confFinset G eE B).Nonempty) : G.edgeSet :=
  eE.symm ((confFinset G eE B).min' hne)

private lemma firstConfEdge_discrepancy
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (eE : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (B : ∀ v : V, IncidentEdge G v → ZMod 2)
    (hne : (confFinset G eE B).Nonempty) :
    edgeDiscrepancy G B (firstConfEdge G eE B hne) ≠ 0 := by
  have hmem := (confFinset G eE B).min'_mem hne
  rcases Finset.mem_map.mp hmem with ⟨e, heF, heEq⟩
  have hsymm : firstConfEdge G eE B hne = e := by
    unfold firstConfEdge
    rw [← heEq]
    simp only [Equiv.coe_toEmbedding, Equiv.symm_apply_apply]
  rw [hsymm]
  exact (Finset.mem_filter.mp heF).2

private noncomputable def evenParityInvolution
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (u : V)
    (eE : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (B : ∀ v : V, IncidentEdge G v → ZMod 2) :
    ∀ v : V, IncidentEdge G v → ZMod 2 :=
  if h : (∑ v : V, satBit G u v (B v)) = 0 then
    flipSingleEdge G (firstConfEdge G eE B (confFinset_nonempty G hreg u eE B h)) B
  else B

private lemma evenParityInvolution_pos
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (u : V)
    (eE : G.edgeSet ≃ Fin (Fintype.card G.edgeSet))
    (B : ∀ v : V, IncidentEdge G v → ZMod 2)
    (h : (∑ v : V, satBit G u v (B v)) = 0) :
    evenParityInvolution G hreg u eE B =
      flipSingleEdge G (firstConfEdge G eE B (confFinset_nonempty G hreg u eE B h)) B := by
  unfold evenParityInvolution
  simp only [h, ↓reduceDIte]

/-- Fixed-point-free involution cancelling the global even-parity half-edge sum. -/
theorem globalEvenHalfEdgeSum_eq_zero
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (u : V) :
    (∑ B : (∀ v : V, IncidentEdge G v → ZMod 2),
      if (∑ v : V, satBit G u v (B v)) = 0 then
        (∏ v : V, ∏ e : IncidentEdge G v, MvPolynomial.X (e.1, B v e) :
          MvPolynomial (CFIVar G) (ZMod 2))
      else 0) = 0 := by
  classical
  let eE : G.edgeSet ≃ Fin (Fintype.card G.edgeSet) := Fintype.equivFin G.edgeSet
  rw [← Finset.sum_filter]
  refine Finset.sum_involution (fun B _ => evenParityInvolution G hreg u eE B) ?_ ?_ ?_ ?_
  · intro B hB
    have heven : (∑ v : V, satBit G u v (B v)) = 0 := (Finset.mem_filter.mp hB).2
    rw [evenParityInvolution_pos G hreg u eE B heven,
        prod_halfEdge_flipSingleEdge G _ B
          (firstConfEdge_discrepancy G eE B (confFinset_nonempty G hreg u eE B heven))]
    exact zmod2_add_self _
  · intro B hB _
    have heven : (∑ v : V, satBit G u v (B v)) = 0 := (Finset.mem_filter.mp hB).2
    rw [evenParityInvolution_pos G hreg u eE B heven]
    exact flipSingleEdge_ne_self G _ B
  · intro B hB
    have heven : (∑ v : V, satBit G u v (B v)) = 0 := (Finset.mem_filter.mp hB).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [evenParityInvolution_pos G hreg u eE B heven, sum_satBit_flipSingleEdge]
    exact heven
  · intro B hB
    have heven : (∑ v : V, satBit G u v (B v)) = 0 := (Finset.mem_filter.mp hB).2
    set eStar := firstConfEdge G eE B (confFinset_nonempty G hreg u eE B heven)
    have hPhi1 : evenParityInvolution G hreg u eE B = flipSingleEdge G eStar B :=
      evenParityInvolution_pos G hreg u eE B heven
    have heven2 : (∑ v : V, satBit G u v (evenParityInvolution G hreg u eE B v)) = 0 := by
      rw [hPhi1, sum_satBit_flipSingleEdge]; exact heven
    have hfe2 : firstConfEdge G eE (evenParityInvolution G hreg u eE B)
        (confFinset_nonempty G hreg u eE _ heven2) = eStar := by
      unfold firstConfEdge
      congr 1
      apply min'_congr
      rw [hPhi1, confFinset_flipSingleEdge]
    rw [evenParityInvolution_pos G hreg u eE _ heven2, hfe2, hPhi1, flipSingleEdge_involutive]

/-- **Main Algebraic Parity Theorem:** at the final vertex `m` of an enumeration
`eV : Fin (m + 1) ≃ V` of a finite `3`-regular simple graph `G`, `μ_m(x) = 1` in `𝔽₂[X]`. -/
theorem muPairFin_last_eq_one
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hreg : ∀ v : V, G.degree v = 3) (u : V)
    (eF : ∀ v : V, Fin 3 ≃ IncidentEdge G v)
    {m : ℕ} (eV : Fin (m + 1) ≃ V) :
    (muPairFin G u eF eV m (Nat.lt_succ_self m)).1 = 1 := by
  have hpref := (muPairFin_eq_prefixParitySumFin G u eF eV m (Nat.lt_succ_self m)).1
  have hglob : prefixParitySumFin G u eV (m + 1) (le_refl (m + 1)) 0 = 0 := by
    unfold prefixParitySumFin
    let eqB : (∀ v : V, IncidentEdge G v → ZMod 2) ≃
        (∀ i : Fin (m + 1),
          IncidentEdge G (eV ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_refl (m + 1))⟩) → ZMod 2) :=
      Equiv.piCongrLeft' (fun v => IncidentEdge G v → ZMod 2) eV.symm
    rw [← Equiv.sum_comp eqB]
    refine (Finset.sum_congr rfl fun B _ => ?_).trans (globalEvenHalfEdgeSum_eq_zero G hreg u)
    have hsat : (∑ i : Fin (m + 1),
        satBit G u (eV ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_refl (m + 1))⟩) (eqB B i)) =
        ∑ v : V, satBit G u v (B v) := by
      simpa [eqB] using Equiv.sum_comp eV (fun v => satBit G u v (B v))
    have hprod : (∏ i : Fin (m + 1),
        ∏ e : IncidentEdge G (eV ⟨i.1, Nat.lt_of_lt_of_le i.2 (le_refl (m + 1))⟩),
          MvPolynomial.X (e.1, eqB B i e) : MvPolynomial (CFIVar G) (ZMod 2)) =
        ∏ v : V, ∏ e : IncidentEdge G v, MvPolynomial.X (e.1, B v e) := by
      simpa [eqB] using
        Equiv.prod_comp eV
          (fun v : V => (∏ e : IncidentEdge G v, MvPolynomial.X (e.1, B v e) :
            MvPolynomial (CFIVar G) (ZMod 2)))
    rw [hsat, hprod]
  rw [hglob] at hpref
  calc (muPairFin G u eF eV m (Nat.lt_succ_self m)).1
      = ((muPairFin G u eF eV m (Nat.lt_succ_self m)).1 + 1) + 1 := by
          rw [add_assoc, zmod2_add_self, add_zero]
    _ = 0 + 1 := by rw [hpref]
    _ = 1 := zero_add 1

end TruthMines.Results.CFILinearSymmetricIPS
