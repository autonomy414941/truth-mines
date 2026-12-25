module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.SuccPred
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

/-!
# Statements for Single-Chain Newton Polytopes of Postnikov–Stanley Polynomials

Declares strong Bruhat order (`BruhatCoverStep`, `SaturatedChain`, `BruhatLe`), the
Postnikov–Stanley polynomial (`postnikovStanleyPoly`), real Newton polytope (`newtonPolytope`),
`HasSCNP`, `HasSupportSCNP`, pattern containment (`ContainsPattern`, `pattern4231`, `pattern1324`),
`leftGreaterCount`, `insertPerm`, and the three settled headline claims.
-/

set_option autoImplicit false

@[expose] public section

namespace TruthMines.Results.PostnikovStanley

open scoped BigOperators

/-- Number of inversions of `w : Equiv.Perm (Fin n)`: pairs `(i, j)` with `i < j` and `w j < w i`. -/
def invCount {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

/-- `BruhatCoverStep u v a b` means `v = u * swap a b` is a Bruhat cover of `u` swapping positions
`a < b` with `u a < u b` and no intermediate position `c ∈ (a, b)` having `u a < u c < u b`. -/
def BruhatCoverStep {n : ℕ} (u v : Equiv.Perm (Fin n)) (a b : Fin n) : Prop :=
  a < b ∧ u a < u b ∧
    (∀ c : Fin n, a < c → c < b → ¬ (u a < u c ∧ u c < u b)) ∧
    v = u * Equiv.swap a b

/-- A saturated chain `u = u₀ ⋖ u₁ ⋖ ⋯ ⋖ u_k = w` in strong Bruhat order on `Equiv.Perm (Fin n)`. -/
inductive SaturatedChain {n : ℕ} : Equiv.Perm (Fin n) → Equiv.Perm (Fin n) → Type where
  | nil (w : Equiv.Perm (Fin n)) : SaturatedChain w w
  | cons {u v w : Equiv.Perm (Fin n)} (a b : Fin n)
      (h : BruhatCoverStep u v a b) (rest : SaturatedChain v w) : SaturatedChain u w

/-- Cover-generated strong Bruhat order: `u ≤ w` iff there is a saturated chain from `u` to `w`. -/
def BruhatLe {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  Nonempty (SaturatedChain u w)

/-- Linear root label `α_{a,b} = ∑_{a ≤ c < b} x_c` in `ℚ[x₁, ..., x_{n-1}]`. -/
noncomputable def stepLabel {n : ℕ} (a b : Fin n) : MvPolynomial (Fin (n - 1)) ℚ :=
  ∑ c ∈ Finset.univ.filter (fun c : Fin (n - 1) => a.1 ≤ c.1 ∧ c.1 < b.1), MvPolynomial.X c

/-- Weight polynomial `w(C) = ∏_{e ∈ C} α_e` of a saturated Bruhat chain `C`. -/
noncomputable def chainWeight {n : ℕ} : ∀ {u w : Equiv.Perm (Fin n)},
    SaturatedChain u w → MvPolynomial (Fin (n - 1)) ℚ
  | _, _, .nil _ => 1
  | _, _, .cons a b _ rest => stepLabel a b * chainWeight rest

/-- Postnikov–Stanley polynomial `D_u^w = (1 / k!) ∑_{C ∈ C(u, w)} w(C)` where `k = ℓ(w) - ℓ(u)`. -/
noncomputable def postnikovStanleyPoly {n : ℕ} (u w : Equiv.Perm (Fin n)) :
    MvPolynomial (Fin (n - 1)) ℚ :=
  (((invCount w - invCount u).factorial : ℚ)⁻¹) •
    ∑ᶠ C : SaturatedChain u w, chainWeight C

/-- Embed a monomial exponent vector `d : Fin m →₀ ℕ` as a lattice point in `ℝ^m`. -/
def exponentToReal {m : ℕ} (d : Fin m →₀ ℕ) : Fin m → ℝ :=
  fun i => (d i : ℝ)

/-- The Newton polytope of `f ∈ ℚ[x₁, ..., x_m]`, defined as the convex hull in `ℝ^m` of its
monomial support. -/
def newtonPolytope {m : ℕ} (f : MvPolynomial (Fin m) ℚ) : Set (Fin m → ℝ) :=
  convexHull ℝ (exponentToReal '' (f.support : Set (Fin m →₀ ℕ)))

/-- A Bruhat interval `[u, w]` has a **Single-Chain Newton Polytope (SCNP)** in the real convex-hull
formulation if some saturated chain `C : SaturatedChain u w` achieves
`newtonPolytope (chainWeight C) = newtonPolytope D_u^w`. -/
def HasSCNP {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  ∃ C : SaturatedChain u w,
    newtonPolytope (chainWeight C) = newtonPolytope (postnikovStanleyPoly u w)

/-- Support-equality formulation of **SCNP** (An–Tung–Zhang, Def. 3.1; Shah, Def. 1.3):
some saturated chain `C : SaturatedChain u w` realizes the full monomial support
`(chainWeight C).support = (postnikovStanleyPoly u w).support`. -/
def HasSupportSCNP {n : ℕ} (u w : Equiv.Perm (Fin n)) : Prop :=
  ∃ C : SaturatedChain u w,
    (chainWeight C).support = (postnikovStanleyPoly u w).support

/-- Permutation `w ∈ S_n` contains pattern `π ∈ S_k` if there is a strictly increasing sequence
of positions `e : Fin k ↪o Fin n` on which `w ∘ e` has the same relative order as `π`. -/
def ContainsPattern {n k : ℕ} (w : Equiv.Perm (Fin n)) (π : Equiv.Perm (Fin k)) : Prop :=
  ∃ e : Fin k ↪o Fin n, ∀ i j : Fin k, w (e i) < w (e j) ↔ π i < π j

/-- The permutation `4231` in `S_4` (0-indexed: `0 ↦ 3, 1 ↦ 1, 2 ↦ 2, 3 ↦ 0`). -/
def pattern4231 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) (3 : Fin 4)

/-- The permutation `1324` in `S_4` (0-indexed: `0 ↦ 0, 1 ↦ 2, 2 ↦ 1, 3 ↦ 3`). -/
def pattern1324 : Equiv.Perm (Fin 4) :=
  Equiv.swap (1 : Fin 4) (2 : Fin 4)

/-- Number of entries strictly left of position `q` whose value is strictly greater than `u q`. -/
def leftGreaterCount {n : ℕ} (u : Equiv.Perm (Fin n)) (q : Fin n) : ℕ :=
  (Finset.univ.filter fun i : Fin n => i < q ∧ u q < u i).card

/-- Predecessor map inverse to `Fin.succAbove q` on `x ≠ q`. -/
def predOfNe {k : ℕ} (q x : Fin (k + 1)) (h : x ≠ q) : Fin k :=
  if hlt : x.1 < q.1 then ⟨x.1, by have := q.2; omega⟩
  else ⟨x.1 - 1, by
    have hx : x.1 ≠ q.1 := fun heq => h (Fin.ext heq)
    have := x.2
    omega⟩

/-- Insert value `v` at position `q` into a permutation `σ ∈ S_k`, producing a permutation in
`S_{k+1}` sending `q ↦ v` and `q.succAbove i ↦ v.succAbove (σ i)`. -/
def insertPerm {k : ℕ} (q v : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) : Equiv.Perm (Fin (k + 1)) where
  toFun x := if h : x = q then v else v.succAbove (σ (predOfNe q x h))
  invFun y := if h : y = v then q else q.succAbove (σ.symm (predOfNe v y h))
  left_inv x := by
    have hsp : ∀ (r z : Fin (k + 1)) (hz : z ≠ r), r.succAbove (predOfNe r z hz) = z := by
      intro r z hz
      apply Fin.ext
      unfold predOfNe
      by_cases hlt : z.1 < r.1
      · rw [dite_eq_left hlt]
        have hlt' : (⟨z.1, by have := r.2; omega⟩ : Fin k).castSucc < r := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; rfl
      · rw [dite_eq_right hlt]
        have hz' : z.1 ≠ r.1 := fun heq => hz (Fin.ext heq)
        have hge : r ≤ (⟨z.1 - 1, by have := z.2; omega⟩ : Fin k).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        simp only [Fin.val_succ]; omega
    have hps : ∀ (r : Fin (k + 1)) (i : Fin k), predOfNe r (r.succAbove i) (r.succAbove_ne i) = i :=
      fun r i => Fin.succAbove_right_injective (hsp r (r.succAbove i) (r.succAbove_ne i))
    dsimp only
    by_cases h : x = q
    · subst h; simp
    · rw [dite_eq_right h, dite_eq_right (v.succAbove_ne _), hps, Equiv.symm_apply_apply, hsp]
  right_inv y := by
    have hsp : ∀ (r z : Fin (k + 1)) (hz : z ≠ r), r.succAbove (predOfNe r z hz) = z := by
      intro r z hz
      apply Fin.ext
      unfold predOfNe
      by_cases hlt : z.1 < r.1
      · rw [dite_eq_left hlt]
        have hlt' : (⟨z.1, by have := r.2; omega⟩ : Fin k).castSucc < r := hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ hlt']; rfl
      · rw [dite_eq_right hlt]
        have hz' : z.1 ≠ r.1 := fun heq => hz (Fin.ext heq)
        have hge : r ≤ (⟨z.1 - 1, by have := z.2; omega⟩ : Fin k).castSucc := by
          simp only [Fin.le_def, Fin.val_castSucc]; omega
        rw [Fin.succAbove_of_le_castSucc _ _ hge]
        simp only [Fin.val_succ]; omega
    have hps : ∀ (r : Fin (k + 1)) (i : Fin k), predOfNe r (r.succAbove i) (r.succAbove_ne i) = i :=
      fun r i => Fin.succAbove_right_injective (hsp r (r.succAbove i) (r.succAbove_ne i))
    dsimp only
    by_cases h : y = v
    · subst h; simp
    · rw [dite_eq_right h, dite_eq_right (q.succAbove_ne _), hps, Equiv.apply_symm_apply, hsp]

/-! ## Claims -/

/-- 4231 half of An–Tung–Zhang Conjecture 6.2, "if" direction. -/
def Claim.postnikovStanley4231NonSCNP : Prop :=
  ∀ (n : ℕ) (w : Equiv.Perm (Fin n)),
    ContainsPattern w pattern4231 →
    ∃ u : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSCNP u w

/-- 1324 half of An–Tung–Zhang Conjecture 6.2, "if" direction. -/
def Claim.postnikovStanley1324NonSCNP : Prop :=
  ∀ (n : ℕ) (u : Equiv.Perm (Fin n)),
    ContainsPattern u pattern1324 →
    ∃ w : Equiv.Perm (Fin n), BruhatLe u w ∧ ¬ HasSCNP u w

/-- Frozen-entry SCNP inheritance theorem (partial result toward Shah Open Problem 1). -/
def Claim.frozenEntrySCNPInheritance : Prop :=
  ∀ (k : ℕ) (q v : Fin (k + 1)) (σ π : Equiv.Perm (Fin k)),
    BruhatLe σ π →
    leftGreaterCount (insertPerm q v σ) q = leftGreaterCount (insertPerm q v π) q →
    BruhatLe (insertPerm q v σ) (insertPerm q v π) ∧
      (¬ HasSCNP σ π → ¬ HasSCNP (insertPerm q v σ) (insertPerm q v π)) ∧
      (¬ HasSupportSCNP σ π → ¬ HasSupportSCNP (insertPerm q v σ) (insertPerm q v π))

end TruthMines.Results.PostnikovStanley
