module

public import TruthMines.Results.EFunctions.Compatibility
import TruthMines.Core.NumberTheory.Transcendence.Hermite

/-! # Degree and multiplicity bounds for consecutive derivatives -/

@[expose] public section
noncomputable section

namespace TruthMines.EFunctions

open Polynomial Finset Matrix

variable {I : Type} [Fintype I] {g : Poly} {A : Matrix I I Poly}

def DegreeBound (p : I → Poly) (N : ℕ) : Prop := ∀ i, (p i).natDegree ≤ N

def StepDegree (g : Poly) (A : Matrix I I Poly) (M : ℕ) : Prop :=
  g.natDegree ≤ M ∧ ∀ i j, (A i j).natDegree ≤ M

lemma stepDegree_exists (g : Poly) (A : Matrix I I Poly) : ∃ M, StepDegree g A M := by
  obtain ⟨M,hM⟩ := Finite.exists_le fun ij : I × I => (A ij.1 ij.2).natDegree
  exact ⟨max g.natDegree M, le_max_left _ _, fun i j => (hM (i,j)).trans (le_max_right _ _)⟩

lemma StepDegree.step {M N : ℕ} (h : StepDegree g A M) {p : I → Poly} (hp : DegreeBound p N) :
    DegreeBound ((Connection.coordinates g A).op p) (N+M) := by
  intro i
  rw [coordinates_op, add_comm N]
  refine natDegree_add_le _ _ |>.trans (max_le
    (natDegree_mul_le.trans (Nat.add_le_add h.1 ((natDegree_derivative_le _).trans
      ((Nat.sub_le _ _).trans (hp i))))) ?_)
  exact natDegree_sum_le_of_forall_le _ _ fun k _ =>
    natDegree_mul_le.trans (Nat.add_le_add (h.2 i k) (hp k))

lemma StepDegree.iterate {M N : ℕ} (h : StepDegree g A M) {p : I → Poly} (hp : DegreeBound p N)
    (k : ℕ) : DegreeBound ((Connection.coordinates g A).op^[k] p) (N+k*M) := by
  induction k with
  | zero => simpa
  | succ k ih => rw [Function.iterate_succ_apply', Nat.succ_mul, ← add_assoc]; exact h.step ih

lemma StepDegree.minor {M N : ℕ} (h : StepDegree g A M) {p : I → Poly} (hp : DegreeBound p N)
    {r : ℕ} (t : Fin r → I) :
    (minors ((Connection.coordinates g A).consecutive p r) t).natDegree ≤ r*(N+r*M) := by
  rw [minors, det_apply']
  apply natDegree_sum_le_of_forall_le
  intro σ _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_intCast, zero_add]
  refine (natDegree_prod_le univ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin r, (N+r*M) := by
      exact sum_le_sum fun i _ => (h.iterate hp (σ i).val (t i)).trans
        (Nat.add_le_add_left (Nat.mul_le_mul_right M (σ i).isLt.le) _)
    _ = _ := by simp

lemma two_orders (p : Poly) : p.rootMultiplicity 0 + p.rootMultiplicity 1 ≤ p.natDegree := by
  let x (b : Bool) : ℚ := if b then 0 else 1
  have hx : Function.Injective x := by decide
  simpa [Fintype.sum_bool, x] using
    Core.NumberTheory.Transcendence.Hermite.sum_multiplicity_le p hx

variable {L : Type} [Fintype L] {f : L → Test I} {w : L → ℕ}

/-- The error is independent of the polynomial, its degree, the orders
imposed at zero, and the cyclic module. -/
theorem Compatible.two_point (hg : g ≠ 0) (h : Compatible (Connection.coordinates g A) f w)
    (H : ℕ) :
    ∃ Z : ℕ, ∀ {N s : ℕ} {p : I → Poly}, DegreeBound p N → Vanishes f w s H p →
      ∀ {r : ℕ} (b : Fin r → I → Poly) (C E : Matrix (Fin r) (Fin r) Poly),
        r ≤ Fintype.card I → Stable (Connection.coordinates g A) b C →
        (Connection.coordinates g A).consecutive p r = mix E b →
        ∀ (u : Fin r → L) (t : Fin r → I),
          testDet f (mix E b) u ≠ 0 → minors (mix E b) t ≠ 0 →
          s * (∑ j, w (u j)) + (minors (mix E b) t).rootMultiplicity 1 ≤ r*N + Z := by
  classical
  obtain ⟨M,hM⟩ := stepDegree_exists g A
  let d := Fintype.card I
  choose B hB using fun (r : ℕ) (u : Fin r → L) => testDet_bound hg A f u
  obtain ⟨T,hT⟩ := Finite.exists_le fun a : (r : Fin (d+1)) × (Fin r.val → L) => B a.1.val a.2
  refine ⟨T + d*(H+d) + d*(d*M), fun {N s p} hp hz {r} b C E hr hC he u t hu ht => ?_⟩
  have h₁ := hB r u b C hC E hu t ht
  have h₂ : B r u ≤ T := hT ⟨⟨r,Nat.lt_succ_of_le hr⟩,u⟩
  have h₃ := h.det_order hz (u := u) (by rwa [he])
  rw [he] at h₃
  have h₄ := hM.minor hp t
  rw [he, mul_add] at h₄
  have h₅ := two_orders (minors (mix E b) t)
  have h₆ : r*(H+r) ≤ d*(H+d) := Nat.mul_le_mul hr (Nat.add_le_add_left hr H)
  have h₇ : r*(r*M) ≤ d*(d*M) := Nat.mul_le_mul hr (Nat.mul_le_mul_right _ hr)
  omega

end TruthMines.EFunctions
