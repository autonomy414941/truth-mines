module
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Pi
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The paired-index calculation for Hard Lefschetz

A basis subset has a degree given by its cardinality. Raising adds an entire pair, and lowering
removes one. The two operations commute on distinct pairs. In equal pairs the commutator counts
empty pairs minus full pairs, which is the dimension of the complex frame minus the degree.

The resulting raising power is injective by induction on degree and exponent. Its source and
target have the same dimension by taking complements of index subsets. The module is used via
the native Mathlib exterior-power basis in Lefschetz.lean.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge

namespace TorusLefschetzRaising

noncomputable section

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
variable (U D : Module.End ℂ V) (G : ℕ → Submodule ℂ V) (n : ℕ)
variable (hU : ∀ k v, v ∈ G k → U v ∈ G (k+2))
variable (hD : ∀ k v, v ∈ G (k+2) → D v ∈ G k)
variable (hb : ∀ k v, k < 2 → v ∈ G k → D v = 0)
variable (hC : ∀ k v, v ∈ G k →
  D (U v) = U (D v) + ((n : ℂ)-(k : ℂ)) • v)

include hU in
theorem upPow_mem (k r : ℕ) (v : V) (hv : v ∈ G k) :
    (U^r) v ∈ G (k+2*r) := by
  induction r with
  | zero => simpa only [pow_zero, Module.End.one_apply, mul_zero, add_zero]
  | succ r h =>
    simpa only [pow_succ', Module.End.mul_apply, Nat.mul_succ, Nat.add_assoc]
      using hU (k+2*r) ((U^r) v) h

include hU hC in
/-- Commuting the down operator past a power of the up operator. -/
theorem down_upPow (k r : ℕ) (v : V) (hv : v ∈ G k) :
    D ((U^(r+1)) v) =
      (U^(r+1)) (D v) + (((r+1 : ℕ) : ℂ) * ((n : ℂ)-(k : ℂ)-(r : ℂ))) • ((U^r) v) := by
  induction r with
  | zero =>
    simpa only [Nat.zero_add, pow_one, Nat.cast_one, Nat.cast_zero, sub_zero, one_mul,
      pow_zero, Module.End.one_apply] using hC k v hv
  | succ r ih =>
    have hw : U ((U^r) v) = (U^(r+1)) v := by
      rw [pow_succ', Module.End.mul_apply]
    have hwG := upPow_mem U G hU k (r+1) v hv
    change D ((U^(r+1+1)) v) =
      (U^(r+1+1)) (D v) + (((r+1+1 : ℕ) : ℂ) * ((n : ℂ)-(k : ℂ)-((r+1 : ℕ) : ℂ))) • ((U^(r+1)) v)
    rw [pow_succ' U (r+1), Module.End.mul_apply, Module.End.mul_apply,
      hC (k+2*(r+1)) ((U^(r+1)) v) hwG, ih, map_add, map_smul, hw,
      add_assoc, ← add_smul]
    congr 1
    push_cast
    ring

theorem raisingScalar_ne_zero (k r : ℕ) (h : k+r+1 ≤ n) :
    (((r+1 : ℕ) : ℂ) * ((n : ℂ)-(k : ℂ)-(r : ℂ))) ≠ 0 := by
  apply mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r))
  intro hh
  have hreal := congrArg Complex.re hh
  simp only [Complex.sub_re, Complex.natCast_re, Complex.zero_re] at hreal
  have hle : ((k : ℝ)+(r : ℝ)+1) ≤ n := by exact_mod_cast h
  linarith

include hU hC in
theorem upPow_primitive_injective (k r : ℕ) (v : V) (hv : v ∈ G k)
    (hprev : D v = 0) (hkr : k+r ≤ n) (hh : (U^r) v = 0) : v = 0 := by
  induction r with
  | zero => simpa only [pow_zero, Module.End.one_apply] using hh
  | succ r ih =>
    apply ih (by omega)
    have h := down_upPow U D G n hU hC k r v hv
    rw [hh, map_zero, hprev, map_zero, zero_add] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (raisingScalar_ne_zero n k r hkr)

include hU hD hb hC in
/-- The raising power is injective through the middle of the grading. -/
theorem upPow_injective_on_grade (k : ℕ) :
    ∀ r (v : V), v ∈ G k → k+r ≤ n → (U^r) v = 0 → v = 0 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro r v hv hkr hh
    cases r with
    | zero => simpa only [pow_zero, Module.End.one_apply] using hh
    | succ r =>
      have hprev : D v = 0 := by
        by_cases hk : k < 2
        · exact hb k v hk hv
        · have hvG : v ∈ G ((k-2)+2) := by
            rw [show k-2+2 = k by omega]
            exact hv
          apply ih (k-2) (by omega) (r+1+1) (D v) (hD (k-2) v hvG) (by omega)
          have h := down_upPow U D G n hU hC k r v hv
          rw [hh, map_zero] at h
          have h' := congrArg U h
          rw [map_zero, map_add, map_smul, ← Module.End.mul_apply, ← pow_succ',
            show U ((U^r) v) = (U^(r+1)) v by rw [pow_succ', Module.End.mul_apply], hh,
            smul_zero, add_zero] at h'
          exact h'.symm
      exact upPow_primitive_injective U D G n hU hC k (r+1) v hv hprev hkr hh

end
end TorusLefschetzRaising

namespace TorusLefschetzPairs

open scoped BigOperators

noncomputable section

variable {P : Type*} [DecidableEq P] [Fintype P]

abbrev Index (P : Type*) := P × Bool
abbrev Coeff (P : Type*) := Finset (Index P) → ℂ

def full (i : P) (s : Finset (Index P)) : Prop := (i,false) ∈ s ∧ (i,true) ∈ s

def empty (i : P) (s : Finset (Index P)) : Prop := (i,false) ∉ s ∧ (i,true) ∉ s

instance (i : P) (s : Finset (Index P)) : Decidable (full i s) :=
  inferInstanceAs (Decidable ((i,false) ∈ s ∧ (i,true) ∈ s))

instance (i : P) (s : Finset (Index P)) : Decidable (empty i s) :=
  inferInstanceAs (Decidable ((i,false) ∉ s ∧ (i,true) ∉ s))

def insertPair (i : P) (s : Finset (Index P)) : Finset (Index P) :=
  insert (i,false) (insert (i,true) s)

def erasePair (i : P) (s : Finset (Index P)) : Finset (Index P) :=
  (s.erase (i,false)).erase (i,true)

def upOne (i : P) : Module.End ℂ (Coeff P) where
  toFun f s := if full i s then f (erasePair i s) else 0
  map_add' f g := by
    funext s
    by_cases h : full i s <;> simp [h]
  map_smul' z f := by
    funext s
    by_cases h : full i s <;> simp [h]

def downOne (i : P) : Module.End ℂ (Coeff P) where
  toFun f s := if empty i s then f (insertPair i s) else 0
  map_add' f g := by
    funext s
    by_cases h : empty i s <;> simp [h]
  map_smul' z f := by
    funext s
    by_cases h : empty i s <;> simp [h]

def up : Module.End ℂ (Coeff P) := ∑ i, upOne i

def down : Module.End ℂ (Coeff P) := ∑ i, downOne i

theorem upOne_apply (i : P) (f : Coeff P) (s) :
    upOne i f s = if full i s then f (erasePair i s) else 0 := rfl

theorem downOne_apply (i : P) (f : Coeff P) (s) :
    downOne i f s = if empty i s then f (insertPair i s) else 0 := rfl

theorem full_insertPair (i : P) (s : Finset (Index P)) : full i (insertPair i s) := by
  simp [full, insertPair]

theorem empty_erasePair (i : P) (s : Finset (Index P)) : empty i (erasePair i s) := by
  simp [empty, erasePair]

theorem erase_insert_of_empty (i : P) (s : Finset (Index P)) (h : empty i s) :
    erasePair i (insertPair i s) = s := by
  ext x
  simp only [erasePair, insertPair, Finset.mem_erase, Finset.mem_insert]
  by_cases h₀ : x = (i,false)
  · subst x
    simp [h.1]
  · by_cases h₁ : x = (i,true)
    · subst x
      simp [h.2]
    · simp [h₀, h₁]

theorem insert_erase_of_full (i : P) (s : Finset (Index P)) (h : full i s) :
    insertPair i (erasePair i s) = s := by
  ext x
  simp only [erasePair, insertPair, Finset.mem_erase, Finset.mem_insert]
  by_cases h₀ : x = (i,false)
  · subst x
    simp [h.1]
  · by_cases h₁ : x = (i,true)
    · subst x
      simp [h.2]
    · simp [h₀, h₁]

theorem full_insertPair_other {i j : P} (h : i ≠ j) (s : Finset (Index P)) :
    full j (insertPair i s) ↔ full j s := by
  simp [full, insertPair, Ne.symm h]

theorem empty_erasePair_other {i j : P} (h : i ≠ j) (s : Finset (Index P)) :
    empty i (erasePair j s) ↔ empty i s := by
  simp [empty, erasePair,h]

theorem erase_insert_pair_comm {i j : P} (h : i ≠ j) (s : Finset (Index P)) :
    erasePair j (insertPair i s) = insertPair i (erasePair j s) := by
  ext x
  simp only [insertPair,erasePair,Finset.mem_insert,Finset.mem_erase]
  by_cases h₀ : x = (i,false)
  · subst x
    simp [h]
  · by_cases h₁ : x = (i,true)
    · subst x
      simp [h]
    · simp [h₀, h₁]

theorem down_up_comm_other {i j : P} (h : i ≠ j) (f : Coeff P) (s) :
    (downOne i (upOne j f)) s = (upOne j (downOne i f)) s := by
  simp only [downOne_apply, upOne_apply, full_insertPair_other h, empty_erasePair_other h,
    erase_insert_pair_comm h]
  by_cases hu : full j s <;> by_cases hd : empty i s <;> simp [hu,hd]

theorem down_up_same (i : P) (f : Coeff P) (s) :
    downOne i (upOne i f) s = if empty i s then f s else 0 := by
  by_cases h : empty i s
  · simp only [downOne_apply, upOne_apply, h, ite_true, full_insertPair,
      erase_insert_of_empty i s h]
  · simp only [downOne_apply, h, ite_false]

theorem up_down_same (i : P) (f : Coeff P) (s) :
    upOne i (downOne i f) s = if full i s then f s else 0 := by
  by_cases h : full i s
  · simp only [upOne_apply, downOne_apply, h, ite_true, empty_erasePair,
      insert_erase_of_full i s h]
  · simp only [upOne_apply, h, ite_false]

theorem commutator_one_diag (i : P) (f : Coeff P) (s) :
    downOne i (upOne i f) s - upOne i (downOne i f) s =
      (1 - ((if (i,false) ∈ s then 1 else 0) + (if (i,true) ∈ s then 1 else 0)) : ℂ) • f s := by
  rw [down_up_same, up_down_same]
  by_cases h₀ : (i,false) ∈ s <;> by_cases h₁ : (i,true) ∈ s <;>
    simp [full, empty, h₀, h₁, show (1:ℂ) - (1+1) = -1 by ring]

theorem card_pairs (s : Finset (Index P)) :
    (∑ i : P, ((if (i,false) ∈ s then 1 else 0) +
      (if (i,true) ∈ s then 1 else 0) : ℂ)) = s.card := by
  have h : (∑ j : Index P, if j ∈ s then (1:ℂ) else 0) = s.card := by
    simp [Finset.sum_boole]
  rw [Fintype.sum_prod_type] at h
  simp only [Fintype.sum_bool] at h
  simpa only [add_comm] using h

theorem coeff_sum_apply {ι : Type*} [Fintype ι] (f : ι → Coeff P) (s) :
    (∑ i, f i) s = ∑ i, f i s := by
  let A : Coeff P →+ ℂ := { toFun f := f s, map_zero' := rfl, map_add' _ _ := rfl }
  exact _root_.map_sum A f Finset.univ

/-- Only the same-pair summands can contribute to the commutator. -/
theorem down_up_commutator (f : Coeff P) (s) :
    down (up f) s - up (down f) s = ((Fintype.card P : ℂ) - (s.card : ℂ)) • f s := by
  classical
  have h₁ :
      down (up f) s = ∑ i : P, ∑ j : P, downOne i (upOne j f) s := by
    simp only [down, up, LinearMap.sum_apply, _root_.map_sum, coeff_sum_apply]
    exact Finset.sum_comm
  have h₂ :
      up (down f) s = ∑ i : P, ∑ j : P, upOne j (downOne i f) s := by
    simp only [down, up, LinearMap.sum_apply, _root_.map_sum, coeff_sum_apply]
  rw [h₁, h₂, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  have hdiag (i : P) :
      (∑ j : P, (downOne i (upOne j f) s - upOne j (downOne i f) s)) =
        downOne i (upOne i f) s - upOne i (downOne i f) s := by
    apply Finset.sum_eq_single i
    · intro j _ hj
      rw [down_up_comm_other (Ne.symm hj), sub_self]
    · simp
  simp_rw [hdiag, commutator_one_diag, ← Finset.sum_smul, Finset.sum_sub_distrib, card_pairs]
  simp

def degree (k : ℕ) : Submodule ℂ (Coeff P) where
  carrier := {f | ∀ s, s.card ≠ k → f s = 0}
  zero_mem' := by intro _ _; rfl
  add_mem' := by
    intro a b ha hb s hs
    change a s + b s = 0
    rw [ha s hs, hb s hs, add_zero]
  smul_mem' := by
    intro z a ha s hs
    change z • a s = 0
    rw [ha s hs, smul_zero]

theorem card_erasePair (i : P) (s : Finset (Index P)) (h : full i s) :
    (erasePair i s).card = s.card - 2 := by
  unfold erasePair
  have h' : (i,true) ∈ s.erase (i,false) := Finset.mem_erase.2 ⟨by simp, h.2⟩
  rw [Finset.card_erase_of_mem h', Finset.card_erase_of_mem h.1]
  omega

theorem card_insertPair (i : P) (s : Finset (Index P)) (h : empty i s) :
    (insertPair i s).card = s.card + 2 := by
  unfold insertPair
  have h' : (i,false) ∉ insert (i,true) s := by simp [h.1]
  rw [Finset.card_insert_of_notMem h', Finset.card_insert_of_notMem h.2]

theorem up_degree (k : ℕ) (f : Coeff P) (hf : f ∈ degree k) : up f ∈ degree (k+2) := by
  intro s hs
  simp only [up, LinearMap.sum_apply, coeff_sum_apply, upOne_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : full i s
  · rw [if_pos h]
    apply hf
    rw [card_erasePair i s h]
    have h2 : 2 ≤ s.card := by
      have he := card_insertPair i (erasePair i s) (empty_erasePair i s)
      rw [insert_erase_of_full i s h] at he
      omega
    omega
  · simp [h]

theorem down_degree (k : ℕ) (f : Coeff P) (hf : f ∈ degree (k+2)) : down f ∈ degree k := by
  intro s hs
  simp only [down, LinearMap.sum_apply, coeff_sum_apply, downOne_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : empty i s
  · rw [if_pos h]
    apply hf
    rw [card_insertPair i s h]
    omega
  · simp [h]

theorem down_bottom (k : ℕ) (f : Coeff P) (hk : k < 2) (hf : f ∈ degree k) : down f = 0 := by
  ext s
  simp only [down, LinearMap.sum_apply, coeff_sum_apply, downOne_apply, Pi.zero_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases h : empty i s
  · rw [if_pos h]
    apply hf
    rw [card_insertPair i s h]
    omega
  · simp [h]

/-- The commutator acts by the number of empty pairs minus the number of full pairs. -/
theorem down_up_weight (k : ℕ) (f : Coeff P) (hf : f ∈ degree k) :
    down (up f) = up (down f) + ((Fintype.card P : ℂ)-(k : ℂ)) • f := by
  apply sub_eq_iff_eq_add'.1
  ext s
  simp only [Pi.sub_apply, Pi.smul_apply]
  rw [down_up_commutator]
  by_cases h : s.card = k
  · simp [h]
  · simp [hf s h]

end
end TorusLefschetzPairs

namespace TorusLefschetzPairs

open TorusLefschetzRaising
open Module
open scoped BigOperators

noncomputable section
variable {P : Type*} [DecidableEq P] [Fintype P]

theorem pair_upPow_injective (k r : ℕ) (f : Coeff P) (hf : f ∈ degree k)
    (hr : k+r ≤ Fintype.card P) (h : (up^r) f = 0) : f = 0 :=
  upPow_injective_on_grade up down degree (Fintype.card P)
    up_degree down_degree down_bottom down_up_weight k r f hf hr h

theorem full_rank_count : Fintype.card (Index P) = Fintype.card P * 2 := by
  simp only [Index, Fintype.card_prod, Fintype.card_bool]

def complementGrade (k : ℕ) (hk : k ≤ Fintype.card P * 2) :
    degree (P := P) k ≃ₗ[ℂ] degree (P := P) (Fintype.card P * 2 - k) where
  toFun x := ⟨fun s => x.val sᶜ, by
    intro s hs
    apply x.property
    rw [Finset.card_compl, full_rank_count]
    have hcard := Finset.card_le_univ s
    rw [full_rank_count] at hcard
    omega⟩
  invFun x := ⟨fun s => x.val sᶜ, by
    intro s hs
    apply x.property
    rw [Finset.card_compl, full_rank_count]
    have hcard := Finset.card_le_univ s
    rw [full_rank_count] at hcard
    omega⟩
  left_inv x := by apply Subtype.ext; funext s; simp
  right_inv x := by apply Subtype.ext; funext s; simp
  map_add' x y := rfl
  map_smul' z x := rfl

def upComplement (k : ℕ) (hk : k ≤ Fintype.card P) :
    degree (P := P) k →ₗ[ℂ] degree (P := P) (Fintype.card P * 2 - k) :=
  ((up ^ (Fintype.card P - k)).comp (degree k).subtype).codRestrict _ (fun x => by
    have h := upPow_mem up degree up_degree k (Fintype.card P-k) x.val x.property
    rw [show k + 2*(Fintype.card P-k) = Fintype.card P*2-k by omega] at h
    exact h)

theorem upComplement_injective (k : ℕ) (hk : k ≤ Fintype.card P) :
    Function.Injective (upComplement (P := P) k hk) := by
  intro x y h
  have he := congrArg Subtype.val h
  change (up ^ (Fintype.card P-k)) x.val = (up ^ (Fintype.card P-k)) y.val at he
  apply sub_eq_zero.1
  apply Subtype.ext
  apply pair_upPow_injective k (Fintype.card P-k) _ ((degree k).sub_mem x.property y.property)
  · omega
  · change (up ^ (Fintype.card P-k)) (x.val - y.val) = 0
    rw [map_sub, he, sub_self]

/-- The raising power through the middle is an equivalence between complementary degrees. -/
def upComplementEquiv (k : ℕ) (hk : k ≤ Fintype.card P) :
    degree (P := P) k ≃ₗ[ℂ] degree (P := P) (Fintype.card P * 2 - k) :=
  LinearMap.linearEquivOfInjective (upComplement k hk) (upComplement_injective k hk)
    (complementGrade k (by omega)).finrank_eq

end
end TorusLefschetzPairs

end TruthMines.Core.AlgebraicGeometry.Hodge
