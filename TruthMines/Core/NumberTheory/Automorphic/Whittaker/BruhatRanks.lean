module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.Topology.Algebra.Group.Matrix
public import TruthMines.Core.LinearAlgebra.GeneralLinear.Bruhat
public import TruthMines.Core.NumberTheory.Automorphic.LocalGL
public import TruthMines.Core.NumberTheory.Transcendence.Shared.Rank

/-!
# Southwest rank invariants for the genuine general linear group
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace TruthMines.Core.NumberTheory.Automorphic.Whittaker

section

open Matrix


namespace RankCounts

variable {n : ℕ}

def southwestPermCount (w : Equiv.Perm (Fin n)) (i j : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin n => x.val < j ∧ i ≤ (w x).val)).card

private theorem southwestPermCount_succ (w : Equiv.Perm (Fin n)) (i : ℕ)
    (c : Fin n) :
    southwestPermCount w i (c.val+1) =
      southwestPermCount w i c.val + (if i ≤ (w c).val then 1 else 0) := by
  classical
  let P := Finset.univ.filter (fun x : Fin n => x.val < c.val ∧ i ≤ (w x).val)
  have hm : c ∉ P := by simp [P]
  have hp : Finset.univ.filter (fun x : Fin n => x.val < c.val+1 ∧ i ≤ (w x).val) =
      if i ≤ (w c).val then insert c P else P := by
    by_cases hc : i ≤ (w c).val
    all_goals
      ext x
      by_cases he : x = c
      · subst x
        simp [P,hc]
      · have hlt : x ≤ c ↔ x < c := ⟨fun h => lt_of_le_of_ne h he, le_of_lt⟩
        simp [P,hc,he,hlt]
  unfold southwestPermCount
  rw [hp]
  split
  · rw [Finset.card_insert_of_notMem hm]
  · simp [P]

theorem southwestPermCount_injective_bounded {w w' : Equiv.Perm (Fin n)}
    (he : ∀ i ≤ n, ∀ j ≤ n, southwestPermCount w i j = southwestPermCount w' i j) : w = w' := by
  apply Equiv.ext
  intro c
  have h (i : ℕ) (hi : i ≤ n) : i ≤ (w c).val ↔ i ≤ (w' c).val := by
    have h₀ := he i hi c.val c.isLt.le
    have h₁ := he i hi (c.val+1) (by omega)
    rw [southwestPermCount_succ,southwestPermCount_succ,h₀] at h₁
    by_cases hl : i ≤ (w c).val <;> by_cases hr : i ≤ (w' c).val <;> simp_all; omega
  exact Fin.ext (le_antisymm ((h (w c).val (w c).isLt.le).mp le_rfl)
    ((h (w' c).val (w' c).isLt.le).mpr le_rfl))

private theorem southwestCount_card (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    southwestPermCount w i j = Fintype.card {c : Fin n // c.val < j ∧ i ≤ (w c).val} := by
  simp [southwestPermCount,Fintype.card_subtype]

/-- The reverse Weyl element simultaneously maximizes all the ranks because
it fills both limiting borders of each southwest rectangle. -/
theorem southwestPermCount_le_reverse (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    southwestPermCount w i j ≤ southwestPermCount (Fin.revPerm (n := n)) i j := by
  rw [southwestCount_card,southwestCount_card]
  let S := {c : Fin n // c.val < j ∧ i ≤ (w c).val}
  let T := {c : Fin n // c.val < j ∧ i ≤ ((Fin.revPerm : Equiv.Perm (Fin n)) c).val}
  have h₁ : Fintype.card S ≤ j := by
    calc
      Fintype.card S ≤ Fintype.card (Fin j) :=
        Fintype.card_le_of_injective (fun c : S => (⟨c.val.val,c.property.1⟩ : Fin j))
          (fun a b h => Subtype.ext (Fin.ext (congrArg (fun c : Fin j => c.val) h)))
      _ = j := Fintype.card_fin _
  have h₂ : Fintype.card S ≤ n-i := by
    rw [← Fintype.card_fin (n-i)]
    let q (c : S) : Fin (n-i) := ⟨(w c.val).val-i, by have := (w c.val).isLt; have := c.property.2; omega⟩
    apply Fintype.card_le_of_injective q
    intro a b hab
    apply Subtype.ext
    apply w.injective
    apply Fin.ext
    have he := congrArg Fin.val hab
    change (w a.val).val-i = (w b.val).val-i at he
    have ha := a.property.2
    have hb := b.property.2
    omega
  have h₃ : min j (n-i) ≤ Fintype.card T := by
    rw [← Fintype.card_fin (min j (n-i))]
    let q (c : Fin (min j (n-i))) : T := by
      have hcj := c.isLt.trans_le (min_le_left _ _)
      have hci := c.isLt.trans_le (min_le_right _ _)
      let c' : Fin n := ⟨c.val,hci.trans_le (Nat.sub_le ..)⟩
      exact ⟨c',hcj,by change i ≤ (Fin.rev c').val; rw [Fin.val_rev]; dsimp [c']; omega⟩
    apply Fintype.card_le_of_injective q
    intro a b hab
    apply Fin.ext
    exact congrArg (fun c : T => c.val.val) hab
  exact (le_min h₁ h₂).trans h₃

end RankCounts

end

section

open Matrix Filter Topology


namespace RankTopology

variable {F m n : Type*} [Field F] [Fintype m] [Fintype n]
variable [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]

/-- Rank superlevels are open, by the existing rank-by-minors theorem. -/
theorem isOpen_le_rank (r : ℕ) : IsOpen {A : Matrix m n F | r ≤ A.rank} := by
  have he : ({A : Matrix m n F | r ≤ A.rank} : Set (Matrix m n F)) =
      ⋃ f : Fin r → m, ⋃ g : Fin r → n, {A | (A.submatrix f g).det ≠ 0} := by
    ext A
    simpa only [Set.mem_ofPred_eq,Set.mem_iUnion] using Matrix.le_rank_iff_minor A r
  rw [he]
  apply isOpen_iUnion
  intro f
  apply isOpen_iUnion
  intro g
  have hc : Continuous (fun A : Matrix m n F => A.submatrix f g) := by
    apply continuous_matrix
    intro i j
    exact (continuous_apply (g j)).comp (continuous_apply (f i))
  exact (isClosed_eq (continuous_id.matrix_det.comp hc) continuous_const).isOpen_compl

end RankTopology

end

section

open Matrix
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open RankCounts


namespace RankInvariance

variable {F : Type*} [Field F] {n : ℕ}

abbrev Tail (n i : ℕ) := {a : Fin n // i ≤ a.val}
abbrev Prefix (n j : ℕ) := {b : Fin n // b.val < j}

def southwest (A : Matrix (Fin n) (Fin n) F) (i j : ℕ) : Matrix (Tail n i) (Prefix n j) F :=
  A.submatrix Subtype.val Subtype.val

/-- Left upper-triangular multiplication on a tail of rows, with arbitrary columns. -/
theorem submatrix_tail_mul_upper_left {c : Type*} (b g : Matrix (Fin n) (Fin n) F)
    (hb : ∀ a k : Fin n, k < a → b a k = 0) (i : ℕ) (cols : c → Fin n) :
    (b*g).submatrix (Subtype.val : Tail n i → Fin n) cols =
      b.submatrix (Subtype.val : Tail n i → Fin n) Subtype.val *
        g.submatrix (Subtype.val : Tail n i → Fin n) cols := by
  classical
  ext x y
  change (b*g) x.val (cols y) =
    ((b.submatrix (Subtype.val : Tail n i → Fin n) (Subtype.val : Tail n i → Fin n) *
      g.submatrix (Subtype.val : Tail n i → Fin n) cols : Matrix (Tail n i) c F) x y)
  rw [Matrix.mul_apply, Matrix.mul_apply]
  let f (t : Fin n) := b x.val t * g t (cols y)
  change (∑ t : Fin n, f t) = ∑ t : Tail n i, f t.val
  rw [← Finset.sum_subtype (Finset.univ.filter (fun t : Fin n => i ≤ t.val)) (fun t => by simp) f,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split
  · rfl
  · rename_i ht
    have htx : t < x.val := by
      change t.val < x.val.val
      exact lt_of_lt_of_le (lt_of_not_ge ht) x.property
    simp [f, hb x.val t htx]

private theorem southwest_mul_upper_left (b g : Matrix (Fin n) (Fin n) F)
    (hb : ∀ a k : Fin n, k < a → b a k = 0) (i j : ℕ) :
    southwest (b*g) i j =
      (b.submatrix (Subtype.val : Tail n i → Fin n) (Subtype.val : Tail n i → Fin n)) * southwest g i j :=
  submatrix_tail_mul_upper_left b g hb i (Subtype.val : Prefix n j → Fin n)

private theorem southwest_mul_upper_right (b g : Matrix (Fin n) (Fin n) F)
    (hb : ∀ a k : Fin n, k < a → b a k = 0) (i j : ℕ) :
    southwest (g*b) i j =
      (southwest g i j) * b.submatrix (Subtype.val : Prefix n j → Fin n) (Subtype.val : Prefix n j → Fin n) := by
  classical
  ext x y
  change (g*b) x.val y.val =
    (southwest g i j * (b.submatrix (Subtype.val : Prefix n j → Fin n) (Subtype.val : Prefix n j → Fin n))) x y
  rw [Matrix.mul_apply,Matrix.mul_apply]
  let f (t : Fin n) := g x.val t * b t y.val
  change (∑ t : Fin n, f t) = ∑ t : Prefix n j, f t.val
  rw [← Finset.sum_subtype (Finset.univ.filter (fun t : Fin n => t.val < j)) (fun t => by simp) f,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  split
  · rfl
  · rename_i ht
    have hyt : y.val < t := by
      change y.val.val < t.val
      exact lt_of_lt_of_le y.property (le_of_not_gt ht)
    simp [f,hb t y.val hyt]

/-- An actual upper Borel multiplier on the left preserves every southwest rank. -/
theorem southwest_rank_borel_left (b : upperBorel (F := F) n) (g : Gn n F) (i j : ℕ) :
    (southwest (b.val*g).val i j).rank = (southwest g.val i j).rank := by
  have huv (c : upperBorel (F := F) n) (u : Gn n F) :
      (southwest (c.val*u).val i j).rank ≤ (southwest u.val i j).rank := by
    rw [Units.val_mul,southwest_mul_upper_left c.val.val u.val (fun _ _ h => c.property.1 h)]
    exact Matrix.rank_mul_le_right _ _
  refine le_antisymm (huv b g) ?_
  simpa [mul_assoc] using huv b⁻¹ (b.val*g)

/-- An actual upper Borel multiplier on the right preserves every southwest rank. -/
theorem southwest_rank_borel_right (b : upperBorel (F := F) n) (g : Gn n F) (i j : ℕ) :
    (southwest (g*b.val).val i j).rank = (southwest g.val i j).rank := by
  have huv (c : upperBorel (F := F) n) (u : Gn n F) :
      (southwest (u*c.val).val i j).rank ≤ (southwest u.val i j).rank := by
    rw [Units.val_mul,southwest_mul_upper_right c.val.val u.val (fun _ _ h => c.property.1 h)]
    exact Matrix.rank_mul_le_left _ _
  refine le_antisymm (huv b g) ?_
  simpa [mul_assoc] using huv b⁻¹ (g*b.val)

/-- The filtered count is the rank of the genuine southwest submatrix of
the native Weyl permutation matrix. -/
theorem southwest_rank_perm (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    (southwest (Gn.perm F w).val i j).rank = southwestPermCount w i j := by
  classical
  let Q := Prefix n j
  let T := Tail n i
  let V := {c : Q // i ≤ (w c.val).val}
  let A := southwest (Gn.perm F w).val i j
  let good : Finset Q := Finset.univ.filter (fun c => i ≤ (w c.val).val)
  have heq : Fintype.card V = southwestPermCount w i j := by
    let e : V ≃ {b : Fin n // b.val < j ∧ i ≤ (w b).val} := {
      toFun b := ⟨b.val.val,b.val.property,b.property⟩
      invFun b := ⟨⟨b.val,b.property.1⟩,b.property.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
    rw [Fintype.card_congr e,Fintype.card_subtype,southwestPermCount]
  have hgood : good.card = Fintype.card V := by
    rw [Fintype.card_subtype]
  have hu : A.rank ≤ good.card := by
    rw [← Matrix.rank_transpose A]
    apply Matrix.rank_le_card_of_support_subset
    intro c hc
    change Aᵀ.row c ≠ 0 at hc
    by_contra hbad
    apply hc
    funext a
    have hn : i ≤ (w c.val).val → False := fun h => hbad (by simp [good,h])
    have hne : a.val ≠ w c.val := by
      intro ha
      exact hn (ha ▸ a.property)
    change (Gn.perm F w).val a.val c.val = 0
    simp [Gn.perm_apply,hne]
  let rows : V → T := fun c => ⟨w c.val.val,c.property⟩
  let cols : V → Q := Subtype.val
  have hunit : A.submatrix rows cols = 1 := by
    ext a b
    have he : w a.val.val = w b.val.val ↔ a = b :=
      ⟨fun h => Subtype.ext (Subtype.ext (w.injective h)),fun h => congrArg (fun c : V => w c.val.val) h⟩
    change (Gn.perm F w).val (w a.val.val) b.val.val = (1 : Matrix V V F) a b
    rw [Gn.perm_apply,Matrix.one_apply]
    simp only [he]
  have hdown : Fintype.card V ≤ A.rank := by
    rw [← Matrix.rank_one (R := F) (n := V),← hunit]
    exact Matrix.rank_submatrix_le A rows cols
  exact le_antisymm (hu.trans (hgood.trans heq).le) (by simpa only [heq] using hdown)

end RankInvariance

end

section

open Matrix Filter Topology
open TruthMines.Core.LinearAlgebra.GeneralLinear
open TruthMines.Core.NumberTheory.Automorphic
open RankCounts RankInvariance RankTopology


namespace RankScore

private theorem isClosed_rankSum_sublevel {X I : Type*} [TopologicalSpace X] [Fintype I]
    (f : I → X → ℕ) (hf : ∀ i r, IsOpen {x | r ≤ f i x}) (r : ℕ) :
    IsClosed {x | (∑ i, f i x) ≤ r} := by
  classical
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  let U : Set X := ⋂ i : I, {y | f i x ≤ f i y}
  have hUx : x ∈ U := Set.mem_iInter.mpr (fun i => show f i x ≤ f i x from le_rfl)
  have hU : IsOpen U := isOpen_iInter_of_finite (fun i => hf i (f i x))
  refine Filter.mem_of_superset (hU.mem_nhds hUx) ?_
  intro y hy hy'
  have hs : (∑ i, f i x) ≤ (∑ i, f i y) := by
    apply Finset.sum_le_sum
    exact fun i _ => Set.mem_iInter.mp hy i
  exact hx (hs.trans hy')

variable {F : Type*} [Field F] {n : ℕ}

def rankProfile (g : Gn n F) (i j : ℕ) : ℕ := (southwest g.val i j).rank

theorem rankProfile_doubleBorel (b c : upperBorel (F := F) n)
    (w : Equiv.Perm (Fin n)) (i j : ℕ) :
    rankProfile (b.val*Gn.perm F w*c.val) i j = southwestPermCount w i j := by
  unfold rankProfile
  rw [southwest_rank_borel_right,southwest_rank_borel_left,southwest_rank_perm]

def rankScore (g : Gn n F) : ℕ :=
  ∑ a : Fin (n+1) × Fin (n+1), rankProfile g a.1.val a.2.val

variable [TopologicalSpace F] [IsTopologicalRing F] [T1Space F]

theorem rankProfile_open_superlevel (i j r : ℕ) :
    IsOpen {g : Gn n F | r ≤ rankProfile g i j} := by
  have h : Continuous (fun g : Gn n F => southwest g.val i j) := by
    apply continuous_matrix
    intro a b
    have ha : Continuous (fun M : Matrix (Fin n) (Fin n) F => M a.val) := continuous_apply _
    have hb : Continuous (fun x : Fin n → F => x b.val) := continuous_apply _
    exact hb.comp (ha.comp Units.continuous_val)
  exact (isOpen_le_rank r).preimage h

theorem rankScore_closed_sublevel (k : ℕ) :
    IsClosed {g : Gn n F | rankScore g ≤ k} :=
  isClosed_rankSum_sublevel (fun (a : Fin (n+1) × Fin (n+1)) g => rankProfile g a.1.val a.2.val)
    (fun a r => rankProfile_open_superlevel a.1.val a.2.val r) k

end RankScore

end

end TruthMines.Core.NumberTheory.Automorphic.Whittaker
