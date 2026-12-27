module
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Coset.Card
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.GroupAction.FixedPoints

/-! # Counting genuine fixed points of finite coset permutation actions -/
@[expose] public noncomputable section
set_option autoImplicit false
namespace TruthMines.Core.NumberTheory.Arith
open MulAction
open scoped Classical

variable {G : Type*} [Group G] [Finite G]

/-- A fixed coset contributes exactly the cardinality of its subgroup to
the set of representatives whose conjugate of the acting element lies
in the subgroup. This is the finite permutation-character formula. -/
theorem cosetFixedCount_mul_card (H : Subgroup G) (g : G) :
    Nat.card {q : G ⧸ H // g • q = q} * Nat.card H =
      Nat.card {x : G // x⁻¹*g*x ∈ H} := by
  let e := @Subgroup.groupEquivQuotientProdSubgroup G _ H
  have hfst (x : G) : (e x).1 = (x:G ⧸ H) := rfl
  have he (x : G) : x⁻¹*g*x ∈ H ↔ g • (e x).1 = (e x).1 := by
    rw [hfst]
    change x⁻¹*g*x ∈ H ↔ ((g*x:G) : G ⧸ H) = (x:G ⧸ H)
    rw [eq_comm,QuotientGroup.eq]
    simp [mul_assoc]
  let f : {x : G // x⁻¹*g*x ∈ H} ≃ {p : (G ⧸ H)×H // g • p.1=p.1} :=
    e.subtypeEquiv he
  let f' : {p : (G ⧸ H)×H // g • p.1 = p.1} ≃
      {q : G ⧸ H // g • q=q}×H :=
    { toFun := fun p => (⟨p.val.1,p.property⟩,p.val.2)
      invFun := fun p => ⟨(p.1.val,p.2),p.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Nat.card_prod]
  exact (Nat.card_congr (f.trans f')).symm

/-- The true coset fixed-point cardinal is invariant under conjugation. -/
theorem cosetFixedCount_conj (H : Subgroup G) (g h : G) :
    Nat.card {q : G ⧸ H // (h*g*h⁻¹) • q=q} =
      Nat.card {q : G ⧸ H // g • q=q} := by
  let e : Equiv.Perm (G ⧸ H) := MulAction.toPerm h
  have he (q : G ⧸ H) : g • q=q ↔ (h*g*h⁻¹) • e q=e q := by
    change g • q=q ↔ (h*g*h⁻¹) • (h • q)=h • q
    rw [mul_smul,inv_smul_smul,mul_smul]
    exact ⟨fun hq => congrArg (fun x => h • x) hq,fun hh => (MulAction.toPerm h).injective hh⟩
  exact (Nat.card_congr (e.subtypeEquiv he)).symm

theorem cosetFixedCount_isConj (H : Subgroup G) {g h : G} (hc : IsConj g h) :
    Nat.card {q : G ⧸ H // g • q=q} =
      Nat.card {q : G ⧸ H // h • q=q} := by
  obtain ⟨u,rfl⟩ := isConj_iff.mp hc
  exact (cosetFixedCount_conj H g u).symm

section FiniteCarrier

variable [Fintype G] [DecidableEq G]

/-- A finite set closed under the genuine group operations determines its
actual subgroup. This constructor is useful for exact character tables. -/
def subgroupOfClosedFinset (S : Finset G) (h1 : 1∈S)
    (hm : ∀ a∈S, ∀ b∈S, a*b∈S) (hi : ∀ a∈S,a⁻¹∈S) : Subgroup G where
  carrier := S
  one_mem' := h1
  mul_mem' := fun ha hb => hm _ ha _ hb
  inv_mem' := fun ha => hi _ ha

/-- Check a true fixed-point count by a finite membership computation
in a closed subgroup carrier, rather than a numerical character table. -/
theorem cosetFixedCount_eq_of_finset_count (S : Finset G) (h1 : 1∈S)
    (hm : ∀ a∈S, ∀ b∈S, a*b∈S) (hi : ∀ a∈S,a⁻¹∈S)
    (g : G) (n : ℕ)
    (hn : (Finset.univ.filter (fun x : G => x⁻¹*g*x∈S)).card = n*S.card) :
    Nat.card {q : G ⧸ subgroupOfClosedFinset S h1 hm hi // g • q=q} = n := by
  let H := subgroupOfClosedFinset S h1 hm hi
  have hcard : Nat.card H = S.card := by
    change Nat.card ↥S = S.card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  let e : {x : G // x⁻¹*g*x∈H} ≃ ↥(Finset.univ.filter (fun x : G => x⁻¹*g*x∈S)) :=
    { toFun := fun x => ⟨x.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,x.property⟩⟩
      invFun := fun x => ⟨x.val,(Finset.mem_filter.mp x.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have he : Nat.card {x : G // x⁻¹*g*x∈H} =
      (Finset.univ.filter (fun x : G => x⁻¹*g*x∈S)).card := by
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_coe]
  have h := cosetFixedCount_mul_card H g
  rw [hcard,he,hn] at h
  exact mul_right_cancel₀ (Nat.ne_of_gt (Finset.card_pos.mpr ⟨1,h1⟩)) h

/-- A closed finite carrier of intermediate cardinality is a genuinely
nontrivial proper subgroup. -/
theorem subgroupOfClosedFinset_strict (S : Finset G) (h1 : 1∈S)
    (hm : ∀ a∈S,∀ b∈S,a*b∈S) (hi : ∀ a∈S,a⁻¹∈S)
    (hlo : 1<S.card) (hhi : S.card<Nat.card G) :
    subgroupOfClosedFinset S h1 hm hi ≠ ⊥ ∧ subgroupOfClosedFinset S h1 hm hi ≠ ⊤ := by
  let H := subgroupOfClosedFinset S h1 hm hi
  have hcard : Nat.card H = S.card := by
    change Nat.card ↥S = S.card
    rw [Nat.card_eq_fintype_card,Fintype.card_coe]
  constructor
  · intro he
    have h' : Nat.card H = 1 := by
      rw [show H = ⊥ from he,Subgroup.card_bot]
    omega
  · intro he
    have h' : Nat.card H = Nat.card G := by
      rw [show H = ⊤ from he,Subgroup.card_top]
    omega

end FiniteCarrier

end TruthMines.Core.NumberTheory.Arith
