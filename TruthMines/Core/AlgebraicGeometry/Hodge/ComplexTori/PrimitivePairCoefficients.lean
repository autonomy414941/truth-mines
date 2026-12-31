module

public import TruthMines.Core.AlgebraicGeometry.Hodge.ComplexTori.PrimitiveDecomposition
public import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# The primitive complementary coefficient of a flat Kähler power

The existing paired-index raising and lowering operations preserve blocks of
singly occupied coordinates. On each block, the primitive condition gives
vanishing sums over proper lower subsets. Inclusion-exclusion makes the
complementary raising coefficient the original coefficient times the
factorial of the exponent and one minus sign per complete pair.
-/

@[expose] public section

namespace TruthMines.Core.AlgebraicGeometry.Hodge.TorusPrimitiveCoefficients

noncomputable section

open scoped BigOperators


variable {I : Type*} [Fintype I] [DecidableEq I]

private theorem alternating_powerset (S : Finset I) :
    (∑ R ∈ S.powerset, (-1 : ℂ)^R.card) = if S=∅ then 1 else 0 := by
  have hs := (Finset.prod_add_one (s := S) (f := fun _ => (-1 : ℂ))).symm
  rw [show (∑ R ∈ S.powerset, ∏ _ ∈ R, (-1 : ℂ)) =
      ∑ R ∈ S.powerset, (-1 : ℂ)^R.card by simp only [Finset.prod_const]] at hs
  rw [hs]
  by_cases h : S=∅
  · simp [h]
  · simp [h, Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr h)]

private theorem disjoint_indicator (S T : Finset I) :
    (∑ R ∈ S.powerset, if R⊆T then (-1 : ℂ)^R.card else 0) =
      if Disjoint S T then 1 else 0 := by
  rw [← Finset.sum_filter]
  have h : S.powerset.filter (· ⊆ T) = (S∩T).powerset := by
    ext R
    simp [Finset.mem_powerset, Finset.subset_inter_iff]
  rw [h, alternating_powerset]
  by_cases hd : Disjoint S T
  · simp [hd, Finset.disjoint_iff_inter_eq_empty.mp hd]
  · have hn : S∩T ≠ ∅ := fun he => hd (Finset.disjoint_iff_inter_eq_empty.mpr he)
    simp [hd, hn]

/-- The complement coefficient for cancellations in every proper lower subset. -/
private theorem primitive_complement_coefficient
    (S : Finset I) (f : Finset I → ℂ)
    (hsupp : ∀ T, f T ≠ 0 → T.card = S.card)
    (hsmall : ∀ R ⊂ S, (∑ T : Finset I, if R⊆T then f T else 0) = 0) :
    (∑ T : Finset I, if Disjoint S T then f T else 0) =
      (-1 : ℂ)^S.card * f S := by
  classical
  have htop : (∑ T : Finset I, if S⊆T then f T else 0) = f S := by
    rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hTS
      by_cases hST : S⊆T
      · rw [ite_eq_left hST]
        by_contra hf
        exact hTS ((Finset.eq_of_subset_of_card_le hST (hsupp T hf).le).symm)
      · exact ite_eq_right hST
    · simp
  calc
    _ = ∑ T : Finset I, f T * ∑ R ∈ S.powerset, if R⊆T then (-1 : ℂ)^R.card else 0 := by
      apply Finset.sum_congr rfl
      intro T _
      rw [disjoint_indicator]
      split <;> simp
    _ = ∑ R ∈ S.powerset, (-1 : ℂ)^R.card * ∑ T : Finset I, if R⊆T then f T else 0 := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro R _
      apply Finset.sum_congr rfl
      intro T _
      split <;> simp [mul_comm]
    _ = _ := by
      rw [Finset.sum_eq_single S]
      · rw [htop]
      · intro R hR hne
        rw [hsmall R ((Finset.ssubset_iff_subset_ne).mpr ⟨Finset.mem_powerset.mp hR,hne⟩), mul_zero]
      · simp



private def lowerSum (f : Finset I → ℂ) (S : Finset I) : ℂ :=
  ∑ T : Finset I, if T ⊆ S then f T else 0

private def upperSum (f : Finset I → ℂ) (R : Finset I) : ℂ :=
  ∑ T : Finset I, if R ⊆ T then f T else 0

private theorem upper_at_top (t : ℕ) (f : Finset I → ℂ)
    (hf : ∀ T, f T ≠ 0 → T.card=t) (R : Finset I) (hR : R.card=t) :
    upperSum f R = f R := by
  unfold upperSum
  rw [Finset.sum_eq_single R]
  · simp
  · intro T _ hne
    split_ifs with h
    · by_contra hn
      exact hne (Finset.eq_of_subset_of_card_le h (by rw [hf T hn,hR])).symm
    · rfl
  · simp

private theorem lower_at_bottom (t : ℕ) (f : Finset I → ℂ)
    (hf : ∀ T, f T ≠ 0 → T.card=t) (R : Finset I) (hR : R.card=t) :
    lowerSum f R = f R := by
  unfold lowerSum
  rw [Finset.sum_eq_single R]
  · simp
  · intro T _ hne
    split_ifs with h
    · by_contra hn
      exact hne (Finset.eq_of_subset_of_card_le h (by rw [hf T hn,hR]))
    · rfl
  · simp

private theorem upper_step (t : ℕ) (f : Finset I → ℂ)
    (hf : ∀ T, f T ≠ 0 → T.card=t) (R : Finset I) :
    (∑ i ∈ Rᶜ, upperSum f (insert i R)) = ((t-R.card : ℕ) : ℂ) * upperSum f R := by
  simp only [upperSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : R ⊆ T
  · have hh (i : I) : insert i R ⊆ T ↔ i ∈ T := by simp [Finset.insert_subset_iff,h]
    simp_rw [ite_eq_left h, hh, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hh' : Rᶜ.filter (· ∈ T) = T \ R := by ext i; simp [and_comm]
    rw [hh', Finset.card_sdiff_of_subset h]
    by_cases hn : f T = 0
    · simp [hn]
    · rw [hf T hn]
  · have hh (i : I) : ¬ insert i R ⊆ T := fun hi => h ((Finset.subset_insert i R).trans hi)
    simp [h,hh]

private theorem lower_step (t : ℕ) (f : Finset I → ℂ)
    (hf : ∀ T, f T ≠ 0 → T.card=t) (S : Finset I) :
    (∑ i ∈ S, lowerSum f (S.erase i)) = ((S.card-t : ℕ) : ℂ) * lowerSum f S := by
  simp only [lowerSum, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  by_cases h : T ⊆ S
  · have hh (i : I) : T ⊆ S.erase i ↔ i ∉ T := by
      exact ⟨fun h' hi => Finset.notMem_erase i S (h' hi),
        fun hi j hj => Finset.mem_erase.2 ⟨fun he => hi (he ▸ hj),h hj⟩⟩
    simp_rw [ite_eq_left h, hh, ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    have hh' : S.filter (· ∉ T) = S \ T := by ext i; simp [and_comm]
    rw [hh', Finset.card_sdiff_of_subset h]
    by_cases hn : f T = 0
    · simp [hn]
    · rw [hf T hn]
  · have hh (i : I) : ¬ T ⊆ S.erase i := fun hi => h (hi.trans (Finset.erase_subset ..))
    simp [h,hh]

private theorem primitive_upper_zero (t : ℕ) (f : Finset I → ℂ)
    (hf : ∀ T, f T ≠ 0 → T.card=t)
    (hprim : ∀ R : Finset I, R.card+1=t → (∑ i ∈ Rᶜ, f (insert i R))=0)
    (d : ℕ) (R : Finset I) (hR : R.card+d=t) (hd : 0 < d) :
    upperSum f R = 0 := by
  induction d generalizing R with
  | zero => omega
  | succ d ih =>
    have hh : (∑ i ∈ Rᶜ, upperSum f (insert i R)) = 0 := by
      by_cases hz : d=0
      · subst d
        calc
          _ = ∑ i ∈ Rᶜ, f (insert i R) := by
            apply Finset.sum_congr rfl
            intro i hi
            exact upper_at_top t f hf _ (by
              rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
              exact hR)
          _ = 0 := hprim R hR
      · apply Finset.sum_eq_zero
        intro i hi
        apply ih (insert i R) _ (by omega)
        rw [Finset.card_insert_of_notMem (Finset.mem_compl.mp hi)]
        omega
    rw [upper_step t f hf] at hh
    exact (mul_eq_zero.mp hh).resolve_left (Nat.cast_ne_zero.mpr (by omega))

private def boolUp : Module.End ℂ (Finset I → ℂ) where
  toFun f S := ∑ i ∈ S, f (S.erase i)
  map_add' f g := funext fun S => Finset.sum_add_distrib
  map_smul' c f := funext fun S => by
    simp only [RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]

private theorem boolUpPow_apply (t : ℕ) (f : Finset I → ℂ)
    (hf : ∀ T, f T ≠ 0 → T.card=t)
    (r : ℕ) (S : Finset I) (hS : S.card=t+r) :
    (boolUp^r) f S = (r.factorial : ℂ) * lowerSum f S := by
  induction r generalizing S with
  | zero => simpa [lower_at_bottom t f hf S (by omega)]
  | succ r ih =>
    rw [pow_succ', Module.End.mul_apply]
    change (∑ i ∈ S, (boolUp^r) f (S.erase i)) = _
    calc
      _ = ∑ i ∈ S, (r.factorial : ℂ) * lowerSum f (S.erase i) := by
        apply Finset.sum_congr rfl
        intro i hi
        apply ih
        rw [Finset.card_erase_of_mem hi]
        omega
      _ = (r.factorial : ℂ) * (∑ i ∈ S, lowerSum f (S.erase i)) :=
        (Finset.mul_sum ..).symm
      _ = _ := by
        rw [lower_step t f hf, show S.card-t=r+1 by omega, Nat.factorial_succ, Nat.cast_mul]
        ring

private theorem primitive_bool_complement (f : Finset I → ℂ) (S : Finset I)
    (hf : ∀ T, f T ≠ 0 → T.card=S.card)
    (hprim : ∀ R : Finset I, R.card+1=S.card → (∑ i ∈ Rᶜ, f (insert i R))=0)
    (r : ℕ) (hr : Sᶜ.card = S.card + r) :
    (boolUp^r) f Sᶜ = (r.factorial : ℂ) * ((-1 : ℂ)^S.card * f S) := by
  rw [boolUpPow_apply S.card f hf r Sᶜ hr]
  unfold lowerSum
  have hsmall (R : Finset I) (hR : R ⊂ S) : upperSum f R = 0 := by
    have hc := Finset.card_lt_card hR
    exact primitive_upper_zero S.card f hf hprim (S.card-R.card) R (by omega) (by omega)
  have h : (∑ T : Finset I, if T ⊆ Sᶜ then f T else 0) =
      ∑ T : Finset I, if Disjoint S T then f T else 0 := by
    apply Finset.sum_congr rfl
    intro T _
    have he : T ⊆ Sᶜ ↔ Disjoint S T := by simp [Finset.subset_compl_iff_disjoint_left]
    by_cases hd : Disjoint S T
    · simp only [he.mpr hd, hd, if_true]
    · simp only [he.not.mpr hd, hd, if_false]
  rw [h, primitive_complement_coefficient S f hf hsmall]


section Paired

open TruthMines.Core.AlgebraicGeometry.Hodge.TorusLefschetzPairs
open Module

variable {P : Type*} [DecidableEq P] [Fintype P]

private abbrev Vacant (s : Finset (Index P)) := {i : P // empty i s}

private def sites (s : Finset (Index P)) (S : Finset (Vacant s)) : Finset P :=
  S.map (Function.Embedding.subtype _)

private def extend (s : Finset (Index P)) (S : Finset (Vacant s)) : Finset (Index P) :=
  s ∪ (sites s S).product Finset.univ

private theorem mem_extend (s : Finset (Index P)) (S : Finset (Vacant s)) (i : P) (j : Bool) :
    (i,j) ∈ extend s S ↔ (i,j) ∈ s ∨ i ∈ sites s S := by
  simp [extend]

private theorem mem_sites {s : Finset (Index P)} (S : Finset (Vacant s)) (i : Vacant s) :
    i.val ∈ sites s S ↔ i ∈ S := by
  simp [sites,i.property]

private theorem sites_full (s : Finset (Index P)) (hs : ∀ i : P, ¬ full i s)
    (S : Finset (Vacant s)) :
    Finset.univ.filter (fun i => full i (extend s S)) = sites s S := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, full, mem_extend]
  have hn := hs i
  unfold full at hn
  tauto

private theorem sites_empty (s : Finset (Index P)) (S : Finset (Vacant s)) :
    Finset.univ.filter (fun i => empty i (extend s S)) = sites s Sᶜ := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, empty, mem_extend, not_or]
  constructor
  · rintro ⟨⟨h₁,hnot⟩,⟨h₂,_⟩⟩
    let j : Vacant s := ⟨i,⟨h₁,h₂⟩⟩
    apply (mem_sites Sᶜ j).mpr
    exact Finset.mem_compl.mpr (fun hj => hnot ((mem_sites S j).mpr hj))
  · intro hi
    change i ∈ Sᶜ.map (Function.Embedding.subtype _) at hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp hi
    exact ⟨⟨j.property.1, fun h => Finset.mem_compl.mp hj ((mem_sites S j).mp h)⟩,
      ⟨j.property.2, fun h => Finset.mem_compl.mp hj ((mem_sites S j).mp h)⟩⟩

private theorem insert_extend (s : Finset (Index P)) (S : Finset (Vacant s)) (j : Vacant s) :
    insertPair j.val (extend s S) = extend s (insert j S) := by
  ext ⟨i,k⟩
  have he : sites s (insert j S) = insert j.val (sites s S) := by simp [sites]
  rw [mem_extend, he]
  cases k <;> simp [insertPair, mem_extend] <;> tauto

private theorem erase_extend (s : Finset (Index P)) (S : Finset (Vacant s)) (j : Vacant s) :
    erasePair j.val (extend s S) = extend s (S.erase j) := by
  ext ⟨i,k⟩
  have he : sites s (S.erase j) = (sites s S).erase j.val := by simp [sites]
  rw [mem_extend, he, Finset.mem_erase]
  by_cases hj : i = j.val
  · subst i
    cases k <;> simp [erasePair, j.property.1, j.property.2]
  · cases k <;> simp [erasePair, hj, mem_extend, or_comm]

private def block (s : Finset (Index P)) (f : Coeff P) (S : Finset (Vacant s)) : ℂ :=
  f (extend s S)

private theorem block_up (s : Finset (Index P)) (hs : ∀ i : P, ¬ full i s) (f : Coeff P) :
    block s (up f) = boolUp (block s f) := by
  funext S
  change up f (extend s S) = ∑ i ∈ S, f (extend s (S.erase i))
  simp only [up, LinearMap.sum_apply, coeff_sum_apply, upOne_apply, ← Finset.sum_filter]
  rw [sites_full s hs S]
  unfold sites
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => congrArg f (erase_extend s S _)

private theorem block_down_at (s : Finset (Index P)) (f : Coeff P) (S : Finset (Vacant s)) :
    block s (down f) S = ∑ i ∈ Sᶜ, block s f (insert i S) := by
  change down f (extend s S) = ∑ i ∈ Sᶜ, f (extend s (insert i S))
  simp only [down, LinearMap.sum_apply, coeff_sum_apply, downOne_apply, ← Finset.sum_filter]
  rw [sites_empty s S]
  unfold sites
  rw [Finset.sum_map]
  exact Finset.sum_congr rfl fun _ _ => congrArg f (insert_extend s S _)

private theorem block_upPow (s : Finset (Index P)) (hs : ∀ i : P, ¬ full i s)
    (f : Coeff P) (r : ℕ) :
    block s ((up^r) f) = (boolUp^r) (block s f) := by
  induction r with
  | zero => rfl
  | succ r ih => rw [pow_succ', Module.End.mul_apply, block_up s hs, ih, pow_succ', Module.End.mul_apply]

private theorem card_extend (s : Finset (Index P)) (S : Finset (Vacant s)) :
    (extend s S).card = s.card + 2*S.card := by
  have hd : Disjoint s ((sites s S).product (Finset.univ : Finset Bool)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨i,k⟩ hi hprod
    obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (Finset.mem_product.mp hprod).1
    cases k
    · exact j.property.1 hi
    · exact j.property.2 hi
  rw [extend, Finset.card_union_of_disjoint hd]
  change s.card + ((sites s S) ×ˢ (Finset.univ : Finset Bool)).card = _
  rw [Finset.card_product, Finset.card_univ, Fintype.card_bool, sites, Finset.card_map, mul_comm]

private theorem paired_block_complement (s : Finset (Index P)) (hs : ∀ i : P, ¬ full i s)
    (f : Coeff P) (k : ℕ) (hf : f ∈ degree k) (hD : down f = 0)
    (S : Finset (Vacant s)) (hS : s.card+2*S.card=k) (r : ℕ)
    (hr : Sᶜ.card = S.card+r) :
    (up^r) f (extend s Sᶜ) = (r.factorial : ℂ) * ((-1 : ℂ)^S.card * f (extend s S)) := by
  change block s ((up^r) f) Sᶜ = _
  rw [block_upPow s hs]
  apply primitive_bool_complement (block s f) S _ _ r hr
  · intro T ht
    by_contra h
    exact ht (hf (extend s T) (by rw [card_extend]; omega))
  · intro R _
    rw [← block_down_at s f R, hD]
    rfl


private theorem cardVacant (s : Finset (Index P)) (hs : ∀ i : P, ¬ full i s) :
    Fintype.card (Vacant s) = Fintype.card P-s.card := by
  have himg : (s.image Prod.fst).card = s.card := by
    apply Finset.card_image_of_injOn
    rintro ⟨i,b⟩ h₁ ⟨j,c⟩ h₂ he
    change i=j at he
    subst j
    cases b <;> cases c
    · rfl
    · exact False.elim (hs i ⟨h₁,h₂⟩)
    · exact False.elim (hs i ⟨h₂,h₁⟩)
    · rfl
  have hfil : (Finset.univ.filter (fun i : P => empty i s)) = (s.image Prod.fst)ᶜ := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_compl, Finset.mem_image]
    constructor
    · rintro ⟨h₁,h₂⟩ ⟨⟨j,b⟩,hb,rfl⟩
      cases b
      · exact h₁ hb
      · exact h₂ hb
    · intro h
      exact ⟨fun hf => h ⟨(i,false),hf,rfl⟩, fun hf => h ⟨(i,true),hf,rfl⟩⟩
  rw [Fintype.card_subtype, hfil, Finset.card_compl, himg]

private def singles (T : Finset (Index P)) : Finset (Index P) :=
  T.filter (fun z => ¬ full z.1 T)

private theorem singles_nofull (T : Finset (Index P)) (i : P) : ¬ full i (singles T) := by
  rintro ⟨h₁,h₂⟩
  exact (Finset.mem_filter.mp h₁).2 ⟨(Finset.mem_filter.mp h₁).1,(Finset.mem_filter.mp h₂).1⟩

private theorem full_empty_singles {T : Finset (Index P)} {i : P} (hi : full i T) :
    empty i (singles T) := by
  simp [empty, singles, hi]

private def blocks (T : Finset (Index P)) : Finset (Vacant (singles T)) :=
  Finset.univ.filter (fun i => full i.val T)

private theorem mem_sites_blocks (T : Finset (Index P)) (i : P) :
    i ∈ sites (singles T) (blocks T) ↔ full i T := by
  change i ∈ (blocks T).map (Function.Embedding.subtype _) ↔ _
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
    exact (Finset.mem_filter.mp hj).2
  · intro h
    let j : Vacant (singles T) := ⟨i,full_empty_singles h⟩
    exact Finset.mem_map.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩

private theorem mem_sites_blocks_compl (T : Finset (Index P)) (i : P) :
    i ∈ sites (singles T) (blocks T)ᶜ ↔ empty i (singles T) ∧ ¬ full i T := by
  change i ∈ (blocks T)ᶜ.map (Function.Embedding.subtype _) ↔ _
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
    exact ⟨j.property, fun hf => Finset.mem_compl.mp hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hf⟩)⟩
  · rintro ⟨he,hf⟩
    exact Finset.mem_map.mpr ⟨⟨i,he⟩,
      Finset.mem_compl.mpr (fun h => hf (Finset.mem_filter.mp h).2),rfl⟩

private theorem extend_blocks (T : Finset (Index P)) : extend (singles T) (blocks T) = T := by
  ext ⟨i,b⟩
  rw [mem_extend, mem_sites_blocks]
  have hb : (i,b) ∈ singles T ↔ (i,b) ∈ T ∧ ¬ full i T := Finset.mem_filter
  rw [hb]
  cases b <;> simp only [full] <;> tauto

/-- Exchange the two labels in each tangent coordinate pair. -/
def flipLabel : Index P ≃ Index P where
  toFun x := (x.1,!x.2)
  invFun x := (x.1,!x.2)
  left_inv x := by simp
  right_inv x := by simp

private theorem extend_complement_blocks (T : Finset (Index P)) :
    extend (singles T) (blocks T)ᶜ = (T.map flipLabel.toEmbedding)ᶜ := by
  ext ⟨i,b⟩
  rw [mem_extend, mem_sites_blocks_compl]
  simp only [Finset.mem_compl, Finset.mem_map_equiv, flipLabel, Equiv.coe_fn_symm_mk, empty,
    singles, Finset.mem_filter, not_and, full]
  cases b <;> simp <;> tauto

/-- Number of fully occupied tangent coordinate pairs in a subset. -/
def fullPairCount (T : Finset (Index P)) : ℕ :=
  (Finset.univ.filter (fun i => full i T)).card

private theorem blocks_card (T : Finset (Index P)) : (blocks T).card = fullPairCount T := by
  rw [← Finset.card_map (Function.Embedding.subtype _)]
  change (sites (singles T) (blocks T)).card = _
  congr 1
  ext i
  simp [mem_sites_blocks, fullPairCount]

/-- On primitive coefficients, complementary raising exchanges empty and full
real tangent pairs and keeps all singly occupied labels. -/
theorem paired_primitive_complement (f : Coeff P) (k : ℕ) (hf : f ∈ degree k)
    (hk : k ≤ Fintype.card P) (hD : down f = 0) (T : Finset (Index P)) (hT : T.card=k) :
    (up^(Fintype.card P-k)) f (T.map flipLabel.toEmbedding)ᶜ =
      ((Fintype.card P-k).factorial : ℂ) * ((-1 : ℂ)^(fullPairCount T) * f T) := by
  have hdeg : (singles T).card+2*(blocks T).card=k := by
    rw [← card_extend, extend_blocks, hT]
  have hcomp : (blocks T)ᶜ.card = (blocks T).card + (Fintype.card P-k) := by
    rw [Finset.card_compl, cardVacant (singles T) (singles_nofull T)]
    omega
  rw [← extend_complement_blocks, paired_block_complement (singles T) (singles_nofull T)
    f k hf hD (blocks T) hdeg _ hcomp, extend_blocks, blocks_card]


end Paired

section GeometricPrimitive

open TruthMines.Core.AlgebraicGeometry.Hodge
open TruthMines.Core.AlgebraicGeometry.Hodge.TorusHodge
open TorusLefschetzPairs TorusLefschetzRaising TorusLefschetz
open Module


variable {P : Type*} [DecidableEq P] [Fintype P]

private theorem down_zero_of_primitive (k : ℕ) (hk : k ≤ Fintype.card P)
    (f : Coeff P) (hf : f ∈ degree k) (hz : (up^(Fintype.card P-k+1)) f = 0) :
    down f = 0 := by
  by_cases hl : k < 2
  · exact down_bottom k f hl hf
  let r := Fintype.card P-k
  have hc : ((Fintype.card P : ℂ) - (k : ℂ) - (r : ℂ)) = 0 := by
    rw [show (r : ℂ) = (Fintype.card P : ℂ) - (k : ℂ) by
      exact Nat.cast_sub hk]
    exact sub_self _
  have hh := down_upPow up down degree (Fintype.card P) up_degree down_up_weight k r f hf
  change (up^(r+1)) f = 0 at hz
  rw [hz, map_zero, hc, mul_zero, zero_smul, add_zero] at hh
  have hdeg : f ∈ degree (k-2+2) := by rwa [show k-2+2=k by omega]
  exact pair_upPow_injective (k-2) (r+1) (down f) (down_degree (k-2) f hdeg)
    (by dsimp [r]; omega) hh.symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace ℂ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
variable (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
variable {n : ℕ} (B : Basis (Fin n) ℂ E)

/-- The lowering operator kills the invariant covector of a primitive smooth cohomology class. -/
theorem actual_primitive_down (k : ℕ) (hk : k ≤ n)
    (q : torusPrimitiveSubmodule L B k) :
    down (encoded B k ((torusDeRhamEquiv L k).symm q.val)) = 0 := by
  let a := (torusDeRhamEquiv L k).symm q.val
  have hq : torusDeRhamClass L k a = q.val := by
    rw [← torusDeRhamEquiv_apply]
    exact (torusDeRhamEquiv L k).apply_symm_apply q.val
  have hz : iterCohom B L k (n-k+1) q.val = 0 := by
    let z := LinearEquiv.ofEq _ _ (torusPrimitiveSubmodule_eq_ker L B k hk) q
    exact LinearMap.mem_ker.mp z.property
  have hv : iterCov B k (n-k+1) a = 0 := by
    apply (torusDeRhamEquiv L (k+2*(n-k+1))).injective
    rw [torusDeRhamEquiv_apply, ← iterCohom_constant, hq, hz, map_zero]
  have henc := encoded_iterCov B k (n-k+1) a
  rw [hv, map_zero] at henc
  exact down_zero_of_primitive k (by simpa only [Fintype.card_fin] using hk)
    (encoded B k a) (encode B k a).property
    (by simpa only [Fintype.card_fin] using henc.symm)

end GeometricPrimitive
end
end TruthMines.Core.AlgebraicGeometry.Hodge.TorusPrimitiveCoefficients
end
