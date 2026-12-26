/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.Probability.FreeProbability.FreePoissonMoments
public import TruthMines.Core.Probability.FreeProbability.GUEPairingGraphs
/-! # Weighted noncrossing Wick pairings and their genuine Marchenko–Pastur moments. The weight counts pair blocks with even left endpoint, identified exactly with odd boundary-permutation cycles. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open scoped BigOperators
namespace TruthMines.Core.Probability.FreeProbability.WishartWeights
open RootBlock
variable {α β : Type*} [LinearOrder α] [LinearOrder β]

def leftParity (f : α→ℕ) (p : ℕ) (B : Finset α) : Prop :=
  ∃ a b : α,a<b ∧ f a%2=p ∧ B={a,b}

instance (f : α→ℕ) (p : ℕ) : DecidablePred (leftParity f p) := Classical.decPred _

def leftCount (f : α→ℕ) (p : ℕ) (parts : Finset (Finset α)) : ℕ :=
  (parts.filter (leftParity f p)).card

theorem leftParity_pair (f : α→ℕ) (p : ℕ) {a b : α} (hab : a<b) :
    leftParity f p {a,b} ↔ f a%2=p := by
  constructor
  · rintro ⟨x,y,hxy,hx,h⟩
    have hxmem : x∈({a,b}:Finset α) := h.symm ▸ (mem_insert_self _ _)
    have hymem : y∈({a,b}:Finset α) := h.symm ▸ (by simp)
    rcases mem_insert.mp hxmem with rfl|hxmem
    · exact hx
    · have hx' := mem_singleton.mp hxmem
      subst x
      rcases mem_insert.mp hymem with rfl|hymem
      · exact False.elim ((not_lt_of_ge hab.le) hxy)
      · have hy := mem_singleton.mp hymem
        subst y
        exact False.elim (lt_irrefl _ hxy)
  · intro h
    exact ⟨a,b,hab,h,rfl⟩

theorem leftParity_map (e : α ↪o β) (f : β→ℕ) (p : ℕ) (B : Finset α) :
    leftParity f p (B.map e.toEmbedding) ↔ leftParity (f ∘ e) p B := by
  constructor
  · rintro ⟨x,y,hxy,hx,h⟩
    have hxmem : x∈B.map e.toEmbedding := h.symm ▸ mem_insert_self _ _
    have hymem : y∈B.map e.toEmbedding := h.symm ▸ (by simp)
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hxmem
    obtain ⟨b,hb,rfl⟩ := mem_map.mp hymem
    refine ⟨a,b,e.lt_iff_lt.mp hxy,hx,?_⟩
    apply Finset.map_injective e.toEmbedding
    simpa using h
  · rintro ⟨a,b,hab,ha,rfl⟩
    exact ⟨e a,e b,e.strictMono hab,ha,by simp⟩

theorem leftCount_map (e : α ↪o β) (f : β→ℕ) (p : ℕ) (parts : Finset (Finset α)) :
    leftCount f p (parts.image (Finset.map e.toEmbedding))=leftCount (f ∘ e) p parts := by
  unfold leftCount
  have he : (parts.image (Finset.map e.toEmbedding)).filter (leftParity f p)=
      (parts.filter (leftParity (f ∘ e) p)).image (Finset.map e.toEmbedding) := by
    ext B
    rw [mem_filter,mem_image,mem_image]
    constructor
    · rintro ⟨⟨A,hA,rfl⟩,h⟩
      exact ⟨A,mem_filter.mpr ⟨hA,(leftParity_map e f p A).mp h⟩,rfl⟩
    · rintro ⟨A,hA,rfl⟩
      exact ⟨⟨A,(mem_filter.mp hA).1,rfl⟩,(leftParity_map e f p A).mpr (mem_filter.mp hA).2⟩
  rw [he,card_image_of_injective _ (Finset.map_injective _)]

theorem leftCount_congr (f g : α→ℕ) (p q : ℕ) (parts : Finset (Finset α))
    (h : ∀ a,f a%2=p ↔ g a%2=q) : leftCount f p parts=leftCount g q parts := by
  unfold leftCount
  congr 1
  ext B
  simp only [mem_filter,leftParity,h]

theorem joinedParts_disjoint {s : Finset ℕ} {a b : ℕ}
    (L : NCPairing (inner s a b)) (R : NCPairing (outer s b)) :
    Disjoint L.val.val.parts R.val.val.parts := by
  rw [Finset.disjoint_left]
  intro B hL hR
  obtain ⟨x,hx⟩ := L.val.val.nonempty_of_mem_parts hL
  have h1 := L.val.val.subset hL hx
  have h2 := R.val.val.subset hR hx
  simp [inner,outer] at h1 h2
  omega

theorem leftCount_joined {s : Finset ℕ} {a b : ℕ} (hab : a<b)
    (L : NCPairing (inner s a b)) (R : NCPairing (outer s b)) (p : ℕ) :
    leftCount id p (joinedParts L R)=
      (if a%2=p then 1 else 0)+leftCount id p L.val.val.parts+leftCount id p R.val.val.parts := by
  have hn : ({a,b}:Finset ℕ)∉L.val.val.parts∪R.val.val.parts := by
    intro h
    rcases mem_union.mp h with h|h
    · have hh := L.val.val.subset h (mem_insert_self a {b})
      simp [inner] at hh
    · have hh := R.val.val.subset h (mem_insert_self a {b})
      simp [outer] at hh
      omega
  have hd : Disjoint (L.val.val.parts.filter (leftParity id p))
      (R.val.val.parts.filter (leftParity id p)) :=
    (joinedParts_disjoint L R).mono (filter_subset _ _) (filter_subset _ _)
  unfold leftCount joinedParts
  rw [filter_insert]
  by_cases hroot : a%2=p
  · rw [if_pos ((leftParity_pair id p hab).mpr hroot),if_pos hroot,
      card_insert_of_notMem (fun h=>hn (mem_filter.mp h).1),filter_union,card_union_of_disjoint hd]
    omega
  · rw [if_neg (fun h=>hroot ((leftParity_pair id p hab).mp h)),if_neg hroot,
      filter_union,card_union_of_disjoint hd]
    omega

def shiftEmb (b : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun x=>x+b) (fun _ _ h=>Nat.add_lt_add_right h b)

theorem map_range_inner (n : ℕ) (i : Fin (n+1)) :
    (range (2*(i:ℕ))).map (shiftEmb 1).toEmbedding=
      inner (range (2*(n+1))) 0 (oddPartner n i).val := by
  ext x
  rw [mem_map]
  change (∃ y, y∈range (2*(i:ℕ)) ∧ y+1=x) ↔ _
  rw [show inner (range (2*(n+1))) 0 (oddPartner n i).val=
    (range (2*(n+1))).filter (fun x=>0<x ∧ x<2*(i:ℕ)+1) from rfl,mem_filter]
  simp only [mem_range]
  have hi := i.isLt
  constructor
  · rintro ⟨y,hy,rfl⟩
    omega
  · intro hx
    refine ⟨x-1,?_,?_⟩ <;> omega

theorem map_range_outer (n : ℕ) (i : Fin (n+1)) :
    (range (2*(n-(i:ℕ)))).map (shiftEmb (2*(i:ℕ)+2)).toEmbedding=
      outer (range (2*(n+1))) (oddPartner n i).val := by
  ext x
  rw [mem_map]
  change (∃ y, y∈range (2*(n-(i:ℕ))) ∧ y+(2*(i:ℕ)+2)=x) ↔ _
  rw [show outer (range (2*(n+1))) (oddPartner n i).val=
    (range (2*(n+1))).filter (fun x=>2*(i:ℕ)+1<x) from rfl,mem_filter]
  simp only [mem_range]
  have hi := i.isLt
  constructor
  · rintro ⟨y,hy,rfl⟩
    omega
  · intro hx
    refine ⟨x-(2*(i:ℕ)+2),?_,?_⟩ <;> omega

def weightedPairMoments (p : ℕ) (z : ℂ) (n : ℕ) : ℂ :=
  ∑ P : NCPairing (range (2*n)), z^(leftCount id p P.val.val.parts)

theorem weightedPairMoments_zero (p : ℕ) (z : ℂ) :
    weightedPairMoments p z 0=1 := by
  have hb (P : NCPairing (range (2*0))) : P.val.val.parts=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro B hB
    have h := P.val.val.subset hB
    simp at h
    exact P.val.val.ne_empty hB h
  unfold weightedPairMoments
  simp_rw [hb,leftCount,filter_empty,card_empty,pow_zero,sum_const,card_univ,pairing_card_catalan,catalan_zero,nsmul_eq_mul,Nat.cast_one,one_mul]

theorem weightedInner (p : ℕ) (hp : p≤1) (z : ℂ) (n : ℕ) (i : Fin (n+1)) :
    (∑ L : NCPairing (inner (range (2*(n+1))) 0 (oddPartner n i).val),
      z^(leftCount id p L.val.val.parts))=weightedPairMoments (1-p) z i := by
  rw [← map_range_inner]
  symm
  unfold weightedPairMoments
  apply Fintype.sum_equiv (mapPairingEquiv (s:=range (2*(i:ℕ))) (shiftEmb 1))
  intro L
  congr 1
  change leftCount id (1-p) L.val.val.parts=
    leftCount id p ((mapPartition (shiftEmb 1) L.val.val).parts)
  rw [mapPartition_parts,leftCount_map _ _ _ _]
  symm
  apply leftCount_congr
  intro a
  change (a+1)%2=p ↔ a%2=1-p
  omega

theorem weightedOuter (p : ℕ) (z : ℂ) (n : ℕ) (i : Fin (n+1)) :
    (∑ R : NCPairing (outer (range (2*(n+1))) (oddPartner n i).val),
      z^(leftCount id p R.val.val.parts))=weightedPairMoments p z (n-i) := by
  rw [← map_range_outer]
  symm
  unfold weightedPairMoments
  apply Fintype.sum_equiv (mapPairingEquiv (s:=range (2*(n-(i:ℕ)))) (shiftEmb (2*(i:ℕ)+2)))
  intro R
  congr 1
  change leftCount id p R.val.val.parts=
    leftCount id p ((mapPartition (shiftEmb (2*(i:ℕ)+2)) R.val.val).parts)
  rw [mapPartition_parts,leftCount_map _ _ _ _]
  symm
  apply leftCount_congr
  intro a
  change (a+(2*(i:ℕ)+2))%2=p ↔ a%2=p
  omega

theorem weightedPairMoments_succ (p : ℕ) (hp : p≤1) (z : ℂ) (n : ℕ) :
    weightedPairMoments p z (n+1)=z^(if p=0 then 1 else 0)*
      ∑ i : Fin (n+1),weightedPairMoments (1-p) z i*weightedPairMoments p z (n-i) := by
  change (∑ P : NCPairing (range (2*(n+1))),z^(leftCount id p P.val.val.parts))=_
  calc
    _ = ∑ c : OddPairChoice n,z^(leftCount id p ((oddPairingDecomposition n c).val.val.parts)) := by
      symm
      exact Fintype.sum_equiv (oddPairingDecomposition n) _ _ (fun _=>rfl)
    _ = _ := by
      rw [Fintype.sum_sigma,mul_sum]
      apply sum_congr rfl
      intro i _
      rw [Fintype.sum_prod_type,← weightedInner p hp z n i,← weightedOuter p z n i]
      have h (L : NCPairing (inner (range (2*(n+1))) 0 (oddPartner n i).val))
          (R : NCPairing (outer (range (2*(n+1))) (oddPartner n i).val)) :
          leftCount id p ((oddPairingDecomposition n ⟨i,L,R⟩).val.val.parts)=
            (if p=0 then 1 else 0)+leftCount id p L.val.val.parts+leftCount id p R.val.val.parts := by
        change leftCount id p (joinedParts L R)=_
        rw [leftCount_joined (oddPartner n i).property.2]
        simp [eq_comm]
      simp_rw [h,pow_add]
      rw [mul_sum,mul_sum,sum_comm]
      apply sum_congr rfl
      intro R _
      rw [sum_mul,mul_sum]
      apply sum_congr rfl
      intro L _
      ring


theorem weightedPairMoments_even_odd (z : ℂ) (n : ℕ) :
    weightedPairMoments 0 z (n+1)=z*weightedPairMoments 1 z (n+1) := by
  rw [weightedPairMoments_succ 0 (by decide),weightedPairMoments_succ 1 (by decide)]
  simp only [Nat.sub_zero,Nat.sub_self,ite_true,ite_eq_right (by decide : (1:ℕ)≠0),pow_one,pow_zero,one_mul]
  have hs : (∑ i : Fin (n+1),weightedPairMoments 1 z i*weightedPairMoments 0 z (n-i))=
      ∑ i : Fin (n+1),weightedPairMoments 0 z i*weightedPairMoments 1 z (n-i) := by
    apply Fintype.sum_equiv Fin.revPerm
    intro i
    have hi : (Fin.revPerm i:ℕ)=n-(i:ℕ) := by
      simp [Fin.revPerm,Fin.rev]
    rw [hi,Nat.sub_sub_self (Nat.lt_succ_iff.mp i.isLt),mul_comm]
  rw [hs]

def paritySeries (p : ℕ) (z : ℂ) : ℂ⟦X⟧ :=
  PowerSeries.mk (weightedPairMoments p z)

theorem paritySeries_even_odd (z : ℂ) :
    paritySeries 0 z-1=PowerSeries.C z*(paritySeries 1 z-1) := by
  ext n
  cases n with
  | zero =>
    simp [paritySeries,PowerSeries.coeff_zero_eq_constantCoeff_apply,weightedPairMoments_zero]
  | succ n =>
    simp only [map_sub,PowerSeries.coeff_C_mul,PowerSeries.coeff_one,Nat.succ_ne_zero,ite_false,sub_zero,
      paritySeries,PowerSeries.coeff_mk]
    exact weightedPairMoments_even_odd z n

theorem paritySeries_odd_equation (z : ℂ) :
    paritySeries 1 z=1+X*(paritySeries 0 z*paritySeries 1 z) := by
  ext n
  cases n with
  | zero =>
    simp [paritySeries,PowerSeries.coeff_zero_eq_constantCoeff_apply,weightedPairMoments_zero]
  | succ n =>
    rw [map_add,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_mul,
      PowerSeries.coeff_one,ite_eq_right (Nat.succ_ne_zero n),zero_add]
    simp only [paritySeries,PowerSeries.coeff_mk]
    rw [weightedPairMoments_succ 1 (by decide)]
    norm_num
    rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun a b=>weightedPairMoments 0 z a*weightedPairMoments 1 z b) n,Finset.sum_range]

theorem paritySeries_even_equation (z : ℂ) :
    paritySeries 0 z-1=X*paritySeries 0 z*(paritySeries 0 z+PowerSeries.C z-1) := by
  let E := paritySeries 0 z
  let O := paritySeries 1 z
  let c := PowerSeries.C z
  have h₁ : E-1=c*(O-1) := paritySeries_even_odd z
  have h₂ : O=1+X*(E*O) := paritySeries_odd_equation z
  have he : E+c-1=c*O := by linear_combination h₁
  change E-1=X*E*(E+c-1)
  rw [he,h₁]
  linear_combination c*h₂

open MarchenkoPastur
theorem weightedPairMoments_mp (r : ℝ) (hr : 0≤r) (n : ℕ) :
    weightedPairMoments 0 ((r:ℂ)^2) n=(((∫ x : ℝ,x^n ∂mpLaw r):ℝ):ℂ) := by
  let z := (r:ℂ)^2
  let E := paritySeries 0 z
  let M := STransform.powerMoments (mpState r hr) Polynomial.X
  let c := PowerSeries.C z
  have hE : E-1=X*E*(E+c-1) := paritySeries_even_equation z
  have hM : M-1=X*M*(M+c-1) := by
    have h := mp_moment_equation r hr
    change (M-1)*(1-X*M)=c*(X*M) at h
    linear_combination h
  let q : ℂ⟦X⟧ := X*(E+M+c-1)
  have hq : q.constantCoeff=0 := by simp [q]
  have hzero : (E-M)*(1-q)=0 := by
    change (E-M)*(1-X*(E+M+c-1))=0
    linear_combination hE-hM
  have he : E=M := sub_eq_zero.mp (calc
    E-M = (E-M)*1 := (mul_one _).symm
    _ = (E-M)*((1-q)*STransform.geomInv q) := by rw [STransform.geomInv_left q hq]
    _ = 0 := by rw [← mul_assoc,hzero,zero_mul])
  have h := congrArg (PowerSeries.coeff n) he
  change PowerSeries.coeff n (paritySeries 0 z)=
    PowerSeries.coeff n (STransform.powerMoments (mpState r hr) Polynomial.X) at h
  rw [paritySeries,PowerSeries.coeff_mk,STransform.powerMoments_coeff,mpState,polynomialLawState_X_pow] at h
  exact h


open GaussianWick Equiv

theorem pair_interval_even {m : ℕ} (P : FullPairing (Fin m)) (hNC : IsNoncrossing P.val)
    {a b : Fin m} (hab : a<b) (hpair : P.val.part a={a,b}) :
    Even ((b:ℕ)-(a:ℕ)-1) := by
  let t := Finset.Ioo a b
  have hAB : P.val.part a=P.val.part b := by
    symm
    apply P.val.part_eq_of_mem (P.val.part_mem.mpr (mem_univ a))
    rw [hpair]
    simp
  have hclosed : ∀ B∈P.val.parts,(B∩t).Nonempty→B⊆t := by
    intro B hB hne
    obtain ⟨x,hx⟩ := hne
    have hxB := (mem_inter.mp hx).1
    have hxI := Finset.mem_Ioo.mp (mem_inter.mp hx).2
    intro y hy
    have hxpart := P.val.part_eq_of_mem hB hxB
    have hypart := P.val.part_eq_of_mem hB hy
    have hneq : P.val.part a≠P.val.part x := by
      intro h
      have hm := P.val.mem_part (mem_univ x)
      rw [← h,hpair,mem_insert,mem_singleton] at hm
      rcases hm with rfl|rfl
      · exact (lt_irrefl _ hxI.1)
      · exact (lt_irrefl _ hxI.2)
    exact Finset.mem_Ioo.mpr (nc_interval_const P.val hNC (mem_univ a) (mem_univ b)
      (mem_univ x) (mem_univ y) hab hAB (hxpart.trans hypart.symm) hneq hxI)
  let Q := P.val.restrict (subset_univ t)
  have hparts : Q.parts=P.val.parts.filter (·⊆t) := restrict_parts_closed _ _ hclosed
  have hcard (B : Finset (Fin m)) (hB : B∈Q.parts) : B.card=2 := by
    rw [hparts,mem_filter] at hB
    exact P.property B hB.1
  have h := Q.sum_card_parts
  rw [show ∑ B∈Q.parts,B.card=∑ _∈Q.parts,2 from sum_congr rfl hcard,
    sum_const,Nat.nsmul_eq_mul] at h
  change Q.parts.card*2=t.card at h
  change Q.parts.card*2=(Finset.Ioo a b).card at h
  rw [Fin.card_Ioo] at h
  exact ⟨Q.parts.card,by omega⟩

theorem nc_partner_flips {m : ℕ} (P : FullPairing (Fin m)) (hNC : IsNoncrossing P.val)
    (a : Fin m) : (Fin.val (partner P a))%2≠(a:ℕ)%2 := by
  by_cases h : a<partner P a
  · obtain ⟨k,hk⟩ := pair_interval_even P hNC h (pair_part P a)
    omega
  · have h' : partner P a<a := lt_of_le_of_ne (le_of_not_gt h) (partner_ne P a)
    have hp : P.val.part (partner P a)={partner P a,a} := by
      rw [partner_samePart,pair_part,pair_comm]
    obtain ⟨k,hk⟩ := pair_interval_even P hNC h' hp
    omega

theorem rotate_val_of_lt {m : ℕ} (a : Fin m) (ha : (a:ℕ)+1<m) :
    (finRotate m a:ℕ)=(a:ℕ)+1 := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    apply coe_finRotate_of_ne_last
    intro h
    have he := congrArg Fin.val h
    simp at he
    omega

theorem rotate_flips_even {m : ℕ} (hm : Even m) (a : Fin m) :
    (finRotate m a:ℕ)%2≠(a:ℕ)%2 := by
  cases m with
  | zero => exact Fin.elim0 a
  | succ m =>
    rw [coe_finRotate]
    obtain ⟨k,hk⟩ := hm
    split_ifs with h
    · have he := congrArg Fin.val h
      simp at he
      omega
    · omega

theorem rotate_flips {n : ℕ} (a : Fin (2*n)) :
    (finRotate (2*n) a:ℕ)%2≠(a:ℕ)%2 :=
  rotate_flips_even ⟨n,by omega⟩ a

def cycleStep {n : ℕ} (P : FullPairing (Fin (2*n))) : Equiv.Perm (Fin (2*n)) :=
  finRotate (2*n)*pairingPerm P

theorem cycleStep_parity {n : ℕ} (P : FullPairing (Fin (2*n))) (hNC : IsNoncrossing P.val)
    (a : Fin (2*n)) : ((cycleStep P a):ℕ)%2=(a:ℕ)%2 := by
  change (finRotate (2*n) (partner P a):ℕ)%2=(a:ℕ)%2
  have h₁ := rotate_flips (partner P a)
  have h₂ := nc_partner_flips P hNC a
  omega

theorem cycleStep_odd_val {n : ℕ} (P : FullPairing (Fin (2*n))) (hNC : IsNoncrossing P.val)
    {a : Fin (2*n)} (ha : (a:ℕ)%2=1) :
    (cycleStep P a:ℕ)=(Fin.val (partner P a))+1 := by
  have hp := nc_partner_flips P hNC a
  have hs := (partner P a).isLt
  change (finRotate (2*n) (partner P a):ℕ)=_
  apply rotate_val_of_lt
  omega

theorem cycleStep_sameCycle_parity {n : ℕ} (P : FullPairing (Fin (2*n))) (hNC : IsNoncrossing P.val)
    {a b : Fin (2*n)} (h : (cycleStep P).SameCycle a b) : (a:ℕ)%2=(b:ℕ)%2 := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,cycleStep_parity P hNC]
    exact ih

theorem descent_interval_closed {n : ℕ} (P : FullPairing (Fin (2*n))) (hNC : IsNoncrossing P.val)
    {j x : Fin (2*n)} (hj : (j:ℕ)%2=1) (hD : cycleStep P j≤j)
    (hx : (x:ℕ)%2=1) (hl : cycleStep P j≤x) (hu : x≤j) :
    cycleStep P j≤cycleStep P x ∧ cycleStep P x≤j := by
  by_cases he : x=j
  · subst x
    exact ⟨le_rfl,hD⟩
  · have hjv := cycleStep_odd_val P hNC hj
    have hxv := cycleStep_odd_val P hNC hx
    have ha : partner P j<j := by
      change (Fin.val (partner P j))<(j:ℕ)
      have h := show (cycleStep P j:ℕ)≤(j:ℕ) from hD
      omega
    have hlow : partner P j<x := by
      change (Fin.val (partner P j))<(x:ℕ)
      have h := show (cycleStep P j:ℕ)≤(x:ℕ) from hl
      omega
    have hhigh : x<j := lt_of_le_of_ne hu he
    have hneq : P.val.part (partner P j)≠P.val.part x := by
      rw [partner_samePart]
      intro hh
      rcases (samePart_iff_pairingPerm P j x).mp hh with h|h
      · exact he h
      · exact (ne_of_gt hlow) h
    have hy := nc_interval_const P.val hNC (mem_univ (partner P j)) (mem_univ j)
      (mem_univ x) (mem_univ (partner P x)) ha (partner_samePart P j)
      (partner_samePart P x).symm hneq ⟨hlow,hhigh⟩
    constructor
    · change (cycleStep P j:ℕ)≤(cycleStep P x:ℕ)
      have h := show (Fin.val (partner P j))<(Fin.val (partner P x)) from hy.1
      omega
    · change (cycleStep P x:ℕ)≤(j:ℕ)
      have h := show (Fin.val (partner P x))<(j:ℕ) from hy.2
      omega

theorem oddCycle_le_descent {n : ℕ} (P : FullPairing (Fin (2*n))) (hNC : IsNoncrossing P.val)
    {j x : Fin (2*n)} (hj : (j:ℕ)%2=1) (hD : cycleStep P j≤j)
    (h : (cycleStep P).SameCycle j x) : x≤j := by
  obtain ⟨k,rfl⟩ := h.exists_nat_pow_eq
  have hh (k : ℕ) : ((cycleStep P^k) j:ℕ)%2=1 ∧
      cycleStep P j≤(cycleStep P^k) j ∧ (cycleStep P^k) j≤j := by
    induction k with
    | zero =>
      simp only [pow_zero,Equiv.Perm.one_apply]
      exact ⟨hj,hD,le_rfl⟩
    | succ k ih =>
      rw [pow_succ',Equiv.Perm.mul_apply,cycleStep_parity P hNC]
      exact ⟨ih.1,descent_interval_closed P hNC hj hD ih.1 ih.2.1 ih.2.2⟩
  exact (hh k).2.2


abbrev OddCycle {n : ℕ} (P : FullPairing (Fin (2*n))) :=
  {q : PairCycleVertex P (finRotate (2*n)) //
    ∃ i : Fin (2*n),(i:ℕ)%2=1 ∧ cycleVertex P (finRotate (2*n)) i=q}

abbrev OddDescent {n : ℕ} (P : FullPairing (Fin (2*n))) :=
  {i : Fin (2*n) // (i:ℕ)%2=1 ∧ cycleStep P i ≤ i}

def oddDescentToCycle {n : ℕ} (P : FullPairing (Fin (2*n))) (d : OddDescent P) : OddCycle P :=
  ⟨cycleVertex P (finRotate (2*n)) d.val,⟨d.val,d.property.1,rfl⟩⟩

theorem oddDescentToCycle_bijective {n : ℕ} (P : FullPairing (Fin (2*n))) (hNC : IsNoncrossing P.val) :
    Function.Bijective (oddDescentToCycle P) := by
  constructor
  · intro x y h
    have hq := congrArg Subtype.val h
    change cycleVertex P (finRotate (2*n)) x.val=cycleVertex P (finRotate (2*n)) y.val at hq
    have hs : (cycleStep P).SameCycle x.val y.val := Quotient.exact hq
    apply Subtype.ext
    exact le_antisymm (oddCycle_le_descent P hNC y.property.1 y.property.2 hs.symm)
      (oddCycle_le_descent P hNC x.property.1 x.property.2 hs)
  · classical
    intro q
    obtain ⟨i,hi,hq⟩ := q.property
    let S : Finset (Fin (2*n)) := univ.filter (fun x=>(cycleStep P).SameCycle i x)
    have hs : S.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,Equiv.Perm.SameCycle.refl _ _⟩⟩
    let j := S.max' hs
    have hjS : j∈S := max'_mem _ _
    have hij : (cycleStep P).SameCycle i j := (mem_filter.mp hjS).2
    have hjO : (j:ℕ)%2=1 := (cycleStep_sameCycle_parity P hNC hij).symm.trans hi
    have hstep : (cycleStep P).SameCycle j (cycleStep P j) := ⟨1,by simp⟩
    have hstepS : cycleStep P j∈S := mem_filter.mpr ⟨mem_univ _,hij.trans hstep⟩
    have hD : cycleStep P j≤j := le_max' S _ hstepS
    refine ⟨⟨j,hjO,hD⟩,?_⟩
    apply Subtype.ext
    exact ((Quotient.sound hij).symm.trans hq)

def descentToLeftBlock {n : ℕ} (P : FullPairing (Fin (2*n))) (hNC : IsNoncrossing P.val)
    (d : OddDescent P) :
    {B // B∈P.val.parts.filter (leftParity Fin.val 0)} := by
  refine ⟨P.val.part d.val,mem_filter.mpr ⟨P.val.part_mem.mpr (mem_univ _),?_⟩⟩
  have hstep := cycleStep_odd_val P hNC d.property.1
  have hlt : partner P d.val<d.val := by
    have hD := show (cycleStep P d.val:ℕ)≤(d.val:ℕ) from d.property.2
    change Fin.val (partner P d.val)<d.val.val
    omega
  have hp := nc_partner_flips P hNC d.val
  have ho := d.property.1
  refine ⟨partner P d.val,d.val,hlt,by omega,?_⟩
  rw [pair_part,pair_comm]

theorem descentToLeftBlock_bijective {n : ℕ} (P : FullPairing (Fin (2*n))) (hNC : IsNoncrossing P.val) :
    Function.Bijective (descentToLeftBlock P hNC) := by
  constructor
  · intro x y h
    have hval := congrArg Subtype.val h
    change P.val.part x.val=P.val.part y.val at hval
    rcases (samePart_iff_pairingPerm P x.val y.val).mp hval with he|he
    · exact Subtype.ext he.symm
    · have h₁ := nc_partner_flips P hNC x.val
      have h₂ := x.property.1
      have h₃ := y.property.1
      rw [pairingPerm_apply] at he
      rw [he] at h₃
      omega
  · intro C
    obtain ⟨a,b,hab,ha,hC⟩ := (mem_filter.mp C.property).2
    have hCB := (mem_filter.mp C.property).1
    have hpa : P.val.part a=C.val := P.val.part_eq_of_mem hCB (by rw [hC]; simp)
    have hpb : P.val.part b=C.val := P.val.part_eq_of_mem hCB (by rw [hC]; simp)
    have hpartner : partner P b=a := by
      rcases (samePart_iff_pairingPerm P b a).mp (hpb.trans hpa.symm) with he|he
      · exact False.elim (hab.ne he)
      · exact he.symm
    have hodd : (b:ℕ)%2=1 := by
      have h := nc_partner_flips P hNC b
      rw [hpartner] at h
      omega
    have hD : cycleStep P b≤b := by
      change (cycleStep P b:ℕ)≤(b:ℕ)
      rw [cycleStep_odd_val P hNC hodd,hpartner]
      exact Nat.succ_le_of_lt hab
    exact ⟨⟨b,hodd,hD⟩,Subtype.ext hpb⟩

/-- The column-cycle count of a genuine noncrossing bipartite pairing
is exactly the number of pairs whose left endpoint is even. -/
theorem oddCycle_card_leftEven {n : ℕ} (P : FullPairing (Fin (2*n))) (hNC : IsNoncrossing P.val) :
    Nat.card (OddCycle P)=leftCount Fin.val 0 P.val.parts := by
  calc
    _ = Nat.card (OddDescent P) := (Nat.card_congr (Equiv.ofBijective _ (oddDescentToCycle_bijective P hNC))).symm
    _ = Nat.card (P.val.parts.filter (leftParity Fin.val 0)) :=
      Nat.card_congr (Equiv.ofBijective _ (descentToLeftBlock_bijective P hNC))
    _ = _ := by rw [Nat.card_eq_fintype_card,Fintype.card_coe]; rfl

end TruthMines.Core.Probability.FreeProbability.WishartWeights
