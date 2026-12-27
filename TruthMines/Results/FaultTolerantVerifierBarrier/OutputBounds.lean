module

public import TruthMines.Results.FaultTolerantVerifierBarrier.CutDecoder

/-! # Output error probabilities of the fault-tolerant cut and ground states -/

@[expose] public section
set_option autoImplicit false
open scoped BigOperators Matrix ComplexOrder
namespace TruthMines.Results.FaultTolerantVerifierBarrier
noncomputable section
open TruthMines.Core
open TruthMines.Core.InformationTheory.Quantum
open TruthMines.Core.OperatorTheory.ManyBody.Kitaev
open TruthMines.Results.ABN24SuperpolynomialBarrier

/-- The averaged rejected-block effect for arbitrary classical predicates. -/
def avgBlockEffect {n D R : ℕ} (Q : Fin R → ABNOut n → Prop)
    [∀ b y, Decidable (Q b y)] : ABNMat n D :=
  Matrix.diagonal fun x =>
    (((1/(R:ℝ)):ℝ):ℂ) * ∑ b : Fin R, if Q b x.2 then (1:ℂ) else 0

/-- When each rejection predicate is correct on support except on a Bell event,
its expectation differs from the correct value by at most the event probability. -/
theorem avgBlockEffect_bounds {n D R : ℕ} (hR : 0<R) (δ : ℝ)
    (ψ : (Fin D × Fin n → ABNBellLabel) → ABNOut n → ℂ)
    (hψ : ∀ P, IsUnitVec (ψ P)) (cut : Bool)
    (Q : Fin R → ABNOut n → Prop) [∀ b y, Decidable (Q b y)]
    (Bad : Fin R → (Fin D × Fin n → ABNBellLabel) → Prop) [∀ b P, Decidable (Bad b P)]
    {p : ℝ}
    (hGood : ∀ b P y, ψ P y ≠ 0 → ¬ Bad b P → (Q b y ↔ cut=false))
    (hBad : ∀ b, (∑ P, if Bad b P then (blockBellWeight δ P)^2 else 0) ≤ p) :
    (if cut then expVal (avgBlockEffect Q) (abnBellFamilyVec δ ψ) ≤ p
      else 1-p ≤ expVal (avgBlockEffect Q) (abnBellFamilyVec δ ψ)) := by
  let w := fun P : Fin D × Fin n → ABNBellLabel => (blockBellWeight δ P)^2
  let q := fun b y => if Q b y then (1:ℝ) else 0
  let e := fun b P => ∑ y, q b y * ‖ψ P y‖^2
  have he_upper (b : Fin R) (P : Fin D × Fin n → ABNBellLabel) : e b P ≤ 1 := by
    calc
      _ ≤ ∑ y, 1 * ‖ψ P y‖^2 := Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right (by dsimp [q]; split_ifs <;> norm_num) (sq_nonneg _)
      _ = 1 := by simp only [one_mul]; exact hψ P
  have he_lower (b : Fin R) (P : Fin D × Fin n → ABNBellLabel) : 0≤e b P := by
    refine Finset.sum_nonneg fun y _ => mul_nonneg ?_ (sq_nonneg _)
    dsimp [q]; split_ifs <;> norm_num
  have he_good (b : Fin R) (P : Fin D × Fin n → ABNBellLabel) (h : ¬Bad b P) :
      e b P = if cut then 0 else 1 := by
    have heq : ∀ y, q b y * ‖ψ P y‖^2 = (if cut then 0 else 1)*‖ψ P y‖^2 := by
      intro y
      by_cases hy : ψ P y=0
      · simp [hy]
      · have hq := hGood b P y hy h
        cases cut <;> simp_all [q]
    unfold e
    rw [Finset.sum_congr rfl fun y _ => heq y,← Finset.mul_sum, hψ P,mul_one]
  have hexp : expVal (avgBlockEffect Q) (abnBellFamilyVec δ ψ) =
      (1/(R:ℝ)) * ∑ b, ∑ P, w P * e b P := by
    unfold avgBlockEffect
    rw [expVal_outDiagonal_abnBellFamilyVec δ (fun y => ((1/(R:ℝ):ℝ):ℂ) * ∑ b : Fin R, if Q b y then (1:ℂ) else 0) ψ]
    have hmat : (Matrix.diagonal fun y : ABNOut n => ((1/(R:ℝ):ℝ):ℂ) *
      ∑ b : Fin R, if Q b y then (1:ℂ) else 0) =
      Matrix.diagonal (fun y : ABNOut n => (((1/(R:ℝ)) * ∑ b, q b y : ℝ):ℂ)) := by
      congr 1
      funext y
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun b _ => by dsimp [q]; split_ifs <;> simp
    simp_rw [hmat,expVal_diagonal_eq]
    have hpoint (P : Fin D × Fin n → ABNBellLabel) :
        w P * (∑ y, ((1/(R:ℝ))*∑ b,q b y)*‖ψ P y‖^2) =
          (1/(R:ℝ))* ∑ b,w P * e b P := by
      unfold e
      simp_rw [mul_assoc,Finset.sum_mul,← Finset.mul_sum,Finset.mul_sum]
      rw [Finset.sum_comm]
      ring
    rw [Finset.sum_congr rfl fun P _ => hpoint P, ← Finset.mul_sum,Finset.sum_comm]
  rw [hexp]
  have hRpos : 0<(R:ℝ) := by exact_mod_cast hR
  have hsumw : (∑ P,w P)=1 := sum_blockBellWeight_sq n D δ
  cases cut
  · simp only [Bool.false_eq_true,if_false]
    have hblock (b : Fin R) : 1-p ≤ ∑ P, w P*e b P := by
      have hpt (P : Fin D × Fin n → ABNBellLabel) :
          w P-(if Bad b P then w P else 0) ≤ w P*e b P := by
        by_cases h : Bad b P
        · rw [if_pos h,sub_self]
          exact mul_nonneg (sq_nonneg _) (he_lower b P)
        · rw [if_neg h,sub_zero,he_good b P h]
          simp
      have h := Finset.sum_le_sum (s := Finset.univ) (fun P _ => hpt P)
      rw [Finset.sum_sub_distrib,hsumw] at h
      exact (sub_le_sub_left (hBad b) 1).trans h
    calc
      1-p = (1/(R:ℝ)) * ∑ _b : Fin R, (1-p) := by
        simp [hRpos.ne']; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hblock b) (by positivity)
  · simp only [if_true]
    have hblock (b : Fin R) : (∑ P, w P*e b P) ≤ p := by
      refine (Finset.sum_le_sum (fun P _ => ?_)).trans (hBad b)
      by_cases h : Bad b P
      · rw [if_pos h]
        exact (mul_le_mul_of_nonneg_left (he_upper b P) (sq_nonneg _)).trans_eq (mul_one _)
      · rw [if_neg h,he_good b P h]
        simp
    calc
      _ ≤ (1/(R:ℝ))*∑ _b : Fin R,p :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hblock b) (by positivity)
      _ = p := by simp; try field_simp [hRpos.ne']

/-- Global region of the Bell variables in a specified local wire subset. -/
def blockRegion {D q : ℕ} (hqD : q≤D) (b : Fin (2^(D-q))) (S : Finset (Fin (2^q))) :
    Finset (Fin D × Fin (2^D)) :=
  (Finset.univ.product S).map
    { toFun := fun i => (i.1,mkWire hqD b i.2)
      inj' := by
        rintro ⟨i,u⟩ ⟨j,v⟩ h
        exact Prod.ext (Prod.mk.inj h).1 (by
          simpa using congrArg (wireLocal q) (Prod.mk.inj h).2) }

theorem mem_blockRegion {D q : ℕ} (hqD : q≤D) (b : Fin (2^(D-q))) (S : Finset (Fin (2^q)))
    (i : Fin D) (u : Fin (2^q)) :
    (i,mkWire hqD b u) ∈ blockRegion hqD b S ↔ u∈S := by
  unfold blockRegion
  constructor
  · intro h
    obtain ⟨⟨j,v⟩,hj,h⟩ := Finset.mem_map.mp h
    have hv : v=u := by
      simpa using congrArg (wireLocal q) (Prod.mk.inj h).2
    simpa [hv] using (Finset.mem_product.mp hj).2
  · intro hu
    exact Finset.mem_map.mpr ⟨(i,u),Finset.mem_product.mpr ⟨Finset.mem_univ _,hu⟩,rfl⟩

theorem card_blockRegion {D q : ℕ} (hqD : q≤D) (b : Fin (2^(D-q))) (S : Finset (Fin (2^q))) :
    (blockRegion hqD b S).card = D*S.card := by simp [blockRegion]

theorem disjoint_blockRegion {D q : ℕ} (hqD : q≤D) (b : Fin (2^(D-q)))
    {S T : Finset (Fin (2^q))} (h : Disjoint S T) :
    Disjoint (blockRegion hqD b S) (blockRegion hqD b T) := by
  rw [Finset.disjoint_left] at h ⊢
  intro loc hs ht
  obtain ⟨⟨i,u⟩,hi,heq⟩ := Finset.mem_map.mp hs
  subst loc
  exact h (Finset.mem_product.mp hi).2 ((mem_blockRegion hqD b T i u).mp ht)

def hasBellFault {D n : ℕ} (S : Finset (Fin D × Fin n))
    (P : Fin D × Fin n → ABNBellLabel) : Prop :=
  ∃ i ∈ S, P i ≠ .bI

instance decHasBellFault {D n : ℕ} (S : Finset (Fin D × Fin n))
    (P : Fin D × Fin n → ABNBellLabel) : Decidable (hasBellFault S P) :=
  inferInstanceAs (Decidable (∃ i ∈ S, P i ≠ .bI))

theorem noBellFault_blockRegion {D q : ℕ} (hqD : q≤D) (b : Fin (2^(D-q)))
    (S : Finset (Fin (2^q))) (P : Fin D × Fin (2^D) → ABNBellLabel)
    (h : ¬hasBellFault (blockRegion hqD b S) P) :
    ∀ i u, u∈S → P (i,mkWire hqD b u)=.bI := by
  intro i u hu
  by_contra hn
  exact h ⟨(i,mkWire hqD b u),(mem_blockRegion hqD b S i u).mpr hu,hn⟩

private theorem ftGlobal_support_block {D s k B : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (cut : Bool) (P : Fin D × Fin (2^D) → ABNBellLabel) (y : ABNOut (2^D))
    (hy : abnCustomPrefix (ftGlobalMat hk hqD B cut) P D (le_refl D) (outKet 0) y≠0)
    (b : Fin (2^(D-ftBlockExp s k))) :
    abnCustomPrefix (ftLocalMat (s:=s) hk B cut)
      (fun loc => P (loc.1,mkWire hqD b loc.2)) D (le_refl D) (outKet 0) (blockSlice hqD y b)≠0 := by
  intro hf
  apply hy
  rw [ftGlobalPrefix_prod hk hqD B cut P _ (le_refl D)]
  exact Finset.prod_eq_zero (Finset.mem_univ b) hf

/-- Normalized rejection of the ground and cut states on the accumulated bit, with the
single-block union bound on any Bell fault. -/
theorem ftPEPS_singleBit_bound {D s k B : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (hB : 2*B+2≤(k+1)/2) (hDepth : 2*k+4+7*s≤D) (cut : Bool) (δ : ℝ) :
    if cut then expVal (abnHOutSingleBit (ftAccWire hqD)) (ftPEPS hk hqD B cut δ) ≤
      3*(D:ℝ)*((2^ftBlockExp s k : ℕ):ℝ)*δ^2
    else 1-3*(D:ℝ)*((2^ftBlockExp s k : ℕ):ℝ)*δ^2 ≤
      expVal (abnHOutSingleBit (ftAccWire hqD)) (ftPEPS hk hqD B cut δ) := by
  apply avgBlockEffect_bounds (by positivity) δ
    (fun P => abnCustomPrefix (ftGlobalMat hk hqD B cut) P D (le_refl D) (outKet 0))
    (fun P => isUnitVec_abnCustomPrefix (ftGlobalMat_unitary hk hqD B cut) P D (le_refl D)
      (isUnitVec_zeroOutKet _)) cut (fun b y => y (ftAccWire hqD b)=0)
    (fun b P => hasBellFault (blockRegion hqD b Finset.univ) P)
  · intro b P y hy hbad
    obtain ⟨a,x,hx,hacc,_⟩ := ftLocalPrefix_faultFree hk hB hDepth cut
      (fun loc => P (loc.1,mkWire hqD b loc.2))
      (fun i u => noBellFault_blockRegion hqD b _ P hbad i u (Finset.mem_univ _))
    have hsupport := ftGlobal_support_block hk hqD cut P y hy b
    rw [hx] at hsupport
    have hxy : blockSlice hqD y b=x := by
      by_contra hh
      exact hsupport (by simp [outKet,hh])
    have heq : y (ftAccWire hqD b)=ftBit cut := by
      change blockSlice hqD y b (localAccWire s k)=_
      rw [hxy,hacc]
    rw [heq]
    cases cut <;> simp [ftBit]
  · intro b
    have h := prob_exists_nonBI_le δ (blockRegion hqD b Finset.univ)
    rw [card_blockRegion,Finset.card_univ,Fintype.card_fin,Nat.cast_mul] at h
    convert h using 1 <;> first | rfl | ring

/-- Majority rejection of the ground state is at least one minus the whole-block Bell union
bound. The stronger cut tail below uses the disjoint row cones. -/
theorem ftPEPS_ground_majority_bound {D s k B : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (hB : 2*B+2≤(k+1)/2) (hDepth : 2*k+4+7*s≤D) (δ : ℝ) :
    1-3*(D:ℝ)*((2^ftBlockExp s k : ℕ):ℝ)*δ^2 ≤
      expVal (abnHOutBlockMaj (ftRepWire hqD)) (ftPEPS hk hqD B false δ) := by
  apply avgBlockEffect_bounds (by positivity) δ
    (fun P => abnCustomPrefix (ftGlobalMat hk hqD B false) P D (le_refl D) (outKet 0))
    (fun P => isUnitVec_abnCustomPrefix (ftGlobalMat_unitary hk hqD B false) P D (le_refl D)
      (isUnitVec_zeroOutKet _)) false
    (fun b y => 2 * hammingWeight (fun a => y (ftRepWire hqD b a)) < 3^s)
    (fun b P => hasBellFault (blockRegion hqD b Finset.univ) P)
  · intro b P y hy hbad
    obtain ⟨c,x,hx,_,hrep⟩ := ftLocalPrefix_faultFree hk hB hDepth false
      (fun loc => P (loc.1,mkWire hqD b loc.2))
      (fun i u => noBellFault_blockRegion hqD b _ P hbad i u (Finset.mem_univ _))
    have hsupport := ftGlobal_support_block hk hqD false P y hy b
    rw [hx] at hsupport
    have hxy : blockSlice hqD y b=x := by
      by_contra hh
      exact hsupport (by simp [outKet,hh])
    have heq (a : Fin (3^s)) : y (ftRepWire hqD b a)=0 := by
      change blockSlice hqD y b (localRepWire s k a)=_
      rw [hxy,hrep a]
      rfl
    simp [hammingWeight,hammingNorm,heq]
  · intro b
    have h := prob_exists_nonBI_le δ (blockRegion hqD b Finset.univ)
    rw [card_blockRegion,Finset.card_univ,Fintype.card_fin,Nat.cast_mul] at h
    convert h using 1 <;> first | rfl | ring

/-- Cut-state block rejection requires a majority of disjoint row cones to experience
a fault, which yields an exponentially small majority tail in the number of rows. -/
theorem ftPEPS_cut_majority_bound {D s k B : ℕ} (hk : 1≤k) (hqD : ftBlockExp s k≤D)
    (hB : 2*B+2≤(k+1)/2) (hDepth : 2*k+4+7*s≤D) (δ : ℝ)
    (hp : 3*(D:ℝ)*((2^k+1:ℕ):ℝ)*δ^2 ≤ 1) :
      expVal (abnHOutBlockMaj (ftRepWire hqD)) (ftPEPS hk hqD B true δ) ≤
      (2:ℝ)^(3^s)*(3*(D:ℝ)*((2^k+1:ℕ):ℝ)*δ^2)^((3^s+1)/2) := by
  let S := fun b : Fin (2^(D-ftBlockExp s k)) => fun a : Fin (3^s) =>
    blockRegion hqD b (rowConeSet s k a)
  let Bad := fun b (P : Fin D × Fin (2^D) → ABNBellLabel) =>
    3^s ≤ 2*(Finset.univ.filter fun a => hasBellFault (S b a) P).card
  apply avgBlockEffect_bounds (by positivity) δ
    (fun P => abnCustomPrefix (ftGlobalMat hk hqD B true) P D (le_refl D) (outKet 0))
    (fun P => isUnitVec_abnCustomPrefix (ftGlobalMat_unitary hk hqD B true) P D (le_refl D)
      (isUnitVec_zeroOutKet _)) true
    (fun b y => 2 * hammingWeight (fun a => y (ftRepWire hqD b a)) < 3^s) Bad
  · intro b P y hy hb
    have hv := ftGlobal_support_block hk hqD true P y hy b
    have hrep (a : Fin (3^s)) (ha : ¬hasBellFault (S b a) P) : y (ftRepWire hqD b a)=1 := by
      have ht := bitAtWire_localRepWire_cut_faultFree_cone hk hB hDepth true
        (fun loc => P (loc.1,mkWire hqD b loc.2)) a
        (noBellFault_blockRegion hqD b _ P ha)
      by_contra hh
      exact hv (ht _ hh)
    have hsub : (Finset.univ.filter fun a : Fin (3^s) => y (ftRepWire hqD b a) ≠ 1) ⊆
        Finset.univ.filter fun a => hasBellFault (S b a) P := by
      intro a ha
      simp only [Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
      by_contra h
      exact ha (hrep a h)
    have hc := Finset.card_le_card hsub
    have hsum : (Finset.univ.filter fun a : Fin (3^s) => y (ftRepWire hqD b a) ≠ 1).card +
        hammingWeight (fun a : Fin (3^s) => y (ftRepWire hqD b a)) = 3^s := by
      unfold hammingWeight hammingNorm
      have h := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin (3^s)))) (fun a => y (ftRepWire hqD b a)=1)
      have hh : ∀ a : Fin (3^s), y (ftRepWire hqD b a)≠0 ↔ y (ftRepWire hqD b a)=1 := by
        intro a
        rcases fin2_eq_zero_or_one (y (ftRepWire hqD b a)) with he|he <;> simp [he]
      simpa [add_comm,hh] using h
    unfold Bad at hb
    simp only [Bool.true_eq_false,iff_false]
    omega
  · intro b
    apply prob_majority_of_disjoint_le δ (S b) (fun a P => hasBellFault (S b a) P)
      (by positivity) hp
    · intro i j hij
      exact disjoint_blockRegion hqD b (disjoint_rowConeSet s k hij)
    · intro i P Q h
      unfold hasBellFault
      constructor <;> rintro ⟨loc,hloc,hf⟩ <;> exact ⟨loc,hloc,by simpa [h loc hloc] using hf⟩
    · intro i
      refine (prob_exists_nonBI_le δ (S b i)).trans ?_
      have hc := card_rowConeSet_le s k i
      have hcast : ((rowConeSet s k i).card:ℝ)≤((2^k+1:ℕ):ℝ) := by exact_mod_cast hc
      change 3*((blockRegion hqD b (rowConeSet s k i)).card:ℝ)*δ^2≤_
      rw [card_blockRegion,Nat.cast_mul]
      calc
        _ = (3*(D:ℝ)) * (rowConeSet s k i).card * δ^2 := by ring
        _ ≤ _ := by gcongr

end

end TruthMines.Results.FaultTolerantVerifierBarrier
