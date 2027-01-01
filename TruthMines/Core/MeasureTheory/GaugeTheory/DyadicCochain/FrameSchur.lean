/- SPDX-License-Identifier: MIT -/
module

public import TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain.FrameOverlapRelative
public import Mathlib.Tactic.Linarith

/-!
# Exact real-space Schur estimate for the compact Bianchi frame

The Gram entries are the inner products of the actual translated
orientation rows. Rational compact correlation bounds therefore give
a single quadratic estimate on every finitely supported real coarse
cochain. There is no finite-box sampling or assumption on signs of the
overlap coefficients.
-/

@[expose] public section

open scoped BigOperators

namespace TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain

section FinitePair

variable {E : Type*} [DecidableEq E]

private theorem coefficient_cons' (p : E × ℤ) (t : Terms E) (e : E) :
    coefficient (p::t) e = (if p.1=e then (p.2:ℚ) else 0)+coefficient t e := by
  by_cases h : p.1=e <;> simp [coefficient,h]

theorem pair_eq_sum_coefficient (t : Terms E) (s : Finset E) (f : E → ℚ)
    (h : ∀ e ∈ t.map Prod.fst, e∈s) :
    pair t f = ∑ e ∈ s, coefficient t e * f e := by
  induction t with
  | nil => simp [coefficient]
  | cons p t ih =>
    have hp : p.1 ∈ s := h p.1 (by simp)
    have ht : ∀ e ∈ t.map Prod.fst, e∈s := fun e he => h e (by simp [he])
    rw [pair_cons,ih ht]
    simp only [coefficient_cons',add_mul,Finset.sum_add_distrib]
    congr 1
    symm
    rw [Finset.sum_eq_single p.1]
    · simp
    · intro e _ he
      simp [Ne.symm he]
    · exact fun hc => (hc hp).elim

theorem coefficient_abs_sum_le (t : Terms E) (s : Finset E) :
    (∑ e ∈ s, |coefficient t e|) ≤ (sumAbsNumerator t:ℚ) := by
  induction t with
  | nil => simp [coefficient,sumAbsNumerator]
  | cons p t ih =>
    have hh : (∑ e ∈ s, |if p.1=e then (p.2:ℚ) else 0|) ≤ |(p.2:ℚ)| := by
      by_cases hp : p.1 ∈ s
      · rw [Finset.sum_eq_single p.1]
        · simp
        · intro e _ he
          simp [Ne.symm he]
        · exact fun hn => (hn hp).elim
      · rw [Finset.sum_eq_zero]
        · exact abs_nonneg _
        · intro e he
          have hne : p.1≠e := fun h=>hp (h ▸ he)
          simp [hne]
    calc
      _ ≤ ∑ e ∈ s, (|if p.1=e then (p.2:ℚ) else 0|+|coefficient t e|) := by
        apply Finset.sum_le_sum
        intro e _
        rw [coefficient_cons']
        exact abs_add_le _ _
      _ ≤ |(p.2:ℚ)|+(sumAbsNumerator t:ℚ) := by
        rw [Finset.sum_add_distrib]
        exact add_le_add hh ih
      _ = _ := by simp [sumAbsNumerator,Int.cast_abs]

theorem cochain_abs_sum_le (t : Terms E) (s : Finset E) (den : ℚ) (hd : 0 < den) :
    (∑ e ∈ s, |cochain t den e|) ≤ (sumAbsNumerator t:ℚ)/den := by
  simp only [cochain,abs_div,abs_of_pos hd,← Finset.sum_div]
  exact div_le_div_of_nonneg_right (coefficient_abs_sum_le t s) hd.le

end FinitePair

abbrev CoarseFace := SiteZ4 × Fin 6

/-- Physical placement of a local face in a coarse cell. -/
def placeFace (r : CoarseFace) (p : FaceZ4) : FaceZ4 :=
  (fun i=>2*r.1 i+p.1 i,p.2)

def placeTerms (r : CoarseFace) (t : Terms FaceZ4) : Terms FaceZ4 :=
  t.map fun p => (placeFace r p.1,p.2)

def frameRowTerms (t : Terms FaceZ4) (r : CoarseFace) : Terms FaceZ4 :=
  placeTerms r (orientTerms r.2 t)

theorem placeFace_eq_iff (r s : CoarseFace) (p q : FaceZ4) :
    placeFace r p=placeFace s q ↔
      faceClass p=faceClass q ∧ (fun i=>(p.1 i-q.1 i)/2)=s.1-r.1 := by
  constructor
  · intro h
    have he (i : Fin 4) : 2*r.1 i+p.1 i=2*s.1 i+q.1 i :=
      congrFun (congrArg Prod.fst h) i
    have hpq : p.2=q.2 := by
      have hh : (placeFace r p).2=(placeFace s q).2 := congrArg Prod.snd h
      exact hh
    refine ⟨(faceClass_eq_iff p q).mpr ⟨?_,hpq⟩,?_⟩
    · funext i
      apply Fin.ext
      have hh : p.1 i%2=q.1 i%2 := by have hi := he i; omega
      simp [parity,hh]
    · funext i
      change (p.1 i-q.1 i)/2=s.1 i-r.1 i
      have hi := he i
      omega
  · rintro ⟨hc,hd⟩
    have hp := (faceClass_eq_iff p q).mp hc
    apply Prod.ext
    · funext i
      have hh := overlapTerm_shift (p,1) (q,1) hc i
      change 2*((p.1 i-q.1 i)/2)=p.1 i-q.1 i at hh
      have he := congrFun hd i
      change 2*r.1 i+p.1 i=2*s.1 i+q.1 i
      change (p.1 i-q.1 i)/2=s.1 i-r.1 i at he
      rw [he] at hh
      omega
    · exact hp.2

private theorem pair_overlapTerm_place (r s : CoarseFace) (p q : FaceZ4 × ℤ) :
    pair (overlapTerm p q) (fun y => if y=s.1-r.1 then 1 else 0) =
      (p.2:ℚ)*(if placeFace s q.1=placeFace r p.1 then (q.2:ℚ) else 0) := by
  by_cases h : faceClass p.1=faceClass q.1
  · simp only [overlapTerm,h,ite_true,pair_cons,pair_nil,add_zero,Int.cast_mul]
    by_cases he : (fun i => (p.1.1 i-q.1.1 i)/2)=s.1-r.1
    · have hh := (placeFace_eq_iff r s p.1 q.1).mpr ⟨h,he⟩
      simp [he,hh.symm]
    · have hh : placeFace s q.1≠placeFace r p.1 :=
        fun e => he ((placeFace_eq_iff r s p.1 q.1).mp e.symm).2
      simp [he,hh]
  · have hh : placeFace s q.1≠placeFace r p.1 :=
      fun e => h ((placeFace_eq_iff r s p.1 q.1).mp e.symm).1
    simp [overlapTerm,h,hh]

private theorem pair_overlap_row_place (r s : CoarseFace) (p : FaceZ4 × ℤ)
    (t : Terms FaceZ4) :
    pair (t.flatMap (overlapTerm p)) (fun y => if y=s.1-r.1 then 1 else 0) =
      (p.2:ℚ)*coefficient (placeTerms s t) (placeFace r p.1) := by
  induction t with
  | nil => simp [placeTerms,coefficient]
  | cons q t ih =>
    change pair ((overlapTerm p q) ++ t.flatMap (overlapTerm p)) _ =
      (p.2:ℚ)*coefficient ((placeFace s q.1,q.2)::placeTerms s t) _
    rw [pair_append,ih,pair_overlapTerm_place,coefficient_cons']
    ring

theorem pair_overlap_placed (r s : CoarseFace) (a b : Terms FaceZ4) :
    pair (rawOverlap a b) (fun y => if y=s.1-r.1 then 1 else 0) =
      pair (placeTerms r a) (coefficient (placeTerms s b)) := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    change pair (b.flatMap (overlapTerm p) ++ rawOverlap a b) _ =
      pair ((placeFace r p.1,p.2)::placeTerms r a) _
    rw [pair_append,pair_cons,ih,pair_overlap_row_place]

/-- The actual Gram matrix entry, with the prescribed common denominator
of the Bianchi witnesses. -/
def frameGram (t : Terms FaceZ4) (r s : CoarseFace) : ℚ :=
  cochain (relativeOverlapNumerators t r.2 s.2) (98304^2) (s.1-r.1)

theorem frameGram_eq_dot (t : Terms FaceZ4) (r s : CoarseFace) (U : Finset FaceZ4)
    (h : ∀ e∈(frameRowTerms t r).map Prod.fst, e∈U) :
    frameGram t r s =
      ∑ e ∈ U, cochain (frameRowTerms t r) 98304 e *
        cochain (frameRowTerms t s) 98304 e := by
  unfold frameGram cochain coefficient
  rw [pair_relativeOverlapNumerators,pair_overlap_placed]
  change pair (frameRowTerms t r) (coefficient (frameRowTerms t s)) / 98304^2 = _
  rw [pair_eq_sum_coefficient _ U _ h,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  change (coefficient (frameRowTerms t r) e * coefficient (frameRowTerms t s) e)/98304^2 =
    coefficient (frameRowTerms t r) e /98304 * (coefficient (frameRowTerms t s) e /98304)
  ring

def frameRowBound (t : Terms FaceZ4) (p : Fin 6) : ℚ :=
  ∑ q, (sumAbsNumerator (relativeOverlapNumerators t p q):ℚ)/98304^2

def frameColumnBound (t : Terms FaceZ4) (q : Fin 6) : ℚ :=
  ∑ p, (sumAbsNumerator (relativeOverlapNumerators t p q):ℚ)/98304^2

theorem frameGram_row_le (t : Terms FaceZ4) (S : Finset CoarseFace) (r : CoarseFace) :
    (∑ s ∈ S, |frameGram t r s|) ≤ frameRowBound t r.2 := by
  classical
  let U := S.image Prod.fst
  have hS : S ⊆ U.product Finset.univ := by
    intro s hs
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hs,Finset.mem_univ _⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>abs_nonneg _)).trans
  change (∑ i ∈ U ×ˢ (Finset.univ : Finset (Fin 6)), |frameGram t r i|) ≤ _
  rw [Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro q _
  let g : SiteZ4 → SiteZ4 := fun x=>x-r.1
  have hg : Function.Injective g := by
    intro x y h
    exact sub_left_injective h
  have h := cochain_abs_sum_le (relativeOverlapNumerators t r.2 q) (U.image g) (98304^2) (by norm_num)
  rw [Finset.sum_image (hg.injOn)] at h
  exact h

theorem frameGram_col_le (t : Terms FaceZ4) (S : Finset CoarseFace) (s : CoarseFace) :
    (∑ r ∈ S, |frameGram t r s|) ≤ frameColumnBound t s.2 := by
  classical
  let U := S.image Prod.fst
  have hS : S ⊆ U.product Finset.univ := by
    intro r hr
    exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hr,Finset.mem_univ _⟩
  apply (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _=>abs_nonneg _)).trans
  change (∑ i ∈ U ×ˢ (Finset.univ : Finset (Fin 6)), |frameGram t i s|) ≤ _
  rw [Finset.sum_product,Finset.sum_comm]
  apply Finset.sum_le_sum
  intro p _
  let g : SiteZ4 → SiteZ4 := fun x=>s.1-x
  have hg : Function.Injective g := by
    intro x y h
    exact sub_right_injective h
  have h := cochain_abs_sum_le (relativeOverlapNumerators t p s.2) (U.image g) (98304^2) (by norm_num)
  rw [Finset.sum_image (hg.injOn)] at h
  exact h

/-- The exact real quadratic Schur bound, using both row and column
sums of the compact physical Gram matrix. -/
theorem frameGram_schur (t : Terms FaceZ4) (B : ℚ)
    (hr : ∀ p, frameRowBound t p ≤ B)
    (hc : ∀ q, frameColumnBound t q ≤ B)
    (S : Finset CoarseFace) (v : CoarseFace → ℝ) :
    (∑ r ∈ S, ∑ s ∈ S, v r*v s*(frameGram t r s : ℝ)) ≤
      (B:ℝ)*(∑ r ∈ S, v r^2) := by
  let G : CoarseFace → CoarseFace → ℝ := fun r s => frameGram t r s
  have hr' (r : CoarseFace) : (∑ s ∈ S, |G r s|) ≤ (B:ℝ) := by
    have h : ((∑ s ∈ S, |frameGram t r s| : ℚ):ℝ) ≤ (B:ℝ) := by
      exact_mod_cast ((frameGram_row_le t S r).trans (hr r.2))
    push_cast at h
    exact h
  have hc' (s : CoarseFace) : (∑ r ∈ S, |G r s|) ≤ (B:ℝ) := by
    have h : ((∑ r ∈ S, |frameGram t r s| : ℚ):ℝ) ≤ (B:ℝ) := by
      exact_mod_cast ((frameGram_col_le t S s).trans (hc s.2))
    push_cast at h
    exact h
  have hbb (r s : CoarseFace) :
      v r*v s*G r s ≤ (v r^2+v s^2)/2*|G r s| := by
    calc
      _ ≤ |v r*v s*G r s| := le_abs_self _
      _ = |v r| * |v s| * |G r s| := by simp [abs_mul]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        have hc1 : |v r|^2=v r^2 := sq_abs _
        have hc2 : |v s|^2=v s^2 := sq_abs _
        nlinarith [sq_nonneg (|v r| - |v s|)]
  change (∑ r ∈ S, ∑ s ∈ S, v r*v s*G r s) ≤ _
  calc
    _ ≤ ∑ r ∈ S, ∑ s ∈ S, (v r^2+v s^2)/2*|G r s| :=
      Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun s _ => hbb r s
    _ = ((∑ r ∈ S, v r^2 * (∑ s ∈ S, |G r s|)) +
        (∑ s ∈ S, v s^2 * (∑ r ∈ S, |G r s|)))/2 := by
      have he (r s : CoarseFace) : (v r^2+v s^2)/2*|G r s| =
          v r^2*|G r s|/2+v s^2*|G r s|/2 := by ring
      simp only [he,Finset.sum_add_distrib,← Finset.sum_div]
      rw [← add_div,Finset.sum_comm (s:=S) (t:=S) (f:=fun r s=>v s^2*|G r s|)]
      simp only [Finset.mul_sum]
    _ ≤ ((∑ r ∈ S, v r^2 * (B:ℝ))+(∑ s ∈ S, v s^2 * (B:ℝ)))/2 := by
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact add_le_add
        (Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (hr' r) (sq_nonneg _))
        (Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (hc' s) (sq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul]; ring

/-- Actual squared norm of a finite combination of the translated
compact rational Bianchi lifts. The finite summation domain contains
all their supports, so it also gives the full-lattice squared norm. -/
def frameSynthesisEnergy (t : Terms FaceZ4) (S : Finset CoarseFace)
    (v : CoarseFace → ℝ) : ℝ :=
  let U := S.biUnion fun r => ((frameRowTerms t r).map Prod.fst).toFinset
  ∑ e ∈ U, (∑ r ∈ S, v r*(cochain (frameRowTerms t r) 98304 e : ℝ))^2

theorem frameSynthesisEnergy_eq_gram (t : Terms FaceZ4) (S : Finset CoarseFace)
    (v : CoarseFace → ℝ) :
    frameSynthesisEnergy t S v =
      ∑ r ∈ S, ∑ s ∈ S, v r*v s*(frameGram t r s : ℝ) := by
  classical
  let U := S.biUnion fun r => ((frameRowTerms t r).map Prod.fst).toFinset
  let a := fun r e => (cochain (frameRowTerms t r) 98304 e : ℝ)
  have h (r s : CoarseFace) (hr : r ∈ S) :
      (frameGram t r s : ℝ) = ∑ e ∈ U,a r e*a s e := by
    have hp : ∀ e ∈ (frameRowTerms t r).map Prod.fst, e ∈ U :=
      fun e he => Finset.mem_biUnion.mpr ⟨r,hr,by simpa using he⟩
    have he := congrArg (fun x : ℚ => (x:ℝ)) (frameGram_eq_dot t r s U hp)
    push_cast at he
    exact he
  change (∑ e ∈ U, (∑ r ∈ S, v r*a r e)^2) = _
  calc
    _ = ∑ e ∈ U, ∑ r ∈ S, ∑ s ∈ S, v r*v s*(a r e*a s e) := by
      apply Finset.sum_congr rfl
      intro e _
      rw [pow_two,Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      ring
    _ = ∑ r ∈ S, ∑ s ∈ S, v r*v s*(∑ e ∈ U,a r e*a s e) := by
      rw [Finset.sum_comm (s:=U) (t:=S)]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm (s:=U) (t:=S)]
      simp [Finset.mul_sum]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      apply Finset.sum_congr rfl
      intro s _
      rw [h r s hr]

theorem frameSynthesisEnergy_le (t : Terms FaceZ4) (B : ℚ)
    (hr : ∀ p,frameRowBound t p≤B) (hc : ∀ q,frameColumnBound t q≤B)
    (S : Finset CoarseFace) (v : CoarseFace → ℝ) :
    frameSynthesisEnergy t S v ≤ (B:ℝ)*(∑ r ∈ S,v r^2) := by
  rw [frameSynthesisEnergy_eq_gram]
  exact frameGram_schur t B hr hc S v

/-- The finite synthesis norm is exactly the infinite-lattice sum:
outside the actual union of the translated supports, every summand
vanishes. -/
theorem frameSynthesisEnergy_eq_tsum (t : Terms FaceZ4) (S : Finset CoarseFace)
    (v : CoarseFace→ℝ) :
    frameSynthesisEnergy t S v =
      ∑' e : FaceZ4, (∑ r ∈ S, v r*(cochain (frameRowTerms t r) 98304 e : ℝ))^2 := by
  classical
  unfold frameSynthesisEnergy
  symm
  apply tsum_eq_sum
  intro e he
  have hz (r : CoarseFace) (hr : r∈S) : cochain (frameRowTerms t r) 98304 e=0 := by
    by_contra hn
    apply he
    exact Finset.mem_biUnion.mpr ⟨r,hr,cochain_supported _ _ hn⟩
  rw [Finset.sum_eq_zero (fun r hr=>by rw [hz r hr];simp),zero_pow (by decide : (2:ℕ)≠0)]

end TruthMines.Core.MeasureTheory.GaugeTheory.DyadicCochain
