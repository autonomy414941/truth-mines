import TruthMines.CirculantBases.Postage
import Mathlib.Data.ZMod.ValMinAbs

/-!
# Circulants of prescribed degree and diameter

To prescribe the exact degree, take a cyclic extension and use every
nonzero kernel element as a generator. The size of the kernel is chosen
*after* choosing representatives for the steps in the quotient. This
works also for odd degrees. We count the null step separately throughout.
-/

open Finset

namespace CirculantBases

variable {b n k d : ℕ}

/-- A step may be zero, so this expresses reachability in at most k steps
when S contains zero. Translation invariance reduces all pairs to one source. -/
def Reaches (k : ℕ) (S : Finset (ZMod n)) :=
  ∀ x : ZMod n, ∃ y : Fin k → ZMod n, (∀ i, y i ∈ S) ∧ ∑ i, y i = x

/-- S consists of the d generators together with zero, a null step.
For b = 2 the graph is undirected. For b = 1 it has a non-reversible arc. -/
def Circulant (k b d n : ℕ) : Prop :=
  ∃ S : Finset (ZMod n), 0 ∈ S ∧ #S = d+1 ∧
    ((∀ x ∈ S, -x ∈ S) ↔ b = 2) ∧ Reaches k S ∧ ¬ Reaches (k-1) S

theorem Circulant.counting (hn : 0 < n) (h : Circulant k b d n) :
    n ≤ (d+k).choose k := by
  obtain ⟨S,_,hs,hsym,hS,_⟩ := h
  have H : HasBasis k b (d+1) n := ⟨S,hs.le,hsym.mpr,hS⟩
  simpa [show d+1+k-1 = d+k by omega] using H.counting hn

/-- Lift nonzero steps, allowing one extra representative for an antipode. -/
theorem step_representatives [NeZero n] (S : Finset (ZMod n))
    (hs : ∀ x ∈ S, -x ∈ S) (b : ℕ) :
    ∃ T : Finset ℤ, #T ≤ #S+1 ∧
      (∀ a ∈ T, -(n : ℤ) < a ∧ a < n ∧ (a : ZMod n) ≠ 0) ∧
      (∀ x ∈ S, x ≠ 0 → ∃ a ∈ T, (a : ZMod n) = x) ∧
      (b = 2 → ∀ a ∈ T, -a ∈ T) ∧ (b ≠ 2 → ∀ a ∈ T, 0 < a) := by
  classical
  by_cases hb : b = 2
  · let U := (S.erase 0).image ZMod.valMinAbs
    have hu : ∀ a ∈ U, -(n : ℤ) < a ∧ a < n ∧ (a : ZMod n) ≠ 0 := by
      intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have hh := x.valMinAbs_mem_Ioc
      have hp := NeZero.pos n
      simp only [Set.mem_Ioc] at hh
      rw [ZMod.coe_valMinAbs]
      exact ⟨by omega,by omega,(mem_erase.mp hx).1⟩
    refine ⟨U ∪ U.image Neg.neg,?_,?_,?_,?_,by simp [hb]⟩
    · have hsub : U ∪ U.image Neg.neg ⊆ insert (-((n/2 : ℕ) : ℤ)) U := by
        intro a ha
        rcases mem_union.mp ha with h | h
        · exact mem_insert_of_mem h
        obtain ⟨y,hy,rfl⟩ := mem_image.mp h
        obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
        obtain ⟨hx0,hxS⟩ := mem_erase.mp hx
        by_cases he : 2 * x.val = n
        · have hh := (ZMod.valMinAbs_mul_two_eq_iff x).mpr he
          exact mem_insert.mpr (.inl (by omega))
        · exact mem_insert_of_mem (mem_image.mpr
            ⟨-x,mem_erase.mpr ⟨neg_ne_zero.mpr hx0, hs _ hxS⟩,
              ZMod.valMinAbs_neg_of_ne_half he⟩)
      have H : #U ≤ #S := card_image_le.trans (card_le_card (erase_subset _ _))
      exact (card_le_card hsub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right H _))
    · intro a ha
      rcases mem_union.mp ha with h | h
      · exact hu _ h
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨h₁,h₂,h₃⟩ := hu y hy
      exact ⟨by omega,by omega,by simpa⟩
    · intro x hx hx0
      exact ⟨_,mem_union_left _ (mem_image.mpr ⟨x,mem_erase.mpr ⟨hx0,hx⟩,rfl⟩),
        ZMod.coe_valMinAbs x⟩
    · intro _ a ha
      rcases mem_union.mp ha with h | h
      · exact mem_union_right _ (mem_image.mpr ⟨a,h,rfl⟩)
      obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      simpa using mem_union_left (U.image Neg.neg) hy
  · let f (x : ZMod n) := (x.val : ℤ)
    have hpos (x : ZMod n) (hx : x ∈ S.erase 0) : 0 < f x := by
      have h := (mem_erase.mp hx).1
      have hz : x.val ≠ 0 := by
        intro he
        exact h (by simpa [he] using (ZMod.natCast_zmod_val x).symm)
      unfold f
      omega
    refine ⟨(S.erase 0).image f,card_image_le.trans
      ((card_le_card (erase_subset _ _)).trans (Nat.le_succ _)),?_,?_,by simp [hb],?_⟩
    · intro a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      have := hpos x hx
      exact ⟨by omega,by unfold f; exact_mod_cast x.val_lt,by simpa [f] using (mem_erase.mp hx).1⟩
    · intro x hx hx0
      exact ⟨_,mem_image.mpr ⟨x,mem_erase.mpr ⟨hx0,hx⟩,rfl⟩,by simp [f]⟩
    · intro _ a ha
      obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
      exact hpos _ hx

private lemma kernel {l : ℕ} [NeZero n] [NeZero l]
    (p : ZMod (l*n) →+* ZMod n) :
    ∃ K : Finset (ZMod (l*n)), #K = l ∧ ∀ x, x ∈ K ↔ p x = 0 := by
  let f (j : ℕ) := ((j*n : ℕ) : ZMod (l*n))
  refine ⟨(range l).image f,?_,?_⟩
  · have hinj : Set.InjOn f (range l) := by
      intro i hi j hj he
      have h₁ := Nat.mul_lt_mul_of_pos_right (mem_range.mp hi) (NeZero.pos n)
      have h₂ := Nat.mul_lt_mul_of_pos_right (mem_range.mp hj) (NeZero.pos n)
      have hv := congrArg ZMod.val he
      unfold f at hv
      rw [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] at hv
      exact Nat.eq_of_mul_eq_mul_right (NeZero.pos n) hv
    rw [card_image_of_injOn hinj,card_range]
  · intro x
    constructor
    · intro hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      simp [f]
    · intro hx
      have he : (x.val : ZMod n) = 0 := by
        rw [← map_natCast p, ZMod.natCast_zmod_val,hx]
      obtain ⟨j,hj⟩ := (ZMod.natCast_eq_zero_iff _ _).mp he
      have ht := x.val_lt
      rw [hj,mul_comm n j] at ht
      refine mem_image.mpr ⟨j,mem_range.mpr (Nat.lt_of_mul_lt_mul_right ht),?_⟩
      unfold f
      rw [mul_comm j n,← hj,ZMod.natCast_zmod_val]

private lemma extend (hn : 1 < n) (b : ℕ) {m L : ℕ} (H : HasBasis k 2 m n)
    (hL : 3 ≤ L) (hd : m + L ≤ d) :
    ∃ l : ℕ, L ≤ l ∧ ∃ U : Finset (ZMod (l*n)), 0 ∈ U ∧ #U = d+1 ∧
      ((∀ x ∈ U, -x ∈ U) ↔ b = 2) ∧ Reaches (k+1) U := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨S,hc,hs,hS⟩ := H
  obtain ⟨T,ht,hr,hcover,hsym,hpos⟩ := step_representatives S (hs rfl) b
  let l := d+1-#T
  have hl : L ≤ l := by unfold l; omega
  have : NeZero l := ⟨by omega⟩
  let p : ZMod (l*n) →+* ZMod n := ZMod.castHom (dvd_mul_left n l) _
  obtain ⟨K,hcard,hK⟩ := kernel p
  let V := T.image (Int.cast : ℤ → ZMod (l*n))
  have hinj {a u : ℤ} (ha : -(n : ℤ) < a ∧ a < n) (hu : -(n : ℤ) < u ∧ u < n)
      (he : (a : ZMod (l*n)) = u) : a = u := by
    have hdiv := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
    have hlarge : 3*n ≤ l*n := Nat.mul_le_mul_right _ (by omega)
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdiv (by omega)
    omega
  have hbound {a : ℤ} (ha : a ∈ T) : -(n : ℤ) < a ∧ a < n :=
    ⟨(hr a ha).1,(hr a ha).2.1⟩
  have hv : #V = #T := card_image_of_injOn fun _ ha _ hu =>
    hinj (hbound ha) (hbound hu)
  have hdis : Disjoint K V := by
    apply disjoint_left.mpr
    intro x hx hx'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx'
    exact (hr a ha).2.2 (by simpa using (hK _).mp hx)
  have hzero : (0 : ZMod (l*n)) ∈ K ∪ V := mem_union_left _ ((hK _).mpr (map_zero p))
  refine ⟨l,hl,K ∪ V,hzero,?_,?_,?_⟩
  · rw [card_union_of_disjoint hdis,hv,hcard]
    unfold l
    omega
  · constructor
    · intro h
      by_contra hb
      obtain ⟨y,hy,he⟩ := hS 1
      have hsome : ∃ i, y i ≠ 0 := by
        by_contra! hnone
        have h1 : (1 : ZMod n) = 0 := by simp [← he,hnone]
        have hdiv := (ZMod.natCast_eq_zero_iff 1 n).mp (by simpa using h1)
        exact (not_le_of_gt hn) (Nat.le_of_dvd (by decide) hdiv)
      obtain ⟨i,hi⟩ := hsome
      obtain ⟨a,ha,hval⟩ := hcover _ (hy i) hi
      have hm := h (a : ZMod (l*n)) (mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩))
      rcases mem_union.mp hm with hm | hm
      · exact hi (by simpa [hval] using (hK _).mp hm)
      obtain ⟨u,hu,hu'⟩ := mem_image.mp hm
      have := hbound ha
      have heq : u = -a := hinj (hbound hu) ⟨by omega,by omega⟩ (by simpa using hu')
      have := hpos hb _ ha
      have := hpos hb _ hu
      omega
    · intro hb x hx
      rcases mem_union.mp hx with hx | hx
      · exact mem_union_left _ ((hK _).mpr (by rw [map_neg,(hK _).mp hx,neg_zero]))
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      exact mem_union_right _ (mem_image.mpr ⟨-a,hsym hb a ha,Int.cast_neg a⟩)
  · intro x
    obtain ⟨y,hy,he⟩ := hS (p x)
    have hlift (i : Fin k) : ∃ z ∈ K ∪ V, p z = y i := by
      by_cases hi : y i = 0
      · exact ⟨0,hzero,by rw [hi,map_zero]⟩
      obtain ⟨a,ha,hval⟩ := hcover _ (hy i) hi
      exact ⟨a,mem_union_right _ (mem_image.mpr ⟨a,ha,rfl⟩),by rw [map_intCast,hval]⟩
    choose z hz heq using hlift
    refine ⟨Fin.cons (x - ∑ i, z i) z,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => hz j) i
      exact mem_union_left _ ((hK _).mpr (by simp [map_sum,heq,he]))
    · simp [Fin.sum_univ_succ]

/-- For each fixed diameter at least two, every sufficiently large
degree occurs, with order within a polynomial factor of counting. -/
theorem circulant_bound (hk : 0 < k) (b : ℕ) :
    ∃ d₀ : ℕ, ∀ d ≥ d₀, ∃ N : ℕ, 0 < N ∧ Circulant (k+1) b d N ∧
      d^(k+1) ≤ 4096*k^2*(k+1).factorial*N := by
  obtain ⟨D,H⟩ := factorial_bound hk (b := 2) (by decide) le_rfl
  let B := 8*(k+1)^2
  let F := 4096*k^2*(k+1).factorial
  obtain ⟨d₀,A⟩ := allocate k (D+3+128*2*k^2*k.factorial)
  refine ⟨d₀+2*F+1+2*k*k,fun d hd => ?_⟩
  obtain ⟨r,hR,hr,hbudget,hpow⟩ := A d (by omega)
  have hB : 0 < B := by unfold B; positivity
  have hm : r ≤ B*r := Nat.le_mul_of_pos_left _ hB
  obtain ⟨n,hn,hS,hsize⟩ := H (B*r) (by omega)
  have hn' : 1 < n := by
    by_contra! h
    have := (hm.trans (Nat.le_self_pow hk.ne' _)).trans hsize
    rw [show n = 1 by omega, mul_one] at this
    omega
  obtain ⟨l,hl,U,hzero,hcard,hsym,hreach⟩ := extend (d := d) hn' b hS
    (show 3 ≤ (k+1)*r from le_trans (by omega) (Nat.le_mul_of_pos_left _ (by omega)))
    (by unfold B; omega)
  have hl' : 0 < l := lt_of_lt_of_le (by positivity) hl
  have hN : 0 < l*n := Nat.mul_pos hl' hn
  have hbound : d^(k+1) ≤ F*(l*n) := by
    apply hpow.trans
    apply le_trans _ (Nat.mul_le_mul_left F (Nat.mul_le_mul_right n hl))
    change 2*(B*r)^(k+1) ≤ _
    unfold F
    rw [pow_succ, Nat.factorial_succ]
    apply le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (B*r) hsize))
    unfold B
    exact le_of_eq (by ring)
  refine ⟨l*n,hN,⟨U,hzero,hcard,hsym,hreach,?_⟩,hbound⟩
  intro h
  have H' : HasBasis k 1 (d+1) (l*n) := ⟨U,hcard.le,by simp,h⟩
  have hsmall : l*n ≤ 2*d^k := by
    have he := H'.counting hN
    rw [show d+1+k-1 = d+k by omega] at he
    exact (he.trans (Nat.choose_le_pow _ _)).trans (power_slack d k k (by omega))
  have hlarge := Nat.mul_lt_mul_of_pos_left (show 2*F < d by omega)
    (pow_pos (by omega : 0 < d) k)
  rw [pow_succ] at hbound
  nlinarith [Nat.mul_le_mul_left F hsmall]

end CirculantBases
